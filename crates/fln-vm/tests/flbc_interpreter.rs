//! G0-3 prototype execution contract: validated FLBC runs over real Marrow
//! objects, and every non-authoritative stop tears the owned register graph
//! down without publishing a value.

#![forbid(unsafe_code)]

use fln_comp::flbc::{
    ArgumentOwnership, CallableResultOwnership, CodecLimits, FLBC_SCHEMA_VERSION, Function,
    FunctionId, Instruction, OwnershipError, OwnershipLimits, OwnershipWitness,
    OwnershipWitnessCount, Pc, Program, Register, ResultOwnership, ValidatedProgram,
    ValidationError, decode_canonical, encode_canonical, insert_ownership, validate,
    validate_ownership_candidate,
};
use fln_comp::{fir, ingress};
use fln_core::diag::ResourceReason;
use fln_core::expr::{BinderInfo, Expr, Literal};
use fln_core::level::Level;
use fln_core::mode::{BuildProfileId, ContentRoot, Mode};
use fln_core::name::Name;
use fln_core::options::{DataValue, KVMap, Options, limits::MAX_HEARTBEATS_DEFAULT};
use fln_core::outcome::{Authority, InconclusiveCause, Outcome};
use fln_rt::obj::{Obj, shadow};
use fln_rt::{abi, heartbeat};
use fln_vm::extern_row::{
    ArgumentOwnership as ContractArgumentOwnership, Ownership as ExternOwnership,
    ResultOwnership as ContractResultOwnership,
};
use fln_vm::extern_table_generated::EXTERN_ROWS;
use fln_vm::interpreter::{
    CommandExecutionContext, CompletedExecution, ExecutionCacheContext, ExecutionLimits,
    HeartbeatLimit, InlineCaches, ValueKind, VmExit, VmRefusal, execute, execute_cached,
    execute_cached_with_context, execute_cached_with_heartbeat_limit, execute_with_context,
    execute_with_heartbeat_limit, value_kind,
};
use std::cell::Cell;
use std::sync::{Mutex, MutexGuard};

static TEST_LOCK: Mutex<()> = Mutex::new(());

fn lock() -> MutexGuard<'static, ()> {
    TEST_LOCK.lock().unwrap_or_else(|error| error.into_inner())
}

const fn r(raw: u16) -> Register {
    Register::new(raw)
}

const fn pc(raw: u32) -> Pc {
    Pc::new(raw)
}

const fn fid(raw: u32) -> FunctionId {
    FunctionId::new(raw)
}

const fn cache_context(
    environment_byte: u8,
    build_profile: u128,
    mode: Mode,
) -> ExecutionCacheContext {
    ExecutionCacheContext::new(
        ContentRoot::new([environment_byte; 32]),
        BuildProfileId::new(build_profile),
        mode,
    )
}

const fn callable_result_ownership(ty: fir::ValueType) -> CallableResultOwnership {
    match ty {
        fir::ValueType::Unit | fir::ValueType::Bool | fir::ValueType::UInt32 => {
            CallableResultOwnership::Scalar
        }
        fir::ValueType::Nat => CallableResultOwnership::OwnedOrScalar,
        fir::ValueType::Abi => CallableResultOwnership::Erased,
        fir::ValueType::String
        | fir::ValueType::Float
        | fir::ValueType::Float32
        | fir::ValueType::UInt64
        | fir::ValueType::Constructor
        | fir::ValueType::Array
        | fir::ValueType::Ref
        | fir::ValueType::Thunk
        | fir::ValueType::Task
        | fir::ValueType::Closure(_) => CallableResultOwnership::Owned,
    }
}

fn function(id: u32, arity: u16, register_count: u16, code: Vec<Instruction>) -> Function {
    function_with_ownership(
        id,
        vec![ArgumentOwnership::Borrowed; usize::from(arity)],
        register_count,
        code,
    )
}

fn function_with_ownership(
    id: u32,
    parameter_ownership: Vec<ArgumentOwnership>,
    register_count: u16,
    code: Vec<Instruction>,
) -> Function {
    let result_ownership = fixture_result_ownership(&parameter_ownership, &code);
    function_with_callable_result(
        id,
        parameter_ownership,
        result_ownership,
        register_count,
        code,
    )
}

fn function_with_callable_result(
    id: u32,
    parameter_ownership: Vec<ArgumentOwnership>,
    result_ownership: CallableResultOwnership,
    register_count: u16,
    code: Vec<Instruction>,
) -> Function {
    Function {
        id: fid(id),
        arity: u16::try_from(parameter_ownership.len()).expect("test call arity fits u16"),
        parameter_ownership,
        result_ownership,
        register_count,
        code,
    }
}

fn fixture_result_ownership(
    parameter_ownership: &[ArgumentOwnership],
    code: &[Instruction],
) -> CallableResultOwnership {
    let mut inferred = None;
    for (index, instruction) in code.iter().enumerate() {
        let Instruction::Return { src } = instruction else {
            continue;
        };
        let current = fixture_register_result(parameter_ownership, code, index, *src, 0);
        inferred.get_or_insert(current);
    }
    inferred.unwrap_or(CallableResultOwnership::Owned)
}

fn fixture_register_result(
    parameter_ownership: &[ArgumentOwnership],
    code: &[Instruction],
    before: usize,
    register: Register,
    depth: usize,
) -> CallableResultOwnership {
    assert!(depth <= code.len(), "fixture register provenance is cyclic");
    for (index, instruction) in code[..before].iter().enumerate().rev() {
        match instruction {
            Instruction::Nat { dst, .. } if *dst == register => {
                return CallableResultOwnership::Scalar;
            }
            Instruction::NatBig { dst, .. }
            | Instruction::String { dst, .. }
            | Instruction::Ctor { dst, .. }
            | Instruction::Array { dst, .. }
            | Instruction::Closure { dst, .. }
                if *dst == register =>
            {
                return CallableResultOwnership::Owned;
            }
            Instruction::Copy { dst, src } | Instruction::Move { dst, src } if *dst == register => {
                return fixture_register_result(
                    parameter_ownership,
                    code,
                    index,
                    *src,
                    depth.saturating_add(1),
                );
            }
            Instruction::Intrinsic { dst, row, .. } if *dst == register => {
                return match row.as_str() {
                    "extern:Nat.add"
                    | "extern:Nat.sub"
                    | "extern:Nat.mul"
                    | "extern:Nat.div"
                    | "extern:Nat.gcd"
                    | "extern:Nat.land"
                    | "extern:Nat.lor"
                    | "extern:Nat.mod"
                    | "extern:Nat.pow"
                    | "extern:Nat.powMod"
                    | "extern:Nat.pred"
                    | "extern:Nat.log2"
                    | "extern:Nat.shiftLeft"
                    | "extern:Nat.shiftRight"
                    | "extern:Nat.xor"
                    | "extern:String.length"
                    | "extern:String.utf8ByteSize"
                    | "extern:Array.size" => CallableResultOwnership::OwnedOrScalar,
                    "extern:Nat.beq"
                    | "extern:Nat.ble"
                    | "extern:String.decEq"
                    | "extern:ST.Prim.Ref.ptrEq"
                    | "extern:ST.Prim.Ref.put"
                    | "extern:ST.Prim.Ref.set" => CallableResultOwnership::Scalar,
                    _ => CallableResultOwnership::Owned,
                };
            }
            Instruction::Call {
                dst,
                result_ownership,
                ..
            }
            | Instruction::Apply {
                dst,
                result_ownership,
                ..
            } if *dst == register => return *result_ownership,
            Instruction::CtorField { dst, .. } if *dst == register => {
                return CallableResultOwnership::Owned;
            }
            Instruction::CtorFieldDynamic { dst, .. } if *dst == register => {
                return CallableResultOwnership::Erased;
            }
            _ => {}
        }
    }
    parameter_ownership
        .get(usize::from(register.get()))
        .copied()
        .filter(|ownership| *ownership == ArgumentOwnership::Scalar)
        .map_or(CallableResultOwnership::Owned, |_| {
            CallableResultOwnership::Scalar
        })
}

fn contract_argument_ownership(row: &str, argument_count: usize) -> Vec<ArgumentOwnership> {
    let Some(generated) = EXTERN_ROWS.iter().find(|generated| generated.id == row) else {
        return vec![ArgumentOwnership::Borrowed; argument_count];
    };
    ExternOwnership::parse(generated.ownership)
        .expect("generated ownership grammar")
        .argument_ownership(argument_count)
        .expect("generated executable argument ownership")
        .into_iter()
        .map(|disposition| match disposition {
            ContractArgumentOwnership::Borrowed => ArgumentOwnership::Borrowed,
            ContractArgumentOwnership::Owned => ArgumentOwnership::Owned,
            ContractArgumentOwnership::Unique => ArgumentOwnership::Unique,
            ContractArgumentOwnership::Scalar => ArgumentOwnership::Scalar,
        })
        .collect()
}

fn contract_result_ownership(row: &str) -> ResultOwnership {
    let Some(generated) = EXTERN_ROWS.iter().find(|generated| generated.id == row) else {
        return ResultOwnership::Owned;
    };
    match ExternOwnership::parse(generated.ownership)
        .expect("generated ownership grammar")
        .result_ownership()
        .expect("generated executable result ownership")
    {
        ContractResultOwnership::Owned => ResultOwnership::Owned,
        ContractResultOwnership::Borrowed => ResultOwnership::Borrowed,
        ContractResultOwnership::Scalar => ResultOwnership::Scalar,
        ContractResultOwnership::RawObject => ResultOwnership::RawObject,
    }
}

fn intrinsic(dst: Register, row: &str, args: Vec<Register>) -> Instruction {
    let argument_ownership = contract_argument_ownership(row, args.len());
    Instruction::Intrinsic {
        dst,
        row: row.to_string(),
        args,
        argument_ownership,
        result_ownership: contract_result_ownership(row),
    }
}

fn boxed_scalar(dst: Register, bytes: Vec<u8>) -> Instruction {
    Instruction::Ctor {
        dst,
        tag: 0,
        fields: Vec::new(),
        scalar_bytes: bytes,
    }
}

fn float_operand(dst: Register, binary32: bool, value: f64) -> Instruction {
    boxed_scalar(
        dst,
        if binary32 {
            (value as f32).to_ne_bytes().to_vec()
        } else {
            value.to_ne_bytes().to_vec()
        },
    )
}

fn float_program(row: &str, mut inputs: Vec<Instruction>, boxed_result: bool) -> ValidatedProgram {
    let count = u16::try_from(inputs.len()).unwrap();
    inputs.push(intrinsic(r(count), row, (0..count).map(r).collect()));
    inputs.push(Instruction::Return { src: r(count) });
    validated(vec![function_with_callable_result(
        0,
        Vec::new(),
        if boxed_result {
            CallableResultOwnership::Owned
        } else {
            CallableResultOwnership::Scalar
        },
        count + 1,
        inputs,
    )])
}

fn run_float(row: &str, inputs: Vec<Instruction>, boxed_result: bool) -> Obj {
    returned(execute(
        &float_program(row, inputs, boxed_result),
        ExecutionLimits::default(),
        None,
    ))
    .value
}

fn float_contents(value: &Obj, binary32: bool) -> f64 {
    assert_eq!(value.header().tag, 0);
    assert_eq!(value.header().other, 0);
    if binary32 {
        f64::from(f32::from_bits(value.try_ctor_scalar_u32(0).unwrap()))
    } else {
        f64::from_bits(value.try_ctor_scalar_u64(0).unwrap())
    }
}

fn validated(functions: Vec<Function>) -> ValidatedProgram {
    validate(Program::new(fid(0), functions)).expect("fixture program is valid")
}

fn delayed_thunk_program(register_count: u16, body: Vec<Instruction>) -> ValidatedProgram {
    validated(vec![
        function(
            0,
            0,
            3,
            vec![
                Instruction::Closure {
                    dst: r(0),
                    function: fid(1),
                    captures: Vec::new(),
                    capture_ownership: Vec::new(),
                },
                intrinsic(r(1), "extern:Thunk.mk", vec![r(0)]),
                intrinsic(r(2), "extern:Thunk.get", vec![r(1)]),
                Instruction::Return { src: r(2) },
            ],
        ),
        function_with_ownership(1, vec![ArgumentOwnership::Scalar], register_count, body),
    ])
}

fn managerless_spawn_program(
    arity: u16,
    register_count: u16,
    body: Vec<Instruction>,
) -> ValidatedProgram {
    let parameter_ownership = (0..arity)
        .map(|index| {
            if index == 0 {
                ArgumentOwnership::Scalar
            } else {
                ArgumentOwnership::Borrowed
            }
        })
        .collect();
    validated(vec![
        function(
            0,
            0,
            4,
            vec![
                Instruction::Closure {
                    dst: r(0),
                    function: fid(1),
                    captures: Vec::new(),
                    capture_ownership: Vec::new(),
                },
                Instruction::Nat {
                    dst: r(1),
                    value: 0,
                },
                intrinsic(r(2), "extern:Task.spawn", vec![r(0), r(1)]),
                intrinsic(r(3), "extern:Task.get", vec![r(2)]),
                Instruction::Return { src: r(3) },
            ],
        ),
        function_with_ownership(1, parameter_ownership, register_count, body),
    ])
}

fn returned(outcome: Outcome<VmExit>) -> CompletedExecution {
    match outcome {
        Outcome::Complete(VmExit::Returned(completed)) => completed,
        other => panic!("expected a returned value, got {other:?}"),
    }
}

fn string_contents(value: &Obj) -> String {
    assert_eq!(value_kind(value), ValueKind::String);
    let (size, _, _, bytes) = value.string_view();
    assert!(size > 0);
    assert_eq!(bytes[size - 1], 0);
    std::str::from_utf8(&bytes[..size - 1])
        .expect("Marrow string is UTF-8")
        .to_string()
}

fn nat_limbs(value: &Obj) -> Vec<u64> {
    if value.is_scalar() {
        let value = value.unbox() as u64;
        return if value == 0 { Vec::new() } else { vec![value] };
    }
    assert_eq!(value_kind(value), ValueKind::Mpz);
    let (_, size, limbs) = value.mpz_view();
    assert!(size >= 0, "a Nat mpz cannot carry a negative sign");
    limbs.to_vec()
}

#[test]
fn canonical_flbc_artifact_decodes_validates_and_executes_without_a_shadow_value_domain() {
    let _guard = lock();
    let program = validated(vec![function(
        0,
        0,
        3,
        vec![
            Instruction::Nat {
                dst: r(0),
                value: 20,
            },
            Instruction::Nat {
                dst: r(1),
                value: 22,
            },
            intrinsic(r(2), "extern:Nat.add", vec![r(0), r(1)]),
            Instruction::Return { src: r(2) },
        ],
    )]);
    let bytes = encode_canonical(&program, CodecLimits::default()).expect("encode validated FLBC");
    let decoded =
        decode_canonical(&bytes, CodecLimits::default()).expect("decode and validate FLBC");
    let completed = returned(execute(&decoded, ExecutionLimits::default(), None));
    assert_eq!(completed.value.unbox(), 42);

    let mut trailing = bytes;
    trailing.push(0);
    assert!(
        decode_canonical(&trailing, CodecLimits::default()).is_err(),
        "a noncanonical artifact never reaches execute"
    );
}

#[test]
fn generated_nat_mul_and_sub_rows_execute_with_nat_semantics() {
    let _guard = lock();
    let arithmetic = validated(vec![function(
        0,
        0,
        5,
        vec![
            Instruction::Nat {
                dst: r(0),
                value: 9,
            },
            Instruction::Nat {
                dst: r(1),
                value: 5,
            },
            intrinsic(r(2), "extern:Nat.mul", vec![r(0), r(1)]),
            Instruction::Nat {
                dst: r(3),
                value: 3,
            },
            intrinsic(r(4), "extern:Nat.sub", vec![r(2), r(3)]),
            Instruction::Return { src: r(4) },
        ],
    )]);
    let completed = returned(execute(&arithmetic, ExecutionLimits::default(), None));
    assert_eq!(completed.value.unbox(), 42);

    let saturating_subtraction = validated(vec![function(
        0,
        0,
        3,
        vec![
            Instruction::Nat {
                dst: r(0),
                value: 2,
            },
            Instruction::Nat {
                dst: r(1),
                value: 5,
            },
            intrinsic(r(2), "extern:Nat.sub", vec![r(0), r(1)]),
            Instruction::Return { src: r(2) },
        ],
    )]);
    let completed = returned(execute(
        &saturating_subtraction,
        ExecutionLimits::default(),
        None,
    ));
    assert_eq!(completed.value.unbox(), 0);

    let wide_product = validated(vec![function(
        0,
        0,
        3,
        vec![
            Instruction::Nat {
                dst: r(0),
                value: u64::try_from(usize::MAX >> 1).expect("small Nat ceiling fits u64"),
            },
            Instruction::Nat {
                dst: r(1),
                value: 2,
            },
            intrinsic(r(2), "extern:Nat.mul", vec![r(0), r(1)]),
            Instruction::Return { src: r(2) },
        ],
    )]);
    let completed = returned(execute(&wide_product, ExecutionLimits::default(), None));
    assert_eq!(value_kind(&completed.value), ValueKind::Mpz);
    assert_eq!(
        nat_limbs(&completed.value),
        vec![(usize::MAX >> 1) as u64 * 2],
        "multiplication crosses the tagged-Nat ceiling without changing value"
    );
}

#[test]
fn generated_string_length_rows_distinguish_scalars_from_utf8_bytes() {
    let _guard = lock();
    for (row, expected) in [
        ("extern:String.length", 4),
        ("extern:String.utf8ByteSize", 5),
    ] {
        let program = validated(vec![function(
            0,
            0,
            2,
            vec![
                Instruction::String {
                    dst: r(0),
                    value: "βeta".to_string(),
                },
                intrinsic(r(1), row, vec![r(0)]),
                Instruction::Return { src: r(1) },
            ],
        )]);
        let completed = returned(execute(&program, ExecutionLimits::default(), None));
        assert_eq!(completed.value.unbox(), expected, "{row}");
    }
}

#[test]
fn arbitrary_precision_nat_constants_execute_and_stop_before_over_budget_boxing() {
    let _guard = lock();
    let program = validated(vec![function(
        0,
        0,
        1,
        vec![
            Instruction::NatBig {
                dst: r(0),
                limbs_le: vec![u64::MAX, 1],
            },
            Instruction::Return { src: r(0) },
        ],
    )]);

    shadow::enable();
    let stopped = execute(
        &program,
        ExecutionLimits {
            max_nat_magnitude_bytes: 8,
            ..ExecutionLimits::default()
        },
        None,
    );
    assert_eq!(stopped.authority(), Authority::NonAuthoritative);
    assert!(matches!(
        stopped,
        Outcome::Inconclusive(ref inconclusive)
            if matches!(
                inconclusive.cause,
                InconclusiveCause::ResourceExhausted { ref usage }
                    if usage.allowed == 8
                        && usage.observed == 16
                        && usage.reason == ResourceReason::Memory { limit_bytes: 8 }
            ) && inconclusive.progress.is_some()
    ));

    let completed = returned(execute(&program, ExecutionLimits::default(), None));
    assert_eq!(nat_limbs(&completed.value), vec![u64::MAX, 1]);
    drop(completed);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "Nat constant stop and recovery retain no mpz");
    assert!(events.iter().all(|event| {
        event.kind != shadow::EventKind::DoubleRelease
            && event.kind != shadow::EventKind::ForeignPointer
    }));
}

#[test]
fn generated_nat_rows_execute_reference_zero_and_bitwise_semantics() {
    let _guard = lock();
    for (row, input, expected) in [
        ("extern:Nat.pred", 0, 0),
        ("extern:Nat.pred", 9, 8),
        ("extern:Nat.log2", 0, 0),
        ("extern:Nat.log2", 1, 0),
        ("extern:Nat.log2", 7, 2),
        ("extern:Nat.log2", 8, 3),
    ] {
        let program = validated(vec![function(
            0,
            0,
            2,
            vec![
                Instruction::Nat {
                    dst: r(0),
                    value: input,
                },
                intrinsic(r(1), row, vec![r(0)]),
                Instruction::Return { src: r(1) },
            ],
        )]);
        let completed = returned(execute(&program, ExecutionLimits::default(), None));
        assert_eq!(completed.value.unbox(), expected, "{row} {input}");
    }

    for (row, left, right, expected) in [
        ("extern:Nat.div", 20, 6, 3),
        ("extern:Nat.div", 5, 0, 0),
        ("extern:Nat.mod", 20, 6, 2),
        ("extern:Nat.mod", 5, 0, 5),
        ("extern:Nat.gcd", 48, 18, 6),
        ("extern:Nat.gcd", 0, 5, 5),
        ("extern:Nat.land", 0b1100, 0b1010, 0b1000),
        ("extern:Nat.lor", 0b1100, 0b1010, 0b1110),
        ("extern:Nat.xor", 0b1100, 0b1010, 0b0110),
        ("extern:Nat.pow", 3, 4, 81),
        ("extern:Nat.pow", 0, 0, 1),
        (
            "extern:Nat.pow",
            0,
            u64::try_from(usize::MAX >> 1).expect("small Nat ceiling fits u64"),
            0,
        ),
        (
            "extern:Nat.pow",
            1,
            u64::try_from(usize::MAX >> 1).expect("small Nat ceiling fits u64"),
            1,
        ),
        ("extern:Nat.shiftLeft", 7, 3, 56),
        (
            "extern:Nat.shiftLeft",
            1,
            u64::from(usize::BITS.saturating_sub(2)),
            1usize
                .checked_shl(usize::BITS.saturating_sub(2))
                .expect("1 << (BITS-2) fits the small Nat ceiling"),
        ),
        (
            "extern:Nat.shiftLeft",
            0,
            u64::try_from(usize::MAX >> 1).expect("small Nat ceiling fits u64"),
            0,
        ),
        ("extern:Nat.shiftRight", 56, 3, 7),
        ("extern:Nat.shiftRight", 56, u64::from(usize::BITS), 0),
    ] {
        let program = validated(vec![function(
            0,
            0,
            3,
            vec![
                Instruction::Nat {
                    dst: r(0),
                    value: left,
                },
                Instruction::Nat {
                    dst: r(1),
                    value: right,
                },
                intrinsic(r(2), row, vec![r(0), r(1)]),
                Instruction::Return { src: r(2) },
            ],
        )]);
        let completed = returned(execute(&program, ExecutionLimits::default(), None));
        assert_eq!(completed.value.unbox(), expected, "{row} {left} {right}");
    }

    for row in ["extern:Nat.pow", "extern:Nat.shiftLeft"] {
        let input = (usize::MAX >> 1) as u64;
        let program = validated(vec![function(
            0,
            0,
            3,
            vec![
                Instruction::Nat {
                    dst: r(0),
                    value: input,
                },
                Instruction::Nat {
                    dst: r(1),
                    value: 2,
                },
                intrinsic(r(2), row, vec![r(0), r(1)]),
                Instruction::Return { src: r(2) },
            ],
        )]);
        let completed = returned(execute(&program, ExecutionLimits::default(), None));
        let expected = if row == "extern:Nat.pow" {
            u128::from(input) * u128::from(input)
        } else {
            u128::from(input) << 2
        };
        let mut expected_limbs = vec![expected as u64, (expected >> 64) as u64];
        while expected_limbs.last() == Some(&0) {
            expected_limbs.pop();
        }
        assert_eq!(value_kind(&completed.value), ValueKind::Mpz, "{row}");
        assert_eq!(nat_limbs(&completed.value), expected_limbs, "{row}");
    }

    for (value, amount) in [
        (2_u64, u64::from(usize::BITS.saturating_sub(1))),
        (1_u64, u64::from(usize::BITS.saturating_sub(1))),
        (2_u64, u64::from(usize::BITS)),
    ] {
        let program = validated(vec![function(
            0,
            0,
            3,
            vec![
                Instruction::Nat { dst: r(0), value },
                Instruction::Nat {
                    dst: r(1),
                    value: amount,
                },
                intrinsic(r(2), "extern:Nat.shiftLeft", vec![r(0), r(1)]),
                Instruction::Return { src: r(2) },
            ],
        )]);
        let completed = returned(execute(&program, ExecutionLimits::default(), None));
        let expected = u128::from(value) << amount;
        let mut expected_limbs = vec![expected as u64, (expected >> 64) as u64];
        while expected_limbs.last() == Some(&0) {
            expected_limbs.pop();
        }
        assert_eq!(nat_limbs(&completed.value), expected_limbs);
    }

    let growth = validated(vec![function(
        0,
        0,
        3,
        vec![
            Instruction::Nat {
                dst: r(0),
                value: 1,
            },
            Instruction::Nat {
                dst: r(1),
                value: 64,
            },
            intrinsic(r(2), "extern:Nat.shiftLeft", vec![r(0), r(1)]),
            Instruction::Return { src: r(2) },
        ],
    )]);
    shadow::enable();
    let stopped = execute(
        &growth,
        ExecutionLimits {
            max_nat_magnitude_bytes: 8,
            ..ExecutionLimits::default()
        },
        None,
    );
    assert_eq!(stopped.authority(), Authority::NonAuthoritative);
    assert!(matches!(
        stopped,
        Outcome::Inconclusive(ref inconclusive)
            if matches!(
                inconclusive.cause,
                InconclusiveCause::ResourceExhausted { ref usage }
                    if usage.allowed == 8
                        && usage.observed == 16
                        && usage.reason == ResourceReason::Memory { limit_bytes: 8 }
            ) && inconclusive.progress.is_some()
    ));
    let completed = returned(execute(&growth, ExecutionLimits::default(), None));
    assert_eq!(nat_limbs(&completed.value), vec![0, 1]);
    drop(completed);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "Nat magnitude stop and recovery retain no mpz");
    assert!(events.iter().all(|event| {
        event.kind != shadow::EventKind::DoubleRelease
            && event.kind != shadow::EventKind::ForeignPointer
    }));
}

#[test]
fn generated_nat_rows_consume_mpz_operands_without_narrowing() {
    let _guard = lock();
    let program = validated(vec![function(
        0,
        0,
        20,
        vec![
            Instruction::Nat {
                dst: r(0),
                value: 1,
            },
            Instruction::Nat {
                dst: r(1),
                value: 80,
            },
            intrinsic(r(2), "extern:Nat.shiftLeft", vec![r(0), r(1)]),
            Instruction::Nat {
                dst: r(3),
                value: 3,
            },
            Instruction::Nat {
                dst: r(4),
                value: 2,
            },
            intrinsic(r(5), "extern:Nat.add", vec![r(2), r(3)]),
            intrinsic(r(6), "extern:Nat.sub", vec![r(5), r(3)]),
            intrinsic(r(7), "extern:Nat.div", vec![r(5), r(4)]),
            intrinsic(r(8), "extern:Nat.mod", vec![r(5), r(4)]),
            intrinsic(r(9), "extern:Nat.gcd", vec![r(5), r(2)]),
            intrinsic(r(10), "extern:Nat.land", vec![r(5), r(2)]),
            intrinsic(r(11), "extern:Nat.lor", vec![r(5), r(2)]),
            intrinsic(r(12), "extern:Nat.xor", vec![r(5), r(2)]),
            intrinsic(r(13), "extern:Nat.pred", vec![r(5)]),
            intrinsic(r(14), "extern:Nat.log2", vec![r(5)]),
            intrinsic(r(15), "extern:Nat.shiftRight", vec![r(5), r(1)]),
            intrinsic(r(16), "extern:Nat.beq", vec![r(10), r(2)]),
            intrinsic(r(17), "extern:Nat.ble", vec![r(2), r(5)]),
            Instruction::Array {
                dst: r(18),
                items: (5..=17).map(r).collect(),
            },
            Instruction::Return { src: r(18) },
        ],
    )]);

    let completed = returned(execute(&program, ExecutionLimits::default(), None));
    let results = (0..13)
        .map(|index| nat_limbs(&completed.value.array_child(index)))
        .collect::<Vec<_>>();
    assert_eq!(
        results,
        vec![
            vec![3, 1 << 16],
            vec![0, 1 << 16],
            vec![1, 1 << 15],
            vec![1],
            vec![1],
            vec![0, 1 << 16],
            vec![3, 1 << 16],
            vec![3],
            vec![2, 1 << 16],
            vec![80],
            vec![1],
            vec![1],
            vec![1],
        ]
    );
}

#[test]
fn callable_nat_result_accepts_scalar_or_mpz_but_scalar_contract_refuses_mpz() {
    let _guard = lock();
    let wide_body = vec![
        Instruction::Nat {
            dst: r(0),
            value: 1,
        },
        Instruction::Nat {
            dst: r(1),
            value: 64,
        },
        intrinsic(r(2), "extern:Nat.shiftLeft", vec![r(0), r(1)]),
        Instruction::Return { src: r(2) },
    ];
    let through_call = validated(vec![
        function(
            0,
            0,
            1,
            vec![
                Instruction::Call {
                    dst: r(0),
                    function: fid(1),
                    args: Vec::new(),
                    argument_ownership: Vec::new(),
                    result_ownership: CallableResultOwnership::OwnedOrScalar,
                },
                Instruction::Return { src: r(0) },
            ],
        ),
        function_with_callable_result(
            1,
            Vec::new(),
            CallableResultOwnership::OwnedOrScalar,
            3,
            wide_body.clone(),
        ),
    ]);
    let completed = returned(execute(&through_call, ExecutionLimits::default(), None));
    assert_eq!(nat_limbs(&completed.value), vec![0, 1]);

    let scalar_union = validated(vec![function_with_callable_result(
        0,
        Vec::new(),
        CallableResultOwnership::OwnedOrScalar,
        1,
        vec![
            Instruction::Nat {
                dst: r(0),
                value: 7,
            },
            Instruction::Return { src: r(0) },
        ],
    )]);
    assert_eq!(
        returned(execute(&scalar_union, ExecutionLimits::default(), None))
            .value
            .unbox(),
        7
    );

    let falsely_scalar = validated(vec![function_with_callable_result(
        0,
        Vec::new(),
        CallableResultOwnership::Scalar,
        3,
        wide_body,
    )]);
    assert!(matches!(
        execute(&falsely_scalar, ExecutionLimits::default(), None),
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::CallableResultKind {
                function,
                expected: CallableResultOwnership::Scalar,
                actual: ValueKind::Mpz,
            },
            ..
        }) if function == fid(0)
    ));

    // The union is Nat's ABI, not "any object". A String must not ride
    // home as a Nat just because OwnedOrScalar exists.
    let string_as_nat = validated(vec![function_with_callable_result(
        0,
        Vec::new(),
        CallableResultOwnership::OwnedOrScalar,
        1,
        vec![
            Instruction::String {
                dst: r(0),
                value: "not-a-nat".to_string(),
            },
            Instruction::Return { src: r(0) },
        ],
    )]);
    assert!(matches!(
        execute(&string_as_nat, ExecutionLimits::default(), None),
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::CallableResultKind {
                function,
                expected: CallableResultOwnership::OwnedOrScalar,
                actual: ValueKind::String,
            },
            ..
        }) if function == fid(0)
    ));
}

#[test]
fn erased_callable_results_transfer_through_calls_and_terminal_replay() {
    let _guard = lock();
    for kind in ["scalar", "mpz", "negative-mpz", "string", "constructor"] {
        for dynamic in [false, true] {
            for terminal in [false, true] {
                let mut code = vec![Instruction::String {
                    dst: r(1),
                    value: "owned-child".to_string(),
                }];
                match kind {
                    "scalar" => code.push(Instruction::Nat {
                        dst: r(0),
                        value: 42,
                    }),
                    "mpz" | "negative-mpz" => {
                        code.push(Instruction::NatBig {
                            dst: r(0),
                            limbs_le: vec![0, 1],
                        });
                        if kind == "negative-mpz" {
                            code.push(intrinsic(r(0), "extern:Int.neg", vec![r(0)]));
                        }
                    }
                    "string" => code.push(Instruction::String {
                        dst: r(0),
                        value: "erased-string".to_string(),
                    }),
                    "constructor" => code.push(Instruction::Ctor {
                        dst: r(0),
                        tag: 3,
                        fields: vec![r(1)],
                        scalar_bytes: Vec::new(),
                    }),
                    _ => unreachable!(),
                }
                if dynamic {
                    code.push(Instruction::Closure {
                        dst: r(2),
                        function: fid(1),
                        captures: Vec::new(),
                        capture_ownership: Vec::new(),
                    });
                }
                let args = vec![r(0)];
                let argument_ownership = vec![ArgumentOwnership::Owned];
                let result_ownership = CallableResultOwnership::Erased;
                code.push(match (dynamic, terminal) {
                    (false, false) => Instruction::Call {
                        dst: r(3),
                        function: fid(1),
                        args,
                        argument_ownership,
                        result_ownership,
                    },
                    (true, false) => Instruction::Apply {
                        dst: r(3),
                        closure: r(2),
                        args,
                        argument_ownership,
                        result_ownership,
                    },
                    (false, true) => Instruction::TailCall {
                        function: fid(1),
                        args,
                        argument_ownership,
                        result_ownership,
                    },
                    (true, true) => Instruction::TailApply {
                        closure: r(2),
                        args,
                        argument_ownership,
                        result_ownership,
                    },
                });
                if !terminal {
                    code.push(Instruction::Return { src: r(3) });
                }
                let source = validated(vec![
                    function_with_callable_result(0, Vec::new(), result_ownership, 4, code),
                    function_with_callable_result(
                        1,
                        vec![ArgumentOwnership::Owned],
                        result_ownership,
                        1,
                        vec![Instruction::Return { src: r(0) }],
                    ),
                ]);
                let owned = insert_ownership(&source, OwnershipLimits::default())
                    .expect("erased values have a checked transfer graph");
                assert!(owned.witness().canonical_text().contains("result=erased"));
                let bytes = encode_canonical(owned.program(), CodecLimits::default()).unwrap();
                let decoded = decode_canonical(&bytes, CodecLimits::default()).unwrap();
                assert!(decoded.functions().iter().all(|function| {
                    function.result_ownership == CallableResultOwnership::Erased
                }));
                let replay = validate_ownership_candidate(
                    &source,
                    decoded,
                    owned.witness().clone(),
                    OwnershipLimits::default(),
                )
                .expect("canonical replay independently validates erased transfers");
                shadow::enable();
                for program in [&source, replay.program()] {
                    let completed = returned(execute(
                        program,
                        ExecutionLimits {
                            max_stack_depth: if terminal { 1 } else { 2 },
                            ..ExecutionLimits::default()
                        },
                        None,
                    ));
                    assert_eq!(
                        completed.usage.peak_stack_depth,
                        if terminal { 1 } else { 2 }
                    );
                    match kind {
                        "scalar" => assert_eq!(completed.value.unbox(), 42),
                        "mpz" => assert_eq!(nat_limbs(&completed.value), vec![0, 1]),
                        "negative-mpz" => {
                            let (_, size, limbs) = completed.value.mpz_view();
                            assert!(size < 0);
                            assert_eq!(limbs, &[0, 1]);
                        }
                        "string" => assert_eq!(string_contents(&completed.value), "erased-string"),
                        "constructor" => {
                            assert_eq!(value_kind(&completed.value), ValueKind::Ctor(3));
                            assert_eq!(
                                string_contents(&completed.value.ctor_child(0)),
                                "owned-child"
                            );
                        }
                        _ => unreachable!(),
                    }
                }
                let (events, live) = shadow::disable_and_drain();
                assert_eq!(live, 0, "{kind}, dynamic={dynamic}, terminal={terminal}");
                assert!(events.iter().all(|event| !matches!(
                    event.kind,
                    shadow::EventKind::DoubleRelease | shadow::EventKind::ForeignPointer
                )));
            }
        }
    }
}

fn erased_overapplication(
    terminal: bool,
    final_result: CallableResultOwnership,
    final_argument: ArgumentOwnership,
) -> ValidatedProgram {
    let mut code = vec![
        Instruction::String {
            dst: r(0),
            value: "erased-overapplication".to_string(),
        },
        Instruction::Nat {
            dst: r(1),
            value: 20,
        },
        Instruction::Nat {
            dst: r(2),
            value: 22,
        },
        Instruction::Closure {
            dst: r(3),
            function: fid(1),
            captures: Vec::new(),
            capture_ownership: Vec::new(),
        },
    ];
    let args = vec![r(0), r(1), r(2)];
    let argument_ownership = vec![
        ArgumentOwnership::Owned,
        ArgumentOwnership::Borrowed,
        ArgumentOwnership::Borrowed,
    ];
    code.push(if terminal {
        Instruction::TailApply {
            closure: r(3),
            args,
            argument_ownership,
            result_ownership: CallableResultOwnership::Erased,
        }
    } else {
        Instruction::Apply {
            dst: r(4),
            closure: r(3),
            args,
            argument_ownership,
            result_ownership: CallableResultOwnership::Erased,
        }
    });
    if !terminal {
        code.push(Instruction::Return { src: r(4) });
    }
    validated(vec![
        function_with_callable_result(0, Vec::new(), CallableResultOwnership::Erased, 5, code),
        function_with_callable_result(
            1,
            vec![ArgumentOwnership::Owned],
            CallableResultOwnership::Erased,
            2,
            vec![
                Instruction::Closure {
                    dst: r(1),
                    function: fid(2),
                    captures: vec![r(0)],
                    capture_ownership: vec![ArgumentOwnership::Owned],
                },
                Instruction::Return { src: r(1) },
            ],
        ),
        function_with_callable_result(
            2,
            vec![ArgumentOwnership::Owned, ArgumentOwnership::Borrowed],
            CallableResultOwnership::Erased,
            3,
            vec![
                Instruction::Closure {
                    dst: r(2),
                    function: fid(3),
                    captures: vec![r(0), r(1)],
                    capture_ownership: vec![ArgumentOwnership::Owned, ArgumentOwnership::Borrowed],
                },
                Instruction::Return { src: r(2) },
            ],
        ),
        function_with_callable_result(
            3,
            vec![
                ArgumentOwnership::Owned,
                ArgumentOwnership::Borrowed,
                final_argument,
            ],
            final_result,
            5,
            vec![
                intrinsic(r(3), "extern:Nat.add", vec![r(1), r(2)]),
                Instruction::Ctor {
                    dst: r(4),
                    tag: 3,
                    fields: vec![r(0), r(3)],
                    scalar_bytes: Vec::new(),
                },
                Instruction::Return { src: r(4) },
            ],
        ),
    ])
}

#[test]
fn erased_overapplication_transfers_captures_and_checks_every_returned_closure() {
    let _guard = lock();
    for terminal in [false, true] {
        let source = erased_overapplication(
            terminal,
            CallableResultOwnership::Erased,
            ArgumentOwnership::Borrowed,
        );
        let owned = insert_ownership(&source, OwnershipLimits::default()).unwrap();
        let bytes = encode_canonical(owned.program(), CodecLimits::default()).unwrap();
        let decoded = decode_canonical(&bytes, CodecLimits::default()).unwrap();
        let replay = validate_ownership_candidate(
            &source,
            decoded,
            owned.witness().clone(),
            OwnershipLimits::default(),
        )
        .unwrap();
        for program in [&source, replay.program()] {
            shadow::enable();
            let completed = returned(execute(program, ExecutionLimits::default(), None));
            assert_eq!(value_kind(&completed.value), ValueKind::Ctor(3));
            assert_eq!(
                string_contents(&completed.value.ctor_child(0)),
                "erased-overapplication"
            );
            assert_eq!(completed.value.ctor_child(1).unbox(), 42);
            assert_eq!(completed.usage.peak_stack_depth, 2);
            let expected_usage = completed.usage;
            drop(completed);

            let mut caches = InlineCaches::try_new(8).unwrap();
            for _ in 0..2 {
                let cached = returned(execute_cached(
                    program,
                    ExecutionLimits::default(),
                    None,
                    cache_context(1, 11, Mode::Sound),
                    &mut caches,
                ));
                assert_eq!(cached.usage, expected_usage);
                assert_eq!(value_kind(&cached.value), ValueKind::Ctor(3));
                assert_eq!(
                    string_contents(&cached.value.ctor_child(0)),
                    "erased-overapplication"
                );
                assert_eq!(cached.value.ctor_child(1).unbox(), 42);
            }
            assert!(caches.stats().hits > 0);
            let (events, live) = shadow::disable_and_drain();
            assert_eq!(live, 0, "erased overapplication releases captures");
            assert!(events.iter().all(|event| !matches!(
                event.kind,
                shadow::EventKind::DoubleRelease | shadow::EventKind::ForeignPointer
            )));

            for max_steps in 0..expected_usage.steps {
                shadow::enable();
                assert!(matches!(
                    execute(
                        program,
                        ExecutionLimits {
                            max_steps,
                            ..ExecutionLimits::default()
                        },
                        None,
                    ),
                    Outcome::Inconclusive(_)
                ));
                let (events, live) = shadow::disable_and_drain();
                assert_eq!(live, 0, "terminal={terminal}, max_steps={max_steps}");
                assert!(events.iter().all(|event| !matches!(
                    event.kind,
                    shadow::EventKind::DoubleRelease | shadow::EventKind::ForeignPointer
                )));
            }
            shadow::enable();
            assert!(matches!(
                execute(
                    program,
                    ExecutionLimits {
                        max_stack_depth: 1,
                        ..ExecutionLimits::default()
                    },
                    None,
                ),
                Outcome::Inconclusive(_)
            ));
            let (events, live) = shadow::disable_and_drain();
            assert_eq!(live, 0, "stack exhaustion releases pending arguments");
            assert!(events.iter().all(|event| !matches!(
                event.kind,
                shadow::EventKind::DoubleRelease | shadow::EventKind::ForeignPointer
            )));
        }
    }
}

#[test]
fn erased_overapplication_preserves_the_final_argument_and_result_contracts() {
    let _guard = lock();
    for terminal in [false, true] {
        for (final_result, final_argument) in [
            (CallableResultOwnership::Owned, ArgumentOwnership::Borrowed),
            (CallableResultOwnership::Erased, ArgumentOwnership::Owned),
        ] {
            let source = erased_overapplication(terminal, final_result, final_argument);
            let owned = insert_ownership(&source, OwnershipLimits::default()).unwrap();
            let bytes = encode_canonical(owned.program(), CodecLimits::default()).unwrap();
            let replay = decode_canonical(&bytes, CodecLimits::default()).unwrap();
            shadow::enable();
            for program in [&source, &replay] {
                let outcome = execute(program, ExecutionLimits::default(), None);
                if final_result == CallableResultOwnership::Owned {
                    assert!(matches!(outcome, Outcome::Complete(VmExit::Refused {
                        refusal: VmRefusal::ApplyResultOwnershipMismatch {
                            function,
                            expected: CallableResultOwnership::Owned,
                            actual: CallableResultOwnership::Erased,
                        }, ..
                    }) if function == fid(3)));
                } else {
                    assert!(matches!(outcome, Outcome::Complete(VmExit::Refused {
                        refusal: VmRefusal::ApplyOwnershipMismatch {
                            function,
                            argument: 0,
                            expected: ArgumentOwnership::Owned,
                            actual: ArgumentOwnership::Borrowed,
                        }, ..
                    }) if function == fid(3)));
                }
            }
            let (events, live) = shadow::disable_and_drain();
            assert_eq!(
                live, 0,
                "later contract refusal releases captures and arguments"
            );
            assert!(events.iter().all(|event| !matches!(
                event.kind,
                shadow::EventKind::DoubleRelease | shadow::EventKind::ForeignPointer
            )));
        }
    }
}

#[test]
fn erased_dynamic_contracts_refuse_mismatches_and_noncallable_overapplication() {
    let _guard = lock();
    for terminal in [false, true] {
        for (callee_result, call_result, extra_argument, expected, actual) in [
            (
                CallableResultOwnership::Erased,
                CallableResultOwnership::Owned,
                false,
                CallableResultOwnership::Erased,
                CallableResultOwnership::Owned,
            ),
            (
                CallableResultOwnership::Owned,
                CallableResultOwnership::Erased,
                false,
                CallableResultOwnership::Owned,
                CallableResultOwnership::Erased,
            ),
            (
                CallableResultOwnership::OwnedOrScalar,
                CallableResultOwnership::Erased,
                false,
                CallableResultOwnership::OwnedOrScalar,
                CallableResultOwnership::Erased,
            ),
            (
                CallableResultOwnership::Erased,
                CallableResultOwnership::Erased,
                true,
                CallableResultOwnership::Owned,
                CallableResultOwnership::Erased,
            ),
        ] {
            let mut code = vec![
                Instruction::String {
                    dst: r(0),
                    value: "retained-on-refusal".to_string(),
                },
                Instruction::Closure {
                    dst: r(1),
                    function: fid(1),
                    captures: Vec::new(),
                    capture_ownership: Vec::new(),
                },
            ];
            let mut args = vec![r(0)];
            let mut argument_ownership = vec![ArgumentOwnership::Owned];
            if extra_argument {
                code.push(Instruction::String {
                    dst: r(2),
                    value: "extra-owned-argument".to_string(),
                });
                args.push(r(2));
                argument_ownership.push(ArgumentOwnership::Owned);
            }
            code.push(if terminal {
                Instruction::TailApply {
                    closure: r(1),
                    args,
                    argument_ownership,
                    result_ownership: call_result,
                }
            } else {
                Instruction::Apply {
                    dst: r(3),
                    closure: r(1),
                    args,
                    argument_ownership,
                    result_ownership: call_result,
                }
            });
            if !terminal {
                code.push(Instruction::Return { src: r(3) });
            }
            let source = validated(vec![
                function_with_callable_result(0, Vec::new(), call_result, 4, code),
                function_with_callable_result(
                    1,
                    vec![ArgumentOwnership::Owned],
                    callee_result,
                    1,
                    vec![Instruction::Return { src: r(0) }],
                ),
            ]);
            let owned = insert_ownership(&source, OwnershipLimits::default()).unwrap();
            let bytes = encode_canonical(owned.program(), CodecLimits::default()).unwrap();
            let replay = decode_canonical(&bytes, CodecLimits::default()).unwrap();
            shadow::enable();
            for program in [&source, &replay] {
                let outcome = execute(program, ExecutionLimits::default(), None);
                if extra_argument {
                    assert!(matches!(
                        outcome,
                        Outcome::Complete(VmExit::Refused {
                            refusal: VmRefusal::TypeMismatch {
                                operation: "apply",
                                argument: 0,
                                expected: "Golem closure",
                                actual: ValueKind::String,
                            },
                            ..
                        })
                    ));
                } else {
                    assert!(matches!(outcome,
                        Outcome::Complete(VmExit::Refused {
                            refusal: VmRefusal::ApplyResultOwnershipMismatch {
                                function, expected: got_expected, actual: got_actual,
                            }, ..
                        }) if function == fid(1)
                            && got_expected == expected && got_actual == actual
                    ));
                }
            }
            let (events, live) = shadow::disable_and_drain();
            assert_eq!(
                live, 0,
                "dynamic result refusal releases untransferred operands"
            );
            assert!(events.iter().all(|event| !matches!(
                event.kind,
                shadow::EventKind::DoubleRelease | shadow::EventKind::ForeignPointer
            )));
        }
    }
}

#[test]
fn erased_partial_applications_transfer_owned_captures_through_stages_and_replay() {
    let _guard = lock();
    for mode in ["full", "partial", "staged"] {
        for terminal in [false, true] {
            let mut code = vec![
                Instruction::String {
                    dst: r(0),
                    value: "erased-capture".to_string(),
                },
                Instruction::Nat {
                    dst: r(1),
                    value: 20,
                },
                Instruction::Nat {
                    dst: r(2),
                    value: 22,
                },
                Instruction::Closure {
                    dst: r(3),
                    function: fid(1),
                    captures: Vec::new(),
                    capture_ownership: Vec::new(),
                },
            ];
            let (closure, args, argument_ownership) = if mode == "staged" {
                code.extend([
                    Instruction::Apply {
                        dst: r(4),
                        closure: r(3),
                        args: vec![r(0)],
                        argument_ownership: vec![ArgumentOwnership::Owned],
                        result_ownership: CallableResultOwnership::Erased,
                    },
                    Instruction::Apply {
                        dst: r(5),
                        closure: r(4),
                        args: vec![r(1)],
                        argument_ownership: vec![ArgumentOwnership::Borrowed],
                        result_ownership: CallableResultOwnership::Erased,
                    },
                    Instruction::Apply {
                        dst: r(6),
                        closure: r(5),
                        args: vec![r(2)],
                        argument_ownership: vec![ArgumentOwnership::Borrowed],
                        result_ownership: CallableResultOwnership::Erased,
                    },
                ]);
                // Reusing the partial closure transfers another owned handle
                // to the same captured value; the first result stays alive.
                (r(5), vec![r(2)], vec![ArgumentOwnership::Borrowed])
            } else if mode == "partial" {
                (r(3), vec![r(0)], vec![ArgumentOwnership::Owned])
            } else {
                (
                    r(3),
                    vec![r(0), r(1), r(2)],
                    vec![
                        ArgumentOwnership::Owned,
                        ArgumentOwnership::Borrowed,
                        ArgumentOwnership::Borrowed,
                    ],
                )
            };
            code.push(if terminal {
                Instruction::TailApply {
                    closure,
                    args,
                    argument_ownership,
                    result_ownership: CallableResultOwnership::Erased,
                }
            } else {
                Instruction::Apply {
                    dst: r(7),
                    closure,
                    args,
                    argument_ownership,
                    result_ownership: CallableResultOwnership::Erased,
                }
            });
            if !terminal {
                code.push(Instruction::Return { src: r(7) });
            }
            let source = validated(vec![
                function_with_callable_result(
                    0,
                    Vec::new(),
                    CallableResultOwnership::Erased,
                    8,
                    code,
                ),
                function_with_callable_result(
                    1,
                    vec![
                        ArgumentOwnership::Owned,
                        ArgumentOwnership::Borrowed,
                        ArgumentOwnership::Borrowed,
                    ],
                    CallableResultOwnership::Erased,
                    3,
                    vec![Instruction::Return { src: r(0) }],
                ),
            ]);
            let owned = insert_ownership(&source, OwnershipLimits::default()).unwrap();
            let bytes = encode_canonical(owned.program(), CodecLimits::default()).unwrap();
            let decoded = decode_canonical(&bytes, CodecLimits::default()).unwrap();
            let replay = validate_ownership_candidate(
                &source,
                decoded,
                owned.witness().clone(),
                OwnershipLimits::default(),
            )
            .unwrap();
            shadow::enable();
            for program in [&source, replay.program()] {
                let completed = returned(execute(program, ExecutionLimits::default(), None));
                if mode == "partial" {
                    let (arity, captures) = completed.value.closure_shell_parts().unwrap();
                    assert_eq!(arity, 4);
                    assert_eq!(captures.len(), 2);
                    assert_eq!(captures[0].unbox(), 1);
                    assert_eq!(string_contents(&captures[1]), "erased-capture");
                    assert_eq!(completed.usage.peak_stack_depth, 1);
                } else {
                    assert_eq!(string_contents(&completed.value), "erased-capture");
                }
            }
            let (events, live) = shadow::disable_and_drain();
            assert_eq!(live, 0, "{mode}, terminal={terminal}");
            assert!(events.iter().all(|event| !matches!(
                event.kind,
                shadow::EventKind::DoubleRelease | shadow::EventKind::ForeignPointer
            )));
        }
    }
}

#[test]
fn erased_partial_applications_preserve_typed_contracts_and_unique_capture_refusal() {
    let _guard = lock();
    for (callee_result, call_result, argument) in [
        (
            CallableResultOwnership::Owned,
            CallableResultOwnership::Erased,
            ArgumentOwnership::Owned,
        ),
        (
            CallableResultOwnership::Erased,
            CallableResultOwnership::Scalar,
            ArgumentOwnership::Owned,
        ),
        (
            CallableResultOwnership::Erased,
            CallableResultOwnership::OwnedOrScalar,
            ArgumentOwnership::Owned,
        ),
        (
            CallableResultOwnership::Erased,
            CallableResultOwnership::Erased,
            ArgumentOwnership::Unique,
        ),
    ] {
        let source = validated(vec![
            function_with_callable_result(
                0,
                Vec::new(),
                call_result,
                3,
                vec![
                    Instruction::String {
                        dst: r(0),
                        value: "refused-erased-capture".to_string(),
                    },
                    Instruction::Closure {
                        dst: r(1),
                        function: fid(1),
                        captures: Vec::new(),
                        capture_ownership: Vec::new(),
                    },
                    Instruction::Apply {
                        dst: r(2),
                        closure: r(1),
                        args: vec![r(0)],
                        argument_ownership: vec![argument],
                        result_ownership: call_result,
                    },
                    Instruction::Return { src: r(2) },
                ],
            ),
            function_with_callable_result(
                1,
                vec![argument, ArgumentOwnership::Borrowed],
                callee_result,
                2,
                vec![Instruction::Return { src: r(0) }],
            ),
        ]);
        let owned = insert_ownership(&source, OwnershipLimits::default()).unwrap();
        let bytes = encode_canonical(owned.program(), CodecLimits::default()).unwrap();
        let replay = decode_canonical(&bytes, CodecLimits::default()).unwrap();
        shadow::enable();
        for program in [&source, &replay] {
            let outcome = execute(program, ExecutionLimits::default(), None);
            if argument == ArgumentOwnership::Unique {
                assert!(matches!(outcome, Outcome::Complete(VmExit::Refused {
                    refusal: VmRefusal::ApplyUniquePartial { function, argument: 0 }, ..
                }) if function == fid(1)));
            } else {
                assert!(matches!(outcome, Outcome::Complete(VmExit::Refused {
                    refusal: VmRefusal::ApplyResultOwnershipMismatch {
                        function, expected: CallableResultOwnership::Owned, actual,
                    }, ..
                }) if function == fid(1) && actual == call_result));
            }
        }
        let (events, live) = shadow::disable_and_drain();
        assert_eq!(live, 0, "refused partial application retains no captures");
        assert!(events.iter().all(|event| !matches!(
            event.kind,
            shadow::EventKind::DoubleRelease | shadow::EventKind::ForeignPointer
        )));
    }
}

#[test]
fn nat_callable_union_still_refuses_strings_and_negative_mpz() {
    let _guard = lock();
    for negative_mpz in [false, true] {
        let mut code = if negative_mpz {
            vec![
                Instruction::NatBig {
                    dst: r(0),
                    limbs_le: vec![0, 1],
                },
                intrinsic(r(1), "extern:Int.neg", vec![r(0)]),
            ]
        } else {
            vec![Instruction::String {
                dst: r(1),
                value: "not-a-nat".to_string(),
            }]
        };
        code.push(Instruction::Return { src: r(1) });
        let source = validated(vec![function_with_callable_result(
            0,
            Vec::new(),
            CallableResultOwnership::OwnedOrScalar,
            2,
            code,
        )]);
        let expected_kind = if negative_mpz {
            ValueKind::Mpz
        } else {
            ValueKind::String
        };
        shadow::enable();
        assert!(matches!(execute(&source, ExecutionLimits::default(), None),
            Outcome::Complete(VmExit::Refused {
                refusal: VmRefusal::CallableResultKind {
                    function, expected: CallableResultOwnership::OwnedOrScalar, actual,
                }, ..
            }) if function == fid(0) && actual == expected_kind
        ));
        let (events, live) = shadow::disable_and_drain();
        assert_eq!(live, 0, "Nat result refusal releases non-Nat objects");
        assert!(events.iter().all(|event| !matches!(
            event.kind,
            shadow::EventKind::DoubleRelease | shadow::EventKind::ForeignPointer
        )));
    }
}

#[test]
fn generated_bool_comparison_rows_execute_on_scalar_and_string_values() {
    let _guard = lock();
    for (row, left, right, expected) in [
        ("extern:Nat.beq", 42, 42, 1),
        ("extern:Nat.beq", 42, 41, 0),
        ("extern:Nat.ble", 41, 42, 1),
        ("extern:Nat.ble", 43, 42, 0),
    ] {
        let program = validated(vec![function(
            0,
            0,
            3,
            vec![
                Instruction::Nat {
                    dst: r(0),
                    value: left,
                },
                Instruction::Nat {
                    dst: r(1),
                    value: right,
                },
                intrinsic(r(2), row, vec![r(0), r(1)]),
                Instruction::Return { src: r(2) },
            ],
        )]);
        let completed = returned(execute(&program, ExecutionLimits::default(), None));
        assert_eq!(completed.value.unbox(), expected, "{row} {left} {right}");
    }

    for (left, right, expected) in [("βeta", "βeta", 1), ("βeta", "beta", 0)] {
        let program = validated(vec![function(
            0,
            0,
            3,
            vec![
                Instruction::String {
                    dst: r(0),
                    value: left.to_owned(),
                },
                Instruction::String {
                    dst: r(1),
                    value: right.to_owned(),
                },
                intrinsic(r(2), "extern:String.decEq", vec![r(0), r(1)]),
                Instruction::Return { src: r(2) },
            ],
        )]);
        let completed = returned(execute(&program, ExecutionLimits::default(), None));
        assert_eq!(completed.value.unbox(), expected, "{left:?} == {right:?}");
    }
}

#[test]
fn validated_fir_lowers_to_canonical_flbc_and_executes_on_marrow_values() {
    let _guard = lock();
    let source = fir::Program::new(
        fir::FunctionId::new(0),
        Vec::new(),
        Vec::new(),
        vec![
            fir::IntrinsicDecl {
                id: fir::IntrinsicId::new(0),
                row: "extern:Nat.add".to_string(),
                arguments: vec![fir::ValueType::Nat, fir::ValueType::Nat],
                argument_ownership: contract_argument_ownership("extern:Nat.add", 2),
                result_ownership: contract_result_ownership("extern:Nat.add"),
                result: fir::ValueType::Nat,
                effect: fir::EffectClass::Pure,
            },
            fir::IntrinsicDecl {
                id: fir::IntrinsicId::new(1),
                row: "extern:String.append".to_string(),
                arguments: vec![fir::ValueType::String, fir::ValueType::String],
                argument_ownership: contract_argument_ownership("extern:String.append", 2),
                result_ownership: contract_result_ownership("extern:String.append"),
                result: fir::ValueType::String,
                effect: fir::EffectClass::Pure,
            },
        ],
        vec![
            fir::Function {
                id: fir::FunctionId::new(0),
                parameters: Vec::new(),
                parameter_ownership: Vec::new(),
                result: fir::ValueType::Array,
                result_ownership: CallableResultOwnership::Owned,
                blocks: vec![fir::Block {
                    id: fir::BlockId::new(0),
                    bindings: vec![
                        fir::Binding {
                            id: fir::ValueId::new(0),
                            ty: fir::ValueType::Nat,
                            operation: fir::Operation::Nat(20),
                        },
                        fir::Binding {
                            id: fir::ValueId::new(1),
                            ty: fir::ValueType::Nat,
                            operation: fir::Operation::Nat(22),
                        },
                        fir::Binding {
                            id: fir::ValueId::new(2),
                            ty: fir::ValueType::Nat,
                            operation: fir::Operation::Intrinsic {
                                intrinsic: fir::IntrinsicId::new(0),
                                args: vec![fir::ValueId::new(0), fir::ValueId::new(1)],
                            },
                        },
                        fir::Binding {
                            id: fir::ValueId::new(3),
                            ty: fir::ValueType::String,
                            operation: fir::Operation::String("answer=".to_string()),
                        },
                        fir::Binding {
                            id: fir::ValueId::new(4),
                            ty: fir::ValueType::String,
                            operation: fir::Operation::String("42".to_string()),
                        },
                        fir::Binding {
                            id: fir::ValueId::new(5),
                            ty: fir::ValueType::String,
                            operation: fir::Operation::Call {
                                function: fir::FunctionId::new(1),
                                args: vec![fir::ValueId::new(3), fir::ValueId::new(4)],
                            },
                        },
                        fir::Binding {
                            id: fir::ValueId::new(6),
                            ty: fir::ValueType::Array,
                            operation: fir::Operation::Array {
                                items: vec![fir::ValueId::new(2), fir::ValueId::new(5)],
                            },
                        },
                    ],
                    terminator: fir::Terminator::Return {
                        value: fir::ValueId::new(6),
                    },
                }],
            },
            fir::Function {
                id: fir::FunctionId::new(1),
                parameters: vec![fir::ValueType::String, fir::ValueType::String],
                parameter_ownership: vec![ArgumentOwnership::Owned, ArgumentOwnership::Borrowed],
                result: fir::ValueType::String,
                result_ownership: CallableResultOwnership::Owned,
                blocks: vec![fir::Block {
                    id: fir::BlockId::new(0),
                    bindings: vec![fir::Binding {
                        id: fir::ValueId::new(2),
                        ty: fir::ValueType::String,
                        operation: fir::Operation::Intrinsic {
                            intrinsic: fir::IntrinsicId::new(1),
                            args: vec![fir::ValueId::new(0), fir::ValueId::new(1)],
                        },
                    }],
                    terminator: fir::Terminator::Return {
                        value: fir::ValueId::new(2),
                    },
                }],
            },
        ],
    );
    let validated_fir = fir::validate(source, fir::ValidationLimits::default())
        .expect("validate target-neutral FIR");
    let canonical_fir = validated_fir.canonical_text();
    assert!(
        canonical_fir.contains(
            "function f1 params=[string,string] ownership=[owned,borrowed] result=string"
        )
    );
    assert!(
        canonical_fir.contains("result_ownership=owned effect=pure\n"),
        "FIR canonical identity binds the generated result class"
    );
    let lowered = fir::lower_to_flbc(&validated_fir).expect("mandatory FIR lowering");
    assert_eq!(
        lowered.functions()[1].parameter_ownership,
        [ArgumentOwnership::Owned, ArgumentOwnership::Borrowed]
    );
    assert!(matches!(
        &lowered.functions()[0].code[5],
        Instruction::Call {
            function,
            argument_ownership,
            ..
        } if *function == fid(1)
            && argument_ownership
                == &[ArgumentOwnership::Owned, ArgumentOwnership::Borrowed]
    ));
    assert!(matches!(
        &lowered.functions()[0].code[2],
        Instruction::Intrinsic {
            result_ownership: ResultOwnership::Owned,
            ..
        }
    ));
    let owned = insert_ownership(&lowered, OwnershipLimits::default())
        .expect("direct-call and intrinsic transfers receive one checked ownership graph");
    assert_eq!(owned.witness().functions()[0].consumed_call_args, 1);
    assert_eq!(owned.witness().functions()[1].consumed_extern_args, 1);
    let bytes =
        encode_canonical(owned.program(), CodecLimits::default()).expect("canonical FLBC artifact");
    let decoded =
        decode_canonical(&bytes, CodecLimits::default()).expect("independent FLBC validation");
    let decoded = validate_ownership_candidate(
        &lowered,
        decoded,
        owned.witness().clone(),
        OwnershipLimits::default(),
    )
    .expect("decoded ownership graph rebinds to the FIR-lowered source");

    shadow::enable();
    let completed = returned(execute(decoded.program(), ExecutionLimits::default(), None));
    assert_eq!(completed.value.array_view(), (2, 2));
    assert_eq!(completed.value.array_child(0).unbox(), 42);
    assert_eq!(
        string_contents(&completed.value.array_child(1)),
        "answer=42"
    );
    drop(completed);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "FIR-lowered execution releases every ABI object");
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "FIR lowering introduces no shadow value domain or ownership defect"
    );
}

#[test]
fn owned_direct_call_reuses_its_consumed_destination_and_tears_down_on_stack_stop() {
    let _guard = lock();
    let source = validated(vec![
        function(
            0,
            0,
            1,
            vec![
                Instruction::String {
                    dst: r(0),
                    value: "transferred-directly".to_string(),
                },
                Instruction::Call {
                    dst: r(0),
                    function: fid(1),
                    args: vec![r(0)],
                    argument_ownership: vec![ArgumentOwnership::Owned],
                    result_ownership: CallableResultOwnership::Owned,
                },
                Instruction::Return { src: r(0) },
            ],
        ),
        function_with_ownership(
            1,
            vec![ArgumentOwnership::Owned],
            1,
            vec![Instruction::Return { src: r(0) }],
        ),
    ]);
    let owned = insert_ownership(&source, OwnershipLimits::default())
        .expect("consumption makes the call destination a fresh value epoch");
    assert_eq!(owned.witness().functions()[0].consumed_call_args, 1);
    assert_eq!(owned.witness().functions()[1].consumed_call_args, 0);
    assert!(
        !owned.program().functions()[0]
            .code
            .iter()
            .any(|instruction| matches!(instruction, Instruction::Drop { src } if *src == r(0))),
        "neither the transferred input nor its same-register result is dropped early"
    );
    let bytes = encode_canonical(owned.program(), CodecLimits::default())
        .expect("owned direct call encodes canonically");
    let decoded = decode_canonical(&bytes, CodecLimits::default())
        .expect("owned direct call decodes with both ownership vectors");
    let rebound = validate_ownership_candidate(
        &source,
        decoded,
        owned.witness().clone(),
        OwnershipLimits::default(),
    )
    .expect("owned direct call rebinds to its source and consume count");

    shadow::enable();
    let stopped = execute(
        rebound.program(),
        ExecutionLimits {
            max_steps: 10,
            max_stack_depth: 1,
            ..ExecutionLimits::default()
        },
        None,
    );
    assert!(matches!(
        stopped,
        Outcome::Inconclusive(ref inconclusive)
            if matches!(
                inconclusive.cause,
                InconclusiveCause::ResourceExhausted { .. }
            )
    ));
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "a stack stop after transfer releases the detached argument exactly once"
    );
    assert_eq!(
        events
            .iter()
            .filter(|event| matches!(event.kind, shadow::EventKind::Alloc))
            .count(),
        1
    );
    assert_eq!(
        events
            .iter()
            .filter(|event| matches!(event.kind, shadow::EventKind::Release))
            .count(),
        1
    );
    assert!(events.iter().all(|event| {
        event.kind != shadow::EventKind::DoubleRelease
            && event.kind != shadow::EventKind::ForeignPointer
    }));

    shadow::enable();
    let completed = returned(execute(rebound.program(), ExecutionLimits::default(), None));
    assert_eq!(string_contents(&completed.value), "transferred-directly");
    drop(completed);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "the successful transfer drains its returned object"
    );
    assert_eq!(
        events
            .iter()
            .filter(|event| matches!(event.kind, shadow::EventKind::Alloc))
            .count(),
        1
    );
    assert_eq!(
        events
            .iter()
            .filter(|event| matches!(event.kind, shadow::EventKind::Release))
            .count(),
        1
    );
    assert!(events.iter().all(|event| {
        event.kind != shadow::EventKind::DoubleRelease
            && event.kind != shadow::EventKind::ForeignPointer
    }));
}

#[test]
fn owned_closure_captures_cross_fir_and_same_destination_runtime_stops() {
    let _guard = lock();
    let fir_source = fir::Program::new_with_closures(
        fir::FunctionId::new(0),
        Vec::new(),
        Vec::new(),
        vec![fir::ClosureTypeDecl {
            id: fir::ClosureTypeId::new(0),
            parameters: vec![fir::ValueType::String],
            parameter_ownership: vec![ArgumentOwnership::Borrowed],
            result: fir::ValueType::String,
            result_ownership: CallableResultOwnership::Owned,
        }],
        Vec::new(),
        vec![
            fir::Function {
                id: fir::FunctionId::new(0),
                parameters: Vec::new(),
                parameter_ownership: Vec::new(),
                result: fir::ValueType::String,
                result_ownership: CallableResultOwnership::Owned,
                blocks: vec![fir::Block {
                    id: fir::BlockId::new(0),
                    bindings: vec![
                        fir::Binding {
                            id: fir::ValueId::new(0),
                            ty: fir::ValueType::String,
                            operation: fir::Operation::String("owned closure capture".to_string()),
                        },
                        fir::Binding {
                            id: fir::ValueId::new(1),
                            ty: fir::ValueType::String,
                            operation: fir::Operation::String(
                                "borrowed closure capture".to_string(),
                            ),
                        },
                        fir::Binding {
                            id: fir::ValueId::new(2),
                            ty: fir::ValueType::Closure(fir::ClosureTypeId::new(0)),
                            operation: fir::Operation::Closure {
                                closure_type: fir::ClosureTypeId::new(0),
                                function: fir::FunctionId::new(1),
                                captures: vec![fir::ValueId::new(0), fir::ValueId::new(1)],
                                capture_ownership: vec![
                                    ArgumentOwnership::Owned,
                                    ArgumentOwnership::Borrowed,
                                ],
                            },
                        },
                        fir::Binding {
                            id: fir::ValueId::new(3),
                            ty: fir::ValueType::String,
                            operation: fir::Operation::String("application argument".to_string()),
                        },
                        fir::Binding {
                            id: fir::ValueId::new(4),
                            ty: fir::ValueType::String,
                            operation: fir::Operation::Apply {
                                closure: fir::ValueId::new(2),
                                args: vec![fir::ValueId::new(3)],
                                argument_ownership: vec![ArgumentOwnership::Borrowed],
                                result_ownership: CallableResultOwnership::Owned,
                            },
                        },
                    ],
                    terminator: fir::Terminator::Return {
                        value: fir::ValueId::new(4),
                    },
                }],
            },
            fir::Function {
                id: fir::FunctionId::new(1),
                parameters: vec![
                    fir::ValueType::String,
                    fir::ValueType::String,
                    fir::ValueType::String,
                ],
                parameter_ownership: vec![
                    ArgumentOwnership::Owned,
                    ArgumentOwnership::Borrowed,
                    ArgumentOwnership::Borrowed,
                ],
                result: fir::ValueType::String,
                result_ownership: CallableResultOwnership::Owned,
                blocks: vec![fir::Block {
                    id: fir::BlockId::new(0),
                    bindings: vec![fir::Binding {
                        id: fir::ValueId::new(3),
                        ty: fir::ValueType::String,
                        operation: fir::Operation::Alias(fir::ValueId::new(0)),
                    }],
                    terminator: fir::Terminator::Return {
                        value: fir::ValueId::new(3),
                    },
                }],
            },
        ],
    );
    let fir_validated = fir::validate(fir_source, fir::ValidationLimits::default())
        .expect("mixed closure capture ownership is valid FIR");
    assert!(
        fir_validated
            .canonical_text()
            .contains("closure s0 f1 captures=[v0,v1] ownership=[owned,borrowed]")
    );
    let lowered =
        fir::lower_to_flbc(&fir_validated).expect("mixed FIR capture ownership lowers to FLBC");
    assert!(lowered.functions()[0].code.iter().any(|instruction| {
        matches!(
            instruction,
            Instruction::Closure {
                function,
                capture_ownership,
                ..
            } if *function == fid(1)
                && capture_ownership
                    == &[ArgumentOwnership::Owned, ArgumentOwnership::Borrowed]
        )
    }));
    let owned = insert_ownership(&lowered, OwnershipLimits::default())
        .expect("FIR-lowered closure consumes exactly its owned capture");
    assert_eq!(owned.witness().functions()[0].consumed_closure_captures, 1);
    let bytes = encode_canonical(owned.program(), CodecLimits::default())
        .expect("mixed closure ownership encodes canonically");
    let decoded = decode_canonical(&bytes, CodecLimits::default())
        .expect("mixed closure ownership decodes independently");
    let rebound = validate_ownership_candidate(
        &lowered,
        decoded,
        owned.witness().clone(),
        OwnershipLimits::default(),
    )
    .expect("decoded closure ownership rebinds to the FIR-lowered source");

    shadow::enable();
    let completed = returned(execute(rebound.program(), ExecutionLimits::default(), None));
    assert_eq!(string_contents(&completed.value), "owned closure capture");
    drop(completed);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "the FIR closure path releases every Marrow object");
    assert!(events.iter().all(|event| {
        event.kind != shadow::EventKind::DoubleRelease
            && event.kind != shadow::EventKind::ForeignPointer
    }));

    let same_destination_source = validated(vec![
        function(
            0,
            0,
            4,
            vec![
                Instruction::String {
                    dst: r(0),
                    value: "same destination capture".to_string(),
                },
                Instruction::String {
                    dst: r(1),
                    value: "borrowed sibling".to_string(),
                },
                Instruction::Closure {
                    dst: r(0),
                    function: fid(1),
                    captures: vec![r(0), r(1)],
                    capture_ownership: vec![ArgumentOwnership::Owned, ArgumentOwnership::Borrowed],
                },
                Instruction::String {
                    dst: r(2),
                    value: "open argument".to_string(),
                },
                Instruction::Apply {
                    dst: r(3),
                    closure: r(0),
                    args: vec![r(2)],
                    argument_ownership: vec![ArgumentOwnership::Borrowed],
                    result_ownership: CallableResultOwnership::Owned,
                },
                Instruction::Return { src: r(3) },
            ],
        ),
        function_with_ownership(
            1,
            vec![
                ArgumentOwnership::Owned,
                ArgumentOwnership::Borrowed,
                ArgumentOwnership::Borrowed,
            ],
            3,
            vec![Instruction::Return { src: r(0) }],
        ),
    ]);
    let same_destination_owned =
        insert_ownership(&same_destination_source, OwnershipLimits::default())
            .expect("the consuming capture makes its destination a fresh value epoch");
    assert_eq!(
        same_destination_owned.witness().functions()[0].consumed_closure_captures,
        1
    );
    let same_destination_code = &same_destination_owned.program().functions()[0].code;
    let closure_position = same_destination_code
        .iter()
        .position(
            |instruction| matches!(instruction, Instruction::Closure { dst, .. } if *dst == r(0)),
        )
        .expect("the owned closure survives insertion");
    let shell_drop_positions = same_destination_code
        .iter()
        .enumerate()
        .filter_map(|(position, instruction)| {
            matches!(instruction, Instruction::Drop { src } if *src == r(0)).then_some(position)
        })
        .collect::<Vec<_>>();
    assert_eq!(
        shell_drop_positions.len(),
        1,
        "only the replacement closure shell receives a synthesized drop"
    );
    assert!(
        shell_drop_positions[0] > closure_position,
        "the consumed capture epoch is not confused with its same-register closure shell"
    );
    let bytes = encode_canonical(same_destination_owned.program(), CodecLimits::default())
        .expect("same-destination closure encodes canonically");
    let decoded = decode_canonical(&bytes, CodecLimits::default())
        .expect("same-destination closure decodes with its capture contract");
    let rebound = validate_ownership_candidate(
        &same_destination_source,
        decoded,
        same_destination_owned.witness().clone(),
        OwnershipLimits::default(),
    )
    .expect("same-destination closure ownership rebinds independently");

    shadow::enable();
    let stopped = execute(
        rebound.program(),
        ExecutionLimits {
            max_steps: 20,
            max_stack_depth: 1,
            ..ExecutionLimits::default()
        },
        None,
    );
    assert!(matches!(
        stopped,
        Outcome::Inconclusive(ref inconclusive)
            if matches!(
                inconclusive.cause,
                InconclusiveCause::ResourceExhausted { ref usage }
                    if usage.reason == ResourceReason::RecursionDepth { limit: 1 }
            )
    ));
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "a stack stop releases the closure shell and both capture ownership paths"
    );
    assert!(events.iter().all(|event| {
        event.kind != shadow::EventKind::DoubleRelease
            && event.kind != shadow::EventKind::ForeignPointer
    }));

    shadow::enable();
    let completed = returned(execute(rebound.program(), ExecutionLimits::default(), None));
    assert_eq!(
        string_contents(&completed.value),
        "same destination capture"
    );
    drop(completed);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "successful same-destination execution drains the reusable closure graph"
    );
    assert!(events.iter().all(|event| {
        event.kind != shadow::EventKind::DoubleRelease
            && event.kind != shadow::EventKind::ForeignPointer
    }));
}

#[test]
fn owned_apply_arguments_cross_fir_partial_exact_overapplication_and_refuse_drift() {
    let _guard = lock();
    let string = fir::ValueType::String;
    let s0 = fir::ClosureTypeId::new(0);
    let s1 = fir::ClosureTypeId::new(1);
    let s2 = fir::ClosureTypeId::new(2);
    let fir_source = fir::Program::new_with_closures(
        fir::FunctionId::new(0),
        Vec::new(),
        Vec::new(),
        vec![
            fir::ClosureTypeDecl {
                id: s0,
                parameters: vec![string],
                parameter_ownership: vec![ArgumentOwnership::Borrowed],
                result: string,
                result_ownership: CallableResultOwnership::Owned,
            },
            fir::ClosureTypeDecl {
                id: s1,
                parameters: vec![string],
                parameter_ownership: vec![ArgumentOwnership::Owned],
                result: fir::ValueType::Closure(s0),
                result_ownership: CallableResultOwnership::Owned,
            },
            fir::ClosureTypeDecl {
                id: s2,
                parameters: vec![string, string],
                parameter_ownership: vec![ArgumentOwnership::Owned, ArgumentOwnership::Borrowed],
                result: string,
                result_ownership: CallableResultOwnership::Owned,
            },
        ],
        Vec::new(),
        vec![
            fir::Function {
                id: fir::FunctionId::new(0),
                parameters: Vec::new(),
                parameter_ownership: Vec::new(),
                result: fir::ValueType::Array,
                result_ownership: CallableResultOwnership::Owned,
                blocks: vec![fir::Block {
                    id: fir::BlockId::new(0),
                    bindings: vec![
                        fir::Binding {
                            id: fir::ValueId::new(0),
                            ty: string,
                            operation: fir::Operation::String("partial-owned".to_string()),
                        },
                        fir::Binding {
                            id: fir::ValueId::new(1),
                            ty: string,
                            operation: fir::Operation::String("partial-borrowed".to_string()),
                        },
                        fir::Binding {
                            id: fir::ValueId::new(2),
                            ty: fir::ValueType::Closure(s2),
                            operation: fir::Operation::Closure {
                                closure_type: s2,
                                function: fir::FunctionId::new(1),
                                captures: Vec::new(),
                                capture_ownership: Vec::new(),
                            },
                        },
                        fir::Binding {
                            id: fir::ValueId::new(3),
                            ty: fir::ValueType::Closure(s0),
                            operation: fir::Operation::Apply {
                                closure: fir::ValueId::new(2),
                                args: vec![fir::ValueId::new(0)],
                                argument_ownership: vec![ArgumentOwnership::Owned],
                                result_ownership: CallableResultOwnership::Owned,
                            },
                        },
                        fir::Binding {
                            id: fir::ValueId::new(4),
                            ty: string,
                            operation: fir::Operation::Apply {
                                closure: fir::ValueId::new(3),
                                args: vec![fir::ValueId::new(1)],
                                argument_ownership: vec![ArgumentOwnership::Borrowed],
                                result_ownership: CallableResultOwnership::Owned,
                            },
                        },
                        fir::Binding {
                            id: fir::ValueId::new(5),
                            ty: string,
                            operation: fir::Operation::String("over-owned".to_string()),
                        },
                        fir::Binding {
                            id: fir::ValueId::new(6),
                            ty: string,
                            operation: fir::Operation::String("over-borrowed".to_string()),
                        },
                        fir::Binding {
                            id: fir::ValueId::new(7),
                            ty: fir::ValueType::Closure(s1),
                            operation: fir::Operation::Closure {
                                closure_type: s1,
                                function: fir::FunctionId::new(2),
                                captures: Vec::new(),
                                capture_ownership: Vec::new(),
                            },
                        },
                        fir::Binding {
                            id: fir::ValueId::new(8),
                            ty: string,
                            operation: fir::Operation::Apply {
                                closure: fir::ValueId::new(7),
                                args: vec![fir::ValueId::new(5), fir::ValueId::new(6)],
                                argument_ownership: vec![
                                    ArgumentOwnership::Owned,
                                    ArgumentOwnership::Borrowed,
                                ],
                                result_ownership: CallableResultOwnership::Owned,
                            },
                        },
                        fir::Binding {
                            id: fir::ValueId::new(9),
                            ty: fir::ValueType::Array,
                            operation: fir::Operation::Array {
                                items: vec![fir::ValueId::new(4), fir::ValueId::new(8)],
                            },
                        },
                    ],
                    terminator: fir::Terminator::Return {
                        value: fir::ValueId::new(9),
                    },
                }],
            },
            fir::Function {
                id: fir::FunctionId::new(1),
                parameters: vec![string, string],
                parameter_ownership: vec![ArgumentOwnership::Owned, ArgumentOwnership::Borrowed],
                result: string,
                result_ownership: CallableResultOwnership::Owned,
                blocks: vec![fir::Block {
                    id: fir::BlockId::new(0),
                    bindings: vec![fir::Binding {
                        id: fir::ValueId::new(2),
                        ty: string,
                        operation: fir::Operation::Alias(fir::ValueId::new(0)),
                    }],
                    terminator: fir::Terminator::Return {
                        value: fir::ValueId::new(2),
                    },
                }],
            },
            fir::Function {
                id: fir::FunctionId::new(2),
                parameters: vec![string],
                parameter_ownership: vec![ArgumentOwnership::Owned],
                result: fir::ValueType::Closure(s0),
                result_ownership: CallableResultOwnership::Owned,
                blocks: vec![fir::Block {
                    id: fir::BlockId::new(0),
                    bindings: vec![fir::Binding {
                        id: fir::ValueId::new(1),
                        ty: fir::ValueType::Closure(s0),
                        operation: fir::Operation::Closure {
                            closure_type: s0,
                            function: fir::FunctionId::new(3),
                            captures: vec![fir::ValueId::new(0)],
                            capture_ownership: vec![ArgumentOwnership::Owned],
                        },
                    }],
                    terminator: fir::Terminator::Return {
                        value: fir::ValueId::new(1),
                    },
                }],
            },
            fir::Function {
                id: fir::FunctionId::new(3),
                parameters: vec![string, string],
                parameter_ownership: vec![ArgumentOwnership::Owned, ArgumentOwnership::Borrowed],
                result: string,
                result_ownership: CallableResultOwnership::Owned,
                blocks: vec![fir::Block {
                    id: fir::BlockId::new(0),
                    bindings: vec![fir::Binding {
                        id: fir::ValueId::new(2),
                        ty: string,
                        operation: fir::Operation::Alias(fir::ValueId::new(0)),
                    }],
                    terminator: fir::Terminator::Return {
                        value: fir::ValueId::new(2),
                    },
                }],
            },
        ],
    );
    let fir_validated = fir::validate(fir_source, fir::ValidationLimits::default())
        .expect("partial, exact, and over Apply ownership is valid FIR");
    let fir_text = fir_validated.canonical_text();
    assert!(fir_text.contains(
        "closure_type s2 params=[string,string] ownership=[owned,borrowed] result=string"
    ));
    assert!(fir_text.contains("apply v2 args=[v0] ownership=[owned]"));
    assert!(fir_text.contains("apply v7 args=[v5,v6] ownership=[owned,borrowed]"));

    let lowered = fir::lower_to_flbc(&fir_validated)
        .expect("owned partial, exact, and over Apply lowers to FLBC");
    let owned = insert_ownership(&lowered, OwnershipLimits::default())
        .expect("Apply argument transfer is accepted by the independent ownership pass");
    assert_eq!(owned.witness().functions()[0].consumed_apply_args, 2);
    assert_eq!(owned.witness().functions()[2].consumed_closure_captures, 1);
    let bytes = encode_canonical(owned.program(), CodecLimits::default())
        .expect("owned Apply artifact encodes canonically");
    let decoded = decode_canonical(&bytes, CodecLimits::default())
        .expect("owned Apply artifact decodes independently");
    let rebound = validate_ownership_candidate(
        &lowered,
        decoded,
        owned.witness().clone(),
        OwnershipLimits::default(),
    )
    .expect("owned Apply artifact rebinds to FIR and its consume witness");

    shadow::enable();
    let stopped = execute(
        rebound.program(),
        ExecutionLimits {
            max_steps: 100,
            max_stack_depth: 1,
            ..ExecutionLimits::default()
        },
        None,
    );
    assert!(matches!(
        stopped,
        Outcome::Inconclusive(ref inconclusive)
            if matches!(
                inconclusive.cause,
                InconclusiveCause::ResourceExhausted { ref usage }
                    if usage.reason == ResourceReason::RecursionDepth { limit: 1 }
            )
    ));
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "a stack stop after an owned partial Apply releases every retained payload"
    );
    assert!(events.iter().all(|event| {
        event.kind != shadow::EventKind::DoubleRelease
            && event.kind != shadow::EventKind::ForeignPointer
    }));

    shadow::enable();
    let completed = returned(execute(rebound.program(), ExecutionLimits::default(), None));
    assert_eq!(completed.value.array_view(), (2, 2));
    assert_eq!(
        string_contents(&completed.value.array_child(0)),
        "partial-owned"
    );
    assert_eq!(
        string_contents(&completed.value.array_child(1)),
        "over-owned"
    );
    drop(completed);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "successful partial, exact, and over Apply drains every Marrow object"
    );
    assert!(events.iter().all(|event| {
        event.kind != shadow::EventKind::DoubleRelease
            && event.kind != shadow::EventKind::ForeignPointer
    }));

    let same_destination_source = validated(vec![
        function(
            0,
            0,
            2,
            vec![
                Instruction::String {
                    dst: r(0),
                    value: "same Apply destination".to_string(),
                },
                Instruction::Closure {
                    dst: r(1),
                    function: fid(1),
                    captures: Vec::new(),
                    capture_ownership: Vec::new(),
                },
                Instruction::Apply {
                    dst: r(0),
                    closure: r(1),
                    args: vec![r(0)],
                    argument_ownership: vec![ArgumentOwnership::Owned],
                    result_ownership: CallableResultOwnership::Owned,
                },
                Instruction::Return { src: r(0) },
            ],
        ),
        function_with_ownership(
            1,
            vec![ArgumentOwnership::Owned],
            1,
            vec![Instruction::Return { src: r(0) }],
        ),
    ]);
    let same_destination_owned =
        insert_ownership(&same_destination_source, OwnershipLimits::default())
            .expect("a consumed Apply argument opens its destination epoch");
    assert_eq!(
        same_destination_owned.witness().functions()[0].consumed_apply_args,
        1
    );
    let bytes = encode_canonical(same_destination_owned.program(), CodecLimits::default())
        .expect("same-destination Apply encodes canonically");
    let decoded = decode_canonical(&bytes, CodecLimits::default())
        .expect("same-destination Apply decodes canonically");
    let same_destination = validate_ownership_candidate(
        &same_destination_source,
        decoded,
        same_destination_owned.witness().clone(),
        OwnershipLimits::default(),
    )
    .expect("same-destination Apply rebinds independently");
    shadow::enable();
    let completed = returned(execute(
        same_destination.program(),
        ExecutionLimits::default(),
        None,
    ));
    assert_eq!(string_contents(&completed.value), "same Apply destination");
    drop(completed);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "same-destination Apply drains its exact token");
    assert!(events.iter().all(|event| {
        event.kind != shadow::EventKind::DoubleRelease
            && event.kind != shadow::EventKind::ForeignPointer
    }));

    let unique_partial = validated(vec![
        function(
            0,
            0,
            3,
            vec![
                Instruction::String {
                    dst: r(0),
                    value: "unique partial".to_string(),
                },
                Instruction::Closure {
                    dst: r(1),
                    function: fid(1),
                    captures: Vec::new(),
                    capture_ownership: Vec::new(),
                },
                Instruction::Apply {
                    dst: r(2),
                    closure: r(1),
                    args: vec![r(0)],
                    argument_ownership: vec![ArgumentOwnership::Unique],
                    result_ownership: CallableResultOwnership::Owned,
                },
                Instruction::Return { src: r(2) },
            ],
        ),
        function_with_ownership(
            1,
            vec![ArgumentOwnership::Unique, ArgumentOwnership::Borrowed],
            2,
            vec![Instruction::Return { src: r(0) }],
        ),
    ]);
    shadow::enable();
    let refused = execute(&unique_partial, ExecutionLimits::default(), None);
    assert!(matches!(
        refused,
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::ApplyUniquePartial {
                function,
                argument: 0,
            },
            ..
        }) if function == fid(1)
    ));
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "Unique under-application refuses before transfer and drains the entry frame"
    );
    assert!(events.iter().all(|event| {
        event.kind != shadow::EventKind::DoubleRelease
            && event.kind != shadow::EventKind::ForeignPointer
    }));

    let direct_contract_drift = validated(vec![
        function(
            0,
            0,
            3,
            vec![
                Instruction::String {
                    dst: r(0),
                    value: "contract drift".to_string(),
                },
                Instruction::Closure {
                    dst: r(1),
                    function: fid(1),
                    captures: Vec::new(),
                    capture_ownership: Vec::new(),
                },
                Instruction::Apply {
                    dst: r(2),
                    closure: r(1),
                    args: vec![r(0)],
                    argument_ownership: vec![ArgumentOwnership::Borrowed],
                    result_ownership: CallableResultOwnership::Owned,
                },
                Instruction::Return { src: r(2) },
            ],
        ),
        function_with_ownership(
            1,
            vec![ArgumentOwnership::Owned],
            1,
            vec![Instruction::Return { src: r(0) }],
        ),
    ]);
    shadow::enable();
    let refused = execute(&direct_contract_drift, ExecutionLimits::default(), None);
    assert!(matches!(
        refused,
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::ApplyOwnershipMismatch {
                function,
                argument: 0,
                expected: ArgumentOwnership::Owned,
                actual: ArgumentOwnership::Borrowed,
            },
            ..
        }) if function == fid(1)
    ));
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "a dynamic Apply contract mismatch refuses before argument transfer"
    );
    assert!(events.iter().all(|event| {
        event.kind != shadow::EventKind::DoubleRelease
            && event.kind != shadow::EventKind::ForeignPointer
    }));

    let returned_contract_drift = validated(vec![
        function(
            0,
            0,
            4,
            vec![
                Instruction::String {
                    dst: r(0),
                    value: "first transfer".to_string(),
                },
                Instruction::String {
                    dst: r(1),
                    value: "remainder drift".to_string(),
                },
                Instruction::Closure {
                    dst: r(2),
                    function: fid(1),
                    captures: Vec::new(),
                    capture_ownership: Vec::new(),
                },
                Instruction::Apply {
                    dst: r(3),
                    closure: r(2),
                    args: vec![r(0), r(1)],
                    argument_ownership: vec![ArgumentOwnership::Owned, ArgumentOwnership::Borrowed],
                    result_ownership: CallableResultOwnership::Owned,
                },
                Instruction::Return { src: r(3) },
            ],
        ),
        function_with_ownership(
            1,
            vec![ArgumentOwnership::Owned],
            2,
            vec![
                Instruction::Closure {
                    dst: r(1),
                    function: fid(2),
                    captures: vec![r(0)],
                    capture_ownership: vec![ArgumentOwnership::Owned],
                },
                Instruction::Return { src: r(1) },
            ],
        ),
        function_with_ownership(
            2,
            vec![ArgumentOwnership::Owned, ArgumentOwnership::Owned],
            2,
            vec![Instruction::Return { src: r(0) }],
        ),
    ]);
    shadow::enable();
    let refused = execute(&returned_contract_drift, ExecutionLimits::default(), None);
    assert!(matches!(
        refused,
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::ApplyOwnershipMismatch {
                function,
                argument: 0,
                expected: ArgumentOwnership::Owned,
                actual: ArgumentOwnership::Borrowed,
            },
            ..
        }) if function == fid(2)
    ));
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "over-application validates the returned closure segment and drains transferred state"
    );
    assert!(events.iter().all(|event| {
        event.kind != shadow::EventKind::DoubleRelease
            && event.kind != shadow::EventKind::ForeignPointer
    }));
}

#[test]
fn core_expr_ingress_reaches_canonical_flbc_and_golem_without_host_evaluation() {
    let _guard = lock();
    let source = Expr::let_e(
        Name::anonymous(),
        Expr::sort(Level::zero()),
        Expr::lit(Literal::Str("core-to-golem".to_string())),
        Expr::mdata(KVMap::new(), Expr::bvar(0).expect("small de Bruijn index")),
        false,
    );
    let source_hash = source.hash();
    let ingress = ingress::lower_closed_expr(&source, ingress::IngressLimits::default())
        .expect("closed core expression enters validated FIR");
    assert_eq!(ingress.source_expr_hash(), source_hash);
    assert_eq!(
        ingress.work(),
        ingress::IngressWork {
            visited_nodes: 4,
            source_bindings: 1,
            capture_analysis_nodes: 0,
            captured_values: 0,
            elided_capture_slots: 0,
            check_system_calls: 0,
            intrinsic_calls: 0,
            constructor_calls: 0,
            projection_calls: 0,
            function_calls: 0,
            lambda_conversions: 0,
            recursive_self_closures: 0,
            mutual_group_closures: 0,
            closure_applications: 0,
            generated_constructors: 0,
            generated_projections: 0,
            generated_closure_types: 0,
            generated_functions: 1,
            function_parameters: 0,
            generated_values: 1,
            literal_bytes: 13,
            maximum_context_depth: 1,
        }
    );
    assert!(
        ingress
            .fir()
            .canonical_text()
            .contains("v0:string = string 13:636f72652d746f2d676f6c656d")
    );

    let lowered =
        fir::lower_to_flbc(ingress.fir()).expect("validated ingress must lower through FIR");
    let bytes =
        encode_canonical(&lowered, CodecLimits::default()).expect("canonical FLBC artifact");
    let decoded =
        decode_canonical(&bytes, CodecLimits::default()).expect("independent FLBC validation");
    assert_eq!(
        encode_canonical(&decoded, CodecLimits::default()).expect("canonical re-encoding"),
        bytes
    );

    shadow::enable();
    let completed = returned(execute(&decoded, ExecutionLimits::default(), None));
    assert_eq!(string_contents(&completed.value), "core-to-golem");
    drop(completed);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "core Expr execution releases every Marrow object");
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "core Expr ingress introduces no shadow ownership defect"
    );
}

#[test]
fn core_expr_shared_owned_string_operands_survive_canonical_vm_replay() {
    let _guard = lock();
    let append_name = Name::from_components(["String", "append"]);
    let append = |left: Expr, right: Expr| {
        Expr::app(
            Expr::app(Expr::const_(append_name.clone(), Vec::new()), left),
            right,
        )
    };
    let string_type = || Expr::const_(Name::from_components(["String"]), Vec::new());
    let bound = |index| Expr::bvar(index).expect("small de Bruijn index");
    let source_shared = Expr::let_e(
        Name::from_components(["s"]),
        string_type(),
        Expr::lit(Literal::Str("abc".to_string())),
        append(append(bound(0), bound(0)), append(bound(0), bound(0))),
        false,
    );
    let source_cow = Expr::let_e(
        Name::from_components(["s"]),
        string_type(),
        Expr::lit(Literal::Str("abc".to_string())),
        Expr::let_e(
            Name::from_components(["extended"]),
            string_type(),
            append(bound(0), Expr::lit(Literal::Str("!".to_string()))),
            // The original s is still "abc" after extending its owned alias.
            append(bound(1), bound(0)),
            false,
        ),
        false,
    );
    let binding = ingress::IntrinsicBinding {
        name: append_name,
        universe_arity: 0,
        row: "extern:String.append".to_string(),
        argument_ownership: contract_argument_ownership("extern:String.append", 2),
        result_ownership: contract_result_ownership("extern:String.append"),
        arguments: vec![fir::ValueType::String, fir::ValueType::String],
        result: fir::ValueType::String,
        effect: fir::EffectClass::Pure,
    };

    shadow::enable();
    for (source, expected) in [(source_shared, "abcabcabcabc"), (source_cow, "abcabc!")] {
        let ingress = ingress::lower_closed_expr_with_intrinsics(
            &source,
            std::slice::from_ref(&binding),
            ingress::IngressLimits::default(),
        )
        .expect("source aliases across owned String.append operands enter valid FIR");
        let lowered = fir::lower_to_flbc(ingress.fir())
            .expect("shared source values lower through ordinary FIR");
        let owned = fir::lower_to_flbc_with_ownership(ingress.fir(), OwnershipLimits::default())
            .expect("ownership insertion retains live aliases before consuming operands");
        for program in [&lowered, owned.program()] {
            let bytes = encode_canonical(program, CodecLimits::default())
                .expect("shared string operands serialize to canonical FLBC");
            let decoded = decode_canonical(&bytes, CodecLimits::default())
                .expect("replayed ownership graph passes independent FLBC validation");
            assert_eq!(
                encode_canonical(&decoded, CodecLimits::default()).unwrap(),
                bytes
            );
            let completed = returned(execute(program, ExecutionLimits::default(), None));
            let replayed = returned(execute(&decoded, ExecutionLimits::default(), None));
            assert_eq!(string_contents(&completed.value), expected);
            assert_eq!(string_contents(&replayed.value), expected);
            assert_eq!(replayed.usage, completed.usage);
        }
    }
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "shared owned string operands and canonical replays retain no ABI object"
    );
    assert!(events.iter().all(|event| {
        event.kind != shadow::EventKind::DoubleRelease
            && event.kind != shadow::EventKind::ForeignPointer
    }));
}

#[test]
fn core_check_system_expr_reaches_static_and_computed_golem_checkpoints() {
    let _guard = lock();
    let source = Expr::app(
        Expr::const_(
            Name::from_components(["Lean", "Core", "checkSystem"]),
            Vec::new(),
        ),
        Expr::lit(Literal::Str("Ingress.Module".to_string())),
    );
    let ingress = ingress::lower_closed_expr(&source, ingress::IngressLimits::default())
        .expect("static native checkSystem enters validated FIR");
    assert_eq!(ingress.work().check_system_calls, 1);
    assert_eq!(ingress.work().intrinsic_calls, 0);
    assert_eq!(ingress.work().generated_values, 1);

    let lowered =
        fir::lower_to_flbc(ingress.fir()).expect("native checkpoint lowers through ordinary FIR");
    assert_eq!(
        lowered.functions()[0].code,
        vec![
            Instruction::CheckSystem {
                module_name: "Ingress.Module".to_string(),
            },
            Instruction::Nat {
                dst: r(0),
                value: 0,
            },
            Instruction::Return { src: r(0) },
        ]
    );
    let bytes =
        encode_canonical(&lowered, CodecLimits::default()).expect("canonical FLBC checkpoint");
    let decoded =
        decode_canonical(&bytes, CodecLimits::default()).expect("independent FLBC validation");
    let completed = returned(execute_with_heartbeat_limit(
        &decoded,
        ExecutionLimits::default(),
        HeartbeatLimit::from_option_units(1),
        None,
    ));
    assert_eq!(completed.value.unbox(), 0);
    assert_eq!(completed.usage.steps, 3);
    assert_eq!(completed.usage.system_polls, 3);
    drop(completed);

    let cancellation_polls = Cell::new(0u64);
    let cancelled = || {
        cancellation_polls.set(cancellation_polls.get().saturating_add(1));
        true
    };
    let stopped = execute_with_heartbeat_limit(
        &decoded,
        ExecutionLimits::default(),
        HeartbeatLimit::from_option_units(1),
        Some(&cancelled),
    );
    assert_eq!(stopped.authority(), Authority::NonAuthoritative);
    assert!(matches!(
        stopped,
        Outcome::Inconclusive(ref inconclusive)
            if matches!(
                &inconclusive.cause,
                InconclusiveCause::Cancelled { at }
                    if at.text().contains("Ingress.Module")
            )
    ));
    assert_eq!(
        cancellation_polls.get(),
        1,
        "the first source-lowered opcode is the diagnostic checkpoint"
    );

    let string_append = ingress::IntrinsicBinding {
        name: Name::from_components(["String", "append"]),
        universe_arity: 0,
        row: "extern:String.append".to_string(),
        argument_ownership: contract_argument_ownership("extern:String.append", 2),
        result_ownership: contract_result_ownership("extern:String.append"),
        arguments: vec![fir::ValueType::String, fir::ValueType::String],
        result: fir::ValueType::String,
        effect: fir::EffectClass::Pure,
    };
    let computed_module = Expr::app(
        Expr::app(
            Expr::const_(Name::from_components(["String", "append"]), Vec::new()),
            Expr::lit(Literal::Str("Lake".to_string())),
        ),
        Expr::lit(Literal::Str(".Build".to_string())),
    );
    let computed_source = Expr::app(
        Expr::const_(
            Name::from_components(["Lean", "Core", "checkSystem"]),
            Vec::new(),
        ),
        computed_module,
    );
    let computed_ingress = ingress::lower_closed_expr_with_intrinsics(
        &computed_source,
        &[string_append],
        ingress::IngressLimits::default(),
    )
    .expect("computed native checkSystem module enters validated FIR");
    assert_eq!(computed_ingress.work().check_system_calls, 1);
    assert_eq!(computed_ingress.work().intrinsic_calls, 1);
    assert_eq!(computed_ingress.work().generated_values, 4);
    let computed_lowered = fir::lower_to_flbc(computed_ingress.fir())
        .expect("computed native checkpoint lowers through ordinary FIR");
    assert!(matches!(
        computed_lowered.functions()[0].code[3],
        Instruction::CheckSystemValue { module_name } if module_name == r(2)
    ));
    let computed_bytes = encode_canonical(&computed_lowered, CodecLimits::default())
        .expect("canonical computed FLBC checkpoint");
    let computed = decode_canonical(&computed_bytes, CodecLimits::default())
        .expect("independent computed checkpoint validation");
    let completed = returned(execute_with_heartbeat_limit(
        &computed,
        ExecutionLimits::default(),
        HeartbeatLimit::from_option_units(1),
        None,
    ));
    assert_eq!(completed.value.unbox(), 0);
    assert_eq!(completed.usage.steps, 6);
    drop(completed);

    let owned_computed =
        fir::lower_to_flbc_with_ownership(computed_ingress.fir(), OwnershipLimits::default())
            .expect("computed checkpoint receives bounded ownership cleanup");
    let owned_code = &owned_computed.program().functions()[0].code;
    let dynamic_checkpoint = owned_code
        .iter()
        .position(|instruction| {
            matches!(
                instruction,
                Instruction::CheckSystemValue { module_name } if *module_name == r(2)
            )
        })
        .expect("owned FLBC retains the computed checkpoint");
    assert!(matches!(
        owned_code.get(dynamic_checkpoint.saturating_add(1)),
        Some(Instruction::Drop { src }) if *src == r(2)
    ));
    let owned_completed = returned(execute(
        owned_computed.program(),
        ExecutionLimits::default(),
        None,
    ));
    assert_eq!(owned_completed.value.unbox(), 0);
    drop(owned_completed);

    let dynamic_polls = Cell::new(0u64);
    let cancel_dynamic = || {
        let observed = dynamic_polls.get().saturating_add(1);
        dynamic_polls.set(observed);
        observed == 4
    };
    let stopped = execute_with_heartbeat_limit(
        &computed,
        ExecutionLimits::default(),
        HeartbeatLimit::from_option_units(1),
        Some(&cancel_dynamic),
    );
    assert!(matches!(
        stopped,
        Outcome::Inconclusive(ref inconclusive)
            if matches!(
                &inconclusive.cause,
                InconclusiveCause::Cancelled { at }
                    if at.text().contains("Lake.Build")
            )
    ));
    assert_eq!(dynamic_polls.get(), 4);

    let wrong_kind = validated(vec![function(
        0,
        0,
        2,
        vec![
            Instruction::Nat {
                dst: r(0),
                value: 7,
            },
            Instruction::CheckSystemValue { module_name: r(0) },
            Instruction::Nat {
                dst: r(1),
                value: 0,
            },
            Instruction::Return { src: r(1) },
        ],
    )]);
    assert!(matches!(
        execute(&wrong_kind, ExecutionLimits::default(), None),
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::TypeMismatch {
                operation: "Lean.Core.checkSystem",
                argument: 0,
                expected: "String",
                actual: ValueKind::Scalar,
            },
            ..
        })
    ));

    let wrong_kind_polls = Cell::new(0u64);
    let cancel_wrong_kind = || {
        let observed = wrong_kind_polls.get().saturating_add(1);
        wrong_kind_polls.set(observed);
        observed == 2
    };
    assert!(matches!(
        execute(
            &wrong_kind,
            ExecutionLimits::default(),
            Some(&cancel_wrong_kind),
        ),
        Outcome::Inconclusive(ref inconclusive)
            if matches!(inconclusive.cause, InconclusiveCause::Cancelled { .. })
    ));
    assert_eq!(
        wrong_kind_polls.get(),
        2,
        "cancellation wins over a dynamic module-value refusal"
    );
}

#[test]
fn core_linear_ownership_drops_dead_heap_values_at_their_final_use() {
    let _guard = lock();
    let source = Expr::let_e(
        Name::anonymous(),
        Expr::sort(Level::zero()),
        Expr::lit(Literal::Str("dead-before-next-allocation".to_string())),
        Expr::lit(Literal::Str("ownership-result".to_string())),
        false,
    );
    let ingress = ingress::lower_closed_expr(&source, ingress::IngressLimits::default())
        .expect("closed heap values enter validated FIR");
    let raw = fir::lower_to_flbc(ingress.fir()).expect("ordinary mandatory FIR lowering");
    let owned = fir::lower_to_flbc_with_ownership(ingress.fir(), OwnershipLimits::default())
        .expect("bounded ownership insertion and independent validation");
    assert_eq!(
        owned.witness().canonical_text(),
        concat!(
            "flbc-ownership/18\n",
            "function f0 mode=inserted-linear result=owned source=3 emitted=4 drops=1 moves=0 redefs=0 edges=0 extern_consumes=0 call_consumes=0 closure_consumes=0 apply_consumes=0 borrowed_results=0 raw_results=0 owned_callable_results=0 scalar_callable_results=0\n",
        )
    );
    assert_eq!(
        owned.program().functions()[0].code,
        vec![
            Instruction::String {
                dst: r(0),
                value: "dead-before-next-allocation".to_string(),
            },
            Instruction::Drop { src: r(0) },
            Instruction::String {
                dst: r(1),
                value: "ownership-result".to_string(),
            },
            Instruction::Return { src: r(1) },
        ]
    );

    let bytes = encode_canonical(owned.program(), CodecLimits::default())
        .expect("ownership candidate encodes canonically");
    let decoded = decode_canonical(&bytes, CodecLimits::default())
        .expect("ownership candidate passes independent FLBC decode");
    let decoded = validate_ownership_candidate(
        &raw,
        decoded,
        owned.witness().clone(),
        OwnershipLimits::default(),
    )
    .expect("decoded candidate rebinds to the source and witness");
    assert_eq!(
        encode_canonical(decoded.program(), CodecLimits::default())
            .expect("decoded ownership candidate re-encodes"),
        bytes
    );

    shadow::enable();
    let completed = returned(execute(decoded.program(), ExecutionLimits::default(), None));
    assert_eq!(
        string_contents(&completed.value),
        "ownership-result",
        "eager release does not change the returned ABI value"
    );
    drop(completed);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "ownership-inserted execution drains Marrow");
    let lifetime_events: Vec<_> = events
        .iter()
        .filter(|event| {
            matches!(
                event.kind,
                shadow::EventKind::Alloc | shadow::EventKind::Release
            )
        })
        .map(|event| (event.kind, event.tag))
        .collect();
    assert_eq!(
        lifetime_events,
        vec![
            (shadow::EventKind::Alloc, Some(0)),
            (shadow::EventKind::Release, Some(0)),
            (shadow::EventKind::Alloc, Some(1)),
            (shadow::EventKind::Release, Some(1)),
        ],
        "the dead first String is released before the returned String allocates"
    );
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "eager drops preserve the single Marrow ownership domain"
    );
}

#[test]
fn straight_line_register_reuse_releases_each_value_epoch_without_leaking() {
    let _guard = lock();
    let source = validated(vec![function(
        0,
        0,
        3,
        vec![
            Instruction::String {
                dst: r(0),
                value: "initial".to_string(),
            },
            Instruction::Copy {
                dst: r(0),
                src: r(0),
            },
            Instruction::Copy {
                dst: r(1),
                src: r(0),
            },
            Instruction::String {
                dst: r(0),
                value: "first".to_string(),
            },
            Instruction::String {
                dst: r(0),
                value: "second".to_string(),
            },
            Instruction::Copy {
                dst: r(2),
                src: r(0),
            },
            Instruction::Return { src: r(2) },
        ],
    )]);
    let owned = insert_ownership(&source, OwnershipLimits::default())
        .expect("straight-line register reuse receives exact value epochs");
    assert_eq!(
        owned.witness().canonical_text(),
        concat!(
            "flbc-ownership/18\n",
            "function f0 mode=inserted-linear-reuse result=owned source=7 emitted=9 drops=2 moves=3 redefs=3 edges=0 extern_consumes=0 call_consumes=0 closure_consumes=0 apply_consumes=0 borrowed_results=0 raw_results=0 owned_callable_results=0 scalar_callable_results=0\n",
        )
    );
    assert_eq!(
        owned.program().functions()[0].code,
        vec![
            Instruction::String {
                dst: r(0),
                value: "initial".to_string(),
            },
            Instruction::Move {
                dst: r(0),
                src: r(0),
            },
            Instruction::Move {
                dst: r(1),
                src: r(0),
            },
            Instruction::Drop { src: r(1) },
            Instruction::String {
                dst: r(0),
                value: "first".to_string(),
            },
            Instruction::Drop { src: r(0) },
            Instruction::String {
                dst: r(0),
                value: "second".to_string(),
            },
            Instruction::Move {
                dst: r(2),
                src: r(0),
            },
            Instruction::Return { src: r(2) },
        ]
    );

    let bytes = encode_canonical(owned.program(), CodecLimits::default())
        .expect("register-reuse candidate encodes canonically");
    let decoded = decode_canonical(&bytes, CodecLimits::default())
        .expect("register-reuse candidate remains ordinary valid FLBC");
    let rebound = validate_ownership_candidate(
        &source,
        decoded,
        owned.witness().clone(),
        OwnershipLimits::default(),
    )
    .expect("decoded register-reuse candidate rebinds to every source epoch");

    let raw = returned(execute(&source, ExecutionLimits::default(), None));
    assert_eq!(string_contents(&raw.value), "second");
    drop(raw);

    shadow::enable();
    let completed = returned(execute(rebound.program(), ExecutionLimits::default(), None));
    assert_eq!(string_contents(&completed.value), "second");
    drop(completed);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "register reuse drains every Marrow value epoch");
    let lifetime_events: Vec<_> = events
        .iter()
        .filter(|event| {
            matches!(
                event.kind,
                shadow::EventKind::Alloc | shadow::EventKind::Release
            )
        })
        .map(|event| (event.kind, event.tag))
        .collect();
    assert_eq!(
        lifetime_events,
        vec![
            (shadow::EventKind::Alloc, Some(0)),
            (shadow::EventKind::Release, Some(0)),
            (shadow::EventKind::Alloc, Some(1)),
            (shadow::EventKind::Release, Some(1)),
            (shadow::EventKind::Alloc, Some(2)),
            (shadow::EventKind::Release, Some(2)),
        ],
        "each overwritten allocation is released before the next value epoch"
    );
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "self-transfer and register reuse stay inside one Marrow ownership domain"
    );
}

#[test]
fn acyclic_cfg_register_reuse_executes_both_value_epochs_without_leaking() {
    let _guard = lock();
    for (condition, expected_result) in [(0, "zero"), (1, "nonzero")] {
        let source = validated(vec![function(
            0,
            0,
            4,
            vec![
                Instruction::String {
                    dst: r(0),
                    value: "initial".to_string(),
                },
                Instruction::Nat {
                    dst: r(1),
                    value: condition,
                },
                Instruction::JumpIfZero {
                    cond: r(1),
                    zero: pc(3),
                    nonzero: pc(5),
                },
                Instruction::String {
                    dst: r(0),
                    value: "zero".to_string(),
                },
                Instruction::Jump { target: pc(6) },
                Instruction::String {
                    dst: r(0),
                    value: "nonzero".to_string(),
                },
                Instruction::Copy {
                    dst: r(2),
                    src: r(0),
                },
                Instruction::Return { src: r(2) },
            ],
        )]);
        let owned = insert_ownership(&source, OwnershipLimits::default())
            .expect("acyclic register reuse receives path-specific ownership");
        assert_eq!(
            owned.witness().canonical_text(),
            concat!(
                "flbc-ownership/18\n",
                "function f0 mode=inserted-acyclic-cfg-reuse result=owned source=8 emitted=14 drops=3 moves=1 redefs=2 edges=3 extern_consumes=0 call_consumes=0 closure_consumes=0 apply_consumes=0 borrowed_results=0 raw_results=0 owned_callable_results=0 scalar_callable_results=0\n",
            )
        );

        let bytes = encode_canonical(owned.program(), CodecLimits::default())
            .expect("acyclic reuse candidate encodes canonically");
        let decoded = decode_canonical(&bytes, CodecLimits::default())
            .expect("acyclic reuse candidate decodes");
        let rebound = validate_ownership_candidate(
            &source,
            decoded,
            owned.witness().clone(),
            OwnershipLimits::default(),
        )
        .expect("decoded candidate rebinds to every path-local value");

        let raw = returned(execute(&source, ExecutionLimits::default(), None));
        assert_eq!(string_contents(&raw.value), expected_result);
        drop(raw);

        shadow::enable();
        let completed = returned(execute(rebound.program(), ExecutionLimits::default(), None));
        assert_eq!(string_contents(&completed.value), expected_result);
        drop(completed);
        let (events, live) = shadow::disable_and_drain();
        assert_eq!(live, 0, "each acyclic reuse path drains Marrow");
        let lifetime_events: Vec<_> = events
            .iter()
            .filter(|event| {
                matches!(
                    event.kind,
                    shadow::EventKind::Alloc | shadow::EventKind::Release
                )
            })
            .map(|event| (event.kind, event.tag))
            .collect();
        assert_eq!(
            lifetime_events,
            vec![
                (shadow::EventKind::Alloc, Some(0)),
                (shadow::EventKind::Release, Some(0)),
                (shadow::EventKind::Alloc, Some(1)),
                (shadow::EventKind::Release, Some(1)),
            ],
            "the dead entry epoch is released before the selected branch epoch"
        );
        assert!(
            events.iter().all(|event| {
                event.kind != shadow::EventKind::DoubleRelease
                    && event.kind != shadow::EventKind::ForeignPointer
            }),
            "branch-local register reuse stays inside one Marrow ownership domain"
        );
    }
}

#[test]
fn cyclic_cfg_register_reuse_executes_zero_one_and_bounded_many_iterations() {
    fn source(initial_condition: u64, next_condition: u64) -> ValidatedProgram {
        validated(vec![function(
            0,
            0,
            2,
            vec![
                Instruction::String {
                    dst: r(1),
                    value: "initial".to_string(),
                },
                Instruction::Nat {
                    dst: r(0),
                    value: initial_condition,
                },
                Instruction::JumpIfZero {
                    cond: r(0),
                    zero: pc(6),
                    nonzero: pc(3),
                },
                Instruction::String {
                    dst: r(1),
                    value: "iteration".to_string(),
                },
                Instruction::Nat {
                    dst: r(0),
                    value: next_condition,
                },
                Instruction::Jump { target: pc(2) },
                Instruction::Return { src: r(1) },
            ],
        )])
    }

    fn lower_and_rebind(source: &ValidatedProgram) -> fln_comp::flbc::OwnershipProgram {
        let owned = insert_ownership(source, OwnershipLimits::default())
            .expect("cyclic register reuse receives fixed-point ownership");
        assert_eq!(
            owned.witness().canonical_text(),
            concat!(
                "flbc-ownership/18\n",
                "function f0 mode=inserted-cyclic-cfg-reuse result=owned source=7 emitted=13 drops=3 moves=0 redefs=2 edges=3 extern_consumes=0 call_consumes=0 closure_consumes=0 apply_consumes=0 borrowed_results=0 raw_results=0 owned_callable_results=0 scalar_callable_results=0\n",
            )
        );
        let bytes = encode_canonical(owned.program(), CodecLimits::default())
            .expect("cyclic reuse candidate encodes canonically");
        let decoded = decode_canonical(&bytes, CodecLimits::default())
            .expect("cyclic reuse candidate decodes");
        let rebound = validate_ownership_candidate(
            source,
            decoded,
            owned.witness().clone(),
            OwnershipLimits::default(),
        )
        .expect("independent fixed point rebinds the runtime candidate");
        assert_eq!(
            encode_canonical(rebound.program(), CodecLimits::default())
                .expect("rebound cyclic reuse candidate re-encodes"),
            bytes
        );
        rebound
    }

    fn lifetimes(events: &[shadow::ShadowEvent]) -> Vec<(shadow::EventKind, Option<u64>)> {
        events
            .iter()
            .filter(|event| {
                matches!(
                    event.kind,
                    shadow::EventKind::Alloc | shadow::EventKind::Release
                )
            })
            .map(|event| (event.kind, event.tag))
            .collect()
    }

    fn assert_clean(events: &[shadow::ShadowEvent]) {
        assert!(events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }));
    }

    let _guard = lock();

    let zero_trip = lower_and_rebind(&source(0, 0));
    shadow::enable();
    let completed = returned(execute(
        zero_trip.program(),
        ExecutionLimits::default(),
        None,
    ));
    assert_eq!(string_contents(&completed.value), "initial");
    drop(completed);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "zero-trip cyclic reuse drains Marrow");
    assert_eq!(
        lifetimes(&events),
        vec![
            (shadow::EventKind::Alloc, Some(0)),
            (shadow::EventKind::Release, Some(0)),
        ]
    );
    assert_clean(&events);

    let one_trip = lower_and_rebind(&source(1, 0));
    shadow::enable();
    let completed = returned(execute(
        one_trip.program(),
        ExecutionLimits::default(),
        None,
    ));
    assert_eq!(string_contents(&completed.value), "iteration");
    drop(completed);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "one-trip cyclic reuse drains both value epochs");
    assert_eq!(
        lifetimes(&events),
        vec![
            (shadow::EventKind::Alloc, Some(0)),
            (shadow::EventKind::Release, Some(0)),
            (shadow::EventKind::Alloc, Some(1)),
            (shadow::EventKind::Release, Some(1)),
        ],
        "the prior loop-carried value retires before its replacement allocates"
    );
    assert_clean(&events);

    let looping = lower_and_rebind(&source(1, 1));
    shadow::enable();
    let stopped = execute(
        looping.program(),
        ExecutionLimits {
            max_steps: 15,
            max_stack_depth: 8,
            ..ExecutionLimits::default()
        },
        None,
    );
    assert_eq!(stopped.authority(), Authority::NonAuthoritative);
    match stopped {
        Outcome::Inconclusive(inconclusive) => match inconclusive.cause {
            InconclusiveCause::ResourceExhausted { usage } => {
                assert!(usage.is_genuine_exhaustion());
                assert_eq!(usage.allowed, 15);
                assert_eq!(usage.observed, 16);
                assert_eq!(usage.reason, ResourceReason::ExecutionSteps);
            }
            other => panic!("expected cyclic reuse step exhaustion, got {other:?}"),
        },
        other => panic!("expected cyclic reuse Inconclusive, got {other:?}"),
    }
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "bounded repeated replacement tears down the current value epoch"
    );
    assert_eq!(
        lifetimes(&events),
        vec![
            (shadow::EventKind::Alloc, Some(0)),
            (shadow::EventKind::Release, Some(0)),
            (shadow::EventKind::Alloc, Some(1)),
            (shadow::EventKind::Release, Some(1)),
            (shadow::EventKind::Alloc, Some(2)),
            (shadow::EventKind::Release, Some(2)),
        ]
    );
    assert_clean(&events);
}

#[test]
fn preowned_flbc_is_checked_before_golem_and_preserves_transfer_events() {
    let _guard = lock();
    let source = validated(vec![function(
        0,
        0,
        4,
        vec![
            Instruction::String {
                dst: r(0),
                value: "moved".to_string(),
            },
            Instruction::Move {
                dst: r(1),
                src: r(0),
            },
            Instruction::String {
                dst: r(2),
                value: "dropped-first".to_string(),
            },
            Instruction::Drop { src: r(2) },
            Instruction::Drop { src: r(1) },
            Instruction::String {
                dst: r(3),
                value: "returned".to_string(),
            },
            Instruction::Return { src: r(3) },
        ],
    )]);
    let owned = insert_ownership(&source, OwnershipLimits::default())
        .expect("balanced pre-owned FLBC passes the independent state walk");
    assert_eq!(owned.program().functions(), source.functions());
    assert_eq!(
        owned.witness().canonical_text(),
        concat!(
            "flbc-ownership/18\n",
            "function f0 mode=validated-existing-ownership result=owned source=7 emitted=7 drops=0 moves=0 existing_drops=2 existing_moves=1 redefs=0 edges=0 extern_consumes=0 call_consumes=0 closure_consumes=0 apply_consumes=0 borrowed_results=0 raw_results=0 owned_callable_results=0 scalar_callable_results=0\n",
        )
    );
    let bytes = encode_canonical(owned.program(), CodecLimits::default())
        .expect("pre-owned FLBC encodes canonically");
    let decoded = decode_canonical(&bytes, CodecLimits::default()).expect("pre-owned FLBC decodes");
    let rebound = validate_ownership_candidate(
        &source,
        decoded,
        owned.witness().clone(),
        OwnershipLimits::default(),
    )
    .expect("decoded pre-owned FLBC repeats the state walk and count binding");

    shadow::enable();
    let completed = returned(execute(rebound.program(), ExecutionLimits::default(), None));
    assert_eq!(string_contents(&completed.value), "returned");
    drop(completed);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "validated pre-owned execution drains Marrow");
    let lifetime_events: Vec<_> = events
        .iter()
        .filter(|event| {
            matches!(
                event.kind,
                shadow::EventKind::Alloc | shadow::EventKind::Release
            )
        })
        .map(|event| (event.kind, event.tag))
        .collect();
    assert_eq!(
        lifetime_events,
        vec![
            (shadow::EventKind::Alloc, Some(0)),
            (shadow::EventKind::Alloc, Some(1)),
            (shadow::EventKind::Release, Some(1)),
            (shadow::EventKind::Release, Some(0)),
            (shadow::EventKind::Alloc, Some(2)),
            (shadow::EventKind::Release, Some(2)),
        ],
        "Move transfers without a retain-release pair and explicit Drops keep source order"
    );
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "validated pre-owned execution stays inside one Marrow ownership domain"
    );

    let invalid = validated(vec![function(
        0,
        0,
        2,
        vec![
            Instruction::String {
                dst: r(0),
                value: "source".to_string(),
            },
            Instruction::String {
                dst: r(1),
                value: "live-destination".to_string(),
            },
            Instruction::Move {
                dst: r(1),
                src: r(0),
            },
            Instruction::Return { src: r(1) },
        ],
    )]);
    shadow::enable();
    assert!(matches!(
        insert_ownership(&invalid, OwnershipLimits::default()),
        Err(OwnershipError::OwnershipOverwrite {
            source_position: 2,
            register,
            ..
        }) if register == r(1)
    ));
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0);
    assert!(
        events.is_empty(),
        "invalid pre-owned input refuses before any Marrow object exists"
    );
}

#[test]
fn fir_acyclic_cfg_ownership_executes_both_edges_with_balanced_marrow() {
    fn source(condition: u64) -> fir::ValidatedProgram {
        let program = fir::Program::new(
            fir::FunctionId::new(0),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            vec![fir::Function {
                id: fir::FunctionId::new(0),
                parameters: Vec::new(),
                parameter_ownership: Vec::new(),
                result: fir::ValueType::String,
                result_ownership: CallableResultOwnership::Owned,
                blocks: vec![
                    fir::Block {
                        id: fir::BlockId::new(0),
                        bindings: vec![
                            fir::Binding {
                                id: fir::ValueId::new(0),
                                ty: fir::ValueType::String,
                                operation: fir::Operation::String("branch-owned".to_string()),
                            },
                            fir::Binding {
                                id: fir::ValueId::new(1),
                                ty: fir::ValueType::String,
                                operation: fir::Operation::String("shared-return".to_string()),
                            },
                            fir::Binding {
                                id: fir::ValueId::new(2),
                                ty: fir::ValueType::Nat,
                                operation: fir::Operation::Nat(condition),
                            },
                        ],
                        terminator: fir::Terminator::BranchZero {
                            condition: fir::ValueId::new(2),
                            zero: fir::BlockId::new(1),
                            nonzero: fir::BlockId::new(2),
                        },
                    },
                    fir::Block {
                        id: fir::BlockId::new(1),
                        bindings: vec![
                            fir::Binding {
                                id: fir::ValueId::new(3),
                                ty: fir::ValueType::String,
                                operation: fir::Operation::Alias(fir::ValueId::new(0)),
                            },
                            fir::Binding {
                                id: fir::ValueId::new(4),
                                ty: fir::ValueType::String,
                                operation: fir::Operation::String("left-only".to_string()),
                            },
                        ],
                        terminator: fir::Terminator::Jump {
                            target: fir::BlockId::new(3),
                        },
                    },
                    fir::Block {
                        id: fir::BlockId::new(2),
                        bindings: Vec::new(),
                        terminator: fir::Terminator::Jump {
                            target: fir::BlockId::new(3),
                        },
                    },
                    fir::Block {
                        id: fir::BlockId::new(3),
                        bindings: Vec::new(),
                        terminator: fir::Terminator::Return {
                            value: fir::ValueId::new(1),
                        },
                    },
                ],
            }],
        );
        fir::validate(program, fir::ValidationLimits::default())
            .expect("acyclic branch and join are valid FIR")
    }

    let _guard = lock();
    for (condition, expected_lifetimes) in [
        (
            0,
            vec![
                (shadow::EventKind::Alloc, Some(0)),
                (shadow::EventKind::Alloc, Some(1)),
                (shadow::EventKind::Release, Some(0)),
                (shadow::EventKind::Alloc, Some(2)),
                (shadow::EventKind::Release, Some(2)),
                (shadow::EventKind::Release, Some(1)),
            ],
        ),
        (
            1,
            vec![
                (shadow::EventKind::Alloc, Some(0)),
                (shadow::EventKind::Alloc, Some(1)),
                (shadow::EventKind::Release, Some(0)),
                (shadow::EventKind::Release, Some(1)),
            ],
        ),
    ] {
        let source = source(condition);
        let raw = fir::lower_to_flbc(&source).expect("validated branch FIR lowers");
        let owned = fir::lower_to_flbc_with_ownership(&source, OwnershipLimits::default())
            .expect("acyclic CFG ownership insertion validates");
        assert_eq!(
            owned.witness().canonical_text(),
            concat!(
                "flbc-ownership/18\n",
                "function f0 mode=inserted-acyclic-cfg result=owned source=9 emitted=18 drops=5 moves=1 redefs=0 edges=4 extern_consumes=0 call_consumes=0 closure_consumes=0 apply_consumes=0 borrowed_results=0 raw_results=0 owned_callable_results=0 scalar_callable_results=0\n",
            )
        );
        assert_eq!(
            &owned.program().functions()[0].code[4..=5],
            &[
                Instruction::Move {
                    dst: r(3),
                    src: r(0),
                },
                Instruction::Drop { src: r(3) },
            ],
            "the final alias transfers ownership without a retain and redundant source drop"
        );

        let bytes = encode_canonical(owned.program(), CodecLimits::default())
            .expect("ownership CFG encodes canonically");
        let decoded = decode_canonical(&bytes, CodecLimits::default())
            .expect("ownership CFG decodes as ordinary valid FLBC");
        let decoded = validate_ownership_candidate(
            &raw,
            decoded,
            owned.witness().clone(),
            OwnershipLimits::default(),
        )
        .expect("decoded CFG rebinds to source, edge layout, and witness");

        shadow::enable();
        let completed = returned(execute(decoded.program(), ExecutionLimits::default(), None));
        assert_eq!(string_contents(&completed.value), "shared-return");
        drop(completed);
        let (events, live) = shadow::disable_and_drain();
        assert_eq!(live, 0, "each branch drains every Marrow object");
        let lifetimes: Vec<_> = events
            .iter()
            .filter(|event| {
                matches!(
                    event.kind,
                    shadow::EventKind::Alloc | shadow::EventKind::Release
                )
            })
            .map(|event| (event.kind, event.tag))
            .collect();
        assert_eq!(
            lifetimes, expected_lifetimes,
            "each edge executes only its canonical path-specific releases"
        );
        assert!(
            events.iter().all(|event| {
                event.kind != shadow::EventKind::DoubleRelease
                    && event.kind != shadow::EventKind::ForeignPointer
            }),
            "CFG ownership keeps one Marrow ownership domain"
        );
    }
}

#[test]
fn fir_cyclic_cfg_ownership_returns_or_stops_bounded_without_leaking() {
    fn source(condition: u64) -> fir::ValidatedProgram {
        let program = fir::Program::new(
            fir::FunctionId::new(0),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            vec![fir::Function {
                id: fir::FunctionId::new(0),
                parameters: Vec::new(),
                parameter_ownership: Vec::new(),
                result: fir::ValueType::String,
                result_ownership: CallableResultOwnership::Owned,
                blocks: vec![
                    fir::Block {
                        id: fir::BlockId::new(0),
                        bindings: vec![
                            fir::Binding {
                                id: fir::ValueId::new(0),
                                ty: fir::ValueType::String,
                                operation: fir::Operation::String("loop-return".to_string()),
                            },
                            fir::Binding {
                                id: fir::ValueId::new(1),
                                ty: fir::ValueType::Nat,
                                operation: fir::Operation::Nat(condition),
                            },
                        ],
                        terminator: fir::Terminator::Jump {
                            target: fir::BlockId::new(1),
                        },
                    },
                    fir::Block {
                        id: fir::BlockId::new(1),
                        bindings: Vec::new(),
                        terminator: fir::Terminator::BranchZero {
                            condition: fir::ValueId::new(1),
                            zero: fir::BlockId::new(3),
                            nonzero: fir::BlockId::new(2),
                        },
                    },
                    fir::Block {
                        id: fir::BlockId::new(2),
                        bindings: vec![
                            fir::Binding {
                                id: fir::ValueId::new(2),
                                ty: fir::ValueType::String,
                                operation: fir::Operation::String("iteration-dead".to_string()),
                            },
                            fir::Binding {
                                id: fir::ValueId::new(3),
                                ty: fir::ValueType::String,
                                operation: fir::Operation::Alias(fir::ValueId::new(0)),
                            },
                        ],
                        terminator: fir::Terminator::Jump {
                            target: fir::BlockId::new(1),
                        },
                    },
                    fir::Block {
                        id: fir::BlockId::new(3),
                        bindings: Vec::new(),
                        terminator: fir::Terminator::Return {
                            value: fir::ValueId::new(0),
                        },
                    },
                ],
            }],
        );
        fir::validate(program, fir::ValidationLimits::default())
            .expect("loop header, body, and exit are valid FIR")
    }

    fn lower_and_rebind(
        source: &fir::ValidatedProgram,
    ) -> (ValidatedProgram, fln_comp::flbc::OwnershipProgram) {
        let raw = fir::lower_to_flbc(source).expect("validated cyclic FIR lowers");
        let owned = fir::lower_to_flbc_with_ownership(source, OwnershipLimits::default())
            .expect("cyclic CFG ownership insertion validates");
        assert_eq!(
            owned.witness().canonical_text(),
            concat!(
                "flbc-ownership/18\n",
                "function f0 mode=inserted-cyclic-cfg result=owned source=8 emitted=15 drops=3 moves=0 redefs=0 edges=4 extern_consumes=0 call_consumes=0 closure_consumes=0 apply_consumes=0 borrowed_results=0 raw_results=0 owned_callable_results=0 scalar_callable_results=0\n",
            )
        );
        let bytes = encode_canonical(owned.program(), CodecLimits::default())
            .expect("cyclic ownership CFG encodes canonically");
        let decoded = decode_canonical(&bytes, CodecLimits::default())
            .expect("cyclic ownership CFG decodes as ordinary valid FLBC");
        let rebound = validate_ownership_candidate(
            &raw,
            decoded,
            owned.witness().clone(),
            OwnershipLimits::default(),
        )
        .expect("decoded cycle rebinds to source, fixed point, layout, and witness");
        assert_eq!(
            encode_canonical(rebound.program(), CodecLimits::default())
                .expect("rebound cycle re-encodes"),
            bytes
        );
        (raw, rebound)
    }

    let _guard = lock();
    let returning_source = source(0);
    let (returning_raw, returning_owned) = lower_and_rebind(&returning_source);
    assert_eq!(
        returning_raw.functions()[0].code,
        vec![
            Instruction::String {
                dst: r(0),
                value: "loop-return".to_string(),
            },
            Instruction::Nat {
                dst: r(1),
                value: 0,
            },
            Instruction::Jump { target: pc(3) },
            Instruction::JumpIfZero {
                cond: r(1),
                zero: pc(7),
                nonzero: pc(4),
            },
            Instruction::String {
                dst: r(2),
                value: "iteration-dead".to_string(),
            },
            Instruction::Copy {
                dst: r(3),
                src: r(0),
            },
            Instruction::Jump { target: pc(3) },
            Instruction::Return { src: r(0) },
        ]
    );
    assert_eq!(
        returning_owned.program().functions()[0].code,
        vec![
            Instruction::String {
                dst: r(0),
                value: "loop-return".to_string(),
            },
            Instruction::Nat {
                dst: r(1),
                value: 0,
            },
            Instruction::Jump { target: pc(10) },
            Instruction::JumpIfZero {
                cond: r(1),
                zero: pc(11),
                nonzero: pc(13),
            },
            Instruction::String {
                dst: r(2),
                value: "iteration-dead".to_string(),
            },
            Instruction::Drop { src: r(2) },
            Instruction::Copy {
                dst: r(3),
                src: r(0),
            },
            Instruction::Drop { src: r(3) },
            Instruction::Jump { target: pc(14) },
            Instruction::Return { src: r(0) },
            Instruction::Jump { target: pc(3) },
            Instruction::Drop { src: r(1) },
            Instruction::Jump { target: pc(9) },
            Instruction::Jump { target: pc(4) },
            Instruction::Jump { target: pc(3) },
        ]
    );

    shadow::enable();
    let completed = returned(execute(
        returning_owned.program(),
        ExecutionLimits::default(),
        None,
    ));
    assert_eq!(string_contents(&completed.value), "loop-return");
    drop(completed);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "the loop exit drains its returned Marrow object");
    let lifetimes: Vec<_> = events
        .iter()
        .filter(|event| {
            matches!(
                event.kind,
                shadow::EventKind::Alloc | shadow::EventKind::Release
            )
        })
        .map(|event| (event.kind, event.tag))
        .collect();
    assert_eq!(
        lifetimes,
        vec![
            (shadow::EventKind::Alloc, Some(0)),
            (shadow::EventKind::Release, Some(0)),
        ]
    );
    assert!(events.iter().all(|event| {
        event.kind != shadow::EventKind::DoubleRelease
            && event.kind != shadow::EventKind::ForeignPointer
    }));

    let looping_source = source(1);
    let (_, looping_owned) = lower_and_rebind(&looping_source);
    shadow::enable();
    let stopped = execute(
        looping_owned.program(),
        ExecutionLimits {
            max_steps: 14,
            max_stack_depth: 8,
            ..ExecutionLimits::default()
        },
        None,
    );
    assert_eq!(stopped.authority(), Authority::NonAuthoritative);
    match stopped {
        Outcome::Inconclusive(inconclusive) => match inconclusive.cause {
            InconclusiveCause::ResourceExhausted { usage } => {
                assert!(usage.is_genuine_exhaustion());
                assert_eq!(usage.allowed, 14);
                assert_eq!(usage.observed, 15);
                assert_eq!(usage.reason, ResourceReason::ExecutionSteps);
            }
            other => panic!("expected loop step exhaustion, got {other:?}"),
        },
        other => panic!("expected cyclic Inconclusive, got {other:?}"),
    }
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "bounded nontermination tears down the loop's live register graph"
    );
    let lifetimes: Vec<_> = events
        .iter()
        .filter(|event| {
            matches!(
                event.kind,
                shadow::EventKind::Alloc | shadow::EventKind::Release
            )
        })
        .map(|event| (event.kind, event.tag))
        .collect();
    assert_eq!(
        lifetimes,
        vec![
            (shadow::EventKind::Alloc, Some(0)),
            (shadow::EventKind::Alloc, Some(1)),
            (shadow::EventKind::Release, Some(1)),
            (shadow::EventKind::Release, Some(0)),
        ],
        "each completed loop iteration releases its dead heap value before retry"
    );
    assert!(events.iter().all(|event| {
        event.kind != shadow::EventKind::DoubleRelease
            && event.kind != shadow::EventKind::ForeignPointer
    }));
}

#[test]
fn generated_contract_intrinsics_compile_from_core_expr_and_execute_on_marrow_values() {
    fn binding(
        row: &str,
        arguments: Vec<fir::ValueType>,
        result: fir::ValueType,
    ) -> ingress::IntrinsicBinding {
        let generated = EXTERN_ROWS
            .iter()
            .find(|candidate| candidate.id == row)
            .expect("implemented row remains in the generated extern contract");
        assert_eq!(generated.effect, "pure");
        assert_eq!(usize::try_from(generated.arity).ok(), Some(arguments.len()));
        ingress::IntrinsicBinding {
            name: Name::from_components(generated.name.split('.')),
            universe_arity: usize::try_from(generated.levels).expect("u32 fits usize"),
            row: generated.id.to_string(),
            argument_ownership: contract_argument_ownership(generated.id, arguments.len()),
            result_ownership: contract_result_ownership(generated.id),
            arguments,
            result,
            effect: fir::EffectClass::Pure,
        }
    }

    fn call(name: &[&str], arguments: impl IntoIterator<Item = Expr>) -> Expr {
        arguments.into_iter().fold(
            Expr::const_(Name::from_components(name.iter().copied()), Vec::new()),
            Expr::app,
        )
    }

    fn compile(source: &Expr, catalog: &[ingress::IntrinsicBinding]) -> ValidatedProgram {
        let ingress = ingress::lower_closed_expr_with_intrinsics(
            source,
            catalog,
            ingress::IngressLimits::default(),
        )
        .expect("typed direct intrinsic application enters FIR");
        let lowered =
            fir::lower_to_flbc(ingress.fir()).expect("validated ingress lowers through FIR");
        let bytes = encode_canonical(&lowered, CodecLimits::default())
            .expect("canonical direct-application FLBC");
        let decoded = decode_canonical(&bytes, CodecLimits::default())
            .expect("independent direct-application FLBC validation");
        assert_eq!(
            encode_canonical(&decoded, CodecLimits::default()).expect("canonical re-encoding"),
            bytes
        );
        decoded
    }

    let _guard = lock();
    let catalog = [
        binding(
            "extern:String.append",
            vec![fir::ValueType::String, fir::ValueType::String],
            fir::ValueType::String,
        ),
        binding(
            "extern:Nat.add",
            vec![fir::ValueType::Nat, fir::ValueType::Nat],
            fir::ValueType::Nat,
        ),
    ];
    let nat_source = call(
        &["Nat", "add"],
        [
            Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(20))),
            Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(22))),
        ],
    );
    let string_source = call(
        &["String", "append"],
        [
            Expr::lit(Literal::Str("core-".to_string())),
            Expr::lit(Literal::Str("golem".to_string())),
        ],
    );

    let nat_program = compile(&nat_source, &catalog);
    let string_program = compile(&string_source, &catalog);
    shadow::enable();
    let nat = returned(execute(&nat_program, ExecutionLimits::default(), None));
    assert_eq!(nat.value.unbox(), 42);
    drop(nat);
    let string = returned(execute(&string_program, ExecutionLimits::default(), None));
    assert_eq!(string_contents(&string.value), "core-golem");
    drop(string);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "direct intrinsic execution releases every object");
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "contract-bound direct calls preserve Marrow ownership"
    );
}

#[test]
fn typed_first_order_core_functions_execute_through_canonical_flbc_calls() {
    fn call(name: &[&str], arguments: impl IntoIterator<Item = Expr>) -> Expr {
        arguments.into_iter().fold(
            Expr::const_(Name::from_components(name.iter().copied()), Vec::new()),
            Expr::app,
        )
    }

    let generated = EXTERN_ROWS
        .iter()
        .find(|candidate| candidate.id == "extern:Nat.add")
        .expect("Nat.add remains in the generated extern contract");
    assert_eq!(generated.name, "Nat.add");
    assert_eq!(generated.effect, "pure");
    assert_eq!(generated.arity, 2);
    let add = ingress::IntrinsicBinding {
        name: Name::from_components(generated.name.split('.')),
        universe_arity: usize::try_from(generated.levels).expect("u32 fits usize"),
        row: generated.id.to_string(),
        argument_ownership: contract_argument_ownership(generated.id, 2),
        result_ownership: contract_result_ownership(generated.id),
        arguments: vec![fir::ValueType::Nat, fir::ValueType::Nat],
        result: fir::ValueType::Nat,
        effect: fir::EffectClass::Pure,
    };
    let inc = ingress::FunctionBinding {
        name: Name::from_components(["User", "inc"]),
        universe_arity: 0,
        parameters: vec![fir::ValueType::Nat],
        parameter_ownership: vec![ArgumentOwnership::Borrowed],
        result: fir::ValueType::Nat,
        result_ownership: CallableResultOwnership::Scalar,
        body: call(
            &["Nat", "add"],
            [
                Expr::bvar(0).expect("small de Bruijn index"),
                Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(1))),
            ],
        ),
    };
    let twice = ingress::FunctionBinding {
        name: Name::from_components(["User", "twice"]),
        universe_arity: 0,
        parameters: vec![fir::ValueType::Nat],
        parameter_ownership: vec![ArgumentOwnership::Borrowed],
        result: fir::ValueType::Nat,
        result_ownership: CallableResultOwnership::Scalar,
        body: call(
            &["User", "inc"],
            [call(
                &["User", "inc"],
                [Expr::bvar(0).expect("small de Bruijn index")],
            )],
        ),
    };
    let source = call(
        &["User", "twice"],
        [Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(
            40,
        )))],
    );
    let ingress = ingress::lower_closed_expr_with_catalogs(
        &source,
        &[add],
        &[],
        &[twice, inc],
        ingress::IngressLimits::default(),
    )
    .expect("typed first-order bodies enter validated FIR");
    assert_eq!(ingress.work().function_calls, 3);
    assert_eq!(ingress.work().intrinsic_calls, 1);
    assert_eq!(ingress.work().generated_functions, 3);
    assert!(
        ingress
            .fir()
            .canonical_text()
            .contains("v1:nat = call f2 [v0]")
    );

    let lowered =
        fir::lower_to_flbc(ingress.fir()).expect("first-order FIR lowers through validation");
    let bytes =
        encode_canonical(&lowered, CodecLimits::default()).expect("canonical first-order FLBC");
    let decoded = decode_canonical(&bytes, CodecLimits::default())
        .expect("independent first-order FLBC validation");
    assert_eq!(
        encode_canonical(&decoded, CodecLimits::default()).expect("canonical re-encoding"),
        bytes
    );

    let _guard = lock();
    shadow::enable();
    let completed = returned(execute(&decoded, ExecutionLimits::default(), None));
    assert_eq!(completed.value.unbox(), 42);
    assert_eq!(completed.usage.peak_stack_depth, 3);
    drop(completed);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "first-order execution releases every ABI object");
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "Core-to-FIR direct calls preserve Marrow ownership"
    );
}

#[test]
fn typed_local_core_closures_execute_nat_and_string_captures_with_balanced_ownership() {
    fn call(name: &[&str], arguments: impl IntoIterator<Item = Expr>) -> Expr {
        arguments.into_iter().fold(
            Expr::const_(Name::from_components(name.iter().copied()), Vec::new()),
            Expr::app,
        )
    }

    fn intrinsic(
        row: &str,
        arguments: Vec<fir::ValueType>,
        result: fir::ValueType,
    ) -> ingress::IntrinsicBinding {
        let generated = EXTERN_ROWS
            .iter()
            .find(|candidate| candidate.id == row)
            .expect("closure intrinsic remains in the generated contract");
        assert_eq!(generated.effect, "pure");
        assert_eq!(usize::try_from(generated.arity).ok(), Some(arguments.len()));
        ingress::IntrinsicBinding {
            name: Name::from_components(generated.name.split('.')),
            universe_arity: usize::try_from(generated.levels).expect("u32 fits usize"),
            row: generated.id.to_string(),
            argument_ownership: contract_argument_ownership(generated.id, arguments.len()),
            result_ownership: contract_result_ownership(generated.id),
            arguments,
            result,
            effect: fir::EffectClass::Pure,
        }
    }

    fn lambda(name: &str, body: Expr) -> Expr {
        Expr::lam(
            Name::from_components([name]),
            Expr::sort(Level::zero()),
            body,
            BinderInfo::Default,
        )
    }

    fn compile(
        source: &Expr,
        intrinsic: ingress::IntrinsicBinding,
        lambda: &Expr,
        parameter: fir::ValueType,
        result: fir::ValueType,
    ) -> ValidatedProgram {
        let annotation = ingress::LambdaBinding {
            lambda: lambda.clone(),
            parameters: vec![parameter],
            parameter_ownership: vec![ArgumentOwnership::Borrowed],
            result,
            result_ownership: callable_result_ownership(result),
            recursion: ingress::LambdaRecursion::NonRecursive,
        };
        let ingress = ingress::lower_closed_expr_with_lambdas(
            source,
            &[intrinsic],
            &[],
            &[],
            &[annotation],
            ingress::IngressLimits::default(),
        )
        .expect("typed local closure enters validated FIR");
        assert_eq!(ingress.work().source_bindings, 2);
        assert_eq!(ingress.work().capture_analysis_nodes, 5);
        assert_eq!(ingress.work().captured_values, 1);
        assert_eq!(ingress.work().elided_capture_slots, 1);
        assert_eq!(ingress.work().lambda_conversions, 1);
        assert_eq!(ingress.work().closure_applications, 1);
        assert_eq!(ingress.work().generated_closure_types, 1);
        assert_eq!(ingress.work().generated_functions, 2);
        let lowered =
            fir::lower_to_flbc(ingress.fir()).expect("typed closure FIR lowers through validation");
        let capture_widths = lowered
            .functions()
            .iter()
            .flat_map(|function| &function.code)
            .filter_map(|instruction| match instruction {
                Instruction::Closure { captures, .. } => Some(captures.len()),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(capture_widths, [1]);
        let bytes =
            encode_canonical(&lowered, CodecLimits::default()).expect("canonical closure FLBC");
        let decoded = decode_canonical(&bytes, CodecLimits::default())
            .expect("independent closure FLBC validation");
        assert_eq!(
            encode_canonical(&decoded, CodecLimits::default()).expect("canonical re-encoding"),
            bytes
        );
        decoded
    }

    let add = intrinsic(
        "extern:Nat.add",
        vec![fir::ValueType::Nat, fir::ValueType::Nat],
        fir::ValueType::Nat,
    );
    let nat_lambda = lambda(
        "incrementFromBase",
        call(
            &["Nat", "add"],
            [
                Expr::bvar(2).expect("captured base beyond unused neighbor"),
                Expr::bvar(0).expect("lambda increment"),
            ],
        ),
    );
    let nat_source = Expr::let_e(
        Name::from_components(["base"]),
        Expr::sort(Level::zero()),
        Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(40))),
        Expr::let_e(
            Name::from_components(["unused"]),
            Expr::sort(Level::zero()),
            Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(99))),
            Expr::app(
                nat_lambda.clone(),
                Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(2))),
            ),
            false,
        ),
        false,
    );
    let nat_program = compile(
        &nat_source,
        add,
        &nat_lambda,
        fir::ValueType::Nat,
        fir::ValueType::Nat,
    );

    let append = intrinsic(
        "extern:String.append",
        vec![fir::ValueType::String, fir::ValueType::String],
        fir::ValueType::String,
    );
    let string_lambda = lambda(
        "appendSuffix",
        call(
            &["String", "append"],
            [
                Expr::bvar(0).expect("lambda prefix"),
                Expr::bvar(2).expect("captured suffix beyond unused neighbor"),
            ],
        ),
    );
    let string_source = Expr::let_e(
        Name::from_components(["suffix"]),
        Expr::sort(Level::zero()),
        Expr::lit(Literal::Str("-golem".to_string())),
        Expr::let_e(
            Name::from_components(["unused"]),
            Expr::sort(Level::zero()),
            Expr::lit(Literal::Str("not-captured".to_string())),
            Expr::app(
                string_lambda.clone(),
                Expr::lit(Literal::Str("core".to_string())),
            ),
            false,
        ),
        false,
    );
    let string_program = compile(
        &string_source,
        append,
        &string_lambda,
        fir::ValueType::String,
        fir::ValueType::String,
    );

    let _guard = lock();
    shadow::enable();
    let nat = returned(execute(&nat_program, ExecutionLimits::default(), None));
    assert_eq!(nat.value.unbox(), 42);
    assert_eq!(nat.usage.peak_stack_depth, 1);
    drop(nat);
    let string = returned(execute(&string_program, ExecutionLimits::default(), None));
    assert_eq!(string_contents(&string.value), "core-golem");
    assert_eq!(string.usage.peak_stack_depth, 1);
    drop(string);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "local closure execution releases every ABI object");
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "Core-to-FIR closure conversion preserves Marrow ownership"
    );
}

#[test]
fn typed_higher_order_core_closures_pass_and_return_abi_closures() {
    fn nat(value: u64) -> Expr {
        Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(value)))
    }

    fn call(name: &[&str], arguments: impl IntoIterator<Item = Expr>) -> Expr {
        arguments.into_iter().fold(
            Expr::const_(Name::from_components(name.iter().copied()), Vec::new()),
            Expr::app,
        )
    }

    fn lambda(name: &str, body: Expr) -> Expr {
        Expr::lam(
            Name::from_components([name]),
            Expr::sort(Level::zero()),
            body,
            BinderInfo::Default,
        )
    }

    fn annotation(
        lambda: &Expr,
        parameter: fir::ValueType,
        result: fir::ValueType,
    ) -> ingress::LambdaBinding {
        ingress::LambdaBinding {
            lambda: lambda.clone(),
            parameters: vec![parameter],
            parameter_ownership: vec![ArgumentOwnership::Borrowed],
            result,
            result_ownership: callable_result_ownership(result),
            recursion: ingress::LambdaRecursion::NonRecursive,
        }
    }

    fn compile(
        source: &Expr,
        intrinsics: &[ingress::IntrinsicBinding],
        lambdas: &[ingress::LambdaBinding],
        expected_capture_widths: &[usize],
    ) -> ValidatedProgram {
        let ingressed = ingress::lower_closed_expr_with_lambdas(
            source,
            intrinsics,
            &[],
            &[],
            lambdas,
            ingress::IngressLimits::default(),
        )
        .expect("typed higher-order closure enters validated FIR");
        assert_eq!(ingressed.work().lambda_conversions, 2);
        assert_eq!(ingressed.work().closure_applications, 2);
        assert_eq!(ingressed.work().generated_closure_types, 2);
        assert_eq!(ingressed.work().generated_functions, 3);
        let lowered =
            fir::lower_to_flbc(ingressed.fir()).expect("higher-order FIR independently validates");
        let capture_widths = lowered
            .functions()
            .iter()
            .flat_map(|function| &function.code)
            .filter_map(|instruction| match instruction {
                Instruction::Closure { captures, .. } => Some(captures.len()),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(capture_widths, expected_capture_widths);
        let bytes = encode_canonical(&lowered, CodecLimits::default())
            .expect("canonical higher-order FLBC");
        let decoded = decode_canonical(&bytes, CodecLimits::default())
            .expect("independent higher-order FLBC validation");
        assert_eq!(
            encode_canonical(&decoded, CodecLimits::default()).expect("canonical re-encoding"),
            bytes
        );
        decoded
    }

    let nat_to_nat = fir::ValueType::Closure(fir::ClosureTypeId::new(0));
    let identity = lambda("identity", Expr::bvar(0).expect("identity parameter"));
    let apply = lambda(
        "apply",
        Expr::app(Expr::bvar(0).expect("closure parameter"), nat(41)),
    );
    let pass_program = compile(
        &Expr::app(apply.clone(), identity.clone()),
        &[],
        &[
            annotation(&apply, nat_to_nat, fir::ValueType::Nat),
            annotation(&identity, fir::ValueType::Nat, fir::ValueType::Nat),
        ],
        &[0, 0],
    );

    let generated_add = EXTERN_ROWS
        .iter()
        .find(|candidate| candidate.id == "extern:Nat.add")
        .expect("Nat.add remains in the generated contract");
    let add = ingress::IntrinsicBinding {
        name: Name::from_components(generated_add.name.split('.')),
        universe_arity: usize::try_from(generated_add.levels).expect("u32 fits usize"),
        row: generated_add.id.to_string(),
        argument_ownership: contract_argument_ownership(generated_add.id, 2),
        result_ownership: contract_result_ownership(generated_add.id),
        arguments: vec![fir::ValueType::Nat, fir::ValueType::Nat],
        result: fir::ValueType::Nat,
        effect: fir::EffectClass::Pure,
    };
    let inner = lambda(
        "delta",
        call(
            &["Nat", "add"],
            [
                Expr::bvar(1).expect("captured base"),
                Expr::bvar(0).expect("delta parameter"),
            ],
        ),
    );
    let outer = lambda("base", Expr::mdata(KVMap::new(), inner.clone()));
    let return_source = Expr::let_e(
        Name::from_components(["returnedClosure"]),
        Expr::sort(Level::zero()),
        Expr::app(outer.clone(), nat(40)),
        Expr::app(Expr::bvar(0).expect("returned closure binding"), nat(2)),
        false,
    );
    let return_program = compile(
        &return_source,
        &[add],
        &[
            annotation(&outer, fir::ValueType::Nat, nat_to_nat),
            annotation(&inner, fir::ValueType::Nat, fir::ValueType::Nat),
        ],
        &[0, 1],
    );

    let _guard = lock();
    shadow::enable();
    let passed = returned(execute(&pass_program, ExecutionLimits::default(), None));
    assert_eq!(passed.value.unbox(), 41);
    drop(passed);
    let returned_closure = returned(execute(&return_program, ExecutionLimits::default(), None));
    assert_eq!(returned_closure.value.unbox(), 42);
    drop(returned_closure);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "higher-order execution releases every ABI object");
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "closure-valued parameters and results preserve Marrow ownership"
    );
}

#[test]
fn core_abi_boxing_boundaries_execute_without_a_shadow_value_domain() {
    fn nat(value: u64) -> Expr {
        Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(value)))
    }

    fn string(value: &str) -> Expr {
        Expr::lit(Literal::Str(value.to_string()))
    }

    fn call(name: &[&str], arguments: impl IntoIterator<Item = Expr>) -> Expr {
        arguments.into_iter().fold(
            Expr::const_(Name::from_components(name.iter().copied()), Vec::new()),
            Expr::app,
        )
    }

    fn function_binding(
        name: &[&str],
        parameters: Vec<fir::ValueType>,
        result: fir::ValueType,
        body: Expr,
    ) -> ingress::FunctionBinding {
        let parameter_ownership = vec![ArgumentOwnership::Borrowed; parameters.len()];
        ingress::FunctionBinding {
            name: Name::from_components(name.iter().copied()),
            universe_arity: 0,
            parameters,
            parameter_ownership,
            result,
            result_ownership: callable_result_ownership(result),
            body,
        }
    }

    fn canonical_flbc(ingressed: &ingress::IngressedProgram) -> ValidatedProgram {
        let lowered =
            fir::lower_to_flbc(ingressed.fir()).expect("ABI-boundary FIR independently validates");
        let bytes = encode_canonical(&lowered, CodecLimits::default())
            .expect("canonical ABI-boundary FLBC");
        let decoded = decode_canonical(&bytes, CodecLimits::default())
            .expect("independent ABI-boundary FLBC validation");
        assert_eq!(
            encode_canonical(&decoded, CodecLimits::default()).expect("canonical re-encoding"),
            bytes
        );
        decoded
    }

    let generated_add = EXTERN_ROWS
        .iter()
        .find(|candidate| candidate.id == "extern:Nat.add")
        .expect("Nat.add remains in the generated contract");
    let add = ingress::IntrinsicBinding {
        name: Name::from_components(generated_add.name.split('.')),
        universe_arity: usize::try_from(generated_add.levels).expect("u32 fits usize"),
        row: generated_add.id.to_string(),
        argument_ownership: contract_argument_ownership(generated_add.id, 2),
        result_ownership: contract_result_ownership(generated_add.id),
        arguments: vec![fir::ValueType::Nat, fir::ValueType::Nat],
        result: fir::ValueType::Nat,
        effect: fir::EffectClass::Pure,
    };
    let mut scalar_identity = function_binding(
        &["User", "abiIdentity"],
        vec![fir::ValueType::Abi],
        fir::ValueType::Abi,
        Expr::bvar(0).expect("ABI identity parameter"),
    );
    scalar_identity.result_ownership = CallableResultOwnership::Scalar;
    let recover_nat = function_binding(
        &["User", "recoverNat"],
        vec![fir::ValueType::Abi],
        fir::ValueType::Nat,
        Expr::bvar(0).expect("ABI Nat parameter"),
    );
    let mut boxed_result = function_binding(
        &["User", "boxedResult"],
        Vec::new(),
        fir::ValueType::Abi,
        nat(1),
    );
    boxed_result.result_ownership = CallableResultOwnership::Scalar;
    let holder = ingress::ConstructorBinding {
        name: Name::from_components(["User", "Holder", "mk"]),
        projection_structure: Some(Name::from_components(["User", "Holder"])),
        universe_arity: 0,
        tag: 3,
        fields: vec![fir::ValueType::Abi],
        static_scalar_bytes: Vec::new(),
    };
    let projected = Expr::proj(
        holder
            .projection_structure
            .clone()
            .expect("holder projection structure"),
        0,
        call(&["User", "Holder", "mk"], [nat(21)]),
    );
    let numeric_source = call(
        &["Nat", "add"],
        [
            call(
                &["User", "recoverNat"],
                [call(&["User", "abiIdentity"], [nat(20)])],
            ),
            call(
                &["Nat", "add"],
                [projected, call(&["User", "boxedResult"], [])],
            ),
        ],
    );
    let numeric = ingress::lower_closed_expr_with_catalogs(
        &numeric_source,
        std::slice::from_ref(&add),
        std::slice::from_ref(&holder),
        &[recover_nat, scalar_identity.clone(), boxed_result],
        ingress::IngressLimits::default(),
    )
    .expect("numeric ABI-boundary Core enters validated FIR");
    assert_eq!(numeric.fir().schema_version(), fir::FIR_SCHEMA_VERSION);
    assert_eq!(
        numeric.fir().canonical_text().matches(" = box v").count(),
        3
    );
    assert_eq!(
        numeric
            .fir()
            .canonical_text()
            .matches(" = unbox nat v")
            .count(),
        3
    );
    assert_eq!(
        numeric
            .fir()
            .canonical_text()
            .matches("result=abi result_ownership=scalar")
            .count(),
        2,
        "ABI callables select the scalar result class explicitly"
    );
    let numeric_program = canonical_flbc(&numeric);
    assert_eq!(
        numeric_program
            .functions()
            .iter()
            .flat_map(|function| &function.code)
            .filter(|instruction| matches!(instruction, Instruction::Copy { .. }))
            .count(),
        6
    );

    let recover_string = function_binding(
        &["User", "recoverString"],
        vec![fir::ValueType::Abi],
        fir::ValueType::String,
        Expr::bvar(0).expect("ABI String parameter"),
    );
    let mut owned_identity = scalar_identity;
    owned_identity.result_ownership = CallableResultOwnership::Owned;
    let string_source = call(
        &["User", "recoverString"],
        [call(&["User", "abiIdentity"], [string("boxed-string")])],
    );
    let string_ingress = ingress::lower_closed_expr_with_catalogs(
        &string_source,
        &[],
        &[],
        &[owned_identity, recover_string],
        ingress::IngressLimits::default(),
    )
    .expect("heap ABI-boundary Core enters validated FIR");
    assert_eq!(
        string_ingress
            .fir()
            .canonical_text()
            .matches("result=abi result_ownership=owned")
            .count(),
        1,
        "the same ABI shape can independently select the owned result class"
    );
    let string_program = canonical_flbc(&string_ingress);
    assert_eq!(
        string_program
            .functions()
            .iter()
            .flat_map(|function| &function.code)
            .filter(|instruction| matches!(instruction, Instruction::Copy { .. }))
            .count(),
        2
    );

    let lambda = Expr::lam(
        Name::from_components(["abiArgument"]),
        Expr::sort(Level::zero()),
        Expr::bvar(0).expect("ABI lambda parameter"),
        BinderInfo::Default,
    );
    let lambda_ingress = ingress::lower_closed_expr_with_lambdas(
        &Expr::app(lambda.clone(), nat(42)),
        &[],
        &[],
        &[],
        &[ingress::LambdaBinding {
            lambda,
            parameters: vec![fir::ValueType::Abi],
            parameter_ownership: vec![ArgumentOwnership::Borrowed],
            result: fir::ValueType::Nat,
            result_ownership: CallableResultOwnership::Scalar,
            recursion: ingress::LambdaRecursion::NonRecursive,
        }],
        ingress::IngressLimits::default(),
    )
    .expect("closure ABI-boundary Core enters validated FIR");
    let lambda_program = canonical_flbc(&lambda_ingress);
    assert_eq!(
        lambda_program
            .functions()
            .iter()
            .flat_map(|function| &function.code)
            .filter(|instruction| matches!(instruction, Instruction::Copy { .. }))
            .count(),
        2
    );

    let _guard = lock();
    shadow::enable();
    let numeric_result = returned(execute(&numeric_program, ExecutionLimits::default(), None));
    assert_eq!(numeric_result.value.unbox(), 42);
    drop(numeric_result);
    let string_result = returned(execute(&string_program, ExecutionLimits::default(), None));
    assert_eq!(string_contents(&string_result.value), "boxed-string");
    drop(string_result);
    let lambda_result = returned(execute(&lambda_program, ExecutionLimits::default(), None));
    assert_eq!(lambda_result.value.unbox(), 42);
    drop(lambda_result);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "scalar, heap, and closure ABI boundaries release every Marrow object"
    );
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "boxing and unboxing preserve the single Marrow ownership domain"
    );
}

#[test]
fn typed_core_partial_and_overapplication_execute_on_golem_and_marrow() {
    fn nat(value: u64) -> Expr {
        Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(value)))
    }

    fn call(name: &[&str], arguments: impl IntoIterator<Item = Expr>) -> Expr {
        arguments.into_iter().fold(
            Expr::const_(Name::from_components(name.iter().copied()), Vec::new()),
            Expr::app,
        )
    }

    fn lambda(name: &str, body: Expr) -> Expr {
        Expr::lam(
            Name::from_components([name]),
            Expr::sort(Level::zero()),
            body,
            BinderInfo::Default,
        )
    }

    fn annotation(
        lambda: &Expr,
        parameters: Vec<fir::ValueType>,
        result: fir::ValueType,
    ) -> ingress::LambdaBinding {
        ingress::LambdaBinding {
            lambda: lambda.clone(),
            parameter_ownership: vec![ArgumentOwnership::Borrowed; parameters.len()],
            parameters,
            result,
            result_ownership: callable_result_ownership(result),
            recursion: ingress::LambdaRecursion::NonRecursive,
        }
    }

    fn compile(
        source: &Expr,
        intrinsic: &ingress::IntrinsicBinding,
        lambdas: &[ingress::LambdaBinding],
        expected_closure_types: usize,
        expected_apply_widths: &[usize],
        expected_capture_widths: &[usize],
    ) -> ValidatedProgram {
        let ingressed = ingress::lower_closed_expr_with_lambdas(
            source,
            std::slice::from_ref(intrinsic),
            &[],
            &[],
            lambdas,
            ingress::IngressLimits::default(),
        )
        .expect("typed application chain enters validated FIR");
        assert_eq!(ingressed.fir().schema_version(), fir::FIR_SCHEMA_VERSION);
        assert_eq!(
            ingressed.work().generated_closure_types,
            expected_closure_types
        );
        let lowered = fir::lower_to_flbc(ingressed.fir()).expect("application-chain FIR validates");
        let apply_widths = lowered
            .functions()
            .iter()
            .flat_map(|function| &function.code)
            .filter_map(|instruction| match instruction {
                Instruction::Apply { args, .. } | Instruction::TailApply { args, .. } => {
                    Some(args.len())
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(apply_widths, expected_apply_widths);
        let capture_widths = lowered
            .functions()
            .iter()
            .flat_map(|function| &function.code)
            .filter_map(|instruction| match instruction {
                Instruction::Closure { captures, .. } => Some(captures.len()),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(capture_widths, expected_capture_widths);
        let bytes = encode_canonical(&lowered, CodecLimits::default())
            .expect("canonical application-chain FLBC");
        let decoded = decode_canonical(&bytes, CodecLimits::default())
            .expect("independent application-chain FLBC validation");
        assert_eq!(
            encode_canonical(&decoded, CodecLimits::default()).expect("canonical re-encoding"),
            bytes
        );
        decoded
    }

    let generated_add = EXTERN_ROWS
        .iter()
        .find(|candidate| candidate.id == "extern:Nat.add")
        .expect("Nat.add remains in the generated contract");
    let add = ingress::IntrinsicBinding {
        name: Name::from_components(generated_add.name.split('.')),
        universe_arity: usize::try_from(generated_add.levels).expect("u32 fits usize"),
        row: generated_add.id.to_string(),
        argument_ownership: contract_argument_ownership(generated_add.id, 2),
        result_ownership: contract_result_ownership(generated_add.id),
        arguments: vec![fir::ValueType::Nat, fir::ValueType::Nat],
        result: fir::ValueType::Nat,
        effect: fir::EffectClass::Pure,
    };

    let add_pair = lambda(
        "left",
        lambda(
            "right",
            call(
                &["Nat", "add"],
                [
                    Expr::bvar(1).expect("left parameter"),
                    Expr::bvar(0).expect("right parameter"),
                ],
            ),
        ),
    );
    let partial_source = Expr::let_e(
        Name::from_components(["partial"]),
        Expr::sort(Level::zero()),
        Expr::app(add_pair.clone(), nat(20)),
        Expr::app(Expr::bvar(0).expect("partial closure"), nat(22)),
        false,
    );
    let partial_program = compile(
        &partial_source,
        &add,
        &[annotation(
            &add_pair,
            vec![fir::ValueType::Nat, fir::ValueType::Nat],
            fir::ValueType::Nat,
        )],
        2,
        &[1, 1],
        &[0],
    );

    let inner = lambda(
        "rhs",
        call(
            &["Nat", "add"],
            [
                Expr::bvar(1).expect("captured lhs"),
                Expr::bvar(0).expect("rhs parameter"),
            ],
        ),
    );
    let outer = lambda("lhs", Expr::mdata(KVMap::new(), inner.clone()));
    let nat_to_nat = fir::ValueType::Closure(fir::ClosureTypeId::new(0));
    let over_program = compile(
        &Expr::app(Expr::app(outer.clone(), nat(20)), nat(22)),
        &add,
        &[
            annotation(&outer, vec![fir::ValueType::Nat], nat_to_nat),
            annotation(&inner, vec![fir::ValueType::Nat], fir::ValueType::Nat),
        ],
        2,
        &[2],
        &[0, 1],
    );

    let _guard = lock();
    shadow::enable();
    let partial = returned(execute(&partial_program, ExecutionLimits::default(), None));
    assert_eq!(partial.value.unbox(), 42);
    drop(partial);
    let over = returned(execute(&over_program, ExecutionLimits::default(), None));
    assert_eq!(over.value.unbox(), 42);
    drop(over);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "typed application chains release every ABI object");
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "partial and closure-result overapplication preserve Marrow ownership"
    );
}

#[test]
fn self_recursive_core_closures_return_acyclic_environments_and_stop_typed() {
    fn nat(value: u64) -> Expr {
        Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(value)))
    }

    fn lambda(name: &str, body: Expr) -> Expr {
        Expr::lam(
            Name::from_components([name]),
            Expr::sort(Level::zero()),
            body,
            BinderInfo::Default,
        )
    }

    fn recursive_binding(
        lambda: &Expr,
        parameters: Vec<fir::ValueType>,
        result: fir::ValueType,
    ) -> ingress::LambdaBinding {
        ingress::LambdaBinding {
            lambda: lambda.clone(),
            parameter_ownership: vec![ArgumentOwnership::Borrowed; parameters.len()],
            parameters,
            result,
            result_ownership: callable_result_ownership(result),
            recursion: ingress::LambdaRecursion::SelfBinder,
        }
    }

    fn compile(source: &Expr, binding: ingress::LambdaBinding) -> ValidatedProgram {
        let ingressed = ingress::lower_closed_expr_with_lambdas(
            source,
            &[],
            &[],
            &[],
            &[binding],
            ingress::IngressLimits::default(),
        )
        .expect("self-recursive Core expression enters validated FIR");
        assert_eq!(ingressed.work().recursive_self_closures, 1);
        let lowered =
            fir::lower_to_flbc(ingressed.fir()).expect("self-recursive FIR validates as FLBC");
        let bytes = encode_canonical(&lowered, CodecLimits::default())
            .expect("canonical self-recursive FLBC");
        let decoded = decode_canonical(&bytes, CodecLimits::default())
            .expect("independent self-recursive FLBC validation");
        assert_eq!(
            encode_canonical(&decoded, CodecLimits::default()).expect("canonical re-encoding"),
            bytes
        );
        decoded
    }

    let self_type = fir::ValueType::Closure(fir::ClosureTypeId::new(0));
    let returning_self = lambda(
        "self",
        lambda(
            "argument",
            Expr::let_e(
                Name::from_components(["observedCapture"]),
                Expr::sort(Level::zero()),
                Expr::bvar(2).expect("captured string outside self and argument"),
                Expr::let_e(
                    Name::from_components(["selfAlias"]),
                    Expr::sort(Level::zero()),
                    Expr::bvar(2).expect("self under the local capture observation"),
                    Expr::bvar(0).expect("aliased recursive self"),
                    false,
                ),
                false,
            ),
        ),
    );
    let captured_chain = Expr::let_e(
        Name::from_components(["captured"]),
        Expr::sort(Level::zero()),
        Expr::lit(Literal::Str("cycle-free".to_string())),
        Expr::app(Expr::app(returning_self.clone(), nat(0)), nat(1)),
        false,
    );
    let returned_program = compile(
        &captured_chain,
        recursive_binding(&returning_self, vec![fir::ValueType::Nat], self_type),
    );

    let partially_applying_self = lambda(
        "self",
        lambda(
            "left",
            lambda(
                "right",
                Expr::app(
                    Expr::bvar(2).expect("recursive self closure"),
                    Expr::bvar(1).expect("first recursive argument"),
                ),
            ),
        ),
    );
    let partial_program = compile(
        &Expr::app(Expr::app(partially_applying_self.clone(), nat(7)), nat(8)),
        recursive_binding(
            &partially_applying_self,
            vec![fir::ValueType::Nat, fir::ValueType::Nat],
            fir::ValueType::Closure(fir::ClosureTypeId::new(0)),
        ),
    );

    let looping = lambda(
        "self",
        lambda(
            "argument",
            Expr::app(
                Expr::bvar(1).expect("recursive self closure"),
                Expr::bvar(0).expect("recursive argument"),
            ),
        ),
    );
    let looping_program = compile(
        &Expr::app(looping.clone(), nat(0)),
        recursive_binding(&looping, vec![fir::ValueType::Nat], fir::ValueType::Nat),
    );

    let _guard = lock();
    shadow::enable();
    let completed = returned(execute(&returned_program, ExecutionLimits::default(), None));
    assert_eq!(value_kind(&completed.value), ValueKind::Closure);
    let (arity, fixed) = completed
        .value
        .closure_shell_parts()
        .expect("returned recursive closure remains a Golem shell");
    assert_eq!(arity, 3, "one capture plus one argument and target word");
    assert_eq!(fixed.len(), 2);
    assert_eq!(fixed[0].unbox(), 1, "the target word names function 1");
    assert_eq!(string_contents(&fixed[1]), "cycle-free");
    drop(fixed);
    drop(completed);

    let partial = returned(execute(&partial_program, ExecutionLimits::default(), None));
    let (arity, fixed) = partial
        .value
        .closure_shell_parts()
        .expect("recursive underapplication returns an ordinary Golem shell");
    assert_eq!(arity, 3);
    assert_eq!(fixed.len(), 2);
    assert_eq!(fixed[0].unbox(), 1, "the target word names function 1");
    assert_eq!(
        fixed[1].unbox(),
        7,
        "the recursive self closure retains the first argument"
    );
    drop(fixed);
    drop(partial);

    let stopped = execute(
        &looping_program,
        ExecutionLimits {
            max_steps: 100,
            max_stack_depth: 3,
            ..ExecutionLimits::default()
        },
        None,
    );
    match stopped {
        Outcome::Inconclusive(inconclusive) => match inconclusive.cause {
            InconclusiveCause::ResourceExhausted { usage } => {
                assert!(usage.is_genuine_exhaustion());
                assert_eq!(usage.allowed, 100);
                assert_eq!(usage.observed, 101);
                assert_eq!(usage.reason, ResourceReason::ExecutionSteps);
            }
            other => panic!("expected recursive execution-step exhaustion, got {other:?}"),
        },
        other => panic!("expected recursive Inconclusive, got {other:?}"),
    }
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "returned and exhausted recursive closures release every ABI object"
    );
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "acyclic recursive environments preserve Marrow ownership"
    );
}

#[test]
fn mutual_recursive_core_closures_return_peers_and_stop_typed_without_cycles() {
    fn nat(value: u64) -> Expr {
        Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(value)))
    }

    fn string(value: &str) -> Expr {
        Expr::lit(Literal::Str(value.to_string()))
    }

    fn lambda(name: &str, body: Expr) -> Expr {
        Expr::lam(
            Name::from_components([name]),
            Expr::sort(Level::zero()),
            body,
            BinderInfo::Default,
        )
    }

    fn member_binding(
        lambda: &Expr,
        parameters: Vec<fir::ValueType>,
        result: fir::ValueType,
        member: u16,
    ) -> ingress::LambdaBinding {
        ingress::LambdaBinding {
            lambda: lambda.clone(),
            parameter_ownership: vec![ArgumentOwnership::Borrowed; parameters.len()],
            parameters,
            result,
            result_ownership: callable_result_ownership(result),
            recursion: ingress::LambdaRecursion::MutualMember {
                group: 31,
                member,
                members: 2,
            },
        }
    }

    fn compile(source: &Expr, bindings: &[ingress::LambdaBinding]) -> ValidatedProgram {
        let ingressed = ingress::lower_closed_expr_with_lambdas(
            source,
            &[],
            &[],
            &[],
            bindings,
            ingress::IngressLimits::default(),
        )
        .expect("mutual recursive Core expression enters validated FIR");
        assert_eq!(ingressed.work().recursive_self_closures, 0);
        assert_eq!(ingressed.work().mutual_group_closures, 4);
        let lowered =
            fir::lower_to_flbc(ingressed.fir()).expect("mutual recursive FIR validates as FLBC");
        let bytes = encode_canonical(&lowered, CodecLimits::default())
            .expect("canonical mutual recursive FLBC");
        let decoded = decode_canonical(&bytes, CodecLimits::default())
            .expect("independent mutual recursive FLBC validation");
        assert_eq!(
            encode_canonical(&decoded, CodecLimits::default()).expect("canonical re-encoding"),
            bytes
        );
        decoded
    }

    let first = lambda(
        "first",
        lambda(
            "second",
            lambda(
                "argument",
                Expr::let_e(
                    Name::from_components(["peerAlias"]),
                    Expr::sort(Level::zero()),
                    Expr::bvar(1).expect("second mutual member"),
                    Expr::bvar(0).expect("aliased second member"),
                    false,
                ),
            ),
        ),
    );
    let second = lambda(
        "first",
        lambda(
            "second",
            lambda(
                "text",
                Expr::bvar(3).expect("captured string outside the mutual group"),
            ),
        ),
    );
    let peer_bindings = [
        member_binding(
            &first,
            vec![fir::ValueType::Nat],
            fir::ValueType::Closure(fir::ClosureTypeId::new(1)),
            0,
        ),
        member_binding(
            &second,
            vec![fir::ValueType::String],
            fir::ValueType::String,
            1,
        ),
    ];
    let returned_peer_source = Expr::let_e(
        Name::from_components(["captured"]),
        Expr::sort(Level::zero()),
        string("mutual-capture"),
        Expr::app(first.clone(), nat(0)),
        false,
    );
    let returned_peer_program = compile(&returned_peer_source, &peer_bindings);
    let completed_peer_source = Expr::let_e(
        Name::from_components(["captured"]),
        Expr::sort(Level::zero()),
        string("mutual-capture"),
        Expr::app(Expr::app(first.clone(), nat(0)), string("ignored-argument")),
        false,
    );
    let completed_peer_program = compile(&completed_peer_source, &peer_bindings);

    let looping_first = lambda(
        "first",
        lambda(
            "second",
            lambda(
                "argument",
                Expr::app(
                    Expr::bvar(1).expect("second mutual member"),
                    Expr::bvar(0).expect("recursive argument"),
                ),
            ),
        ),
    );
    let looping_second = lambda(
        "first",
        lambda(
            "second",
            lambda(
                "argument",
                Expr::app(
                    Expr::bvar(2).expect("first mutual member"),
                    Expr::bvar(0).expect("recursive argument"),
                ),
            ),
        ),
    );
    let looping_bindings = [
        member_binding(
            &looping_first,
            vec![fir::ValueType::Nat],
            fir::ValueType::Nat,
            0,
        ),
        member_binding(
            &looping_second,
            vec![fir::ValueType::Nat],
            fir::ValueType::Nat,
            1,
        ),
    ];
    let looping_program = compile(&Expr::app(looping_first.clone(), nat(0)), &looping_bindings);

    let _guard = lock();
    shadow::enable();
    let returned_peer = returned(execute(
        &returned_peer_program,
        ExecutionLimits::default(),
        None,
    ));
    assert_eq!(value_kind(&returned_peer.value), ValueKind::Closure);
    let (arity, fixed) = returned_peer
        .value
        .closure_shell_parts()
        .expect("returned mutual peer remains a Golem shell");
    assert_eq!(arity, 3, "one capture plus one argument and target word");
    assert_eq!(fixed.len(), 2);
    assert_eq!(fixed[0].unbox(), 2, "the target word names peer function 2");
    assert_eq!(string_contents(&fixed[1]), "mutual-capture");
    drop(fixed);
    drop(returned_peer);

    let completed_peer = returned(execute(
        &completed_peer_program,
        ExecutionLimits::default(),
        None,
    ));
    assert_eq!(string_contents(&completed_peer.value), "mutual-capture");
    drop(completed_peer);

    let stopped = execute(
        &looping_program,
        ExecutionLimits {
            max_steps: 100,
            max_stack_depth: 3,
            ..ExecutionLimits::default()
        },
        None,
    );
    match stopped {
        Outcome::Inconclusive(inconclusive) => match inconclusive.cause {
            InconclusiveCause::ResourceExhausted { usage } => {
                assert!(usage.is_genuine_exhaustion());
                assert_eq!(usage.allowed, 100);
                assert_eq!(usage.observed, 101);
                assert_eq!(usage.reason, ResourceReason::ExecutionSteps);
            }
            other => panic!("expected mutual recursion execution-step exhaustion, got {other:?}"),
        },
        other => panic!("expected mutual recursion Inconclusive, got {other:?}"),
    }
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "returned, completed and exhausted mutual groups release every ABI object"
    );
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "acyclic mutual closure groups preserve Marrow ownership"
    );
}

#[test]
fn effectful_core_closures_drive_thunks_and_managerless_tasks() {
    fn generated(id: &str) -> &'static fln_vm::extern_table_generated::GeneratedExternRow {
        EXTERN_ROWS
            .iter()
            .find(|candidate| candidate.id == id)
            .unwrap_or_else(|| panic!("{id} remains in the generated extern contract"))
    }

    fn effect(token: &str) -> fir::EffectClass {
        match token {
            "pure" => fir::EffectClass::Pure,
            "state" => fir::EffectClass::State,
            "io" => fir::EffectClass::Io,
            "task" => fir::EffectClass::Task,
            other => panic!("unsupported bounded FIR effect class {other}"),
        }
    }

    fn binding(
        id: &str,
        arguments: Vec<fir::ValueType>,
        result: fir::ValueType,
    ) -> ingress::IntrinsicBinding {
        let row = generated(id);
        let term_arity = row
            .arity
            .checked_sub(row.levels)
            .and_then(|arity| usize::try_from(arity).ok())
            .expect("generated term arity fits usize");
        assert_eq!(
            arguments.len(),
            term_arity,
            "{id} binding covers every explicit term argument"
        );
        ingress::IntrinsicBinding {
            name: Name::from_components(row.name.split('.')),
            universe_arity: usize::try_from(row.levels).expect("u32 fits usize"),
            row: row.id.to_string(),
            argument_ownership: contract_argument_ownership(row.id, arguments.len()),
            result_ownership: contract_result_ownership(row.id),
            arguments,
            result,
            effect: effect(row.effect),
        }
    }

    fn call(id: &str, arguments: impl IntoIterator<Item = Expr>) -> Expr {
        let row = generated(id);
        let levels = (0..row.levels).map(|_| Level::zero()).collect();
        arguments.into_iter().fold(
            Expr::const_(Name::from_components(row.name.split('.')), levels),
            Expr::app,
        )
    }

    fn lambda(name: &str, value: &str) -> Expr {
        Expr::lam(
            Name::from_components([name]),
            Expr::sort(Level::zero()),
            Expr::lit(Literal::Str(value.to_string())),
            BinderInfo::Default,
        )
    }

    let delayed = lambda("thunkUnit", "delayed-");
    let spawned = lambda("taskUnit", "task");
    let closure_type = fir::ValueType::Closure(fir::ClosureTypeId::new(0));
    let catalog = vec![
        binding("extern:Thunk.mk", vec![closure_type], fir::ValueType::Thunk),
        binding(
            "extern:Thunk.get",
            vec![fir::ValueType::Thunk],
            fir::ValueType::String,
        ),
        binding(
            "extern:Task.spawn",
            vec![closure_type, fir::ValueType::Nat],
            fir::ValueType::Task,
        ),
        binding(
            "extern:Task.get",
            vec![fir::ValueType::Task],
            fir::ValueType::String,
        ),
        binding(
            "extern:String.append",
            vec![fir::ValueType::String, fir::ValueType::String],
            fir::ValueType::String,
        ),
    ];
    assert_eq!(
        catalog
            .iter()
            .find(|binding| binding.row == "extern:Task.spawn")
            .map(|binding| binding.effect),
        Some(fir::EffectClass::Task)
    );

    let source = Expr::let_e(
        Name::from_components(["delayed"]),
        Expr::sort(Level::zero()),
        call("extern:Thunk.mk", [delayed.clone()]),
        Expr::let_e(
            Name::from_components(["delayedValue"]),
            Expr::sort(Level::zero()),
            call(
                "extern:Thunk.get",
                [Expr::bvar(0).expect("delayed thunk binding")],
            ),
            Expr::let_e(
                Name::from_components(["spawned"]),
                Expr::sort(Level::zero()),
                call(
                    "extern:Task.spawn",
                    [
                        spawned.clone(),
                        Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(0))),
                    ],
                ),
                Expr::let_e(
                    Name::from_components(["taskValue"]),
                    Expr::sort(Level::zero()),
                    call(
                        "extern:Task.get",
                        [Expr::bvar(0).expect("spawned task binding")],
                    ),
                    call(
                        "extern:String.append",
                        [
                            Expr::bvar(2).expect("forced thunk result"),
                            Expr::bvar(0).expect("joined task result"),
                        ],
                    ),
                    false,
                ),
                false,
            ),
            false,
        ),
        false,
    );
    let lambdas = vec![
        ingress::LambdaBinding {
            lambda: delayed,
            parameters: vec![fir::ValueType::Unit],
            parameter_ownership: vec![ArgumentOwnership::Scalar],
            result: fir::ValueType::String,
            result_ownership: CallableResultOwnership::Owned,
            recursion: ingress::LambdaRecursion::NonRecursive,
        },
        ingress::LambdaBinding {
            lambda: spawned,
            parameters: vec![fir::ValueType::Unit],
            parameter_ownership: vec![ArgumentOwnership::Scalar],
            result: fir::ValueType::String,
            result_ownership: CallableResultOwnership::Owned,
            recursion: ingress::LambdaRecursion::NonRecursive,
        },
    ];
    let compile = |intrinsics: &[ingress::IntrinsicBinding]| {
        let ingressed = ingress::lower_closed_expr_with_lambdas(
            &source,
            intrinsics,
            &[],
            &[],
            &lambdas,
            ingress::IngressLimits::default(),
        )
        .expect("effectful closures enter validated FIR");
        assert_eq!(ingressed.work().intrinsic_calls, 5);
        assert_eq!(ingressed.work().lambda_conversions, 2);
        assert_eq!(ingressed.work().generated_closure_types, 1);
        assert_eq!(
            ingressed.fir().closure_types()[0]
                .parameter_ownership
                .as_slice(),
            &[ArgumentOwnership::Scalar],
            "the explicit hidden-Unit contract survives Core ingress"
        );
        assert!(ingressed.fir().canonical_text().contains("effect=task"));
        let lowered =
            fir::lower_to_flbc(ingressed.fir()).expect("effectful FIR lowers to checked FLBC");
        let bytes =
            encode_canonical(&lowered, CodecLimits::default()).expect("canonical effectful FLBC");
        let decoded =
            decode_canonical(&bytes, CodecLimits::default()).expect("independent FLBC validation");
        assert_eq!(
            encode_canonical(&decoded, CodecLimits::default()).expect("canonical re-encoding"),
            bytes
        );
        (
            ingressed.source_expr_hash(),
            ingressed.work(),
            ingressed.fir().canonical_text(),
            bytes,
            decoded,
        )
    };
    let canonical = compile(&catalog);
    let mut reversed = catalog;
    reversed.reverse();
    let reordered = compile(&reversed);
    assert_eq!(
        (&canonical.0, canonical.1, &canonical.2, &canonical.3),
        (&reordered.0, reordered.1, &reordered.2, &reordered.3),
        "intrinsic catalog input order cannot change effectful FIR or FLBC identity"
    );

    let _guard = lock();
    shadow::enable();
    let completed = returned(execute(&canonical.4, ExecutionLimits::default(), None));
    assert_eq!(string_contents(&completed.value), "delayed-task");
    drop(completed);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "effectful closure execution drains every ABI object"
    );
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "Thunk and Task continuations preserve Marrow ownership"
    );
}

#[test]
fn typed_core_constructors_execute_through_canonical_flbc_and_marrow() {
    fn call(name: &[&str], arguments: impl IntoIterator<Item = Expr>) -> Expr {
        arguments.into_iter().fold(
            Expr::const_(Name::from_components(name.iter().copied()), Vec::new()),
            Expr::app,
        )
    }

    let constructor = ingress::ConstructorBinding {
        name: Name::from_components(["User", "Pair", "mk"]),
        projection_structure: None,
        universe_arity: 0,
        tag: 11,
        fields: vec![fir::ValueType::Nat, fir::ValueType::String],
        static_scalar_bytes: vec![0x5A],
    };
    let source = call(
        &["User", "Pair", "mk"],
        [
            Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(42))),
            Expr::lit(Literal::Str("answer".to_string())),
        ],
    );
    let ingress = ingress::lower_closed_expr_with_catalogs(
        &source,
        &[],
        &[constructor],
        &[],
        ingress::IngressLimits::default(),
    )
    .expect("typed constructor enters validated FIR");
    assert_eq!(ingress.work().constructor_calls, 1);
    assert_eq!(ingress.work().generated_constructors, 1);
    assert_eq!(ingress.work().generated_values, 3);
    assert!(
        ingress
            .fir()
            .canonical_text()
            .contains("v2:ctor = ctor c0 fields=[v0,v1]")
    );

    let lowered =
        fir::lower_to_flbc(ingress.fir()).expect("constructor FIR lowers through validation");
    let bytes =
        encode_canonical(&lowered, CodecLimits::default()).expect("canonical constructor FLBC");
    let decoded = decode_canonical(&bytes, CodecLimits::default())
        .expect("independent constructor FLBC validation");
    assert_eq!(
        encode_canonical(&decoded, CodecLimits::default()).expect("canonical re-encoding"),
        bytes
    );

    let _guard = lock();
    shadow::enable();
    let completed = returned(execute(&decoded, ExecutionLimits::default(), None));
    assert_eq!(value_kind(&completed.value), ValueKind::Ctor(11));
    assert_eq!(completed.value.ctor_child(0).unbox(), 42);
    assert_eq!(string_contents(&completed.value.ctor_child(1)), "answer");
    assert_eq!(completed.usage.peak_stack_depth, 1);
    drop(completed);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "constructor execution releases every ABI object");
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "Core-to-FIR constructors preserve Marrow ownership"
    );
}

#[test]
fn typed_core_projections_execute_nat_and_string_fields_with_balanced_ownership() {
    fn call(name: &[&str], arguments: impl IntoIterator<Item = Expr>) -> Expr {
        arguments.into_iter().fold(
            Expr::const_(Name::from_components(name.iter().copied()), Vec::new()),
            Expr::app,
        )
    }

    let pair_structure = Name::from_components(["User", "Pair"]);
    let pair = ingress::ConstructorBinding {
        name: Name::from_components(["User", "Pair", "mk"]),
        projection_structure: Some(pair_structure.clone()),
        universe_arity: 0,
        tag: 11,
        fields: vec![fir::ValueType::Nat, fir::ValueType::String],
        static_scalar_bytes: vec![0x5A],
    };
    let observed = ingress::ConstructorBinding {
        name: Name::from_components(["User", "Observed", "mk"]),
        projection_structure: None,
        universe_arity: 0,
        tag: 12,
        fields: vec![fir::ValueType::Nat, fir::ValueType::String],
        static_scalar_bytes: Vec::new(),
    };
    let pair_value = call(
        &["User", "Pair", "mk"],
        [
            Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(42))),
            Expr::lit(Literal::Str("answer".to_string())),
        ],
    );
    let source = Expr::let_e(
        Name::from_components(["pair"]),
        Expr::sort(Level::zero()),
        pair_value,
        call(
            &["User", "Observed", "mk"],
            [
                Expr::proj(
                    pair_structure.clone(),
                    0,
                    Expr::bvar(0).expect("small de Bruijn index"),
                ),
                Expr::proj(
                    pair_structure,
                    1,
                    Expr::bvar(0).expect("small de Bruijn index"),
                ),
            ],
        ),
        false,
    );
    let ingress = ingress::lower_closed_expr_with_catalogs(
        &source,
        &[],
        &[pair, observed],
        &[],
        ingress::IngressLimits::default(),
    )
    .expect("typed projections enter validated FIR");
    assert_eq!(ingress.work().constructor_calls, 2);
    assert_eq!(ingress.work().projection_calls, 2);
    assert_eq!(ingress.work().generated_projections, 2);
    assert!(
        ingress
            .fir()
            .canonical_text()
            .contains("projection p1 constructor=c1 field=1")
    );

    let lowered =
        fir::lower_to_flbc(ingress.fir()).expect("projection FIR lowers through validation");
    let bytes =
        encode_canonical(&lowered, CodecLimits::default()).expect("canonical projection FLBC");
    let decoded = decode_canonical(&bytes, CodecLimits::default())
        .expect("independent projection FLBC validation");
    assert_eq!(
        encode_canonical(&decoded, CodecLimits::default()).expect("canonical re-encoding"),
        bytes
    );

    let _guard = lock();
    shadow::enable();
    let completed = returned(execute(&decoded, ExecutionLimits::default(), None));
    assert_eq!(value_kind(&completed.value), ValueKind::Ctor(12));
    assert_eq!(completed.value.ctor_child(0).unbox(), 42);
    assert_eq!(string_contents(&completed.value.ctor_child(1)), "answer");
    drop(completed);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "projection execution releases every ABI object");
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "checked projections preserve Marrow ownership"
    );
}

#[test]
fn abi_values_cross_direct_calls_and_intrinsics_without_a_shadow_value_domain() {
    let _guard = lock();
    let program = validated(vec![
        function(
            0,
            0,
            8,
            vec![
                Instruction::Nat {
                    dst: r(0),
                    value: 20,
                },
                Instruction::Nat {
                    dst: r(1),
                    value: 22,
                },
                intrinsic(r(2), "extern:Nat.add", vec![r(0), r(1)]),
                Instruction::String {
                    dst: r(3),
                    value: "answer=".to_string(),
                },
                Instruction::String {
                    dst: r(4),
                    value: "42".to_string(),
                },
                Instruction::Call {
                    dst: r(5),
                    function: fid(1),
                    args: vec![r(3), r(4)],
                    argument_ownership: vec![
                        ArgumentOwnership::Borrowed,
                        ArgumentOwnership::Borrowed,
                    ],
                    result_ownership: CallableResultOwnership::Owned,
                },
                Instruction::Array {
                    dst: r(6),
                    items: vec![r(2), r(5)],
                },
                intrinsic(r(7), "extern:Array.size", vec![r(6)]),
                Instruction::Return { src: r(6) },
            ],
        ),
        function(
            1,
            2,
            3,
            vec![
                intrinsic(r(2), "extern:String.append", vec![r(0), r(1)]),
                Instruction::Return { src: r(2) },
            ],
        ),
    ]);

    let completed = returned(execute(&program, ExecutionLimits::default(), None));
    assert_eq!(completed.usage.steps, 11);
    assert_eq!(completed.usage.peak_stack_depth, 2);
    assert_eq!(value_kind(&completed.value), ValueKind::Array);
    assert_eq!(completed.value.obj_tag(), usize::from(abi::TAG_ARRAY));
    assert_eq!(completed.value.array_view(), (2, 2));

    let nat = completed.value.array_child(0);
    assert!(nat.is_scalar());
    assert_eq!(nat.unbox(), 42);
    let text = completed.value.array_child(1);
    assert_eq!(string_contents(&text), "answer=42");
}

#[test]
fn closures_capture_abi_values_and_exact_application_uses_the_same_objects() {
    let _guard = lock();
    let program = validated(vec![
        function(
            0,
            0,
            4,
            vec![
                Instruction::Nat {
                    dst: r(0),
                    value: 40,
                },
                Instruction::Closure {
                    dst: r(1),
                    function: fid(1),
                    captures: vec![r(0)],
                    capture_ownership: vec![ArgumentOwnership::Borrowed],
                },
                Instruction::Nat {
                    dst: r(2),
                    value: 2,
                },
                Instruction::Apply {
                    dst: r(3),
                    closure: r(1),
                    args: vec![r(2)],
                    argument_ownership: vec![ArgumentOwnership::Borrowed],
                    result_ownership: CallableResultOwnership::OwnedOrScalar,
                },
                Instruction::Return { src: r(3) },
            ],
        ),
        function(
            1,
            2,
            3,
            vec![
                intrinsic(r(2), "extern:Nat.add", vec![r(0), r(1)]),
                Instruction::Return { src: r(2) },
            ],
        ),
    ]);

    let completed = returned(execute(&program, ExecutionLimits::default(), None));
    assert_eq!(completed.value.unbox(), 42);
    assert_eq!(completed.usage.steps, 7);
    assert_eq!(completed.usage.peak_stack_depth, 2);
}

#[test]
fn under_application_returns_a_real_marrow_closure_shell() {
    let _guard = lock();
    let program = validated(vec![
        function(
            0,
            0,
            4,
            vec![
                Instruction::Nat {
                    dst: r(0),
                    value: 10,
                },
                Instruction::Closure {
                    dst: r(1),
                    function: fid(1),
                    captures: vec![r(0)],
                    capture_ownership: vec![ArgumentOwnership::Borrowed],
                },
                Instruction::Nat {
                    dst: r(2),
                    value: 20,
                },
                Instruction::Apply {
                    dst: r(3),
                    closure: r(1),
                    args: vec![r(2)],
                    argument_ownership: vec![ArgumentOwnership::Borrowed],
                    result_ownership: CallableResultOwnership::Owned,
                },
                Instruction::Return { src: r(3) },
            ],
        ),
        function(1, 3, 3, vec![Instruction::Return { src: r(0) }]),
    ]);

    let completed = returned(execute(&program, ExecutionLimits::default(), None));
    assert_eq!(value_kind(&completed.value), ValueKind::Closure);
    assert_eq!(completed.value.obj_tag(), usize::from(abi::TAG_CLOSURE));
    assert_eq!(
        completed.value.closure_view(),
        (4, 3),
        "the target word and two fixed ABI values leave one argument open"
    );
    let (arity, fixed) = completed
        .value
        .closure_shell_parts()
        .expect("FLBC under-application retains the shell representation");
    assert_eq!(arity, 4);
    assert_eq!(fixed.len(), 3);
    assert_eq!(fixed[0].unbox(), 1, "the private word names function 1");
    assert_eq!(fixed[1].unbox(), 10);
    assert_eq!(fixed[2].unbox(), 20);
}

#[test]
fn repeated_and_over_application_preserve_argument_order() {
    let _guard = lock();
    let repeated = validated(vec![
        function(
            0,
            0,
            6,
            vec![
                Instruction::Nat {
                    dst: r(0),
                    value: 10,
                },
                Instruction::Closure {
                    dst: r(1),
                    function: fid(1),
                    captures: vec![r(0)],
                    capture_ownership: vec![ArgumentOwnership::Borrowed],
                },
                Instruction::Nat {
                    dst: r(2),
                    value: 20,
                },
                Instruction::Apply {
                    dst: r(3),
                    closure: r(1),
                    args: vec![r(2)],
                    argument_ownership: vec![ArgumentOwnership::Borrowed],
                    result_ownership: CallableResultOwnership::Owned,
                },
                Instruction::Nat {
                    dst: r(4),
                    value: 12,
                },
                Instruction::Apply {
                    dst: r(5),
                    closure: r(3),
                    args: vec![r(4)],
                    argument_ownership: vec![ArgumentOwnership::Borrowed],
                    result_ownership: CallableResultOwnership::OwnedOrScalar,
                },
                Instruction::Return { src: r(5) },
            ],
        ),
        function(
            1,
            3,
            5,
            vec![
                intrinsic(r(3), "extern:Nat.add", vec![r(0), r(1)]),
                intrinsic(r(4), "extern:Nat.add", vec![r(3), r(2)]),
                Instruction::Return { src: r(4) },
            ],
        ),
    ]);
    let completed = returned(execute(&repeated, ExecutionLimits::default(), None));
    assert_eq!(completed.value.unbox(), 42);
    assert_eq!(completed.usage.steps, 10);

    let over_applied = validated(vec![
        function(
            0,
            0,
            4,
            vec![
                Instruction::Nat {
                    dst: r(0),
                    value: 20,
                },
                Instruction::Nat {
                    dst: r(1),
                    value: 22,
                },
                Instruction::Closure {
                    dst: r(2),
                    function: fid(1),
                    captures: Vec::new(),
                    capture_ownership: Vec::new(),
                },
                Instruction::Apply {
                    dst: r(3),
                    closure: r(2),
                    args: vec![r(0), r(1)],
                    argument_ownership: vec![
                        ArgumentOwnership::Borrowed,
                        ArgumentOwnership::Borrowed,
                    ],
                    result_ownership: CallableResultOwnership::OwnedOrScalar,
                },
                Instruction::Return { src: r(3) },
            ],
        ),
        function(
            1,
            1,
            2,
            vec![
                Instruction::Closure {
                    dst: r(1),
                    function: fid(2),
                    captures: vec![r(0)],
                    capture_ownership: vec![ArgumentOwnership::Borrowed],
                },
                Instruction::Return { src: r(1) },
            ],
        ),
        function(
            2,
            2,
            3,
            vec![
                intrinsic(r(2), "extern:Nat.add", vec![r(0), r(1)]),
                Instruction::Return { src: r(2) },
            ],
        ),
    ]);
    let completed = returned(execute(&over_applied, ExecutionLimits::default(), None));
    assert_eq!(completed.value.unbox(), 42);
    assert_eq!(completed.usage.steps, 9);
    assert_eq!(
        completed.usage.peak_stack_depth, 2,
        "the returned closure replaces, rather than nests above, the first callee"
    );
}

#[test]
fn validator_refuses_malformed_closure_forms_before_execution() {
    let _guard = lock();
    let missing = Program::new(
        fid(0),
        vec![function(
            0,
            0,
            1,
            vec![
                Instruction::Closure {
                    dst: r(0),
                    function: fid(9),
                    captures: Vec::new(),
                    capture_ownership: Vec::new(),
                },
                Instruction::Return { src: r(0) },
            ],
        )],
    );
    assert!(matches!(
        validate(missing),
        Err(ValidationError::MissingClosureTarget { target, .. }) if target == fid(9)
    ));

    let saturated = Program::new(
        fid(0),
        vec![
            function(
                0,
                0,
                2,
                vec![
                    Instruction::Nat {
                        dst: r(0),
                        value: 1,
                    },
                    Instruction::Closure {
                        dst: r(1),
                        function: fid(1),
                        captures: vec![r(0)],
                        capture_ownership: vec![ArgumentOwnership::Borrowed],
                    },
                    Instruction::Return { src: r(1) },
                ],
            ),
            function(1, 1, 1, vec![Instruction::Return { src: r(0) }]),
        ],
    );
    assert!(matches!(
        validate(saturated),
        Err(ValidationError::ClosureCaptureArity {
            target_arity: 1,
            captures: 1,
            ..
        })
    ));

    let empty_apply = Program::new(
        fid(0),
        vec![function(
            0,
            0,
            2,
            vec![
                Instruction::Nat {
                    dst: r(0),
                    value: 1,
                },
                Instruction::Apply {
                    dst: r(1),
                    closure: r(0),
                    args: Vec::new(),
                    argument_ownership: Vec::new(),
                    result_ownership: CallableResultOwnership::Owned,
                },
                Instruction::Return { src: r(1) },
            ],
        )],
    );
    assert!(matches!(
        validate(empty_apply),
        Err(ValidationError::EmptyApply { .. })
    ));

    let overflow = Program::new(
        fid(0),
        vec![
            function(
                0,
                0,
                1,
                vec![
                    Instruction::Closure {
                        dst: r(0),
                        function: fid(1),
                        captures: Vec::new(),
                        capture_ownership: Vec::new(),
                    },
                    Instruction::Return { src: r(0) },
                ],
            ),
            function(
                1,
                u16::MAX,
                u16::MAX,
                vec![Instruction::Return { src: r(0) }],
            ),
        ],
    );
    assert!(matches!(
        validate(overflow),
        Err(ValidationError::ClosureArityOverflow {
            target_arity: u16::MAX,
            ..
        })
    ));
}

#[test]
fn callable_result_contracts_refuse_wrong_returns_and_dynamic_apply_classes() {
    let _guard = lock();
    let owned_returning_scalar = validated(vec![function_with_callable_result(
        0,
        Vec::new(),
        CallableResultOwnership::Owned,
        1,
        vec![
            Instruction::Nat {
                dst: r(0),
                value: 7,
            },
            Instruction::Return { src: r(0) },
        ],
    )]);
    let scalar_returning_heap = validated(vec![function_with_callable_result(
        0,
        Vec::new(),
        CallableResultOwnership::Scalar,
        1,
        vec![
            Instruction::String {
                dst: r(0),
                value: "heap".to_string(),
            },
            Instruction::Return { src: r(0) },
        ],
    )]);
    let exact_mismatch = validated(vec![
        function(
            0,
            0,
            3,
            vec![
                Instruction::Closure {
                    dst: r(0),
                    function: fid(1),
                    captures: Vec::new(),
                    capture_ownership: Vec::new(),
                },
                Instruction::Nat {
                    dst: r(1),
                    value: 7,
                },
                Instruction::Apply {
                    dst: r(2),
                    closure: r(0),
                    args: vec![r(1)],
                    argument_ownership: vec![ArgumentOwnership::Borrowed],
                    result_ownership: CallableResultOwnership::Owned,
                },
                Instruction::Return { src: r(2) },
            ],
        ),
        function_with_callable_result(
            1,
            vec![ArgumentOwnership::Borrowed],
            CallableResultOwnership::Scalar,
            1,
            vec![Instruction::Return { src: r(0) }],
        ),
    ]);
    let partial_mismatch = validated(vec![
        function(
            0,
            0,
            3,
            vec![
                Instruction::Closure {
                    dst: r(0),
                    function: fid(1),
                    captures: Vec::new(),
                    capture_ownership: Vec::new(),
                },
                Instruction::Nat {
                    dst: r(1),
                    value: 7,
                },
                Instruction::Apply {
                    dst: r(2),
                    closure: r(0),
                    args: vec![r(1)],
                    argument_ownership: vec![ArgumentOwnership::Borrowed],
                    result_ownership: CallableResultOwnership::Scalar,
                },
                Instruction::Return { src: r(2) },
            ],
        ),
        function_with_callable_result(
            1,
            vec![ArgumentOwnership::Borrowed, ArgumentOwnership::Borrowed],
            CallableResultOwnership::Scalar,
            2,
            vec![Instruction::Return { src: r(0) }],
        ),
    ]);
    let overapplication_mismatch = validated(vec![
        function(
            0,
            0,
            4,
            vec![
                Instruction::Closure {
                    dst: r(0),
                    function: fid(1),
                    captures: Vec::new(),
                    capture_ownership: Vec::new(),
                },
                Instruction::Nat {
                    dst: r(1),
                    value: 7,
                },
                Instruction::Nat {
                    dst: r(2),
                    value: 8,
                },
                Instruction::Apply {
                    dst: r(3),
                    closure: r(0),
                    args: vec![r(1), r(2)],
                    argument_ownership: vec![
                        ArgumentOwnership::Borrowed,
                        ArgumentOwnership::Borrowed,
                    ],
                    result_ownership: CallableResultOwnership::Scalar,
                },
                Instruction::Return { src: r(3) },
            ],
        ),
        function_with_callable_result(
            1,
            vec![ArgumentOwnership::Borrowed],
            CallableResultOwnership::Scalar,
            1,
            vec![Instruction::Return { src: r(0) }],
        ),
    ]);

    shadow::enable();
    assert!(matches!(
        execute(
            &owned_returning_scalar,
            ExecutionLimits::default(),
            None
        ),
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::CallableResultKind {
                function,
                expected: CallableResultOwnership::Owned,
                actual: ValueKind::Scalar,
            },
            ..
        }) if function == fid(0)
    ));
    assert!(matches!(
        execute(&scalar_returning_heap, ExecutionLimits::default(), None),
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::CallableResultKind {
                function,
                expected: CallableResultOwnership::Scalar,
                actual: ValueKind::String,
            },
            ..
        }) if function == fid(0)
    ));
    assert!(matches!(
        execute(&exact_mismatch, ExecutionLimits::default(), None),
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::ApplyResultOwnershipMismatch {
                function,
                expected: CallableResultOwnership::Scalar,
                actual: CallableResultOwnership::Owned,
            },
            ..
        }) if function == fid(1)
    ));
    for program in [&partial_mismatch, &overapplication_mismatch] {
        assert!(matches!(
            execute(program, ExecutionLimits::default(), None),
            Outcome::Complete(VmExit::Refused {
                refusal: VmRefusal::ApplyResultOwnershipMismatch {
                    function,
                    expected: CallableResultOwnership::Owned,
                    actual: CallableResultOwnership::Scalar,
                },
                ..
            }) if function == fid(1)
        ));
    }
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "callable result refusals release every Marrow object"
    );
    assert!(events.iter().all(|event| {
        event.kind != shadow::EventKind::DoubleRelease
            && event.kind != shadow::EventKind::ForeignPointer
    }));
}

#[test]
fn closure_stops_and_dynamic_refusals_are_typed_and_rc_clean() {
    let _guard = lock();
    let stack_limited = validated(vec![
        function(
            0,
            0,
            2,
            vec![
                Instruction::Closure {
                    dst: r(0),
                    function: fid(1),
                    captures: Vec::new(),
                    capture_ownership: Vec::new(),
                },
                Instruction::Nat {
                    dst: r(1),
                    value: 1,
                },
                Instruction::Apply {
                    dst: r(1),
                    closure: r(0),
                    args: vec![r(1)],
                    argument_ownership: vec![ArgumentOwnership::Borrowed],
                    result_ownership: CallableResultOwnership::Scalar,
                },
                Instruction::Return { src: r(1) },
            ],
        ),
        function_with_callable_result(
            1,
            vec![ArgumentOwnership::Borrowed],
            CallableResultOwnership::Scalar,
            1,
            vec![Instruction::Return { src: r(0) }],
        ),
    ]);
    let stopped = execute(
        &stack_limited,
        ExecutionLimits {
            max_steps: 20,
            max_stack_depth: 1,
            ..ExecutionLimits::default()
        },
        None,
    );
    assert!(matches!(
        stopped,
        Outcome::Inconclusive(ref inconclusive)
            if matches!(
                inconclusive.cause,
                InconclusiveCause::ResourceExhausted { ref usage }
                    if usage.reason == ResourceReason::RecursionDepth { limit: 1 }
            )
    ));

    let polls = Cell::new(0usize);
    let cancel_before_apply = || {
        let next = polls.get() + 1;
        polls.set(next);
        next == 4
    };
    let cancelled = execute(
        &stack_limited,
        ExecutionLimits::default(),
        Some(&cancel_before_apply),
    );
    assert!(matches!(
        cancelled,
        Outcome::Inconclusive(ref inconclusive)
            if matches!(inconclusive.cause, InconclusiveCause::Cancelled { .. })
    ));

    let wrong_type = validated(vec![function(
        0,
        0,
        2,
        vec![
            Instruction::String {
                dst: r(0),
                value: "not a closure".to_string(),
            },
            Instruction::Nat {
                dst: r(1),
                value: 1,
            },
            Instruction::Apply {
                dst: r(1),
                closure: r(0),
                args: vec![r(1)],
                argument_ownership: vec![ArgumentOwnership::Borrowed],
                result_ownership: CallableResultOwnership::Scalar,
            },
            Instruction::Return { src: r(1) },
        ],
    )]);

    shadow::enable();
    {
        let refused = execute(&wrong_type, ExecutionLimits::default(), None);
        assert!(matches!(
            refused,
            Outcome::Complete(VmExit::Refused {
                refusal: VmRefusal::TypeMismatch {
                    operation: "apply",
                    argument: 0,
                    expected: "Golem closure",
                    actual: ValueKind::String,
                },
                ..
            })
        ));
    }
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "dynamic refusal retained no closure input");
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "closure refusal kept the Marrow ownership graph balanced"
    );
}

#[test]
fn st_ref_intrinsics_preserve_aliasing_replacement_and_identity() {
    let _guard = lock();
    let program = validated(vec![function(
        0,
        0,
        14,
        vec![
            Instruction::String {
                dst: r(0),
                value: "old".to_string(),
            },
            intrinsic(r(1), "extern:ST.Prim.mkRef", vec![r(0)]),
            Instruction::Copy {
                dst: r(2),
                src: r(1),
            },
            intrinsic(r(3), "extern:ST.Prim.Ref.ptrEq", vec![r(1), r(2)]),
            Instruction::String {
                dst: r(4),
                value: "new".to_string(),
            },
            intrinsic(r(5), "extern:ST.Prim.Ref.swap", vec![r(1), r(4)]),
            intrinsic(r(6), "extern:ST.Prim.Ref.get", vec![r(2)]),
            Instruction::String {
                dst: r(7),
                value: "final".to_string(),
            },
            intrinsic(r(8), "extern:ST.Prim.Ref.put", vec![r(2), r(7)]),
            intrinsic(r(9), "extern:ST.Prim.Ref.get", vec![r(1)]),
            Instruction::String {
                dst: r(10),
                value: "final".to_string(),
            },
            intrinsic(r(11), "extern:ST.Prim.mkRef", vec![r(10)]),
            intrinsic(r(12), "extern:ST.Prim.Ref.ptrEq", vec![r(1), r(11)]),
            Instruction::Array {
                dst: r(13),
                items: vec![r(3), r(5), r(6), r(8), r(9), r(12)],
            },
            Instruction::Return { src: r(13) },
        ],
    )]);

    shadow::enable();
    let completed = returned(execute(&program, ExecutionLimits::default(), None));
    assert_eq!(completed.value.array_view(), (6, 6));
    assert_eq!(
        completed.value.array_child(0).unbox(),
        1,
        "a copied handle aliases the same cell"
    );
    assert_eq!(string_contents(&completed.value.array_child(1)), "old");
    assert_eq!(
        string_contents(&completed.value.array_child(2)),
        "new",
        "the alias observes the swapped value"
    );
    assert_eq!(
        completed.value.array_child(3).unbox(),
        0,
        "Ref.set returns Unit"
    );
    assert_eq!(
        string_contents(&completed.value.array_child(4)),
        "final",
        "the original handle observes a set through its alias"
    );
    assert_eq!(
        completed.value.array_child(5).unbox(),
        0,
        "equal contents in separately allocated cells have distinct identity"
    );
    drop(completed);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "the effect program releases every ABI object");
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "cell replacement preserves exact ownership"
    );
}

#[test]
fn st_ref_take_transfers_the_exact_value_and_accepts_a_refill() {
    let _guard = lock();
    let program = validated(vec![function(
        0,
        0,
        8,
        vec![
            Instruction::String {
                dst: r(0),
                value: "taken".to_string(),
            },
            Instruction::Copy {
                dst: r(1),
                src: r(0),
            },
            intrinsic(r(2), "extern:ST.Prim.mkRef", vec![r(0)]),
            intrinsic(r(3), "extern:ST.Prim.Ref.take", vec![r(2)]),
            Instruction::String {
                dst: r(4),
                value: "refilled".to_string(),
            },
            intrinsic(r(5), "extern:ST.Prim.Ref.put", vec![r(2), r(4)]),
            intrinsic(r(6), "extern:ST.Prim.Ref.get", vec![r(2)]),
            Instruction::Array {
                dst: r(7),
                items: vec![r(1), r(3), r(5), r(6)],
            },
            Instruction::Return { src: r(7) },
        ],
    )]);

    shadow::enable();
    let completed = returned(execute(&program, ExecutionLimits::default(), None));
    assert_eq!(completed.value.array_view(), (4, 4));
    let retained_alias = completed.value.array_child(0);
    let taken = completed.value.array_child(1);
    assert_eq!(string_contents(&retained_alias), "taken");
    assert_eq!(string_contents(&taken), "taken");
    assert_eq!(
        retained_alias.identity_token(),
        taken.identity_token(),
        "Golem returns the exact value formerly owned by the cell"
    );
    assert_eq!(
        completed.value.array_child(2).unbox(),
        0,
        "the refill returns Unit"
    );
    assert_eq!(string_contents(&completed.value.array_child(3)), "refilled");
    drop(retained_alias);
    drop(taken);
    drop(completed);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "the take/refill program releases every ABI object");
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "take/refill preserves exact ownership in the interpreter"
    );
}

#[test]
fn evaluated_thunks_and_finished_tasks_round_trip_abi_values() {
    let _guard = lock();
    let program = validated(vec![function(
        0,
        0,
        8,
        vec![
            Instruction::String {
                dst: r(0),
                value: "payload".to_string(),
            },
            intrinsic(r(1), "extern:Thunk.pure", vec![r(0)]),
            intrinsic(r(2), "extern:Thunk.get", vec![r(1)]),
            Instruction::Copy {
                dst: r(6),
                src: r(2),
            },
            intrinsic(r(3), "extern:Task.pure", vec![r(2)]),
            Instruction::Copy {
                dst: r(7),
                src: r(3),
            },
            intrinsic(r(4), "extern:Task.get", vec![r(3)]),
            Instruction::Array {
                dst: r(5),
                items: vec![r(1), r(6), r(7), r(4)],
            },
            Instruction::Return { src: r(5) },
        ],
    )]);

    let completed = returned(execute(&program, ExecutionLimits::default(), None));
    assert_eq!(completed.value.array_view(), (4, 4));
    assert_eq!(
        value_kind(&completed.value.array_child(0)),
        ValueKind::Thunk
    );
    assert_eq!(string_contents(&completed.value.array_child(1)), "payload");
    assert_eq!(value_kind(&completed.value.array_child(2)), ValueKind::Task);
    assert_eq!(string_contents(&completed.value.array_child(3)), "payload");
}

#[test]
fn managerless_io_task_state_and_cancellation_match_the_finished_task_runtime_subset() {
    let _guard = lock();
    let program = validated(vec![function(
        0,
        0,
        9,
        vec![
            intrinsic(r(0), "extern:IO.checkCanceled", Vec::new()),
            Instruction::String {
                dst: r(1),
                value: "finished".to_string(),
            },
            intrinsic(r(2), "extern:Task.pure", vec![r(1)]),
            intrinsic(r(3), "extern:IO.getTaskState", vec![r(2)]),
            intrinsic(r(4), "extern:IO.wait", vec![r(2)]),
            intrinsic(r(5), "extern:IO.cancel", vec![r(2)]),
            intrinsic(r(6), "extern:IO.getTaskState", vec![r(2)]),
            intrinsic(r(7), "extern:IO.checkCanceled", Vec::new()),
            Instruction::Array {
                dst: r(8),
                items: vec![r(0), r(2), r(3), r(4), r(5), r(6), r(7)],
            },
            Instruction::Return { src: r(8) },
        ],
    )]);

    shadow::enable();
    let completed = returned(execute(&program, ExecutionLimits::default(), None));
    assert_eq!(completed.value.array_view(), (7, 7));
    assert_eq!(
        completed.value.array_child(0).unbox(),
        0,
        "no scheduled current task means not cancelled"
    );
    assert_eq!(value_kind(&completed.value.array_child(1)), ValueKind::Task);
    assert_eq!(
        completed.value.array_child(2).unbox(),
        2,
        "a finished task reports the pin's finished state"
    );
    assert_eq!(
        string_contents(&completed.value.array_child(3)),
        "finished",
        "waiting on an already-finished task returns its value"
    );
    assert_eq!(
        completed.value.array_child(4).unbox(),
        0,
        "cancelling an already-finished task is a Unit no-op"
    );
    assert_eq!(
        completed.value.array_child(5).unbox(),
        2,
        "the no-op cancellation cannot move a finished task out of state 2"
    );
    assert_eq!(completed.value.array_child(6).unbox(), 0);
    drop(completed);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "managerless cancellation retains no ABI object");
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "managerless cancellation preserves the Marrow ownership graph"
    );

    let host_cancelled = || true;
    let stopped = execute(
        &validated(vec![function(
            0,
            0,
            1,
            vec![
                intrinsic(r(0), "extern:IO.checkCanceled", Vec::new()),
                Instruction::Return { src: r(0) },
            ],
        )]),
        ExecutionLimits::default(),
        Some(&host_cancelled),
    );
    assert!(
        matches!(
            stopped,
            Outcome::Inconclusive(ref inconclusive)
                if matches!(inconclusive.cause, InconclusiveCause::Cancelled { .. })
        ),
        "host cancellation stops execution instead of masquerading as the task-local Bool"
    );
}

#[test]
fn managerless_io_wait_any_selects_the_first_finished_task_in_list_order() {
    let _guard = lock();
    let program = validated(vec![function(
        0,
        0,
        9,
        vec![
            Instruction::String {
                dst: r(0),
                value: "first".to_string(),
            },
            intrinsic(r(1), "extern:Task.pure", vec![r(0)]),
            Instruction::String {
                dst: r(2),
                value: "second".to_string(),
            },
            intrinsic(r(3), "extern:Task.pure", vec![r(2)]),
            Instruction::Nat {
                dst: r(4),
                value: 0,
            },
            Instruction::Ctor {
                dst: r(5),
                tag: 1,
                fields: vec![r(3), r(4)],
                scalar_bytes: Vec::new(),
            },
            Instruction::Ctor {
                dst: r(6),
                tag: 1,
                fields: vec![r(1), r(5)],
                scalar_bytes: Vec::new(),
            },
            intrinsic(r(7), "extern:IO.waitAny", vec![r(6)]),
            Instruction::Array {
                dst: r(8),
                items: vec![r(6), r(7)],
            },
            Instruction::Return { src: r(8) },
        ],
    )]);

    shadow::enable();
    let completed = returned(execute(&program, ExecutionLimits::default(), None));
    assert_eq!(completed.value.array_view(), (2, 2));
    assert_eq!(
        value_kind(&completed.value.array_child(0)),
        ValueKind::Ctor(1),
        "the borrowed task list remains live after selection"
    );
    assert_eq!(
        string_contents(&completed.value.array_child(1)),
        "first",
        "the pin selects the first already-finished task in list order"
    );
    drop(completed);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "waitAny retains no ABI object after the result drops"
    );
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "waitAny preserves the Marrow ownership graph"
    );

    let empty = validated(vec![function(
        0,
        0,
        2,
        vec![
            Instruction::Nat {
                dst: r(0),
                value: 0,
            },
            intrinsic(r(1), "extern:IO.waitAny", vec![r(0)]),
            Instruction::Return { src: r(1) },
        ],
    )]);
    let wrong_head = validated(vec![function(
        0,
        0,
        4,
        vec![
            Instruction::String {
                dst: r(0),
                value: "not a task".to_string(),
            },
            Instruction::Nat {
                dst: r(1),
                value: 0,
            },
            Instruction::Ctor {
                dst: r(2),
                tag: 1,
                fields: vec![r(0), r(1)],
                scalar_bytes: Vec::new(),
            },
            intrinsic(r(3), "extern:IO.waitAny", vec![r(2)]),
            Instruction::Return { src: r(3) },
        ],
    )]);
    let malformed_cons = validated(vec![function(
        0,
        0,
        2,
        vec![
            Instruction::Ctor {
                dst: r(0),
                tag: 1,
                fields: Vec::new(),
                scalar_bytes: Vec::new(),
            },
            intrinsic(r(1), "extern:IO.waitAny", vec![r(0)]),
            Instruction::Return { src: r(1) },
        ],
    )]);

    shadow::enable();
    assert!(matches!(
        execute(&empty, ExecutionLimits::default(), None),
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::TypeMismatch {
                operation: "IO.waitAny",
                argument: 0,
                expected: "non-empty List (Task _)",
                actual: ValueKind::Scalar,
            },
            ..
        })
    ));
    assert!(matches!(
        execute(&wrong_head, ExecutionLimits::default(), None),
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::TypeMismatch {
                operation: "IO.waitAny",
                argument: 0,
                expected: "finished Task",
                actual: ValueKind::String,
            },
            ..
        })
    ));
    assert!(matches!(
        execute(&malformed_cons, ExecutionLimits::default(), None),
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::InvalidCtorObject,
            ..
        })
    ));
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "waitAny refusals retain no ABI object");
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "waitAny refusals preserve the Marrow ownership graph"
    );
}

#[test]
fn delayed_thunk_forces_once_and_caches_the_same_abi_value() {
    let _guard = lock();
    for unit_ownership in [
        ArgumentOwnership::Scalar,
        ArgumentOwnership::Borrowed,
        ArgumentOwnership::Owned,
    ] {
        let program = validated(vec![
            function(
                0,
                0,
                8,
                vec![
                    Instruction::Nat {
                        dst: r(0),
                        value: 0,
                    },
                    intrinsic(r(1), "extern:ST.Prim.mkRef", vec![r(0)]),
                    Instruction::Closure {
                        dst: r(2),
                        function: fid(1),
                        captures: vec![r(1)],
                        capture_ownership: vec![ArgumentOwnership::Borrowed],
                    },
                    intrinsic(r(3), "extern:Thunk.mk", vec![r(2)]),
                    intrinsic(r(4), "extern:Thunk.get", vec![r(3)]),
                    intrinsic(r(5), "extern:Thunk.get", vec![r(3)]),
                    intrinsic(r(6), "extern:ST.Prim.Ref.get", vec![r(1)]),
                    Instruction::Array {
                        dst: r(7),
                        items: vec![r(3), r(4), r(5), r(6)],
                    },
                    Instruction::Return { src: r(7) },
                ],
            ),
            function_with_ownership(
                1,
                vec![ArgumentOwnership::Borrowed, unit_ownership],
                7,
                vec![
                    intrinsic(r(2), "extern:ST.Prim.Ref.get", vec![r(0)]),
                    Instruction::Nat {
                        dst: r(3),
                        value: 1,
                    },
                    intrinsic(r(4), "extern:Nat.add", vec![r(2), r(3)]),
                    intrinsic(r(5), "extern:ST.Prim.Ref.put", vec![r(0), r(4)]),
                    Instruction::String {
                        dst: r(6),
                        value: "forced".to_string(),
                    },
                    Instruction::Return { src: r(6) },
                ],
            ),
        ]);

        shadow::enable();
        let completed = returned(execute(&program, ExecutionLimits::default(), None));
        assert_eq!(completed.value.array_view(), (4, 4));
        assert_eq!(completed.usage.peak_stack_depth, 2);
        {
            let thunk = completed.value.array_child(0);
            let first = completed.value.array_child(1);
            let cached = completed.value.array_child(2);
            assert_eq!(value_kind(&thunk), ValueKind::Thunk);
            assert_eq!(string_contents(&first), "forced");
            assert_eq!(string_contents(&cached), "forced");
            assert_eq!(
                first.identity_token(),
                cached.identity_token(),
                "the second force retains the cached object instead of re-running"
            );
            let stored = thunk
                .evaluated_thunk_value()
                .expect("successful force completes the ABI thunk");
            assert_eq!(stored.identity_token(), first.identity_token());
            assert_eq!(
                completed.value.array_child(3).unbox(),
                1,
                "the captured cell proves the delayed closure ran exactly once"
            );
        }
        drop(completed);
        let (events, live) = shadow::disable_and_drain();
        assert_eq!(live, 0, "forced thunk execution leaves no live ABI object");
        assert!(
            events.iter().all(|event| {
                event.kind != shadow::EventKind::DoubleRelease
                    && event.kind != shadow::EventKind::ForeignPointer
            }),
            "forcing and cached reads preserve exact ownership"
        );
    }
}

#[test]
fn delayed_thunk_caches_an_under_applied_closure_without_entering_it() {
    let _guard = lock();
    for unit_ownership in [
        ArgumentOwnership::Scalar,
        ArgumentOwnership::Borrowed,
        ArgumentOwnership::Owned,
    ] {
        let program = validated(vec![
            function(
                0,
                0,
                5,
                vec![
                    Instruction::Closure {
                        dst: r(0),
                        function: fid(1),
                        captures: Vec::new(),
                        capture_ownership: Vec::new(),
                    },
                    intrinsic(r(1), "extern:Thunk.mk", vec![r(0)]),
                    intrinsic(r(2), "extern:Thunk.get", vec![r(1)]),
                    intrinsic(r(3), "extern:Thunk.get", vec![r(1)]),
                    Instruction::Array {
                        dst: r(4),
                        items: vec![r(2), r(3)],
                    },
                    Instruction::Return { src: r(4) },
                ],
            ),
            function_with_ownership(
                1,
                vec![unit_ownership, ArgumentOwnership::Borrowed],
                2,
                vec![Instruction::Return { src: r(0) }],
            ),
        ]);

        let completed = returned(execute(&program, ExecutionLimits::default(), None));
        assert_eq!(
            completed.usage.peak_stack_depth, 1,
            "under-application completes without entering the target"
        );
        let first = completed.value.array_child(0);
        let cached = completed.value.array_child(1);
        assert_eq!(value_kind(&first), ValueKind::Closure);
        assert_eq!(first.closure_view(), (3, 2));
        assert_eq!(first.identity_token(), cached.identity_token());
        let (_, fixed) = first
            .closure_shell_parts()
            .expect("the cached partial application stays a Golem shell");
        assert_eq!(fixed[0].unbox(), 1);
        assert_eq!(fixed[1].unbox(), 0, "Thunk.get supplies Unit");
    }
}

#[test]
fn delayed_thunk_refuses_a_unique_unit_parameter_before_call_or_partial_application() {
    let _guard = lock();
    for parameters in [
        vec![ArgumentOwnership::Unique],
        vec![ArgumentOwnership::Unique, ArgumentOwnership::Borrowed],
    ] {
        let program = validated(vec![
            function(
                0,
                0,
                3,
                vec![
                    Instruction::Closure {
                        dst: r(0),
                        function: fid(1),
                        captures: vec![],
                        capture_ownership: vec![],
                    },
                    intrinsic(r(1), "extern:Thunk.mk", vec![r(0)]),
                    intrinsic(r(2), "extern:Thunk.get", vec![r(1)]),
                    Instruction::Return { src: r(2) },
                ],
            ),
            function_with_ownership(1, parameters, 2, vec![Instruction::Return { src: r(0) }]),
        ]);
        shadow::enable();
        assert!(matches!(
            execute(&program, ExecutionLimits::default(), None),
            Outcome::Complete(VmExit::Refused {
                refusal: VmRefusal::ApplyOwnershipMismatch {
                    function,
                    argument: 0,
                    expected: ArgumentOwnership::Unique,
                    actual: ArgumentOwnership::Scalar,
                },
                ..
            }) if function == fid(1)
        ));
        let (events, live) = shadow::disable_and_drain();
        assert_eq!(live, 0, "refusing a force reclaims the claimed thunk");
        assert!(events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }));
    }
}

#[test]
fn delayed_thunk_stops_and_panics_do_not_publish_or_leak() {
    let _guard = lock();
    let simple = delayed_thunk_program(
        2,
        vec![
            Instruction::String {
                dst: r(1),
                value: "recovered".to_string(),
            },
            Instruction::Return { src: r(1) },
        ],
    );

    shadow::enable();
    let stack_limited = execute(
        &simple,
        ExecutionLimits {
            max_steps: 20,
            max_stack_depth: 1,
            ..ExecutionLimits::default()
        },
        None,
    );
    assert!(matches!(
        stack_limited,
        Outcome::Inconclusive(ref inconclusive)
            if matches!(
                inconclusive.cause,
                InconclusiveCause::ResourceExhausted { ref usage }
                    if usage.reason == ResourceReason::RecursionDepth { limit: 1 }
            )
    ));

    let polls = Cell::new(0usize);
    let cancel_in_callee = || {
        let next = polls.get() + 1;
        polls.set(next);
        next == 4
    };
    assert!(matches!(
        execute(
            &simple,
            ExecutionLimits::default(),
            Some(&cancel_in_callee)
        ),
        Outcome::Inconclusive(ref inconclusive)
            if matches!(inconclusive.cause, InconclusiveCause::Cancelled { .. })
    ));

    let panicking = delayed_thunk_program(
        2,
        vec![
            Instruction::String {
                dst: r(1),
                value: "boom".to_string(),
            },
            Instruction::Panic { message: r(1) },
        ],
    );
    assert!(matches!(
        execute(&panicking, ExecutionLimits::default(), None),
        Outcome::Complete(VmExit::Panicked { message, .. }) if message == "boom"
    ));

    let recovered = returned(execute(&simple, ExecutionLimits::default(), None));
    assert_eq!(string_contents(&recovered.value), "recovered");
    drop(recovered);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "every aborted thunk state is reclaimed");
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "stop, panic, and recovery keep the thunk ownership graph balanced"
    );
}

#[test]
fn managerless_task_spawn_map_and_bind_share_the_closure_continuation_stack() {
    let _guard = lock();
    let program = validated(vec![
        function(
            0,
            0,
            19,
            vec![
                Instruction::Nat {
                    dst: r(0),
                    value: 0,
                },
                Instruction::Closure {
                    dst: r(1),
                    function: fid(1),
                    captures: Vec::new(),
                    capture_ownership: Vec::new(),
                },
                Instruction::Nat {
                    dst: r(11),
                    value: 0,
                },
                intrinsic(r(2), "extern:Task.spawn", vec![r(1), r(11)]),
                Instruction::Copy {
                    dst: r(12),
                    src: r(2),
                },
                Instruction::Copy {
                    dst: r(13),
                    src: r(2),
                },
                Instruction::Closure {
                    dst: r(3),
                    function: fid(2),
                    captures: Vec::new(),
                    capture_ownership: Vec::new(),
                },
                Instruction::Nat {
                    dst: r(14),
                    value: 0,
                },
                intrinsic(r(4), "extern:Task.map", vec![r(3), r(2), r(14), r(0)]),
                Instruction::Copy {
                    dst: r(15),
                    src: r(4),
                },
                Instruction::Copy {
                    dst: r(16),
                    src: r(4),
                },
                Instruction::Closure {
                    dst: r(5),
                    function: fid(3),
                    captures: Vec::new(),
                    capture_ownership: Vec::new(),
                },
                Instruction::Nat {
                    dst: r(17),
                    value: 0,
                },
                intrinsic(r(6), "extern:Task.bind", vec![r(4), r(5), r(17), r(0)]),
                Instruction::Copy {
                    dst: r(18),
                    src: r(6),
                },
                intrinsic(r(7), "extern:Task.get", vec![r(13)]),
                intrinsic(r(8), "extern:Task.get", vec![r(16)]),
                intrinsic(r(9), "extern:Task.get", vec![r(18)]),
                Instruction::Array {
                    dst: r(10),
                    items: vec![r(12), r(15), r(6), r(7), r(8), r(9)],
                },
                Instruction::Return { src: r(10) },
            ],
        ),
        function_with_ownership(
            1,
            vec![ArgumentOwnership::Scalar],
            2,
            vec![
                Instruction::String {
                    dst: r(1),
                    value: "seed".to_string(),
                },
                Instruction::Return { src: r(1) },
            ],
        ),
        function_with_ownership(
            2,
            vec![ArgumentOwnership::Owned],
            3,
            vec![
                Instruction::String {
                    dst: r(1),
                    value: "-mapped".to_string(),
                },
                intrinsic(r(2), "extern:String.append", vec![r(0), r(1)]),
                Instruction::Return { src: r(2) },
            ],
        ),
        function_with_ownership(
            3,
            vec![ArgumentOwnership::Owned],
            4,
            vec![
                Instruction::String {
                    dst: r(1),
                    value: "-bound".to_string(),
                },
                intrinsic(r(2), "extern:String.append", vec![r(0), r(1)]),
                intrinsic(r(3), "extern:Task.pure", vec![r(2)]),
                Instruction::Return { src: r(3) },
            ],
        ),
    ]);

    shadow::enable();
    let completed = returned(execute(&program, ExecutionLimits::default(), None));
    assert_eq!(completed.value.array_view(), (6, 6));
    assert_eq!(completed.usage.peak_stack_depth, 2);
    assert_eq!(value_kind(&completed.value.array_child(0)), ValueKind::Task);
    assert_eq!(value_kind(&completed.value.array_child(1)), ValueKind::Task);
    assert_eq!(value_kind(&completed.value.array_child(2)), ValueKind::Task);
    assert_eq!(string_contents(&completed.value.array_child(3)), "seed");
    assert_eq!(
        string_contents(&completed.value.array_child(4)),
        "seed-mapped"
    );
    assert_eq!(
        string_contents(&completed.value.array_child(5)),
        "seed-mapped-bound"
    );
    drop(completed);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "managerless task composition releases every object"
    );
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "spawn, map, and bind preserve exact ABI ownership"
    );
}

#[test]
fn managerless_base_io_as_task_runs_the_action_and_preserves_borrowed_arguments() {
    let _guard = lock();
    let program = validated(vec![
        function(
            0,
            0,
            6,
            vec![
                Instruction::Closure {
                    dst: r(0),
                    function: fid(1),
                    captures: Vec::new(),
                    capture_ownership: Vec::new(),
                },
                Instruction::Nat {
                    dst: r(1),
                    value: 0,
                },
                intrinsic(r(2), "extern:BaseIO.asTask", vec![r(0), r(1)]),
                Instruction::Copy {
                    dst: r(3),
                    src: r(2),
                },
                intrinsic(r(4), "extern:Task.get", vec![r(3)]),
                Instruction::Array {
                    dst: r(5),
                    items: vec![r(0), r(1), r(2), r(4)],
                },
                Instruction::Return { src: r(5) },
            ],
        ),
        function_with_ownership(
            1,
            vec![ArgumentOwnership::Scalar],
            2,
            vec![
                Instruction::String {
                    dst: r(1),
                    value: "base-io-finished".to_string(),
                },
                Instruction::Return { src: r(1) },
            ],
        ),
    ]);

    shadow::enable();
    let completed = returned(execute(&program, ExecutionLimits::default(), None));
    assert_eq!(completed.value.array_view(), (4, 4));
    assert_eq!(completed.usage.peak_stack_depth, 2);
    assert_eq!(
        value_kind(&completed.value.array_child(0)),
        ValueKind::Closure,
        "the borrowed BaseIO action remains live"
    );
    assert_eq!(
        completed.value.array_child(1).unbox(),
        0,
        "the borrowed priority remains live"
    );
    assert_eq!(value_kind(&completed.value.array_child(2)), ValueKind::Task);
    assert_eq!(
        string_contents(&completed.value.array_child(3)),
        "base-io-finished"
    );
    drop(completed);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "BaseIO.asTask releases every ABI object");
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "BaseIO.asTask preserves the Marrow ownership graph"
    );

    let wrong_action = validated(vec![function(
        0,
        0,
        3,
        vec![
            Instruction::String {
                dst: r(0),
                value: "not an action".to_string(),
            },
            Instruction::Nat {
                dst: r(1),
                value: 0,
            },
            intrinsic(r(2), "extern:BaseIO.asTask", vec![r(0), r(1)]),
            Instruction::Return { src: r(2) },
        ],
    )]);
    let wrong_priority = validated(vec![
        function(
            0,
            0,
            3,
            vec![
                Instruction::Closure {
                    dst: r(0),
                    function: fid(1),
                    captures: Vec::new(),
                    capture_ownership: Vec::new(),
                },
                Instruction::String {
                    dst: r(1),
                    value: "not a priority".to_string(),
                },
                intrinsic(r(2), "extern:BaseIO.asTask", vec![r(0), r(1)]),
                Instruction::Return { src: r(2) },
            ],
        ),
        function_with_ownership(
            1,
            vec![ArgumentOwnership::Scalar],
            1,
            vec![Instruction::Return { src: r(0) }],
        ),
    ]);

    shadow::enable();
    assert!(matches!(
        execute(&wrong_action, ExecutionLimits::default(), None),
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::TypeMismatch {
                operation: "BaseIO.asTask",
                argument: 0,
                expected: "Golem closure",
                actual: ValueKind::String,
            },
            ..
        })
    ));
    assert!(matches!(
        execute(&wrong_priority, ExecutionLimits::default(), None),
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::TypeMismatch {
                operation: "BaseIO.asTask",
                argument: 1,
                expected: "Nat",
                actual: ValueKind::String,
            },
            ..
        })
    ));
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "BaseIO.asTask refusals retain no ABI object");
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "BaseIO.asTask refusals preserve the Marrow ownership graph"
    );
}

#[test]
fn managerless_task_world_callbacks_honor_borrows_and_refuse_unique() {
    let _guard = lock();
    for row in ["extern:BaseIO.asTask", "extern:Task.spawn"] {
        for ownership in [
            ArgumentOwnership::Borrowed,
            ArgumentOwnership::Owned,
            ArgumentOwnership::Scalar,
            ArgumentOwnership::Unique,
        ] {
            let program = validated(vec![
                function(
                    0,
                    0,
                    5,
                    vec![
                        Instruction::String {
                            dst: r(0),
                            value: "captured task argument".to_string(),
                        },
                        Instruction::Closure {
                            dst: r(1),
                            function: fid(1),
                            captures: vec![r(0)],
                            capture_ownership: vec![ArgumentOwnership::Borrowed],
                        },
                        Instruction::Nat {
                            dst: r(2),
                            value: 0,
                        },
                        intrinsic(r(3), row, vec![r(1), r(2)]),
                        intrinsic(r(4), "extern:Task.get", vec![r(3)]),
                        Instruction::Return { src: r(4) },
                    ],
                ),
                function_with_ownership(
                    1,
                    vec![ArgumentOwnership::Borrowed, ownership],
                    3,
                    vec![
                        Instruction::Array {
                            dst: r(2),
                            items: vec![r(0), r(1)],
                        },
                        Instruction::Return { src: r(2) },
                    ],
                ),
            ]);
            shadow::enable();
            let outcome = execute(&program, ExecutionLimits::default(), None);
            if ownership == ArgumentOwnership::Unique {
                assert!(matches!(
                    outcome,
                    Outcome::Complete(VmExit::Refused {
                        refusal: VmRefusal::ApplyOwnershipMismatch {
                            function,
                            argument: 0,
                            expected: ArgumentOwnership::Unique,
                            actual: ArgumentOwnership::Scalar,
                        },
                        ..
                    }) if function == fid(1)
                ));
            } else {
                let completed = returned(outcome);
                assert_eq!(completed.value.array_view(), (2, 2));
                assert_eq!(
                    string_contents(&completed.value.array_child(0)),
                    "captured task argument",
                    "{row} {ownership:?}"
                );
                assert_eq!(completed.value.array_child(1).unbox(), 0);
                drop(completed);
            }
            let (events, live) = shadow::disable_and_drain();
            assert_eq!(live, 0, "{row} {ownership:?} releases every object");
            assert!(
                events.iter().all(|event| {
                    event.kind != shadow::EventKind::DoubleRelease
                        && event.kind != shadow::EventKind::ForeignPointer
                }),
                "{row} {ownership:?} preserves the ownership graph"
            );
        }
    }
}

fn base_io_composition_callback_program(
    row: &str,
    scalar_payload: bool,
    callback: Function,
) -> ValidatedProgram {
    validated(vec![
        function(
            0,
            0,
            13,
            vec![
                if scalar_payload {
                    Instruction::Nat {
                        dst: r(0),
                        value: 41,
                    }
                } else {
                    Instruction::String {
                        dst: r(0),
                        value: "retained task payload".to_string(),
                    }
                },
                // Task.pure consumes its argument. Keep the original alias
                // alive so the assertions can compare its exact identity.
                Instruction::Copy {
                    dst: r(10),
                    src: r(0),
                },
                intrinsic(r(1), "extern:Task.pure", vec![r(10)]),
                Instruction::String {
                    dst: r(2),
                    value: "captured composition argument".to_string(),
                },
                Instruction::Closure {
                    dst: r(3),
                    function: fid(1),
                    captures: vec![r(2)],
                    capture_ownership: vec![ArgumentOwnership::Borrowed],
                },
                Instruction::Nat {
                    dst: r(4),
                    value: 0,
                },
                Instruction::Nat {
                    dst: r(5),
                    value: 0,
                },
                intrinsic(
                    r(6),
                    row,
                    if row == "extern:BaseIO.mapTask" {
                        vec![r(3), r(1), r(4), r(5)]
                    } else {
                        vec![r(1), r(3), r(4), r(5)]
                    },
                ),
                // Task.get consumes its task; retain both task aliases for
                // the later identity and finished-state assertions.
                Instruction::Copy {
                    dst: r(11),
                    src: r(6),
                },
                intrinsic(r(7), "extern:Task.get", vec![r(11)]),
                Instruction::Copy {
                    dst: r(12),
                    src: r(1),
                },
                intrinsic(r(8), "extern:Task.get", vec![r(12)]),
                Instruction::Array {
                    dst: r(9),
                    items: vec![r(0), r(1), r(2), r(3), r(6), r(7), r(8)],
                },
                Instruction::Return { src: r(9) },
            ],
        ),
        callback,
    ])
}

#[test]
fn managerless_base_io_composition_honors_callback_ownership_without_claiming_unique() {
    let _guard = lock();
    let dispositions = [
        ArgumentOwnership::Borrowed,
        ArgumentOwnership::Owned,
        ArgumentOwnership::Scalar,
        ArgumentOwnership::Unique,
    ];
    for row in ["extern:BaseIO.mapTask", "extern:BaseIO.bindTask"] {
        for scalar_payload in [false, true] {
            for payload in dispositions {
                for world in dispositions {
                    let mut code = vec![Instruction::Array {
                        dst: r(3),
                        items: vec![r(0), r(1), r(2)],
                    }];
                    if row == "extern:BaseIO.bindTask" {
                        code.push(intrinsic(r(4), "extern:Task.pure", vec![r(3)]));
                        code.push(Instruction::Return { src: r(4) });
                    } else {
                        code.push(Instruction::Return { src: r(3) });
                    }
                    let program = base_io_composition_callback_program(
                        row,
                        scalar_payload,
                        function_with_ownership(
                            1,
                            vec![ArgumentOwnership::Borrowed, payload, world],
                            5,
                            code,
                        ),
                    );
                    let invalid_payload = payload == ArgumentOwnership::Unique
                        || (payload == ArgumentOwnership::Scalar && !scalar_payload);
                    let invalid_world = world == ArgumentOwnership::Unique;
                    shadow::enable();
                    let outcome = execute(&program, ExecutionLimits::default(), None);
                    if invalid_payload || invalid_world {
                        let argument = usize::from(!invalid_payload);
                        let expected = if invalid_payload { payload } else { world };
                        let actual = if invalid_payload && !scalar_payload {
                            ArgumentOwnership::Owned
                        } else {
                            ArgumentOwnership::Scalar
                        };
                        assert!(
                            matches!(
                                outcome,
                                Outcome::Complete(VmExit::Refused {
                                    refusal: VmRefusal::ApplyOwnershipMismatch {
                                        function,
                                        argument: observed_argument,
                                        expected: observed_expected,
                                        actual: observed_actual,
                                    },
                                    usage,
                                }) if function == fid(1)
                                    && observed_argument == argument
                                    && observed_expected == expected
                                    && observed_actual == actual
                                    && usage.peak_stack_depth == 1
                            ),
                            "{row}, scalar payload {scalar_payload}, {payload:?}/{world:?}"
                        );
                    } else {
                        let completed = returned(outcome);
                        assert_eq!(completed.value.array_view(), (7, 7));
                        assert_eq!(completed.usage.peak_stack_depth, 2);
                        let retained = completed.value.array_child(0);
                        if scalar_payload {
                            assert_eq!(retained.unbox(), 41);
                        } else {
                            assert_eq!(string_contents(&retained), "retained task payload");
                        }
                        let original = completed
                            .value
                            .array_child(1)
                            .finished_task_value()
                            .expect("the original task is still finished");
                        assert_eq!(original.identity_token(), retained.identity_token());
                        let captured = completed.value.array_child(2);
                        assert_eq!(string_contents(&captured), "captured composition argument");
                        assert_eq!(
                            value_kind(&completed.value.array_child(3)),
                            ValueKind::Closure
                        );
                        let result = completed.value.array_child(5);
                        assert_eq!(result.array_view(), (3, 3));
                        assert_eq!(
                            result.array_child(0).identity_token(),
                            captured.identity_token()
                        );
                        assert_eq!(
                            result.array_child(1).identity_token(),
                            retained.identity_token()
                        );
                        assert_eq!(result.array_child(2).unbox(), 0);
                        let composed = completed
                            .value
                            .array_child(4)
                            .finished_task_value()
                            .expect("the composed task is finished");
                        assert_eq!(composed.identity_token(), result.identity_token());
                        assert_eq!(
                            completed.value.array_child(6).identity_token(),
                            retained.identity_token(),
                            "a later read of the original task retains its exact payload"
                        );
                        drop(composed);
                        drop(result);
                        drop(captured);
                        drop(original);
                        drop(retained);
                        drop(completed);
                    }
                    let (events, live) = shadow::disable_and_drain();
                    assert_eq!(
                        live, 0,
                        "{row}, scalar payload {scalar_payload}, {payload:?}/{world:?}"
                    );
                    assert!(events.iter().all(|event| {
                        event.kind != shadow::EventKind::DoubleRelease
                            && event.kind != shadow::EventKind::ForeignPointer
                    }));
                }
            }
        }
    }
}

#[test]
fn managerless_base_io_composition_refuses_overapplication_and_retains_partial_callbacks() {
    let _guard = lock();
    for row in ["extern:BaseIO.mapTask", "extern:BaseIO.bindTask"] {
        for remaining in [1, 3] {
            let arity = remaining + 1;
            let program = base_io_composition_callback_program(
                row,
                false,
                function_with_ownership(
                    1,
                    vec![ArgumentOwnership::Borrowed; arity],
                    u16::try_from(arity).unwrap(),
                    vec![Instruction::Panic { message: r(0) }],
                ),
            );
            shadow::enable();
            let outcome = execute(&program, ExecutionLimits::default(), None);
            if remaining == 1 {
                assert!(matches!(
                    outcome,
                    Outcome::Complete(VmExit::Refused {
                        refusal: VmRefusal::MalformedClosure {
                            reason: "task composition continuation parameters are absent",
                        },
                        usage,
                    }) if usage.peak_stack_depth == 1
                ));
            } else if row == "extern:BaseIO.bindTask" {
                assert!(matches!(
                    outcome,
                    Outcome::Complete(VmExit::Refused {
                        refusal: VmRefusal::TypeMismatch {
                            operation: "Task.bind result",
                            argument: 0,
                            expected: "finished Task",
                            actual: ValueKind::Closure,
                        },
                        usage,
                    }) if usage.peak_stack_depth == 1
                ));
            } else {
                let completed = returned(outcome);
                assert_eq!(completed.usage.peak_stack_depth, 1);
                let partial = completed.value.array_child(5);
                assert_eq!(value_kind(&partial), ValueKind::Closure);
                let (arity, fixed) = partial.closure_shell_parts().unwrap();
                assert_eq!(arity, 5);
                assert_eq!(fixed.len(), 4);
                assert_eq!(fixed[0].unbox(), 1);
                assert_eq!(string_contents(&fixed[1]), "captured composition argument");
                assert_eq!(string_contents(&fixed[2]), "retained task payload");
                assert_eq!(fixed[3].unbox(), 0);
                drop(fixed);
                drop(partial);
                drop(completed);
            }
            let (events, live) = shadow::disable_and_drain();
            assert_eq!(live, 0, "{row}, remaining parameters {remaining}");
            assert!(events.iter().all(|event| {
                event.kind != shadow::EventKind::DoubleRelease
                    && event.kind != shadow::EventKind::ForeignPointer
            }));
        }
    }
}

#[test]
fn managerless_base_io_map_and_bind_apply_real_world_and_compose_finished_tasks() {
    let _guard = lock();
    let program = validated(vec![
        function(
            0,
            0,
            11,
            vec![
                Instruction::String {
                    dst: r(0),
                    value: "seed".to_string(),
                },
                intrinsic(r(1), "extern:Task.pure", vec![r(0)]),
                Instruction::Closure {
                    dst: r(2),
                    function: fid(1),
                    captures: Vec::new(),
                    capture_ownership: Vec::new(),
                },
                Instruction::Nat {
                    dst: r(3),
                    value: 0,
                },
                Instruction::Nat {
                    dst: r(4),
                    value: 0,
                },
                intrinsic(r(5), "extern:BaseIO.mapTask", vec![r(2), r(1), r(3), r(4)]),
                Instruction::Closure {
                    dst: r(6),
                    function: fid(2),
                    captures: Vec::new(),
                    capture_ownership: Vec::new(),
                },
                intrinsic(r(7), "extern:BaseIO.bindTask", vec![r(5), r(6), r(3), r(4)]),
                Instruction::Copy {
                    dst: r(8),
                    src: r(7),
                },
                intrinsic(r(9), "extern:Task.get", vec![r(8)]),
                Instruction::Array {
                    dst: r(10),
                    items: vec![r(1), r(5), r(7), r(9)],
                },
                Instruction::Return { src: r(10) },
            ],
        ),
        function_with_ownership(
            1,
            vec![ArgumentOwnership::Owned, ArgumentOwnership::Scalar],
            3,
            vec![
                Instruction::Array {
                    dst: r(2),
                    items: vec![r(0), r(1)],
                },
                Instruction::Return { src: r(2) },
            ],
        ),
        function_with_ownership(
            2,
            vec![ArgumentOwnership::Owned, ArgumentOwnership::Scalar],
            4,
            vec![
                Instruction::Array {
                    dst: r(2),
                    items: vec![r(0), r(1)],
                },
                intrinsic(r(3), "extern:Task.pure", vec![r(2)]),
                Instruction::Return { src: r(3) },
            ],
        ),
    ]);

    shadow::enable();
    let completed = returned(execute(&program, ExecutionLimits::default(), None));
    assert_eq!(completed.value.array_view(), (4, 4));
    assert_eq!(completed.usage.peak_stack_depth, 2);
    assert_eq!(value_kind(&completed.value.array_child(0)), ValueKind::Task);
    assert_eq!(value_kind(&completed.value.array_child(1)), ValueKind::Task);
    assert_eq!(value_kind(&completed.value.array_child(2)), ValueKind::Task);

    let mapped = completed
        .value
        .array_child(1)
        .finished_task_value()
        .expect("BaseIO.mapTask returns a finished task");
    assert_eq!(mapped.array_view(), (2, 2));
    assert_eq!(string_contents(&mapped.array_child(0)), "seed");
    assert_eq!(
        mapped.array_child(1).unbox(),
        0,
        "BaseIO.mapTask supplies RealWorld as Unit"
    );

    let bound = completed.value.array_child(3);
    assert_eq!(bound.array_view(), (2, 2));
    assert_eq!(
        bound.array_child(0).identity_token(),
        mapped.identity_token(),
        "BaseIO.bindTask receives the mapped task's exact retained value"
    );
    assert_eq!(
        bound.array_child(1).unbox(),
        0,
        "BaseIO.bindTask supplies RealWorld as Unit"
    );
    drop(bound);
    drop(mapped);
    drop(completed);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "BaseIO task composition releases every ABI object");
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "BaseIO task composition preserves the Marrow ownership graph"
    );

    let wrong_first_argument = |row: &str| {
        validated(vec![function(
            0,
            0,
            4,
            vec![
                Instruction::String {
                    dst: r(0),
                    value: "wrong kind".to_string(),
                },
                Instruction::String {
                    dst: r(1),
                    value: "also wrong".to_string(),
                },
                Instruction::Nat {
                    dst: r(2),
                    value: 0,
                },
                intrinsic(r(3), row, vec![r(0), r(1), r(2), r(2)]),
                Instruction::Return { src: r(3) },
            ],
        )])
    };
    let wrong_map_action = wrong_first_argument("extern:BaseIO.mapTask");
    let wrong_bind_task = wrong_first_argument("extern:BaseIO.bindTask");

    shadow::enable();
    assert!(matches!(
        execute(&wrong_map_action, ExecutionLimits::default(), None),
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::TypeMismatch {
                operation: "BaseIO.mapTask",
                argument: 0,
                expected: "Golem closure",
                actual: ValueKind::String,
            },
            ..
        })
    ));
    assert!(matches!(
        execute(&wrong_bind_task, ExecutionLimits::default(), None),
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::TypeMismatch {
                operation: "BaseIO.bindTask",
                argument: 0,
                expected: "finished Task",
                actual: ValueKind::String,
            },
            ..
        })
    ));
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "BaseIO map/bind refusals retain no ABI object");
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "BaseIO map/bind refusals preserve the Marrow ownership graph"
    );
}

#[test]
fn managerless_task_bind_returns_the_continuation_task_without_rewrapping() {
    let _guard = lock();
    let program = validated(vec![
        function(
            0,
            0,
            8,
            vec![
                Instruction::String {
                    dst: r(0),
                    value: "source".to_string(),
                },
                intrinsic(r(1), "extern:Task.pure", vec![r(0)]),
                Instruction::String {
                    dst: r(2),
                    value: "result".to_string(),
                },
                intrinsic(r(3), "extern:Task.pure", vec![r(2)]),
                Instruction::Closure {
                    dst: r(4),
                    function: fid(1),
                    captures: vec![r(3)],
                    capture_ownership: vec![ArgumentOwnership::Borrowed],
                },
                Instruction::Nat {
                    dst: r(5),
                    value: 0,
                },
                intrinsic(r(6), "extern:Task.bind", vec![r(1), r(4), r(5), r(5)]),
                Instruction::Array {
                    dst: r(7),
                    items: vec![r(3), r(6)],
                },
                Instruction::Return { src: r(7) },
            ],
        ),
        function_with_ownership(
            1,
            vec![ArgumentOwnership::Borrowed, ArgumentOwnership::Owned],
            2,
            vec![Instruction::Return { src: r(0) }],
        ),
    ]);

    let completed = returned(execute(&program, ExecutionLimits::default(), None));
    let expected = completed.value.array_child(0);
    let bound = completed.value.array_child(1);
    assert_eq!(
        expected.identity_token(),
        bound.identity_token(),
        "managerless bind returns the continuation task itself"
    );
    let payload = bound
        .finished_task_value()
        .expect("the continuation returned a finished task");
    assert_eq!(string_contents(&payload), "result");
}

#[test]
fn managerless_task_spawn_wraps_an_under_applied_closure_without_entering_it() {
    let _guard = lock();
    let program = managerless_spawn_program(2, 2, vec![Instruction::Return { src: r(0) }]);

    let completed = returned(execute(&program, ExecutionLimits::default(), None));
    assert_eq!(
        completed.usage.peak_stack_depth, 1,
        "under-application does not enter the target"
    );
    assert_eq!(value_kind(&completed.value), ValueKind::Closure);
    assert_eq!(completed.value.closure_view(), (3, 2));
    let (_, fixed) = completed
        .value
        .closure_shell_parts()
        .expect("the task payload remains a Golem closure shell");
    assert_eq!(fixed[0].unbox(), 1);
    assert_eq!(fixed[1].unbox(), 0, "Task.spawn supplies Unit");
}

#[test]
fn internal_thunk_and_task_application_bind_argument_ownership_before_entry() {
    let _guard = lock();
    let thunk = |ownership| {
        validated(vec![
            function(
                0,
                0,
                3,
                vec![
                    Instruction::Closure {
                        dst: r(0),
                        function: fid(1),
                        captures: Vec::new(),
                        capture_ownership: Vec::new(),
                    },
                    intrinsic(r(1), "extern:Thunk.mk", vec![r(0)]),
                    intrinsic(r(2), "extern:Thunk.get", vec![r(1)]),
                    Instruction::Return { src: r(2) },
                ],
            ),
            function_with_ownership(
                1,
                vec![ownership],
                2,
                vec![
                    Instruction::String {
                        dst: r(1),
                        value: "unit result".to_string(),
                    },
                    Instruction::Return { src: r(1) },
                ],
            ),
        ])
    };
    let spawn = validated(vec![
        function(
            0,
            0,
            3,
            vec![
                Instruction::Closure {
                    dst: r(0),
                    function: fid(1),
                    captures: Vec::new(),
                    capture_ownership: Vec::new(),
                },
                Instruction::Nat {
                    dst: r(1),
                    value: 0,
                },
                intrinsic(r(2), "extern:Task.spawn", vec![r(0), r(1)]),
                Instruction::Return { src: r(2) },
            ],
        ),
        function_with_ownership(
            1,
            vec![ArgumentOwnership::Unique],
            2,
            vec![
                Instruction::String {
                    dst: r(1),
                    value: "unreachable".to_string(),
                },
                Instruction::Return { src: r(1) },
            ],
        ),
    ]);
    // A retained heap payload may be borrowed, but cannot be relabeled as a scalar.
    let map = validated(vec![
        function(
            0,
            0,
            6,
            vec![
                Instruction::String {
                    dst: r(0),
                    value: "payload".to_string(),
                },
                intrinsic(r(1), "extern:Task.pure", vec![r(0)]),
                Instruction::Closure {
                    dst: r(2),
                    function: fid(1),
                    captures: Vec::new(),
                    capture_ownership: Vec::new(),
                },
                Instruction::Nat {
                    dst: r(3),
                    value: 0,
                },
                Instruction::Nat {
                    dst: r(4),
                    value: 0,
                },
                intrinsic(r(5), "extern:Task.map", vec![r(2), r(1), r(3), r(4)]),
                Instruction::Return { src: r(5) },
            ],
        ),
        function_with_ownership(
            1,
            vec![ArgumentOwnership::Scalar],
            1,
            vec![Instruction::Return { src: r(0) }],
        ),
    ]);
    let bind = validated(vec![
        function(
            0,
            0,
            6,
            vec![
                Instruction::String {
                    dst: r(0),
                    value: "payload".to_string(),
                },
                intrinsic(r(1), "extern:Task.pure", vec![r(0)]),
                Instruction::Closure {
                    dst: r(2),
                    function: fid(1),
                    captures: Vec::new(),
                    capture_ownership: Vec::new(),
                },
                Instruction::Nat {
                    dst: r(3),
                    value: 0,
                },
                Instruction::Nat {
                    dst: r(4),
                    value: 0,
                },
                intrinsic(r(5), "extern:Task.bind", vec![r(1), r(2), r(3), r(4)]),
                Instruction::Return { src: r(5) },
            ],
        ),
        function_with_ownership(
            1,
            vec![ArgumentOwnership::Unique],
            3,
            vec![
                Instruction::String {
                    dst: r(1),
                    value: "unreachable".to_string(),
                },
                intrinsic(r(2), "extern:Task.pure", vec![r(1)]),
                Instruction::Return { src: r(2) },
            ],
        ),
    ]);
    let cases = [
        (
            "Thunk.get",
            thunk(ArgumentOwnership::Unique),
            ArgumentOwnership::Unique,
            ArgumentOwnership::Scalar,
        ),
        (
            "Task.spawn",
            spawn,
            ArgumentOwnership::Unique,
            ArgumentOwnership::Scalar,
        ),
        (
            "Task.map",
            map,
            ArgumentOwnership::Scalar,
            ArgumentOwnership::Owned,
        ),
        (
            "Task.bind",
            bind,
            ArgumentOwnership::Unique,
            ArgumentOwnership::Owned,
        ),
    ];

    shadow::enable();
    // An internally supplied Unit has no heap ownership to transfer. Source
    // thunks borrow it; only a Unique claim is refused before entering them.
    let completed = returned(execute(
        &thunk(ArgumentOwnership::Borrowed),
        ExecutionLimits::default(),
        None,
    ));
    assert_eq!(string_contents(&completed.value), "unit result");
    assert_eq!(completed.usage.peak_stack_depth, 2);
    drop(completed);
    for (row, program, expected, actual) in cases {
        assert!(
            matches!(
                execute(&program, ExecutionLimits::default(), None),
                Outcome::Complete(VmExit::Refused {
                    refusal: VmRefusal::ApplyOwnershipMismatch {
                        function,
                        argument: 0,
                        expected: observed_expected,
                        actual: observed_actual,
                    },
                    usage,
                }) if function == fid(1)
                    && observed_expected == expected
                    && observed_actual == actual
                    && usage.peak_stack_depth == 1
            ),
            "{row} must reject its internal argument contract before target entry"
        );
    }
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "internal ownership refusals release every transferred value"
    );
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "internal ownership refusals preserve exact ABI ownership"
    );
}

#[test]
fn managerless_task_rows_refuse_bad_kinds_scalars_and_bind_results_without_leaks() {
    let _guard = lock();
    let wrong_closure = validated(vec![function(
        0,
        0,
        3,
        vec![
            Instruction::String {
                dst: r(0),
                value: "not a closure".to_string(),
            },
            Instruction::Nat {
                dst: r(1),
                value: 0,
            },
            intrinsic(r(2), "extern:Task.spawn", vec![r(0), r(1)]),
            Instruction::Return { src: r(2) },
        ],
    )]);
    let wrong_priority = validated(vec![
        function(
            0,
            0,
            3,
            vec![
                Instruction::Closure {
                    dst: r(0),
                    function: fid(1),
                    captures: Vec::new(),
                    capture_ownership: Vec::new(),
                },
                Instruction::String {
                    dst: r(1),
                    value: "not a priority".to_string(),
                },
                intrinsic(r(2), "extern:Task.spawn", vec![r(0), r(1)]),
                Instruction::Return { src: r(2) },
            ],
        ),
        function_with_ownership(
            1,
            vec![ArgumentOwnership::Scalar],
            1,
            vec![Instruction::Return { src: r(0) }],
        ),
    ]);
    let invalid_sync = validated(vec![
        function(
            0,
            0,
            6,
            vec![
                Instruction::String {
                    dst: r(0),
                    value: "payload".to_string(),
                },
                intrinsic(r(1), "extern:Task.pure", vec![r(0)]),
                Instruction::Closure {
                    dst: r(2),
                    function: fid(1),
                    captures: Vec::new(),
                    capture_ownership: Vec::new(),
                },
                Instruction::Nat {
                    dst: r(3),
                    value: 0,
                },
                Instruction::Nat {
                    dst: r(4),
                    value: 2,
                },
                intrinsic(r(5), "extern:Task.map", vec![r(2), r(1), r(3), r(4)]),
                Instruction::Return { src: r(5) },
            ],
        ),
        function_with_ownership(
            1,
            vec![ArgumentOwnership::Owned],
            1,
            vec![Instruction::Return { src: r(0) }],
        ),
    ]);
    let bind_non_task = validated(vec![
        function(
            0,
            0,
            5,
            vec![
                Instruction::String {
                    dst: r(0),
                    value: "source".to_string(),
                },
                intrinsic(r(1), "extern:Task.pure", vec![r(0)]),
                Instruction::Closure {
                    dst: r(2),
                    function: fid(1),
                    captures: Vec::new(),
                    capture_ownership: Vec::new(),
                },
                Instruction::Nat {
                    dst: r(3),
                    value: 0,
                },
                intrinsic(r(4), "extern:Task.bind", vec![r(1), r(2), r(3), r(3)]),
                Instruction::Return { src: r(4) },
            ],
        ),
        function_with_ownership(
            1,
            vec![ArgumentOwnership::Owned],
            2,
            vec![
                Instruction::String {
                    dst: r(1),
                    value: "not a Task".to_string(),
                },
                Instruction::Return { src: r(1) },
            ],
        ),
    ]);

    shadow::enable();
    assert!(matches!(
        execute(&wrong_closure, ExecutionLimits::default(), None),
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::TypeMismatch {
                operation: "Task.spawn",
                argument: 0,
                expected: "Golem closure",
                actual: ValueKind::String,
            },
            ..
        })
    ));
    assert!(matches!(
        execute(&wrong_priority, ExecutionLimits::default(), None),
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::TypeMismatch {
                operation: "Task.spawn",
                argument: 1,
                expected: "Nat",
                actual: ValueKind::String,
            },
            ..
        })
    ));
    assert!(matches!(
        execute(&invalid_sync, ExecutionLimits::default(), None),
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::InvalidBoolScalar {
                operation: "Task.map",
                argument: 3,
                value: 2,
            },
            ..
        })
    ));
    assert!(matches!(
        execute(&bind_non_task, ExecutionLimits::default(), None),
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::TypeMismatch {
                operation: "Task.bind result",
                argument: 0,
                expected: "finished Task",
                actual: ValueKind::String,
            },
            ..
        })
    ));
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "every managerless task refusal releases its inputs"
    );
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "task refusal paths preserve exact ABI ownership"
    );
}

#[test]
fn managerless_task_stops_and_panics_do_not_publish_or_leak() {
    let _guard = lock();
    let simple = managerless_spawn_program(
        1,
        2,
        vec![
            Instruction::String {
                dst: r(1),
                value: "recovered".to_string(),
            },
            Instruction::Return { src: r(1) },
        ],
    );

    shadow::enable();
    let step_limited = execute(
        &simple,
        ExecutionLimits {
            max_steps: 3,
            max_stack_depth: 8,
            ..ExecutionLimits::default()
        },
        None,
    );
    assert!(matches!(
        step_limited,
        Outcome::Inconclusive(ref inconclusive)
            if matches!(
                inconclusive.cause,
                InconclusiveCause::ResourceExhausted { ref usage }
                    if usage.reason
                        == ResourceReason::ExecutionSteps
            )
    ));

    let stack_limited = execute(
        &simple,
        ExecutionLimits {
            max_steps: 20,
            max_stack_depth: 1,
            ..ExecutionLimits::default()
        },
        None,
    );
    assert!(matches!(
        stack_limited,
        Outcome::Inconclusive(ref inconclusive)
            if matches!(
                inconclusive.cause,
                InconclusiveCause::ResourceExhausted { ref usage }
                    if usage.reason == ResourceReason::RecursionDepth { limit: 1 }
            )
    ));

    let polls = Cell::new(0usize);
    let cancel_in_callee = || {
        let next = polls.get() + 1;
        polls.set(next);
        next == 4
    };
    assert!(matches!(
        execute(
            &simple,
            ExecutionLimits::default(),
            Some(&cancel_in_callee)
        ),
        Outcome::Inconclusive(ref inconclusive)
            if matches!(inconclusive.cause, InconclusiveCause::Cancelled { .. })
    ));

    let panicking = managerless_spawn_program(
        1,
        2,
        vec![
            Instruction::String {
                dst: r(1),
                value: "boom".to_string(),
            },
            Instruction::Panic { message: r(1) },
        ],
    );
    assert!(matches!(
        execute(&panicking, ExecutionLimits::default(), None),
        Outcome::Complete(VmExit::Panicked { message, .. }) if message == "boom"
    ));

    let recovered = returned(execute(&simple, ExecutionLimits::default(), None));
    assert_eq!(string_contents(&recovered.value), "recovered");
    drop(recovered);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "every stopped task continuation is reclaimed");
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "task stop, panic, and recovery keep the ownership graph balanced"
    );
}

#[test]
fn pure_effect_intrinsics_refuse_wrong_abi_kinds_without_leaks() {
    let _guard = lock();
    let cases = [
        ("extern:ST.Prim.Ref.get", "ST.Prim.Ref.get", "ST.Ref"),
        ("extern:ST.Prim.Ref.take", "ST.Prim.Ref.take", "ST.Ref"),
        ("extern:Thunk.mk", "Thunk.mk", "Golem closure"),
        ("extern:Thunk.get", "Thunk.get", "Thunk"),
        ("extern:Task.get", "Task.get", "finished Task"),
        ("extern:IO.cancel", "IO.cancel", "Task"),
        ("extern:IO.getTaskState", "IO.getTaskState", "Task"),
        ("extern:IO.wait", "IO.wait", "finished Task"),
        ("extern:IO.waitAny", "IO.waitAny", "non-empty List (Task _)"),
    ];

    shadow::enable();
    for (row, operation, expected) in cases {
        let program = validated(vec![function(
            0,
            0,
            2,
            vec![
                Instruction::String {
                    dst: r(0),
                    value: "wrong kind".to_string(),
                },
                intrinsic(r(1), row, vec![r(0)]),
                Instruction::Return { src: r(1) },
            ],
        )]);
        assert!(matches!(
            execute(&program, ExecutionLimits::default(), None),
            Outcome::Complete(VmExit::Refused {
                refusal: VmRefusal::TypeMismatch {
                    operation: actual_operation,
                    argument: 0,
                    expected: actual_expected,
                    actual: ValueKind::String,
                },
                ..
            }) if actual_operation == operation && actual_expected == expected
        ));
    }
    let wrong_arity = validated(vec![function(
        0,
        0,
        1,
        vec![
            Instruction::Intrinsic {
                dst: r(0),
                row: "extern:ST.Prim.Ref.take".to_string(),
                args: Vec::new(),
                argument_ownership: Vec::new(),
                result_ownership: contract_result_ownership("extern:ST.Prim.Ref.take"),
            },
            Instruction::Return { src: r(0) },
        ],
    )]);
    assert!(matches!(
        execute(&wrong_arity, ExecutionLimits::default(), None),
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::IntrinsicOwnershipContract {
                ref row,
                ref reason,
            },
            ..
        }) if row == "extern:ST.Prim.Ref.take"
            && reason.contains("1 executable arguments, FLBC carries 0")
    ));
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "typed effect refusals retain no operand");
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "typed effect refusals preserve the owned object graph"
    );
}

/// `ST.Ref.get` / `take` / `swap` on a taken cell used to abort in the
/// asserting ABI (`null reference read` / `null reference take`). That is
/// user code, not an invariant failure (FL-INV-07).
#[test]
fn st_ref_get_take_and_swap_on_an_empty_cell_are_typed_refusals() {
    let _guard = lock();
    let cases = [
        "extern:ST.Prim.Ref.get",
        "extern:ST.Prim.Ref.take",
        "extern:ST.Prim.Ref.swap",
    ];

    shadow::enable();
    for row in cases {
        let mut code = vec![
            Instruction::Nat {
                dst: r(0),
                value: 1,
            },
            intrinsic(r(1), "extern:ST.Prim.mkRef", vec![r(0)]),
            intrinsic(r(2), "extern:ST.Prim.Ref.take", vec![r(1)]),
        ];
        if row == "extern:ST.Prim.Ref.swap" {
            code.push(Instruction::Nat {
                dst: r(3),
                value: 2,
            });
            code.push(intrinsic(r(4), row, vec![r(1), r(3)]));
            code.push(Instruction::Return { src: r(4) });
        } else {
            code.push(intrinsic(r(3), row, vec![r(1)]));
            code.push(Instruction::Return { src: r(3) });
        }
        let program = validated(vec![function(0, 0, 5, code)]);
        assert!(
            matches!(
                execute(&program, ExecutionLimits::default(), None),
                Outcome::Complete(VmExit::Refused {
                    refusal: VmRefusal::InvalidRefObject,
                    ..
                })
            ),
            "{row} on an empty cell must refuse, not abort"
        );
    }
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "empty-cell refusals retain no operand");
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "empty-cell refusals preserve the owned object graph"
    );
}

#[test]
fn monotonic_clock_rows_execute_from_canonical_flbc_and_respect_stops() {
    let _guard = lock();
    let program = validated(vec![function(
        0,
        0,
        4,
        vec![
            intrinsic(r(0), "extern:IO.monoNanosNow", vec![]),
            intrinsic(r(1), "extern:IO.monoMsNow", vec![]),
            intrinsic(r(2), "extern:IO.monoNanosNow", vec![]),
            Instruction::Array {
                dst: r(3),
                items: vec![r(0), r(1), r(2)],
            },
            Instruction::Return { src: r(3) },
        ],
    )]);
    let bytes = encode_canonical(&program, CodecLimits::default()).unwrap();
    let program = decode_canonical(&bytes, CodecLimits::default()).unwrap();
    let mut caches = InlineCaches::try_new(16).unwrap();
    let context = cache_context(0, 0, Mode::Sound);
    let mut previous = 0;
    shadow::enable();
    for _ in 0..2 {
        let result = returned(execute_cached(
            &program,
            ExecutionLimits::default(),
            None,
            context,
            &mut caches,
        ));
        let number = |index| {
            let value = result.value.array_child(index);
            if value.is_scalar() {
                value.unbox() as u64
            } else {
                let (_, size, limbs) = value.mpz_view();
                assert_eq!(size, 1);
                assert_eq!(limbs.len(), 1);
                limbs[0]
            }
        };
        let (first, millis, last) = (number(0), number(1), number(2));
        assert!(first > 0);
        assert!(first >= previous);
        assert!(first <= last);
        assert!(first / 1_000_000 <= millis);
        assert!(millis <= last / 1_000_000);
        assert_eq!(result.usage.steps, 5);
        previous = last;
    }
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0);
    assert!(events.iter().all(|event| !matches!(
        event.kind,
        shadow::EventKind::DoubleRelease | shadow::EventKind::ForeignPointer
    )));

    assert!(matches!(
        execute(
            &program,
            ExecutionLimits {
                max_steps: 0,
                ..ExecutionLimits::default()
            },
            None,
        ),
        Outcome::Inconclusive(_)
    ));
    assert!(matches!(
        execute(&program, ExecutionLimits::default(), Some(&|| true)),
        Outcome::Inconclusive(_)
    ));
    for row in ["extern:IO.monoMsNow", "extern:IO.monoNanosNow"] {
        let wrong_arity = validated(vec![function(
            0,
            0,
            2,
            vec![
                Instruction::Nat {
                    dst: r(0),
                    value: 0,
                },
                intrinsic(r(1), row, vec![r(0)]),
                Instruction::Return { src: r(1) },
            ],
        )]);
        assert!(matches!(
            execute(&wrong_arity, ExecutionLimits::default(), None),
            Outcome::Complete(VmExit::Refused {
                refusal: VmRefusal::IntrinsicArity { .. },
                ..
            })
        ));
    }
}

#[test]
fn heartbeat_io_intrinsics_share_marrow_state_through_the_u64_boundary() {
    let _guard = lock();
    heartbeat::set_allocation_heartbeats(0);
    shadow::enable();

    let small = validated(vec![function(
        0,
        0,
        4,
        vec![
            Instruction::Nat {
                dst: r(0),
                value: 37,
            },
            intrinsic(r(1), "extern:IO.setNumHeartbeats", vec![r(0)]),
            intrinsic(r(2), "extern:IO.getNumHeartbeats", Vec::new()),
            Instruction::Array {
                dst: r(3),
                items: vec![r(1), r(2)],
            },
            Instruction::Return { src: r(3) },
        ],
    )]);
    let completed = returned(execute(&small, ExecutionLimits::default(), None));
    assert_eq!(completed.usage.steps, 5);
    assert_eq!(completed.usage.system_polls, 5);
    assert_eq!(completed.value.array_child(0).unbox(), 0);
    assert_eq!(completed.value.array_child(1).unbox(), 37);
    assert_eq!(heartbeat::allocation_heartbeats(), 37);
    drop(completed);

    // A big Nat exercises the pin's low-64 setter and owned-result arms.
    // Each getter snapshots MAX, then allocating the returned mpz advances the
    // live counter once and wraps it to zero.
    heartbeat::set_allocation_heartbeats(u64::MAX);
    let wide = validated(vec![function(
        0,
        0,
        4,
        vec![
            intrinsic(r(0), "extern:IO.getNumHeartbeats", Vec::new()),
            intrinsic(r(1), "extern:IO.setNumHeartbeats", vec![r(0)]),
            intrinsic(r(2), "extern:IO.getNumHeartbeats", Vec::new()),
            Instruction::Array {
                dst: r(3),
                items: vec![r(0), r(1), r(2)],
            },
            Instruction::Return { src: r(3) },
        ],
    )]);
    let completed = returned(execute(&wide, ExecutionLimits::default(), None));
    assert_eq!(completed.usage.steps, 5);
    assert_eq!(completed.usage.system_polls, 5);

    for index in [0, 2] {
        let value = completed.value.array_child(index);
        assert_eq!(value_kind(&value), ValueKind::Mpz);
        let (_, size, limbs) = value.mpz_view();
        assert_eq!(size, 1);
        assert_eq!(limbs, &[u64::MAX]);
    }
    assert_eq!(completed.value.array_child(1).unbox(), 0);
    assert_eq!(heartbeat::allocation_heartbeats(), 0);
    drop(completed);
    heartbeat::set_allocation_heartbeats(0);

    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "heartbeat IO execution retained no ABI value");
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "heartbeat IO execution preserves the Marrow ownership graph"
    );
}

#[test]
fn platform_and_runtime_phase_intrinsics_execute_from_canonical_flbc_without_leaks() {
    let _guard = lock();
    let program = validated(vec![function(
        0,
        0,
        8,
        vec![
            Instruction::Nat {
                dst: r(0),
                value: 0,
            },
            intrinsic(r(1), "extern:System.Platform.getNumBits", vec![r(0)]),
            intrinsic(r(2), "extern:System.Platform.getIsWindows", vec![r(0)]),
            intrinsic(r(3), "extern:System.Platform.getIsOSX", vec![r(0)]),
            intrinsic(r(4), "extern:System.Platform.getIsLinux", vec![r(0)]),
            intrinsic(r(5), "extern:System.Platform.getIsEmscripten", vec![r(0)]),
            intrinsic(r(6), "extern:IO.initializing", Vec::new()),
            Instruction::Array {
                dst: r(7),
                items: vec![r(1), r(2), r(3), r(4), r(5), r(6)],
            },
            Instruction::Return { src: r(7) },
        ],
    )]);
    let bytes = encode_canonical(&program, CodecLimits::default()).expect("encode platform FLBC");
    let decoded = decode_canonical(&bytes, CodecLimits::default()).expect("decode platform FLBC");

    shadow::enable();
    let completed = returned(execute(&decoded, ExecutionLimits::default(), None));
    assert_eq!(completed.usage.steps, 9);
    assert_eq!(completed.usage.system_polls, 9);
    assert_eq!(completed.value.array_child(0).unbox(), 64);
    assert_eq!(
        completed.value.array_child(1).unbox(),
        usize::from(cfg!(target_os = "windows"))
    );
    assert_eq!(
        completed.value.array_child(2).unbox(),
        usize::from(cfg!(target_os = "macos"))
    );
    assert_eq!(
        completed.value.array_child(3).unbox(),
        usize::from(cfg!(target_os = "linux"))
    );
    assert_eq!(
        completed.value.array_child(4).unbox(),
        usize::from(cfg!(target_os = "emscripten"))
    );
    assert_eq!(
        completed.value.array_child(5).unbox(),
        0,
        "definition execution is post-initialization"
    );
    drop(completed);

    let missing_unit = validated(vec![function(
        0,
        0,
        1,
        vec![
            intrinsic(r(0), "extern:System.Platform.getNumBits", Vec::new()),
            Instruction::Return { src: r(0) },
        ],
    )]);
    assert!(matches!(
        execute(&missing_unit, ExecutionLimits::default(), None),
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::IntrinsicArity {
                ref row,
                expected: 1,
                actual: 0,
            },
            ..
        }) if row == "extern:System.Platform.getNumBits"
    ));

    let initializing_argument = validated(vec![function(
        0,
        0,
        2,
        vec![
            Instruction::Nat {
                dst: r(0),
                value: 0,
            },
            intrinsic(r(1), "extern:IO.initializing", vec![r(0)]),
            Instruction::Return { src: r(1) },
        ],
    )]);
    assert!(matches!(
        execute(&initializing_argument, ExecutionLimits::default(), None),
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::IntrinsicArity {
                ref row,
                expected: 0,
                actual: 1,
            },
            ..
        }) if row == "extern:IO.initializing"
    ));

    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "platform and phase probes retain no ABI value");
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "platform and phase probes preserve the Marrow ownership graph"
    );
}

#[test]
fn generated_array_read_family_preserves_values_ownership_and_hostile_refusals() {
    let _guard = lock();
    let program = validated(vec![function(
        0,
        0,
        8,
        vec![
            Instruction::String {
                dst: r(0),
                value: "zero".to_string(),
            },
            Instruction::String {
                dst: r(1),
                value: "one".to_string(),
            },
            Instruction::Array {
                dst: r(2),
                items: vec![r(0), r(1)],
            },
            Instruction::Nat {
                dst: r(3),
                value: 1,
            },
            intrinsic(r(4), "extern:Array.uget", vec![r(2), r(3)]),
            intrinsic(r(5), "extern:Array.usize", vec![r(2)]),
            intrinsic(r(6), "extern:Array.ugetBorrowed", vec![r(2), r(3)]),
            Instruction::Array {
                dst: r(7),
                items: vec![r(2), r(4), r(5), r(6)],
            },
            Instruction::Return { src: r(7) },
        ],
    )]);
    let bytes = encode_canonical(&program, CodecLimits::default()).expect("encode array reads");
    let decoded = decode_canonical(&bytes, CodecLimits::default()).expect("decode array reads");

    shadow::enable();
    let completed = returned(execute(&decoded, ExecutionLimits::default(), None));
    assert_eq!(completed.usage.steps, 9);
    assert_eq!(completed.usage.system_polls, 9);
    let source = completed.value.array_child(0);
    assert_eq!(string_contents(&source.array_child(0)), "zero");
    assert_eq!(string_contents(&source.array_child(1)), "one");
    assert_eq!(string_contents(&completed.value.array_child(1)), "one");
    assert_eq!(
        completed.value.array_child(2).try_ctor_scalar_u64(0),
        Some(2)
    );
    assert_eq!(string_contents(&completed.value.array_child(3)), "one");
    drop(source);
    drop(completed);

    let wrong_array = validated(vec![function(
        0,
        0,
        2,
        vec![
            Instruction::Nat {
                dst: r(0),
                value: 0,
            },
            intrinsic(r(1), "extern:Array.usize", vec![r(0)]),
            Instruction::Return { src: r(1) },
        ],
    )]);
    assert!(matches!(
        execute(&wrong_array, ExecutionLimits::default(), None),
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::TypeMismatch {
                operation: "Array.usize",
                argument: 0,
                expected: "Array",
                actual: ValueKind::Scalar,
            },
            ..
        })
    ));

    let out_of_bounds = validated(vec![function(
        0,
        0,
        4,
        vec![
            Instruction::String {
                dst: r(0),
                value: "only".to_string(),
            },
            Instruction::Array {
                dst: r(1),
                items: vec![r(0)],
            },
            Instruction::Nat {
                dst: r(2),
                value: 1,
            },
            intrinsic(r(3), "extern:Array.uget", vec![r(1), r(2)]),
            Instruction::Return { src: r(3) },
        ],
    )]);
    assert!(matches!(
        execute(&out_of_bounds, ExecutionLimits::default(), None),
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::ArrayIndexOutOfBounds { index: 1, size: 1 },
            ..
        })
    ));

    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "array read paths retain no ABI value");
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "array read paths preserve the Marrow ownership graph"
    );
}

#[test]
fn generated_array_push_reuses_transferred_capacity() {
    let _guard = lock();
    let mut code = vec![Instruction::Array {
        dst: r(0),
        items: Vec::new(),
    }];
    for value in 0..2048 {
        code.push(Instruction::Nat { dst: r(1), value });
        code.push(intrinsic(r(0), "extern:Array.push", vec![r(0), r(1)]));
    }
    code.push(Instruction::Return { src: r(0) });
    let program = validated(vec![function(0, 0, 2, code)]);
    let bytes = encode_canonical(&program, CodecLimits::default()).expect("encode array pushes");
    let program = decode_canonical(&bytes, CodecLimits::default()).expect("decode array pushes");

    shadow::enable();
    let result = returned(execute(&program, ExecutionLimits::default(), None));
    assert_eq!(result.value.array_view().0, 2048);
    for index in 0..2048 {
        assert_eq!(result.value.array_child(index).unbox(), index);
    }
    drop(result);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0);
    let allocations = events
        .iter()
        .filter(|event| {
            event.kind == shadow::EventKind::Alloc && event.category == Some(abi::TAG_ARRAY)
        })
        .count();
    assert!(
        allocations <= 16,
        "Array.push copied each prefix: {allocations}"
    );
    assert!(events.iter().all(|event| !matches!(
        event.kind,
        shadow::EventKind::DoubleRelease | shadow::EventKind::ForeignPointer
    )));
}

#[test]
fn generated_array_push_preserves_shared_aliases_and_owned_children() {
    let _guard = lock();
    let program = validated(vec![function(
        0,
        0,
        6,
        vec![
            Instruction::String {
                dst: r(0),
                value: "old".to_owned(),
            },
            Instruction::Array {
                dst: r(1),
                items: vec![r(0)],
            },
            Instruction::Copy {
                dst: r(2),
                src: r(1),
            },
            Instruction::String {
                dst: r(3),
                value: "new".to_owned(),
            },
            intrinsic(r(4), "extern:Array.push", vec![r(1), r(3)]),
            Instruction::Array {
                dst: r(5),
                items: vec![r(2), r(4)],
            },
            Instruction::Return { src: r(5) },
        ],
    )]);
    shadow::enable();
    let result = returned(execute(&program, ExecutionLimits::default(), None));
    let original = result.value.array_child(0);
    let pushed = result.value.array_child(1);
    assert_eq!(original.array_view().0, 1);
    assert_eq!(pushed.array_view().0, 2);
    assert_eq!(original.array_child(0).string_view().3, b"old\0");
    assert_eq!(pushed.array_child(0).string_view().3, b"old\0");
    assert_eq!(pushed.array_child(1).string_view().3, b"new\0");
    drop((original, pushed, result));
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0);
    assert!(events.iter().all(|event| !matches!(
        event.kind,
        shadow::EventKind::DoubleRelease | shadow::EventKind::ForeignPointer
    )));
}

#[test]
fn generated_byte_array_push_reuses_transferred_capacity() {
    let _guard = lock();
    let mut code = vec![
        Instruction::Array {
            dst: r(0),
            items: Vec::new(),
        },
        intrinsic(r(0), "extern:ByteArray.mk", vec![r(0)]),
    ];
    for value in 0..2048 {
        code.push(Instruction::Nat {
            dst: r(1),
            value: value % 256,
        });
        code.push(intrinsic(r(0), "extern:ByteArray.push", vec![r(0), r(1)]));
    }
    code.push(Instruction::Return { src: r(0) });
    let program = validated(vec![function(0, 0, 2, code)]);
    let bytes = encode_canonical(&program, CodecLimits::default()).expect("encode byte pushes");
    let program = decode_canonical(&bytes, CodecLimits::default()).expect("decode byte pushes");

    shadow::enable();
    let result = returned(execute(&program, ExecutionLimits::default(), None));
    let (element_size, size, capacity, bytes) = result.value.try_borrow_sarray_view().unwrap();
    assert_eq!((element_size, size, capacity), (1, 2048, 4094));
    for (index, &byte) in bytes.iter().enumerate() {
        assert_eq!(usize::from(byte), index % 256);
    }
    drop(result);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0);
    let allocations = events
        .iter()
        .filter(|event| {
            event.kind == shadow::EventKind::Alloc && event.category == Some(abi::TAG_SCALAR_ARRAY)
        })
        .count();
    assert!(
        allocations <= 16,
        "ByteArray.push copied each prefix: {allocations}"
    );
    assert!(events.iter().all(|event| !matches!(
        event.kind,
        shadow::EventKind::DoubleRelease | shadow::EventKind::ForeignPointer
    )));
}

#[test]
fn generated_byte_array_push_preserves_shared_aliases_and_scalar_operands() {
    let _guard = lock();
    let program = validated(vec![function(
        0,
        0,
        5,
        vec![
            Instruction::Nat {
                dst: r(0),
                value: 65,
            },
            Instruction::Array {
                dst: r(1),
                items: vec![r(0)],
            },
            intrinsic(r(1), "extern:ByteArray.mk", vec![r(1)]),
            Instruction::Nat {
                dst: r(0),
                value: 66,
            },
            intrinsic(r(1), "extern:ByteArray.push", vec![r(1), r(0)]),
            Instruction::Copy {
                dst: r(2),
                src: r(1),
            },
            Instruction::Nat {
                dst: r(0),
                value: 255,
            },
            intrinsic(r(3), "extern:ByteArray.push", vec![r(1), r(0)]),
            Instruction::Array {
                dst: r(4),
                items: vec![r(2), r(3), r(0)],
            },
            Instruction::Return { src: r(4) },
        ],
    )]);
    shadow::enable();
    let result = returned(execute(&program, ExecutionLimits::default(), None));
    let original = result.value.array_child(0);
    let pushed = result.value.array_child(1);
    assert_eq!(
        original.try_borrow_sarray_view().unwrap(),
        (1, 2, 4, b"AB".as_slice())
    );
    assert_eq!(
        pushed.try_borrow_sarray_view().unwrap(),
        (1, 3, 4, b"AB\xff".as_slice())
    );
    assert_eq!(result.value.array_child(2).unbox(), 255);
    drop((original, pushed, result));
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0);
    assert!(events.iter().all(|event| !matches!(
        event.kind,
        shadow::EventKind::DoubleRelease | shadow::EventKind::ForeignPointer
    )));
}

#[test]
fn generated_byte_array_push_refuses_wrong_categories_and_wide_bytes() {
    let _guard = lock();
    let program = |byte_array, value| {
        let mut code = vec![Instruction::Array {
            dst: r(0),
            items: Vec::new(),
        }];
        if byte_array {
            code.push(intrinsic(r(0), "extern:ByteArray.mk", vec![r(0)]));
        }
        code.extend([
            Instruction::Nat { dst: r(1), value },
            intrinsic(r(2), "extern:ByteArray.push", vec![r(0), r(1)]),
            Instruction::Return { src: r(2) },
        ]);
        validated(vec![function(0, 0, 3, code)])
    };
    shadow::enable();
    assert!(matches!(
        execute(&program(false, 7), ExecutionLimits::default(), None),
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::TypeMismatch {
                operation: "ByteArray.push",
                argument: 0,
                expected: "ByteArray",
                actual: ValueKind::Array,
            },
            ..
        })
    ));
    assert!(matches!(
        execute(&program(true, 256), ExecutionLimits::default(), None),
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::NatOverflow {
                operation: "ByteArray.push"
            },
            ..
        })
    ));
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0);
    assert!(events.iter().all(|event| !matches!(
        event.kind,
        shadow::EventKind::DoubleRelease | shadow::EventKind::ForeignPointer
    )));
}

#[test]
fn generated_byte_array_reads_replay_and_recover_from_resource_stops() {
    let _guard = lock();
    let text = "aλ😀\0z".repeat(257);
    let expected = text.bytes().map(u64::from).sum::<u64>() + text.len() as u64;
    let mut code = vec![
        Instruction::String {
            dst: r(0),
            value: text.clone(),
        },
        intrinsic(r(0), "extern:String.toByteArray", vec![r(0)]),
        Instruction::Nat {
            dst: r(1),
            value: 0,
        },
    ];
    for index in 0..text.len() {
        code.push(Instruction::Nat {
            dst: r(2),
            value: index as u64,
        });
        let row = match index % 3 {
            0 => "extern:ByteArray.get",
            1 => "extern:ByteArray.get!",
            _ => "extern:ByteArray.uget",
        };
        code.push(intrinsic(r(3), row, vec![r(0), r(2)]));
        code.push(intrinsic(r(1), "extern:Nat.add", vec![r(1), r(3)]));
    }
    code.extend([
        intrinsic(r(2), "extern:ByteArray.size", vec![r(0)]),
        intrinsic(r(1), "extern:Nat.add", vec![r(1), r(2)]),
        Instruction::Return { src: r(1) },
    ]);
    let expected_steps = code.len() as u64;
    let program = validated(vec![function(0, 0, 4, code)]);
    let bytes = encode_canonical(&program, CodecLimits::default()).expect("encode byte reads");
    let program = decode_canonical(&bytes, CodecLimits::default()).expect("decode byte reads");

    shadow::enable();
    let first = returned(execute(&program, ExecutionLimits::default(), None));
    assert_eq!(nat_limbs(&first.value), vec![expected]);
    assert_eq!(first.usage.steps, expected_steps);
    let expected_usage = first.usage;
    drop(first);
    let stopped = execute(
        &program,
        ExecutionLimits {
            max_steps: 10,
            ..ExecutionLimits::default()
        },
        None,
    );
    match stopped {
        Outcome::Inconclusive(inconclusive) => match inconclusive.cause {
            InconclusiveCause::ResourceExhausted { usage } => {
                assert_eq!(usage.reason, ResourceReason::ExecutionSteps);
                assert_eq!(usage.allowed, 10);
                assert_eq!(usage.observed, 11);
            }
            other => panic!("expected byte-read step exhaustion, got {other:?}"),
        },
        other => panic!("expected byte-read Inconclusive, got {other:?}"),
    }
    let retry = returned(execute(&program, ExecutionLimits::default(), None));
    assert_eq!(nat_limbs(&retry.value), vec![expected]);
    assert_eq!(retry.usage, expected_usage);
    drop(retry);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0);
    assert!(events.iter().all(|event| !matches!(
        event.kind,
        shadow::EventKind::DoubleRelease | shadow::EventKind::ForeignPointer
    )));
}

#[test]
fn generated_string_bootstrap_aliases_and_comparisons_execute_with_utf8_positions() {
    let _guard = lock();
    let program = validated(vec![function(
        0,
        0,
        17,
        vec![
            Instruction::String {
                dst: r(0),
                value: "ab".to_string(),
            },
            Instruction::String {
                dst: r(1),
                value: "β".to_string(),
            },
            intrinsic(r(2), "extern:String.Internal.append", vec![r(0), r(1)]),
            intrinsic(r(3), "extern:String.Internal.length", vec![r(2)]),
            Instruction::Nat {
                dst: r(4),
                value: 4,
            },
            intrinsic(r(5), "extern:String.Internal.atEnd", vec![r(2), r(4)]),
            Instruction::Nat {
                dst: r(6),
                value: 3,
            },
            intrinsic(r(7), "extern:String.atEnd", vec![r(2), r(6)]),
            Instruction::Nat {
                dst: r(8),
                value: 1,
            },
            Instruction::Nat {
                dst: r(9),
                value: 64,
            },
            intrinsic(r(10), "extern:Nat.shiftLeft", vec![r(8), r(9)]),
            intrinsic(r(11), "extern:String.Pos.Raw.atEnd", vec![r(2), r(10)]),
            Instruction::String {
                dst: r(12),
                value: "ab".to_string(),
            },
            intrinsic(r(13), "extern:String.compare", vec![r(12), r(1)]),
            intrinsic(r(14), "extern:String.decidableLT", vec![r(12), r(1)]),
            intrinsic(r(15), "extern:String.compare", vec![r(1), r(12)]),
            Instruction::Array {
                dst: r(16),
                items: vec![r(2), r(3), r(5), r(7), r(11), r(13), r(14), r(15)],
            },
            Instruction::Return { src: r(16) },
        ],
    )]);
    let bytes = encode_canonical(&program, CodecLimits::default()).expect("encode string aliases");
    let decoded = decode_canonical(&bytes, CodecLimits::default()).expect("decode string aliases");

    shadow::enable();
    let completed = returned(execute(&decoded, ExecutionLimits::default(), None));
    assert_eq!(completed.usage.steps, 18);
    assert_eq!(completed.usage.system_polls, 18);
    assert_eq!(string_contents(&completed.value.array_child(0)), "abβ");
    assert_eq!(completed.value.array_child(1).unbox(), 3);
    assert_eq!(completed.value.array_child(2).unbox(), 1);
    assert_eq!(completed.value.array_child(3).unbox(), 0);
    assert_eq!(completed.value.array_child(4).unbox(), 1);
    assert_eq!(completed.value.array_child(5).unbox(), 0);
    assert_eq!(completed.value.array_child(6).unbox(), 1);
    assert_eq!(completed.value.array_child(7).unbox(), 2);
    drop(completed);

    let wrong_position = validated(vec![function(
        0,
        0,
        3,
        vec![
            Instruction::String {
                dst: r(0),
                value: "x".to_string(),
            },
            Instruction::String {
                dst: r(1),
                value: "not a position".to_string(),
            },
            intrinsic(r(2), "extern:String.atEnd", vec![r(0), r(1)]),
            Instruction::Return { src: r(2) },
        ],
    )]);
    assert!(matches!(
        execute(&wrong_position, ExecutionLimits::default(), None),
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::TypeMismatch {
                operation: "String.atEnd",
                argument: 1,
                expected: "Nat",
                actual: ValueKind::String,
            },
            ..
        })
    ));

    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "string alias paths retain no ABI value");
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "string alias paths preserve the Marrow ownership graph"
    );
}

#[test]
fn command_execution_context_captures_options_for_cached_and_uncached_runs() {
    fn assert_heartbeat_stop(outcome: Outcome<VmExit>) {
        assert_eq!(outcome.authority(), Authority::NonAuthoritative);
        let Outcome::Inconclusive(inconclusive) = outcome else {
            panic!("expected heartbeat exhaustion");
        };
        assert!(
            inconclusive
                .progress
                .as_deref()
                .is_some_and(|progress| progress.text().contains("Options.Module"))
        );
        assert!(matches!(
            inconclusive.cause,
            InconclusiveCause::ResourceExhausted { usage }
                if usage.allowed == 1_000
                    && usage.observed == 1_001
                    && usage.reason
                        == ResourceReason::Heartbeats {
                            consumed: 1_001,
                            limit: 1_000,
                        }
        ));
    }

    let _guard = lock();
    let max_heartbeats = Name::from_components(["maxHeartbeats"]);
    let empty = Options::new();
    assert_eq!(
        CommandExecutionContext::from_options(&empty)
            .heartbeat_limit()
            .max_option_units(),
        MAX_HEARTBEATS_DEFAULT
    );

    let mut wrong_type = Options::new();
    wrong_type.insert(
        max_heartbeats.clone(),
        DataValue::OfString("not-a-Nat".to_string()),
    );
    assert_eq!(
        CommandExecutionContext::from_options(&wrong_type)
            .heartbeat_limit()
            .max_option_units(),
        MAX_HEARTBEATS_DEFAULT,
        "Options.getNat defaults on type mismatch"
    );

    let duplicate = Options::from_entries(vec![
        (max_heartbeats.clone(), DataValue::OfNat(1)),
        (max_heartbeats.clone(), DataValue::OfNat(2)),
    ]);
    let context = CommandExecutionContext::from_options(&duplicate);
    assert_eq!(context.heartbeat_limit().max_option_units(), 1);
    assert_eq!(context.heartbeat_limit().effective_limit(), Some(1_000));

    let program = validated(vec![function(
        0,
        0,
        3,
        vec![
            Instruction::Nat {
                dst: r(0),
                value: 1_001,
            },
            intrinsic(r(1), "extern:IO.setNumHeartbeats", vec![r(0)]),
            Instruction::CheckSystem {
                module_name: "Options.Module".to_string(),
            },
            Instruction::Nat {
                dst: r(2),
                value: 7,
            },
            Instruction::Return { src: r(2) },
        ],
    )]);
    heartbeat::set_allocation_heartbeats(0);
    assert_heartbeat_stop(execute_with_context(
        &program,
        ExecutionLimits::default(),
        context,
        None,
    ));

    heartbeat::set_allocation_heartbeats(0);
    let mut caches = InlineCaches::try_new(8).expect("bounded cache");
    assert_heartbeat_stop(execute_cached_with_context(
        &program,
        ExecutionLimits::default(),
        context,
        None,
        cache_context(71, 72, Mode::Sound),
        &mut caches,
    ));

    let mut unlimited_options = Options::new();
    unlimited_options.insert(max_heartbeats, DataValue::OfNat(0));
    let unlimited = CommandExecutionContext::from_options(&unlimited_options);
    assert_eq!(unlimited.heartbeat_limit().effective_limit(), None);
    heartbeat::set_allocation_heartbeats(0);
    let completed = returned(execute_with_context(
        &program,
        ExecutionLimits::default(),
        unlimited,
        None,
    ));
    assert_eq!(completed.value.unbox(), 7);
    drop(completed);
    heartbeat::set_allocation_heartbeats(0);
}

#[test]
fn check_system_observes_the_command_heartbeat_delta_at_its_explicit_opcode() {
    let _guard = lock();
    let program = |new_count: u64, module_name: &str| {
        validated(vec![function(
            0,
            0,
            3,
            vec![
                Instruction::Nat {
                    dst: r(0),
                    value: new_count,
                },
                intrinsic(r(1), "extern:IO.setNumHeartbeats", vec![r(0)]),
                Instruction::CheckSystem {
                    module_name: module_name.to_string(),
                },
                Instruction::Nat {
                    dst: r(2),
                    value: 7,
                },
                Instruction::Return { src: r(2) },
            ],
        )])
    };
    let one_option_unit = HeartbeatLimit::from_option_units(1);
    assert_eq!(one_option_unit.max_option_units(), 1);
    assert_eq!(one_option_unit.effective_limit(), Some(1_000));
    assert_eq!(HeartbeatLimit::UNLIMITED.effective_limit(), None);
    assert_eq!(
        HeartbeatLimit::from_option_units(u64::MAX).effective_limit(),
        None,
        "an option multiplication overflow cannot become a wrapped small limit"
    );

    heartbeat::set_allocation_heartbeats(700);
    let exact = program(1_700, "Lake.Build");
    let bytes = encode_canonical(&exact, CodecLimits::default()).expect("encode checkSystem");
    let decoded =
        decode_canonical(&bytes, CodecLimits::default()).expect("decode checkSystem artifact");
    assert!(matches!(
        &decoded.function(fid(0)).expect("entry").code[2],
        Instruction::CheckSystem { module_name } if module_name == "Lake.Build"
    ));
    let completed = returned(execute_with_heartbeat_limit(
        &decoded,
        ExecutionLimits::default(),
        one_option_unit,
        None,
    ));
    assert_eq!(completed.value.unbox(), 7);
    assert_eq!(completed.usage.steps, 5);
    assert_eq!(completed.usage.system_polls, 5);
    drop(completed);

    heartbeat::set_allocation_heartbeats(700);
    let mut caches = InlineCaches::try_new(8).expect("bounded cache");
    let cached = returned(execute_cached_with_heartbeat_limit(
        &decoded,
        ExecutionLimits::default(),
        one_option_unit,
        None,
        cache_context(41, 42, Mode::Sound),
        &mut caches,
    ));
    assert_eq!(cached.value.unbox(), 7);
    drop(cached);

    heartbeat::set_allocation_heartbeats(700);
    let exceeded = program(1_701, "Lake.Build");
    let stopped =
        execute_with_heartbeat_limit(&exceeded, ExecutionLimits::default(), one_option_unit, None);
    assert_eq!(stopped.authority(), Authority::NonAuthoritative);
    let Outcome::Inconclusive(inconclusive) = stopped else {
        panic!("expected heartbeat exhaustion");
    };
    assert!(
        inconclusive
            .progress
            .as_deref()
            .is_some_and(|progress| progress.text().contains("Lake.Build")),
        "the explicit module name survives into bounded stop context"
    );
    match inconclusive.cause {
        InconclusiveCause::ResourceExhausted { usage } => {
            assert!(usage.is_genuine_exhaustion());
            assert_eq!(usage.allowed, 1_000);
            assert_eq!(usage.observed, 1_001);
            assert_eq!(
                usage.reason,
                ResourceReason::Heartbeats {
                    consumed: 1_001,
                    limit: 1_000,
                }
            );
        }
        other => panic!("expected heartbeat exhaustion, got {other:?}"),
    }

    heartbeat::set_allocation_heartbeats(1_700);
    let rolled_back = returned(execute_with_heartbeat_limit(
        &program(699, "Rollback.Module"),
        ExecutionLimits::default(),
        one_option_unit,
        None,
    ));
    assert_eq!(rolled_back.value.unbox(), 7);
    drop(rolled_back);

    heartbeat::set_allocation_heartbeats(0);
    let unlimited = returned(execute_with_heartbeat_limit(
        &program(1_000_001, "Unlimited.Module"),
        ExecutionLimits::default(),
        HeartbeatLimit::UNLIMITED,
        None,
    ));
    assert_eq!(unlimited.value.unbox(), 7);
    drop(unlimited);

    heartbeat::set_allocation_heartbeats(0);
    let cancellation_polls = Cell::new(0u64);
    let cancelled = || {
        let observed = cancellation_polls.get() + 1;
        cancellation_polls.set(observed);
        observed == 3
    };
    let cancelled_at_check = execute_with_heartbeat_limit(
        &program(1_001, "Cancelled.Module"),
        ExecutionLimits {
            max_steps: 2,
            max_stack_depth: 4,
            ..ExecutionLimits::default()
        },
        one_option_unit,
        Some(&cancelled),
    );
    assert!(matches!(
        cancelled_at_check,
        Outcome::Inconclusive(ref inconclusive)
            if matches!(
                &inconclusive.cause,
                InconclusiveCause::Cancelled { at }
                    if at.text().contains("Cancelled.Module")
            )
    ));
    assert_eq!(
        cancellation_polls.get(),
        3,
        "checkSystem cancellation wins before heartbeat and step exhaustion"
    );

    heartbeat::set_allocation_heartbeats(0);
}

#[test]
fn control_flow_copy_move_drop_and_constructor_ownership_are_executable() {
    let _guard = lock();
    let program = validated(vec![function(
        0,
        0,
        5,
        vec![
            Instruction::Nat {
                dst: r(0),
                value: 0,
            },
            Instruction::JumpIfZero {
                cond: r(0),
                zero: pc(2),
                nonzero: pc(4),
            },
            Instruction::Nat {
                dst: r(1),
                value: 7,
            },
            Instruction::Jump { target: pc(5) },
            Instruction::Nat {
                dst: r(1),
                value: 9,
            },
            Instruction::Copy {
                dst: r(2),
                src: r(1),
            },
            Instruction::Ctor {
                dst: r(3),
                tag: 3,
                fields: vec![r(2)],
                scalar_bytes: Vec::new(),
            },
            Instruction::Move {
                dst: r(4),
                src: r(3),
            },
            Instruction::Drop { src: r(2) },
            Instruction::Return { src: r(4) },
        ],
    )]);

    let completed = returned(execute(&program, ExecutionLimits::default(), None));
    assert_eq!(value_kind(&completed.value), ValueKind::Ctor(3));
    assert_eq!(completed.value.ctor_child(0).unbox(), 7);
}

#[test]
fn dynamic_constructor_projection_retains_heap_children_through_parent_release_and_replay() {
    let _guard = lock();
    for tag in [0, 7, abi::TAG_MAX_CTOR_TAG] {
        for same_register in [false, true] {
            let destination = if same_register { r(2) } else { r(3) };
            let source = validated(vec![function_with_callable_result(
                0,
                Vec::new(),
                CallableResultOwnership::Erased,
                4,
                vec![
                    Instruction::String {
                        dst: r(0),
                        value: "retained λ 🦀".to_string(),
                    },
                    Instruction::Nat {
                        dst: r(1),
                        value: 19,
                    },
                    Instruction::Ctor {
                        dst: r(2),
                        tag,
                        fields: vec![r(1), r(0)],
                        scalar_bytes: vec![0xA5, 0x5A],
                    },
                    Instruction::CtorFieldDynamic {
                        dst: destination,
                        src: r(2),
                        field: 1,
                    },
                    Instruction::Return { src: destination },
                ],
            )]);
            let owned = insert_ownership(&source, OwnershipLimits::default())
                .expect("projection retains its child independently of the parent");
            let bytes = encode_canonical(owned.program(), CodecLimits::default())
                .expect("encode dynamic projection");
            let replay = decode_canonical(&bytes, CodecLimits::default())
                .expect("replay dynamic projection");
            for program in [&source, owned.program(), &replay] {
                shadow::enable();
                let completed = returned(execute(program, ExecutionLimits::default(), None));
                assert_eq!(string_contents(&completed.value), "retained λ 🦀");
                drop(completed);
                let (events, live) = shadow::disable_and_drain();
                assert_eq!(
                    live, 0,
                    "projection must release the parent and child exactly once"
                );
                assert!(events.iter().all(|event| {
                    event.kind != shadow::EventKind::DoubleRelease
                        && event.kind != shadow::EventKind::ForeignPointer
                }));
            }
        }
    }
}

#[test]
fn dynamic_constructor_projection_preserves_scalar_children() {
    let _guard = lock();
    let source = validated(vec![function_with_callable_result(
        0,
        Vec::new(),
        CallableResultOwnership::Erased,
        3,
        vec![
            Instruction::Nat {
                dst: r(0),
                value: 42,
            },
            Instruction::Ctor {
                dst: r(1),
                tag: 3,
                fields: vec![r(0)],
                scalar_bytes: Vec::new(),
            },
            Instruction::CtorFieldDynamic {
                dst: r(2),
                src: r(1),
                field: 0,
            },
            Instruction::Drop { src: r(1) },
            Instruction::Return { src: r(2) },
        ],
    )]);
    let completed = returned(execute(&source, ExecutionLimits::default(), None));
    assert_eq!(value_kind(&completed.value), ValueKind::Scalar);
    assert_eq!(completed.value.unbox(), 42);
}

#[test]
fn dynamic_constructor_projection_refuses_nonconstructors_and_actual_field_overflow() {
    let _guard = lock();
    let cases = [
        (
            vec![Instruction::Nat {
                dst: r(0),
                value: 7,
            }],
            0,
            VmRefusal::TypeMismatch {
                operation: "constructor object projection",
                argument: 0,
                expected: "constructor",
                actual: ValueKind::Scalar,
            },
        ),
        (
            vec![Instruction::String {
                dst: r(0),
                value: "not a constructor".to_string(),
            }],
            0,
            VmRefusal::TypeMismatch {
                operation: "constructor object projection",
                argument: 0,
                expected: "constructor",
                actual: ValueKind::String,
            },
        ),
        (
            vec![Instruction::Ctor {
                dst: r(0),
                tag: 4,
                fields: Vec::new(),
                scalar_bytes: vec![0; 16],
            }],
            0,
            VmRefusal::ConstructorProjectionIndex {
                field: 0,
                actual_fields: 0,
            },
        ),
        (
            vec![
                Instruction::String {
                    dst: r(0),
                    value: "only object field".to_string(),
                },
                Instruction::Ctor {
                    dst: r(0),
                    tag: 8,
                    fields: vec![r(0)],
                    scalar_bytes: vec![0; 16],
                },
            ],
            1,
            VmRefusal::ConstructorProjectionIndex {
                field: 1,
                actual_fields: 1,
            },
        ),
    ];
    for (mut code, field, expected) in cases {
        code.push(Instruction::CtorFieldDynamic {
            dst: r(1),
            src: r(0),
            field,
        });
        code.push(Instruction::Return { src: r(1) });
        let program = validated(vec![function_with_callable_result(
            0,
            Vec::new(),
            CallableResultOwnership::Erased,
            2,
            code,
        )]);
        shadow::enable();
        assert!(matches!(
            execute(&program, ExecutionLimits::default(), None),
            Outcome::Complete(VmExit::Refused { refusal, .. }) if refusal == expected
        ));
        let (events, live) = shadow::disable_and_drain();
        assert_eq!(live, 0, "projection refusal releases every object");
        assert!(events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }));
    }
}

#[test]
fn constructor_projection_refuses_scalar_wrong_tag_and_wrong_shape_before_reading() {
    let scalar = validated(vec![function(
        0,
        0,
        2,
        vec![
            Instruction::Nat {
                dst: r(0),
                value: 7,
            },
            Instruction::CtorField {
                dst: r(1),
                src: r(0),
                expected_tag: 1,
                expected_fields: 1,
                field: 0,
            },
            Instruction::Return { src: r(1) },
        ],
    )]);
    let wrong_tag = validated(vec![function(
        0,
        0,
        3,
        vec![
            Instruction::Nat {
                dst: r(0),
                value: 7,
            },
            Instruction::Ctor {
                dst: r(1),
                tag: 2,
                fields: vec![r(0)],
                scalar_bytes: Vec::new(),
            },
            Instruction::CtorField {
                dst: r(2),
                src: r(1),
                expected_tag: 1,
                expected_fields: 1,
                field: 0,
            },
            Instruction::Return { src: r(2) },
        ],
    )]);
    let wrong_shape = validated(vec![function(
        0,
        0,
        4,
        vec![
            Instruction::Nat {
                dst: r(0),
                value: 7,
            },
            Instruction::Nat {
                dst: r(1),
                value: 8,
            },
            Instruction::Ctor {
                dst: r(2),
                tag: 1,
                fields: vec![r(0), r(1)],
                scalar_bytes: Vec::new(),
            },
            Instruction::CtorField {
                dst: r(3),
                src: r(2),
                expected_tag: 1,
                expected_fields: 1,
                field: 0,
            },
            Instruction::Return { src: r(3) },
        ],
    )]);
    let cases = [
        (
            scalar,
            VmRefusal::ConstructorProjectionTag {
                expected: 1,
                actual: ValueKind::Scalar,
            },
        ),
        (
            wrong_tag,
            VmRefusal::ConstructorProjectionTag {
                expected: 1,
                actual: ValueKind::Ctor(2),
            },
        ),
        (
            wrong_shape,
            VmRefusal::ConstructorProjectionShape {
                expected_fields: 1,
                actual_fields: 2,
            },
        ),
    ];

    let _guard = lock();
    for (program, expected) in cases {
        shadow::enable();
        let refusal = match execute(&program, ExecutionLimits::default(), None) {
            Outcome::Complete(VmExit::Refused { refusal, .. }) => Some(refusal),
            _ => None,
        };
        assert_eq!(refusal, Some(expected));
        let (events, live) = shadow::disable_and_drain();
        assert_eq!(live, 0, "projection refusal releases every ABI object");
        assert!(
            events.iter().all(|event| {
                event.kind != shadow::EventKind::DoubleRelease
                    && event.kind != shadow::EventKind::ForeignPointer
            }),
            "projection refusal preserves Marrow ownership"
        );
    }
}

#[test]
fn generated_array_ownership_transfers_exactly_and_refuses_drift_before_execution() {
    let _guard = lock();
    let source = validated(vec![function(
        0,
        0,
        5,
        vec![
            Instruction::String {
                dst: r(0),
                value: "first".to_string(),
            },
            Instruction::Array {
                dst: r(1),
                items: vec![r(0)],
            },
            Instruction::String {
                dst: r(2),
                value: "second".to_string(),
            },
            intrinsic(r(3), "extern:Array.push", vec![r(1), r(2)]),
            intrinsic(r(4), "extern:Array.size", vec![r(3)]),
            Instruction::Return { src: r(3) },
        ],
    )]);
    let limits = OwnershipLimits::default();
    let owned = insert_ownership(&source, limits)
        .expect("generated owned arguments transfer into the call");
    assert_eq!(
        owned.witness().canonical_text(),
        concat!(
            "flbc-ownership/18\n",
            "function f0 mode=inserted-linear result=owned source=6 emitted=8 drops=2 moves=0 redefs=0 edges=0 extern_consumes=2 call_consumes=0 closure_consumes=0 apply_consumes=0 borrowed_results=0 raw_results=2 owned_callable_results=0 scalar_callable_results=0\n",
        )
    );
    assert!(
        !owned.program().functions()[0]
            .code
            .iter()
            .any(|instruction| {
                matches!(
                    instruction,
                    Instruction::Drop { src } if *src == r(1) || *src == r(2)
                )
            }),
        "the ownership pass never drops either transferred Array.push argument"
    );

    let bytes = encode_canonical(owned.program(), CodecLimits::default())
        .expect("ownership-bound Array.push artifact");
    let decoded = decode_canonical(&bytes, CodecLimits::default())
        .expect("independent codec retains argument ownership");
    let rebound = validate_ownership_candidate(&source, decoded, owned.witness().clone(), limits)
        .expect("decoded ownership candidate remains bound to its source");

    shadow::enable();
    let completed = returned(execute(rebound.program(), ExecutionLimits::default(), None));
    // The pinned push export grows a full one-element array to capacity four;
    // the VM must preserve that spare capacity for subsequent owned appends.
    assert_eq!(completed.value.array_view(), (2, 4));
    assert_eq!(string_contents(&completed.value.array_child(0)), "first");
    assert_eq!(string_contents(&completed.value.array_child(1)), "second");
    drop(completed);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "owned intrinsic execution drains every Marrow object"
    );
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "owned argument transfer stays inside one Marrow ownership domain"
    );

    let drift = validated(vec![function(
        0,
        0,
        4,
        vec![
            Instruction::String {
                dst: r(0),
                value: "first".to_string(),
            },
            Instruction::Array {
                dst: r(1),
                items: vec![r(0)],
            },
            Instruction::String {
                dst: r(2),
                value: "second".to_string(),
            },
            Instruction::Intrinsic {
                dst: r(3),
                row: "extern:Array.push".to_string(),
                args: vec![r(1), r(2)],
                argument_ownership: vec![ArgumentOwnership::Borrowed, ArgumentOwnership::Owned],
                result_ownership: contract_result_ownership("extern:Array.push"),
            },
            Instruction::Return { src: r(3) },
        ],
    )]);

    shadow::enable();
    assert!(matches!(
        execute(&drift, ExecutionLimits::default(), None),
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::IntrinsicOwnershipMismatch {
                ref row,
                argument: 0,
                expected: ArgumentOwnership::Owned,
                actual: ArgumentOwnership::Borrowed,
            },
            ..
        }) if row == "extern:Array.push"
    ));
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "ownership mismatch is refused before any operand escapes its frame"
    );
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "ownership mismatch tears down the untouched Marrow graph exactly once"
    );
}

#[test]
fn generated_intrinsic_results_promote_borrowed_bind_raw_and_refuse_drift() {
    let _guard = lock();
    let source = validated(vec![function(
        0,
        0,
        5,
        vec![
            Instruction::String {
                dst: r(0),
                value: "borrowed-child".to_string(),
            },
            Instruction::Array {
                dst: r(1),
                items: vec![r(0)],
            },
            Instruction::Nat {
                dst: r(2),
                value: 0,
            },
            intrinsic(r(3), "extern:Array.ugetBorrowed", vec![r(1), r(2)]),
            intrinsic(r(4), "extern:Array.size", vec![r(1)]),
            Instruction::Return { src: r(3) },
        ],
    )]);
    let limits = OwnershipLimits::default();
    let owned = insert_ownership(&source, limits)
        .expect("borrowed result and raw scalar share one checked ownership graph");
    let witness = &owned.witness().functions()[0];
    assert_eq!(witness.borrowed_intrinsic_results, 1);
    assert_eq!(witness.raw_intrinsic_results, 1);
    assert!(
        owned.witness().canonical_text().contains(
            "borrowed_results=1 raw_results=1 owned_callable_results=0 scalar_callable_results=0\n"
        ),
        "the canonical witness binds both generated result classes"
    );

    let mut borrowed_rows = owned.witness().functions().to_vec();
    borrowed_rows[0].borrowed_intrinsic_results = 0;
    let forged_borrowed = OwnershipWitness::new(owned.witness().schema_version(), borrowed_rows);
    assert!(matches!(
        validate_ownership_candidate(&source, owned.program().clone(), forged_borrowed, limits,),
        Err(OwnershipError::WitnessCount {
            count: OwnershipWitnessCount::BorrowedIntrinsicResults,
            expected: 1,
            actual: 0,
            ..
        })
    ));
    let mut raw_rows = owned.witness().functions().to_vec();
    raw_rows[0].raw_intrinsic_results = 0;
    let forged_raw = OwnershipWitness::new(owned.witness().schema_version(), raw_rows);
    assert!(matches!(
        validate_ownership_candidate(&source, owned.program().clone(), forged_raw, limits),
        Err(OwnershipError::WitnessCount {
            count: OwnershipWitnessCount::RawIntrinsicResults,
            expected: 1,
            actual: 0,
            ..
        })
    ));

    let bytes = encode_canonical(owned.program(), CodecLimits::default())
        .expect("result-ownership-bound artifact");
    let decoded = decode_canonical(&bytes, CodecLimits::default())
        .expect("independent codec retains result ownership");
    let rebound = validate_ownership_candidate(&source, decoded, owned.witness().clone(), limits)
        .expect("decoded result ownership rebinds to its FIR-independent source");

    shadow::enable();
    let completed = returned(execute(rebound.program(), ExecutionLimits::default(), None));
    assert_eq!(string_contents(&completed.value), "borrowed-child");
    drop(completed);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "one borrowed-result promotion survives source teardown and releases exactly once"
    );
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "the source Array remains reusable through Array.size before its child escapes"
    );

    let drift = validated(vec![function(
        0,
        0,
        4,
        vec![
            Instruction::String {
                dst: r(0),
                value: "first".to_string(),
            },
            Instruction::Array {
                dst: r(1),
                items: vec![r(0)],
            },
            Instruction::String {
                dst: r(2),
                value: "second".to_string(),
            },
            Instruction::Intrinsic {
                dst: r(3),
                row: "extern:Array.push".to_string(),
                args: vec![r(1), r(2)],
                argument_ownership: contract_argument_ownership("extern:Array.push", 2),
                result_ownership: ResultOwnership::Owned,
            },
            Instruction::Return { src: r(3) },
        ],
    )]);
    shadow::enable();
    assert!(matches!(
        execute(&drift, ExecutionLimits::default(), None),
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::IntrinsicResultOwnershipMismatch {
                ref row,
                expected: ResultOwnership::RawObject,
                actual: ResultOwnership::Owned,
            },
            ..
        }) if row == "extern:Array.push"
    ));
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "result mismatch is refused before either owned argument transfers"
    );
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "result drift tears down the untouched frame without Marrow faults"
    );
}

#[test]
fn an_mpz_array_index_is_out_of_bounds_not_a_type_mismatch() {
    let _guard = lock();
    // `1 << 64` is a well-typed Nat that no longer fits a scalar. Indexing
    // with it must be a bounds refusal — treating the mpz as "not a Nat"
    // would make `arr[2^64]` a type error, and taking only the low limb
    // would silently access index 0.
    let program = validated(vec![function(
        0,
        0,
        5,
        vec![
            Instruction::String {
                dst: r(0),
                value: "only".to_string(),
            },
            Instruction::Array {
                dst: r(1),
                items: vec![r(0)],
            },
            Instruction::Nat {
                dst: r(2),
                value: 1,
            },
            Instruction::Nat {
                dst: r(3),
                value: 64,
            },
            intrinsic(r(4), "extern:Nat.shiftLeft", vec![r(2), r(3)]),
            intrinsic(r(2), "extern:Array.getInternal", vec![r(1), r(4)]),
            Instruction::Return { src: r(2) },
        ],
    )]);
    shadow::enable();
    assert!(matches!(
        execute(&program, ExecutionLimits::default(), None),
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::ArrayIndexOutOfBounds {
                index: usize::MAX,
                size: 1,
            },
            ..
        })
    ));
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "an mpz index refusal retains no array or mpz");
    assert!(events.iter().all(|event| {
        event.kind != shadow::EventKind::DoubleRelease
            && event.kind != shadow::EventKind::ForeignPointer
    }));
}

#[test]
fn jump_if_zero_on_an_mpz_nat_takes_the_nonzero_arm() {
    let _guard = lock();
    // FIR BranchZero types the condition as Nat | Bool. After wide Nats,
    // `1 << 64` is a well-typed nonzero Nat. Treating it as "not a scalar"
    // would make the branch a type error instead of the nonzero arm.
    let wide = validated(vec![function(
        0,
        0,
        3,
        vec![
            Instruction::Nat {
                dst: r(0),
                value: 1,
            },
            Instruction::Nat {
                dst: r(1),
                value: 64,
            },
            intrinsic(r(2), "extern:Nat.shiftLeft", vec![r(0), r(1)]),
            Instruction::JumpIfZero {
                cond: r(2),
                zero: pc(4),
                nonzero: pc(6),
            },
            Instruction::Nat {
                dst: r(0),
                value: 0,
            },
            Instruction::Jump { target: pc(7) },
            Instruction::Nat {
                dst: r(0),
                value: 1,
            },
            Instruction::Return { src: r(0) },
        ],
    )]);
    shadow::enable();
    assert_eq!(
        returned(execute(&wide, ExecutionLimits::default(), None))
            .value
            .unbox(),
        1
    );

    let zero = validated(vec![function(
        0,
        0,
        1,
        vec![
            Instruction::Nat {
                dst: r(0),
                value: 0,
            },
            Instruction::JumpIfZero {
                cond: r(0),
                zero: pc(2),
                nonzero: pc(4),
            },
            Instruction::Nat {
                dst: r(0),
                value: 11,
            },
            Instruction::Jump { target: pc(5) },
            Instruction::Nat {
                dst: r(0),
                value: 99,
            },
            Instruction::Return { src: r(0) },
        ],
    )]);
    assert_eq!(
        returned(execute(&zero, ExecutionLimits::default(), None))
            .value
            .unbox(),
        11
    );

    let not_a_nat = validated(vec![function(
        0,
        0,
        1,
        vec![
            Instruction::String {
                dst: r(0),
                value: "cond".to_string(),
            },
            Instruction::JumpIfZero {
                cond: r(0),
                zero: pc(2),
                nonzero: pc(2),
            },
            Instruction::Return { src: r(0) },
        ],
    )]);
    assert!(matches!(
        execute(&not_a_nat, ExecutionLimits::default(), None),
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::TypeMismatch {
                operation: "jump_if_zero",
                argument: 0,
                expected: "Nat",
                actual: ValueKind::String,
            },
            ..
        })
    ));
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "mpz branch and typed refusal retain no objects");
    assert!(events.iter().all(|event| {
        event.kind != shadow::EventKind::DoubleRelease
            && event.kind != shadow::EventKind::ForeignPointer
    }));
}

#[test]
fn validator_refuses_version_bounds_flow_and_fallthrough_before_execution() {
    let _guard = lock();

    let mut wrong_version = Program::new(
        fid(0),
        vec![function(
            0,
            0,
            1,
            vec![
                Instruction::Nat {
                    dst: r(0),
                    value: 1,
                },
                Instruction::Return { src: r(0) },
            ],
        )],
    );
    wrong_version.schema_version = FLBC_SCHEMA_VERSION + 1;
    assert_eq!(
        validate(wrong_version),
        Err(ValidationError::UnsupportedVersion {
            seen: FLBC_SCHEMA_VERSION + 1
        })
    );

    let out_of_bounds = Program::new(
        fid(0),
        vec![function(
            0,
            0,
            1,
            vec![
                Instruction::Nat {
                    dst: r(1),
                    value: 1,
                },
                Instruction::Return { src: r(0) },
            ],
        )],
    );
    assert!(matches!(
        validate(out_of_bounds),
        Err(ValidationError::RegisterOutOfBounds {
            register,
            register_count: 1,
            ..
        }) if register == r(1)
    ));

    let read_before_write = Program::new(
        fid(0),
        vec![function(
            0,
            0,
            2,
            vec![
                Instruction::Nat {
                    dst: r(0),
                    value: 0,
                },
                Instruction::JumpIfZero {
                    cond: r(0),
                    zero: pc(2),
                    nonzero: pc(3),
                },
                Instruction::Nat {
                    dst: r(1),
                    value: 1,
                },
                Instruction::Return { src: r(1) },
            ],
        )],
    );
    assert!(matches!(
        validate(read_before_write),
        Err(ValidationError::ReadBeforeWrite {
            pc: at,
            register,
            ..
        }) if at == pc(3) && register == r(1)
    ));

    let fallthrough = Program::new(
        fid(0),
        vec![function(
            0,
            0,
            1,
            vec![Instruction::Nat {
                dst: r(0),
                value: 1,
            }],
        )],
    );
    assert!(matches!(
        validate(fallthrough),
        Err(ValidationError::Fallthrough { pc: at, .. }) if at == pc(0)
    ));
}

#[test]
fn validator_refuses_unreachable_bytes_and_wrong_direct_call_arity() {
    let _guard = lock();
    let unreachable = Program::new(
        fid(0),
        vec![function(
            0,
            0,
            1,
            vec![
                Instruction::Jump { target: pc(2) },
                Instruction::Return { src: r(0) },
                Instruction::Nat {
                    dst: r(0),
                    value: 3,
                },
                Instruction::Return { src: r(0) },
            ],
        )],
    );
    assert!(matches!(
        validate(unreachable),
        Err(ValidationError::UnreachableInstruction { pc: at, .. }) if at == pc(1)
    ));

    let wrong_arity = Program::new(
        fid(0),
        vec![
            function(
                0,
                0,
                1,
                vec![
                    Instruction::Call {
                        dst: r(0),
                        function: fid(1),
                        args: Vec::new(),
                        argument_ownership: Vec::new(),
                        result_ownership: CallableResultOwnership::Owned,
                    },
                    Instruction::Return { src: r(0) },
                ],
            ),
            function(1, 1, 1, vec![Instruction::Return { src: r(0) }]),
        ],
    );
    assert!(matches!(
        validate(wrong_arity),
        Err(ValidationError::CallArity {
            target,
            expected: 1,
            actual: 0,
            ..
        }) if target == fid(1)
    ));
}

#[test]
fn validator_binds_constructor_boundaries_to_the_generated_abi_contract() {
    let _guard = lock();
    let largest_valid = Program::new(
        fid(0),
        vec![function(
            0,
            0,
            2,
            vec![
                Instruction::Nat {
                    dst: r(0),
                    value: 1,
                },
                Instruction::Ctor {
                    dst: r(1),
                    tag: abi::TAG_MAX_CTOR_TAG,
                    fields: vec![r(0); abi::MAX_CTOR_NUM_OBJS],
                    scalar_bytes: vec![0; abi::MAX_CTOR_SCALARS_SIZE],
                },
                Instruction::Return { src: r(1) },
            ],
        )],
    );
    assert!(
        validate(largest_valid).is_ok(),
        "the inclusive contract maxima are admitted"
    );

    let too_many_fields = Program::new(
        fid(0),
        vec![function(
            0,
            0,
            2,
            vec![
                Instruction::Nat {
                    dst: r(0),
                    value: 1,
                },
                Instruction::Ctor {
                    dst: r(1),
                    tag: 0,
                    fields: vec![r(0); abi::MAX_CTOR_NUM_OBJS + 1],
                    scalar_bytes: Vec::new(),
                },
                Instruction::Return { src: r(1) },
            ],
        )],
    );
    assert!(matches!(
        validate(too_many_fields),
        Err(ValidationError::TooManyCtorFields { count, .. })
            if count == abi::MAX_CTOR_NUM_OBJS + 1
    ));

    let too_many_scalars = Program::new(
        fid(0),
        vec![function(
            0,
            0,
            1,
            vec![
                Instruction::Ctor {
                    dst: r(0),
                    tag: 0,
                    fields: Vec::new(),
                    scalar_bytes: vec![0; abi::MAX_CTOR_SCALARS_SIZE + 1],
                },
                Instruction::Return { src: r(0) },
            ],
        )],
    );
    assert!(matches!(
        validate(too_many_scalars),
        Err(ValidationError::TooManyCtorScalarBytes { count, .. })
            if count == abi::MAX_CTOR_SCALARS_SIZE + 1
    ));
}

#[test]
fn step_stack_and_cancellation_stops_are_non_authoritative() {
    let _guard = lock();
    let loop_program = validated(vec![function(
        0,
        0,
        0,
        vec![Instruction::Jump { target: pc(0) }],
    )]);
    let exhausted = execute(
        &loop_program,
        ExecutionLimits {
            max_steps: 3,
            max_stack_depth: 4,
            ..ExecutionLimits::default()
        },
        None,
    );
    assert_eq!(exhausted.authority(), Authority::NonAuthoritative);
    match exhausted {
        Outcome::Inconclusive(inconclusive) => match inconclusive.cause {
            InconclusiveCause::ResourceExhausted { usage } => {
                assert!(usage.is_genuine_exhaustion());
                assert_eq!(usage.allowed, 3);
                assert_eq!(usage.observed, 4);
                assert_eq!(usage.reason, ResourceReason::ExecutionSteps);
            }
            other => panic!("expected step exhaustion, got {other:?}"),
        },
        other => panic!("expected Inconclusive, got {other:?}"),
    }

    let cancellation_polls = Cell::new(0u64);
    let cancelled = || {
        cancellation_polls.set(cancellation_polls.get() + 1);
        true
    };
    let stopped = execute(&loop_program, ExecutionLimits::default(), Some(&cancelled));
    assert!(matches!(
        stopped,
        Outcome::Inconclusive(ref inconclusive)
            if matches!(inconclusive.cause, InconclusiveCause::Cancelled { .. })
    ));
    assert_eq!(
        cancellation_polls.get(),
        1,
        "a cancelled instruction is polled but never charged as executed work"
    );

    let recursive = validated(vec![function(
        0,
        0,
        1,
        vec![
            Instruction::Call {
                dst: r(0),
                function: fid(0),
                args: Vec::new(),
                argument_ownership: Vec::new(),
                result_ownership: CallableResultOwnership::Scalar,
            },
            Instruction::Return { src: r(0) },
        ],
    )]);
    let stack_stop = execute(
        &recursive,
        ExecutionLimits {
            max_steps: 100,
            max_stack_depth: 2,
            ..ExecutionLimits::default()
        },
        None,
    );
    match stack_stop {
        Outcome::Inconclusive(inconclusive) => match inconclusive.cause {
            InconclusiveCause::ResourceExhausted { usage } => {
                assert!(usage.is_genuine_exhaustion());
                assert_eq!(usage.allowed, 2);
                assert_eq!(usage.observed, 3);
                assert_eq!(usage.reason, ResourceReason::RecursionDepth { limit: 2 });
            }
            other => panic!("expected stack exhaustion, got {other:?}"),
        },
        other => panic!("expected Inconclusive, got {other:?}"),
    }
}

#[test]
fn user_panic_and_dynamic_intrinsic_refusals_remain_completed_answers() {
    let _guard = lock();
    let panic_program = validated(vec![function(
        0,
        0,
        1,
        vec![
            Instruction::String {
                dst: r(0),
                value: "boom".to_string(),
            },
            Instruction::Panic { message: r(0) },
        ],
    )]);
    match execute(&panic_program, ExecutionLimits::default(), None) {
        Outcome::Complete(VmExit::Panicked { message, usage }) => {
            assert_eq!(message, "boom");
            assert_eq!(usage.steps, 2);
        }
        other => panic!("expected user panic, got {other:?}"),
    }

    let wrong_type = validated(vec![function(
        0,
        0,
        3,
        vec![
            Instruction::String {
                dst: r(0),
                value: "not a Nat".to_string(),
            },
            Instruction::Nat {
                dst: r(1),
                value: 1,
            },
            intrinsic(r(2), "extern:Nat.add", vec![r(0), r(1)]),
            Instruction::Return { src: r(2) },
        ],
    )]);
    assert!(matches!(
        execute(&wrong_type, ExecutionLimits::default(), None),
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::TypeMismatch {
                operation: "Nat.add",
                argument: 0,
                expected: "Nat",
                actual: ValueKind::String,
            },
            ..
        })
    ));

    let unknown_row = validated(vec![function(
        0,
        0,
        2,
        vec![
            Instruction::Nat {
                dst: r(0),
                value: 1,
            },
            intrinsic(r(1), "extern:Prototype.notInCensus", vec![r(0)]),
            Instruction::Return { src: r(1) },
        ],
    )]);
    assert!(matches!(
        execute(&unknown_row, ExecutionLimits::default(), None),
        Outcome::Complete(VmExit::Refused {
            refusal: VmRefusal::UnknownIntrinsic { row },
            ..
        }) if row == "extern:Prototype.notInCensus"
    ));
}

#[test]
fn a_budget_stop_releases_every_live_register_and_the_next_run_recovers() {
    let _guard = lock();
    let holds_heap_value = validated(vec![function(
        0,
        0,
        1,
        vec![
            Instruction::String {
                dst: r(0),
                value: "owned until stop".to_string(),
            },
            Instruction::Jump { target: pc(1) },
        ],
    )]);

    shadow::enable();
    {
        let stopped = execute(
            &holds_heap_value,
            ExecutionLimits {
                max_steps: 2,
                max_stack_depth: 4,
                ..ExecutionLimits::default()
            },
            None,
        );
        assert!(matches!(stopped, Outcome::Inconclusive(_)));
    }
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "the stopped frame retained no Marrow object");
    assert!(
        events.iter().all(|event| {
            event.kind != shadow::EventKind::DoubleRelease
                && event.kind != shadow::EventKind::ForeignPointer
        }),
        "the stop path has balanced ownership"
    );

    let recovery = validated(vec![function(
        0,
        0,
        1,
        vec![
            Instruction::Nat {
                dst: r(0),
                value: 9,
            },
            Instruction::Return { src: r(0) },
        ],
    )]);
    let completed = returned(execute(&recovery, ExecutionLimits::default(), None));
    assert_eq!(completed.value.unbox(), 9);
}

#[test]
fn apply_inline_cache_matches_uncached_execution_and_survives_a_stack_stop() {
    let _guard = lock();
    let program = validated(vec![
        function(
            0,
            0,
            4,
            vec![
                Instruction::Nat {
                    dst: r(0),
                    value: 40,
                },
                Instruction::Closure {
                    dst: r(1),
                    function: fid(1),
                    captures: vec![r(0)],
                    capture_ownership: vec![ArgumentOwnership::Borrowed],
                },
                Instruction::Nat {
                    dst: r(2),
                    value: 2,
                },
                Instruction::Apply {
                    dst: r(3),
                    closure: r(1),
                    args: vec![r(2)],
                    argument_ownership: vec![ArgumentOwnership::Borrowed],
                    result_ownership: CallableResultOwnership::OwnedOrScalar,
                },
                Instruction::Return { src: r(3) },
            ],
        ),
        function(
            1,
            2,
            3,
            vec![
                intrinsic(r(2), "extern:Nat.add", vec![r(0), r(1)]),
                Instruction::Return { src: r(2) },
            ],
        ),
    ]);
    let context = cache_context(1, 11, Mode::Sound);
    let mut caches = InlineCaches::try_new(8).expect("bounded cache allocation");

    shadow::enable();
    let uncached = returned(execute(&program, ExecutionLimits::default(), None));
    assert_eq!(uncached.value.unbox(), 42);
    drop(uncached);

    for expected_hits in [0, 2] {
        let cached = returned(execute_cached(
            &program,
            ExecutionLimits::default(),
            None,
            context,
            &mut caches,
        ));
        assert_eq!(cached.value.unbox(), 42);
        assert_eq!(cached.usage.steps, 7);
        drop(cached);
        assert_eq!(caches.stats().hits, expected_hits);
    }

    let stopped = execute_cached(
        &program,
        ExecutionLimits {
            max_steps: 20,
            max_stack_depth: 1,
            ..ExecutionLimits::default()
        },
        None,
        context,
        &mut caches,
    );
    assert!(matches!(
        stopped,
        Outcome::Inconclusive(ref inconclusive)
            if matches!(
                inconclusive.cause,
                InconclusiveCause::ResourceExhausted { ref usage }
                    if usage.reason == ResourceReason::RecursionDepth { limit: 1 }
            )
    ));

    let recovered = returned(execute_cached(
        &program,
        ExecutionLimits::default(),
        None,
        context,
        &mut caches,
    ));
    assert_eq!(recovered.value.unbox(), 42);
    drop(recovered);
    assert_eq!(caches.stats().lookups, 7);
    assert_eq!(caches.stats().hits, 5);
    assert_eq!(caches.stats().misses, 2);
    assert_eq!(caches.stats().replacements, 0);

    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "cache hits and a stopped hit retain no Marrow object"
    );
    assert!(events.iter().all(|event| {
        event.kind != shadow::EventKind::DoubleRelease
            && event.kind != shadow::EventKind::ForeignPointer
    }));
}

#[test]
fn polymorphic_apply_callsite_misses_replaces_and_then_hits_without_drift() {
    let _guard = lock();
    let program = validated(vec![
        function(
            0,
            0,
            7,
            vec![
                Instruction::Nat {
                    dst: r(0),
                    value: 40,
                },
                Instruction::Closure {
                    dst: r(1),
                    function: fid(1),
                    captures: Vec::new(),
                    capture_ownership: Vec::new(),
                },
                Instruction::Nat {
                    dst: r(2),
                    value: 2,
                },
                Instruction::Call {
                    dst: r(3),
                    function: fid(3),
                    args: vec![r(1), r(2)],
                    argument_ownership: vec![
                        ArgumentOwnership::Borrowed,
                        ArgumentOwnership::Borrowed,
                    ],
                    result_ownership: CallableResultOwnership::Scalar,
                },
                Instruction::Closure {
                    dst: r(4),
                    function: fid(2),
                    captures: vec![r(0)],
                    capture_ownership: vec![ArgumentOwnership::Borrowed],
                },
                Instruction::Call {
                    dst: r(5),
                    function: fid(3),
                    args: vec![r(4), r(2)],
                    argument_ownership: vec![
                        ArgumentOwnership::Borrowed,
                        ArgumentOwnership::Borrowed,
                    ],
                    result_ownership: CallableResultOwnership::Scalar,
                },
                Instruction::Call {
                    dst: r(6),
                    function: fid(3),
                    args: vec![r(4), r(2)],
                    argument_ownership: vec![
                        ArgumentOwnership::Borrowed,
                        ArgumentOwnership::Borrowed,
                    ],
                    result_ownership: CallableResultOwnership::Scalar,
                },
                Instruction::Return { src: r(6) },
            ],
        ),
        function_with_callable_result(
            1,
            vec![ArgumentOwnership::Borrowed],
            CallableResultOwnership::Scalar,
            1,
            vec![Instruction::Return { src: r(0) }],
        ),
        function_with_callable_result(
            2,
            vec![ArgumentOwnership::Borrowed, ArgumentOwnership::Borrowed],
            CallableResultOwnership::Scalar,
            2,
            vec![Instruction::Return { src: r(1) }],
        ),
        function_with_callable_result(
            3,
            vec![ArgumentOwnership::Borrowed, ArgumentOwnership::Borrowed],
            CallableResultOwnership::Scalar,
            3,
            vec![
                Instruction::Apply {
                    dst: r(2),
                    closure: r(0),
                    args: vec![r(1)],
                    argument_ownership: vec![ArgumentOwnership::Borrowed],
                    result_ownership: CallableResultOwnership::Scalar,
                },
                Instruction::Return { src: r(2) },
            ],
        ),
    ]);
    let context = cache_context(2, 12, Mode::Sound);
    let mut caches = InlineCaches::try_new(1).expect("one polymorphic apply slot");

    let uncached = returned(execute(&program, ExecutionLimits::default(), None));
    assert_eq!(uncached.value.unbox(), 2);
    drop(uncached);
    let cached = returned(execute_cached(
        &program,
        ExecutionLimits::default(),
        None,
        context,
        &mut caches,
    ));
    assert_eq!(cached.value.unbox(), 2);
    drop(cached);

    assert_eq!(caches.stats().lookups, 3);
    assert_eq!(caches.stats().hits, 1);
    assert_eq!(caches.stats().misses, 2);
    assert_eq!(caches.stats().replacements, 1);
}

#[test]
fn constructor_shape_refusal_does_not_poison_a_valid_cache_entry() {
    let _guard = lock();
    let program = validated(vec![
        function(
            0,
            0,
            7,
            vec![
                Instruction::String {
                    dst: r(0),
                    value: "valid".to_string(),
                },
                Instruction::Ctor {
                    dst: r(1),
                    tag: 7,
                    fields: vec![r(0)],
                    scalar_bytes: Vec::new(),
                },
                Instruction::Call {
                    dst: r(2),
                    function: fid(1),
                    args: vec![r(1)],
                    argument_ownership: vec![ArgumentOwnership::Borrowed],
                    result_ownership: CallableResultOwnership::Owned,
                },
                Instruction::String {
                    dst: r(3),
                    value: "wrong-a".to_string(),
                },
                Instruction::String {
                    dst: r(4),
                    value: "wrong-b".to_string(),
                },
                Instruction::Ctor {
                    dst: r(5),
                    tag: 7,
                    fields: vec![r(3), r(4)],
                    scalar_bytes: Vec::new(),
                },
                Instruction::Call {
                    dst: r(6),
                    function: fid(1),
                    args: vec![r(5)],
                    argument_ownership: vec![ArgumentOwnership::Borrowed],
                    result_ownership: CallableResultOwnership::Owned,
                },
                Instruction::Return { src: r(2) },
            ],
        ),
        function_with_callable_result(
            1,
            vec![ArgumentOwnership::Borrowed],
            CallableResultOwnership::Owned,
            2,
            vec![
                Instruction::CtorField {
                    dst: r(1),
                    src: r(0),
                    expected_tag: 7,
                    expected_fields: 1,
                    field: 0,
                },
                Instruction::Return { src: r(1) },
            ],
        ),
    ]);
    let context = cache_context(3, 13, Mode::Sound);
    let mut caches = InlineCaches::try_new(1).expect("one constructor slot");

    shadow::enable();
    for _ in 0..2 {
        let refused = execute_cached(
            &program,
            ExecutionLimits::default(),
            None,
            context,
            &mut caches,
        );
        assert!(matches!(
            refused,
            Outcome::Complete(VmExit::Refused {
                refusal: VmRefusal::ConstructorProjectionShape {
                    expected_fields: 1,
                    actual_fields: 2,
                },
                ..
            })
        ));
    }
    assert_eq!(caches.stats().lookups, 4);
    assert_eq!(caches.stats().hits, 1);
    assert_eq!(caches.stats().misses, 3);
    assert_eq!(
        caches.stats().replacements,
        0,
        "an invalid observed shape is never installed"
    );
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "constructor cache refusals retain no ABI child");
    assert!(events.iter().all(|event| {
        event.kind != shadow::EventKind::DoubleRelease
            && event.kind != shadow::EventKind::ForeignPointer
    }));
}

#[test]
fn every_cache_identity_axis_invalidates_and_zero_slots_disable_acceleration() {
    let _guard = lock();
    let make_program = |value| {
        validated(vec![
            function(
                0,
                0,
                3,
                vec![
                    Instruction::Closure {
                        dst: r(0),
                        function: fid(1),
                        captures: Vec::new(),
                        capture_ownership: Vec::new(),
                    },
                    Instruction::Nat { dst: r(1), value },
                    Instruction::Apply {
                        dst: r(2),
                        closure: r(0),
                        args: vec![r(1)],
                        argument_ownership: vec![ArgumentOwnership::Borrowed],
                        result_ownership: CallableResultOwnership::Scalar,
                    },
                    Instruction::Return { src: r(2) },
                ],
            ),
            function_with_callable_result(
                1,
                vec![ArgumentOwnership::Borrowed],
                CallableResultOwnership::Scalar,
                1,
                vec![Instruction::Return { src: r(0) }],
            ),
        ])
    };
    let first_program = make_program(41);
    let second_program = make_program(42);
    let sound = cache_context(4, 14, Mode::Sound);
    let other_environment = cache_context(5, 14, Mode::Sound);
    let other_profile = cache_context(5, 15, Mode::Sound);
    let other_mode = cache_context(5, 15, Mode::Faithful);
    assert_eq!(sound.environment_root(), ContentRoot::new([4; 32]));
    assert_eq!(sound.build_profile(), BuildProfileId::new(14));
    assert_eq!(sound.mode(), Mode::Sound);

    let mut caches = InlineCaches::try_new(4).expect("bounded identity cache");
    for (program, context, expected) in [
        (&first_program, sound, 41),
        (&first_program, sound, 41),
        (&first_program, other_environment, 41),
        (&first_program, other_profile, 41),
        (&first_program, other_mode, 41),
        (&second_program, other_mode, 42),
    ] {
        let completed = returned(execute_cached(
            program,
            ExecutionLimits::default(),
            None,
            context,
            &mut caches,
        ));
        assert_eq!(completed.value.unbox(), expected);
    }
    assert_eq!(caches.stats().lookups, 6);
    assert_eq!(caches.stats().hits, 1);
    assert_eq!(caches.stats().misses, 5);
    assert_eq!(caches.stats().namespace_invalidations, 4);

    let mut disabled = InlineCaches::try_new(0).expect("zero slots disable the cache");
    let completed = returned(execute_cached(
        &first_program,
        ExecutionLimits::default(),
        None,
        sound,
        &mut disabled,
    ));
    assert_eq!(completed.value.unbox(), 41);
    assert_eq!(disabled.slot_count(), 0);
    assert_eq!(disabled.stats().lookups, 0);
    assert_eq!(disabled.stats().namespace_invalidations, 0);

    let mut identity_limited = InlineCaches::try_new_with_identity_limits(
        4,
        CodecLimits {
            max_artifact_bytes: 1,
            ..CodecLimits::default()
        },
    )
    .expect("cache slots fit even when identity work is tightly bounded");
    let completed = returned(execute_cached(
        &first_program,
        ExecutionLimits::default(),
        None,
        sound,
        &mut identity_limited,
    ));
    assert_eq!(completed.value.unbox(), 41);
    assert_eq!(identity_limited.stats().identity_fallbacks, 1);
    assert_eq!(
        identity_limited.stats().lookups,
        0,
        "failed identity construction runs through the uncached semantic path"
    );

    let allocation = InlineCaches::try_new(usize::MAX)
        .expect_err("an impossible slot count is a typed allocation refusal");
    assert_eq!(allocation.requested_slots(), usize::MAX);
}

#[test]
fn intrinsic_plan_cache_matches_uncached_and_refused_contracts_never_install() {
    let _guard = lock();
    let valid = validated(vec![function(
        0,
        0,
        3,
        vec![
            Instruction::Nat {
                dst: r(0),
                value: 40,
            },
            Instruction::Nat {
                dst: r(1),
                value: 2,
            },
            intrinsic(r(2), "extern:Nat.add", vec![r(0), r(1)]),
            Instruction::Return { src: r(2) },
        ],
    )]);
    let context = cache_context(6, 16, Mode::Sound);
    let mut caches = InlineCaches::try_new(1).expect("one intrinsic-plan slot");

    let uncached = returned(execute(&valid, ExecutionLimits::default(), None));
    assert_eq!(uncached.value.unbox(), 42);
    assert_eq!(uncached.usage.steps, 4);
    assert_eq!(uncached.usage.system_polls, 4);
    for expected_hits in [0, 1] {
        let cached = returned(execute_cached(
            &valid,
            ExecutionLimits::default(),
            None,
            context,
            &mut caches,
        ));
        assert_eq!(cached.value.unbox(), uncached.value.unbox());
        assert_eq!(cached.usage, uncached.usage);
        assert_eq!(caches.stats().hits, expected_hits);
    }
    assert_eq!(caches.stats().lookups, 2);
    assert_eq!(caches.stats().misses, 1);
    assert_eq!(caches.stats().replacements, 0);

    let refused = validated(vec![function(
        0,
        0,
        3,
        vec![
            Instruction::Nat {
                dst: r(0),
                value: 40,
            },
            Instruction::Nat {
                dst: r(1),
                value: 2,
            },
            Instruction::Intrinsic {
                dst: r(2),
                row: "extern:Nat.add".to_string(),
                args: vec![r(0), r(1)],
                argument_ownership: vec![ArgumentOwnership::Owned, ArgumentOwnership::Borrowed],
                result_ownership: ResultOwnership::Owned,
            },
            Instruction::Return { src: r(2) },
        ],
    )]);
    for _ in 0..2 {
        assert!(matches!(
            execute_cached(
                &refused,
                ExecutionLimits::default(),
                None,
                context,
                &mut caches,
            ),
            Outcome::Complete(VmExit::Refused {
                refusal: VmRefusal::IntrinsicOwnershipMismatch {
                    argument: 0,
                    expected: ArgumentOwnership::Borrowed,
                    actual: ArgumentOwnership::Owned,
                    ..
                },
                ..
            })
        ));
    }
    assert_eq!(caches.stats().lookups, 4);
    assert_eq!(caches.stats().hits, 1);
    assert_eq!(caches.stats().misses, 3);
    assert_eq!(
        caches.stats().replacements,
        0,
        "a contract refusal never occupies or replaces the intrinsic-plan slot"
    );
    assert_eq!(caches.stats().namespace_invalidations, 1);
}

#[test]
fn intrinsic_plan_slot_collisions_are_never_dispatch_authority() {
    let _guard = lock();
    let program = validated(vec![function(
        0,
        0,
        5,
        vec![
            Instruction::Nat {
                dst: r(0),
                value: 40,
            },
            Instruction::Nat {
                dst: r(1),
                value: 2,
            },
            intrinsic(r(2), "extern:Nat.add", vec![r(0), r(1)]),
            Instruction::Array {
                dst: r(3),
                items: vec![r(2)],
            },
            intrinsic(r(4), "extern:Array.size", vec![r(3)]),
            Instruction::Return { src: r(4) },
        ],
    )]);
    let context = cache_context(7, 17, Mode::Sound);
    let mut caches = InlineCaches::try_new(1).expect("one deliberately colliding plan slot");

    shadow::enable();
    let uncached = returned(execute(&program, ExecutionLimits::default(), None));
    assert_eq!(uncached.value.unbox(), 1);
    drop(uncached);
    for _ in 0..2 {
        let cached = returned(execute_cached(
            &program,
            ExecutionLimits::default(),
            None,
            context,
            &mut caches,
        ));
        assert_eq!(cached.value.unbox(), 1);
        drop(cached);
    }
    assert_eq!(caches.stats().lookups, 4);
    assert_eq!(caches.stats().hits, 0);
    assert_eq!(caches.stats().misses, 4);
    assert_eq!(caches.stats().replacements, 3);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "plan collisions retain no Marrow value");
    assert!(events.iter().all(|event| {
        event.kind != shadow::EventKind::DoubleRelease
            && event.kind != shadow::EventKind::ForeignPointer
    }));
}

#[test]
fn float_intrinsics_execute_ieee_arithmetic_at_each_native_precision() {
    let _guard = lock();
    for (family, binary32) in [("Float", false), ("Float32", true)] {
        for (operation, left, right, expected) in [
            ("add", 1.5, 2.25, 3.75),
            ("sub", 1.5, 2.25, -0.75),
            ("mul", -1.5, 2.0, -3.0),
            ("div", 7.0, 2.0, 3.5),
            ("div", 1.0, 0.0, f64::INFINITY),
            ("div", 1.0, -0.0, f64::NEG_INFINITY),
            ("mul", -0.0, 2.0, -0.0),
            ("div", 0.0, 0.0, f64::NAN),
            ("sub", f64::INFINITY, f64::INFINITY, f64::NAN),
            ("mul", 0.0, f64::INFINITY, f64::NAN),
        ] {
            let value = run_float(
                &format!("extern:{family}.{operation}"),
                vec![
                    float_operand(r(0), binary32, left),
                    float_operand(r(1), binary32, right),
                ],
                true,
            );
            let actual = float_contents(&value, binary32);
            if expected.is_nan() {
                assert!(actual.is_nan(), "{family}.{operation}({left}, {right})");
            } else {
                assert_eq!(
                    actual.to_bits(),
                    expected.to_bits(),
                    "{family}.{operation}({left}, {right})"
                );
            }
        }
        for (operation, input, expected) in [
            ("neg", 0.0, -0.0_f64),
            ("neg", -0.0, 0.0),
            ("neg", 2.5, -2.5),
            ("abs", -0.0, 0.0),
            ("abs", -2.5, 2.5),
        ] {
            let value = run_float(
                &format!("extern:{family}.{operation}"),
                vec![float_operand(r(0), binary32, input)],
                true,
            );
            assert_eq!(
                float_contents(&value, binary32).to_bits(),
                expected.to_bits()
            );
        }
    }

    let rounded = run_float(
        "extern:Float32.add",
        vec![
            float_operand(r(0), true, 16_777_216.0),
            float_operand(r(1), true, 1.0),
        ],
        true,
    );
    assert_eq!(float_contents(&rounded, true), 16_777_216.0);
    let exact = run_float(
        "extern:Float.add",
        vec![
            float_operand(r(0), false, 16_777_216.0),
            float_operand(r(1), false, 1.0),
        ],
        true,
    );
    assert_eq!(float_contents(&exact, false), 16_777_217.0);
}

#[test]
fn float_unary_math_and_pow_atan2_execute_on_the_owned_numerics_plane() {
    let _guard = lock();
    // IEEE-exact rows: these goldens are definitional, independent of any
    // libm, so they anchor the plane absolutely.
    for (family, binary32) in [("Float", false), ("Float32", true)] {
        for (operation, input, expected) in [
            ("sqrt", 4.0, 2.0_f64),
            ("sqrt", 2.25, 1.5),
            ("sqrt", -1.0, f64::NAN),
            ("ceil", 2.1, 3.0),
            ("ceil", -2.9, -2.0),
            ("floor", 2.9, 2.0),
            ("floor", -2.1, -3.0),
            // Ties away from zero: the pin's extern symbol is C `round`.
            ("round", 2.5, 3.0),
            ("round", -2.5, -3.0),
            ("round", 2.4, 2.0),
        ] {
            let value = run_float(
                &format!("extern:{family}.{operation}"),
                vec![float_operand(r(0), binary32, input)],
                true,
            );
            let actual = float_contents(&value, binary32);
            if expected.is_nan() {
                assert!(actual.is_nan(), "{family}.{operation}({input})");
            } else {
                assert_eq!(
                    actual.to_bits(),
                    expected.to_bits(),
                    "{family}.{operation}({input})"
                );
            }
        }
    }
    // Transcendental rows return fln-libm's exact bits at the row's own
    // precision — the owned plane is the semantics owner (§6.8, D21). The
    // window assertion keeps the wiring check from being purely circular,
    // and the Float32 comparison fails if a row evaluates at the wrong width.
    for (operation, input, low, high) in [
        ("sin", 1.0, 0.841, 0.842),
        ("cos", 1.0, 0.540, 0.541),
        ("tan", 1.0, 1.557, 1.558),
        ("asin", 0.5, 0.523, 0.524),
        ("acos", 0.5, 1.047, 1.048),
        ("atan", 1.0, 0.785, 0.786),
        ("sinh", 1.0, 1.175, 1.176),
        ("cosh", 1.0, 1.543, 1.544),
        ("tanh", 1.0, 0.761, 0.762),
        ("asinh", 1.0, 0.881, 0.882),
        ("acosh", 2.0, 1.316, 1.317),
        ("atanh", 0.5, 0.549, 0.550),
        (
            "exp",
            1.0,
            std::f64::consts::E - 1e-3,
            std::f64::consts::E + 1e-3,
        ),
        ("exp2", 1.5, 2.828, 2.829),
        ("log", 2.0, 0.693, 0.694),
        ("log2", 5.0, 2.321, 2.322),
        ("log10", 5.0, 0.698, 0.699),
        ("cbrt", 2.0, 1.259, 1.260),
    ] {
        let wide = run_float(
            &format!("extern:Float.{operation}"),
            vec![float_operand(r(0), false, input)],
            true,
        );
        let wide = float_contents(&wide, false);
        assert!(
            low < wide && wide < high,
            "Float.{operation}({input}) = {wide}"
        );
        let owned = match operation {
            "sin" => fln_libm::sin(input),
            "cos" => fln_libm::cos(input),
            "tan" => fln_libm::tan(input),
            "asin" => fln_libm::asin(input),
            "acos" => fln_libm::acos(input),
            "atan" => fln_libm::atan(input),
            "sinh" => fln_libm::sinh(input),
            "cosh" => fln_libm::cosh(input),
            "tanh" => fln_libm::tanh(input),
            "asinh" => fln_libm::asinh(input),
            "acosh" => fln_libm::acosh(input),
            "atanh" => fln_libm::atanh(input),
            "exp" => fln_libm::exp(input),
            "exp2" => fln_libm::exp2(input),
            "log" => fln_libm::log(input),
            "log2" => fln_libm::log2(input),
            "log10" => fln_libm::log10(input),
            "cbrt" => fln_libm::cbrt(input),
            _ => unreachable!(),
        };
        assert_eq!(
            wide.to_bits(),
            owned.to_bits(),
            "Float.{operation}({input})"
        );
        let narrow = run_float(
            &format!("extern:Float32.{operation}"),
            vec![float_operand(r(0), true, input)],
            true,
        );
        let narrow = float_contents(&narrow, true);
        let owned32 = match operation {
            "sin" => fln_libm::f32::sin(input as f32),
            "cos" => fln_libm::f32::cos(input as f32),
            "tan" => fln_libm::f32::tan(input as f32),
            "asin" => fln_libm::f32::asin(input as f32),
            "acos" => fln_libm::f32::acos(input as f32),
            "atan" => fln_libm::f32::atan(input as f32),
            "sinh" => fln_libm::f32::sinh(input as f32),
            "cosh" => fln_libm::f32::cosh(input as f32),
            "tanh" => fln_libm::f32::tanh(input as f32),
            "asinh" => fln_libm::f32::asinh(input as f32),
            "acosh" => fln_libm::f32::acosh(input as f32),
            "atanh" => fln_libm::f32::atanh(input as f32),
            "exp" => fln_libm::f32::exp(input as f32),
            "exp2" => fln_libm::f32::exp2(input as f32),
            "log" => fln_libm::f32::log(input as f32),
            "log2" => fln_libm::f32::log2(input as f32),
            "log10" => fln_libm::f32::log10(input as f32),
            "cbrt" => fln_libm::f32::cbrt(input as f32),
            _ => unreachable!(),
        };
        assert_eq!(
            narrow.to_bits(),
            f64::from(owned32).to_bits(),
            "Float32.{operation}({input})"
        );
    }
    // Domain edges leave the real line: the result is NaN, not a refusal.
    for (operation, input) in [("log", -1.0), ("acosh", 0.5), ("atanh", 2.0), ("asin", 2.0)] {
        let value = run_float(
            &format!("extern:Float.{operation}"),
            vec![float_operand(r(0), false, input)],
            true,
        );
        assert!(
            float_contents(&value, false).is_nan(),
            "Float.{operation}({input})"
        );
    }
    // pow(2, 10) is exact at both widths.
    for (family, binary32) in [("Float", false), ("Float32", true)] {
        let value = run_float(
            &format!("extern:{family}.pow"),
            vec![
                float_operand(r(0), binary32, 2.0),
                float_operand(r(1), binary32, 10.0),
            ],
            true,
        );
        assert_eq!(
            float_contents(&value, binary32).to_bits(),
            1024.0_f64.to_bits()
        );
    }
    // atan2's first argument is y, as in the pin's `atan2 (y x : Float)`:
    // atan2(1, 0) = +pi/2, while the swapped reading would give 0.
    let quadrant = run_float(
        "extern:Float.atan2",
        vec![
            float_operand(r(0), false, 1.0),
            float_operand(r(1), false, 0.0),
        ],
        true,
    );
    let quadrant = float_contents(&quadrant, false);
    assert!(
        (quadrant - std::f64::consts::FRAC_PI_2).abs() < 1e-12,
        "atan2(y=1, x=0) = {quadrant}"
    );
    assert_eq!(quadrant.to_bits(), fln_libm::atan2(1.0, 0.0).to_bits());
}

#[test]
fn float_frexp_returns_owned_pairs_with_exact_signed_ieee_decomposition() {
    let _guard = lock();
    shadow::enable();
    for (family, binary32) in [("Float", false), ("Float32", true)] {
        let mut cases = vec![
            (0.0, 0.0, 0),
            (-0.0, -0.0, 0),
            (1.0, 0.5, 1),
            (-1.0, -0.5, 1),
            (1.5, 0.75, 1),
            (-6.0, -0.75, 3),
            (0.25, 0.5, -1),
            (-0.125, -0.5, -2),
            (f64::INFINITY, f64::INFINITY, 0),
            (f64::NEG_INFINITY, f64::NEG_INFINITY, 0),
            (f64::NAN, f64::NAN, 0),
        ];
        // Exact IEEE endpoints, independently specified rather than read
        // back from fln-libm. The largest subnormal is two significand ULPs
        // below 1; the largest finite value is one ULP below 1.
        if binary32 {
            cases.extend([
                (f64::from(f32::from_bits(1)), 0.5, -148),
                (-f64::from(f32::from_bits(1)), -0.5, -148),
                (
                    f64::from(f32::from_bits(0x007f_ffff)),
                    f64::from(f32::from_bits(0x3f7f_fffe)),
                    -126,
                ),
                (f64::from(f32::MIN_POSITIVE), 0.5, -125),
                (
                    f64::from(f32::MAX),
                    f64::from(f32::from_bits(0x3f7f_ffff)),
                    128,
                ),
            ]);
        } else {
            cases.extend([
                (f64::from_bits(1), 0.5, -1073),
                (-f64::from_bits(1), -0.5, -1073),
                (
                    f64::from_bits(0x000f_ffff_ffff_ffff),
                    f64::from_bits(0x3fef_ffff_ffff_fffe),
                    -1022,
                ),
                (f64::MIN_POSITIVE, 0.5, -1021),
                (f64::MAX, f64::from_bits(0x3fef_ffff_ffff_ffff), 1024),
            ]);
        }
        let row = format!("extern:{family}.frExp");
        assert_eq!(contract_result_ownership(&row), ResultOwnership::Owned);
        for (input, expected_fraction, expected_exponent) in cases {
            let pair = run_float(&row, vec![float_operand(r(0), binary32, input)], true);
            assert_eq!(pair.header().tag, 0, "{family}.frExp({input})");
            assert_eq!(pair.header().other, 2, "the result is Prod with two fields");
            let fraction = float_contents(&pair.ctor_child(0), binary32);
            let exponent = pair.ctor_child(1);
            assert!(
                exponent.is_scalar(),
                "every IEEE exponent fits a scalar Int"
            );
            assert_eq!(exponent.unbox() as u32 as i32, expected_exponent);
            if expected_fraction.is_nan() {
                // The pin documents nonfinite significands as undefined;
                // its runtime explicitly fixes their exponent to zero.
                assert!(fraction.is_nan());
            } else {
                assert_eq!(
                    fraction.to_bits(),
                    expected_fraction.to_bits(),
                    "{family}.frExp({input})"
                );
            }
        }
    }
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "frExp releases both the pair and its boxed float");
    assert!(events.iter().all(|event| {
        event.kind != shadow::EventKind::DoubleRelease
            && event.kind != shadow::EventKind::ForeignPointer
    }));
}

#[test]
fn float_frexp_pairs_project_and_recompose_through_cached_vm_execution() {
    let _guard = lock();
    shadow::enable();
    for (family, binary32, input) in [
        ("Float", false, -f64::from_bits(1)),
        ("Float32", true, -f64::from(f32::from_bits(1))),
        ("Float", false, f64::MAX),
        ("Float32", true, f64::from(f32::MAX)),
        ("Float", false, -0.0),
        ("Float32", true, -0.0),
    ] {
        let program = validated(vec![function_with_callable_result(
            0,
            Vec::new(),
            CallableResultOwnership::Owned,
            5,
            vec![
                float_operand(r(0), binary32, input),
                intrinsic(r(1), &format!("extern:{family}.frExp"), vec![r(0)]),
                Instruction::CtorField {
                    dst: r(2),
                    src: r(1),
                    expected_tag: 0,
                    expected_fields: 2,
                    field: 0,
                },
                Instruction::CtorField {
                    dst: r(3),
                    src: r(1),
                    expected_tag: 0,
                    expected_fields: 2,
                    field: 1,
                },
                intrinsic(r(4), &format!("extern:{family}.scaleB"), vec![r(2), r(3)]),
                Instruction::Return { src: r(4) },
            ],
        )]);
        let bytes = encode_canonical(&program, CodecLimits::default()).unwrap();
        let decoded = decode_canonical(&bytes, CodecLimits::default()).unwrap();
        let uncached = returned(execute(&decoded, ExecutionLimits::default(), None));
        assert_eq!(
            float_contents(&uncached.value, binary32).to_bits(),
            input.to_bits()
        );
        drop(uncached);
        let mut caches = InlineCaches::try_new(8).unwrap();
        for _ in 0..2 {
            let cached = returned(execute_cached(
                &decoded,
                ExecutionLimits::default(),
                None,
                cache_context(91, 17, Mode::Sound),
                &mut caches,
            ));
            assert_eq!(
                float_contents(&cached.value, binary32).to_bits(),
                input.to_bits()
            );
        }
        assert!(
            caches.stats().hits > 0,
            "repeat execution uses the validated intrinsic plans"
        );
    }
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "projecting the pair does not leak or duplicate its children"
    );
    assert!(events.iter().all(|event| {
        event.kind != shadow::EventKind::DoubleRelease
            && event.kind != shadow::EventKind::ForeignPointer
    }));
}

#[test]
fn float_frexp_refuses_invalid_contracts_and_reclaims_unpublished_pairs() {
    let _guard = lock();
    shadow::enable();
    for (family, binary32) in [("Float", false), ("Float32", true)] {
        let row = format!("extern:{family}.frExp");
        let malformed = float_program(
            &row,
            vec![Instruction::Nat {
                dst: r(0),
                value: 0,
            }],
            true,
        );
        assert!(matches!(
            execute(&malformed, ExecutionLimits::default(), None),
            Outcome::Complete(VmExit::Refused {
                refusal: VmRefusal::TypeMismatch { argument: 0, .. },
                ..
            })
        ));
        let wrong_arity = validated(vec![function_with_callable_result(
            0,
            Vec::new(),
            CallableResultOwnership::Owned,
            1,
            vec![
                Instruction::Intrinsic {
                    dst: r(0),
                    row: row.clone(),
                    args: Vec::new(),
                    argument_ownership: Vec::new(),
                    result_ownership: ResultOwnership::Owned,
                },
                Instruction::Return { src: r(0) },
            ],
        )]);
        assert!(matches!(
            execute(&wrong_arity, ExecutionLimits::default(), None),
            Outcome::Complete(VmExit::Refused {
                refusal: VmRefusal::IntrinsicOwnershipContract { .. },
                ..
            })
        ));
        let wrong_result = validated(vec![function_with_callable_result(
            0,
            Vec::new(),
            CallableResultOwnership::Owned,
            2,
            vec![
                float_operand(r(0), binary32, 6.0),
                Instruction::Intrinsic {
                    dst: r(1),
                    row: row.clone(),
                    args: vec![r(0)],
                    argument_ownership: contract_argument_ownership(&row, 1),
                    result_ownership: ResultOwnership::Scalar,
                },
                Instruction::Return { src: r(1) },
            ],
        )]);
        assert!(matches!(
            execute(&wrong_result, ExecutionLimits::default(), None),
            Outcome::Complete(VmExit::Refused {
                refusal: VmRefusal::IntrinsicResultOwnershipMismatch {
                    expected: ResultOwnership::Owned,
                    actual: ResultOwnership::Scalar,
                    ..
                },
                ..
            })
        ));
        let program = float_program(&row, vec![float_operand(r(0), binary32, 6.0)], true);
        // Before the intrinsic, then after the pair and its float child
        // are allocated but before Return can publish either of them.
        for completed_steps in [1, 2] {
            let stopped = execute(
                &program,
                ExecutionLimits {
                    max_steps: completed_steps,
                    ..ExecutionLimits::default()
                },
                None,
            );
            assert_eq!(stopped.authority(), Authority::NonAuthoritative);
            assert!(matches!(
                stopped,
                Outcome::Inconclusive(ref inconclusive)
                    if matches!(inconclusive.cause,
                        InconclusiveCause::ResourceExhausted { ref usage }
                            if usage.reason == ResourceReason::ExecutionSteps)
            ));
            let polls = Cell::new(0);
            let cancel = || {
                polls.set(polls.get() + 1);
                polls.get() == completed_steps + 1
            };
            let stopped = execute(&program, ExecutionLimits::default(), Some(&cancel));
            assert_eq!(stopped.authority(), Authority::NonAuthoritative);
            assert!(matches!(
                stopped,
                Outcome::Inconclusive(ref inconclusive)
                    if matches!(inconclusive.cause, InconclusiveCause::Cancelled { .. })
            ));
        }
        let recovered = returned(execute(&program, ExecutionLimits::default(), None));
        assert_eq!(
            float_contents(&recovered.value.ctor_child(0), binary32),
            0.75
        );
        assert_eq!(recovered.value.ctor_child(1).unbox(), 3);
    }
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "frExp refusals and nonanswers retain no pair or child"
    );
    assert!(events.iter().all(|event| {
        event.kind != shadow::EventKind::DoubleRelease
            && event.kind != shadow::EventKind::ForeignPointer
    }));
}

fn float_scaling_program(binary32: bool, bits: u64, exponent: i64) -> ValidatedProgram {
    let magnitude = if exponent < 0 {
        exponent.unsigned_abs() - 1
    } else {
        exponent as u64
    };
    let row = if exponent < 0 {
        "extern:Int.negSucc"
    } else {
        "extern:Int.ofNat"
    };
    let float_row = if binary32 {
        "extern:Float32.scaleB"
    } else {
        "extern:Float.scaleB"
    };
    validated(vec![function_with_callable_result(
        0,
        Vec::new(),
        CallableResultOwnership::Owned,
        4,
        vec![
            boxed_scalar(
                r(0),
                if binary32 {
                    (bits as u32).to_ne_bytes().to_vec()
                } else {
                    bits.to_ne_bytes().to_vec()
                },
            ),
            Instruction::Nat {
                dst: r(1),
                value: magnitude,
            },
            intrinsic(r(2), row, vec![r(1)]),
            intrinsic(r(3), float_row, vec![r(0), r(2)]),
            Instruction::Return { src: r(3) },
        ],
    )])
}

#[test]
fn float_scaling_executes_and_replays_exact_binary_boundaries() {
    let _guard = lock();
    // These cells force the exponent through the ordinary Int constructor
    // intrinsic and scale through its census row, including the transition
    // from a tagged i32 to an mpz. No compiler constant folding participates.
    for (binary32, bits, exponent, expected) in [
        (false, 0x3ff0_0000_0000_0000, 3, 0x4020_0000_0000_0000),
        (false, 0xbff8_0000_0000_0000, -1, 0xbfe8_0000_0000_0000),
        (false, 0x3ff0_0000_0000_0000, -1075, 0),
        // Just above halfway must survive. Scaling by two host
        // multiplications can lose this low bit before the final rounding.
        (false, 0x3ff0_0000_0000_0001, -1075, 1),
        (false, 0x3ff8_0000_0000_0000, -1074, 2),
        (false, 0x3fff_ffff_ffff_ffff, -1023, 0x0010_0000_0000_0000),
        (false, 1, 1074, 0x3ff0_0000_0000_0000),
        (false, 0x000f_ffff_ffff_ffff, 1, 0x001f_ffff_ffff_fffe),
        (false, 0x7fef_ffff_ffff_ffff, 1, 0x7ff0_0000_0000_0000),
        (false, 0x8000_0000_0000_0000, -5, 0x8000_0000_0000_0000),
        (false, 0xbff0_0000_0000_0001, -1075, 0x8000_0000_0000_0001),
        (true, 0x3f80_0000, 3, 0x4100_0000),
        (true, 0xbfc0_0000, -1, 0xbf40_0000),
        (true, 0x3f80_0000, -150, 0),
        (true, 0x3f80_0001, -150, 1),
        (true, 0x3fc0_0000, -149, 2),
        (true, 0x3fff_ffff, -127, 0x0080_0000),
        (true, 1, 149, 0x3f80_0000),
        (true, 0x007f_ffff, 1, 0x00ff_fffe),
        (true, 0x7f7f_ffff, 1, 0x7f80_0000),
        (true, 0x8000_0000, -5, 0x8000_0000),
        (true, 0xbf80_0001, -150, 0x8000_0001),
    ] {
        let program = float_scaling_program(binary32, bits, exponent);
        let bytes = encode_canonical(&program, CodecLimits::default()).unwrap();
        let replay = decode_canonical(&bytes, CodecLimits::default()).unwrap();
        for program in [&program, &replay] {
            let execution = returned(execute(program, ExecutionLimits::default(), None));
            let actual = if binary32 {
                u64::from(execution.value.try_ctor_scalar_u32(0).unwrap())
            } else {
                execution.value.try_ctor_scalar_u64(0).unwrap()
            };
            assert_eq!(
                actual, expected,
                "binary32={binary32}, bits={bits:x}, exponent={exponent}"
            );
        }
    }
}

#[test]
fn float_scaling_preserves_the_pins_scalar_and_mpz_int_branches() {
    let _guard = lock();
    for (binary32, sign, infinity, nan, one) in [
        (
            false,
            1_u64 << 63,
            0x7ff0_0000_0000_0000,
            0x7ff8_0000_0000_0000,
            0x3ff0_0000_0000_0000,
        ),
        (true, 1_u64 << 31, 0x7f80_0000, 0x7fc0_0000, 0x3f80_0000),
    ] {
        for (bits, exponent, expected) in [
            (sign, i64::from(i32::MIN), sign),
            (sign, i64::from(i32::MIN) - 1, 0),
            (infinity, i64::from(i32::MIN), infinity),
            (infinity, i64::from(i32::MIN) - 1, 0),
            (nan, i64::from(i32::MIN), nan),
            (nan, i64::from(i32::MIN) - 1, 0),
            (one | sign, i64::from(i32::MAX), infinity | sign),
            (one | sign, i64::from(i32::MAX) + 1, infinity | sign),
            (sign, i64::from(i32::MAX), sign),
            (sign, i64::from(i32::MAX) + 1, 0),
            (nan, i64::from(i32::MAX) + 1, nan),
        ] {
            let execution = returned(execute(
                &float_scaling_program(binary32, bits, exponent),
                ExecutionLimits::default(),
                None,
            ));
            let actual = if binary32 {
                u64::from(execution.value.try_ctor_scalar_u32(0).unwrap())
            } else {
                execution.value.try_ctor_scalar_u64(0).unwrap()
            };
            assert_eq!(
                actual, expected,
                "binary32={binary32}, bits={bits:x}, exponent={exponent}"
            );
        }
        let row = if binary32 {
            "extern:Float32.scaleB"
        } else {
            "extern:Float.scaleB"
        };
        let bad = float_program(
            row,
            vec![
                float_operand(r(0), binary32, 1.0),
                Instruction::String {
                    dst: r(1),
                    value: "not an Int".to_owned(),
                },
            ],
            true,
        );
        assert!(matches!(
            execute(&bad, ExecutionLimits::default(), None),
            Outcome::Complete(VmExit::Refused {
                refusal: VmRefusal::TypeMismatch { .. },
                ..
            })
        ));
        let recovered = returned(execute(
            &float_scaling_program(binary32, one, 0),
            ExecutionLimits::default(),
            None,
        ));
        assert_eq!(float_contents(&recovered.value, binary32), 1.0);
    }
}

#[test]
fn float_intrinsics_compare_nan_and_signed_zero_without_total_ordering() {
    let _guard = lock();
    for (family, binary32) in [("Float", false), ("Float32", true)] {
        for (left, right, equal, le, lt) in [
            (f64::NAN, f64::NAN, false, false, false),
            (f64::NAN, 0.0, false, false, false),
            (0.0, f64::NAN, false, false, false),
            (0.0, -0.0, true, true, false),
            (-0.0, 0.0, true, true, false),
            (-1.0, 1.0, false, true, true),
            (1.0, -1.0, false, false, false),
            (f64::INFINITY, f64::INFINITY, true, true, false),
        ] {
            for (operation, expected) in [("beq", equal), ("decLe", le), ("decLt", lt)] {
                let result = run_float(
                    &format!("extern:{family}.{operation}"),
                    vec![
                        float_operand(r(0), binary32, left),
                        float_operand(r(1), binary32, right),
                    ],
                    false,
                );
                assert!(result.is_scalar());
                assert_eq!(
                    result.unbox(),
                    usize::from(expected),
                    "{family}.{operation}"
                );
            }
        }
        let subnormal = if binary32 {
            f64::from(f32::from_bits(1))
        } else {
            f64::from_bits(1)
        };
        for (input, nan, finite, infinite) in [
            (f64::NAN, true, false, false),
            (f64::INFINITY, false, false, true),
            (f64::NEG_INFINITY, false, false, true),
            (-0.0, false, true, false),
            (subnormal, false, true, false),
        ] {
            for (operation, expected) in [("isNaN", nan), ("isFinite", finite), ("isInf", infinite)]
            {
                let result = run_float(
                    &format!("extern:{family}.{operation}"),
                    vec![float_operand(r(0), binary32, input)],
                    false,
                );
                assert_eq!(
                    result.unbox(),
                    usize::from(expected),
                    "{family}.{operation}"
                );
            }
        }
    }
}

/// Expectations come from the pinned runtime's NaN normalization and
/// `tests/elab/floatBits.lean`; the high sign bit must survive the ABI box.
#[test]
fn float_bits_roundtrips_preserve_non_nan_bits_and_canonicalize_every_nan() {
    let _guard = lock();
    for (binary32, patterns, canonical) in [
        (
            false,
            vec![
                (0_u64, 0_u64),
                (0x8000_0000_0000_0000, 0x8000_0000_0000_0000),
                (1, 1),
                (0x7ff0_0000_0000_0000, 0x7ff0_0000_0000_0000),
                (0xfff0_0000_0000_0000, 0xfff0_0000_0000_0000),
                (4_608_285_800_708_723_180, 4_608_285_800_708_723_180),
                (0x7ff0_0000_0000_0001, 0x7ff8_0000_0000_0000),
                (0xfff8_0000_0000_1234, 0x7ff8_0000_0000_0000),
            ],
            0x7ff8_0000_0000_0000_u64,
        ),
        (
            true,
            vec![
                (0, 0),
                (0x8000_0000, 0x8000_0000),
                (1, 1),
                (0x7f80_0000, 0x7f80_0000),
                (0xff80_0000, 0xff80_0000),
                (1_067_408_425, 1_067_408_425),
                (0x7f80_0001, 0x7fc0_0000),
                (0xffc0_1234, 0x7fc0_0000),
            ],
            0x7fc0_0000,
        ),
    ] {
        let family = if binary32 { "Float32" } else { "Float" };
        for (bits, expected) in patterns {
            let input = if binary32 {
                Instruction::Nat {
                    dst: r(0),
                    value: bits,
                }
            } else {
                boxed_scalar(r(0), bits.to_ne_bytes().to_vec())
            };
            let program = validated(vec![function_with_callable_result(
                0,
                Vec::new(),
                if binary32 {
                    CallableResultOwnership::Scalar
                } else {
                    CallableResultOwnership::Owned
                },
                3,
                vec![
                    input,
                    intrinsic(r(1), &format!("extern:{family}.ofBits"), vec![r(0)]),
                    intrinsic(r(2), &format!("extern:{family}.toBits"), vec![r(1)]),
                    Instruction::Return { src: r(2) },
                ],
            )]);
            let result = returned(execute(&program, ExecutionLimits::default(), None));
            let actual = if binary32 {
                u64::try_from(result.value.unbox()).unwrap()
            } else {
                result.value.try_ctor_scalar_u64(0).unwrap()
            };
            assert_eq!(actual, expected, "{family} bit roundtrip {bits:#x}");
        }
        // A payload arriving through a raw ABI box must normalize too;
        // normalization cannot live only in the ofBits producer.
        let payload = if binary32 {
            0xffc0_1234_u32.to_ne_bytes().to_vec()
        } else {
            0xfff8_0000_0000_1234_u64.to_ne_bytes().to_vec()
        };
        let result = run_float(
            &format!("extern:{family}.toBits"),
            vec![boxed_scalar(r(0), payload)],
            !binary32,
        );
        let actual = if binary32 {
            u64::try_from(result.unbox()).unwrap()
        } else {
            result.try_ctor_scalar_u64(0).unwrap()
        };
        assert_eq!(actual, canonical);
    }
}

#[test]
fn float_integer_conversions_saturate_at_destination_width_and_truncate() {
    let _guard = lock();
    for (family, binary32) in [("Float", false), ("Float32", true)] {
        for (unsigned, signed, bits, boxed) in [
            ("UInt8", "Int8", 8, false),
            ("UInt16", "Int16", 16, false),
            ("UInt32", "Int32", 32, false),
            ("UInt64", "Int64", 64, true),
            ("USize", "ISize", usize::BITS, true),
        ] {
            let max_unsigned = u64::MAX >> (64 - bits);
            let signed_min_bits = 1_u64 << (bits - 1);
            let max_signed = signed_min_bits - 1;
            for (target, cases) in [
                (
                    unsigned,
                    vec![
                        (f64::NAN, 0),
                        (f64::NEG_INFINITY, 0),
                        (f64::INFINITY, max_unsigned),
                        (-5.75, 0),
                        (-0.0, 0),
                        (5.75, 5),
                        (2.0_f64.powi(i32::try_from(bits).unwrap()), max_unsigned),
                    ],
                ),
                (
                    signed,
                    vec![
                        (f64::NAN, 0),
                        (f64::NEG_INFINITY, signed_min_bits),
                        (f64::INFINITY, max_signed),
                        (-5.75, max_unsigned - 4),
                        (-0.75, 0),
                        (5.75, 5),
                        (2.0_f64.powi(i32::try_from(bits - 1).unwrap()), max_signed),
                    ],
                ),
            ] {
                for (input, expected) in cases {
                    let result = run_float(
                        &format!("extern:{family}.to{target}"),
                        vec![float_operand(r(0), binary32, input)],
                        boxed,
                    );
                    let actual = if boxed {
                        result.try_ctor_scalar_u64(0).unwrap()
                    } else {
                        u64::try_from(result.unbox()).unwrap()
                    };
                    assert_eq!(actual, expected, "{family}.to{target}({input})");
                }
            }
        }
        for (input, expected) in [(-129.0, 128), (-128.75, 128), (-127.75, 129), (127.75, 127)] {
            let result = run_float(
                &format!("extern:{family}.toInt8"),
                vec![float_operand(r(0), binary32, input)],
                false,
            );
            assert_eq!(result.unbox(), expected);
        }
    }

    let rounded = run_float(
        "extern:Float32.toUInt64",
        vec![float_operand(r(0), true, 10_000_000_000_000_000_000.0)],
        true,
    );
    assert_eq!(
        rounded.try_ctor_scalar_u64(0),
        Some(9_999_999_980_506_447_872),
        "pinned float_conversions.lean vector preserves Float32 input rounding"
    );
}

#[test]
fn integer_to_float_uses_signed_carriers_and_avoids_double_rounding() {
    let _guard = lock();
    for (method, binary32) in [("toFloat", false), ("toFloat32", true)] {
        for (unsigned, signed, bits, boxed) in [
            ("UInt8", "Int8", 8, false),
            ("UInt16", "Int16", 16, false),
            ("UInt32", "Int32", 32, false),
            ("UInt64", "Int64", 64, true),
            ("USize", "ISize", usize::BITS, true),
        ] {
            let signed_carrier = u64::MAX >> (64 - bits);
            for (source, carrier, expected) in
                [(unsigned, 42, 42.0), (signed, signed_carrier, -1.0)]
            {
                let input = if boxed {
                    boxed_scalar(r(0), carrier.to_ne_bytes().to_vec())
                } else {
                    Instruction::Nat {
                        dst: r(0),
                        value: carrier,
                    }
                };
                let result = run_float(&format!("extern:{source}.{method}"), vec![input], true);
                assert_eq!(
                    float_contents(&result, binary32),
                    expected,
                    "{source}.{method}"
                );
            }
        }
    }

    let midpoint_plus_one = (1_u64 << 63) + (1_u64 << 39) + 1;
    let rounded = run_float(
        "extern:UInt64.toFloat32",
        vec![boxed_scalar(r(0), midpoint_plus_one.to_ne_bytes().to_vec())],
        true,
    );
    assert_eq!(
        rounded.try_ctor_scalar_u32(0),
        Some(0x5f00_0001),
        "an intermediate f64 loses the +1 and rounds to 0x5f000000"
    );

    for (input, expected) in [(1.5, 1.5_f64), (-0.0, -0.0), (16_777_217.0, 16_777_216.0)] {
        let program = validated(vec![function_with_callable_result(
            0,
            Vec::new(),
            CallableResultOwnership::Owned,
            3,
            vec![
                float_operand(r(0), false, input),
                intrinsic(r(1), "extern:Float.toFloat32", vec![r(0)]),
                intrinsic(r(2), "extern:Float32.toFloat", vec![r(1)]),
                Instruction::Return { src: r(2) },
            ],
        )]);
        let result = returned(execute(&program, ExecutionLimits::default(), None));
        assert_eq!(
            float_contents(&result.value, false).to_bits(),
            expected.to_bits()
        );
    }
}

#[test]
fn float_bits_compose_with_uint64_arithmetic_and_cached_execution() {
    let _guard = lock();
    let program = validated(vec![function_with_callable_result(
        0,
        Vec::new(),
        CallableResultOwnership::Owned,
        6,
        vec![
            float_operand(r(0), false, -0.0),
            intrinsic(r(1), "extern:Float.toBits", vec![r(0)]),
            boxed_scalar(r(2), 1_u64.to_ne_bytes().to_vec()),
            intrinsic(r(3), "extern:UInt64.add", vec![r(1), r(2)]),
            intrinsic(r(4), "extern:Float.ofBits", vec![r(3)]),
            intrinsic(r(5), "extern:Float.toBits", vec![r(4)]),
            Instruction::Return { src: r(5) },
        ],
    )]);
    shadow::enable();
    let uncached = returned(execute(&program, ExecutionLimits::default(), None));
    assert_eq!(
        uncached.value.try_ctor_scalar_u64(0),
        Some(0x8000_0000_0000_0001)
    );
    let mut caches = InlineCaches::try_new(16).unwrap();
    for _ in 0..2 {
        let cached = returned(execute_cached(
            &program,
            ExecutionLimits::default(),
            None,
            cache_context(8, 18, Mode::Sound),
            &mut caches,
        ));
        assert_eq!(
            cached.value.try_ctor_scalar_u64(0),
            Some(0x8000_0000_0000_0001)
        );
        assert_eq!(cached.usage, uncached.usage);
    }
    assert!(caches.stats().hits > 0);
    drop(uncached);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "boxed float/integer pipelines release every intermediate"
    );
    assert!(events.iter().all(|event| {
        event.kind != shadow::EventKind::DoubleRelease
            && event.kind != shadow::EventKind::ForeignPointer
    }));
}

#[test]
fn float_intrinsics_refuse_malformed_objects_and_arity() {
    let _guard = lock();
    shadow::enable();
    for (family, binary32, width) in [("Float", false, 8), ("Float32", true, 4)] {
        for malformed in [
            Instruction::Nat {
                dst: r(0),
                value: 0,
            },
            Instruction::String {
                dst: r(0),
                value: "not a float".to_string(),
            },
            Instruction::Ctor {
                dst: r(0),
                tag: 1,
                fields: Vec::new(),
                scalar_bytes: vec![0; width],
            },
            // The ABI records aligned, initialized scalar storage. Payloads
            // of 1..8 bytes share an eight-byte area, so only an empty area
            // lacks enough storage for a floating value on this target.
            boxed_scalar(r(0), Vec::new()),
            Instruction::Array {
                dst: r(0),
                items: Vec::new(),
            },
        ] {
            let program = float_program(
                &format!("extern:{family}.add"),
                vec![malformed, float_operand(r(1), binary32, 1.0)],
                true,
            );
            let result = execute(&program, ExecutionLimits::default(), None);
            assert!(
                matches!(
                    result,
                    Outcome::Complete(VmExit::Refused {
                        refusal: VmRefusal::TypeMismatch { argument: 0, .. },
                        ..
                    })
                ),
                "{family} accepted or misclassified a malformed operand: {result:?}"
            );
        }
        let bad_second = float_program(
            &format!("extern:{family}.mul"),
            vec![
                float_operand(r(0), binary32, 1.0),
                Instruction::Nat {
                    dst: r(1),
                    value: 1,
                },
            ],
            true,
        );
        assert!(matches!(
            execute(&bad_second, ExecutionLimits::default(), None),
            Outcome::Complete(VmExit::Refused {
                refusal: VmRefusal::TypeMismatch { argument: 1, .. },
                ..
            })
        ));
        let child_bearing = validated(vec![function_with_callable_result(
            0,
            Vec::new(),
            CallableResultOwnership::Owned,
            3,
            vec![
                Instruction::String {
                    dst: r(0),
                    value: "owned child".to_string(),
                },
                Instruction::Ctor {
                    dst: r(1),
                    tag: 0,
                    fields: vec![r(0)],
                    scalar_bytes: vec![0; width],
                },
                intrinsic(r(2), &format!("extern:{family}.neg"), vec![r(1)]),
                Instruction::Return { src: r(2) },
            ],
        )]);
        assert!(matches!(
            execute(&child_bearing, ExecutionLimits::default(), None),
            Outcome::Complete(VmExit::Refused {
                refusal: VmRefusal::TypeMismatch { argument: 0, .. },
                ..
            })
        ));
        let row = format!("extern:{family}.add");
        let wrong_arity = validated(vec![function_with_callable_result(
            0,
            Vec::new(),
            CallableResultOwnership::Owned,
            1,
            vec![
                Instruction::Intrinsic {
                    dst: r(0),
                    row: row.clone(),
                    args: Vec::new(),
                    argument_ownership: Vec::new(),
                    result_ownership: contract_result_ownership(&row),
                },
                Instruction::Return { src: r(0) },
            ],
        )]);
        let result = execute(&wrong_arity, ExecutionLimits::default(), None);
        // The extracted C scalar signature binds arity before the numeric
        // implementation is entered, so this is an ownership-contract refusal.
        assert!(
            matches!(
                result,
                Outcome::Complete(VmExit::Refused {
                    refusal: VmRefusal::IntrinsicOwnershipContract {
                        row: ref actual,
                        ref reason,
                    },
                    ..
                }) if actual == &row
                    && reason == "ownership signature carries 2 executable arguments, FLBC carries 0"
            ),
            "{family} arity refusal: {result:?}"
        );
    }
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "malformed float objects release all children and operands"
    );
    assert!(events.iter().all(|event| {
        event.kind != shadow::EventKind::DoubleRelease
            && event.kind != shadow::EventKind::ForeignPointer
    }));
}

#[test]
fn float_intrinsics_stop_on_budget_or_cancellation_without_publishing_or_leaking() {
    let _guard = lock();
    shadow::enable();
    for (family, binary32) in [("Float", false), ("Float32", true)] {
        let program = float_program(
            &format!("extern:{family}.add"),
            vec![
                float_operand(r(0), binary32, 20.0),
                float_operand(r(1), binary32, 22.0),
            ],
            true,
        );
        // Stop immediately before dispatch, then after result allocation but
        // before Return can publish it. Both sides must reclaim the graph.
        for completed_steps in [2, 3] {
            let exhausted = execute(
                &program,
                ExecutionLimits {
                    max_steps: completed_steps,
                    ..ExecutionLimits::default()
                },
                None,
            );
            assert_eq!(exhausted.authority(), Authority::NonAuthoritative);
            assert!(matches!(
                exhausted,
                Outcome::Inconclusive(ref inconclusive)
                    if matches!(inconclusive.cause,
                        InconclusiveCause::ResourceExhausted { ref usage }
                            if usage.reason == ResourceReason::ExecutionSteps)
            ));
            let polls = Cell::new(0);
            let cancel = || {
                polls.set(polls.get() + 1);
                polls.get() == completed_steps + 1
            };
            let cancelled = execute(&program, ExecutionLimits::default(), Some(&cancel));
            assert_eq!(cancelled.authority(), Authority::NonAuthoritative);
            assert!(matches!(
                cancelled,
                Outcome::Inconclusive(ref inconclusive)
                    if matches!(inconclusive.cause, InconclusiveCause::Cancelled { .. })
            ));
        }
        let recovered = returned(execute(&program, ExecutionLimits::default(), None));
        assert_eq!(float_contents(&recovered.value, binary32), 42.0);
    }
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "float cancellation and exhaustion leave no unpublished box"
    );
    assert!(events.iter().all(|event| {
        event.kind != shadow::EventKind::DoubleRelease
            && event.kind != shadow::EventKind::ForeignPointer
    }));
}

#[test]
fn float_to_string_intrinsics_match_pinned_fixed_decimal_format() {
    let _guard = lock();
    shadow::enable();
    for (family, binary32) in [("Float", false), ("Float32", true)] {
        let row = format!("extern:{family}.toString");
        for (input, expected) in [
            (0.0, "0.000000"),
            (-0.0, "-0.000000"),
            (1.5, "1.500000"),
            (-2.25, "-2.250000"),
            (2.1, "2.100000"),
            (1.0 / 3.0, "0.333333"),
            (1.0e-7, "0.000000"),
            (-1.0e-7, "-0.000000"),
            (f64::INFINITY, "inf"),
            (f64::NEG_INFINITY, "-inf"),
            (f64::NAN, "NaN"),
            // These exact binary fractions put the sixth decimal digit at
            // a tie: decimal rendering rounds to even, unlike Float.round.
            (1.0 / 128.0, "0.007812"),
            (3.0 / 128.0, "0.023438"),
            (-1.0 / 128.0, "-0.007812"),
            (-3.0 / 128.0, "-0.023438"),
        ] {
            let value = run_float(&row, vec![float_operand(r(0), binary32, input)], true);
            assert_eq!(value_kind(&value), ValueKind::String);
            assert_eq!(
                string_contents(&value),
                expected,
                "{family}.toString({input})"
            );
        }
        let smallest = if binary32 {
            f64::from(f32::from_bits(1))
        } else {
            f64::from_bits(1)
        };
        for (input, expected) in [(smallest, "0.000000"), (-smallest, "-0.000000")] {
            let value = run_float(&row, vec![float_operand(r(0), binary32, input)], true);
            assert_eq!(string_contents(&value), expected);
        }
        let payload = if binary32 {
            0xff80_1234_u32.to_ne_bytes().to_vec()
        } else {
            0xfff0_0000_0000_1234_u64.to_ne_bytes().to_vec()
        };
        let value = run_float(&row, vec![boxed_scalar(r(0), payload)], true);
        assert_eq!(
            string_contents(&value),
            "NaN",
            "signed signaling NaN payload is hidden"
        );
    }
    for (binary32, input, expected) in [
        (false, 1.0e20, "100000000000000000000.000000"),
        (true, 1.0e20, "100000002004087734272.000000"),
        (
            true,
            f64::from(f32::MAX),
            "340282346638528859811704183484516925440.000000",
        ),
    ] {
        let row = if binary32 {
            "extern:Float32.toString"
        } else {
            "extern:Float.toString"
        };
        let value = run_float(row, vec![float_operand(r(0), binary32, input)], true);
        assert_eq!(string_contents(&value), expected);
    }
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "numeric String results own and release their ABI allocation"
    );
    assert!(events.iter().all(|event| {
        event.kind != shadow::EventKind::DoubleRelease
            && event.kind != shadow::EventKind::ForeignPointer
    }));
}

#[test]
fn float_to_string_results_compose_with_owned_strings_and_reclaim_stopped_results() {
    let _guard = lock();
    shadow::enable();
    for (family, binary32) in [("Float", false), ("Float32", true)] {
        let row = format!("extern:{family}.toString");
        let program = validated(vec![function_with_callable_result(
            0,
            Vec::new(),
            CallableResultOwnership::Owned,
            4,
            vec![
                float_operand(r(0), binary32, -0.0),
                intrinsic(r(1), &row, vec![r(0)]),
                Instruction::String {
                    dst: r(2),
                    value: " units".to_string(),
                },
                intrinsic(r(3), "extern:String.append", vec![r(1), r(2)]),
                Instruction::Return { src: r(3) },
            ],
        )]);
        let bytes = encode_canonical(&program, CodecLimits::default()).unwrap();
        let decoded = decode_canonical(&bytes, CodecLimits::default()).unwrap();
        let value = returned(execute(&decoded, ExecutionLimits::default(), None));
        assert_eq!(string_contents(&value.value), "-0.000000 units");
        drop(value);

        let single = float_program(&row, vec![float_operand(r(0), binary32, 1.5)], true);
        let exhausted = execute(
            &single,
            ExecutionLimits {
                max_steps: 2,
                ..ExecutionLimits::default()
            },
            None,
        );
        assert!(matches!(
            exhausted,
            Outcome::Inconclusive(ref inconclusive)
                if matches!(inconclusive.cause,
                    InconclusiveCause::ResourceExhausted { ref usage }
                        if usage.reason == ResourceReason::ExecutionSteps)
        ));
        let wrong = float_program(
            &row,
            vec![Instruction::Nat {
                dst: r(0),
                value: 1,
            }],
            true,
        );
        assert!(matches!(
            execute(&wrong, ExecutionLimits::default(), None),
            Outcome::Complete(VmExit::Refused {
                refusal: VmRefusal::TypeMismatch { argument: 0, .. },
                ..
            })
        ));
    }
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "owned String composition and stopped formatting release every object"
    );
    assert!(events.iter().all(|event| {
        event.kind != shadow::EventKind::DoubleRelease
            && event.kind != shadow::EventKind::ForeignPointer
    }));
}

// Array updates deliberately retain an alias to the input across each owned
// extern call. The result tuple makes a shared-input mutation observable.
fn array_updates_program(row: &str, first: Instruction, second: Instruction) -> ValidatedProgram {
    let mut code = vec![
        Instruction::String {
            dst: r(0),
            value: "alpha".into(),
        },
        Instruction::String {
            dst: r(1),
            value: "beta".into(),
        },
        Instruction::String {
            dst: r(2),
            value: "gamma".into(),
        },
        Instruction::Array {
            dst: r(3),
            items: vec![r(0), r(1), r(2)],
        },
        Instruction::Copy {
            dst: r(4),
            src: r(3),
        },
        first,
        second,
    ];
    let arguments = match row {
        "extern:Array.pop" => vec![r(3)],
        "extern:Array.set" | "extern:Array.uset" => vec![r(3), r(5), r(2)],
        _ => vec![r(3), r(5), r(6)],
    };
    code.push(intrinsic(r(7), row, arguments));
    code.push(Instruction::Ctor {
        dst: r(8),
        tag: 0,
        fields: vec![r(4), r(7)],
        scalar_bytes: Vec::new(),
    });
    code.push(Instruction::Return { src: r(8) });
    validated(vec![function(0, 0, 9, code)])
}

fn array_update_strings(array: &Obj) -> Vec<String> {
    let (size, _) = array.array_view();
    (0..size)
        .map(|index| {
            let child = array.array_child(index);
            let (size, _, _, bytes) = child.try_string_view().expect("string array cell");
            String::from_utf8(bytes[..size - 1].to_vec()).expect("UTF-8 cell")
        })
        .collect()
}

#[test]
fn array_updates_preserve_shared_inputs_and_owned_heap_results() {
    let _guard = lock();
    for (row, expected) in [
        ("extern:Array.pop", vec!["alpha", "beta"]),
        ("extern:Array.set", vec!["gamma", "beta", "gamma"]),
        ("extern:Array.uset", vec!["gamma", "beta", "gamma"]),
        ("extern:Array.swap", vec!["gamma", "beta", "alpha"]),
        (
            "extern:Array.swapIfInBounds",
            vec!["gamma", "beta", "alpha"],
        ),
    ] {
        let first = if row == "extern:Array.uset" {
            boxed_scalar(r(5), 0u64.to_ne_bytes().to_vec())
        } else {
            Instruction::Nat {
                dst: r(5),
                value: 0,
            }
        };
        let program = array_updates_program(
            row,
            first,
            Instruction::Nat {
                dst: r(6),
                value: 2,
            },
        );
        let completed = returned(execute(&program, ExecutionLimits::default(), None));
        let original = completed.value.ctor_child(0);
        let updated = completed.value.ctor_child(1);
        assert_eq!(
            array_update_strings(&original),
            ["alpha", "beta", "gamma"],
            "{row}"
        );
        assert_eq!(array_update_strings(&updated), expected, "{row}");
        let survivor = updated.array_child(0);
        drop(completed);
        drop(original);
        drop(updated);
        assert!(
            survivor.try_string_view().is_some(),
            "{row}: dangling returned cell"
        );
        assert_eq!(survivor.header().rc, 1, "{row}: leaked heap reference");
    }
}

#[test]
fn array_updates_refuse_erased_bad_bounds_without_truncating_nats() {
    let _guard = lock();
    for row in ["extern:Array.set", "extern:Array.swap", "extern:Array.uset"] {
        for huge in [false, true] {
            let first = if row == "extern:Array.uset" {
                boxed_scalar(
                    r(5),
                    (if huge { u64::MAX } else { 3u64 }).to_ne_bytes().to_vec(),
                )
            } else if huge {
                Instruction::NatBig {
                    dst: r(5),
                    limbs_le: vec![0, 1],
                }
            } else {
                Instruction::Nat {
                    dst: r(5),
                    value: 3,
                }
            };
            let program = array_updates_program(
                row,
                first,
                Instruction::Nat {
                    dst: r(6),
                    value: 0,
                },
            );
            match execute(&program, ExecutionLimits::default(), None) {
                Outcome::Complete(VmExit::Refused {
                    refusal: VmRefusal::ArrayIndexOutOfBounds { size: 3, .. },
                    ..
                }) => {}
                other => panic!("{row} must refuse invalid bounds: {other:?}"),
            }
        }
    }
}

#[test]
fn array_updates_total_swap_and_empty_pop_preserve_values() {
    let _guard = lock();
    for (first, second) in [(0, 0), (3, 0), (0, 3)] {
        let program = array_updates_program(
            "extern:Array.swapIfInBounds",
            Instruction::Nat {
                dst: r(5),
                value: first,
            },
            Instruction::Nat {
                dst: r(6),
                value: second,
            },
        );
        let completed = returned(execute(&program, ExecutionLimits::default(), None));
        assert_eq!(
            array_update_strings(&completed.value.ctor_child(1)),
            ["alpha", "beta", "gamma"]
        );
    }
    let program = array_updates_program(
        "extern:Array.swapIfInBounds",
        Instruction::NatBig {
            dst: r(5),
            limbs_le: vec![0, 1],
        },
        Instruction::Nat {
            dst: r(6),
            value: 0,
        },
    );
    let completed = returned(execute(&program, ExecutionLimits::default(), None));
    assert_eq!(
        array_update_strings(&completed.value.ctor_child(1)),
        ["alpha", "beta", "gamma"]
    );
    let empty = validated(vec![function(
        0,
        0,
        2,
        vec![
            Instruction::Array {
                dst: r(0),
                items: Vec::new(),
            },
            intrinsic(r(1), "extern:Array.pop", vec![r(0)]),
            Instruction::Return { src: r(1) },
        ],
    )]);
    assert_eq!(
        returned(execute(&empty, ExecutionLimits::default(), None))
            .value
            .array_view()
            .0,
        0
    );
}

#[test]
fn array_updates_swap_covers_every_index_pair() {
    let _guard = lock();
    for first in 0..3 {
        for second in 0..3 {
            let program = array_updates_program(
                "extern:Array.swap",
                Instruction::Nat {
                    dst: r(5),
                    value: first,
                },
                Instruction::Nat {
                    dst: r(6),
                    value: second,
                },
            );
            let first_run = returned(execute(&program, ExecutionLimits::default(), None));
            let mut expected = vec!["alpha", "beta", "gamma"];
            expected.swap(first as usize, second as usize);
            let actual = array_update_strings(&first_run.value.ctor_child(1));
            assert_eq!(actual, expected);
        }
    }
}

#[test]
fn array_construction_roundtrip_retains_order_aliases_and_payload_lifetimes() {
    let _guard = lock();
    let program = validated(vec![function(
        0,
        0,
        9,
        vec![
            Instruction::String {
                dst: r(0),
                value: "first".into(),
            },
            Instruction::String {
                dst: r(1),
                value: "second".into(),
            },
            Instruction::Array {
                dst: r(2),
                items: vec![r(0), r(1), r(0)],
            },
            Instruction::Copy {
                dst: r(3),
                src: r(2),
            },
            intrinsic(r(4), "extern:Array.toList", vec![r(2)]),
            Instruction::Copy {
                dst: r(5),
                src: r(4),
            },
            intrinsic(r(6), "extern:Array.mk", vec![r(4)]),
            Instruction::Ctor {
                dst: r(7),
                tag: 0,
                fields: vec![r(3), r(5), r(6)],
                scalar_bytes: Vec::new(),
            },
            Instruction::Return { src: r(7) },
        ],
    )]);
    let completed = returned(execute(&program, ExecutionLimits::default(), None));
    let original = completed.value.ctor_child(0);
    let list = completed.value.ctor_child(1);
    let rebuilt = completed.value.ctor_child(2);
    assert_eq!(
        array_update_strings(&original),
        ["first", "second", "first"]
    );
    assert_eq!(array_update_strings(&rebuilt), ["first", "second", "first"]);
    let mut cursor = list.clone_ref();
    let mut count = 0;
    while cursor.header().tag == 1 {
        assert_eq!(cursor.header().tag, 1);
        assert_eq!(cursor.header().other, 2);
        let child = cursor.ctor_child(0);
        assert_eq!(
            child.identity_token(),
            original.array_child(count).identity_token()
        );
        cursor = cursor.ctor_child(1);
        count += 1;
    }
    assert!(!cursor.is_scalar());
    assert_eq!(cursor.header().tag, 0);
    assert_eq!(cursor.header().other, 0);
    assert_eq!(count, 3);
    let survivor = rebuilt.array_child(0);
    drop(completed);
    drop(original);
    drop(list);
    drop(rebuilt);
    assert!(survivor.try_string_view().is_some());
    assert_eq!(survivor.header().rc, 1);
}

#[test]
fn array_construction_empty_roundtrip_uses_compiled_nil_for_both_input_shapes() {
    let _guard = lock();
    for nil in [
        Instruction::Nat {
            dst: r(0),
            value: 0,
        },
        Instruction::Ctor {
            dst: r(0),
            tag: 0,
            fields: Vec::new(),
            scalar_bytes: Vec::new(),
        },
    ] {
        let program = validated(vec![function_with_callable_result(
            0,
            Vec::new(),
            CallableResultOwnership::Owned,
            3,
            vec![
                nil,
                intrinsic(r(1), "extern:Array.mk", vec![r(0)]),
                intrinsic(r(2), "extern:Array.toList", vec![r(1)]),
                Instruction::Return { src: r(2) },
            ],
        )]);
        let completed = returned(execute(&program, ExecutionLimits::default(), None));
        assert!(!completed.value.is_scalar());
        assert_eq!(completed.value.header().tag, 0);
        assert_eq!(completed.value.header().other, 0);
    }
}

#[test]
fn array_construction_rejects_malformed_lists_without_publishing_a_prefix() {
    let _guard = lock();
    for malformed in [
        Instruction::Nat {
            dst: r(1),
            value: 1,
        },
        Instruction::Ctor {
            dst: r(1),
            tag: 0,
            fields: vec![r(0), r(0)],
            scalar_bytes: Vec::new(),
        },
        Instruction::Ctor {
            dst: r(1),
            tag: 1,
            fields: vec![r(0)],
            scalar_bytes: Vec::new(),
        },
        Instruction::Ctor {
            dst: r(1),
            tag: 1,
            fields: vec![r(0), r(0), r(0)],
            scalar_bytes: Vec::new(),
        },
        Instruction::String {
            dst: r(1),
            value: "not a list".into(),
        },
    ] {
        let program = validated(vec![function(
            0,
            0,
            4,
            vec![
                Instruction::Nat {
                    dst: r(0),
                    value: 0,
                },
                malformed,
                // A valid cons preceding a bad tail must not be accepted either.
                Instruction::Ctor {
                    dst: r(2),
                    tag: 1,
                    fields: vec![r(0), r(1)],
                    scalar_bytes: Vec::new(),
                },
                intrinsic(r(3), "extern:Array.mk", vec![r(2)]),
                Instruction::Return { src: r(3) },
            ],
        )]);
        match execute(&program, ExecutionLimits::default(), None) {
            Outcome::Complete(VmExit::Refused {
                refusal: VmRefusal::InvalidCtorObject,
                ..
            }) => {}
            other => panic!("malformed list must refuse: {other:?}"),
        }
    }
}

#[test]
fn array_construction_walks_long_lists_without_host_recursion() {
    let _guard = lock();
    let mut code = vec![
        Instruction::String {
            dst: r(0),
            value: "payload".into(),
        },
        Instruction::Nat {
            dst: r(1),
            value: 0,
        },
    ];
    for _ in 0..10_000 {
        code.push(Instruction::Ctor {
            dst: r(1),
            tag: 1,
            fields: vec![r(0), r(1)],
            scalar_bytes: Vec::new(),
        });
    }
    code.extend([
        intrinsic(r(2), "extern:Array.mk", vec![r(1)]),
        intrinsic(r(3), "extern:Array.toList", vec![r(2)]),
        intrinsic(r(4), "extern:Array.mk", vec![r(3)]),
        intrinsic(r(5), "extern:Array.size", vec![r(4)]),
        Instruction::Return { src: r(5) },
    ]);
    let program = validated(vec![function_with_callable_result(
        0,
        Vec::new(),
        CallableResultOwnership::OwnedOrScalar,
        6,
        code,
    )]);
    assert_eq!(
        returned(execute(&program, ExecutionLimits::default(), None))
            .value
            .unbox(),
        10_000
    );
}

#[test]
fn array_construction_empty_hints_validate_nats_without_unbounded_allocation() {
    let _guard = lock();
    for row in ["extern:Array.emptyWithCapacity", "extern:Array.mkEmpty"] {
        for huge in [false, true] {
            let hint = if huge {
                Instruction::NatBig {
                    dst: r(0),
                    limbs_le: vec![0, 1],
                }
            } else {
                Instruction::Nat {
                    dst: r(0),
                    value: 16,
                }
            };
            let program = validated(vec![function(
                0,
                0,
                2,
                vec![
                    hint,
                    intrinsic(r(1), row, vec![r(0)]),
                    Instruction::Return { src: r(1) },
                ],
            )]);
            assert_eq!(
                returned(execute(&program, ExecutionLimits::default(), None))
                    .value
                    .array_view()
                    .0,
                0
            );
        }
        let program = validated(vec![function(
            0,
            0,
            2,
            vec![
                Instruction::String {
                    dst: r(0),
                    value: "bad hint".into(),
                },
                intrinsic(r(1), row, vec![r(0)]),
                Instruction::Return { src: r(1) },
            ],
        )]);
        match execute(&program, ExecutionLimits::default(), None) {
            Outcome::Complete(VmExit::Refused {
                refusal: VmRefusal::TypeMismatch { .. },
                ..
            }) => {}
            other => panic!("{row}: bad hint was not refused: {other:?}"),
        }
    }
}

fn nat_pow_mod_program(arguments: [&[u64]; 3]) -> ValidatedProgram {
    let mut code = Vec::new();
    for (index, limbs) in arguments.into_iter().enumerate() {
        let dst = r(index as u16);
        code.push(match limbs {
            [] => Instruction::Nat { dst, value: 0 },
            [value] if *value <= (usize::MAX >> 1) as u64 => {
                Instruction::Nat { dst, value: *value }
            }
            _ => Instruction::NatBig {
                dst,
                limbs_le: limbs.to_vec(),
            },
        });
    }
    code.push(intrinsic(r(3), "extern:Nat.powMod", vec![r(0), r(1), r(2)]));
    code.push(Instruction::Return { src: r(3) });
    validated(vec![function(0, 0, 4, code)])
}

#[test]
fn nat_pow_mod_executes_zero_moduli_and_arbitrary_width_operands_through_replay() {
    let _guard = lock();
    let cases: &[([&[u64]; 3], &[u64])] = &[
        ([&[3], &[4], &[5]], &[1]),
        ([&[2], &[10], &[1000]], &[24]),
        ([&[3], &[4], &[]], &[81]),
        ([&[], &[], &[]], &[1]),
        ([&[], &[], &[1]], &[]),
        ([&[7], &[], &[5]], &[1]),
        ([&[], &[0, 0, 1], &[]], &[]),
        ([&[1], &[0, 0, 1], &[]], &[1]),
        ([&[3], &[0, 0, 1], &[1]], &[]),
        ([&[2], &[0, 1], &[97]], &[61]),
        ([&[3], &[5, 1], &[7]], &[6]),
        ([&[3], &[0, 0, 1], &[97]], &[61]),
        ([&[5, 1], &[2], &[3, 1]], &[4]),
        (
            [&[3, 1 << 16], &[5, 0, 1], &[7, 1 << 16]],
            &[0x423a_de20_511b_68bb, 0x2212],
        ),
        (
            [&[3], &[80], &[]],
            &[0x3cea_5978_9c79_d441, 0x6f32_f1ef_8b18_a2bc],
        ),
    ];
    for &(arguments, expected) in cases {
        let program = nat_pow_mod_program(arguments);
        let encoded = encode_canonical(&program, CodecLimits::default()).unwrap();
        let replay = decode_canonical(&encoded, CodecLimits::default()).unwrap();
        assert_eq!(
            encode_canonical(&replay, CodecLimits::default()).unwrap(),
            encoded
        );
        for program in [&program, &replay] {
            // All intermediate powers remain small even for a 129-bit exponent.
            let completed = returned(execute(
                program,
                ExecutionLimits {
                    max_nat_magnitude_bytes: 32,
                    ..ExecutionLimits::default()
                },
                None,
            ));
            assert_eq!(nat_limbs(&completed.value), expected, "{arguments:?}");
            assert_eq!(completed.usage.steps, completed.usage.system_polls);
        }
    }
}

#[test]
fn nat_pow_mod_charges_intermediate_magnitude_and_reclaims_failed_powers() {
    let _guard = lock();
    shadow::enable();
    let growing = nat_pow_mod_program([&[3], &[80], &[]]);
    let square = nat_pow_mod_program([&[3, 1 << 16], &[2], &[7, 1 << 16]]);
    for (program, allowed, observed) in [(&growing, 8, 16), (&square, 16, 24)] {
        let stopped = execute(
            program,
            ExecutionLimits {
                max_nat_magnitude_bytes: allowed,
                ..ExecutionLimits::default()
            },
            None,
        );
        assert_eq!(stopped.authority(), Authority::NonAuthoritative);
        assert!(matches!(
            stopped,
            Outcome::Inconclusive(ref reason)
                if matches!(
                    reason.cause,
                    InconclusiveCause::ResourceExhausted { ref usage }
                        if usage.allowed == allowed && usage.observed == observed
                            && usage.reason == ResourceReason::Memory { limit_bytes: allowed }
                )
        ));
    }
    let impossible = nat_pow_mod_program([&[2], &[0, 1], &[]]);
    let stopped = execute(
        &impossible,
        ExecutionLimits {
            max_steps: 4,
            max_nat_magnitude_bytes: 16,
            ..ExecutionLimits::default()
        },
        None,
    );
    assert!(
        matches!(
            stopped,
            Outcome::Inconclusive(ref reason)
                if matches!(
                    reason.cause,
                    InconclusiveCause::ResourceExhausted { ref usage }
                        if usage.reason == ResourceReason::Memory { limit_bytes: 16 }
                            && usage.allowed == 16 && usage.observed > 16
                )
        ),
        "a provably oversized zero-modulus power stops before its first multiply"
    );
    let recovered = returned(execute(&growing, ExecutionLimits::default(), None));
    assert_eq!(
        nat_limbs(&recovered.value),
        vec![0x3cea_5978_9c79_d441, 0x6f32_f1ef_8b18_a2bc]
    );
    drop(recovered);
    // A huge ordinary power is never constructed on the positive-modulus path.
    let bounded = nat_pow_mod_program([&[3], &[1_000_000], &[5]]);
    let completed = returned(execute(
        &bounded,
        ExecutionLimits {
            max_nat_magnitude_bytes: 0,
            ..ExecutionLimits::default()
        },
        None,
    ));
    assert_eq!(completed.value.unbox(), 1);
    drop(completed);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "failed and recovered modular powers retain no mpz");
    assert!(events.iter().all(|event| {
        event.kind != shadow::EventKind::DoubleRelease
            && event.kind != shadow::EventKind::ForeignPointer
    }));
}

#[test]
fn nat_pow_mod_polls_and_charges_work_inside_the_intrinsic_with_cached_retry() {
    let _guard = lock();
    shadow::enable();
    let program = nat_pow_mod_program([&[2], &[0, 1], &[97]]);
    let stopped = execute(
        &program,
        ExecutionLimits {
            max_steps: 8,
            ..ExecutionLimits::default()
        },
        None,
    );
    assert_eq!(stopped.authority(), Authority::NonAuthoritative);
    assert!(matches!(
        stopped,
        Outcome::Inconclusive(ref reason)
            if matches!(
                reason.cause,
                InconclusiveCause::ResourceExhausted { ref usage }
                    if usage.reason == ResourceReason::ExecutionSteps
                        && usage.allowed == 8 && usage.observed == 9
            )
    ));
    let polls = Cell::new(0);
    let cancel = || {
        polls.set(polls.get() + 1);
        polls.get() == 9
    };
    let stopped = execute(&program, ExecutionLimits::default(), Some(&cancel));
    assert_eq!(stopped.authority(), Authority::NonAuthoritative);
    assert!(matches!(
        stopped,
        Outcome::Inconclusive(ref reason)
            if matches!(
                &reason.cause,
                InconclusiveCause::Cancelled { at } if at.text().contains("pc 3")
            )
    ));
    assert_eq!(
        polls.get(),
        9,
        "cancellation happens within the one native call"
    );
    let completed = returned(execute(&program, ExecutionLimits::default(), None));
    let expected_usage = completed.usage;
    assert_eq!(completed.value.unbox(), 61);
    assert!(expected_usage.steps > 5, "native arithmetic consumes work");
    drop(completed);
    let mut caches = InlineCaches::try_new(8).unwrap();
    for _ in 0..2 {
        let completed = returned(execute_cached(
            &program,
            ExecutionLimits::default(),
            None,
            cache_context(7, 11, Mode::Faithful),
            &mut caches,
        ));
        assert_eq!(completed.value.unbox(), 61);
        assert_eq!(completed.usage, expected_usage);
    }
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "interrupting native work releases unpublished values"
    );
    assert!(events.iter().all(|event| {
        event.kind != shadow::EventKind::DoubleRelease
            && event.kind != shadow::EventKind::ForeignPointer
    }));
}

#[test]
fn nat_pow_mod_validates_all_operands_before_zero_and_unit_shortcuts() {
    let _guard = lock();
    for invalid in 0..3 {
        let mut code = vec![
            Instruction::Nat {
                dst: r(0),
                value: 0,
            },
            Instruction::Nat {
                dst: r(1),
                value: 0,
            },
            Instruction::Nat {
                dst: r(2),
                value: 1,
            },
        ];
        code[invalid] = Instruction::String {
            dst: r(invalid as u16),
            value: "not a natural".to_owned(),
        };
        code.push(intrinsic(r(3), "extern:Nat.powMod", vec![r(0), r(1), r(2)]));
        code.push(Instruction::Return { src: r(3) });
        let program = validated(vec![function(0, 0, 4, code)]);
        assert!(matches!(
            execute(&program, ExecutionLimits::default(), None),
            Outcome::Complete(VmExit::Refused {
                refusal: VmRefusal::TypeMismatch { argument, .. },
                ..
            }) if argument == invalid
        ));
    }
}
