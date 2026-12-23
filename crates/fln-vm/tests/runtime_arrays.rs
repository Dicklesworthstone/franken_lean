//! Native Array and ByteArray operations through generated ABI contracts,
//! ownership insertion and canonical FLBC replay.
#![forbid(unsafe_code)]

use fln_comp::flbc::{
    self, ArgumentOwnership as A, CallableResultOwnership as C, CodecLimits, Function, FunctionId,
    Instruction as I, OwnershipLimits, Pc, Program, Register, ResultOwnership as R,
    ValidatedProgram,
};
use fln_core::diag::ResourceReason;
use fln_core::outcome::{Authority, InconclusiveCause, Outcome};
use fln_rt::obj::{Obj, StdoutCapture, StdoutCaptureError, shadow};
use fln_vm::extern_row::{ArgumentOwnership as CA, Ownership, ResultOwnership as CR};
use fln_vm::extern_table_generated::EXTERN_ROWS;
use fln_vm::interpreter::{
    CancellationProbe, ExecutionLimits, VmExit, VmRefusal, execute, execute_function,
};
use std::cell::Cell;
use std::io::Write;
use std::process::{Command, Stdio};
use std::sync::Mutex;

const OUTPUT_LIMIT: u64 = 16 * 1024 * 1024;
const BOUNDS_MESSAGE: &[u8] = b"Error: index out of bounds\n";
static TEST_LOCK: Mutex<()> = Mutex::new(());

const fn r(index: u16) -> Register {
    Register::new(index)
}
fn nat(dst: u16, value: u64) -> I {
    if value <= (usize::MAX >> 1) as u64 {
        I::Nat { dst: r(dst), value }
    } else {
        I::NatBig {
            dst: r(dst),
            limbs_le: vec![value],
        }
    }
}
fn huge(dst: u16) -> I {
    I::NatBig {
        dst: r(dst),
        limbs_le: vec![0, 0, 1],
    }
}
fn string(dst: u16, value: &str) -> I {
    I::String {
        dst: r(dst),
        value: value.to_owned(),
    }
}
fn array(dst: u16, items: &[u16]) -> I {
    I::Array {
        dst: r(dst),
        items: items.iter().copied().map(r).collect(),
    }
}
fn call(dst: u16, name: &str, args: &[u16]) -> I {
    let row = EXTERN_ROWS.iter().find(|row| row.id == name).unwrap();
    let ownership = Ownership::parse(row.ownership).unwrap();
    I::Intrinsic {
        dst: r(dst),
        row: name.to_owned(),
        args: args.iter().copied().map(r).collect(),
        argument_ownership: ownership
            .argument_ownership(args.len())
            .unwrap()
            .into_iter()
            .map(|argument| match argument {
                CA::Borrowed => A::Borrowed,
                CA::Owned => A::Owned,
                CA::Unique => A::Unique,
                CA::Scalar => A::Scalar,
            })
            .collect(),
        result_ownership: match ownership.result_ownership().unwrap() {
            CR::Borrowed => R::Borrowed,
            CR::Owned => R::Owned,
            CR::Scalar => R::Scalar,
            CR::RawObject => R::RawObject,
        },
    }
}
fn byte_input(bytes: &[u8]) -> Vec<I> {
    let mut code = Vec::new();
    let mut items = Vec::new();
    for (index, byte) in bytes.iter().enumerate() {
        let register = 16 + u16::try_from(index).unwrap();
        code.push(nat(register, u64::from(*byte)));
        items.push(register);
    }
    code.extend([array(0, &items), call(1, "extern:ByteArray.mk", &[0])]);
    code
}
fn replay(code: Vec<I>, owned: bool) -> ValidatedProgram {
    let program = flbc::validate(Program::new(
        FunctionId::new(0),
        vec![Function {
            id: FunctionId::new(0),
            arity: 0,
            parameter_ownership: vec![],
            result_ownership: C::Erased,
            register_count: 64,
            code,
        }],
    ))
    .unwrap();
    canonical(program, owned)
}
fn canonical(mut program: ValidatedProgram, owned: bool) -> ValidatedProgram {
    if owned {
        let candidate = flbc::insert_ownership(&program, OwnershipLimits::default()).unwrap();
        flbc::validate_ownership_candidate(
            &program,
            candidate.program().clone(),
            candidate.witness().clone(),
            OwnershipLimits::default(),
        )
        .unwrap();
        program = candidate.program().clone();
    }
    let bytes = flbc::encode_canonical(&program, CodecLimits::default()).unwrap();
    let decoded = flbc::decode_canonical(&bytes, CodecLimits::default()).unwrap();
    assert_eq!(
        flbc::encode_canonical(&decoded, CodecLimits::default()).unwrap(),
        bytes
    );
    decoded
}
fn owned_function(arity: u16, code: Vec<I>, owned: bool) -> ValidatedProgram {
    let program = flbc::validate(Program::new(
        FunctionId::new(0),
        vec![
            Function {
                id: FunctionId::new(0),
                arity: 0,
                parameter_ownership: vec![],
                result_ownership: C::Scalar,
                register_count: 1,
                code: vec![nat(0, 0), I::Return { src: r(0) }],
            },
            Function {
                id: FunctionId::new(1),
                arity,
                parameter_ownership: vec![A::Owned; usize::from(arity)],
                result_ownership: C::Owned,
                register_count: 64,
                code,
            },
        ],
    ))
    .unwrap();
    canonical(program, owned)
}
fn returned_function(program: &ValidatedProgram, arguments: Vec<Obj>) -> Obj {
    match execute_function(
        program,
        FunctionId::new(1),
        arguments,
        ExecutionLimits::default(),
        None,
    ) {
        Outcome::Complete(VmExit::Returned(result)) => result.value,
        other => panic!("expected native owned array result: {other:?}"),
    }
}
fn returned(program: &ValidatedProgram) -> Obj {
    match execute(program, ExecutionLimits::default(), None) {
        Outcome::Complete(VmExit::Returned(result)) => result.value,
        other => panic!("expected native array result: {other:?}"),
    }
}
fn text(value: &Obj) -> String {
    let (size, _, _, bytes) = value.try_string_view().unwrap();
    String::from_utf8(bytes[..size - 1].to_vec()).unwrap()
}
fn bytes(value: &Obj) -> Vec<u8> {
    value.try_borrow_sarray_view().unwrap().3.to_vec()
}
fn clean_shadow() {
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "native arrays and stops retain no ABI objects");
    assert!(events.iter().all(|event| !matches!(
        event.kind,
        shadow::EventKind::DoubleRelease | shadow::EventKind::ForeignPointer
    )));
}

#[test]
fn generated_byte_array_updates_reuse_unique_storage_and_copy_shared_snapshots() {
    let _guard = TEST_LOCK.lock().unwrap();
    shadow::enable();
    for owned in [false, true] {
        for row in [
            "extern:ByteArray.set",
            "extern:ByteArray.set!",
            "extern:ByteArray.uset",
        ] {
            let mut code = Vec::new();
            for index in 0..64 {
                code.push(nat(1, index));
                if row.ends_with("uset") {
                    code.push(call(1, "extern:USize.ofNat", &[1]));
                }
                code.extend([nat(2, (index * 7) % 256), call(0, row, &[0, 1, 2])]);
            }
            code.push(I::Return { src: r(0) });
            let program = owned_function(1, code, owned);
            for shared in [false, true] {
                let input = Obj::mk_sarray(1, &[0; 64]);
                let identity = input.identity_token();
                let snapshot = shared.then(|| input.clone_ref());
                let result = returned_function(&program, vec![input]);
                assert_eq!(result.identity_token() == identity, !shared, "{row}");
                assert_eq!(
                    bytes(&result),
                    (0..64).map(|i| (i * 7) as u8).collect::<Vec<_>>()
                );
                if let Some(snapshot) = snapshot {
                    assert_eq!(bytes(&snapshot), [0; 64]);
                }
            }
        }
    }
    clean_shadow();
}

#[test]
fn generated_byte_array_slice_copy_preserves_borrows_overlap_and_native_capacity() {
    let _guard = TEST_LOCK.lock().unwrap();
    shadow::enable();
    for owned in [false, true] {
        for exact in [false, true] {
            let program = owned_function(
                2,
                vec![
                    nat(2, 0),
                    huge(3),
                    huge(4),
                    nat(5, u64::from(exact)),
                    call(6, "extern:ByteArray.copySlice", &[0, 2, 1, 3, 4, 5]),
                    I::Return { src: r(6) },
                ],
                owned,
            );
            let source = Obj::mk_sarray(1, b"ABCDE");
            let source_snapshot = source.clone_ref();
            let destination = Obj::mk_sarray(1, b"x");
            let snapshot = destination.clone_ref();
            let result = returned_function(&program, vec![source, destination]);
            assert_eq!(bytes(&result), b"xABCDE");
            assert_eq!(
                result.try_borrow_sarray_view().unwrap().2,
                if exact { 6 } else { 12 }
            );
            assert_eq!(bytes(&snapshot), b"x");
            assert_eq!(bytes(&source_snapshot), b"ABCDE");
        }
        let overlap = owned_function(
            1,
            vec![
                nat(1, 0),
                nat(2, 1),
                nat(3, 4),
                nat(4, 0),
                call(5, "extern:ByteArray.copySlice", &[0, 1, 0, 2, 3, 4]),
                I::Return { src: r(5) },
            ],
            owned,
        );
        let input = Obj::mk_sarray(1, b"ABCDE");
        let snapshot = input.clone_ref();
        let result = returned_function(&overlap, vec![input]);
        assert_eq!(bytes(&result), b"AABCD");
        assert_eq!(bytes(&snapshot), b"ABCDE");
        assert_ne!(result.identity_token(), snapshot.identity_token());
    }
    clean_shadow();
}

#[test]
fn replicate_retains_heap_values_and_set_preserves_shared_snapshots() {
    let _guard = TEST_LOCK.lock().unwrap();
    shadow::enable();
    for owned in [false, true] {
        let program = replay(
            vec![
                string(0, "payload λ"),
                nat(1, 3),
                I::Copy {
                    dst: r(10),
                    src: r(0),
                },
                call(2, "extern:Array.replicate", &[1, 0]),
                I::Copy {
                    dst: r(11),
                    src: r(2),
                },
                string(3, "changed"),
                nat(4, 1),
                call(5, "extern:Array.set!", &[2, 4, 3]),
                call(6, "extern:Array.getInternalBorrowed", &[5, 4]),
                nat(7, 0),
                call(8, "extern:Array.getInternal", &[11, 7]),
                array(9, &[10, 11, 5, 6, 8]),
                I::Return { src: r(9) },
            ],
            owned,
        );
        let value = returned(&program);
        let original = value.array_child(1);
        let updated = value.array_child(2);
        assert_eq!(original.array_view().0, 3);
        assert_eq!(updated.array_view().0, 3);
        assert_ne!(original.identity_token(), updated.identity_token());
        for index in 0..3 {
            assert_eq!(text(&original.array_child(index)), "payload λ");
            assert_eq!(
                text(&updated.array_child(index)),
                if index == 1 { "changed" } else { "payload λ" }
            );
        }
        assert_eq!(text(&value.array_child(3)), "changed");
        assert_eq!(text(&value.array_child(4)), "payload λ");
        assert_eq!(
            value.array_child(0).identity_token(),
            original.array_child(2).identity_token()
        );
        drop((original, updated, value));
        let empty = replay(
            vec![
                nat(0, 0),
                string(1, "unused payload"),
                call(2, "extern:Array.replicate", &[0, 1]),
                I::Return { src: r(2) },
            ],
            owned,
        );
        assert_eq!(returned(&empty).array_view().0, 0);
    }
    clean_shadow();
}

#[test]
fn boxed_usize_composes_with_array_reads_and_copy_on_write_updates() {
    let _guard = TEST_LOCK.lock().unwrap();
    shadow::enable();
    for owned in [false, true] {
        let program = replay(
            vec![
                string(0, "zero"),
                string(1, "one"),
                array(2, &[0, 1]),
                call(3, "extern:Array.usize", &[2]),
                nat(4, 1),
                call(5, "extern:USize.ofNat", &[4]),
                call(6, "extern:Array.uget", &[2, 5]),
                call(7, "extern:Array.ugetBorrowed", &[2, 5]),
                I::Copy {
                    dst: r(11),
                    src: r(2),
                },
                string(8, "new"),
                call(9, "extern:Array.uset", &[2, 5, 8]),
                array(10, &[11, 3, 6, 7, 9]),
                I::Return { src: r(10) },
            ],
            owned,
        );
        let value = returned(&program);
        assert_eq!(value.array_child(1).try_ctor_scalar_u64(0), Some(2));
        assert_eq!(text(&value.array_child(2)), "one");
        assert_eq!(text(&value.array_child(3)), "one");
        assert_eq!(text(&value.array_child(0).array_child(1)), "one");
        assert_eq!(text(&value.array_child(4).array_child(1)), "new");
        drop(value);
        for row in ["extern:Array.uget", "extern:Array.ugetBorrowed"] {
            let program = replay(
                vec![
                    string(0, "only"),
                    array(1, &[0]),
                    nat(2, u64::MAX),
                    call(3, "extern:USize.ofNat", &[2]),
                    call(4, row, &[1, 3]),
                    I::Return { src: r(4) },
                ],
                owned,
            );
            assert!(matches!(
                execute(&program, ExecutionLimits::default(), None),
                Outcome::Complete(VmExit::Refused {
                    refusal: VmRefusal::ArrayIndexOutOfBounds {
                        index: usize::MAX,
                        size: 1
                    },
                    ..
                })
            ));
        }
    }
    clean_shadow();
}

#[test]
fn boxed_usize_composes_with_byte_array_reads_and_updates() {
    let _guard = TEST_LOCK.lock().unwrap();
    shadow::enable();
    for owned in [false, true] {
        let mut code = byte_input(&[0, 128, 255]);
        code.extend([
            call(2, "extern:ByteArray.usize", &[1]),
            nat(3, 1),
            call(4, "extern:USize.ofNat", &[3]),
            call(5, "extern:ByteArray.uget", &[1, 4]),
            I::Copy {
                dst: r(9),
                src: r(1),
            },
            nat(6, 42),
            call(7, "extern:ByteArray.uset", &[1, 4, 6]),
            array(8, &[9, 2, 5, 7]),
            I::Return { src: r(8) },
        ]);
        let value = returned(&replay(code, owned));
        assert_eq!(bytes(&value.array_child(0)), [0, 128, 255]);
        assert_eq!(value.array_child(1).try_ctor_scalar_u64(0), Some(3));
        assert_eq!(value.array_child(2).unbox(), 128);
        assert_eq!(bytes(&value.array_child(3)), [0, 42, 255]);
        drop(value);
        for row in ["extern:ByteArray.uget", "extern:ByteArray.uset"] {
            let mut code = byte_input(&[17]);
            code.extend([
                nat(2, u64::MAX),
                call(3, "extern:USize.ofNat", &[2]),
                nat(4, 19),
            ]);
            code.push(call(
                5,
                row,
                if row.ends_with("uset") {
                    &[1, 3, 4]
                } else {
                    &[1, 3]
                },
            ));
            code.push(I::Return { src: r(5) });
            assert!(matches!(
                execute(&replay(code, owned), ExecutionLimits::default(), None),
                Outcome::Complete(VmExit::Refused {
                    refusal: VmRefusal::ArrayIndexOutOfBounds {
                        index: usize::MAX,
                        size: 1
                    },
                    ..
                })
            ));
        }
    }
    clean_shadow();
}

#[test]
fn byte_array_bang_fallbacks_do_not_accept_invalid_proof_bearing_indices() {
    let _guard = TEST_LOCK.lock().unwrap();
    shadow::enable();
    for owned in [false, true] {
        for (index, expected, updated) in [
            (nat(2, 1), 255, vec![7, 42]),
            (nat(2, 2), 0, vec![7, 255]),
            (huge(2), 0, vec![7, 255]),
        ] {
            let mut code = byte_input(&[7, 255]);
            code.extend([
                index,
                call(3, "extern:ByteArray.get!", &[1, 2]),
                I::Copy {
                    dst: r(7),
                    src: r(1),
                },
                nat(4, 42),
                call(5, "extern:ByteArray.set!", &[1, 2, 4]),
                array(6, &[7, 3, 5]),
                I::Return { src: r(6) },
            ]);
            let value = returned(&replay(code, owned));
            assert_eq!(bytes(&value.array_child(0)), [7, 255]);
            assert_eq!(value.array_child(1).unbox(), expected);
            assert_eq!(bytes(&value.array_child(2)), updated);
        }
        for row in ["extern:ByteArray.get", "extern:ByteArray.set"] {
            for index in [nat(2, 2), huge(2)] {
                let mut code = byte_input(&[7, 255]);
                code.extend([index, nat(3, 42)]);
                code.push(call(
                    4,
                    row,
                    if row.ends_with("set") {
                        &[1, 2, 3]
                    } else {
                        &[1, 2]
                    },
                ));
                code.push(I::Return { src: r(4) });
                assert!(matches!(
                    execute(&replay(code, owned), ExecutionLimits::default(), None),
                    Outcome::Complete(VmExit::Refused {
                        refusal: VmRefusal::ArrayIndexOutOfBounds { size: 2, .. },
                        ..
                    })
                ));
            }
        }
    }
    clean_shadow();
}

#[test]
fn array_bounds_recovery_preserves_values_and_respects_diagnostic_budget() {
    const CHILD: &str = "FLN_ARRAY_BOUNDS_TEST";
    if std::env::var_os(CHILD).is_none() {
        let output = Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "array_bounds_recovery_preserves_values_and_respects_diagnostic_budget",
                "--nocapture",
                "--test-threads=1",
            ])
            .env(CHILD, "1")
            .env("RUST_BACKTRACE", "0")
            .env("LEAN_BACKTRACE", "0")
            .env_remove("LEAN_ABORT_ON_PANIC")
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(output.stderr.is_empty());
        return;
    }
    for owned in [false, true] {
        for row in [
            "extern:Array.get!Internal",
            "extern:Array.get!InternalBorrowed",
            "extern:Array.set!",
        ] {
            for index in [nat(2, 1), huge(2)] {
                let args = if row.ends_with("set!") {
                    [1, 2, 0]
                } else {
                    [0, 1, 2]
                };
                let program = replay(
                    vec![
                        string(0, "default or replacement"),
                        array(1, &[]),
                        I::Copy {
                            dst: r(5),
                            src: r(0),
                        },
                        I::Copy {
                            dst: r(6),
                            src: r(1),
                        },
                        index,
                        call(3, row, &args),
                        array(4, &[5, 6, 3]),
                        I::Return { src: r(4) },
                    ],
                    owned,
                );
                let limit = BOUNDS_MESSAGE.len() - 1;
                let capture = StdoutCapture::begin_isolated(limit, true).unwrap();
                let stopped = execute(&program, ExecutionLimits::default(), None);
                assert_eq!(stopped.authority(), Authority::NonAuthoritative);
                assert!(matches!(stopped, Outcome::Inconclusive(_)));
                let captured = capture.finish();
                assert!(captured.bytes.is_empty());
                assert_eq!(
                    captured.error,
                    Some(StdoutCaptureError::Limit {
                        limit,
                        requested: BOUNDS_MESSAGE.len()
                    })
                );
                let capture = StdoutCapture::begin_isolated(BOUNDS_MESSAGE.len(), true).unwrap();
                let value = returned(&program);
                assert_eq!(text(&value.array_child(0)), "default or replacement");
                assert_eq!(value.array_child(1).array_view().0, 0);
                if row.ends_with("set!") {
                    assert_eq!(
                        value.array_child(1).identity_token(),
                        value.array_child(2).identity_token()
                    );
                } else {
                    assert_eq!(text(&value.array_child(2)), "default or replacement");
                    assert_eq!(
                        value.array_child(0).identity_token(),
                        value.array_child(2).identity_token()
                    );
                }
                let captured = capture.finish();
                assert_eq!(captured.error, None);
                assert_eq!(captured.bytes, BOUNDS_MESSAGE);
            }
        }
    }
}

#[test]
fn replicate_resource_limits_and_execution_stops_publish_no_partial_array() {
    let _guard = TEST_LOCK.lock().unwrap();
    shadow::enable();
    let slots = OUTPUT_LIMIT / std::mem::size_of::<Obj>() as u64;
    for (count, observed) in [
        (
            nat(0, slots + 1),
            (slots + 1) * std::mem::size_of::<Obj>() as u64,
        ),
        (huge(0), u64::MAX),
    ] {
        let program = replay(
            vec![
                count,
                string(1, "retained once"),
                call(2, "extern:Array.replicate", &[0, 1]),
                I::Return { src: r(2) },
            ],
            true,
        );
        let stopped = execute(&program, ExecutionLimits::default(), None);
        assert_eq!(stopped.authority(), Authority::NonAuthoritative);
        assert!(matches!(
            stopped,
            Outcome::Inconclusive(ref stop)
                if matches!(&stop.cause, InconclusiveCause::ResourceExhausted { usage }
                    if usage.reason == ResourceReason::Memory { limit_bytes: OUTPUT_LIMIT }
                        && usage.allowed == OUTPUT_LIMIT && usage.observed == observed)
                    && stop.progress.as_ref().is_some_and(|progress|
                        progress.text().contains("Array.replicate output bytes"))
        ));
    }
    let program = replay(
        vec![
            nat(0, 3),
            string(1, "retry"),
            call(2, "extern:Array.replicate", &[0, 1]),
            I::Return { src: r(2) },
        ],
        false,
    );
    for allowed in 0..4 {
        assert!(matches!(
            execute(&program, ExecutionLimits { max_steps: allowed, ..ExecutionLimits::default() }, None),
            Outcome::Inconclusive(ref stop)
                if matches!(&stop.cause, InconclusiveCause::ResourceExhausted { usage }
                    if usage.reason == ResourceReason::ExecutionSteps
                        && usage.allowed == allowed && usage.observed == allowed + 1)
        ));
    }
    let polls = Cell::new(0);
    let cancel = || {
        polls.set(polls.get() + 1);
        polls.get() == 3
    };
    assert!(matches!(
        execute(&program, ExecutionLimits::default(), Some(&cancel)),
        Outcome::Inconclusive(stop) if matches!(stop.cause, InconclusiveCause::Cancelled { .. })
    ));
    let result = returned(&program);
    assert_eq!(result.array_view().0, 3);
    assert_eq!(text(&result.array_child(2)), "retry");
    drop(result);
    clean_shadow();
}

#[test]
fn native_arrays_refuse_bad_operand_types_and_generated_contracts() {
    let _guard = TEST_LOCK.lock().unwrap();
    shadow::enable();
    for row in ["extern:Array.replicate", "extern:Array.getInternalBorrowed"] {
        let code = vec![
            string(0, "not a count or array"),
            nat(1, 0),
            call(2, row, &[0, 1]),
            I::Return { src: r(2) },
        ];
        assert!(matches!(
            execute(&replay(code, true), ExecutionLimits::default(), None),
            Outcome::Complete(VmExit::Refused {
                refusal: VmRefusal::TypeMismatch { .. },
                ..
            })
        ));
    }
    for result_mismatch in [false, true] {
        let mut instruction = call(2, "extern:Array.replicate", &[0, 1]);
        if let I::Intrinsic {
            argument_ownership,
            result_ownership,
            ..
        } = &mut instruction
        {
            if result_mismatch {
                *result_ownership = R::Owned;
            } else {
                argument_ownership[1] = A::Borrowed;
            }
        }
        let program = replay(
            vec![
                nat(0, 2),
                string(1, "must not publish"),
                instruction,
                I::Return { src: r(2) },
            ],
            false,
        );
        assert!(matches!(
            execute(&program, ExecutionLimits::default(), None),
            Outcome::Complete(VmExit::Refused { .. })
        ));
    }
    clean_shadow();
}

#[test]
fn byte_array_hash_matches_the_exact_reference_pin_with_all_uint64_bits() {
    let reference_line = include_str!("../../../SUITE.lock")
        .lines()
        .find(|line| line.starts_with("reference leanprover/lean4 "))
        .unwrap();
    let tag = reference_line
        .split_whitespace()
        .find_map(|word| word.strip_prefix("tag="))
        .unwrap();
    let pin = reference_line
        .split_whitespace()
        .find_map(|word| word.strip_prefix("commit="))
        .unwrap();
    let reference = std::env::var_os("FLN_REFERENCE_LEAN")
        .map(std::path::PathBuf::from)
        .filter(|p| p.is_file())
        .or_else(|| {
            std::env::var_os("FLN_REFERENCE_LIB")
                .map(std::path::PathBuf::from)
                .and_then(|lib| lib.parent()?.parent().map(|root| root.join("bin/lean")))
                .filter(|p| p.is_file())
        })
        .or_else(|| {
            std::env::var_os("ELAN_HOME")
                .map(std::path::PathBuf::from)
                .or_else(|| {
                    std::env::var_os("HOME").map(|h| std::path::PathBuf::from(h).join(".elan"))
                })
                .map(|root| {
                    root.join("toolchains")
                        .join(format!("leanprover--lean4---{tag}"))
                        .join("bin/lean")
                })
                .filter(|p| p.is_file())
        });
    let Some(reference) = reference else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "FLN_REQUIRE_REFERENCE is set but pinned Reference lean ({tag}) is absent for the live Array oracle"
        );
        eprintln!(
            "SKIP live ByteArray.hash oracle: pinned Reference lean ({tag}) is not installed"
        );
        return;
    };
    let identity = Command::new(&reference).arg("--githash").output().unwrap();
    assert!(identity.status.success());
    assert_eq!(String::from_utf8(identity.stdout).unwrap().trim(), pin);
    let mut command = Command::new(&reference);
    command
        .arg("--stdin")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if let Some(library) = std::env::var_os("FLN_REFERENCE_LIB") {
        command.env("LEAN_PATH", library);
    }
    let mut child = command.spawn().unwrap();
    child.stdin.take().unwrap().write_all(
        b"module\nprelude\npublic import Init\npublic meta import Init.System.IO\npublic section\n#eval do\n  for n in List.range 256 do\n    let bytes : ByteArray := { data := #[UInt8.ofNat n] }\n    IO.println bytes.hash.toNat\n"
    ).unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let expected: Vec<u64> = String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .map(|line| line.parse().expect("Reference UInt64 result"))
        .collect();
    assert_eq!(expected.len(), 256);
    assert!(expected.iter().any(|hash| *hash > (usize::MAX >> 1) as u64));
    let _guard = TEST_LOCK.lock().unwrap();
    shadow::enable();
    for (input, expected) in expected.into_iter().enumerate() {
        for owned in [false, true] {
            let mut code = byte_input(&[u8::try_from(input).unwrap()]);
            code.extend([
                call(2, "extern:ByteArray.hash", &[1]),
                call(3, "extern:UInt64.toNat", &[2]),
                array(4, &[2, 3]),
                I::Return { src: r(4) },
            ]);
            let result = returned(&replay(code, owned));
            assert_eq!(result.array_child(0).try_ctor_scalar_u64(0), Some(expected));
            assert_eq!(
                fln_vm::interpreter::nat_decimal(&result.array_child(1)).as_deref(),
                Some(expected.to_string().as_str())
            );
        }
    }
    clean_shadow();
}

/// Never cancels, but keeps a run in the general loop.
struct NeverCancelled;

impl CancellationProbe for NeverCancelled {
    fn is_cancelled(&self) -> bool {
        false
    }
}

struct Random(u64);

impl Random {
    fn below(&mut self, bound: usize) -> usize {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        (self.0.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 33) as usize % bound
    }

    fn pick(&mut self, registers: &[u16]) -> u16 {
        registers[self.below(registers.len())]
    }
}

/// An operand to be consumed: a copy of one of `pool`, or the register itself, which is then gone.
fn given_up(random: &mut Random, code: &mut Vec<I>, next: &mut u16, pool: &mut Vec<u16>) -> u16 {
    let at = random.below(pool.len());
    if pool.len() > 1 && random.below(2) == 0 {
        return pool.remove(at);
    }
    code.push(I::Copy {
        dst: r(*next),
        src: r(pool[at]),
    });
    *next += 1;
    *next - 1
}

/// A function of fuel, an array, a text and a number: some operations on them, then a call of
/// itself with less fuel. Operands are read again later, or not, and arrays hold arrays and texts.
fn generated_operations(seed: u64) -> ValidatedProgram {
    let mut random = Random(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let (mut arrays, mut texts, mut numbers) = (vec![1u16], vec![2u16], vec![0u16, 3]);
    let mut code = vec![nat(4, 0)];
    let mut next = 5u16;
    for _ in 0..4 + random.below(12) {
        let dst = next;
        next += 1;
        let every = [arrays.as_slice(), &texts, &numbers].concat();
        // Two consumed operands may not be one register, so an element is a copy.
        let value = next;
        next += 1;
        code.push(I::Copy {
            dst: r(value),
            src: r(random.pick(&every)),
        });
        let array_at = random.pick(&arrays);
        let (operation, results) = match random.below(16) {
            0 => (nat(dst, random.below(6) as u64), &mut numbers),
            1 => (
                string(
                    dst,
                    ["", "a", "\u{3bb}", "long \u{1f980} text"][random.below(4)],
                ),
                &mut texts,
            ),
            2 => {
                let items: Vec<_> = (0..random.below(4)).map(|_| random.pick(&every)).collect();
                (array(dst, &items), &mut arrays)
            }
            3 | 4 => {
                let array_at = given_up(&mut random, &mut code, &mut next, &mut arrays);
                (
                    call(dst, "extern:Array.push", &[array_at, value]),
                    &mut arrays,
                )
            }
            5 => {
                let array_at = given_up(&mut random, &mut code, &mut next, &mut arrays);
                (call(dst, "extern:Array.pop", &[array_at]), &mut arrays)
            }
            6 => (call(dst, "extern:Array.size", &[array_at]), &mut numbers),
            7..=10 => {
                // An index of the array itself, or now and then one that may lie outside it.
                // `get!` is spared those: its message creates the process's standard streams.
                let anywhere = random.below(12) == 0;
                let index = if anywhere {
                    random.pick(&numbers)
                } else {
                    code.push(call(next + 1, "extern:Array.size", &[array_at]));
                    let array_at = I::Copy {
                        dst: r(next + 2),
                        src: r(array_at),
                    };
                    code.push(array_at);
                    code.push(call(next, "extern:Array.push", &[next + 2, value]));
                    arrays.push(next);
                    numbers.push(next + 1);
                    next += 3;
                    next - 2
                };
                let target = arrays[arrays.len() - 1];
                let value = next;
                next += 1;
                code.push(I::Copy {
                    dst: r(value),
                    src: r(random.pick(&every)),
                });
                match random.below(if anywhere { 2 } else { 3 }) {
                    0 => {
                        let target = if arrays.len() > 1 && random.below(2) == 0 {
                            arrays.pop().expect("more than one array")
                        } else {
                            code.push(I::Copy {
                                dst: r(next),
                                src: r(target),
                            });
                            next += 1;
                            next - 1
                        };
                        (
                            call(dst, "extern:Array.set", &[target, index, value]),
                            &mut arrays,
                        )
                    }
                    1 => {
                        let read = call(dst, "extern:Array.getInternal", &[target, index]);
                        let boxed = array(next, &[dst]);
                        code.push(read);
                        next += 1;
                        (boxed, &mut arrays)
                    }
                    _ => {
                        let read = call(dst, "extern:Array.get!Internal", &[4, target, index]);
                        let boxed = array(next, &[dst]);
                        code.push(read);
                        next += 1;
                        (boxed, &mut arrays)
                    }
                }
            }
            11 => {
                let more = random.pick(&texts);
                code.push(I::Copy {
                    dst: r(next),
                    src: r(more),
                });
                let more = next;
                next += 1;
                let first = given_up(&mut random, &mut code, &mut next, &mut texts);
                (
                    call(dst, "extern:String.append", &[first, more]),
                    &mut texts,
                )
            }
            12 => {
                let character = next;
                code.push(nat(character, [97, 0x3bb, 0x1f980][random.below(3)]));
                next += 1;
                let first = given_up(&mut random, &mut code, &mut next, &mut texts);
                (
                    call(dst, "extern:String.push", &[first, character]),
                    &mut texts,
                )
            }
            13 => (
                call(dst, "extern:String.length", &[random.pick(&texts)]),
                &mut numbers,
            ),
            14 => {
                let other = random.pick(&numbers);
                (
                    call(dst, "extern:Nat.add", &[random.pick(&numbers), other]),
                    &mut numbers,
                )
            }
            _ => (
                I::Copy {
                    dst: r(dst),
                    src: r(array_at),
                },
                &mut arrays,
            ),
        };
        let made = match operation {
            I::Array { dst, .. }
            | I::Nat { dst, .. }
            | I::String { dst, .. }
            | I::Copy { dst, .. } => dst.index(),
            I::Intrinsic { dst, .. } => dst.index(),
            _ => unreachable!(),
        };
        results.push(made as u16);
        code.push(operation);
    }
    let last = |registers: &[u16]| registers[registers.len() - 1];
    let number = random.pick(&numbers);
    for (dst, src) in [(next, last(&arrays)), (next + 1, random.pick(&texts))] {
        code.push(I::Copy {
            dst: r(dst),
            src: r(src),
        });
    }
    let (array_at, text_at) = (next, next + 1);
    next += 2;
    let signature = vec![A::Borrowed, A::Owned, A::Owned, A::Borrowed];
    code.push(call(next, "extern:Nat.pred", &[0]));
    code.push(I::Call {
        dst: r(next + 1),
        function: FunctionId::new(1),
        args: vec![r(next), r(array_at), r(text_at), r(number)],
        argument_ownership: signature.clone(),
        result_ownership: C::Owned,
    });
    // What this call made is still there after the call it made.
    let kept = [arrays.as_slice(), &texts].concat();
    let items = [next + 1, random.pick(&kept), random.pick(&numbers)];
    code.push(array(next + 2, &items));
    code.push(I::Return { src: r(next + 2) });
    let work = code.len() as u32;
    let mut body = vec![I::JumpIfZero {
        cond: r(0),
        zero: Pc::new(work + 1),
        nonzero: Pc::new(1),
    }];
    body.extend(code);
    body.extend([array(4, &[1, 2, 3]), I::Return { src: r(4) }]);
    let program = flbc::validate(Program::new(
        FunctionId::new(0),
        vec![
            Function {
                id: FunctionId::new(0),
                arity: 0,
                parameter_ownership: vec![],
                result_ownership: C::Owned,
                register_count: 5,
                code: vec![
                    nat(0, 1 + seed % 4),
                    array(1, &[0]),
                    string(2, "text"),
                    nat(3, 2),
                    I::Call {
                        dst: r(4),
                        function: FunctionId::new(1),
                        args: vec![r(0), r(1), r(2), r(3)],
                        argument_ownership: signature.clone(),
                        result_ownership: C::Owned,
                    },
                    I::Return { src: r(4) },
                ],
            },
            Function {
                id: FunctionId::new(1),
                arity: 4,
                parameter_ownership: signature,
                result_ownership: C::Owned,
                register_count: next + 3,
                code: body,
            },
        ],
    ))
    .unwrap();
    canonical(program, true)
}

/// A value written out in full, up to a depth that keeps shared arrays from exploding.
fn written(value: &Obj, depth: usize) -> String {
    if value.is_scalar() {
        return value.unbox().to_string();
    }
    if value.try_borrow_string_view().is_some() {
        return format!("{:?}", text(value));
    }
    let (size, _) = value.try_array_view().unwrap();
    if depth == 0 {
        return format!("[{size} more]");
    }
    let items: Vec<_> = (0..size)
        .map(|index| written(&value.array_child(index), depth - 1))
        .collect();
    format!("[{}]", items.join(", "))
}

#[test]
fn generated_array_and_string_programs_end_alike_in_both_loops() {
    let _guard = TEST_LOCK.lock().unwrap_or_else(|error| error.into_inner());
    let (mut answers, mut refusals) = (0, 0);
    for seed in 1..=600u64 {
        let program = generated_operations(seed);
        let limits = ExecutionLimits::default();
        let run = |limits, probe: Option<&dyn CancellationProbe>| match execute(
            &program, limits, probe,
        ) {
            Outcome::Complete(VmExit::Returned(done)) => (
                written(&done.value, 6),
                Some((done.usage.steps, done.usage.peak_stack_depth)),
            ),
            Outcome::Complete(VmExit::Refused { refusal, usage }) => (
                format!("{refusal:?}"),
                Some((usage.steps, usage.peak_stack_depth)),
            ),
            other => (format!("{other:?}"), None),
        };
        shadow::enable();
        let fast = run(limits, None);
        clean_shadow();
        assert_eq!(fast, run(limits, Some(&NeverCancelled)), "program {seed}");
        if fast.0.starts_with('[') {
            answers += 1;
        } else {
            refusals += 1;
        }
        let steps = fast.1.expect("every program ends").0;
        for max_steps in (0..steps).step_by(1 + steps as usize / 25) {
            let limits = ExecutionLimits {
                max_steps,
                ..limits
            };
            shadow::enable();
            let fast = run(limits, None);
            clean_shadow();
            assert_eq!(
                fast,
                run(limits, Some(&NeverCancelled)),
                "program {seed}, {max_steps} steps"
            );
        }
    }
    assert!(answers > 300, "{answers} programs answer");
    assert!(refusals > 30, "{refusals} programs are refused");
}
