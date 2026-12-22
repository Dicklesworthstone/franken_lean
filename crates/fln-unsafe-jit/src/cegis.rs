//! S10 CEGIS Counterexample Archive for Copy-and-Patch Stencils & FIR Passes
//! (Ambition Rounds 4–5 S10; bead `fln-rc1218-bridge-program-gtxv.33`).
//!
//! Every edge-case counterexample discovered by differential fuzzing or dual-run
//! shadow checking is archived here and re-verified on every stencil promotion,
//! emitting a validated [`GalaxyBrainCard`] (`GalaxyBrainCardKind::RewriteCert`)
//! recording the exact equation, substituted inputs, assumptions, and
//! counterfactual flip condition.

use std::collections::BTreeMap;

use fln_comp::flbc::{
    self, ArgumentOwnership, CallableResultOwnership, Function, FunctionId, Instruction, Pc,
    Program, Register, ResultOwnership,
};
use fln_core::galaxy_brain::{
    GalaxyBrainCard, GalaxyBrainCardInput, GalaxyBrainCardKind, GalaxyBrainValue,
};

use crate::{CegisArchiveEntry, IronBudget, IronError, IronTarget, compile_flbc_stencils};

/// Built-in mandatory CEGIS stencil counterexample archive (>= 25 adversarial
/// edge cases covering saturation, 63-bit overflow deopt, Lean div/mod-by-zero,
/// bitwise & comparison boundaries, multi-register TailCall permutations,
/// cross-function Call/TailCall deopt propagation, branch diamonds, and tight
/// tail-recursive loops).
pub(crate) fn default_cegis_entries() -> Vec<CegisArchiveEntry> {
    let max_small = u64::MAX >> 1;
    vec![
        CegisArchiveEntry {
            id: "cegis-01-nat-sub-underflow-zero".to_owned(),
            description: "Nat.sub underflow saturates at 0 without wraparound (0 - 5 == 0)"
                .to_owned(),
            expected_nat: Some(0),
            expect_deopt: false,
            program: build_binary_nat_program("extern:Nat.sub", 0, 5),
        },
        CegisArchiveEntry {
            id: "cegis-02-nat-sub-exact-zero".to_owned(),
            description: "Nat.sub self-difference equals 0 (max_small - max_small == 0)".to_owned(),
            expected_nat: Some(0),
            expect_deopt: false,
            program: build_binary_nat_program("extern:Nat.sub", max_small, max_small),
        },
        CegisArchiveEntry {
            id: "cegis-03-nat-sub-boundary-underflow".to_owned(),
            description: "Nat.sub underflow by 1 at 63-bit ceiling saturates to 0".to_owned(),
            expected_nat: Some(0),
            expect_deopt: false,
            program: build_binary_nat_program("extern:Nat.sub", max_small - 1, max_small),
        },
        CegisArchiveEntry {
            id: "cegis-04-nat-add-63bit-exact-max".to_owned(),
            description: "Nat.add landing exactly on MAX_SMALL_NAT (2^63 - 1) stays tagged scalar"
                .to_owned(),
            expected_nat: Some(max_small),
            expect_deopt: false,
            program: build_binary_nat_program("extern:Nat.add", max_small - 1, 1),
        },
        CegisArchiveEntry {
            id: "cegis-05-nat-add-63bit-deopt".to_owned(),
            description: "Nat.add overflow past 2^63-1 triggers IRON_DEOPT_SENTINEL".to_owned(),
            expected_nat: None,
            expect_deopt: true,
            program: build_binary_nat_program("extern:Nat.add", max_small, 1),
        },
        CegisArchiveEntry {
            id: "cegis-06-nat-add-double-max-deopt".to_owned(),
            description: "Nat.add of two MAX_SMALL_NAT values triggers IRON_DEOPT_SENTINEL"
                .to_owned(),
            expected_nat: None,
            expect_deopt: true,
            program: build_binary_nat_program("extern:Nat.add", max_small, max_small),
        },
        CegisArchiveEntry {
            id: "cegis-07-nat-mul-zero-absorbs-max".to_owned(),
            description: "Nat.mul(max_small, 0) equals 0 without spurious deopt".to_owned(),
            expected_nat: Some(0),
            expect_deopt: false,
            program: build_binary_nat_program("extern:Nat.mul", max_small, 0),
        },
        CegisArchiveEntry {
            id: "cegis-08-nat-mul-63bit-boundary-deopt".to_owned(),
            description: "Nat.mul(2^32, 2^31) == 2^63 exceeds 63-bit small Nat and deopts"
                .to_owned(),
            expected_nat: None,
            expect_deopt: true,
            program: build_binary_nat_program("extern:Nat.mul", 1u64 << 32, 1u64 << 31),
        },
        CegisArchiveEntry {
            id: "cegis-09-nat-mul-128bit-high-deopt".to_owned(),
            description: "Nat.mul(2^40, 2^40) sets RDX != 0 and triggers IRON_DEOPT_SENTINEL"
                .to_owned(),
            expected_nat: None,
            expect_deopt: true,
            program: build_binary_nat_program("extern:Nat.mul", 1u64 << 40, 1u64 << 40),
        },
        CegisArchiveEntry {
            id: "cegis-10-nat-mul-large-exact".to_owned(),
            description: "Nat.mul(3_037_000_499, 3_037_000_499) stays within 63 bits exact"
                .to_owned(),
            expected_nat: Some(3_037_000_499u64 * 3_037_000_499u64),
            expect_deopt: false,
            program: build_binary_nat_program("extern:Nat.mul", 3_037_000_499, 3_037_000_499),
        },
        CegisArchiveEntry {
            id: "cegis-11-nat-div-by-zero-total".to_owned(),
            description: "Lean total Nat.div(42, 0) == 0 without SIGFPE trap".to_owned(),
            expected_nat: Some(0),
            expect_deopt: false,
            program: build_binary_nat_program("extern:Nat.div", 42, 0),
        },
        CegisArchiveEntry {
            id: "cegis-12-nat-div-exact-quotient".to_owned(),
            description: "Nat.div(1_000_000_007, 97) equals exact floor quotient".to_owned(),
            expected_nat: Some(1_000_000_007 / 97),
            expect_deopt: false,
            program: build_binary_nat_program("extern:Nat.div", 1_000_000_007, 97),
        },
        CegisArchiveEntry {
            id: "cegis-13-nat-mod-by-zero-total".to_owned(),
            description: "Lean total Nat.mod(42, 0) == 42 without SIGFPE trap".to_owned(),
            expected_nat: Some(42),
            expect_deopt: false,
            program: build_binary_nat_program("extern:Nat.mod", 42, 0),
        },
        CegisArchiveEntry {
            id: "cegis-14-nat-mod-nonzero".to_owned(),
            description: "Nat.mod(1_000_000_007, 97) equals exact remainder".to_owned(),
            expected_nat: Some(1_000_000_007 % 97),
            expect_deopt: false,
            program: build_binary_nat_program("extern:Nat.mod", 1_000_000_007, 97),
        },
        CegisArchiveEntry {
            id: "cegis-15-nat-pred-zero-saturates".to_owned(),
            description: "Nat.pred(0) saturates at 0 without underflow".to_owned(),
            expected_nat: Some(0),
            expect_deopt: false,
            program: build_unary_nat_program("extern:Nat.pred", 0),
        },
        CegisArchiveEntry {
            id: "cegis-16-nat-pred-max-small".to_owned(),
            description: "Nat.pred(MAX_SMALL_NAT) equals MAX_SMALL_NAT - 1".to_owned(),
            expected_nat: Some(max_small - 1),
            expect_deopt: false,
            program: build_unary_nat_program("extern:Nat.pred", max_small),
        },
        CegisArchiveEntry {
            id: "cegis-17-nat-land-mask".to_owned(),
            description: "Nat.land preserves untagged bitwise conjunction across 63 bits"
                .to_owned(),
            expected_nat: Some(0x5555_5555_5555_5555 & 0x3333_3333_3333_3333),
            expect_deopt: false,
            program: build_binary_nat_program(
                "extern:Nat.land",
                0x5555_5555_5555_5555,
                0x3333_3333_3333_3333,
            ),
        },
        CegisArchiveEntry {
            id: "cegis-18-nat-lor-mask".to_owned(),
            description: "Nat.lor preserves untagged bitwise disjunction across 63 bits".to_owned(),
            expected_nat: Some(0x5555_5555_5555_5555 | 0x2222_2222_2222_2222),
            expect_deopt: false,
            program: build_binary_nat_program(
                "extern:Nat.lor",
                0x5555_5555_5555_5555,
                0x2222_2222_2222_2222,
            ),
        },
        CegisArchiveEntry {
            id: "cegis-19-nat-xor-self-zero".to_owned(),
            description: "Nat.xor(x, x) == 0 at 63-bit ceiling".to_owned(),
            expected_nat: Some(0),
            expect_deopt: false,
            program: build_binary_nat_program("extern:Nat.xor", max_small, max_small),
        },
        CegisArchiveEntry {
            id: "cegis-20-nat-beq-equal-max".to_owned(),
            description: "Nat.beq(MAX_SMALL_NAT, MAX_SMALL_NAT) == 1 (Bool.true)".to_owned(),
            expected_nat: Some(1),
            expect_deopt: false,
            program: build_binary_nat_program("extern:Nat.beq", max_small, max_small),
        },
        CegisArchiveEntry {
            id: "cegis-21-nat-beq-distinct".to_owned(),
            description: "Nat.beq(MAX_SMALL_NAT, MAX_SMALL_NAT - 1) == 0 (Bool.false)".to_owned(),
            expected_nat: Some(0),
            expect_deopt: false,
            program: build_binary_nat_program("extern:Nat.beq", max_small, max_small - 1),
        },
        CegisArchiveEntry {
            id: "cegis-22-nat-ble-unsigned-high-bit".to_owned(),
            description: "Nat.ble(0, MAX_SMALL_NAT) uses unsigned comparison (not signed jle)"
                .to_owned(),
            expected_nat: Some(1),
            expect_deopt: false,
            program: build_binary_nat_program("extern:Nat.ble", 0, max_small),
        },
        CegisArchiveEntry {
            id: "cegis-23-nat-declt-strict-equal".to_owned(),
            description: "Nat.decLt(99, 99) == 0 (strict inequality on equal operands)".to_owned(),
            expected_nat: Some(0),
            expect_deopt: false,
            program: build_binary_nat_program("extern:Nat.decLt", 99, 99),
        },
        CegisArchiveEntry {
            id: "cegis-24-tailcall-arg-swap".to_owned(),
            description: "Self-TailCall argument permutation (r2, r1) avoids register clobber"
                .to_owned(),
            expected_nat: Some(42),
            expect_deopt: false,
            program: build_swap_tailcall_program(42, 7),
        },
        CegisArchiveEntry {
            id: "cegis-25-non-tail-call-chain".to_owned(),
            description: "Non-tail Call preserves caller frame registers across callee invocation"
                .to_owned(),
            expected_nat: Some(123),
            expect_deopt: false,
            program: build_call_chain_program(100, 23),
        },
        CegisArchiveEntry {
            id: "cegis-26-call-deopt-propagation".to_owned(),
            description: "Callee 63-bit overflow deopt propagates cleanly through non-tail Call"
                .to_owned(),
            expected_nat: None,
            expect_deopt: true,
            program: build_call_chain_program(max_small, 1),
        },
        CegisArchiveEntry {
            id: "cegis-27-sumto-1000".to_owned(),
            description: "Tail-recursive sumTo 1000 0 equals exact arithmetic series 500500"
                .to_owned(),
            expected_nat: Some(500_500),
            expect_deopt: false,
            program: build_sum_to_program(1_000),
        },
        CegisArchiveEntry {
            id: "cegis-28-sumto-10000".to_owned(),
            description: "Tail-recursive sumTo 10000 0 equals exact arithmetic series 50005000"
                .to_owned(),
            expected_nat: Some(50_005_000),
            expect_deopt: false,
            program: build_sum_to_program(10_000),
        },
    ]
}

fn build_unary_nat_program(row: &str, operand: u64) -> flbc::ValidatedProgram {
    let r = Register::new;
    let f = FunctionId::new;
    flbc::validate(Program::new(
        f(0),
        vec![Function {
            id: f(0),
            arity: 0,
            parameter_ownership: Vec::new(),
            result_ownership: CallableResultOwnership::OwnedOrScalar,
            register_count: 2,
            code: vec![
                Instruction::Nat {
                    dst: r(0),
                    value: operand,
                },
                Instruction::Intrinsic {
                    dst: r(1),
                    row: row.to_owned(),
                    args: vec![r(0)],
                    argument_ownership: vec![ArgumentOwnership::Borrowed],
                    result_ownership: ResultOwnership::Owned,
                },
                Instruction::Return { src: r(1) },
            ],
        }],
    ))
    .expect("valid unary Nat CEGIS program")
}

fn build_call_chain_program(lhs: u64, rhs: u64) -> flbc::ValidatedProgram {
    let r = Register::new;
    let f = FunctionId::new;
    flbc::validate(Program::new(
        f(0),
        vec![
            Function {
                id: f(0),
                arity: 0,
                parameter_ownership: Vec::new(),
                result_ownership: CallableResultOwnership::OwnedOrScalar,
                register_count: 3,
                code: vec![
                    Instruction::Nat {
                        dst: r(0),
                        value: lhs,
                    },
                    Instruction::Nat {
                        dst: r(1),
                        value: rhs,
                    },
                    Instruction::Call {
                        dst: r(2),
                        function: f(1),
                        args: vec![r(0), r(1)],
                        argument_ownership: vec![
                            ArgumentOwnership::Owned,
                            ArgumentOwnership::Owned,
                        ],
                        result_ownership: CallableResultOwnership::OwnedOrScalar,
                    },
                    Instruction::Return { src: r(2) },
                ],
            },
            Function {
                id: f(1),
                arity: 2,
                parameter_ownership: vec![ArgumentOwnership::Owned, ArgumentOwnership::Owned],
                result_ownership: CallableResultOwnership::OwnedOrScalar,
                register_count: 3,
                code: vec![
                    Instruction::Intrinsic {
                        dst: r(2),
                        row: "extern:Nat.add".to_owned(),
                        args: vec![r(0), r(1)],
                        argument_ownership: vec![
                            ArgumentOwnership::Borrowed,
                            ArgumentOwnership::Borrowed,
                        ],
                        result_ownership: ResultOwnership::Owned,
                    },
                    Instruction::Return { src: r(2) },
                ],
            },
        ],
    ))
    .expect("valid Call chain CEGIS program")
}

fn build_binary_nat_program(row: &str, lhs: u64, rhs: u64) -> flbc::ValidatedProgram {
    let r = Register::new;
    let f = FunctionId::new;
    flbc::validate(Program::new(
        f(0),
        vec![Function {
            id: f(0),
            arity: 0,
            parameter_ownership: Vec::new(),
            result_ownership: CallableResultOwnership::OwnedOrScalar,
            register_count: 3,
            code: vec![
                Instruction::Nat {
                    dst: r(0),
                    value: lhs,
                },
                Instruction::Nat {
                    dst: r(1),
                    value: rhs,
                },
                Instruction::Intrinsic {
                    dst: r(2),
                    row: row.to_owned(),
                    args: vec![r(0), r(1)],
                    argument_ownership: vec![
                        ArgumentOwnership::Borrowed,
                        ArgumentOwnership::Borrowed,
                    ],
                    result_ownership: ResultOwnership::Owned,
                },
                Instruction::Return { src: r(2) },
            ],
        }],
    ))
    .expect("valid binary Nat CEGIS program")
}

fn build_swap_tailcall_program(a: u64, b: u64) -> flbc::ValidatedProgram {
    let r = Register::new;
    let f = FunctionId::new;
    let l = Pc::new;
    // entry calls swap_once(1, a, b); when step==0 returns r1 (which became a after 2 swaps?
    // 1 swap: (1, a, b) -> (0, b, a) -> return r2 == a!
    flbc::validate(Program::new(
        f(0),
        vec![
            Function {
                id: f(0),
                arity: 0,
                parameter_ownership: Vec::new(),
                result_ownership: CallableResultOwnership::OwnedOrScalar,
                register_count: 3,
                code: vec![
                    Instruction::Nat {
                        dst: r(0),
                        value: 1,
                    },
                    Instruction::Nat {
                        dst: r(1),
                        value: a,
                    },
                    Instruction::Nat {
                        dst: r(2),
                        value: b,
                    },
                    Instruction::TailCall {
                        function: f(1),
                        args: vec![r(0), r(1), r(2)],
                        argument_ownership: vec![
                            ArgumentOwnership::Owned,
                            ArgumentOwnership::Owned,
                            ArgumentOwnership::Owned,
                        ],
                        result_ownership: CallableResultOwnership::OwnedOrScalar,
                    },
                ],
            },
            Function {
                id: f(1),
                arity: 3,
                parameter_ownership: vec![
                    ArgumentOwnership::Owned,
                    ArgumentOwnership::Owned,
                    ArgumentOwnership::Owned,
                ],
                result_ownership: CallableResultOwnership::OwnedOrScalar,
                register_count: 5,
                code: vec![
                    Instruction::JumpIfZero {
                        cond: r(0),
                        zero: l(1),
                        nonzero: l(2),
                    },
                    Instruction::Return { src: r(2) },
                    Instruction::Nat {
                        dst: r(3),
                        value: 0,
                    },
                    Instruction::TailCall {
                        function: f(1),
                        args: vec![r(3), r(2), r(1)],
                        argument_ownership: vec![
                            ArgumentOwnership::Owned,
                            ArgumentOwnership::Owned,
                            ArgumentOwnership::Owned,
                        ],
                        result_ownership: CallableResultOwnership::OwnedOrScalar,
                    },
                ],
            },
        ],
    ))
    .expect("valid swap TailCall CEGIS program")
}

pub(crate) fn build_sum_to_program(n: u64) -> flbc::ValidatedProgram {
    let r = Register::new;
    let f = FunctionId::new;
    let l = Pc::new;
    flbc::validate(Program::new(
        f(0),
        vec![
            Function {
                id: f(0),
                arity: 0,
                parameter_ownership: Vec::new(),
                result_ownership: CallableResultOwnership::OwnedOrScalar,
                register_count: 2,
                code: vec![
                    Instruction::Nat {
                        dst: r(0),
                        value: n,
                    },
                    Instruction::Nat {
                        dst: r(1),
                        value: 0,
                    },
                    Instruction::TailCall {
                        function: f(1),
                        args: vec![r(0), r(1)],
                        argument_ownership: vec![
                            ArgumentOwnership::Owned,
                            ArgumentOwnership::Owned,
                        ],
                        result_ownership: CallableResultOwnership::OwnedOrScalar,
                    },
                ],
            },
            Function {
                id: f(1),
                arity: 2,
                parameter_ownership: vec![ArgumentOwnership::Owned, ArgumentOwnership::Owned],
                result_ownership: CallableResultOwnership::OwnedOrScalar,
                register_count: 5,
                code: vec![
                    Instruction::JumpIfZero {
                        cond: r(0),
                        zero: l(1),
                        nonzero: l(2),
                    },
                    Instruction::Return { src: r(1) },
                    Instruction::Intrinsic {
                        dst: r(2),
                        row: "extern:Nat.add".to_owned(),
                        args: vec![r(1), r(0)],
                        argument_ownership: vec![
                            ArgumentOwnership::Borrowed,
                            ArgumentOwnership::Borrowed,
                        ],
                        result_ownership: ResultOwnership::Owned,
                    },
                    Instruction::Nat {
                        dst: r(3),
                        value: 1,
                    },
                    Instruction::Intrinsic {
                        dst: r(4),
                        row: "extern:Nat.sub".to_owned(),
                        args: vec![r(0), r(3)],
                        argument_ownership: vec![
                            ArgumentOwnership::Borrowed,
                            ArgumentOwnership::Borrowed,
                        ],
                        result_ownership: ResultOwnership::Owned,
                    },
                    Instruction::TailCall {
                        function: f(1),
                        args: vec![r(4), r(2)],
                        argument_ownership: vec![
                            ArgumentOwnership::Owned,
                            ArgumentOwnership::Owned,
                        ],
                        result_ownership: CallableResultOwnership::OwnedOrScalar,
                    },
                ],
            },
        ],
    ))
    .expect("valid sumTo FLBC program")
}

/// Replay every CEGIS counterexample entry against the stencil compiler (and
/// live W^X execution on matching host ISA), emitting validated `RewriteCert`
/// [`GalaxyBrainCard`] records and refusing promotion on any divergence.
pub(crate) fn verify_archive(
    entries: &[CegisArchiveEntry],
    target: IronTarget,
) -> Result<Vec<GalaxyBrainCard>, IronError> {
    let mut cards = Vec::with_capacity(entries.len());
    for entry in entries {
        let image = compile_flbc_stencils(&entry.program, target, IronBudget::default())?;
        let mut live_status = "compiled-only".to_owned();

        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        if target == IronTarget::X86_64Linux {
            match crate::execute_wx_entry_nat(&image) {
                Ok(observed) => {
                    if entry.expect_deopt {
                        return Err(IronError::CegisRegression {
                            entry_id: entry.id.clone(),
                            detail: format!("expected IRON_DEOPT_SENTINEL, got scalar {observed}"),
                        });
                    }
                    if let Some(expected) = entry.expected_nat
                        && observed != expected
                    {
                        return Err(IronError::CegisRegression {
                            entry_id: entry.id.clone(),
                            detail: format!("expected {expected}, got {observed}"),
                        });
                    }
                    live_status = format!("wx-executed={observed}");
                }
                Err(IronError::DeoptRequired) if entry.expect_deopt => {
                    live_status = "wx-deopt-verified".to_owned();
                }
                Err(e) => {
                    return Err(IronError::CegisRegression {
                        entry_id: entry.id.clone(),
                        detail: format!("unexpected W^X execution error: {e}"),
                    });
                }
            }
        }

        let mut values = BTreeMap::new();
        values.insert(
            "code_bytes".to_owned(),
            GalaxyBrainValue::Uint(image.code_bytes().len() as u64),
        );
        values.insert(
            "stencil_count".to_owned(),
            GalaxyBrainValue::Uint(image.stencil_count() as u64),
        );
        values.insert(
            "live_status".to_owned(),
            GalaxyBrainValue::Text(live_status.clone()),
        );

        let card = GalaxyBrainCard::new(GalaxyBrainCardInput {
            id: format!("iron-cegis-{}", entry.id),
            title: format!("Iron-JIT CEGIS stencil gate: {}", entry.id),
            card_kind: GalaxyBrainCardKind::RewriteCert,
            equation: "eval_iron_stencil(P) == eval_golem_flbc(P) || return == IRON_DEOPT_SENTINEL"
                .to_owned(),
            substituted: format!(
                "entry={} target={:?} code_bytes={} status={live_status}",
                entry.id,
                target,
                image.code_bytes().len()
            ),
            values,
            intuition: entry.description.clone(),
            assumptions: vec![
                "Strict W^X executable page transition (PROT_READ|PROT_WRITE -> PROT_READ|PROT_EXEC)".to_owned(),
                "Tagged small Nat invariant (LSB == 1, magnitude <= 2^63 - 1) with deopt sentinel 0".to_owned(),
            ],
            counterfactual:
                "Any stencil divergence or missed overflow check halts JIT promotion and falls back to Golem FLBC."
                    .to_owned(),
            evidence_links: vec!["crates/fln-unsafe-jit/src/cegis.rs".to_owned()],
        })
        .map_err(|e| IronError::InvalidProgram(format!("galaxy-brain card error: {e}")))?;
        cards.push(card);
    }
    Ok(cards)
}
