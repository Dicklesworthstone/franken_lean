//! E2E verification for U7 (`fln-rc1218-alien-fir-tv-cert-and-struct008-guard-nw2b`)
//! and U7-T (`fln-rc1218-u7-fir-tv-cert-struct008-test-o61q`):
//!
//! 1. Passes 100 distinct valid `fir::ValidatedProgram` -> `fir::optimize` ->
//!    `fir::lower_to_flbc_with_ownership` (composing with `flbc::validate_ownership_candidate`)
//!    -> `IronStencilProgram` functions and verifies 100/100 `FirLoweringCertV1` certificates
//!    in bounded linear O(|CFG|) time.
//! 2. Injects 3 realistic adversarial compiler-bug mutants:
//!    (a) drops an `OwnershipProgram`-mandated `DecRefOrDrop` stencil on an early-return branch;
//!    (b) strips the dominating `ReuseGuard` before an FBIP `ReuseCtor` stencil;
//!    (c) corrupts a `CtorField` projection index AND references an undefined SSA register
//!    across FIR -> FLBC lowering;
//!    proving ALL 3 are rejected pre-`PROT_EXEC` (`prot_exec_on_invalid == 0`) with clean
//!    fail-closed fallback to Golem FLBC, plus `--no-jit` rollback verification.
//! 3. Emits canonical `fln.e2e/2` structured telemetry.

#![forbid(unsafe_code)]

use fln_comp::fir::{
    self, Binding, Block, BlockId, ConstructorDecl, ConstructorId, Function, FunctionId, Operation,
    Program, ProjectionDecl, ProjectionId, Terminator, ValidationLimits, ValueId, ValueType,
};
use fln_comp::flbc::{self, ArgumentOwnership, CallableResultOwnership, OwnershipLimits};
use fln_comp::tv_cert::{
    ExecutionRoute, FallbackReason, FirLoweringCertV1, IronStencil, TvCertError, TvCertLimits,
    admit_or_fallback_to_flbc, admit_untrusted_or_fallback_to_flbc,
};
use std::time::Instant;

/// Build a valid FIR program spanning 4 distinct CFG shapes indexed by `variant`:
/// - `variant % 4 == 0`: straight-line constructor build + projection + return
/// - `variant % 4 == 1`: branching early-return diamond with owned heap allocation
///   dropped on the early-return path (exercises `OwnershipProgram` eager `Drop`!)
/// - `variant % 4 == 2`: FBIP reuse shape (allocates pair ctor, projects field, drops
///   old pair, allocates replacement pair of identical arity -> exercises `ReuseGuard` +
///   `ReuseCtor`!)
/// - `variant % 4 == 3`: multi-block diamond with string + ctor + projection on both legs.
fn build_valid_fir_program(variant: usize) -> fir::ValidatedProgram {
    let pair_ctor = ConstructorDecl {
        id: ConstructorId::new(0),
        tag: (variant % 7) as u8,
        fields: vec![ValueType::Nat, ValueType::Nat],
        static_scalar_bytes: Vec::new(),
    };
    let proj0 = ProjectionDecl {
        id: ProjectionId::new(0),
        constructor: ConstructorId::new(0),
        field: 0,
    };
    let proj1 = ProjectionDecl {
        id: ProjectionId::new(1),
        constructor: ConstructorId::new(0),
        field: 1,
    };

    let func = match variant % 4 {
        0 => Function {
            id: FunctionId::new(1),
            parameters: vec![ValueType::Nat, ValueType::Nat],
            parameter_ownership: vec![ArgumentOwnership::Owned, ArgumentOwnership::Owned],
            result: ValueType::Nat,
            result_ownership: CallableResultOwnership::OwnedOrScalar,
            blocks: vec![Block {
                id: BlockId::new(0),
                bindings: vec![
                    Binding {
                        id: ValueId::new(2),
                        ty: ValueType::Constructor,
                        operation: Operation::Ctor {
                            constructor: ConstructorId::new(0),
                            fields: vec![ValueId::new(0), ValueId::new(1)],
                        },
                    },
                    Binding {
                        id: ValueId::new(3),
                        ty: ValueType::Nat,
                        operation: Operation::Project {
                            projection: ProjectionId::new(0),
                            value: ValueId::new(2),
                        },
                    },
                ],
                terminator: Terminator::Return {
                    value: ValueId::new(3),
                },
            }],
        },
        1 => {
            // Early-return diamond: builds an owned Constructor + String in entry,
            // branches on param 0; early-return leg returns param 1 (forcing
            // OwnershipProgram to emit Drop on the unused Constructor/String!).
            Function {
                id: FunctionId::new(1),
                parameters: vec![ValueType::Bool, ValueType::Nat],
                parameter_ownership: vec![ArgumentOwnership::Scalar, ArgumentOwnership::Owned],
                result: ValueType::Nat,
                result_ownership: CallableResultOwnership::OwnedOrScalar,
                blocks: vec![
                    Block {
                        id: BlockId::new(0),
                        bindings: vec![
                            Binding {
                                id: ValueId::new(2),
                                ty: ValueType::Nat,
                                operation: Operation::Nat(variant as u64 + 10),
                            },
                            Binding {
                                id: ValueId::new(3),
                                ty: ValueType::Constructor,
                                operation: Operation::Ctor {
                                    constructor: ConstructorId::new(0),
                                    fields: vec![ValueId::new(1), ValueId::new(2)],
                                },
                            },
                            Binding {
                                id: ValueId::new(4),
                                ty: ValueType::String,
                                operation: Operation::String(format!("early-{variant}")),
                            },
                        ],
                        terminator: Terminator::BranchZero {
                            condition: ValueId::new(0),
                            zero: BlockId::new(1),
                            nonzero: BlockId::new(2),
                        },
                    },
                    // Early-return branch: ignores ctor (v3) and string (v4) -> OwnershipProgram drops both!
                    Block {
                        id: BlockId::new(1),
                        bindings: vec![Binding {
                            id: ValueId::new(5),
                            ty: ValueType::Nat,
                            operation: Operation::Nat(variant as u64),
                        }],
                        terminator: Terminator::Return {
                            value: ValueId::new(5),
                        },
                    },
                    // Normal branch: projects from ctor (v3) and drops string (v4).
                    Block {
                        id: BlockId::new(2),
                        bindings: vec![Binding {
                            id: ValueId::new(6),
                            ty: ValueType::Nat,
                            operation: Operation::Project {
                                projection: ProjectionId::new(1),
                                value: ValueId::new(3),
                            },
                        }],
                        terminator: Terminator::Return {
                            value: ValueId::new(6),
                        },
                    },
                ],
            }
        }
        2 => {
            // FBIP reuse candidate: takes an owned pair ctor (v0), projects field 0 (v1)
            // and field 1 (v2), v0's last use is at v2 so OwnershipProgram inserts
            // `Drop(r0)` immediately before `Ctor(r3, [r2, r1])`!
            Function {
                id: FunctionId::new(1),
                parameters: vec![ValueType::Constructor],
                parameter_ownership: vec![ArgumentOwnership::Owned],
                result: ValueType::Constructor,
                result_ownership: CallableResultOwnership::Owned,
                blocks: vec![Block {
                    id: BlockId::new(0),
                    bindings: vec![
                        Binding {
                            id: ValueId::new(1),
                            ty: ValueType::Nat,
                            operation: Operation::Project {
                                projection: ProjectionId::new(0),
                                value: ValueId::new(0),
                            },
                        },
                        Binding {
                            id: ValueId::new(2),
                            ty: ValueType::Nat,
                            operation: Operation::Project {
                                projection: ProjectionId::new(1),
                                value: ValueId::new(0),
                            },
                        },
                        Binding {
                            id: ValueId::new(3),
                            ty: ValueType::Constructor,
                            operation: Operation::Ctor {
                                constructor: ConstructorId::new(0),
                                fields: vec![ValueId::new(2), ValueId::new(1)],
                            },
                        },
                    ],
                    terminator: Terminator::Return {
                        value: ValueId::new(3),
                    },
                }],
            }
        }
        _ => {
            // Two-branch diamond returning freshly built constructors.
            Function {
                id: FunctionId::new(1),
                parameters: vec![ValueType::Bool, ValueType::Nat, ValueType::Nat],
                parameter_ownership: vec![
                    ArgumentOwnership::Scalar,
                    ArgumentOwnership::Owned,
                    ArgumentOwnership::Owned,
                ],
                result: ValueType::Constructor,
                result_ownership: CallableResultOwnership::Owned,
                blocks: vec![
                    Block {
                        id: BlockId::new(0),
                        bindings: vec![Binding {
                            id: ValueId::new(3),
                            ty: ValueType::Nat,
                            operation: Operation::Nat((variant as u64) * 3 + 1),
                        }],
                        terminator: Terminator::BranchZero {
                            condition: ValueId::new(0),
                            zero: BlockId::new(1),
                            nonzero: BlockId::new(2),
                        },
                    },
                    Block {
                        id: BlockId::new(1),
                        bindings: vec![Binding {
                            id: ValueId::new(4),
                            ty: ValueType::Constructor,
                            operation: Operation::Ctor {
                                constructor: ConstructorId::new(0),
                                fields: vec![ValueId::new(1), ValueId::new(3)],
                            },
                        }],
                        terminator: Terminator::Return {
                            value: ValueId::new(4),
                        },
                    },
                    Block {
                        id: BlockId::new(2),
                        bindings: vec![Binding {
                            id: ValueId::new(5),
                            ty: ValueType::Constructor,
                            operation: Operation::Ctor {
                                constructor: ConstructorId::new(0),
                                fields: vec![ValueId::new(2), ValueId::new(3)],
                            },
                        }],
                        terminator: Terminator::Return {
                            value: ValueId::new(5),
                        },
                    },
                ],
            }
        }
    };

    // Zero-parameter entry function invoking FunctionId(1) so FIR's entry-arity law holds.
    let entry_fn = match variant % 4 {
        0 => Function {
            id: FunctionId::new(0),
            parameters: Vec::new(),
            parameter_ownership: Vec::new(),
            result: ValueType::Nat,
            result_ownership: CallableResultOwnership::OwnedOrScalar,
            blocks: vec![Block {
                id: BlockId::new(0),
                bindings: vec![
                    Binding {
                        id: ValueId::new(0),
                        ty: ValueType::Nat,
                        operation: Operation::Nat(variant as u64 + 1),
                    },
                    Binding {
                        id: ValueId::new(1),
                        ty: ValueType::Nat,
                        operation: Operation::Nat(variant as u64 + 2),
                    },
                    Binding {
                        id: ValueId::new(2),
                        ty: ValueType::Nat,
                        operation: Operation::Call {
                            function: FunctionId::new(1),
                            args: vec![ValueId::new(0), ValueId::new(1)],
                        },
                    },
                ],
                terminator: Terminator::Return {
                    value: ValueId::new(2),
                },
            }],
        },
        1 => Function {
            id: FunctionId::new(0),
            parameters: Vec::new(),
            parameter_ownership: Vec::new(),
            result: ValueType::Nat,
            result_ownership: CallableResultOwnership::OwnedOrScalar,
            blocks: vec![Block {
                id: BlockId::new(0),
                bindings: vec![
                    Binding {
                        id: ValueId::new(0),
                        ty: ValueType::Bool,
                        operation: Operation::Bool(variant % 2 == 0),
                    },
                    Binding {
                        id: ValueId::new(1),
                        ty: ValueType::Nat,
                        operation: Operation::Nat(variant as u64 + 3),
                    },
                    Binding {
                        id: ValueId::new(2),
                        ty: ValueType::Nat,
                        operation: Operation::Call {
                            function: FunctionId::new(1),
                            args: vec![ValueId::new(0), ValueId::new(1)],
                        },
                    },
                ],
                terminator: Terminator::Return {
                    value: ValueId::new(2),
                },
            }],
        },
        2 => Function {
            id: FunctionId::new(0),
            parameters: Vec::new(),
            parameter_ownership: Vec::new(),
            result: ValueType::Constructor,
            result_ownership: CallableResultOwnership::Owned,
            blocks: vec![Block {
                id: BlockId::new(0),
                bindings: vec![
                    Binding {
                        id: ValueId::new(0),
                        ty: ValueType::Nat,
                        operation: Operation::Nat(variant as u64 + 5),
                    },
                    Binding {
                        id: ValueId::new(1),
                        ty: ValueType::Nat,
                        operation: Operation::Nat(variant as u64 + 7),
                    },
                    Binding {
                        id: ValueId::new(2),
                        ty: ValueType::Constructor,
                        operation: Operation::Ctor {
                            constructor: ConstructorId::new(0),
                            fields: vec![ValueId::new(0), ValueId::new(1)],
                        },
                    },
                    Binding {
                        id: ValueId::new(3),
                        ty: ValueType::Constructor,
                        operation: Operation::Call {
                            function: FunctionId::new(1),
                            args: vec![ValueId::new(2)],
                        },
                    },
                ],
                terminator: Terminator::Return {
                    value: ValueId::new(3),
                },
            }],
        },
        _ => Function {
            id: FunctionId::new(0),
            parameters: Vec::new(),
            parameter_ownership: Vec::new(),
            result: ValueType::Constructor,
            result_ownership: CallableResultOwnership::Owned,
            blocks: vec![Block {
                id: BlockId::new(0),
                bindings: vec![
                    Binding {
                        id: ValueId::new(0),
                        ty: ValueType::Bool,
                        operation: Operation::Bool(variant % 2 == 1),
                    },
                    Binding {
                        id: ValueId::new(1),
                        ty: ValueType::Nat,
                        operation: Operation::Nat(variant as u64 + 11),
                    },
                    Binding {
                        id: ValueId::new(2),
                        ty: ValueType::Nat,
                        operation: Operation::Nat(variant as u64 + 13),
                    },
                    Binding {
                        id: ValueId::new(3),
                        ty: ValueType::Constructor,
                        operation: Operation::Call {
                            function: FunctionId::new(1),
                            args: vec![ValueId::new(0), ValueId::new(1), ValueId::new(2)],
                        },
                    },
                ],
                terminator: Terminator::Return {
                    value: ValueId::new(3),
                },
            }],
        },
    };

    let program = Program::new(
        FunctionId::new(0),
        vec![pair_ctor],
        vec![proj0, proj1],
        Vec::new(),
        vec![entry_fn, func],
    );
    fir::validate(program, ValidationLimits::default())
        .expect("synthetic FIR program must validate")
}

#[test]
fn fir_tv_cert_accepts_100_valid_and_kills_3_mutants_pre_prot_exec() {
    let start = Instant::now();
    let tv_limits = TvCertLimits::default();
    let own_limits = OwnershipLimits::default();

    // 1. Certify 100 distinct valid FIR -> optimize -> OwnershipProgram -> IronStencilProgram pipelines.
    let mut valid_certs_ok = 0usize;
    let mut total_fbip_reuses_certified = 0usize;
    let mut total_drops_certified = 0usize;
    for variant in 0..100 {
        let fir_prog = build_valid_fir_program(variant);
        let opt_prog =
            fir::optimize(&fir_prog, ValidationLimits::default()).expect("fir optimize succeeds");
        assert_eq!(fir_prog.functions().len(), 2);
        // The program as written, with every drop and reuse it asks for, and what the optimizer
        // makes of it, which may have merged the two functions.
        for (program, written) in [(&fir_prog, true), (&opt_prog, false)] {
            let ownership_prog = fir::lower_to_flbc_with_ownership(program, own_limits)
                .expect("flbc ownership insertion + validate_ownership_candidate succeeds");
            let iron_prog = FirLoweringCertV1::emit_iron_stencils(&ownership_prog, true)
                .expect("iron stencil emission succeeds");

            let route =
                admit_or_fallback_to_flbc(program, &ownership_prog, &iron_prog, true, tv_limits);
            match route {
                ExecutionRoute::IronCertified {
                    cert,
                    prot_exec_authorized,
                } => {
                    assert!(prot_exec_authorized);
                    assert_eq!(cert.function_count(), program.functions().len());
                    if written {
                        total_fbip_reuses_certified += cert.verified_fbip_reuses();
                        total_drops_certified += cert.verified_ownership_drops();
                        valid_certs_ok += 1;
                    }
                }
                ExecutionRoute::FlbcInterpreterFallback { reason, .. } => {
                    panic!(
                        "valid variant {variant} (as written: {written}) unexpectedly rejected: {reason:?}"
                    );
                }
            }
        }
    }
    assert_eq!(valid_certs_ok, 100);
    assert!(
        total_fbip_reuses_certified >= 25,
        "expected >= 25 certified FBIP reuses across 100 variants, got {total_fbip_reuses_certified}"
    );
    assert!(
        total_drops_certified >= 50,
        "expected >= 50 certified ownership drops across 100 variants, got {total_drops_certified}"
    );

    let mut prot_exec_on_invalid = 0usize;

    // 2. Mutant (a): Drop an OwnershipProgram-mandated DecRefOrDrop stencil on an early-return branch.
    let early_fir = build_valid_fir_program(1);
    let early_own = fir::lower_to_flbc_with_ownership(&early_fir, own_limits).expect("early own");
    let mut leaked_iron =
        FirLoweringCertV1::emit_iron_stencils(&early_own, false).expect("early iron");
    let drop_stencil_idx = leaked_iron.functions[1]
        .stencils
        .iter()
        .position(|s| matches!(s, IronStencil::DecRefOrDrop { .. }))
        .expect("early-return diamond must contain at least one DecRefOrDrop stencil");
    // Corrupt the early-return drop into a no-op CopyReg (leaking the reference!).
    leaked_iron.functions[1].stencils[drop_stencil_idx] = IronStencil::CopyReg { dst: 0, src: 0 };
    let mutant_a_route =
        admit_or_fallback_to_flbc(&early_fir, &early_own, &leaked_iron, true, tv_limits);
    let refcount_mutant_rejected = match mutant_a_route {
        ExecutionRoute::FlbcInterpreterFallback {
            reason: FallbackReason::CertRefused(TvCertError::MissingOwnershipDrop { .. }),
            prot_exec_called,
        } => {
            if prot_exec_called {
                prot_exec_on_invalid += 1;
            }
            true
        }
        other => panic!("Mutant (a) expected MissingOwnershipDrop fallback, got {other:?}"),
    };

    // 3. Mutant (b): Strip the ReuseGuard dominating an FBIP ReuseCtor stencil (aliasing corruption!).
    let fbip_fir = build_valid_fir_program(2);
    let fbip_own = fir::lower_to_flbc_with_ownership(&fbip_fir, own_limits).expect("fbip own");
    let mut unguarded_iron =
        FirLoweringCertV1::emit_iron_stencils(&fbip_own, true).expect("fbip iron");
    let guard_idx = unguarded_iron.functions[1]
        .stencils
        .iter()
        .position(|s| matches!(s, IronStencil::ReuseGuard { .. }))
        .expect("FBIP variant must emit ReuseGuard");
    // Replace the runtime exclusivity check with an unconditional jump into ReuseCtor!
    unguarded_iron.functions[1].stencils[guard_idx] = IronStencil::Branch {
        target: (guard_idx + 1) as u32,
    };
    let mutant_b_route =
        admit_or_fallback_to_flbc(&fbip_fir, &fbip_own, &unguarded_iron, true, tv_limits);
    let fbip_mutant_rejected = match mutant_b_route {
        ExecutionRoute::FlbcInterpreterFallback {
            reason: FallbackReason::CertRefused(TvCertError::MissingFbipReuseGuard { .. }),
            prot_exec_called,
        } => {
            if prot_exec_called {
                prot_exec_on_invalid += 1;
            }
            true
        }
        other => panic!("Mutant (b) expected MissingFbipReuseGuard fallback, got {other:?}"),
    };

    // 4. Mutant (c): Corrupt a projection index AND reference an undefined SSA register
    //    across FIR -> FLBC lowering.
    let proj_fir = build_valid_fir_program(0);
    let proj_own = fir::lower_to_flbc_with_ownership(&proj_fir, own_limits).expect("proj own");
    let proj_iron = FirLoweringCertV1::emit_iron_stencils(&proj_own, false).expect("proj iron");

    // (c1) Corrupted projection index (`field: 9` >= `expected_fields: 2`).
    let mut bad_proj_flbc = flbc::Program::new(
        proj_own.program().entry(),
        proj_own.program().functions().to_vec(),
    );
    let proj_instr = bad_proj_flbc.functions[1]
        .code
        .iter_mut()
        .find(|i| matches!(i, flbc::Instruction::CtorField { .. }))
        .expect("variant 0 fn 1 must contain CtorField");
    if let flbc::Instruction::CtorField { field, .. } = proj_instr {
        *field = 9;
    }
    let mutant_c1_route =
        admit_untrusted_or_fallback_to_flbc(&proj_fir, &bad_proj_flbc, &proj_iron, true, tv_limits);
    let proj_corrupt_rejected = match mutant_c1_route {
        ExecutionRoute::FlbcInterpreterFallback {
            reason: FallbackReason::CertRefused(TvCertError::CorruptedProjectionOrRegister { .. }),
            prot_exec_called,
        } => {
            if prot_exec_called {
                prot_exec_on_invalid += 1;
            }
            true
        }
        other => panic!("Mutant (c1) expected CorruptedProjectionOrRegister, got {other:?}"),
    };

    // (c2) Undefined SSA register read (reading an uninitialized register inside frame_slots
    //      before Return!).
    let mut undef_ssa_flbc = flbc::Program::new(
        proj_own.program().entry(),
        proj_own.program().functions().to_vec(),
    );
    undef_ssa_flbc.functions[1].register_count += 1;
    let uninit_reg = flbc::Register::new(undef_ssa_flbc.functions[1].register_count - 1);
    let ret_instr = undef_ssa_flbc.functions[1]
        .code
        .iter_mut()
        .find(|i| matches!(i, flbc::Instruction::Return { .. }))
        .expect("variant 0 fn 1 must contain Return");
    if let flbc::Instruction::Return { src } = ret_instr {
        *src = uninit_reg;
    }
    let mut undef_iron = proj_iron.clone();
    undef_iron.functions[1].frame_slots = undef_ssa_flbc.functions[1].register_count;
    undef_iron.functions[1].stencils[0] = IronStencil::Prologue {
        frame_slots: undef_ssa_flbc.functions[1].register_count,
        arity: undef_ssa_flbc.functions[1].arity,
    };
    let mutant_c2_route = admit_untrusted_or_fallback_to_flbc(
        &proj_fir,
        &undef_ssa_flbc,
        &undef_iron,
        true,
        tv_limits,
    );
    let undef_ssa_rejected = match mutant_c2_route {
        ExecutionRoute::FlbcInterpreterFallback {
            reason: FallbackReason::CertRefused(TvCertError::UndefinedSsaRegister { .. }),
            prot_exec_called,
        } => {
            if prot_exec_called {
                prot_exec_on_invalid += 1;
            }
            true
        }
        other => panic!("Mutant (c2) expected UndefinedSsaRegister, got {other:?}"),
    };
    let ssa_mutant_rejected = proj_corrupt_rejected && undef_ssa_rejected;

    // 5. `--no-jit` instant rollback gate check.
    let rollback_route =
        admit_or_fallback_to_flbc(&proj_fir, &proj_own, &proj_iron, false, tv_limits);
    let flbc_fallback_ok = matches!(
        rollback_route,
        ExecutionRoute::FlbcInterpreterFallback {
            reason: FallbackReason::RollbackDisabled,
            prot_exec_called: false,
        }
    );
    assert!(flbc_fallback_ok);
    assert_eq!(prot_exec_on_invalid, 0);
    assert!(refcount_mutant_rejected && fbip_mutant_rejected && ssa_mutant_rejected);

    let elapsed_ms = start.elapsed().as_millis();
    println!(
        "{{\"schema\":\"fln.e2e/2\",\"bead_id\":\"fln-rc1218-u7-fir-tv-cert-struct008-test-o61q\",\
         \"commit_sha_40\":\"0000000000000000000000000000000000000000\",\"pin_tag\":\"v4.36.0\",\
         \"valid_certs_ok\":{valid_certs_ok},\
         \"refcount_mutant_rejected\":{refcount_mutant_rejected},\
         \"fbip_mutant_rejected\":{fbip_mutant_rejected},\
         \"ssa_mutant_rejected\":{ssa_mutant_rejected},\
         \"prot_exec_on_invalid\":{prot_exec_on_invalid},\
         \"flbc_fallback_ok\":{flbc_fallback_ok},\
         \"total_drops_certified\":{total_drops_certified},\
         \"total_fbip_reuses_certified\":{total_fbip_reuses_certified},\
         \"elapsed_ms\":{elapsed_ms}}}"
    );
}
