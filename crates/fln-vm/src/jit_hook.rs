//! Rank-11 certified JIT tier hook (`JitTierBackend`) with zero `fln-elab` or
//! `fln-kernel` dependency (`FLN-STRUCT-008` architectural pin).
//!
//! `fln-unsafe-jit` (rank 12, `unsafe-boundary`) may depend on `fln-vm` (rank 11)
//! ONLY because `fln-vm` NEVER depends on `fln-elab` (rank 9 -> `fln-kernel` rank 6).
//! Native Mirror trampolines live above both in `crates/fln` (rank 19), preserving
//! D3 law (a).
//!
//! Every `JitTierBackend::compile_certified` call requires an unforgeable
//! [`FirLoweringCertV1`] proof token minted by `fln-comp::tv_cert`; on any
//! certificate refusal or `--no-jit` rollback, [`CertifiedDispatchRouter`] falls
//! back fail-closed to the safe Golem FLBC interpreter without invoking `PROT_EXEC`.

#![forbid(unsafe_code)]

use fln_comp::fir;
use fln_comp::flbc;
use fln_comp::tv_cert::{
    ExecutionRoute, FallbackReason, FirLoweringCertV1, IronStencilProgram, TvCertLimits,
    admit_or_fallback_to_flbc,
};
use std::fmt;

/// Handle returned by a certified JIT tier after admitting a verified stencil program.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompiledTierHandle {
    pub backend_name: &'static str,
    pub commitment_fnv1a64: u64,
    pub prot_exec_mapped: bool,
}

/// Errors raised by a JIT tier backend after certificate admission.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum JitTierError {
    Disabled,
    BackendFault(String),
}

impl fmt::Display for JitTierError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Disabled => write!(f, "jit tier disabled"),
            Self::BackendFault(detail) => write!(f, "jit tier backend fault: {detail}"),
        }
    }
}

impl std::error::Error for JitTierError {}

/// Rank-11 seam implemented by certified JIT tiers (including `fln-unsafe-jit` at
/// rank 12). The `&FirLoweringCertV1` argument makes uncertified `PROT_EXEC` mapping
/// unrepresentable through this trait.
pub trait JitTierBackend {
    fn backend_name(&self) -> &'static str;

    fn compile_certified(
        &mut self,
        cert: &FirLoweringCertV1,
        stencils: &IronStencilProgram,
    ) -> Result<CompiledTierHandle, JitTierError>;
}

/// Default always-safe fallback backend (never maps executable memory).
#[derive(Clone, Copy, Debug, Default)]
pub struct SafeFlbcFallbackBackend;

impl JitTierBackend for SafeFlbcFallbackBackend {
    fn backend_name(&self) -> &'static str {
        "golem-flbc-safe-fallback"
    }

    fn compile_certified(
        &mut self,
        cert: &FirLoweringCertV1,
        _stencils: &IronStencilProgram,
    ) -> Result<CompiledTierHandle, JitTierError> {
        Ok(CompiledTierHandle {
            backend_name: self.backend_name(),
            commitment_fnv1a64: cert.commitment_fnv1a64(),
            prot_exec_mapped: false,
        })
    }
}

/// Dispatch outcome reported by [`CertifiedDispatchRouter`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DispatchOutcome {
    ExecutedIronTier(CompiledTierHandle),
    FellBackToFlbc { reason: FallbackReason },
}

/// Fail-closed pre-`PROT_EXEC` dispatcher tracking exact admission and fallback counts.
pub struct CertifiedDispatchRouter<B: JitTierBackend> {
    backend: B,
    allow_jit: bool,
    limits: TvCertLimits,
    prot_exec_invocations: usize,
    flbc_fallbacks: usize,
}

impl<B: JitTierBackend> CertifiedDispatchRouter<B> {
    pub const fn new(backend: B, allow_jit: bool, limits: TvCertLimits) -> Self {
        Self {
            backend,
            allow_jit,
            limits,
            prot_exec_invocations: 0,
            flbc_fallbacks: 0,
        }
    }

    pub const fn prot_exec_invocations(&self) -> usize {
        self.prot_exec_invocations
    }

    pub const fn flbc_fallbacks(&self) -> usize {
        self.flbc_fallbacks
    }

    pub fn dispatch(
        &mut self,
        fir_program: &fir::ValidatedProgram,
        ownership_program: &flbc::OwnershipProgram,
        iron_program: &IronStencilProgram,
    ) -> DispatchOutcome {
        match admit_or_fallback_to_flbc(
            fir_program,
            ownership_program,
            iron_program,
            self.allow_jit,
            self.limits,
        ) {
            ExecutionRoute::IronCertified { cert, .. } => {
                match self.backend.compile_certified(&cert, iron_program) {
                    Ok(handle) => {
                        if handle.prot_exec_mapped {
                            self.prot_exec_invocations += 1;
                        }
                        DispatchOutcome::ExecutedIronTier(handle)
                    }
                    Err(err) => {
                        self.flbc_fallbacks += 1;
                        DispatchOutcome::FellBackToFlbc {
                            reason: FallbackReason::CertRefused(
                                fln_comp::tv_cert::TvCertError::MalformedStencilLayout {
                                    function: 0,
                                    detail: err.to_string(),
                                },
                            ),
                        }
                    }
                }
            }
            ExecutionRoute::FlbcInterpreterFallback { reason, .. } => {
                self.flbc_fallbacks += 1;
                DispatchOutcome::FellBackToFlbc { reason }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_comp::fir::{
        self, Binding, Block, BlockId, Function, FunctionId, Operation, Program, Terminator,
        ValidationLimits, ValueId, ValueType,
    };
    use fln_comp::flbc::{CallableResultOwnership, OwnershipLimits};
    use fln_comp::tv_cert::{FirLoweringCertV1, IronStencil, TvCertError};

    struct CountingProtExecBackend {
        calls: usize,
    }

    impl JitTierBackend for CountingProtExecBackend {
        fn backend_name(&self) -> &'static str {
            "counting-iron-tier-probe"
        }

        fn compile_certified(
            &mut self,
            cert: &FirLoweringCertV1,
            _stencils: &IronStencilProgram,
        ) -> Result<CompiledTierHandle, JitTierError> {
            self.calls += 1;
            Ok(CompiledTierHandle {
                backend_name: self.backend_name(),
                commitment_fnv1a64: cert.commitment_fnv1a64(),
                prot_exec_mapped: true,
            })
        }
    }

    fn minimal_valid_fir() -> fir::ValidatedProgram {
        let entry = Function {
            id: FunctionId::new(0),
            parameters: Vec::new(),
            parameter_ownership: Vec::new(),
            result: ValueType::Nat,
            result_ownership: CallableResultOwnership::OwnedOrScalar,
            blocks: vec![Block {
                id: BlockId::new(0),
                bindings: vec![Binding {
                    id: ValueId::new(0),
                    ty: ValueType::Nat,
                    operation: Operation::Nat(42),
                }],
                terminator: Terminator::Return {
                    value: ValueId::new(0),
                },
            }],
        };
        fir::validate(
            Program::new(
                FunctionId::new(0),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                vec![entry],
            ),
            ValidationLimits::default(),
        )
        .expect("minimal FIR validates")
    }

    #[test]
    fn certified_router_blocks_prot_exec_on_invalid_and_no_jit_rollback() {
        let fir_prog = minimal_valid_fir();
        let own_prog =
            fir::lower_to_flbc_with_ownership(&fir_prog, OwnershipLimits::default()).expect("own");
        let iron_prog = FirLoweringCertV1::emit_iron_stencils(&own_prog, true).expect("iron");

        // 1. Valid certified program authorizes backend execution once.
        let mut router = CertifiedDispatchRouter::new(
            CountingProtExecBackend { calls: 0 },
            true,
            TvCertLimits::default(),
        );
        let ok = router.dispatch(&fir_prog, &own_prog, &iron_prog);
        assert!(matches!(ok, DispatchOutcome::ExecutedIronTier(h) if h.prot_exec_mapped));
        assert_eq!(router.prot_exec_invocations(), 1);
        assert_eq!(router.flbc_fallbacks(), 0);

        // 2. Corrupted stencil (unguarded ReuseCtor) refuses pre-PROT_EXEC and falls back.
        let mut bad_iron = iron_prog.clone();
        bad_iron.functions[0].stencils.insert(
            1,
            IronStencil::ReuseCtor {
                dst: 0,
                slot: 0,
                tag: 0,
                fields: Vec::new(),
                scalar_bytes: 0,
            },
        );
        bad_iron.functions[0].pc_to_stencil[0] = 2;
        let refused = router.dispatch(&fir_prog, &own_prog, &bad_iron);
        assert!(matches!(
            refused,
            DispatchOutcome::FellBackToFlbc {
                reason: FallbackReason::CertRefused(TvCertError::MissingFbipReuseGuard { .. })
            }
        ));
        assert_eq!(router.prot_exec_invocations(), 1);
        assert_eq!(router.flbc_fallbacks(), 1);

        // 3. `--no-jit` rollback never calls PROT_EXEC.
        let mut no_jit = CertifiedDispatchRouter::new(
            CountingProtExecBackend { calls: 0 },
            false,
            TvCertLimits::default(),
        );
        let rolled_back = no_jit.dispatch(&fir_prog, &own_prog, &iron_prog);
        assert!(matches!(
            rolled_back,
            DispatchOutcome::FellBackToFlbc {
                reason: FallbackReason::RollbackDisabled
            }
        ));
        assert_eq!(no_jit.prot_exec_invocations(), 0);
        assert_eq!(no_jit.flbc_fallbacks(), 1);
    }
}
