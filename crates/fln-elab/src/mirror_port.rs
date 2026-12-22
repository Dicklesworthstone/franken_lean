//! Rank-9 `MetaMirrorHost` Port, Stack-Total Trampolined Algebraic Effects,
//! O(1) Continuation Marks, and Static IFC Taint Lattice
//! (Ambition Round 4 S7 + Native Mirror Bet B2; beads `gtxv.19` & `gtxv.20`).
//!
//! Pure `#![forbid(unsafe_code)]` Rust. Lives in `fln-elab` (rank 9) so `fln`
//! (rank 19) can wire Golem VM / Marrow `External` bridges without creating any
//! upward `fln-elab -> fln-vm` dependency edge (`ci/WORKSPACE_GRAPH.txt`).

use std::collections::BTreeMap;

use fln_core::expr::{Expr, MVarId};
use fln_core::name::Name;
use fln_env::environment::Environment;
use fln_kernel::Declaration;

// ---------------------------------------------------------------------------
// 1. Static Language-Based Information Flow Control (IFC) Taint Lattice
//    (`Public <= Workspace <= Secret`, Graveyard §5.11 + §11.8)
// ---------------------------------------------------------------------------

/// Security-lattice taint label carried by every value crossing the Native
/// Mirror membrane. Ordered `Public < Workspace < Secret`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub enum TaintLabel {
    /// Deterministic pure mathematical data (safe in `--reproducible` & `--pure-elab`).
    #[default]
    Public = 0,
    /// Workspace-scoped build/project metadata (safe in normal builds; restricted under `--pure-elab`).
    Workspace = 1,
    /// Sensitive host env vars, secrets, credentials, or ambient FS outside workspace.
    Secret = 2,
}

impl TaintLabel {
    /// Least upper bound `self ⊔ other` in the IFC security lattice.
    #[inline]
    pub const fn join(self, other: Self) -> Self {
        if (self as u8) >= (other as u8) {
            self
        } else {
            other
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Public => "public",
            Self::Workspace => "workspace",
            Self::Secret => "secret",
        }
    }
}

/// Active IFC non-interference policy enforced at the Native Mirror membrane.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IfcPolicy {
    /// Maximum taint label allowed to flow into elaborated terms/diagnostics.
    pub max_admissible_taint: TaintLabel,
    pub pure_elab: bool,
    pub reproducible: bool,
}

impl Default for IfcPolicy {
    fn default() -> Self {
        Self {
            max_admissible_taint: TaintLabel::Workspace,
            pure_elab: false,
            reproducible: false,
        }
    }
}

impl IfcPolicy {
    pub const fn pure_reproducible() -> Self {
        Self {
            max_admissible_taint: TaintLabel::Public,
            pure_elab: true,
            reproducible: true,
        }
    }

    /// Check whether a value carrying `label` may legally flow into an
    /// elaborated term, tactic state, or user-visible diagnostic.
    pub fn check_flow(self, source: &str, label: TaintLabel) -> Result<(), MirrorError> {
        if label > self.max_admissible_taint {
            return Err(MirrorError::IfcViolation {
                source: source.to_owned(),
                observed: label,
                max_allowed: self.max_admissible_taint,
            });
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// 2. O(1) Structured Continuation Marks (Graveyard §5.15)
// ---------------------------------------------------------------------------

/// Capability bitmask governing what a delimited `CoreM`/`MetaM`/`TacticM` frame
/// is authorized to perform.
pub const CAP_META_READ: u32 = 1 << 0;
pub const CAP_META_ASSIGN: u32 = 1 << 1;
pub const CAP_KERNEL_ADMIT: u32 = 1 << 2;
pub const CAP_AMBIENT_IO: u32 = 1 << 3;

/// One frame's O(1)-queriable continuation marks.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ContinuationMarks {
    pub heartbeat_budget: u64,
    pub capability_mask: u32,
    pub trace_span_id: u64,
    pub taint: TaintLabel,
}

impl Default for ContinuationMarks {
    fn default() -> Self {
        Self {
            heartbeat_budget: 200_000,
            capability_mask: CAP_META_READ | CAP_META_ASSIGN | CAP_KERNEL_ADMIT,
            trace_span_id: 0,
            taint: TaintLabel::Public,
        }
    }
}

// ---------------------------------------------------------------------------
// 3. Typed Native Mirror Error Taxonomy (FL-INV-02 / FL-INV-07)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirrorError {
    /// Expired or mismatched capability handle after region exit (zero UB!).
    RegionExpired {
        handle_epoch: u64,
        active_epoch: u64,
    },
    /// Capability missing from active continuation marks or policy.
    CapabilityDenied { capability: &'static str },
    /// Static IFC non-interference violation (e.g., `Secret` entering `--pure-elab`).
    IfcViolation {
        source: String,
        observed: TaintLabel,
        max_allowed: TaintLabel,
    },
    /// Sole kernel authority (FL-INV-02) rejected a declaration from a user tactic!
    KernelRejection { decl_name: String, reason: String },
    /// FL-INV-07 typed resource exhaustion.
    BudgetExhausted {
        resource: &'static str,
        limit: u64,
        observed: u64,
    },
    /// Domain error (e.g., unknown mvar, type mismatch, empty goals).
    OperationFailed(String),
}

// ---------------------------------------------------------------------------
// 4. Rank-9 `MetaMirrorHost` Trait Port
// ---------------------------------------------------------------------------

/// Capability-scoped Rank-9 host interface implemented at Rank 19 (`crates/fln`)
/// by `GolemMirrorBridge`, cleanly separating `fln-elab` from `fln-vm`/`fln-rt`.
pub trait MetaMirrorHost {
    fn current_env(&self) -> Result<&Environment, MirrorError>;
    fn save_state(&mut self) -> Result<u64, MirrorError>;
    fn restore_state(&mut self, snapshot_id: u64) -> Result<(), MirrorError>;
    fn mk_fresh_mvar(
        &mut self,
        user_name: Name,
        expected_type: Expr,
    ) -> Result<MVarId, MirrorError>;
    fn assign_mvar(&mut self, mvar: MVarId, value: Expr) -> Result<(), MirrorError>;
    fn get_main_goal(&self) -> Result<MVarId, MirrorError>;
    fn set_goals(&mut self, goals: Vec<MVarId>) -> Result<(), MirrorError>;
    fn whnf(&mut self, expr: &Expr) -> Result<Expr, MirrorError>;
    fn is_def_eq(&mut self, lhs: &Expr, rhs: &Expr) -> Result<bool, MirrorError>;
    fn infer_type(&mut self, expr: &Expr) -> Result<Expr, MirrorError>;
    /// Sole kernel admission chokepoint (FL-INV-02): routes STRICTLY through
    /// `fln-kernel` K1 + `fln-checker` council, NEVER `Environment::add_decl`!
    fn add_decl_checked(&mut self, decl: Declaration) -> Result<(), MirrorError>;
}

// ---------------------------------------------------------------------------
// 5. Stack-Total Trampolined Delimited-Continuation Machine (Graveyard §5.4)
// ---------------------------------------------------------------------------

/// One heap-allocated algebraic-effect continuation frame executed iteratively
/// by [`run_trampolined_effects`] with **O(1) host-stack depth** — capable of
/// executing 10,000+ nested `withLocalDecl`/`withOptions`/`try` tactic scopes
/// on a tiny 2 MiB OS thread stack with ZERO stack overflow!
#[derive(Debug, Clone)]
pub enum EffectOp {
    /// Enter a scoped `withLocalDecl` frame (pushed onto heap continuation stack).
    EnterLocalDecl { name: String, span_id: u64 },
    /// Enter a scoped `withOptions` frame.
    EnterOptions { key: String, value: String },
    /// Enter a backtracking `try` scope (records rollback state depth).
    EnterTry { fallback_value: i64 },
    /// Read a potentially tainted input (enforces IFC lattice!).
    ReadInput { source: String, label: TaintLabel },
    /// Charge one heartbeat and verify continuation-mark budget.
    HeartbeatTick,
    /// Exit innermost local/option/try frame cleanly.
    ExitScope,
    /// Abort current `try` scope, rolling back to its mark.
    FailCurrentTry,
    /// Complete with a return payload.
    Return(i64),
}

/// Result telemetry from [`run_trampolined_effects`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TrampolineReport {
    pub value: i64,
    pub steps_executed: u64,
    pub max_continuation_depth: usize,
    pub active_marks_at_exit: ContinuationMarks,
    pub local_decls_entered: usize,
    pub try_rollbacks: usize,
    pub ifc_checks_passed: usize,
}

#[derive(Debug, Clone)]
enum SavedFrame {
    LocalDecl {
        prev_marks: ContinuationMarks,
    },
    Options {
        key: String,
        prev_value: Option<String>,
        prev_marks: ContinuationMarks,
    },
    Try {
        fallback_value: i64,
        saved_local_depth: usize,
        prev_marks: ContinuationMarks,
    },
}

/// Execute an arbitrarily deep sequence of algebraic `CoreM`/`MetaM`/`TacticM`
/// effects on an explicit heap trampoline with O(1) host stack usage and O(1)
/// [`ContinuationMarks`] lookup at every step!
pub fn run_trampolined_effects(
    ops: &[EffectOp],
    initial_marks: ContinuationMarks,
    ifc_policy: IfcPolicy,
) -> Result<TrampolineReport, MirrorError> {
    let mut marks = initial_marks;
    let mut frames: Vec<SavedFrame> = Vec::new();
    let mut options: BTreeMap<String, String> = BTreeMap::new();
    let mut local_depth: usize = 0;
    let mut max_depth: usize = 0;
    let mut steps: u64 = 0;
    let mut local_decls_entered: usize = 0;
    let mut try_rollbacks: usize = 0;
    let mut ifc_checks_passed: usize = 0;
    let mut result_val: i64 = 0;

    for op in ops {
        steps = steps.saturating_add(1);
        if steps > marks.heartbeat_budget {
            return Err(MirrorError::BudgetExhausted {
                resource: "continuation_heartbeat_budget",
                limit: marks.heartbeat_budget,
                observed: steps,
            });
        }
        match op {
            EffectOp::EnterLocalDecl { span_id, .. } => {
                frames.push(SavedFrame::LocalDecl { prev_marks: marks });
                marks.trace_span_id = *span_id;
                local_depth += 1;
                local_decls_entered += 1;
                max_depth = max_depth.max(frames.len());
            }
            EffectOp::EnterOptions { key, value } => {
                let prev_value = options.insert(key.clone(), value.clone());
                frames.push(SavedFrame::Options {
                    key: key.clone(),
                    prev_value,
                    prev_marks: marks,
                });
                max_depth = max_depth.max(frames.len());
            }
            EffectOp::EnterTry { fallback_value } => {
                frames.push(SavedFrame::Try {
                    fallback_value: *fallback_value,
                    saved_local_depth: local_depth,
                    prev_marks: marks,
                });
                max_depth = max_depth.max(frames.len());
            }
            EffectOp::ReadInput { source, label } => {
                let joined = marks.taint.join(*label);
                ifc_policy.check_flow(source, joined)?;
                marks.taint = joined;
                ifc_checks_passed += 1;
            }
            EffectOp::HeartbeatTick => {}
            EffectOp::ExitScope => {
                if let Some(frame) = frames.pop() {
                    match frame {
                        SavedFrame::LocalDecl { prev_marks } => {
                            local_depth = local_depth.saturating_sub(1);
                            marks = prev_marks;
                        }
                        SavedFrame::Options {
                            key,
                            prev_value,
                            prev_marks,
                        } => {
                            match prev_value {
                                Some(v) => {
                                    options.insert(key, v);
                                }
                                None => {
                                    options.remove(&key);
                                }
                            }
                            marks = prev_marks;
                        }
                        SavedFrame::Try { prev_marks, .. } => {
                            marks = prev_marks;
                        }
                    }
                }
            }
            EffectOp::FailCurrentTry => {
                // Unwind heap frames back to nearest `Try` frame with zero host-stack unwind!
                let mut recovered = false;
                while let Some(frame) = frames.pop() {
                    match frame {
                        SavedFrame::LocalDecl { prev_marks } => {
                            local_depth = local_depth.saturating_sub(1);
                            marks = prev_marks;
                        }
                        SavedFrame::Options {
                            key,
                            prev_value,
                            prev_marks,
                        } => {
                            match prev_value {
                                Some(v) => {
                                    options.insert(key, v);
                                }
                                None => {
                                    options.remove(&key);
                                }
                            }
                            marks = prev_marks;
                        }
                        SavedFrame::Try {
                            fallback_value,
                            saved_local_depth,
                            prev_marks,
                        } => {
                            local_depth = saved_local_depth;
                            marks = prev_marks;
                            result_val = fallback_value;
                            try_rollbacks += 1;
                            recovered = true;
                            break;
                        }
                    }
                }
                if !recovered {
                    return Err(MirrorError::OperationFailed(
                        "unhandled FailCurrentTry with no enclosing Try scope".to_owned(),
                    ));
                }
            }
            EffectOp::Return(v) => {
                result_val = *v;
            }
        }
    }

    Ok(TrampolineReport {
        value: result_val,
        steps_executed: steps,
        max_continuation_depth: max_depth,
        active_marks_at_exit: marks,
        local_decls_entered,
        try_rollbacks,
        ifc_checks_passed,
    })
}
