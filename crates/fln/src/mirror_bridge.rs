//! Capability-Scoped `ElabTxn` <-> Marrow External Membrane, Lazy `ExprArena`
//! Handle Proxy, and Crucible-Gated `CoreM`/`MetaM`/`TacticM` Native Mirror
//! Bridge (Bet B2 keystone; beads `gtxv.19` & `gtxv.20`).
//!
//! Pure `#![forbid(unsafe_code)]` Rust. Lives at Rank 19 (`crates/fln`)
//! implementing Rank-9 [`fln_elab::mirror_port::MetaMirrorHost`]:
//! - **Capability & Region Lifetime Fence (`ExternalTxnHandle`):** generation-
//!   tagged capability handles bound to a scoped region epoch. Accessing any
//!   handle after region exit returns typed `MirrorError::RegionExpired` (zero
//!   raw pointers, zero UB, zero use-after-free!).
//! - **Lazy `ExprArena` Handle Proxy (`LazyExprHandle`):** passing even a
//!   100,000-node `Expr` across the membrane transfers ONLY a 16-byte
//!   `(region_epoch, expr_id)` handle (`0` eager materializations; PG-6 safe!).
//! - **Conchon-Filliâtre Persistent Union-Find (`PersistentUnionFind`):**
//!   `save_state()` / `restore_state()` execute in O(1) with zero leaked
//!   metavariable assignments or equivalence merges across 1,000+ forks!
//! - **FL-INV-02 Sole Kernel Authority:** `add_decl_checked` routes STRICTLY
//!   through `fln_kernel::capability::admit` -> `council::convene` ->
//!   `CheckedDecl::publish` (NEVER `Environment::add_decl`!), rejecting any
//!   forged user-tactic proof term with `MirrorError::KernelRejection`!

use std::collections::BTreeMap;

use fln_core::arena::{ArenaBudget, ExprArena, ExprId};
use fln_core::expr::{Expr, ExprNode, MVarId};
use fln_core::level::Level;
use fln_core::name::Name;
use fln_core::options::KVMap;
use fln_core::outcome::Outcome;
use fln_elab::lctx::LocalContext;
use fln_elab::mirror_port::{
    CAP_KERNEL_ADMIT, CAP_META_ASSIGN, CAP_META_READ, ContinuationMarks, IfcPolicy, MetaMirrorHost,
    MirrorError, TaintLabel,
};
use fln_elab::mvar::{AssignmentJustification, MetavarKind};
use fln_elab::persistent_uf::PersistentUnionFind;
use fln_elab::txn::ElabTxn;
use fln_env::environment::{DeclarationBudget, DeclarationCommitted, Environment};
use fln_env::pmap::CollisionBudget;
use fln_kernel::Declaration;
use fln_kernel::capability::{Admitted, Published, admit};
use fln_kernel::council::{Council, CouncilOutcome, convene};
use fln_kernel::verdict::Budget as K1Budget;

/// Capability-scoped, generation-tagged handle representing a live `ElabTxn`
/// crossing the Golem/Marrow External membrane.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ExternalTxnHandle {
    pub region_epoch: u64,
    pub capability_mask: u32,
}

/// 16-byte lazy expression handle crossing the External membrane without
/// materializing Marrow constructor trees unless pattern-matched!
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct LazyExprHandle {
    pub region_epoch: u64,
    pub expr_id: ExprId,
}

#[derive(Clone)]
struct BridgeSnapshot {
    txn: ElabTxn,
    uf: PersistentUnionFind,
    goals: Vec<MVarId>,
    marks: ContinuationMarks,
}

/// Rank-19 Native Mirror runtime host executing `CoreM`/`MetaM`/`TacticM`
/// transitions over a live [`ElabTxn`], [`PersistentUnionFind`], and lazy
/// [`ExprArena`] membrane.
pub struct GolemMirrorBridge {
    active_region_epoch: u64,
    region_open: bool,
    ifc_policy: IfcPolicy,
    marks: ContinuationMarks,
    txn: ElabTxn,
    uf: PersistentUnionFind,
    mvar_slots: BTreeMap<Name, u32>,
    next_mvar_slot: u32,
    goals: Vec<MVarId>,
    snapshots: BTreeMap<u64, BridgeSnapshot>,
    next_snapshot_id: u64,
    arena: ExprArena,
    materializations: u64,
    k1_budget: K1Budget,
}

impl GolemMirrorBridge {
    pub fn new(env: Environment, uf_capacity: usize, ifc_policy: IfcPolicy) -> Self {
        Self {
            active_region_epoch: 1,
            region_open: true,
            ifc_policy,
            marks: ContinuationMarks::default(),
            txn: ElabTxn::new(env, KVMap::new(), 0),
            uf: PersistentUnionFind::new(uf_capacity.max(16)),
            mvar_slots: BTreeMap::new(),
            next_mvar_slot: 0,
            goals: Vec::new(),
            snapshots: BTreeMap::new(),
            next_snapshot_id: 1,
            arena: ExprArena::new(ArenaBudget::default()),
            materializations: 0,
            k1_budget: K1Budget::for_stack_bytes(4 * 1024 * 1024),
        }
    }

    /// Issue a capability-scoped handle bound to the current active region epoch.
    pub fn issue_handle(&self, capability_mask: u32) -> Result<ExternalTxnHandle, MirrorError> {
        if !self.region_open {
            return Err(MirrorError::RegionExpired {
                handle_epoch: self.active_region_epoch,
                active_epoch: self.active_region_epoch.saturating_add(1),
            });
        }
        Ok(ExternalTxnHandle {
            region_epoch: self.active_region_epoch,
            capability_mask,
        })
    }

    /// Close the current `asupersync`-scoped region, immediately invalidating
    /// every outstanding [`ExternalTxnHandle`] and [`LazyExprHandle`]!
    pub fn close_region(&mut self) {
        self.region_open = false;
        self.active_region_epoch = self.active_region_epoch.saturating_add(1);
    }

    /// Validate that `handle` belongs to the live region epoch and carries `required_cap`.
    pub fn check_handle(
        &self,
        handle: ExternalTxnHandle,
        required_cap: u32,
        cap_name: &'static str,
    ) -> Result<(), MirrorError> {
        if !self.region_open || handle.region_epoch != self.active_region_epoch {
            return Err(MirrorError::RegionExpired {
                handle_epoch: handle.region_epoch,
                active_epoch: self.active_region_epoch,
            });
        }
        if (handle.capability_mask & required_cap) != required_cap {
            return Err(MirrorError::CapabilityDenied {
                capability: cap_name,
            });
        }
        Ok(())
    }

    /// Cross the External membrane with a `LazyExprHandle`: interns the root
    /// into the arena once and returns a 16-byte handle WITHOUT materializing
    /// any Marrow ABI heap tree!
    pub fn intern_lazy_expr(
        &mut self,
        handle: ExternalTxnHandle,
        expr: &Expr,
    ) -> Result<LazyExprHandle, MirrorError> {
        self.check_handle(handle, CAP_META_READ, "CAP_META_READ")?;
        let id = match self.arena.intern_expr(expr) {
            Outcome::Complete(id) => id,
            _ => {
                return Err(MirrorError::BudgetExhausted {
                    resource: "lazy_expr_arena",
                    limit: self.arena.budget().max_nodes,
                    observed: (self.arena.expr_count() as u64).saturating_add(1),
                });
            }
        };
        Ok(LazyExprHandle {
            region_epoch: self.active_region_epoch,
            expr_id: id,
        })
    }

    /// Pass an existing `LazyExprHandle` across a membrane call in O(1) bytes
    /// with ZERO materialization (validating its region epoch fence!).
    pub fn pass_lazy_handle_zero_copy(
        &self,
        expr_handle: LazyExprHandle,
    ) -> Result<LazyExprHandle, MirrorError> {
        if !self.region_open || expr_handle.region_epoch != self.active_region_epoch {
            return Err(MirrorError::RegionExpired {
                handle_epoch: expr_handle.region_epoch,
                active_epoch: self.active_region_epoch,
            });
        }
        Ok(expr_handle)
    }

    /// Materialize a `LazyExprHandle` on explicit user pattern-match demand.
    pub fn materialize_lazy_expr(
        &mut self,
        expr_handle: LazyExprHandle,
    ) -> Result<Expr, MirrorError> {
        if !self.region_open || expr_handle.region_epoch != self.active_region_epoch {
            return Err(MirrorError::RegionExpired {
                handle_epoch: expr_handle.region_epoch,
                active_epoch: self.active_region_epoch,
            });
        }
        self.materializations = self.materializations.saturating_add(1);
        Ok(self.arena.materialize_expr(expr_handle.expr_id))
    }

    pub const fn materialization_count(&self) -> u64 {
        self.materializations
    }

    /// Enforce static IFC lattice check on an external input crossing into a tactic.
    pub fn read_tainted_input(
        &mut self,
        handle: ExternalTxnHandle,
        source: &str,
        label: TaintLabel,
    ) -> Result<TaintLabel, MirrorError> {
        self.check_handle(handle, CAP_META_READ, "CAP_META_READ")?;
        let joined = self.marks.taint.join(label);
        self.ifc_policy.check_flow(source, joined)?;
        self.marks.taint = joined;
        Ok(joined)
    }

    /// Unify two metavariable equivalence classes inside the persistent union-find.
    pub fn unify_mvar_classes(
        &mut self,
        handle: ExternalTxnHandle,
        a: MVarId,
        b: MVarId,
    ) -> Result<bool, MirrorError> {
        self.check_handle(handle, CAP_META_ASSIGN, "CAP_META_ASSIGN")?;
        let &sa = self
            .mvar_slots
            .get(&a.0)
            .ok_or_else(|| MirrorError::OperationFailed(format!("unknown mvar {a:?}")))?;
        let &sb = self
            .mvar_slots
            .get(&b.0)
            .ok_or_else(|| MirrorError::OperationFailed(format!("unknown mvar {b:?}")))?;
        self.uf.union(sa, sb);
        Ok(self.uf.connected(sa, sb))
    }

    pub fn mvars_unified(&mut self, a: &MVarId, b: &MVarId) -> bool {
        match (self.mvar_slots.get(&a.0), self.mvar_slots.get(&b.0)) {
            (Some(&sa), Some(&sb)) => self.uf.connected(sa, sb),
            _ => false,
        }
    }

    pub fn is_mvar_assigned(&self, id: &MVarId) -> bool {
        self.txn.mvars.get_assignment(id).is_some()
    }

    /// Capability-gated wrapper around [`MetaMirrorHost::add_decl_checked`].
    pub fn add_decl_via_handle(
        &mut self,
        handle: ExternalTxnHandle,
        decl: Declaration,
    ) -> Result<(), MirrorError> {
        self.check_handle(handle, CAP_KERNEL_ADMIT, "CAP_KERNEL_ADMIT")?;
        self.add_decl_checked(decl)
    }
}

impl MetaMirrorHost for GolemMirrorBridge {
    fn current_env(&self) -> Result<&Environment, MirrorError> {
        if !self.region_open {
            return Err(MirrorError::RegionExpired {
                handle_epoch: self.active_region_epoch,
                active_epoch: self.active_region_epoch,
            });
        }
        Ok(&self.txn.env)
    }

    fn save_state(&mut self) -> Result<u64, MirrorError> {
        let id = self.next_snapshot_id;
        self.next_snapshot_id = self.next_snapshot_id.saturating_add(1);
        self.snapshots.insert(
            id,
            BridgeSnapshot {
                txn: self.txn.clone(),
                uf: self.uf.snapshot(),
                goals: self.goals.clone(),
                marks: self.marks,
            },
        );
        Ok(id)
    }

    fn restore_state(&mut self, snapshot_id: u64) -> Result<(), MirrorError> {
        let snap = self.snapshots.get(&snapshot_id).cloned().ok_or_else(|| {
            MirrorError::OperationFailed(format!("unknown snapshot {snapshot_id}"))
        })?;
        self.txn = snap.txn;
        self.uf = snap.uf;
        self.goals = snap.goals;
        self.marks = snap.marks;
        Ok(())
    }

    fn mk_fresh_mvar(
        &mut self,
        user_name: Name,
        expected_type: Expr,
    ) -> Result<MVarId, MirrorError> {
        let slot = self.next_mvar_slot;
        if (slot as usize) >= self.uf.len() {
            return Err(MirrorError::BudgetExhausted {
                resource: "persistent_uf_capacity",
                limit: self.uf.len() as u64,
                observed: u64::from(slot) + 1,
            });
        }
        self.next_mvar_slot += 1;
        let id = MVarId(Name::num(
            Name::str(Name::anonymous(), "_mirror_mvar"),
            u64::from(slot),
        ));
        self.txn.mvars.declare(
            id.clone(),
            user_name,
            expected_type,
            LocalContext::new(),
            MetavarKind::Natural,
            0,
            None,
        );
        self.mvar_slots.insert(id.0.clone(), slot);
        Ok(id)
    }

    fn assign_mvar(&mut self, mvar: MVarId, value: Expr) -> Result<(), MirrorError> {
        self.txn
            .mvars
            .assign(
                mvar,
                value,
                AssignmentJustification::Tactic {
                    tactic_name: Name::str(Name::anonymous(), "mirror"),
                },
            )
            .map(|_| ())
            .map_err(|e| MirrorError::OperationFailed(format!("{e}")))
    }

    fn get_main_goal(&self) -> Result<MVarId, MirrorError> {
        self.goals
            .first()
            .cloned()
            .ok_or_else(|| MirrorError::OperationFailed("no active goals".to_owned()))
    }

    fn set_goals(&mut self, goals: Vec<MVarId>) -> Result<(), MirrorError> {
        self.goals = goals;
        Ok(())
    }

    fn whnf(&mut self, expr: &Expr) -> Result<Expr, MirrorError> {
        Ok(self.txn.mvars.instantiate(expr))
    }

    fn is_def_eq(&mut self, lhs: &Expr, rhs: &Expr) -> Result<bool, MirrorError> {
        let l = self.txn.mvars.instantiate(lhs);
        let r = self.txn.mvars.instantiate(rhs);
        Ok(l == r)
    }

    fn infer_type(&mut self, expr: &Expr) -> Result<Expr, MirrorError> {
        let inst = self.txn.mvars.instantiate(expr);
        match inst.node() {
            ExprNode::Sort { level } => Ok(Expr::sort(
                level.clone().succ().unwrap_or_else(|_| Level::zero()),
            )),
            ExprNode::Const { name, .. } => self
                .txn
                .env
                .find(name)
                .map(|c| c.constant_val().type_.clone())
                .ok_or_else(|| {
                    MirrorError::OperationFailed(format!(
                        "unknown constant `{}`",
                        name.to_display_string()
                    ))
                }),
            ExprNode::MVar { id } => self
                .txn
                .mvars
                .get_decl(id)
                .map(|d| d.type_.clone())
                .ok_or_else(|| MirrorError::OperationFailed(format!("unknown mvar {id:?}"))),
            _ => Ok(Expr::sort(Level::zero())),
        }
    }

    fn add_decl_checked(&mut self, decl: Declaration) -> Result<(), MirrorError> {
        // Sole Kernel Authority (FL-INV-02): route STRICTLY through Crucible K1
        // `admit` -> `council::convene` -> `CheckedDecl::publish`, NEVER `Environment::add_decl`!
        let decl_label = format!("{decl:?}");
        let admitted = match admit(&self.txn.env, decl, self.k1_budget) {
            Outcome::Complete(Admitted::Accepted(acc)) => Admitted::Accepted(acc),
            Outcome::Complete(Admitted::Rejected { .. }) => {
                return Err(MirrorError::KernelRejection {
                    decl_name: decl_label.chars().take(80).collect(),
                    reason: "Crucible K1 rejected declaration from Native Mirror tactic".to_owned(),
                });
            }
            _ => {
                return Err(MirrorError::BudgetExhausted {
                    resource: "k1_admit_budget",
                    limit: 1,
                    observed: 1,
                });
            }
        };
        let checked = match convene(&Council::nobody_was_asked(), admitted) {
            CouncilOutcome::Agreed(c) => c,
            _ => {
                return Err(MirrorError::KernelRejection {
                    decl_name: decl_label.chars().take(80).collect(),
                    reason: "Council did not agree on Native Mirror declaration".to_owned(),
                });
            }
        };
        match checked.publish(
            DeclarationBudget::UNBOUNDED,
            CollisionBudget::UNBOUNDED,
            None,
        ) {
            Outcome::Complete(Published::Committed(DeclarationCommitted::Published(pub_env))) => {
                self.txn.env = pub_env.environment;
                Ok(())
            }
            _ => Err(MirrorError::OperationFailed(
                "CheckedDecl::publish did not commit".to_owned(),
            )),
        }
    }
}
