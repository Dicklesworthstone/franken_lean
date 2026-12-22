//! Transactional elaboration state (`ElabTxn`), five-way outcome algebra,
//! and audited rollback for Athanor (plan §10.1).
//!
//! Semantic state is explicit and non-ambient. A failed alternative cannot
//! publish its assignments or erase work already charged to its parent.
//! Candidate exposure preserves the context needed to interpret its holes;
//! an exposed candidate is untrusted elaboration output, not kernel admission.

use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use fln_core::diag::ResourceReason;
use fln_core::expr::{Expr, MVarId};
use fln_core::name::Name;
use fln_core::options::KVMap;
use fln_core::outcome::{Inconclusive, InternalFault, Outcome, ResourceUsage};
use fln_env::environment::Environment;

use crate::constraint::{Constraint, ConstraintId, ConstraintKind, ConstraintQueue};
use crate::decision::{DecisionLedger, DecisionRecord};
use crate::info::InfoTreeBuilder;
use crate::lctx::LocalContext;
use crate::messages::MessageLog;
use crate::mvar::{AssignmentJustification, MetavarError, MetavarStore};
use crate::universe::{UniverseInstantiationError, UniverseStore};

/// Execution and resource limits for elaboration (heartbeats, recursion depth, steps).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ElabBudget {
    pub max_heartbeats: u64,
    pub max_rec_depth: u32,
    pub heartbeats_consumed: u64,
    pub current_rec_depth: u32,
}

impl Default for ElabBudget {
    fn default() -> Self {
        Self {
            max_heartbeats: 200_000,
            max_rec_depth: 512,
            heartbeats_consumed: 0,
            current_rec_depth: 0,
        }
    }
}

impl ElabBudget {
    /// What one command may spend at the pin's default `maxHeartbeats`. Our unit is not the
    /// pin's allocation count, so this is set from what the pin finishes by default: a command
    /// of `Init/Data/BitVec/Bitblast.lean` needs between 1.1 and 1.25 million, and one of
    /// `Init/Data/Iterators/Lemmas/Combinators/Monadic/Attach.lean` between 1.25 and 1.5.
    const COMMAND_HEARTBEATS: u64 = 2_000_000;
    /// `Lean.maxHeartbeats`' default (vendored `src/Lean/CoreM.lean:30`).
    const PIN_DEFAULT_HEARTBEATS: u64 = 200_000;

    /// The heartbeats one command may spend under `options`: `maxHeartbeats` scales our own
    /// default by as much as it scales the pin's, and `0` lifts the limit, as it does there.
    pub fn command_heartbeats(options: &KVMap) -> u64 {
        let requested = options.get_nat(
            &Name::from_components(["maxHeartbeats"]),
            Self::PIN_DEFAULT_HEARTBEATS,
        );
        // The option table refuses a value below the default; keep ours if one arrives.
        let scaled = u128::from(Self::COMMAND_HEARTBEATS) * u128::from(requested)
            / u128::from(Self::PIN_DEFAULT_HEARTBEATS);
        match requested {
            0 => 0,
            1..=Self::PIN_DEFAULT_HEARTBEATS => Self::COMMAND_HEARTBEATS,
            _ => u64::try_from(scaled).unwrap_or(u64::MAX),
        }
    }

    pub fn new(max_heartbeats: u64, max_rec_depth: u32) -> Self {
        Self {
            max_heartbeats,
            max_rec_depth,
            heartbeats_consumed: 0,
            current_rec_depth: 0,
        }
    }

    pub fn check_heartbeat(&mut self) -> Result<(), &'static str> {
        self.heartbeats_consumed = self
            .heartbeats_consumed
            .checked_add(1)
            .ok_or("heartbeat counter overflow")?;
        if self.max_heartbeats > 0 && self.heartbeats_consumed > self.max_heartbeats {
            Err("max heartbeats exceeded")
        } else {
            Ok(())
        }
    }

    pub fn enter_rec(&mut self) -> Result<(), &'static str> {
        if self.current_rec_depth >= self.max_rec_depth {
            Err("maximum recursion depth reached")
        } else {
            self.current_rec_depth += 1;
            Ok(())
        }
    }

    pub fn exit_rec(&mut self) {
        self.current_rec_depth = self.current_rec_depth.saturating_sub(1);
    }
}

/// The five explicit outcomes of a child elaboration transaction (plan §10.1).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TxnOutcome {
    /// Commit all semantic products, including options and deterministic seed.
    CommitAll,
    /// Roll back semantic state, retaining child messages and InfoTree.
    CommitDiagnosticsOnly,
    /// Discard child semantic state. Work accounting and the audit event survive.
    Rollback,
    /// Retain candidate, obligations and their child context without publishing it.
    ExposeCandidate {
        candidate: Expr,
        obligations: Vec<MVarId>,
    },
    /// Record a fork point. `ElabTxn::fork` constructs the alternative states.
    Fork { alternatives_count: usize },
}

/// Canonical schema identifier for versioned nested transaction dispositions.
pub const TXN_DISPOSITION_SCHEMA: &str = "fln.elab.txn_disposition/1";

/// Schema version for [`TxnDispositionV1`] and [`TxnResolution`].
pub const TXN_DISPOSITION_VERSION: u16 = 1;

/// Audited child-task drain summary required before committing a child transaction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChildTaskDrain {
    pub spawned_tasks: usize,
    pub joined_tasks: usize,
    pub cancelled_tasks: usize,
}

impl ChildTaskDrain {
    pub const NONE: Self = Self {
        spawned_tasks: 0,
        joined_tasks: 0,
        cancelled_tasks: 0,
    };

    pub const fn new(spawned_tasks: usize, joined_tasks: usize, cancelled_tasks: usize) -> Self {
        Self {
            spawned_tasks,
            joined_tasks,
            cancelled_tasks,
        }
    }

    pub const fn is_fully_drained(&self) -> bool {
        match self.joined_tasks.checked_add(self.cancelled_tasks) {
            Some(accounted) => accounted == self.spawned_tasks,
            None => false,
        }
    }
}

/// Versioned five-way nested transaction disposition algebra (`fln.elab.txn_disposition/1`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TxnDispositionV1 {
    CommitAll,
    CommitDiagnosticsOnly,
    Rollback {
        reason: String,
    },
    ExposeCandidate {
        candidate: Expr,
        obligations: Vec<MVarId>,
    },
    Fork {
        alternatives_count: usize,
    },
}

impl TxnDispositionV1 {
    pub fn rollback(reason: impl Into<String>) -> Self {
        Self::Rollback {
            reason: reason.into(),
        }
    }

    pub fn from_txn_outcome(outcome: TxnOutcome) -> Self {
        match outcome {
            TxnOutcome::CommitAll => Self::CommitAll,
            TxnOutcome::CommitDiagnosticsOnly => Self::CommitDiagnosticsOnly,
            TxnOutcome::Rollback => Self::Rollback {
                reason: "explicit_rollback".to_string(),
            },
            TxnOutcome::ExposeCandidate {
                candidate,
                obligations,
            } => Self::ExposeCandidate {
                candidate,
                obligations,
            },
            TxnOutcome::Fork { alternatives_count } => Self::Fork { alternatives_count },
        }
    }

    pub const fn disposition_name(&self) -> &'static str {
        match self {
            Self::CommitAll => "commit_all",
            Self::CommitDiagnosticsOnly => "commit_diagnostics_only",
            Self::Rollback { .. } => "rollback",
            Self::ExposeCandidate { .. } => "expose_candidate",
            Self::Fork { .. } => "fork",
        }
    }
}

/// Structured audit receipt emitted when an authoritative [`TxnDispositionV1`] resolves.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TxnResolution {
    pub schema_version: u16,
    pub disposition_name: &'static str,
    pub heartbeats_charged: u64,
    pub parent_revision: u64,
    pub exposed_candidate: Option<Expr>,
}

fn panic_payload_message(payload: Box<dyn std::any::Any + Send>) -> String {
    if let Some(msg) = payload.downcast_ref::<&'static str>() {
        (*msg).to_string()
    } else if let Some(msg) = payload.downcast_ref::<String>() {
        msg.clone()
    } else {
        "non-string panic payload".to_string()
    }
}

/// An untrusted candidate together with the state in which its holes and free
/// variables have meaning. It does not contain a nested candidate history.
#[derive(Debug, Clone, PartialEq)]
pub struct ExposedCandidate {
    pub expression: Expr,
    pub obligations: Vec<MVarId>,
    pub env: Environment,
    pub lctx: LocalContext,
    pub mvars: MetavarStore,
    pub universes: UniverseStore,
    pub constraints: ConstraintQueue,
    pub options: KVMap,
    pub seed: u64,
}

impl ExposedCandidate {
    /// Read the candidate under its retained assignments. Unresolved expression
    /// metavariables remain explicit; this operation is not a proof check.
    pub fn instantiate_expr(&self) -> Result<Expr, UniverseInstantiationError> {
        self.universes
            .instantiate_expr(&self.mvars.instantiate(&self.expression))
    }
}

/// A checkpoint before spawning a child. Counts remain diagnostic summaries;
/// private value snapshots, not caller-editable counts, drive leak detection.
#[derive(Debug, Clone, PartialEq)]
pub struct TxnCheckpoint {
    pub mvar_decls_count: usize,
    pub mvar_assignments_count: usize,
    pub uvar_assignments_count: usize,
    pub lctx_count: usize,
    pub constraints_count: usize,
    pub messages_count: usize,
    pub info_tree_count: usize,
    pub decisions_count: usize,
    pub heartbeats_consumed: u64,
    snapshot: Box<ElabTxn>,
}

/// The explicit elaboration transaction state (`ElabTxn`).
#[derive(Debug, Clone)]
pub struct ElabTxn {
    pub env: Environment,
    pub lctx: LocalContext,
    pub mvars: MetavarStore,
    pub universes: UniverseStore,
    pub constraints: ConstraintQueue,
    pub messages: MessageLog,
    pub info_tree: InfoTreeBuilder,
    pub options: KVMap,
    pub decisions: DecisionLedger,
    pub seed: u64,
    pub budget: ElabBudget,
    /// The most recent exposed candidate, consumed with `take_exposed_candidate`.
    pub exposed_candidate: Option<ExposedCandidate>,
    /// The pin's `quasiPatternApprox` (vendored `Lean/Meta/Basic.lean`, `Config`): when set, a
    /// metavariable applied to distinct locals is abstracted over them even when they are
    /// already in its own context. Off by default and in term elaboration, as the pin's
    /// `setElabConfig` (vendored `Lean/Elab/Config.lean`) leaves it, so `?m σ =?= StateT σ Id σ`
    /// is solved first-order, `?m := StateT σ Id`. `apply`, `rfl`'s `apply_rfl` step and
    /// eliminator under-application set it, as the pin's `approxDefEq`/`fullApproxDefEq` do.
    pub quasi_pattern_approx: bool,
    /// Whether K1 assignment validation in this transaction runs under
    /// `DefinitionSafety::Unsafe` (set only while elaborating `unsafe`
    /// declarations and `#eval` queries). Final declaration admission still
    /// checks exact safety independently through both `fln-kernel` and
    /// `fln-checker`.
    pub allow_unsafe: bool,
    pub(crate) checked_locals: Option<std::sync::Arc<crate::constraint::unify::CheckedLocals>>,
    pub(crate) checked_values_cache: crate::constraint::unify::CheckedValuesCache,
    pub(crate) nat_sub_model_cache: crate::constraint::unify::NatSubModelCache,
    pub(crate) local_facts_cache: crate::constraint::unify::LocalFactsCache,
    pub(crate) registry_cache: crate::instances::RegistryCache,
}

// The validation and registry memos are operational state, like an already encoded
// digest. They cannot change transaction meaning; each cache binds the exact
// environment snapshot. Exhaustive destructuring forces every future state
// field to be considered.
impl PartialEq for ElabTxn {
    fn eq(&self, other: &Self) -> bool {
        let Self {
            env,
            lctx,
            mvars,
            universes,
            constraints,
            messages,
            info_tree,
            options,
            decisions,
            seed,
            budget,
            exposed_candidate,
            quasi_pattern_approx,
            allow_unsafe,
            checked_locals: _,
            checked_values_cache: _,
            nat_sub_model_cache: _,
            local_facts_cache: _,
            registry_cache: _,
        } = self;
        env == &other.env
            && lctx == &other.lctx
            && mvars == &other.mvars
            && universes == &other.universes
            && constraints == &other.constraints
            && messages == &other.messages
            && info_tree == &other.info_tree
            && options == &other.options
            && decisions == &other.decisions
            && seed == &other.seed
            && budget == &other.budget
            && exposed_candidate == &other.exposed_candidate
            && quasi_pattern_approx == &other.quasi_pattern_approx
            && allow_unsafe == &other.allow_unsafe
    }
}

impl ElabTxn {
    pub fn new(env: Environment, options: KVMap, seed: u64) -> Self {
        Self {
            env,
            lctx: LocalContext::new(),
            mvars: MetavarStore::new(),
            universes: UniverseStore::new(),
            constraints: ConstraintQueue::new(),
            messages: MessageLog::new(),
            info_tree: InfoTreeBuilder::new(),
            options,
            decisions: DecisionLedger::new(),
            seed,
            budget: ElabBudget::default(),
            exposed_candidate: None,
            quasi_pattern_approx: false,
            allow_unsafe: false,
            checked_locals: None,
            checked_values_cache: crate::constraint::unify::CheckedValuesCache::default(),
            nat_sub_model_cache: crate::constraint::unify::NatSubModelCache::default(),
            local_facts_cache: crate::constraint::unify::LocalFactsCache::default(),
            registry_cache: crate::instances::RegistryCache::default(),
        }
    }

    /// Retain a strictly richer K1-validated subset of `self.lctx` from a
    /// speculative rewrite trial sharing the same environment snapshot.
    pub(crate) fn adopt_checked_locals(&mut self, other: &Self) {
        let Some(candidate) = &other.checked_locals else {
            return;
        };
        if !candidate.matches_env(&self.env) || candidate.allow_unsafe() != self.allow_unsafe {
            return;
        }
        let candidate_score = (
            candidate.matching_verified_count_in(&self.lctx, &self.mvars, &self.universes),
            candidate.matching_prefix_len_in(&self.lctx, &self.mvars, &self.universes),
        );
        if candidate_score.0 == 0 {
            return;
        }
        let current_score = self
            .checked_locals
            .as_ref()
            .filter(|current| {
                current.matches_env(&self.env) && current.allow_unsafe() == self.allow_unsafe
            })
            .map_or((0, 0), |current| {
                (
                    current.matching_verified_count_in(&self.lctx, &self.mvars, &self.universes),
                    current.matching_prefix_len_in(&self.lctx, &self.mvars, &self.universes),
                )
            });
        if candidate_score > current_score {
            self.checked_locals = Some(std::sync::Arc::clone(candidate));
        }
    }

    /// Postpone an obligation using its current term/context dependencies.
    pub fn postpone(&mut self, kind: ConstraintKind, depth: u32) -> ConstraintId {
        self.constraints
            .enqueue_scoped(kind, &self.mvars, &self.lctx, depth)
    }

    /// Assign and return the deterministically ordered obligations to retry.
    pub fn assign_mvar(
        &mut self,
        id: MVarId,
        value: Expr,
        justification: AssignmentJustification,
    ) -> Result<Vec<Constraint>, MetavarError> {
        self.constraints
            .assign_mvar(&mut self.mvars, id, value, justification)
    }

    /// Compose expression and universe substitution, in that order: an assigned
    /// expression may introduce universe metavariables not present in its input.
    pub fn instantiate_expr(&self, expr: &Expr) -> Result<Expr, UniverseInstantiationError> {
        self.universes
            .instantiate_expr(&self.mvars.instantiate(expr))
    }

    pub fn take_exposed_candidate(&mut self) -> Option<ExposedCandidate> {
        self.exposed_candidate.take()
    }

    pub fn checkpoint(&self) -> TxnCheckpoint {
        TxnCheckpoint {
            mvar_decls_count: self.mvars.len(),
            mvar_assignments_count: self.mvars.assignments().len(),
            uvar_assignments_count: self.universes.len(),
            lctx_count: self.lctx.len(),
            constraints_count: self.constraints.len(),
            messages_count: self.messages.len(),
            info_tree_count: self.info_tree.len(),
            decisions_count: self.decisions.len(),
            heartbeats_consumed: self.budget.heartbeats_consumed,
            snapshot: Box::new(self.clone()),
        }
    }

    pub fn child_txn(&self) -> ElabTxn {
        let mut child = self.clone();
        child.seed = self.seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        child
    }

    /// Fork into N deterministic alternative child transactions.
    pub fn fork(&self, count: usize) -> Vec<ElabTxn> {
        let mut forks = Vec::with_capacity(count);
        let mut current_seed = self.seed;
        for i in 0..count {
            current_seed = current_seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add((i as u64) + 1);
            let mut fork_txn = self.clone();
            fork_txn.seed = current_seed;
            fork_txn.decisions.record(DecisionRecord::TransactionFork {
                branch_id: i,
                num_alternatives: count,
            });
            forks.push(fork_txn);
        }
        forks
    }

    /// Resolve a child against an unchanged semantic parent. Audit records and
    /// already-spent heartbeats may grow between sibling attempts. A resource
    /// failure still charges the reported work, but publishes no child state.
    pub fn commit_outcome(
        &mut self,
        checkpoint: &TxnCheckpoint,
        child: ElabTxn,
        outcome: TxnOutcome,
    ) -> Result<Option<Expr>, &'static str> {
        let (spent, overrun) = self.charge_child_work(checkpoint, &child.budget)?;
        if overrun.is_some() {
            return Err("max heartbeats exceeded");
        }
        let disposition = TxnDispositionV1::from_txn_outcome(outcome);
        self.publish_child(&checkpoint.snapshot, child, disposition, spent)
            .map(|resolution| resolution.exposed_candidate)
    }

    /// Resolve a child transaction wrapped in the canonical three-way [`Outcome`]
    /// envelope (FL-INV-07) with explicit child-task drain verification.
    ///
    /// Non-authoritative outcomes (`Inconclusive` and `InternalFault`), undrained
    /// child tasks, and heartbeat budget overruns still charge spent child work
    /// (unless the parent checkpoint itself was already corrupted), while
    /// publishing zero semantic state, diagnostics, InfoTree nodes, or candidates.
    pub fn resolve_child_outcome(
        &mut self,
        checkpoint: &TxnCheckpoint,
        child: ElabTxn,
        outcome: Outcome<TxnDispositionV1>,
        drain: ChildTaskDrain,
    ) -> Outcome<TxnResolution> {
        let fault = |msg| Outcome::InternalFault(InternalFault::new("FL-INV-07", msg));
        let (spent, overrun) = match self.charge_child_work(checkpoint, &child.budget) {
            Ok(charged) => charged,
            Err(msg) => return fault(msg),
        };

        let disposition = match outcome {
            Outcome::Complete(disp) => disp,
            Outcome::Inconclusive(inc) => return Outcome::Inconclusive(inc),
            Outcome::InternalFault(flt) => return Outcome::InternalFault(flt),
        };

        if !drain.is_fully_drained() {
            return fault("undrained child tasks at transaction boundary");
        }

        if let Some(usage) = overrun {
            return Outcome::Inconclusive(Inconclusive::resource(usage));
        }
        match self.publish_child(&checkpoint.snapshot, child, disposition, spent) {
            Ok(resolution) => Outcome::complete(resolution),
            Err(msg) => fault(msg),
        }
    }

    /// Both resolution APIs reach this point only after charging the child.
    /// Check every publication precondition before changing any parent product.
    fn publish_child(
        &mut self,
        base: &Self,
        child: Self,
        disposition: TxnDispositionV1,
        spent: u64,
    ) -> Result<TxnResolution, &'static str> {
        if matches!(&disposition, TxnDispositionV1::CommitAll)
            && !child
                .decisions
                .records()
                .starts_with(base.decisions.records())
        {
            return Err("child replaced the inherited decision journal");
        }
        if child.budget.current_rec_depth != base.budget.current_rec_depth {
            return Err("child left an unbalanced elaboration recursion depth");
        }

        let disposition_name = disposition.disposition_name();
        let exposed_candidate = match disposition {
            TxnDispositionV1::CommitAll => {
                for record in &child.decisions.records()[base.decisions.len()..] {
                    self.decisions.record(record.clone());
                }
                self.env = child.env;
                self.lctx = child.lctx;
                self.mvars = child.mvars;
                self.universes = child.universes;
                self.constraints = child.constraints;
                self.messages = child.messages;
                self.info_tree = child.info_tree;
                self.options = child.options;
                self.seed = child.seed;
                self.exposed_candidate = child.exposed_candidate;
                self.checked_locals = child.checked_locals;
                self.checked_values_cache = child.checked_values_cache;
                self.nat_sub_model_cache = child.nat_sub_model_cache;
                self.local_facts_cache = child.local_facts_cache;
                self.registry_cache = child.registry_cache;
                None
            }
            TxnDispositionV1::CommitDiagnosticsOnly => {
                self.messages = child.messages;
                self.info_tree = child.info_tree;
                self.decisions.record(DecisionRecord::TransactionRollback {
                    branch_id: 0,
                    reason: "commit_diagnostics_only".to_string(),
                });
                None
            }
            TxnDispositionV1::Rollback { reason } => {
                self.decisions.record(DecisionRecord::TransactionRollback {
                    branch_id: 0,
                    reason,
                });
                None
            }
            TxnDispositionV1::ExposeCandidate {
                candidate,
                obligations,
            } => {
                self.exposed_candidate = Some(ExposedCandidate {
                    expression: candidate.clone(),
                    obligations,
                    env: child.env,
                    lctx: child.lctx,
                    mvars: child.mvars,
                    universes: child.universes,
                    constraints: child.constraints,
                    options: child.options,
                    seed: child.seed,
                });
                Some(candidate)
            }
            TxnDispositionV1::Fork { alternatives_count } => {
                self.decisions.record(DecisionRecord::TransactionFork {
                    branch_id: 0,
                    num_alternatives: alternatives_count,
                });
                None
            }
        };

        Ok(TxnResolution {
            schema_version: TXN_DISPOSITION_VERSION,
            disposition_name,
            heartbeats_charged: spent,
            parent_revision: self.mvars.assignment_revision(),
            exposed_candidate,
        })
    }

    /// Execute forked alternative branches with bounded worker concurrency,
    /// deterministic branch-indexed output ordering, cooperative cancellation,
    /// child-budget overrun conversion to [`Outcome::Inconclusive`], and panic
    /// containment ([`Outcome::InternalFault`]) with audited task drain counts.
    #[allow(clippy::too_many_lines)]
    pub fn run_fork_tasks<F>(
        &self,
        max_workers: usize,
        tasks: Vec<F>,
        cancelled: &(dyn Fn() -> bool + Sync),
    ) -> (Vec<Outcome<(ElabTxn, TxnDispositionV1)>>, ChildTaskDrain)
    where
        F: FnOnce(usize, ElabTxn) -> Outcome<(ElabTxn, TxnDispositionV1)> + Send,
    {
        let total = tasks.len();
        if total == 0 {
            return (Vec::new(), ChildTaskDrain::NONE);
        }
        type IndexedBranchOutcome = (usize, Outcome<(ElabTxn, TxnDispositionV1)>);
        let children = self.fork(total);
        let slots: Vec<Mutex<Option<(usize, ElabTxn, F)>>> = children
            .into_iter()
            .zip(tasks)
            .enumerate()
            .map(|(branch_id, (child, task))| Mutex::new(Some((branch_id, child, task))))
            .collect();
        let next_idx = AtomicUsize::new(0);
        let joined_tasks = AtomicUsize::new(0);
        let cancelled_tasks = AtomicUsize::new(0);
        let results: Mutex<Vec<IndexedBranchOutcome>> = Mutex::new(Vec::with_capacity(total));
        let worker_count = max_workers.max(1).min(total);

        std::thread::scope(|scope| {
            for _ in 0..worker_count {
                scope.spawn(|| {
                    loop {
                        let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                        if idx >= total {
                            break;
                        }
                        let Some((branch_id, child, task)) = slots[idx]
                            .lock()
                            .unwrap_or_else(std::sync::PoisonError::into_inner)
                            .take()
                        else {
                            continue;
                        };
                        if cancelled() {
                            cancelled_tasks.fetch_add(1, Ordering::Relaxed);
                            results
                                .lock()
                                .unwrap_or_else(std::sync::PoisonError::into_inner)
                                .push((
                                    branch_id,
                                    Outcome::Inconclusive(Inconclusive::cancelled(format!(
                                        "fork branch {branch_id} cancelled before execution"
                                    ))),
                                ));
                            continue;
                        }
                        let caught = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                            task(branch_id, child)
                        }));
                        joined_tasks.fetch_add(1, Ordering::Relaxed);
                        let normalized = match caught {
                            Ok(Outcome::Complete((done_child, disp))) => {
                                if cancelled() {
                                    Outcome::Inconclusive(Inconclusive::cancelled(format!(
                                        "fork branch {branch_id} cancelled"
                                    )))
                                } else if done_child.budget.max_heartbeats > 0
                                    && done_child.budget.heartbeats_consumed
                                        > done_child.budget.max_heartbeats
                                {
                                    let usage = ResourceUsage {
                                        reason: ResourceReason::Heartbeats {
                                            consumed: done_child.budget.heartbeats_consumed,
                                            limit: done_child.budget.max_heartbeats,
                                        },
                                        allowed: done_child.budget.max_heartbeats,
                                        observed: done_child.budget.heartbeats_consumed,
                                    };
                                    Outcome::Inconclusive(Inconclusive::resource(usage))
                                } else {
                                    Outcome::Complete((done_child, disp))
                                }
                            }
                            Ok(non_complete) => non_complete,
                            Err(payload) => Outcome::InternalFault(InternalFault::new(
                                "FL-INV-07",
                                format!(
                                    "fork branch {branch_id} panicked: {}",
                                    panic_payload_message(payload)
                                ),
                            )),
                        };
                        results
                            .lock()
                            .unwrap_or_else(std::sync::PoisonError::into_inner)
                            .push((branch_id, normalized));
                    }
                });
            }
        });

        let mut ordered = results
            .into_inner()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        ordered.sort_by_key(|(branch_id, _)| *branch_id);
        let outcomes = ordered.into_iter().map(|(_, out)| out).collect();
        let drain = ChildTaskDrain::new(
            total,
            joined_tasks.load(Ordering::Relaxed),
            cancelled_tasks.load(Ordering::Relaxed),
        );
        (outcomes, drain)
    }

    fn charge_child_work(
        &mut self,
        checkpoint: &TxnCheckpoint,
        child: &ElabBudget,
    ) -> Result<(u64, Option<ResourceUsage>), &'static str> {
        self.verify_no_state_leaks(checkpoint)?;
        let base = &checkpoint.snapshot.budget;
        if self.budget.heartbeats_consumed < base.heartbeats_consumed {
            return Err("parent heartbeat accounting moved backwards");
        }
        let spent = child
            .heartbeats_consumed
            .checked_sub(base.heartbeats_consumed)
            .ok_or("child heartbeat accounting moved backwards")?;
        let total = self.budget.heartbeats_consumed.checked_add(spent);
        self.budget.heartbeats_consumed = total.unwrap_or(u64::MAX);
        let total = total.ok_or("heartbeat counter overflow")?;
        let limit = self.budget.max_heartbeats;
        let overrun = (limit > 0 && total > limit).then_some(ResourceUsage {
            reason: ResourceReason::Heartbeats {
                consumed: total,
                limit,
            },
            allowed: limit,
            observed: total,
        });
        Ok((spent, overrun))
    }

    /// Compare semantic values and indexes, not merely their cardinalities.
    pub fn verify_no_term_leaks(&self, checkpoint: &TxnCheckpoint) -> Result<(), &'static str> {
        let base = &checkpoint.snapshot;
        if self.mvars.decls() != base.mvars.decls() {
            return Err("leak detected: mvar decls modified after rollback");
        }
        if self.mvars.assignments() != base.mvars.assignments()
            || self.mvars.assignment_revision() != base.mvars.assignment_revision()
        {
            return Err("leak detected: mvar assignments modified after rollback");
        }
        if self.mvars != base.mvars {
            return Err("leak detected: mvar dependencies modified after rollback");
        }
        if self.universes != base.universes {
            return Err("leak detected: uvar assignments modified after rollback");
        }
        if self.lctx != base.lctx {
            return Err("leak detected: local context modified after rollback");
        }
        if self.constraints != base.constraints {
            return Err("leak detected: constraints modified after rollback");
        }
        if self.env != base.env {
            return Err("leak detected: environment modified after rollback");
        }
        if self.options != base.options {
            return Err("leak detected: options modified after rollback");
        }
        if self.seed != base.seed {
            return Err("leak detected: deterministic seed modified after rollback");
        }
        if self.allow_unsafe != base.allow_unsafe
            || self.quasi_pattern_approx != base.quasi_pattern_approx
        {
            return Err("leak detected: assignment policy modified after rollback");
        }
        if self.budget.max_heartbeats != base.budget.max_heartbeats
            || self.budget.max_rec_depth != base.budget.max_rec_depth
            || self.budget.current_rec_depth != base.budget.current_rec_depth
        {
            return Err(
                "leak detected: resource policy or recursion scope modified after rollback",
            );
        }
        Ok(())
    }

    /// Audit all rollback-sensitive products. Spent work and append-only audit
    /// events intentionally survive rollback; inherited journal entries may not
    /// be rewritten or removed.
    pub fn verify_no_state_leaks(&self, checkpoint: &TxnCheckpoint) -> Result<(), &'static str> {
        self.verify_no_term_leaks(checkpoint)?;
        let base = &checkpoint.snapshot;
        if self.messages != base.messages {
            return Err("leak detected: messages modified after rollback");
        }
        if self.info_tree != base.info_tree {
            return Err("leak detected: info tree modified after rollback");
        }
        if self.exposed_candidate != base.exposed_candidate {
            return Err("leak detected: exposed candidate modified after rollback");
        }
        if !self
            .decisions
            .records()
            .starts_with(base.decisions.records())
        {
            return Err("leak detected: inherited decision journal modified after rollback");
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mvar::MetavarKind;
    use crate::seed::bootstrap_nat_environment;
    use fln_core::level::{LMVarId, Level};
    use fln_core::options::DataValue;
    use fln_kernel::verdict::Budget;

    fn transaction() -> ElabTxn {
        let env = bootstrap_nat_environment(Budget::for_stack_bytes(1024 * 1024)).unwrap();
        ElabTxn::new(env, KVMap::new(), 42)
    }

    #[test]
    fn max_heartbeats_scales_the_command_budget_as_it_scales_the_pins() {
        let budget = |value: Option<u64>| {
            let mut options = KVMap::new();
            if let Some(value) = value {
                options.insert(
                    Name::from_components(["maxHeartbeats"]),
                    DataValue::OfNat(value),
                );
            }
            ElabBudget::command_heartbeats(&options)
        };
        let default = budget(None);
        assert_eq!(budget(Some(200_000)), default);
        assert_eq!(budget(Some(400_000)), 2 * default);
        assert_eq!(budget(Some(0)), 0, "zero lifts the limit");
        assert_eq!(budget(Some(1)), default);
        assert_eq!(budget(Some(u64::MAX)), u64::MAX, "saturates");
    }

    fn declare(txn: &mut ElabTxn, name: &str) -> MVarId {
        let id = MVarId(Name::from_components([name]));
        txn.mvars.declare(
            id.clone(),
            id.0.clone(),
            Expr::sort(Level::one()),
            LocalContext::new(),
            MetavarKind::Natural,
            0,
            None,
        );
        id
    }

    #[test]
    fn same_size_universe_replacement_is_not_a_clean_rollback() {
        let mut txn = transaction();
        let u = LMVarId(Name::from_components(["u"]));
        txn.universes.assign(u.clone(), Level::zero());
        let cp = txn.checkpoint();
        txn.universes.assign(u, Level::one());
        assert_eq!(txn.universes.len(), cp.uvar_assignments_count);
        assert_eq!(
            txn.verify_no_term_leaks(&cp),
            Err("leak detected: uvar assignments modified after rollback"),
        );
    }

    #[test]
    fn changing_only_dependency_edges_is_detected() {
        let mut txn = transaction();
        let a = declare(&mut txn, "a");
        let b = declare(&mut txn, "b");
        let cp = txn.checkpoint();
        txn.mvars.register_reader(a, b);
        assert_eq!(txn.mvars.len(), cp.mvar_decls_count);
        assert_eq!(
            txn.verify_no_term_leaks(&cp),
            Err("leak detected: mvar dependencies modified after rollback"),
        );
    }

    #[test]
    fn sibling_rollbacks_accumulate_work_instead_of_refunding_it() {
        let mut txn = transaction();
        txn.budget.heartbeats_consumed = 10;
        let cp = txn.checkpoint();
        let mut first = txn.child_txn();
        let mut second = txn.child_txn();
        first.budget.heartbeats_consumed = 13;
        second.budget.heartbeats_consumed = 17;
        txn.commit_outcome(&cp, first, TxnOutcome::Rollback)
            .unwrap();
        txn.commit_outcome(&cp, second, TxnOutcome::Rollback)
            .unwrap();
        assert_eq!(txn.budget.heartbeats_consumed, 20);
        assert_eq!(txn.decisions.len(), 2);
        txn.verify_no_state_leaks(&cp).unwrap();
    }

    #[test]
    fn commit_all_preserves_options_seed_and_prior_rollback_events() {
        let mut txn = transaction();
        let cp = txn.checkpoint();
        let rejected = txn.child_txn();
        let mut accepted = txn.child_txn();
        let key = Name::from_components(["trace", "test"]);
        accepted
            .options
            .insert(key.clone(), DataValue::OfBool(true));
        accepted.decisions.record(DecisionRecord::TransactionFork {
            branch_id: 1,
            num_alternatives: 2,
        });
        let seed = accepted.seed;
        txn.commit_outcome(&cp, rejected, TxnOutcome::Rollback)
            .unwrap();
        txn.commit_outcome(&cp, accepted, TxnOutcome::CommitAll)
            .unwrap();
        assert!(txn.options.get_bool(&key, false));
        assert_eq!(txn.seed, seed);
        assert_eq!(txn.decisions.len(), 2);
        assert!(matches!(
            txn.decisions.records()[0],
            DecisionRecord::TransactionRollback { .. }
        ));
        assert!(matches!(
            txn.decisions.records()[1],
            DecisionRecord::TransactionFork { .. }
        ));
    }

    #[test]
    fn both_resolvers_charge_refused_journal_replacements_without_publishing() {
        let mut parent = transaction();
        parent.decisions.record(DecisionRecord::TransactionFork {
            branch_id: 1,
            num_alternatives: 2,
        });
        parent.budget.heartbeats_consumed = 7;
        let checkpoint = parent.checkpoint();
        let mut child = parent.child_txn();
        child.decisions.truncate(0);
        child.budget.heartbeats_consumed += 3;
        declare(&mut child, "private");
        let mut typed = parent.clone();
        assert!(matches!(
            typed.resolve_child_outcome(
                &checkpoint,
                child.clone(),
                Outcome::complete(TxnDispositionV1::CommitAll),
                ChildTaskDrain::NONE,
            ),
            Outcome::InternalFault(_)
        ));
        assert_eq!(
            parent.commit_outcome(&checkpoint, child, TxnOutcome::CommitAll),
            Err("child replaced the inherited decision journal")
        );
        assert_eq!(parent.budget.heartbeats_consumed, 10);
        assert_eq!(parent, typed);
        parent.verify_no_state_leaks(&checkpoint).unwrap();
    }

    #[test]
    fn both_resolvers_detect_changed_parent_assignment_policy() {
        for safety in [false, true] {
            let mut parent = transaction();
            let checkpoint = parent.checkpoint();
            let mut child = parent.child_txn();
            declare(&mut child, "private");
            child.budget.heartbeats_consumed = 5;
            if safety {
                parent.allow_unsafe = true;
            } else {
                parent.quasi_pattern_approx = true;
            }
            let changed = parent.clone();
            assert!(parent.verify_no_term_leaks(&checkpoint).is_err());
            assert!(
                parent
                    .commit_outcome(&checkpoint, child.clone(), TxnOutcome::CommitAll)
                    .is_err()
            );
            assert_eq!(parent, changed);
            assert!(matches!(
                parent.resolve_child_outcome(
                    &checkpoint,
                    child,
                    Outcome::complete(TxnDispositionV1::CommitAll),
                    ChildTaskDrain::NONE,
                ),
                Outcome::InternalFault(_)
            ));
            assert_eq!(parent, changed);
        }
    }

    #[test]
    fn a_stale_parent_is_not_overwritten_by_a_child_commit() {
        let mut txn = transaction();
        let cp = txn.checkpoint();
        let child = txn.child_txn();
        txn.options
            .insert(Name::from_components(["changed"]), DataValue::OfNat(7));
        let before = txn.clone();
        assert!(
            txn.commit_outcome(&cp, child, TxnOutcome::CommitAll)
                .is_err()
        );
        assert_eq!(txn, before);
    }

    #[test]
    fn exposed_holes_keep_their_child_context_without_publishing_it() {
        let mut txn = transaction();
        let cp = txn.checkpoint();
        let mut child = txn.child_txn();
        let hole = declare(&mut child, "child_only");
        let expression = Expr::mvar(hole.clone());
        assert_eq!(
            txn.commit_outcome(
                &cp,
                child,
                TxnOutcome::ExposeCandidate {
                    candidate: expression.clone(),
                    obligations: vec![hole.clone()],
                },
            )
            .unwrap(),
            Some(expression.clone()),
        );
        assert!(!txn.mvars.is_declared(&hole));
        let exposed = txn.take_exposed_candidate().unwrap();
        assert_eq!(exposed.obligations, vec![hole.clone()]);
        assert!(exposed.mvars.is_declared(&hole));
        assert_eq!(exposed.instantiate_expr().unwrap(), expression);
        assert!(txn.take_exposed_candidate().is_none());
        txn.verify_no_state_leaks(&cp).unwrap();
    }

    #[test]
    fn assignment_resumes_obligations_inside_the_child_only() {
        let mut txn = transaction();
        let hole = declare(&mut txn, "hole");
        let waiting = txn.postpone(
            ConstraintKind::HasType {
                expr: Expr::mvar(hole.clone()),
                expected_type: Expr::sort(Level::one()),
            },
            0,
        );
        let cp = txn.checkpoint();
        let mut child = txn.child_txn();
        let ready = child
            .assign_mvar(
                hole.clone(),
                Expr::sort(Level::zero()),
                AssignmentJustification::DirectDefEq,
            )
            .unwrap();
        assert_eq!(ready.len(), 1);
        assert_eq!(ready[0].id, waiting);
        assert!(child.constraints.is_empty());
        txn.commit_outcome(&cp, child, TxnOutcome::Rollback)
            .unwrap();
        assert!(!txn.mvars.is_assigned(&hole));
        assert!(txn.constraints.constraints().contains_key(&waiting));
    }

    #[test]
    fn expression_assignment_is_expanded_before_universe_assignment() {
        let mut txn = transaction();
        let hole = declare(&mut txn, "hole");
        let u = LMVarId(Name::from_components(["u"]));
        txn.assign_mvar(
            hole.clone(),
            Expr::sort(Level::mvar(u.clone())),
            AssignmentJustification::DirectDefEq,
        )
        .unwrap();
        txn.universes.assign(u, Level::one());
        assert_eq!(
            txn.instantiate_expr(&Expr::mvar(hole)).unwrap(),
            Expr::sort(Level::one())
        );
    }

    #[test]
    fn budget_exhaustion_charges_work_but_publishes_no_child_state() {
        let mut txn = transaction();
        txn.budget.max_heartbeats = 1;
        let cp = txn.checkpoint();
        let mut child = txn.child_txn();
        let hole = declare(&mut child, "child_only");
        child.budget.heartbeats_consumed = 2;
        assert_eq!(
            txn.commit_outcome(&cp, child, TxnOutcome::CommitAll),
            Err("max heartbeats exceeded"),
        );
        assert_eq!(txn.budget.heartbeats_consumed, 2);
        assert!(!txn.mvars.is_declared(&hole));
        assert_eq!(txn.seed, 42);
        txn.verify_no_state_leaks(&cp).unwrap();
    }

    #[test]
    fn saturating_the_heartbeat_counter_is_not_success() {
        let mut budget = ElabBudget::new(0, 512);
        budget.heartbeats_consumed = u64::MAX;
        assert_eq!(budget.check_heartbeat(), Err("heartbeat counter overflow"));
        assert_eq!(budget.heartbeats_consumed, u64::MAX);
    }
}
