//! Native, transactional pattern unification (Athanor, plan §10.2).
//!
//! This is an equation solver, not a declaration-admission authority. It owns
//! beta/zeta reduction, first-order congruence and distinct-local Miller patterns.
//! Each new expression assignment must additionally pass K1 at its declared
//! type, closed over its local context and any typed residual metavariables.
//! Residuals remain unassigned: a conditional typing check is not a completed
//! proof. Unsupported equations and unresolved typing requirements defer.
//! There is no Reference fallback and no unchecked assignment publication.
//!
//! The public methods are inherent methods on `ElabTxn`. A request commits only
//! its metavariables, universes and constraint queue, atomically on success.
//! Failures retain spent work but no speculative assignments or wake-ups.

mod application_congruence;
mod application_head;
mod assignment_types;
mod assignment_universes;
mod checked_locals;
mod delayed;
mod direct_types;
mod flex_flex;
mod local_facts;
mod normalize;
mod pattern_spine;
mod pending;
mod proof_irrelevance;
mod record_eta;
mod reduce;
mod residual;
mod transparency;

use crate::constraint::{Constraint, ConstraintId};
use crate::lctx::LocalContext;
use crate::mvar::{AssignmentJustification, MetavarDecl, MetavarError, MetavarKind, MetavarStore};
use crate::txn::ElabTxn;
use crate::universe::{UniverseInstantiationError, UniverseStore};
use fln_core::expr::{Expr, ExprNode, FVarId, Literal, MVarId};
use fln_core::fast_map::{FastMap, FastSet};
use fln_core::level::{LMVarId, Level, LevelView};
use fln_core::name::Name;
use fln_core::outcome::Outcome;
use fln_env::constants::{
    ConstantInfo, ConstantVal, DefinitionSafety, DefinitionVal, ReducibilityHints,
};
use fln_kernel::verdict::{Budget, Verdict};
use fln_kernel::{Declaration, check};
use std::collections::{HashMap, HashSet, VecDeque};

pub(crate) use checked_locals::{CheckedLocals, SharedCheckedValues as CheckedValuesCache};
pub(super) use delayed::DelayedConstraint;
pub(crate) use local_facts::SharedCache as LocalFactsCache;
pub use pending::{PendingAnswer, PendingSynthesis};
pub use transparency::UnificationTransparency;

#[derive(Debug, Clone, Copy)]
pub struct UnificationBudget {
    pub max_steps: u64,
    pub max_visited_nodes: usize,
    pub max_assignments: usize,
    pub max_metavar_depth: u32,
    pub transparency: UnificationTransparency,
    /// Reduce applications whose original head is a lambda. Applying arguments
    /// to a function exposed by another reduction remains part of that step.
    pub beta: bool,
    /// Reduce admitted recursors and quotient eliminators.
    pub iota: bool,
    /// Substitute local `let` expressions, independently of local declarations.
    pub zeta: bool,
    /// Include nondependent `have` expressions in zeta reduction.
    pub zeta_have: bool,
    /// Discard unused let/have binders even when zeta reduction is disabled.
    pub zeta_unused: bool,
    /// Reduce structure projections, including class projection shortcuts.
    pub proj: bool,
    /// Unfold local let declarations. This is independent of global delta
    /// transparency; automatic `simp` closure leaves these names closed.
    pub zeta_delta: bool,
    /// Enable the direct comparison of proofs of the same proposition. Fixed
    /// recursion parameters use the pin's `withoutProofIrrelevance` policy.
    pub proof_irrelevance: bool,
    /// The pin's `offsetCnstrs` (`isDefEqOffset`, vendored Lean/Meta/Offset.lean:116):
    /// Nat offsets and literals over the canonical class terms (`n + 1`, `2`) are
    /// compared before either side is reduced. Only `rw`'s occurrence query sets it;
    /// elsewhere offsets are still compared after delta exposes `Nat.add`.
    pub offset_constraints: bool,
    /// Enable the pin's exact `solveSelfMax` MGU (`?m =?= max ?m v` -> `?m := max ?n v`,
    /// vendored `Lean/Meta/LevelDefEq.lean:38-44, 116-118`) inside `Engine::levels`.
    pub solve_self_max: bool,
    /// Enable the pin's fixed-point universe approximations (`tryApproxSelfMax` and
    /// `tryApproxMaxMax`, vendored `Lean/Meta/LevelDefEq.lean:50-85`, `Basic.lean:2634-2637`)
    /// only after all exact unification rules reach a fixed point with no progress.
    pub univ_approx: bool,
    /// Infer universe constraints from a bare metavariable alias's declared type
    /// even when the assigned hole's type is closed (`?α : Type u := ?β` with
    /// `?β : Type ?u1` infers `?u1 := u`, mirroring Lean's `checkTypesAndAssign`,
    /// vendored `Lean/Meta/ExprDefEq.lean:666-675`). Disabled by default in
    /// `UnificationBudget::new` so bare-alias validation tests exercise universal
    /// generalization; enabled by source elaboration.
    pub infer_alias_levels: bool,
    /// Accept an assignment without asking the kernel where its type is apparent from the declared
    /// types of what it mentions (`direct_types.rs`). Disabled by default in
    /// `UnificationBudget::new`, whose callers count a kernel query for each assignment; enabled
    /// by source elaboration, whose finished declarations go to the kernel whole.
    pub direct_types: bool,
    /// Defer structure eta against a delta-unfoldable neutral during the
    /// speculative `Abbreviations` pre-pass when a `Default` retry will follow,
    /// matching Lean 4's `isDefEqDelta` before `isDefEqEtaStruct` order
    /// (`Lean/Meta/ExprDefEq.lean:2422-2428`) so definitions such as `Fin.last n`
    /// unfold to `⟨n, ...⟩` rather than assigning `?j := (Fin.last n).1`.
    pub defer_delta_record_eta: bool,
    /// A separate, caller-calibrated bound for each assignment's K1 check.
    pub kernel: Budget,
}

impl UnificationBudget {
    pub fn new(kernel: Budget) -> Self {
        Self {
            max_steps: 100_000,
            max_visited_nodes: 1_000_000,
            max_assignments: 256,
            max_metavar_depth: 0,
            transparency: UnificationTransparency::Abbreviations,
            beta: true,
            iota: true,
            zeta: true,
            zeta_have: true,
            zeta_unused: true,
            proj: true,
            zeta_delta: true,
            proof_irrelevance: true,
            offset_constraints: false,
            solve_self_max: false,
            univ_approx: false,
            infer_alias_levels: false,
            direct_types: false,
            defer_delta_record_eta: false,
            kernel,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UnificationDeferred {
    UnsupportedEquation,
    NotAPattern,
    UnknownMetavariable(MVarId),
    OpaqueMetavariable(MVarId),
    MetavariableDepth(MVarId),
    EscapingLocal(MVarId),
    UnresolvedAssignmentType(MVarId),
    CyclicUniverse(LMVarId),
    ReadOnlyUniverse(LMVarId),
    InvalidLocalContext,
    UnresolvedTypingConstraint(ConstraintId),
    InvalidTypingContext(ConstraintId),
    UnresolvedDelayedAssignment(ConstraintId),
}

/// Nonanswers are not flattened into a Boolean or a kernel rejection. In
/// particular, `AssignmentCheck` preserves the complete kernel outcome.
#[derive(Debug, Clone, PartialEq)]
pub enum UnificationError {
    Deferred(UnificationDeferred),
    /// The canonical Nat comparison decided false. Retrying after other
    /// assignments cannot solve this equation. A speculative match can
    /// still backtrack to another candidate.
    NatOffsetMismatch,
    Cancelled,
    StepLimit {
        limit: u64,
    },
    NodeLimit {
        limit: usize,
    },
    AssignmentLimit {
        limit: usize,
    },
    HeartbeatLimit,
    LooseBoundVariable,
    ExpressionScope,
    /// The reducibility journal an `Instances`/`Default` unfold consults was unreadable.
    Reducibility(crate::reducibility::ReducibilityError),
    /// Class projection reduction could not establish the admitted class registry.
    InstanceRegistry(crate::instances::InstanceRegistryError),
    Metavariable(MetavarError),
    Universe(UniverseInstantiationError),
    /// A native proof-conversion check stopped without a Boolean answer.
    ConversionCheck {
        outcome: Box<Outcome<Verdict>>,
    },
    AssignmentCheck {
        id: MVarId,
        outcome: Box<Outcome<Verdict>>,
    },
    /// The original queued term, not just its synthesized type, failed K1.
    ConstraintCheck {
        id: ConstraintId,
        outcome: Box<Outcome<Verdict>>,
    },
}

impl std::fmt::Display for UnificationError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Deferred(reason) => write!(f, "unification deferred: {reason:?}"),
            Self::NatOffsetMismatch => write!(f, "natural number offsets cannot be equal"),
            Self::Cancelled => write!(f, "unification cancelled"),
            Self::StepLimit { limit } => write!(f, "unification step limit {limit} reached"),
            Self::NodeLimit { limit } => write!(f, "unification node limit {limit} reached"),
            Self::AssignmentLimit { limit } => {
                write!(f, "unification assignment limit {limit} reached")
            }
            Self::HeartbeatLimit => write!(f, "elaboration heartbeat limit reached"),
            Self::LooseBoundVariable => write!(f, "unification input has a loose bound variable"),
            Self::ExpressionScope => {
                write!(f, "unification substitution exceeded expression scope")
            }
            Self::Metavariable(error) => write!(f, "{error}"),
            Self::Universe(error) => write!(f, "{error}"),
            Self::Reducibility(error) => write!(f, "{error}"),
            Self::InstanceRegistry(error) => write!(f, "{error}"),
            Self::ConversionCheck { .. } => {
                write!(f, "kernel proof-conversion check did not complete")
            }
            Self::AssignmentCheck { id, .. } => write!(
                f,
                "kernel did not validate assignment to ?{}",
                id.0.to_display_string()
            ),
            Self::ConstraintCheck { id, .. } => {
                write!(f, "kernel did not validate typing constraint {}", id.0)
            }
        }
    }
}

impl std::error::Error for UnificationError {}

/// Successful equation solving is not an environment publication. Awakened
/// constraints still need processing; residual metavariables are not solved.
#[derive(Debug)]
pub struct UnificationReport {
    pub expression_assignments: Vec<MVarId>,
    pub universe_assignments: Vec<LMVarId>,
    /// Unassigned metavariables quantified by conditional assignment checks,
    /// deduplicated in deterministic first-use dependency order.
    pub residual_metavariables: Vec<MVarId>,
    pub awakened: Vec<Constraint>,
    pub unifier_steps: u64,
    pub visited_nodes: usize,
    pub kernel_checks: usize,
}

struct Meter<'a> {
    steps: u64,
    nodes: usize,
    max_steps: u64,
    max_nodes: usize,
    heartbeat_bound: bool,
    cancelled: &'a dyn Fn() -> bool,
}

impl Meter<'_> {
    fn tick(&mut self) -> Result<(), UnificationError> {
        if (self.cancelled)() {
            return Err(UnificationError::Cancelled);
        }
        if self.steps >= self.max_steps {
            return Err(if self.heartbeat_bound {
                UnificationError::HeartbeatLimit
            } else {
                UnificationError::StepLimit {
                    limit: self.max_steps,
                }
            });
        }
        self.steps += 1;
        Ok(())
    }

    fn node(&mut self) -> Result<(), UnificationError> {
        self.tick()?;
        if self.nodes >= self.max_nodes {
            return Err(UnificationError::NodeLimit {
                limit: self.max_nodes,
            });
        }
        self.nodes += 1;
        Ok(())
    }
}

fn children(expr: &Expr) -> [Option<&Expr>; 3] {
    match expr.node() {
        ExprNode::App { f, a } => [Some(f), Some(a), None],
        ExprNode::Lam {
            binder_type, body, ..
        }
        | ExprNode::ForallE {
            binder_type, body, ..
        } => [Some(binder_type), Some(body), None],
        ExprNode::LetE {
            type_, value, body, ..
        } => [Some(type_), Some(value), Some(body)],
        ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => [Some(expr), None, None],
        _ => [None, None, None],
    }
}

#[derive(Clone, Default)]
struct Facts {
    fvars: FastSet<FVarId>,
    params: Vec<Name>,
    uvars: Vec<LMVarId>,
}

/// Explicit DAG walks precede core substitution and kernel submission. Keys
/// live only while the borrowed roots are pinned; no address is persisted.
#[cfg(test)]
fn facts(expr: &Expr, meter: &mut Meter<'_>) -> Result<Facts, UnificationError> {
    facts_with_cache(expr, None, meter)
}

fn facts_with_cache(
    expr: &Expr,
    local_facts: Option<&local_facts::Cache>,
    meter: &mut Meter<'_>,
) -> Result<Facts, UnificationError> {
    let mut result = Facts::default();
    let mut seen = FastSet::default();
    let mut seen_levels = FastSet::default();
    let mut params = FastSet::default();
    let mut uvars = FastSet::default();
    let mut pending = vec![expr];
    let mut levels = Vec::new();
    while let Some(current) = pending.pop() {
        if !seen.insert(std::ptr::from_ref(current.node())) {
            continue;
        }
        meter.node()?;
        // The immutable syntax flags certify that this subtree contributes
        // no free locals or universe identities. Require binding-closed,
        // hole-free syntax as well: core substitution and instantiation skip
        // these subtrees, while open templates and expression holes still
        // need their structural work charged here. Reduction, equality and
        // kernel submission retain their own independent work accounting.
        if !current.has_fvar()
            && !current.has_expr_mvar()
            && !current.has_level_param()
            && !current.has_level_mvar()
            && !current.has_loose_bvars()
        {
            continue;
        }
        if !current.has_expr_mvar()
            && !current.has_level_mvar()
            && let Some((cached_fvars, cached_params)) =
                local_facts.and_then(|cache| cache.lookup(current))
        {
            for local in cached_fvars {
                meter.node()?;
                result.fvars.insert(local.clone());
            }
            for param in cached_params {
                meter.node()?;
                if params.insert(param.clone()) {
                    result.params.push(param.clone());
                }
            }
            continue;
        }
        match current.node() {
            ExprNode::FVar { id } => {
                result.fvars.insert(id.clone());
            }
            ExprNode::Sort { level } => levels.push(level),
            ExprNode::Const {
                levels: arguments, ..
            } => levels.extend(arguments.iter().rev()),
            _ => {}
        }
        pending.extend(children(current).into_iter().rev().flatten());
    }
    while let Some(level) = levels.pop() {
        if !seen_levels.insert(std::ptr::from_ref(level)) {
            continue;
        }
        meter.node()?;
        match level.view() {
            LevelView::Param(name) if params.insert(name.clone()) => {
                result.params.push(name.clone())
            }
            LevelView::MVar(id) if uvars.insert(id.clone()) => result.uvars.push(id.clone()),
            LevelView::Succ(inner) => levels.push(inner),
            LevelView::Max(a, b) | LevelView::IMax(a, b) => {
                levels.push(b);
                levels.push(a);
            }
            _ => {}
        }
    }
    Ok(result)
}

/// Normalize universe maxima, successor offsets and guarded imax identities.
/// This is a metered sufficient conversion test, not a choice of hole values.
fn simplify_level(level: &Level, meter: &mut Meter<'_>) -> Result<Level, UnificationError> {
    normalize::simplify(level, meter)
}

fn level_contains_mvar(
    level: &Level,
    target: &LMVarId,
    meter: &mut Meter<'_>,
) -> Result<bool, UnificationError> {
    let mut stack = vec![level];
    let mut visited = FastSet::default();
    while let Some(cur) = stack.pop() {
        if !visited.insert(std::ptr::from_ref(cur)) {
            continue;
        }
        meter.node()?;
        match cur.view() {
            LevelView::MVar(id) if id == target => return Ok(true),
            LevelView::Succ(inner) => stack.push(inner),
            LevelView::Max(a, b) | LevelView::IMax(a, b) => {
                stack.push(b);
                stack.push(a);
            }
            _ => {}
        }
    }
    Ok(false)
}

/// Mirror Lean 4's `strictOccursMax` (`Lean/Meta/LevelDefEq.lean:20-26`):
/// true iff `target` occurs strictly inside some non-`max` operand of a `max`.
fn level_strict_occurs_max(
    target: &LMVarId,
    level: &Level,
    meter: &mut Meter<'_>,
) -> Result<bool, UnificationError> {
    let mut stack = vec![level];
    while let Some(cur) = stack.pop() {
        meter.node()?;
        match cur.view() {
            LevelView::Max(a, b) => {
                stack.push(b);
                stack.push(a);
            }
            LevelView::MVar(id) if id == target => {}
            _ => {
                if level_contains_mvar(cur, target, meter)? {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}

/// Mirror Lean 4's `mkMaxArgsDiff` (`Lean/Meta/LevelDefEq.lean:29-32`).
fn level_mk_max_args_diff(
    target: &LMVarId,
    level: &Level,
    initial: Level,
    meter: &mut Meter<'_>,
) -> Result<Level, UnificationError> {
    let mut leaves = Vec::new();
    let mut stack = vec![level];
    while let Some(cur) = stack.pop() {
        meter.node()?;
        match cur.view() {
            LevelView::Max(a, b) => {
                stack.push(b);
                stack.push(a);
            }
            LevelView::MVar(id) if id == target => {}
            _ => leaves.push(cur.clone()),
        }
    }
    let mut acc = initial;
    for leaf in leaves {
        meter.node()?;
        acc = Level::try_smart_max(acc, leaf).map_err(|_| UnificationError::ExpressionScope)?;
    }
    Ok(acc)
}

/// Mirror Lean 4's `decLevel?` (`Lean/Meta/DecLevel.lean`): decrement one
/// `Succ` layer across `Max` nodes, returning `None` if any leaf is not `Succ`.
fn level_dec(level: &Level, meter: &mut Meter<'_>) -> Result<Option<Level>, UnificationError> {
    enum Step<'a> {
        Visit(&'a Level),
        Join,
    }
    let mut stack = vec![Step::Visit(level)];
    let mut out: Vec<Level> = Vec::new();
    while let Some(step) = stack.pop() {
        meter.node()?;
        match step {
            Step::Visit(node) => match node.view() {
                LevelView::Succ(inner) => out.push(inner.clone()),
                LevelView::Max(a, b) => {
                    stack.push(Step::Join);
                    stack.push(Step::Visit(b));
                    stack.push(Step::Visit(a));
                }
                _ => return Ok(None),
            },
            Step::Join => {
                let b = out.pop().ok_or(UnificationError::ExpressionScope)?;
                let a = out.pop().ok_or(UnificationError::ExpressionScope)?;
                out.push(Level::max(a, b).map_err(|_| UnificationError::ExpressionScope)?);
            }
        }
    }
    Ok(out.pop())
}

/// The assignments [`same_terms_with`] reads through: an assigned hole is its value, as
/// the pin's `isDefEq` sees it, so two sides equal up to assignment are the same term.
struct Assigned<'a> {
    mvars: &'a MetavarStore,
    universes: &'a UniverseStore,
}

fn same_levels(
    left: &Level,
    right: &Level,
    meter: &mut Meter<'_>,
) -> Result<bool, UnificationError> {
    same_levels_with(left, right, None, false, meter)
}

fn same_levels_with<'a>(
    left: &'a Level,
    right: &'a Level,
    assigned: Option<&Assigned<'a>>,
    normalize_on_mismatch: bool,
    meter: &mut Meter<'_>,
) -> Result<bool, UnificationError> {
    let orig_left = left;
    let orig_right = right;
    let mut pending = vec![(left, right)];
    let mut seen = FastSet::default();
    let mut matched = true;
    while let Some((left, right)) = pending.pop() {
        if !seen.insert((std::ptr::from_ref(left), std::ptr::from_ref(right))) {
            continue;
        }
        meter.node()?;
        let value = |level: &Level| match level.view() {
            LevelView::MVar(id) => assigned.and_then(|stores| stores.universes.get_assignment(id)),
            _ => None,
        };
        match (left.view(), right.view()) {
            (LevelView::Zero, LevelView::Zero) => {}
            (LevelView::Param(a), LevelView::Param(b)) if a == b => {}
            (LevelView::MVar(a), LevelView::MVar(b)) if a == b => {}
            _ if let Some(left) = value(left) => pending.push((left, right)),
            _ if let Some(right) = value(right) => pending.push((left, right)),
            (LevelView::Succ(a), LevelView::Succ(b)) => pending.push((a, b)),
            (LevelView::Max(a, b), LevelView::Max(c, d))
            | (LevelView::IMax(a, b), LevelView::IMax(c, d)) => {
                pending.push((b, d));
                pending.push((a, c));
            }
            _ => {
                matched = false;
                break;
            }
        }
    }
    if matched {
        return Ok(true);
    }
    if !normalize_on_mismatch {
        return Ok(false);
    }
    let may_normalize = |level: &Level| {
        matches!(
            level.view(),
            LevelView::Max(..) | LevelView::IMax(..) | LevelView::Succ(_) | LevelView::MVar(_)
        )
    };
    if !may_normalize(orig_left) && !may_normalize(orig_right) {
        return Ok(false);
    }
    let inst_left = match assigned {
        Some(stores) if orig_left.has_mvar() => stores
            .universes
            .instantiate(orig_left)
            .map_err(UnificationError::Universe)?,
        _ => orig_left.clone(),
    };
    let inst_right = match assigned {
        Some(stores) if orig_right.has_mvar() => stores
            .universes
            .instantiate(orig_right)
            .map_err(UnificationError::Universe)?,
        _ => orig_right.clone(),
    };
    let norm_left = simplify_level(&inst_left, meter)?;
    let norm_right = simplify_level(&inst_right, meter)?;
    same_levels(&norm_left, &norm_right, meter)
}

/// A sufficient reflexivity test, not a negative definitional-equality verdict.
/// Binder names/styles and metadata do not affect this equality. Pair memoization
/// prevents exponentially shared terms from becoming exponentially many tasks.
fn same_terms(left: &Expr, right: &Expr, meter: &mut Meter<'_>) -> Result<bool, UnificationError> {
    same_terms_with(left, right, None, false, meter)
}

/// [`same_terms`], reading through `assigned` when it is given.
fn same_terms_with<'a>(
    left: &'a Expr,
    right: &'a Expr,
    assigned: Option<&Assigned<'a>>,
    normalize_levels: bool,
    meter: &mut Meter<'_>,
) -> Result<bool, UnificationError> {
    if std::ptr::eq(left.node(), right.node()) {
        meter.tick()?;
        return Ok(true);
    }
    let mut pending = vec![(left, right)];
    let mut seen = FastSet::default();
    while let Some((left, right)) = pending.pop() {
        if std::ptr::eq(left.node(), right.node()) {
            continue;
        }
        if !seen.insert((
            std::ptr::from_ref(left.node()),
            std::ptr::from_ref(right.node()),
        )) {
            continue;
        }
        meter.node()?;
        let value = |term: &Expr| match term.node() {
            ExprNode::MVar { id } => assigned.and_then(|stores| stores.mvars.get_assigned_expr(id)),
            _ => None,
        };
        match (left.node(), right.node()) {
            (ExprNode::MData { expr, .. }, _) => pending.push((expr, right)),
            (_, ExprNode::MData { expr, .. }) => pending.push((left, expr)),
            (ExprNode::BVar { idx: a }, ExprNode::BVar { idx: b }) if a == b => {}
            (ExprNode::FVar { id: a }, ExprNode::FVar { id: b }) if a == b => {}
            (ExprNode::MVar { id: a }, ExprNode::MVar { id: b }) if a == b => {}
            _ if let Some(left) = value(left) => pending.push((left, right)),
            _ if let Some(right) = value(right) => pending.push((left, right)),
            (ExprNode::Lit { literal: a }, ExprNode::Lit { literal: b }) if a == b => {}
            (ExprNode::Sort { level: a }, ExprNode::Sort { level: b }) => {
                if !same_levels_with(a, b, assigned, normalize_levels, meter)? {
                    return Ok(false);
                }
            }
            (
                ExprNode::Const {
                    name: a,
                    levels: ua,
                },
                ExprNode::Const {
                    name: b,
                    levels: ub,
                },
            ) if a == b && ua.len() == ub.len() => {
                for (a, b) in ua.iter().zip(ub) {
                    if !same_levels_with(a, b, assigned, normalize_levels, meter)? {
                        return Ok(false);
                    }
                }
            }
            (ExprNode::App { f: a, a: b }, ExprNode::App { f: c, a: d }) => {
                pending.push((b, d));
                pending.push((a, c));
            }
            (
                ExprNode::Lam {
                    binder_type: a,
                    body: b,
                    ..
                },
                ExprNode::Lam {
                    binder_type: c,
                    body: d,
                    ..
                },
            )
            | (
                ExprNode::ForallE {
                    binder_type: a,
                    body: b,
                    ..
                },
                ExprNode::ForallE {
                    binder_type: c,
                    body: d,
                    ..
                },
            ) => {
                pending.push((b, d));
                pending.push((a, c));
            }
            (
                ExprNode::LetE {
                    type_: a,
                    value: b,
                    body: c,
                    ..
                },
                ExprNode::LetE {
                    type_: d,
                    value: e,
                    body: f,
                    ..
                },
            ) => {
                pending.push((c, f));
                pending.push((b, e));
                pending.push((a, d));
            }
            (
                ExprNode::Proj {
                    struct_name: a,
                    idx: i,
                    expr: x,
                },
                ExprNode::Proj {
                    struct_name: b,
                    idx: j,
                    expr: y,
                },
            ) if a == b && i == j => pending.push((x, y)),
            _ => return Ok(false),
        }
    }
    Ok(true)
}

type Equation = (Expr, Expr, LocalContext);

/// Kept separate from equations: a synthesized type is only a hint, whereas
/// the original term must cross K1 before the queue row can be discharged.
pub(super) struct TypingConstraint {
    pub id: ConstraintId,
    pub expr: Expr,
    pub expected_type: Expr,
    pub depth: u32,
    pub locals: LocalContext,
}

enum ValidationTarget {
    Assignment(MVarId),
    Constraint(ConstraintId),
}

impl ValidationTarget {
    fn unresolved(&self) -> UnificationDeferred {
        match self {
            Self::Assignment(id) => UnificationDeferred::UnresolvedAssignmentType(id.clone()),
            Self::Constraint(id) => UnificationDeferred::UnresolvedTypingConstraint(*id),
        }
    }

    fn escaping(&self) -> UnificationDeferred {
        match self {
            Self::Assignment(id) => UnificationDeferred::EscapingLocal(id.clone()),
            Self::Constraint(id) => UnificationDeferred::InvalidTypingContext(*id),
        }
    }
}

enum LiteralStep {
    Equal,
    Compare(Expr, Expr),
}

/// One fully validated immutable declaration snapshot. Cloning a transaction
/// copies this memo; branches never share mutable cache state. It is not part
/// of transaction equality and cannot publish a declaration or assignment.
#[derive(Clone, Default)]
pub(crate) struct NatSubModelCache {
    snapshot: Option<fln_env::environment::Environment>,
}

impl std::fmt::Debug for NatSubModelCache {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("NatSubModelCache")
            .field("validated", &self.snapshot.is_some())
            .finish()
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct EtaTypePolicy {
    generation: usize,
    transparency: UnificationTransparency,
    beta: bool,
    zeta: bool,
    zeta_have: bool,
    zeta_unused: bool,
    zeta_delta: bool,
    iota: bool,
    proj: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct GroundDefEqPolicy {
    transparency: UnificationTransparency,
    beta: bool,
    iota: bool,
    zeta: bool,
    zeta_have: bool,
    zeta_unused: bool,
    proj: bool,
    zeta_delta: bool,
    proof_irrelevance: bool,
    offset_constraints: bool,
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct GroundDefEqKey {
    left: Expr,
    right: Expr,
    policy: GroundDefEqPolicy,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct GroundWhnfPolicy {
    transparency: UnificationTransparency,
    beta: bool,
    iota: bool,
    zeta: bool,
    zeta_have: bool,
    zeta_unused: bool,
    proj: bool,
    zeta_delta: bool,
    lazy_outer_delta: bool,
    lazy_projection_delta: bool,
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) struct GroundWhnfKey {
    expr: Expr,
    policy: GroundWhnfPolicy,
}

const MAX_GROUND_REFUSED_CACHE: usize = 4096;
const MAX_GROUND_WHNF_CACHE: usize = 4096;

use crate::LocalDecl;
type EtaTypeCacheBucket = Vec<(Expr, Vec<LocalDecl>, Option<Expr>)>;

struct Engine<'a> {
    work: ElabTxn,
    budget: UnificationBudget,
    meter: Meter<'a>,
    reserved: HashSet<FVarId>,
    reserved_trail: Vec<FVarId>,
    initial_next_local: u64,
    next_local: u64,
    assigned: Vec<MVarId>,
    assigned_levels: Vec<LMVarId>,
    residuals: Vec<MVarId>,
    awakened: Vec<Constraint>,
    kernel_checks: usize,
    // Assignments a batch end has already K1-checked, here or in a committed trial. An
    // assignment is never revised, and its check abstracts every residual it still reads, so a
    // later instantiation cannot invalidate it: one check per assignment suffices.
    checked_assignments: FastSet<MVarId>,
    checked_trail: Vec<MVarId>,
    // Facts describe immutable syntax, not its interpretation under assignments
    // or a local context. Pin every key's allocation until this batch ends so a
    // freed temporary cannot donate its address to an unrelated expression.
    fact_cache: FastMap<usize, (Expr, Facts)>,
    local_facts: local_facts::SharedCache,
    checked_values: checked_locals::SharedCheckedValues,
    // Per-generation/policy cache for `eta_neutral_type`, pinning keys and
    // contexts so nested class-projection spines (e.g. `Monad.toApplicative`)
    // are not re-walked across `proof_irrelevance`, `record_eta`, `unit_like_eta`,
    // and application peeling. Cleared on generation/policy change or rollback.
    eta_type_cache_policy: Option<EtaTypePolicy>,
    eta_type_cache: FastMap<usize, EtaTypeCacheBucket>,
    // Bounded per-batch semantic refusal memo for ground (mvar-free, base-lctx)
    // equations, mirroring Lean 4's `defEqPerm` cache (`Lean/Meta/ExprDefEq.lean:2440-2480`)
    // so unfolding multi-layer definitions (e.g. `Int.lt` -> `Int.le` -> `Int.sub` -> `Int.neg`)
    // does not re-solve the same refuted ground sub-equations exponentially many times.
    // Never stores resource/cancellation/depth-capped stops.
    ground_refused: FastSet<GroundDefEqKey>,
    ground_whnf_top: FastMap<GroundWhnfKey, Expr>,
    ground_whnf_demand: FastMap<GroundWhnfKey, (Expr, Vec<Expr>)>,
    hit_congruence_depth_limit: bool,
    nat_literals_valid: Option<bool>,
    nat_sub_model_valid: Option<bool>,
    projection_registry: crate::instances::RegistryCache,
    pending: pending::PendingState<'a>,
    congruence_depth: u8,
    // Inside a first-order approximation's trial, which has no fixed point to wait for: the
    // pin's whole `processAssignment` rule applies at once, as its recursive `isDefEq` does.
    first_order_trial: bool,
    // A speculative argument comparison that, like the pin's `isDefEqArgs`, answers each
    // argument outright: the first equation it cannot solve now refuses the trial, rather
    // than entering the worklist's retries, instance synthesis and head recovery.
    fail_fast: bool,
    // Set at congruence depth 0 once `self.work.lctx` has been reserved (and validated if an
    // equation used it). Depth-0 reservations are never rolled back and `self.work.lctx` is
    // immutable inside `Engine`, so nested congruence trials need not re-walk it.
    lctx_reserved: bool,
    pending_reserve_lctx: bool,
    pending_reserve_roots: Vec<Expr>,
    work_lctx_validated: bool,
    // Active only inside `try_shared_head_congruence` / `try_implicit_arg_congruence`
    // trials when assignments are permitted: mirrors Lean's `postponeIsLevelDefEq`
    // (`Lean/Meta/LevelDefEq.lean:167-176`) so a deferred level equation containing an
    // assignable level metavariable (e.g. `max ?a ?b =?= max u_1 u_2` before a sibling
    // instance solves `?a, ?b`) is deferred to the enclosing worklist rather than
    // refusing the congruence trial and unfolding a typeclass diamond. Always `None`
    // at congruence depth 0.
    postponed_levels: Option<Vec<Equation>>,
    /// When true, `Engine::solve` defers per-group `check_assignment` K1 checks
    /// to the enclosing `try_congruence_equations_inner` call so failing later
    /// argument groups roll back without paying wasted K1 validation work.
    defer_congruence_checks: bool,
    k_proof_irrelevance_depth: u8,
    matcher_guard_depth: u8,
    matcher_unfold: bool,
    barrier: fln_core::divergence_barrier::BarrierMonitorV1,
}

pub(super) struct PatternCandidate {
    pub(super) id: MVarId,
    pub(super) declaration: MetavarDecl,
    pub(super) binders: Vec<FVarId>,
    pub(super) value: Expr,
    pub(super) function_type: Expr,
    pub(super) arity: usize,
}

impl Engine<'_> {
    fn reserve_id(&mut self, id: FVarId) -> bool {
        let inserted = self.reserved.insert(id.clone());
        if inserted && self.congruence_depth > 0 {
            self.reserved_trail.push(id);
        }
        inserted
    }

    fn mark_checked_assignment(&mut self, id: MVarId) {
        if self.checked_assignments.insert(id.clone()) && self.congruence_depth > 0 {
            self.checked_trail.push(id);
        }
    }

    fn generation(&self) -> usize {
        self.assigned
            .len()
            .saturating_add(self.assigned_levels.len())
    }

    fn scan(&mut self, expr: &Expr) -> Result<Facts, UnificationError> {
        self.meter.tick()?;
        let key = expr.allocation_identity();
        if let Some((_, found)) = self.fact_cache.get(&key) {
            // Copying metadata is work too. Cache hits may avoid a DAG walk,
            // never cancellation checks or the cost of a large result.
            for _ in 0..found.fvars.len() + found.params.len() + found.uvars.len() {
                self.meter.node()?;
            }
            return Ok(found.clone());
        }
        let found = self.local_facts.scan_or_fallback(expr, &mut self.meter)?;
        for id in &found.fvars {
            self.reserve_id(id.clone());
        }
        for _ in 0..found.fvars.len() + found.params.len() + found.uvars.len() {
            self.meter.node()?;
        }
        self.fact_cache.insert(key, (expr.clone(), found.clone()));
        Ok(found)
    }

    fn eta_type_policy(&self) -> EtaTypePolicy {
        EtaTypePolicy {
            generation: self.generation(),
            transparency: self.budget.transparency,
            beta: self.budget.beta,
            zeta: self.budget.zeta,
            zeta_have: self.budget.zeta_have,
            zeta_unused: self.budget.zeta_unused,
            zeta_delta: self.budget.zeta_delta,
            iota: self.budget.iota,
            proj: self.budget.proj,
        }
    }

    fn invalidate_eta_type_cache(&mut self) {
        self.eta_type_cache_policy = None;
        self.eta_type_cache.clear();
    }

    pub(super) fn ground_defeq_policy(&self) -> GroundDefEqPolicy {
        GroundDefEqPolicy {
            transparency: self.budget.transparency,
            beta: self.budget.beta,
            iota: self.budget.iota,
            zeta: self.budget.zeta,
            zeta_have: self.budget.zeta_have,
            zeta_unused: self.budget.zeta_unused,
            proj: self.budget.proj,
            zeta_delta: self.budget.zeta_delta,
            proof_irrelevance: self.budget.proof_irrelevance,
            offset_constraints: self.budget.offset_constraints,
        }
    }

    fn locals_matches_work_lctx(&self, locals: &LocalContext) -> bool {
        if locals == &self.work.lctx {
            return true;
        }
        let base = self.work.lctx.decls();
        let decls = locals.decls();
        decls.len() >= base.len()
            && base.iter().zip(decls.iter()).all(|(b, d)| {
                b.id == d.id
                    && b.type_.allocation_identity() == d.type_.allocation_identity()
                    && b.value.as_ref().map(Expr::allocation_identity)
                        == d.value.as_ref().map(Expr::allocation_identity)
            })
    }

    fn is_cacheable_local(&self, id: &FVarId, locals: &LocalContext) -> bool {
        if self.work.lctx.contains(id) {
            return true;
        }
        if !locals.find(id).is_some_and(|decl| decl.value.is_none()) {
            return false;
        }
        matches!(
            id.0.leaf_view(),
            fln_core::name::LeafView::Str(suffix)
                if suffix
                    .parse::<u64>()
                    .is_ok_and(|n| n >= self.initial_next_local)
                    && id.0.parent() == Name::from_components(["_fln_unify_local"])
        )
    }

    fn ground_defeq_key(
        &mut self,
        left: &Expr,
        right: &Expr,
        locals: &LocalContext,
        policy: GroundDefEqPolicy,
    ) -> Result<Option<GroundDefEqKey>, UnificationError> {
        if left.has_expr_mvar()
            || right.has_expr_mvar()
            || left.has_level_mvar()
            || right.has_level_mvar()
            || left.has_loose_bvars()
            || right.has_loose_bvars()
        {
            return Ok(None);
        }
        if left.has_fvar() || right.has_fvar() {
            if !self.locals_matches_work_lctx(locals) || !checked_locals::locals_are_closed(locals)
            {
                return Ok(None);
            }
            // When `locals` has extra binder parameters beyond `self.work.lctx`,
            // cache if every extra local is a non-let parameter and every FVar
            // referenced by `left`/`right` is either in the immutable base
            // context `self.work.lctx` or a monotonic engine-fresh binder local
            // (never reused across trials).
            if locals != &self.work.lctx {
                let extra = &locals.decls()[self.work.lctx.len()..];
                if extra.iter().any(|decl| decl.value.is_some()) {
                    return Ok(None);
                }
                if left.has_fvar()
                    && !self
                        .scan(left)?
                        .fvars
                        .iter()
                        .all(|id| self.is_cacheable_local(id, locals))
                {
                    return Ok(None);
                }
                if right.has_fvar()
                    && !self
                        .scan(right)?
                        .fvars
                        .iter()
                        .all(|id| self.is_cacheable_local(id, locals))
                {
                    return Ok(None);
                }
            }
        }
        Ok(Some(GroundDefEqKey {
            left: left.clone(),
            right: right.clone(),
            policy,
        }))
    }

    pub(super) fn is_ground_refused(
        &mut self,
        left: &Expr,
        right: &Expr,
        locals: &LocalContext,
    ) -> Result<bool, UnificationError> {
        if self.ground_refused.is_empty() {
            return Ok(false);
        }
        let policy = self.ground_defeq_policy();
        let Some(key) = self.ground_defeq_key(left, right, locals, policy)? else {
            return Ok(false);
        };
        if self.ground_refused.contains(&key) {
            return Ok(true);
        }
        let swapped = GroundDefEqKey {
            left: key.right,
            right: key.left,
            policy: key.policy,
        };
        Ok(self.ground_refused.contains(&swapped))
    }

    pub(super) fn remember_ground_refused(
        &mut self,
        left: &Expr,
        right: &Expr,
        locals: &LocalContext,
        policy: GroundDefEqPolicy,
    ) -> Result<(), UnificationError> {
        if self.ground_refused.len() >= MAX_GROUND_REFUSED_CACHE {
            return Ok(());
        }
        if let Some(key) = self.ground_defeq_key(left, right, locals, policy)? {
            self.ground_refused.insert(key);
        }
        Ok(())
    }

    pub(super) fn ground_whnf_key(
        &mut self,
        expr: &Expr,
        locals: &LocalContext,
        transparency: UnificationTransparency,
        lazy_outer_delta: bool,
        lazy_projection_delta: bool,
    ) -> Result<Option<GroundWhnfKey>, UnificationError> {
        if self.matcher_unfold
            || expr.has_expr_mvar()
            || expr.has_level_mvar()
            || expr.has_loose_bvars()
        {
            return Ok(None);
        }
        if expr.has_fvar() {
            if !self.locals_matches_work_lctx(locals) {
                return Ok(None);
            }
            if locals != &self.work.lctx {
                let extra = &locals.decls()[self.work.lctx.len()..];
                if extra.iter().any(|decl| decl.value.is_some())
                    || !self
                        .scan(expr)?
                        .fvars
                        .iter()
                        .all(|id| self.is_cacheable_local(id, locals))
                {
                    return Ok(None);
                }
            }
        }
        Ok(Some(GroundWhnfKey {
            expr: expr.clone(),
            policy: GroundWhnfPolicy {
                transparency,
                beta: self.budget.beta,
                iota: self.budget.iota,
                zeta: self.budget.zeta,
                zeta_have: self.budget.zeta_have,
                zeta_unused: self.budget.zeta_unused,
                proj: self.budget.proj,
                zeta_delta: self.budget.zeta_delta,
                lazy_outer_delta,
                lazy_projection_delta,
            },
        }))
    }

    pub(super) fn lookup_ground_whnf_top(
        &mut self,
        expr: &Expr,
        locals: &LocalContext,
        transparency: UnificationTransparency,
        lazy_outer_delta: bool,
        lazy_projection_delta: bool,
    ) -> Result<Option<Expr>, UnificationError> {
        if self.ground_whnf_top.is_empty() {
            return Ok(None);
        }
        let Some(key) = self.ground_whnf_key(
            expr,
            locals,
            transparency,
            lazy_outer_delta,
            lazy_projection_delta,
        )?
        else {
            return Ok(None);
        };
        Ok(self.ground_whnf_top.get(&key).cloned())
    }

    pub(super) fn remember_ground_whnf_top(&mut self, key: GroundWhnfKey, result: Expr) {
        if self.ground_whnf_top.len() < MAX_GROUND_WHNF_CACHE {
            self.ground_whnf_top.insert(key, result);
        }
    }

    pub(super) fn lookup_ground_whnf_demand(
        &mut self,
        expr: &Expr,
        locals: &LocalContext,
        transparency: UnificationTransparency,
        lazy_outer_delta: bool,
        lazy_projection_delta: bool,
    ) -> Result<Option<(Expr, Vec<Expr>)>, UnificationError> {
        if self.ground_whnf_demand.is_empty() {
            return Ok(None);
        }
        let Some(key) = self.ground_whnf_key(
            expr,
            locals,
            transparency,
            lazy_outer_delta,
            lazy_projection_delta,
        )?
        else {
            return Ok(None);
        };
        Ok(self.ground_whnf_demand.get(&key).cloned())
    }

    pub(super) fn remember_ground_whnf_demand(
        &mut self,
        key: GroundWhnfKey,
        head: &Expr,
        args: &[Expr],
    ) {
        if self.ground_whnf_demand.len() < MAX_GROUND_WHNF_CACHE {
            self.ground_whnf_demand
                .insert(key, (head.clone(), args.to_vec()));
        }
    }

    fn is_ground_unblockable(&self, (left, right, locals): &Equation) -> bool {
        !left.has_expr_mvar()
            && !right.has_expr_mvar()
            && !left.has_level_mvar()
            && !right.has_level_mvar()
            // Two syntactically ground proof variables can still expose
            // an index or sort equation through their declared types.
            && checked_locals::locals_are_closed(locals)
    }

    fn instantiate(&mut self, expr: &Expr) -> Result<Expr, UnificationError> {
        if !expr.has_expr_mvar() && !expr.has_level_mvar() {
            self.meter.tick()?;
            return Ok(expr.clone());
        }
        self.scan(expr)?;
        let mut expanded = if expr.has_expr_mvar() {
            let next = self.work.mvars.instantiate(expr);
            if next.allocation_identity() != expr.allocation_identity() {
                self.scan(&next)?;
            }
            next
        } else {
            expr.clone()
        };
        if expanded.has_level_mvar() {
            let before = expanded.allocation_identity();
            let remaining = self
                .budget
                .max_visited_nodes
                .saturating_sub(self.meter.nodes);
            expanded = self
                .work
                .universes
                .instantiate_expr_with_limit(&expanded, remaining)
                .map_err(UnificationError::Universe)?;
            if expanded.allocation_identity() != before {
                self.scan(&expanded)?;
            }
        }
        Ok(expanded)
    }

    fn ensure_reserved(&mut self) -> Result<(), UnificationError> {
        if !self.pending_reserve_lctx && self.pending_reserve_roots.is_empty() {
            return Ok(());
        }
        let reserve_lctx = self.pending_reserve_lctx && !self.lctx_reserved;
        let mut roots = self.pending_reserve_roots.clone();
        if reserve_lctx {
            for local in self.work.lctx.decls() {
                self.meter.node()?;
                self.reserved.insert(local.id.clone());
                if local.type_.has_fvar() || local.type_.has_expr_mvar() {
                    roots.push(local.type_.clone());
                }
                if let Some(value) = &local.value
                    && (value.has_fvar() || value.has_expr_mvar())
                {
                    roots.push(value.clone());
                }
            }
        }
        if !roots.is_empty() {
            self.reserve_reachable(roots)?;
        }
        self.pending_reserve_roots.clear();
        if reserve_lctx {
            self.lctx_reserved = true;
            self.pending_reserve_lctx = false;
        }
        Ok(())
    }

    fn fresh(&mut self) -> Result<FVarId, UnificationError> {
        self.ensure_reserved()?;
        loop {
            self.meter.tick()?;
            let suffix = self.next_local.to_string();
            self.next_local = self
                .next_local
                .checked_add(1)
                .ok_or(UnificationError::ExpressionScope)?;
            let id = FVarId(Name::from_components(["_fln_unify_local", suffix.as_str()]));
            if self.reserve_id(id.clone()) {
                return Ok(id);
            }
        }
    }

    fn fresh_level_mvar(&mut self) -> Result<LMVarId, UnificationError> {
        loop {
            self.meter.tick()?;
            let index = self.next_local;
            self.next_local = self
                .next_local
                .checked_add(1)
                .ok_or(UnificationError::ExpressionScope)?;
            let suffix = index.to_string();
            let id = LMVarId(Name::from_components(["_fln_unify_u", suffix.as_str()]));
            if !self.work.universes.is_assigned(&id) {
                self.work.universes.register_fresh_unify(id.clone());
                return Ok(id);
            }
        }
    }

    /// Whether `type_` (after peeling any leading `∀` binders) is headed by a
    /// registered type class. This also covers ordinary class parameters,
    /// which do not carry the candidate prerequisite's instance_typed flag.
    fn is_class_typed(&mut self, type_: &Expr) -> Result<bool, UnificationError> {
        let mut cursor = type_;
        loop {
            self.meter.tick()?;
            match cursor.node() {
                ExprNode::ForallE { body, .. } | ExprNode::MData { expr: body, .. } => {
                    cursor = body;
                }
                ExprNode::App { f, .. } => cursor = f,
                ExprNode::Const { name, .. } => {
                    return Ok(self
                        .projection_registry
                        .read(&self.work.env)
                        .map_err(UnificationError::InstanceRegistry)?
                        .is_class(name));
                }
                _ => return Ok(false),
            }
        }
    }

    /// Queue or eagerly solve an assignment's type equation (`mvarType =?= vType`).
    /// For non-instance metavariables when the caller's transparency is below
    /// `Default` (e.g. `rw` / `simp` matching at `Abbreviations` / `Instances`),
    /// mirror the pin's `checkTypesAndAssign` (Lean/Meta/ExprDefEq.lean).
    /// Compare result types at least at Implicit by default. The opt-out
    /// raises this to Default only within the assignment-type query.
    fn enqueue_assignment_type_equation(
        &mut self,
        equation: Equation,
        is_pending_hole: bool,
        pending: &mut VecDeque<Equation>,
    ) -> Result<(), UnificationError> {
        if self.budget.transparency < UnificationTransparency::Default
            && self.budget.transparency != UnificationTransparency::None
            && !is_pending_hole
            && !self.is_class_typed(&equation.0)?
            && self.try_assignment_type_equation(&equation, pending)?
        {
            return Ok(());
        }
        pending.push_front(equation);
        Ok(())
    }

    /// Instantiate the loose bvars that consecutive peeled binders bound in `body`, with the
    /// closed `values` in binder order (outermost first), in one substitution: the pin's
    /// `instantiateRange`/`betaRev`. One substitution per binder would walk every
    /// intermediate term; this walks the body, the values and the result once each. Callers
    /// pass only closed values, for which this equals the binder-by-binder substitution.
    fn substitute_many(&mut self, body: &Expr, values: &[Expr]) -> Result<Expr, UnificationError> {
        debug_assert!(values.iter().all(|value| !value.has_loose_bvars()));
        if !body.has_loose_bvars() {
            self.meter.tick()?;
            return Ok(body.clone());
        }
        self.scan(body)?;
        for value in values {
            self.scan(value)?;
        }
        let result = body
            .subst_loose(0, values)
            .map_err(|_| UnificationError::ExpressionScope)?;
        self.scan(&result)?;
        Ok(result)
    }

    fn substitute(&mut self, body: &Expr, value: &Expr) -> Result<Expr, UnificationError> {
        if !body.has_loose_bvars() {
            self.meter.tick()?;
            return Ok(body.clone());
        }
        self.scan(body)?;
        self.scan(value)?;
        let result = body
            .subst_loose(0, std::slice::from_ref(value))
            .map_err(|_| UnificationError::ExpressionScope)?;
        self.scan(&result)?;
        Ok(result)
    }

    fn assignment_slot(&self) -> Result<(), UnificationError> {
        if self.generation() >= self.budget.max_assignments {
            Err(UnificationError::AssignmentLimit {
                limit: self.budget.max_assignments,
            })
        } else {
            Ok(())
        }
    }

    /// Build a scope-checked pattern assignment candidate without checking
    /// residual-metavariable scopes or mutating metavariable assignments.
    pub(super) fn build_pattern_candidate(
        &mut self,
        lhs: &Expr,
        rhs: &Expr,
        locals: &LocalContext,
    ) -> Result<Option<PatternCandidate>, UnificationError> {
        let mut head = lhs;
        let mut arguments = Vec::new();
        while let ExprNode::App { f, a } = head.node() {
            self.meter.tick()?;
            arguments.push(a.clone());
            head = f;
        }
        let ExprNode::MVar { id } = head.node() else {
            return Ok(None);
        };
        let declaration = self.work.mvars.get_decl(id).cloned().ok_or_else(|| {
            UnificationError::Deferred(UnificationDeferred::UnknownMetavariable(id.clone()))
        })?;
        if declaration.kind == MetavarKind::SyntheticOpaque {
            return Err(UnificationError::Deferred(
                UnificationDeferred::OpaqueMetavariable(id.clone()),
            ));
        }
        if !self.work.mvars.assignment_permitted(id)
            || declaration.depth > self.budget.max_metavar_depth
        {
            return Err(UnificationError::Deferred(
                UnificationDeferred::MetavariableDepth(id.clone()),
            ));
        }
        arguments.reverse();
        let mut distinct = HashSet::new();
        let mut binders = Vec::new();
        let mut function_type = declaration.type_.clone();
        // The pin's `processConstApprox` for a metavariable abstracting exactly its arguments
        // (`numScopeArgs`): past the pattern prefix, the solution is constant in the remaining
        // arguments, `?F (n - 99) =?= Nat` giving `?F := fun _ => Nat`.
        let mut constant_suffix = Vec::new();
        for (index, argument) in arguments.iter().enumerate() {
            // A local already in the metavariable's own context is no pattern variable unless
            // `quasiPatternApprox` is set (`processAssignment`, vendored
            // `Lean/Meta/ExprDefEq.lean:1317`). Term elaboration runs without it, so
            // `?m σ =?= StateT σ Id σ` is left to first-order approximation, `?m := StateT σ Id`,
            // and never becomes `?m := fun σ => StateT σ Id σ`.
            let pattern_argument = match argument.node() {
                ExprNode::FVar { id: local_id }
                    if !distinct.contains(local_id)
                        && locals.contains(local_id)
                        && (self.work.quasi_pattern_approx
                            || !declaration.lctx.contains(local_id)) =>
                {
                    Some(local_id.clone())
                }
                _ => None,
            };
            let Some(local_id) = pattern_argument else {
                if declaration.scope_args != Some(arguments.len()) {
                    return Err(UnificationError::Deferred(UnificationDeferred::NotAPattern));
                }
                // The pin's `forallBoundedTelescope` opens the whole remaining suffix with
                // fresh locals. Substituting the actual arguments here would specialize later
                // binder domains instead of constructing a function valid for every argument.
                for _ in locals.decls() {
                    self.meter.node()?;
                }
                let mut suffix_locals = locals.clone();
                let mut application_type = function_type.clone();
                for argument in &arguments[index..] {
                    function_type = self.whnf(&function_type, &suffix_locals)?;
                    let ExprNode::ForallE {
                        binder_name,
                        binder_type,
                        body,
                        binder_info,
                    } = function_type.node()
                    else {
                        return Err(UnificationError::Deferred(UnificationDeferred::NotAPattern));
                    };
                    let fresh = self.fresh()?;
                    suffix_locals.add_param(
                        fresh.clone(),
                        binder_name.clone(),
                        binder_type.clone(),
                        *binder_info,
                    );
                    constant_suffix.push((
                        fresh.clone(),
                        binder_name.clone(),
                        binder_type.clone(),
                        *binder_info,
                    ));
                    function_type = self.substitute(body, &Expr::fvar(fresh))?;

                    // Typing hints constrain the original applied equation in `locals`, not
                    // the fresh telescope. Its result type must use the actual arguments.
                    application_type = self.whnf(&application_type, locals)?;
                    let ExprNode::ForallE { body, .. } = application_type.node() else {
                        return Err(UnificationError::Deferred(UnificationDeferred::NotAPattern));
                    };
                    application_type = self.substitute(body, argument)?;
                }
                function_type = application_type;
                break;
            };
            distinct.insert(local_id.clone());
            function_type = self.whnf(&function_type, locals)?;
            let ExprNode::ForallE {
                binder_type,
                body,
                binder_info,
                ..
            } = function_type.node()
            else {
                return Err(UnificationError::Deferred(UnificationDeferred::NotAPattern));
            };
            binders.push((local_id.clone(), binder_type.clone(), *binder_info));
            function_type = self.substitute(body, argument)?;
        }
        let mut value = self.instantiate(rhs)?;
        if !constant_suffix.is_empty() {
            // The value is constant in the fresh suffix, but a later binder's domain may
            // mention an earlier one. Close those dependencies with the same capture-avoiding
            // abstraction used for the ordinary pattern prefix.
            if value.has_loose_bvars() {
                return Err(UnificationError::LooseBoundVariable);
            }
            for (local, name, domain, style) in constant_suffix.into_iter().rev() {
                self.scan(&value)?;
                value = value
                    .abstract_fvar(&local, 0)
                    .map_err(|_| UnificationError::ExpressionScope)?;
                value = Expr::lam(name, domain, value, style);
            }
        }
        let binder_ids: Vec<FVarId> = binders.iter().map(|(local, _, _)| local.clone()).collect();
        for (local, domain, style) in binders.into_iter().rev() {
            self.scan(&value)?;
            value = value
                .abstract_fvar(&local, 0)
                .map_err(|_| UnificationError::ExpressionScope)?;
            // Mirror `mkLambdaFVarsWithLetDeps` (`Lean/Meta/ExprDefEq.lean:716`,
            // `etaReduce := true`): eta-contract `fun x => f x` to `f` when `f`
            // has no loose bound variables (e.g. `funext fun a => funext fun h => ...`
            // infers `f = g` rather than `(fun a h => f a h) = (fun a h => g a h)`).
            if let ExprNode::App { f, a } = value.node()
                && matches!(a.node(), ExprNode::BVar { idx: 0 })
                && !f.has_loose_bvars()
            {
                value = f.clone();
            } else {
                value = Expr::lam(local.0.clone(), domain, value, style);
            }
        }
        if value.has_loose_bvars() {
            return Err(UnificationError::LooseBoundVariable);
        }
        let free = self.scan(&value)?.fvars;
        if free.iter().any(|local| !declaration.lctx.contains(local)) {
            return Err(UnificationError::Deferred(
                UnificationDeferred::EscapingLocal(id.clone()),
            ));
        }
        Ok(Some(PatternCandidate {
            id: id.clone(),
            declaration,
            binders: binder_ids,
            value,
            function_type,
            arity: arguments.len(),
        }))
    }

    /// A candidate is scope-checked now and K1-checked after the whole batch.
    /// Every refusal precedes assignment mutation, allowing reverse orientation.
    fn pattern(
        &mut self,
        lhs: &Expr,
        rhs: &Expr,
        locals: &LocalContext,
        pending: &mut VecDeque<Equation>,
    ) -> Result<bool, UnificationError> {
        let Some(candidate) = self.build_pattern_candidate(lhs, rhs, locals)? else {
            return Ok(false);
        };
        self.assignment_residual_scope(
            &candidate.id,
            &candidate.value,
            &candidate.declaration.lctx,
            candidate.declaration.depth,
        )?;
        if candidate.declaration.instance_typed
            && !self.instance_assignment_allowed(&candidate, pending)?
        {
            // Infer a dictionary of the requested type, then replay the
            // original equation at its argument's transparency. A different
            // dictionary must still fail the enclosing trial or batch.
            if !self.pending.begin_request(&candidate.id, self.generation())
                || !self.synthesize_goal(&candidate.id, &candidate.declaration, pending)?
            {
                return Err(UnificationError::Deferred(
                    UnificationDeferred::UnresolvedAssignmentType(candidate.id),
                ));
            }
            pending.push_back((lhs.clone(), rhs.clone(), locals.clone()));
            return Ok(true);
        }
        let typing = self.assignment_type_equation(&candidate.function_type, rhs, locals)?;
        self.assignment_slot()?;
        let awakened = self
            .work
            .assign_mvar(
                candidate.id.clone(),
                candidate.value,
                AssignmentJustification::DirectDefEq,
            )
            .map_err(|error| match error {
                // A cyclic candidate for an applied hole is not evidence that
                // its equation is impossible: ?f x = ?f y may later reduce
                // after ?f is assigned a constant function. Keep the store's
                // occurs check, but postpone this failed approximation. A bare
                // cyclic assignment still retains its original hard error.
                MetavarError::OccursCheckFailed { .. } if candidate.arity > 0 => {
                    UnificationError::Deferred(UnificationDeferred::NotAPattern)
                }
                other => UnificationError::Metavariable(other),
            })?;
        self.awakened.extend(awakened);
        let is_pending_hole = self.pending.owns_pending(&candidate.id);
        self.assigned.push(candidate.id);
        if let Some(equation) = typing {
            self.enqueue_assignment_type_equation(equation, is_pending_hole, pending)?;
        }
        Ok(true)
    }

    /// Whether `compare` approximates `expr` first-order before the pattern rule. Outside a
    /// first-order trial only a local of the hole's own context does: the pattern rule would
    /// otherwise abstract it. Every other case the pin approximates at once waits for the
    /// batch's fixed point, where ordinary constraints have first choice, since a batch keeps
    /// no order of its own. A trial has no fixed point, so the pin's whole rule applies there.
    fn eager_first_order(
        &mut self,
        expr: &Expr,
        locals: &LocalContext,
    ) -> Result<bool, UnificationError> {
        if self.first_order_trial {
            self.first_order_at_once(expr, locals)
        } else {
            self.context_local_argument(expr)
        }
    }

    /// Whether `expr` is an assignable metavariable applied to some local already in that
    /// metavariable's own context while `quasiPatternApprox` is off. The pin's
    /// `processAssignment` (vendored `Lean/Meta/ExprDefEq.lean:1307-1318`) reaches `useFOApprox`
    /// for such an application at or before that argument, whatever precedes it, and calls it
    /// with every argument: the equation is approximated first-order at once.
    fn context_local_argument(&mut self, expr: &Expr) -> Result<bool, UnificationError> {
        if self.work.quasi_pattern_approx {
            return Ok(false);
        }
        let mut head = expr;
        let mut arguments = Vec::new();
        while let ExprNode::App { f, a } = head.node() {
            self.meter.tick()?;
            arguments.push(a);
            head = f;
        }
        let ExprNode::MVar { id } = head.node() else {
            return Ok(false);
        };
        if arguments.is_empty() || self.work.mvars.is_assigned(id) {
            return Ok(false);
        }
        let Some(declaration) = self.work.mvars.get_decl(id) else {
            return Ok(false);
        };
        if declaration.kind == MetavarKind::SyntheticOpaque
            || !self.work.mvars.assignment_permitted(id)
            || declaration.depth > self.budget.max_metavar_depth
            || declaration.delayed.is_some()
        {
            return Ok(false);
        }
        Ok(arguments.iter().any(|argument| {
            matches!(argument.node(), ExprNode::FVar { id } if declaration.lctx.contains(id))
        }))
    }

    /// The pin's first-order approximation of a postponed equation, either side flexible: at
    /// the batch's fixed point, the step the pin takes at once.
    /// Whether `lazy_delta` should postpone unfolding a definition application
    /// against an assignable non-pattern flexible application so fixed-point
    /// `first_order_postponed` can try matching the folded term first, mirroring
    /// the pin's `processAssignmentFOApprox` (`Lean/Meta/ExprDefEq.lean:1375-1389`),
    /// which only unfolds via `unfoldDefinition?` when matching the folded
    /// application fails.
    fn preserve_first_order_delta(
        &mut self,
        left: &Expr,
        right: &Expr,
        locals: &LocalContext,
    ) -> Result<bool, UnificationError> {
        if self.budget.transparency != UnificationTransparency::Default
            || (!left.has_expr_mvar() && !right.has_expr_mvar())
        {
            return Ok(false);
        }
        for (flexible, value) in [(left, right), (right, left)] {
            if flexible.has_expr_mvar()
                && matches!(value.node(), ExprNode::App { .. })
                && self.first_order_at_once(flexible, locals)?
                && self.has_delta_candidate(value)?
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Mirror Lean's `processAssignmentFOApprox` before `tryEtaStruct`
    /// (`Lean/Meta/ExprDefEq.lean`): hold back structure eta on an assignable
    /// non-pattern flexible application against a constructor application
    /// (e.g. `?f₁ ?a₁ =?= Prod.mk a₁ a₂` in `refine congr (congrArg _ ?_) ?_`)
    /// so fixed-point `first_order_postponed` can match the constructor spine
    /// before eta turns it into stuck field projections `(?f₁ ?a₁).1 =?= a₁`.
    fn preserve_first_order_record_eta(
        &mut self,
        left: &Expr,
        right: &Expr,
        locals: &LocalContext,
    ) -> Result<bool, UnificationError> {
        if !left.has_expr_mvar() && !right.has_expr_mvar() {
            return Ok(false);
        }
        for (flexible, value) in [(left, right), (right, left)] {
            if flexible.has_expr_mvar()
                && matches!(value.node(), ExprNode::App { .. })
                && self.first_order_at_once(flexible, locals)?
            {
                let mut head = value;
                while let ExprNode::App { f, .. } | ExprNode::MData { expr: f, .. } = head.node() {
                    self.meter.node()?;
                    head = f;
                }
                if matches!(head.node(), ExprNode::Const { name, .. }
                    if matches!(self.work.env.find(name), Some(ConstantInfo::Ctor(_))))
                {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    fn first_order_postponed(
        &mut self,
        (left, right, locals): &Equation,
        pending: &mut VecDeque<Equation>,
    ) -> Result<bool, UnificationError> {
        let left = self.instantiate(left)?;
        let right = self.instantiate(right)?;
        if self.first_order_sides(&left, &right, locals, pending)? {
            return Ok(true);
        }
        // After `whnfCore` the pin's `isDefEq` reaches `processAssignment` again, before any
        // outer definition is unfolded.
        let reduced_left = self.whnf_with_lazy_outer_delta(&left, locals, true)?;
        let reduced_right = self.whnf_with_lazy_outer_delta(&right, locals, true)?;
        if same_terms(&left, &reduced_left, &mut self.meter)?
            && same_terms(&right, &reduced_right, &mut self.meter)?
        {
            return Ok(false);
        }
        self.first_order_sides(&reduced_left, &reduced_right, locals, pending)
    }

    fn first_order_sides(
        &mut self,
        left: &Expr,
        right: &Expr,
        locals: &LocalContext,
        pending: &mut VecDeque<Equation>,
    ) -> Result<bool, UnificationError> {
        for (flexible, value) in [(left, right), (right, left)] {
            if self.first_order_at_once(flexible, locals)?
                && self.first_order_approximation(flexible, value, locals, pending)?
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether the pin's `processAssignment` (vendored `Lean/Meta/ExprDefEq.lean:1301-1325`)
    /// reaches `useFOApprox` for `expr`, an assignable metavariable applied to arguments,
    /// before it has read them all; it then approximates first-order at once, with every
    /// argument. Elaboration runs with `foApprox` on (`setElabConfig`,
    /// `Lean/Elab/Config.lean:61`). The arguments are read in order, each instantiated when
    /// its head holds a metavariable and zeta-expanded while it is a `let` local
    /// (`simpAssignmentArg`), and the first one that is not a local, repeats an earlier one,
    /// or is already in the metavariable's own context while `quasiPatternApprox` is off
    /// stops the reading. So `?f ?β =?= m α` assigns `?f := m` and `?β := α`, and
    /// `?m σ =?= StateT σ Id σ` assigns `?m := StateT σ Id`.
    fn first_order_at_once(
        &mut self,
        expr: &Expr,
        locals: &LocalContext,
    ) -> Result<bool, UnificationError> {
        let mut head = expr;
        let mut arguments = Vec::new();
        while let ExprNode::App { f, a } = head.node() {
            self.meter.tick()?;
            arguments.push(a.clone());
            head = f;
        }
        let ExprNode::MVar { id } = head.node() else {
            return Ok(false);
        };
        if arguments.is_empty() || self.work.mvars.is_assigned(id) {
            return Ok(false);
        }
        let Some(declaration) = self.work.mvars.get_decl(id) else {
            return Ok(false);
        };
        if declaration.kind == MetavarKind::SyntheticOpaque
            || !self.work.mvars.assignment_permitted(id)
            || declaration.depth > self.budget.max_metavar_depth
            || declaration.delayed.is_some()
        {
            return Ok(false);
        }
        arguments.reverse();
        let mut read = HashSet::new();
        for mut argument in arguments {
            let mut argument_head = &argument;
            while let ExprNode::App { f, .. } = argument_head.node() {
                self.meter.tick()?;
                argument_head = f;
            }
            if argument_head.has_expr_mvar() {
                argument = self.instantiate(&argument)?;
            }
            loop {
                self.meter.tick()?;
                match argument.node() {
                    ExprNode::MData { expr, .. } => argument = expr.clone(),
                    ExprNode::FVar { id } => match locals.find(id).and_then(|d| d.value.clone()) {
                        Some(value) => argument = value,
                        None => break,
                    },
                    _ => break,
                }
            }
            let ExprNode::FVar { id: local } = argument.node() else {
                return Ok(true);
            };
            let own_context = !self.work.quasi_pattern_approx
                && self
                    .work
                    .mvars
                    .get_decl(id)
                    .is_some_and(|declaration| declaration.lctx.contains(local));
            if !read.insert(local.clone()) || own_context {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// `e`, or the function `e` applies, is an unassigned metavariable.
    fn flexible_head(&mut self, expr: &Expr) -> Result<bool, UnificationError> {
        let mut head = expr;
        while let ExprNode::App { f, .. } = head.node() {
            self.meter.tick()?;
            head = f;
        }
        Ok(matches!(
            head.node(),
            ExprNode::MVar { id } if !self.work.mvars.is_assigned(id)
        ))
    }

    /// Mirror `isDefEqQuickOther`'s assigned-head instantiation
    /// (`Lean/Meta/ExprDefEq.lean:2044-2049`): when the head of `expr` (or its
    /// application spine) is an already-assigned metavariable, instantiate it
    /// before `quick` so aliased holes (e.g. an instance parameter bound to an
    /// `outParam` hole) assign without reducing the other side first.
    fn follow_assigned_head(&mut self, expr: &Expr) -> Result<Option<Expr>, UnificationError> {
        if !expr.has_expr_mvar() {
            return Ok(None);
        }
        let mut head = expr;
        while let ExprNode::App { f, .. } = head.node() {
            self.meter.tick()?;
            head = f;
        }
        if matches!(head.node(), ExprNode::MVar { id } if self.work.mvars.is_assigned(id)) {
            Ok(Some(self.instantiate(expr)?))
        } else {
            Ok(None)
        }
    }

    /// An unresolved function application must not fall through to rigid
    /// congruence after both pattern orientations fail. Its eventual function
    /// may discard arguments, so ?f a = ?g b does not require a = b.
    fn is_flexible_application(&mut self, expr: &Expr) -> Result<bool, UnificationError> {
        let ExprNode::App { .. } = expr.node() else {
            return Ok(false);
        };
        let mut head = expr;
        while let ExprNode::App { f, .. } = head.node() {
            self.meter.tick()?;
            head = f;
        }
        Ok(matches!(
            head.node(),
            ExprNode::MVar { id } if !self.work.mvars.is_assigned(id)
        ))
    }

    /// The constant heading `expr`'s spine when it cannot unfold at the current
    /// transparency (inductive, constructor, recursor, axiom, opaque, quotient,
    /// theorem, or a safe/unsafe definition blocked by the current transparency).
    /// Two applications headed by distinct such constants can never become equal
    /// via argument decomposition (`isDefEqApp`), while deferring preserves them
    /// intact if a later assignment enables reduction (iota or a class projection).
    /// Constant or non-let local head of an application that cannot unfold any
    /// further at line 2917 (strictly after `whnf_for_comparison` and
    /// `lazy_delta` have already declined to unfold either side — covering
    /// inductives, constructors, recursors, axioms, opaques, quotients,
    /// theorems, transparency-blocked definitions, and definitions held folded
    /// by `smartUnfolding` / stuck-matcher / pending-mvar guards).
    /// Two applications headed by distinct such heads can never become equal
    /// via argument decomposition (`isDefEqApp`), while deferring preserves
    /// them intact if a later assignment enables reduction (iota, matcher, or
    /// class projection).
    fn rigid_app_head(
        &mut self,
        expr: &Expr,
        locals: &LocalContext,
    ) -> Result<Option<Result<Name, FVarId>>, UnificationError> {
        let mut head = expr;
        let mut arity = 0usize;
        while let ExprNode::App { f, .. } | ExprNode::MData { expr: f, .. } = head.node() {
            self.meter.tick()?;
            if matches!(head.node(), ExprNode::App { .. }) {
                arity += 1;
            }
            head = f;
        }
        match head.node() {
            ExprNode::Const { name, .. } => {
                let rigid = match self.work.env.find(name) {
                    Some(
                        ConstantInfo::Induct(_)
                        | ConstantInfo::Ctor(_)
                        | ConstantInfo::Rec(_)
                        | ConstantInfo::Axiom(_)
                        | ConstantInfo::Opaque(_)
                        | ConstantInfo::Quot(_)
                        | ConstantInfo::Thm(_),
                    ) => true,
                    Some(ConstantInfo::Defn(definition)) => {
                        // Mirror `preserve_pending_application`: an overapplied class
                        // projection (e.g. `FunctionAt.run ?key ?dict arg`) returns a
                        // function that may reduce once its dictionary is synthesized,
                        // so extra field arguments still need congruence to determine
                        // pending instance inputs before deferral.
                        let overapplied_class_proj = if self.budget.proj
                            && arity >= 2
                            && self.pending.has_owner()
                            && expr.has_expr_mvar()
                        {
                            if let Some(proj) = crate::records::projection::class_projection(
                                &self.work.env,
                                definition,
                                || self.meter.node(),
                            )? {
                                proj.parameters
                                    .checked_add(1)
                                    .is_some_and(|boundary| arity > boundary)
                                    && self
                                        .projection_registry
                                        .read(&self.work.env)
                                        .map_err(UnificationError::InstanceRegistry)?
                                        .is_class(&proj.structure)
                            } else if let Some(aux) =
                                crate::records::projection::aux_parent_projection(
                                    &self.work.env,
                                    definition,
                                    || self.meter.node(),
                                )?
                            {
                                let registry = self
                                    .projection_registry
                                    .read(&self.work.env)
                                    .map_err(UnificationError::InstanceRegistry)?;
                                aux.parameters
                                    .checked_add(1)
                                    .is_some_and(|boundary| arity > boundary)
                                    && registry.is_class(&aux.structure)
                                    && registry.is_class(&aux.parent)
                            } else {
                                false
                            }
                        } else {
                            false
                        };
                        !overapplied_class_proj
                    }
                    None => false,
                };
                Ok(rigid.then(|| Ok(name.clone())))
            }
            ExprNode::FVar { id } => {
                let rigid = locals.find(id).is_none_or(|local| local.value.is_none());
                Ok(rigid.then(|| Err(id.clone())))
            }
            _ => Ok(None),
        }
    }

    /// Whether `level` contains an unassigned, assignable universe metavariable
    /// (the pin's `hasAssignableLevelMVar` in `Lean/Meta/LevelDefEq.lean:167`).
    fn has_assignable_level_mvar(&mut self, level: &Level) -> Result<bool, UnificationError> {
        if self.budget.max_assignments == 0 || !level.has_mvar() {
            return Ok(false);
        }
        let mut stack = vec![level];
        let mut seen = FastSet::default();
        while let Some(current) = stack.pop() {
            if !seen.insert(std::ptr::from_ref(current)) {
                continue;
            }
            self.meter.node()?;
            match current.view() {
                LevelView::MVar(id) => {
                    if let Some(assigned) = self.work.universes.get_assignment(id) {
                        if assigned.has_mvar() {
                            stack.push(assigned);
                        }
                    } else if self.work.universes.assignment_permitted(id) {
                        return Ok(true);
                    }
                }
                LevelView::Succ(inner) => {
                    if inner.has_mvar() {
                        stack.push(inner);
                    }
                }
                LevelView::Max(a, b) | LevelView::IMax(a, b) => {
                    if b.has_mvar() {
                        stack.push(b);
                    }
                    if a.has_mvar() {
                        stack.push(a);
                    }
                }
                LevelView::Zero | LevelView::Param(_) => {}
            }
        }
        Ok(false)
    }

    fn levels(&mut self, left: &Level, right: &Level) -> Result<(), UnificationError> {
        let mut pending = vec![(left.clone(), right.clone())];
        while let Some((left, right)) = pending.pop() {
            self.meter.tick()?;
            let remaining = self
                .budget
                .max_visited_nodes
                .saturating_sub(self.meter.nodes);
            let left = self
                .work
                .universes
                .instantiate_with_limit(&left, remaining)
                .map_err(UnificationError::Universe)?;
            let right = self
                .work
                .universes
                .instantiate_with_limit(&right, remaining)
                .map_err(UnificationError::Universe)?;
            // Solver normal forms prove conversion, but order a maximum's operands by
            // hash. A hole takes the instantiated operand's `Level.normalize`, as
            // `isLevelDefEqAux` assigns it (vendored `Lean/Meta/LevelDefEq.lean:155-161`).
            // `simplify_level` has already metered a walk of each operand.
            let (instantiated_left, instantiated_right) = (left, right);
            let left = simplify_level(&instantiated_left, &mut self.meter)?;
            let right = simplify_level(&instantiated_right, &mut self.meter)?;
            let original_left = instantiated_left.normalize();
            let original_right = instantiated_right.normalize();
            self.scan(&Expr::sort(left.clone()))?;
            self.scan(&Expr::sort(right.clone()))?;
            if same_levels(&left, &right, &mut self.meter)? {
                continue;
            }
            match (left.view(), right.view()) {
                (LevelView::MVar(_), _) | (_, LevelView::MVar(_)) => {
                    // If one side belongs to an enclosing scope, the other
                    // side may still be a fresh hole that can point to it.
                    let (id, normalized, original_target, original_value) =
                        match (left.view(), right.view()) {
                            (LevelView::MVar(id), _)
                                if self.work.universes.assignment_permitted(id) =>
                            {
                                (id, &right, &original_left, &original_right)
                            }
                            (_, LevelView::MVar(id))
                                if self.work.universes.assignment_permitted(id) =>
                            {
                                (id, &left, &original_right, &original_left)
                            }
                            (LevelView::MVar(id), _) | (_, LevelView::MVar(id)) => {
                                return Err(UnificationError::Deferred(
                                    UnificationDeferred::ReadOnlyUniverse(id.clone()),
                                ));
                            }
                            _ => unreachable!("a universe metavariable was matched"),
                        };
                    let mut value = if matches!(original_target.view(), LevelView::MVar(found) if found == id)
                    {
                        original_value
                    } else {
                        normalized
                    };
                    loop {
                        let mut todo = vec![value];
                        let mut visited = HashSet::new();
                        let mut cyclic = false;
                        while let Some(level) = todo.pop() {
                            if !visited.insert(std::ptr::from_ref(level)) {
                                continue;
                            }
                            self.meter.node()?;
                            match level.view() {
                                LevelView::MVar(found) if found == id => {
                                    cyclic = true;
                                    break;
                                }
                                LevelView::Succ(inner) => todo.push(inner),
                                LevelView::Max(a, b) | LevelView::IMax(a, b) => {
                                    todo.push(b);
                                    todo.push(a);
                                }
                                _ => {}
                            }
                        }
                        if !cyclic {
                            break;
                        }
                        // Normalization can erase a syntactic self occurrence,
                        // for example ?u = imax ?u 0. Keep that forced solution
                        // without ever storing a cyclic raw assignment.
                        if std::ptr::eq(value, normalized) {
                            if self.budget.solve_self_max
                                && matches!(normalized.view(), LevelView::Max(_, _))
                                && !level_strict_occurs_max(id, normalized, &mut self.meter)?
                            {
                                let fresh = self.fresh_level_mvar()?;
                                let replacement = level_mk_max_args_diff(
                                    id,
                                    normalized,
                                    Level::mvar(fresh),
                                    &mut self.meter,
                                )?;
                                self.assignment_slot()?;
                                self.work
                                    .universes
                                    .assign_scoped(id.clone(), replacement)
                                    .map_err(|id| {
                                        UnificationError::Deferred(
                                            UnificationDeferred::ReadOnlyUniverse(id),
                                        )
                                    })?;
                                self.assigned_levels.push(id.clone());
                                break;
                            }
                            return Err(UnificationError::Deferred(
                                UnificationDeferred::CyclicUniverse(id.clone()),
                            ));
                        }
                        value = normalized;
                    }
                    if !self.work.universes.is_assigned(id) {
                        self.assignment_slot()?;
                        self.work
                            .universes
                            .assign_scoped(id.clone(), value.clone())
                            .map_err(|id| {
                                UnificationError::Deferred(UnificationDeferred::ReadOnlyUniverse(
                                    id,
                                ))
                            })?;
                        self.assigned_levels.push(id.clone());
                    }
                }
                (LevelView::Succ(a), LevelView::Succ(b)) => pending.push((a.clone(), b.clone())),
                (LevelView::Succ(a), LevelView::Max(_, _)) => {
                    if let Some(dec) = level_dec(&right, &mut self.meter)? {
                        pending.push((a.clone(), dec));
                    } else {
                        return Err(UnificationError::Deferred(
                            UnificationDeferred::UnsupportedEquation,
                        ));
                    }
                }
                (LevelView::Max(_, _), LevelView::Succ(b)) => {
                    if let Some(dec) = level_dec(&left, &mut self.meter)? {
                        pending.push((dec, b.clone()));
                    } else {
                        return Err(UnificationError::Deferred(
                            UnificationDeferred::UnsupportedEquation,
                        ));
                    }
                }
                // Zero has forced preimages even though Max/IMax are not
                // injective. max a b = 0 requires both operands to be zero;
                // imax a b = 0 requires only b = 0. Its domain a is arbitrary.
                // Use the ordinary metered worklist and assignment gate, so
                // partial propagation still rolls back on any later refusal.
                (LevelView::Max(a, b), LevelView::Zero)
                | (LevelView::Zero, LevelView::Max(a, b)) => {
                    pending.push((b.clone(), Level::zero()));
                    pending.push((a.clone(), Level::zero()));
                }
                (LevelView::IMax(_, guard), LevelView::Zero)
                | (LevelView::Zero, LevelView::IMax(_, guard)) => {
                    pending.push((guard.clone(), Level::zero()));
                }
                // Max and IMax are not injective constructors. In particular,
                // normalization may sort unknown atoms differently from their
                // eventual values. Pairing those positions guesses assignments
                // and can make a later, perfectly valid typing equation fail.
                // Leave the equation suspended until other constraints determine
                // its holes; the worklist retries it after assignment progress.
                _ => {
                    return Err(UnificationError::Deferred(
                        UnificationDeferred::UnsupportedEquation,
                    ));
                }
            }
        }
        Ok(())
    }

    /// Fixed-point universe approximations matching `tryApproxSelfMax` and
    /// `tryApproxMaxMax` (`Lean/Meta/LevelDefEq.lean:50-85`, `Basic.lean:2634-2637`).
    /// Runs only after all exact unification rules reach a fixed point with no
    /// progress, committing at most one approximation before replaying `postponed`.
    fn try_approx_postponed_levels(
        &mut self,
        postponed: &VecDeque<Equation>,
    ) -> Result<bool, UnificationError> {
        let mut level_pairs: Vec<(Level, Level)> = Vec::new();
        for (left, right, _) in postponed {
            self.meter.tick()?;
            let left = self.instantiate(left)?;
            let right = self.instantiate(right)?;
            match (left.node(), right.node()) {
                (ExprNode::Sort { level: a }, ExprNode::Sort { level: b }) => {
                    level_pairs.push((a.clone(), b.clone()));
                }
                (
                    ExprNode::Const {
                        name: a,
                        levels: ua,
                    },
                    ExprNode::Const {
                        name: b,
                        levels: ub,
                    },
                ) if a == b && ua.len() == ub.len() => {
                    for (l, r) in ua.iter().zip(ub) {
                        level_pairs.push((l.clone(), r.clone()));
                    }
                }
                _ => {}
            }
        }
        for (raw_a, raw_b) in level_pairs {
            self.meter.tick()?;
            let remaining = self
                .budget
                .max_visited_nodes
                .saturating_sub(self.meter.nodes);
            let a = self
                .work
                .universes
                .instantiate_with_limit(&raw_a, remaining)
                .map_err(UnificationError::Universe)?;
            let b = self
                .work
                .universes
                .instantiate_with_limit(&raw_b, remaining)
                .map_err(UnificationError::Universe)?;
            let mut a = simplify_level(&a, &mut self.meter)?;
            let mut b = simplify_level(&b, &mut self.meter)?;
            loop {
                self.meter.tick()?;
                if let (Some(da), Some(db)) = (
                    level_dec(&a, &mut self.meter)?,
                    level_dec(&b, &mut self.meter)?,
                ) {
                    a = simplify_level(&da, &mut self.meter)?;
                    b = simplify_level(&db, &mut self.meter)?;
                } else {
                    break;
                }
            }
            if same_levels(&a, &b, &mut self.meter)? {
                continue;
            }
            for (lhs, rhs) in [(&a, &b), (&b, &a)] {
                if let LevelView::Max(m1, m2) = rhs.view() {
                    // `tryApproxSelfMax`: `u =?= max u ?m` -> `?m := u`.
                    for (other, cand) in [(m1, m2), (m2, m1)] {
                        if let LevelView::MVar(id) = cand.view()
                            && self.work.universes.assignment_permitted(id)
                            && same_levels(other, lhs, &mut self.meter)?
                            && !level_contains_mvar(lhs, id, &mut self.meter)?
                        {
                            self.assignment_slot()?;
                            self.work
                                .universes
                                .assign_scoped(id.clone(), lhs.clone())
                                .map_err(|id| {
                                    UnificationError::Deferred(
                                        UnificationDeferred::ReadOnlyUniverse(id),
                                    )
                                })?;
                            self.assigned_levels.push(id.clone());
                            return Ok(true);
                        }
                    }
                    // `tryApproxMaxMax`: `max u₁ u₂ =?= max u₁ ?w` -> `?w := u₂`.
                    if let LevelView::Max(u1, u2) = lhs.view() {
                        for (other, cand) in [(m1, m2), (m2, m1)] {
                            if let LevelView::MVar(id) = cand.view()
                                && self.work.universes.assignment_permitted(id)
                            {
                                let chosen = if same_levels(other, u1, &mut self.meter)?
                                    && !level_contains_mvar(u2, id, &mut self.meter)?
                                {
                                    Some(u2)
                                } else if same_levels(other, u2, &mut self.meter)?
                                    && !level_contains_mvar(u1, id, &mut self.meter)?
                                {
                                    Some(u1)
                                } else {
                                    None
                                };
                                if let Some(chosen) = chosen {
                                    self.assignment_slot()?;
                                    self.work
                                        .universes
                                        .assign_scoped(id.clone(), chosen.clone())
                                        .map_err(|id| {
                                            UnificationError::Deferred(
                                                UnificationDeferred::ReadOnlyUniverse(id),
                                            )
                                        })?;
                                    self.assigned_levels.push(id.clone());
                                    return Ok(true);
                                }
                            }
                        }
                    }
                }
            }
        }
        Ok(false)
    }

    /// One constructor layer of the canonical admitted Nat family. A literal
    /// stays compact, and solving `succ ?n = 2^128` creates one predecessor,
    /// not an enormous unary term. No delta transparency is added here.
    fn literal_constructor_equation(
        &mut self,
        literal: &Expr,
        constructor: &Expr,
    ) -> Result<Option<LiteralStep>, UnificationError> {
        let ExprNode::Lit {
            literal: Literal::Nat(value),
        } = literal.node()
        else {
            return Ok(None);
        };
        let (head, argument) = match constructor.node() {
            ExprNode::App { f, a } => (f, Some(a)),
            _ => (constructor, None),
        };
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(None);
        };
        if !levels.is_empty() {
            return Ok(None);
        }
        let index = if name == &Name::from_components(["Nat", "zero"])
            && argument.is_none()
            && value.limbs_le().is_empty()
        {
            0
        } else if name == &Name::from_components(["Nat", "succ"])
            && argument.is_some()
            && !value.limbs_le().is_empty()
        {
            1
        } else {
            return Ok(None);
        };
        self.meter.tick()?;
        let Declaration::Inductive(seed) = crate::seed::nat_inductive_seed_declaration() else {
            unreachable!("the canonical Nat seed is inductive");
        };
        if self.work.env.find(&seed.types[0].base.name)
            != Some(&ConstantInfo::Induct(seed.types[0].clone()))
            || self.work.env.find(&seed.ctors[index].base.name)
                != Some(&ConstantInfo::Ctor(seed.ctors[index].clone()))
        {
            return Ok(None);
        }
        let Some(argument) = argument else {
            return Ok(Some(LiteralStep::Equal));
        };
        for _ in value.limbs_le() {
            self.meter.node()?;
        }
        let previous = fln_bignum::nat::BigNatView::from_limbs_le(value.limbs_le())
            .sub(fln_bignum::nat::BigNatView::from_limbs_le(&[1]));
        let previous = Expr::lit(Literal::Nat(fln_bignum::interop::literal_from_bignat(
            &previous,
        )));
        Ok(Some(LiteralStep::Compare(previous, argument.clone())))
    }

    /// The pin's `isDefEqOffset` under `offsetCnstrs`, before delta: `true` when it decided
    /// the equation or queued the equation with its common offset cancelled.
    fn class_offset_step(
        &mut self,
        left: &Expr,
        right: &Expr,
        locals: &LocalContext,
        pending: &mut VecDeque<Equation>,
    ) -> Result<bool, UnificationError> {
        match self.class_offset_equation(left, right, locals)? {
            reduce::ClassOffset::Undecided => Ok(false),
            reduce::ClassOffset::Equal => Ok(true),
            reduce::ClassOffset::Refuted => Err(UnificationError::NatOffsetMismatch),
            reduce::ClassOffset::Equation(left, right) => {
                pending.push_front((left, right, locals.clone()));
                Ok(true)
            }
        }
    }

    /// [`same_terms`], reading through this batch's assignments when either side has a
    /// hole. A side whose holes are assigned but not yet instantiated is otherwise never the
    /// same as its instantiated twin, and each comparison below would walk the whole pair
    /// again before decomposing it: a stuck `List.rec` reached through `Array.size` with a
    /// universe hole on each side spent the 100,000-step limit on equal motives and minor
    /// premises before it reached the major premises that differ.
    fn same_up_to_assignment(
        &mut self,
        left: &Expr,
        right: &Expr,
    ) -> Result<bool, UnificationError> {
        let holes = left.has_expr_mvar()
            || right.has_expr_mvar()
            || left.has_level_mvar()
            || right.has_level_mvar();
        let assigned = holes.then_some(Assigned {
            mvars: &self.work.mvars,
            universes: &self.work.universes,
        });
        same_terms_with(left, right, assigned.as_ref(), true, &mut self.meter)
    }

    fn head_is_defn(&self, expr: &Expr) -> bool {
        let mut head = expr;
        while let ExprNode::App { f, .. } | ExprNode::MData { expr: f, .. } = head.node() {
            head = f;
        }
        matches!(
            head.node(),
            ExprNode::Const { name, .. } if matches!(self.work.env.find(name), Some(ConstantInfo::Defn(_)))
        )
    }

    fn compare(
        &mut self,
        equation: &Equation,
        pending: &mut VecDeque<Equation>,
    ) -> Result<(), UnificationError> {
        let (left, right, locals) = equation;
        self.meter.tick()?;
        if self.same_up_to_assignment(left, right)? {
            return Ok(());
        }
        if self.is_ground_refused(left, right, locals)? {
            return Err(UnificationError::Deferred(
                UnificationDeferred::UnsupportedEquation,
            ));
        }
        let instantiated_left = self.follow_assigned_head(left)?;
        let instantiated_right = self.follow_assigned_head(right)?;
        let left = instantiated_left.as_ref().unwrap_or(left);
        let right = instantiated_right.as_ref().unwrap_or(right);
        if (instantiated_left.is_some() || instantiated_right.is_some())
            && self.same_up_to_assignment(left, right)?
        {
            return Ok(());
        }
        // The pin's `isDefEqQuickOther` (vendored Meta/ExprDefEq.lean) assigns a
        // metavariable-headed side the other side as it stands, before either is
        // reduced, so it never unfolds a definition in order to assign. Reducing
        // first assigned `?p := Nat.lt n 5` where the pin assigns `?p := n < 5`; at
        // `instances` transparency an instance subgoal then carries the unfolded
        // form, which no stored instance path matches (bead fln-eeew). For an
        // applied hole, a constant-headed side is assigned here, where reducing first
        // would unfold a definition, and a local-headed one, where reducing first
        // zeta-delta-expands a `let` variable: `CoeT Bool b (Option Bool)` assigned
        // the instance's `a` the value of `let b := getElem bs n`, unfolded through
        // both instances, so `expandCoe` gave `some (bs.getInternal n sorry)` with a
        // spurious `sorry` warning where the pin gives `some b` (upstream
        // tests/elab/forOutParamIssue.lean). So is a `let`/`have`, which reducing would
        // zeta-reduce (`apply` assigned `?x := instHAdd.1 0 1` where the pin assigns
        // `have x := 0; x + 1`, elab/consumePPHint). Only a closed `have` is taken so: the
        // pin assigns any `let`, but this engine's instance search reads a `let`-headed
        // argument as a star key and then zeta-reduces it while unifying, so an assigned
        // dependent `let` type found `OfNat` instances the pin's discrimination tree never
        // offers (source_record_literals' `nested 8`), and one still holding a hole (a
        // `let rec` in a type) left the goal stuck. Other applied-hole shapes keep
        // the reducing path below. A bare hole also keeps an in-scope beta redex,
        // before reduction can change its assignment. A refusal mutates nothing.
        let left_flex = self.flexible_head(left)?;
        let right_flex = self.flexible_head(right)?;
        let constant_headed = |expr: &Expr| {
            let mut head = expr;
            while let ExprNode::App { f, .. } | ExprNode::MData { expr: f, .. } = head.node() {
                head = f;
            }
            match head.node() {
                ExprNode::Const { .. } | ExprNode::FVar { .. } => true,
                ExprNode::LetE { non_dep, .. } => *non_dep && !expr.has_expr_mvar(),
                _ => false,
            }
        };
        // `isDefEqQuickMVarMVar` prefers the bare right hole over an applied
        // left hole; otherwise it tries the left first. Preserve that choice
        // before WHNF can turn an application into a different bare hole.
        let left_bare = matches!(left.node(), ExprNode::MVar { .. });
        let right_bare = matches!(right.node(), ExprNode::MVar { .. });
        let quick = match (left_flex, right_flex) {
            (true, true) if right_bare && !left_bare => [Some((right, left)), Some((left, right))],
            (true, true) => [Some((left, right)), Some((right, left))],
            (true, false) if left_bare || constant_headed(right) => [Some((left, right)), None],
            (false, true) if right_bare || constant_headed(left) => [Some((right, left)), None],
            _ => [None, None],
        };
        let mut tried_fo_lr = false;
        let mut tried_fo_rl = false;
        for (flex, rigid) in quick.into_iter().flatten() {
            // `isDefEqQuickOther` reaches `processAssignment` before either side is reduced;
            // a local of the hole's own context sends it to `useFOApprox` there, so
            // `?m σ =?= StateT δ (StateT σ Id) σ` assigns `?m := StateT δ (StateT σ Id)`
            // before `StateT` can unfold.
            if self.eager_first_order(flex, locals)? {
                if std::ptr::eq(flex, left) {
                    tried_fo_lr = true;
                } else {
                    tried_fo_rl = true;
                }
                if self.first_order_approximation(flex, rigid, locals, pending)? {
                    return Ok(());
                }
            }
            match self.pattern(flex, rigid, locals, pending) {
                Ok(true) => return Ok(()),
                Ok(false)
                | Err(UnificationError::Deferred(_))
                | Err(UnificationError::Metavariable(MetavarError::OccursCheckFailed { .. })) => {}
                Err(error) => return Err(error),
            }
        }
        if self.budget.offset_constraints && self.class_offset_step(left, right, locals, pending)? {
            return Ok(());
        }
        let orig_left = left;
        let orig_right = right;
        let orig_left_id = left.allocation_identity();
        let orig_right_id = right.allocation_identity();
        let pre_whnf_gen = self.generation();
        let mut compared_left_id = orig_left_id;
        let mut compared_right_id = orig_right_id;
        let mut compared_gen = pre_whnf_gen;
        let (left, right) = if self.budget.transparency == UnificationTransparency::Abbreviations
            && (left.has_expr_mvar() || right.has_expr_mvar())
        {
            // Mirror the pin's `whnfCore` -> `isDefEqDelta`'s `tryHeuristic` for
            // `Abbreviations` transparency when metavariables are present: try
            // shared-head argument congruence before unfolding a reducible head
            // such as `MonadControlT.stM` (whose arguments carry `m =?= ?m`,
            // unblocking `[MonadControlT ?m (ExceptT ε m)]`).
            let lazy_left = self.whnf_with_lazy_outer_delta(left, locals, true)?;
            let lazy_right = self.whnf_with_lazy_outer_delta(right, locals, true)?;
            let lazy_left_id = lazy_left.allocation_identity();
            let lazy_right_id = lazy_right.allocation_identity();
            if (lazy_left_id != compared_left_id
                || lazy_right_id != compared_right_id
                || self.generation() != compared_gen)
                && self.same_up_to_assignment(&lazy_left, &lazy_right)?
            {
                return Ok(());
            }
            compared_left_id = lazy_left_id;
            compared_right_id = lazy_right_id;
            compared_gen = self.generation();
            if self.try_shared_head_congruence(&lazy_left, &lazy_right, locals, pending)? {
                return Ok(());
            }
            if let Some((left, right)) =
                self.unfold_non_projection_step(&lazy_left, &lazy_right, locals)?
            {
                pending.push_front((left, right, locals.clone()));
                return Ok(());
            }
            // Only reducible definitions can change between `lazy_outer_delta = true`
            // and `whnf_for_comparison` at `Abbreviations` transparency; reuse
            // `lazy_left`/`lazy_right` directly for inductives, constructors,
            // lambdas, foralls, locals, and non-definitions.
            let left = if self.head_is_defn(&lazy_left) {
                self.whnf_for_comparison(&lazy_left, locals)?
            } else {
                lazy_left
            };
            let right = if self.head_is_defn(&lazy_right) {
                self.whnf_for_comparison(&lazy_right, locals)?
            } else {
                lazy_right
            };
            (left, right)
        } else if self.budget.transparency.projects_instances() {
            // At instances and implicit transparency the pin's `isExprDefEqExpensive` reduces
            // both sides with `whnfCore` alone. A shared head's arguments are then
            // compared before it is unfolded (`isDefEqDelta`'s `tryHeuristic`, or
            // `isDefEqApp` when the head cannot unfold), and a class projection of
            // an instance unfolds only after both (`isDefEqProjInst`). Unfolding
            // first turned `m + n + 1 =?= ?a + ?b + ?c` into `Nat.succ (m + n) =?=
            // Nat.add (?a + ?b) ?c`, which `rw` reported as no occurrence, and
            // assigned `?c` an unfolded `k + x` that `rfl` could not close; on
            // ground non-trivial instances (`ExceptT.instMonad`), unfolding first
            // blew up the full `Monad`/`Applicative`/`Functor` diamond before
            // comparing the instance's own arguments and universe levels.
            let lazy_left = self.whnf_with_lazy_outer_delta(left, locals, true)?;
            let lazy_right = self.whnf_with_lazy_outer_delta(right, locals, true)?;
            let lazy_left_id = lazy_left.allocation_identity();
            let lazy_right_id = lazy_right.allocation_identity();
            if (lazy_left_id != compared_left_id
                || lazy_right_id != compared_right_id
                || self.generation() != compared_gen)
                && self.same_up_to_assignment(&lazy_left, &lazy_right)?
            {
                return Ok(());
            }
            compared_left_id = lazy_left_id;
            compared_right_id = lazy_right_id;
            compared_gen = self.generation();
            if self.try_shared_head_congruence(&lazy_left, &lazy_right, locals, pending)? {
                return Ok(());
            }
            // Mirror `unfoldNonProjFnDefEq`'s `packedInstanceOf?` before eager
            // WHNF destroys intermediate class projections (e.g.
            // `@Monad.toApplicative Option ?inst =?= @Alternative.toApplicative Option instAlternativeOption`).
            fn head_const(expr: &Expr) -> Option<&Name> {
                let mut cursor = expr;
                loop {
                    match cursor.node() {
                        ExprNode::App { f, .. } | ExprNode::MData { expr: f, .. } => cursor = f,
                        ExprNode::Const { name, .. } => return Some(name),
                        _ => return None,
                    }
                }
            }
            if let (Some(left_name), Some(right_name)) =
                (head_const(&lazy_left), head_const(&lazy_right))
                && left_name != right_name
            {
                if let Some(unpacked_left) =
                    self.packed_instance_of(&lazy_left, right_name, locals)?
                    && (self.same_up_to_assignment(&unpacked_left, &lazy_right)?
                        || self.try_shared_head_congruence(
                            &unpacked_left,
                            &lazy_right,
                            locals,
                            pending,
                        )?)
                {
                    return Ok(());
                }
                if let Some(unpacked_right) =
                    self.packed_instance_of(&lazy_right, left_name, locals)?
                    && (self.same_up_to_assignment(&lazy_left, &unpacked_right)?
                        || self.try_shared_head_congruence(
                            &lazy_left,
                            &unpacked_right,
                            locals,
                            pending,
                        )?)
                {
                    return Ok(());
                }
            }
            // Keep a record receiver available for the next congruence trial.
            // Eagerly reducing both sides of p.x = id (Foo.mk x h).x loses
            // the constructor that determines p, including its proof fields.
            if let Some((left, right)) =
                self.unfold_non_projection_step(&lazy_left, &lazy_right, locals)?
            {
                pending.push_front((left, right, locals.clone()));
                return Ok(());
            }
            let left = if self.head_is_defn(&lazy_left) {
                self.whnf_for_comparison(&lazy_left, locals)?
            } else {
                lazy_left
            };
            let right = if self.head_is_defn(&lazy_right) {
                self.whnf_for_comparison(&lazy_right, locals)?
            } else {
                lazy_right
            };
            (left, right)
        } else {
            if self.refuses_higher_order_out_proof(left, right, locals)? {
                return Err(UnificationError::Deferred(
                    UnificationDeferred::UnsupportedEquation,
                ));
            }
            (
                self.whnf_for_comparison(left, locals)?,
                self.whnf_for_comparison(right, locals)?,
            )
        };
        let post_left_id = left.allocation_identity();
        let post_right_id = right.allocation_identity();
        if (post_left_id != compared_left_id
            || post_right_id != compared_right_id
            || self.generation() != compared_gen)
            && self.same_up_to_assignment(&left, &right)?
        {
            return Ok(());
        }
        if (post_left_id != orig_left_id || post_right_id != orig_right_id)
            && self.is_ground_refused(&left, &right, locals)?
        {
            return Err(UnificationError::Deferred(
                UnificationDeferred::UnsupportedEquation,
            ));
        }
        if self.budget.offset_constraints
            && (post_left_id != orig_left_id
                || post_right_id != orig_right_id
                || self.generation() != pre_whnf_gen)
            && self.class_offset_step(&left, &right, locals, pending)?
        {
            return Ok(());
        }
        if let Some(child) = self
            .literal_constructor_equation(&left, &right)?
            .or(self.literal_constructor_equation(&right, &left)?)
        {
            if let LiteralStep::Compare(left, right) = child {
                pending.push_front((left, right, locals.clone()));
            }
            return Ok(());
        }
        let whnf_unchanged = (tried_fo_lr || tried_fo_rl)
            && same_terms(orig_left, &left, &mut self.meter)?
            && same_terms(orig_right, &right, &mut self.meter)?;
        let mut reason = UnificationDeferred::UnsupportedEquation;
        let mut occurs_error = None;
        for (is_lr, (lhs, rhs)) in [(true, (&left, &right)), (false, (&right, &left))] {
            // `processAssignment'` after reduction: the same immediate first-order attempt
            // before the pattern rule, which leaves such an application unassigned.
            // Skip if `whnf_for_comparison` changed neither side and the exact same
            // first-order attempt already failed above.
            let already_tried = whnf_unchanged && if is_lr { tried_fo_lr } else { tried_fo_rl };
            if !already_tried
                && self.eager_first_order(lhs, locals)?
                && self.first_order_approximation(lhs, rhs, locals, pending)?
            {
                return Ok(());
            }
            match self.pattern(lhs, rhs, locals, pending) {
                Ok(true) => return Ok(()),
                Err(UnificationError::Deferred(found))
                    if reason == UnificationDeferred::UnsupportedEquation =>
                {
                    reason = found
                }
                Err(UnificationError::Deferred(_)) | Ok(false) => {}
                Err(
                    error @ UnificationError::Metavariable(MetavarError::OccursCheckFailed {
                        ..
                    }),
                ) => {
                    // Try the reverse orientation before treating an occurs check
                    // failure as final (e.g. `?α =?= ?β_lifted o` fails occurs check
                    // when `?β_lifted`'s type mentions `?α`, whereas `?β_lifted o =?= ?α`
                    // cleanly solves `?β_lifted := fun _ => ?α`).
                    if occurs_error.is_none() {
                        occurs_error = Some(error);
                    }
                }
                Err(error) => return Err(error),
            }
        }
        if let Some(error) = occurs_error {
            // The pin's `processAssignment'` retries after reduction.
            // Default comparison retains outer delta heads, so an
            // apparent cycle such as ?A = Identity ?A needs that rung
            // before its occurs failure is final. Only a permitted
            // delta step can retry; real cycles retain the same error.
            if let Some((left, right)) = self.lazy_delta(&left, &right, locals)? {
                pending.push_front((left, right, locals.clone()));
                return Ok(());
            }
            return Err(error);
        }
        // Preserve successful existing pattern orientations. Eagerly unfolding
        // local lets could collapse two distinct arguments and turn a formerly
        // solvable pattern into a non-pattern. Only retry conversion after both
        // ordinary orientations have refused, without publishing an assignment,
        // and only normalize sides that are actually flexible applications so
        // the rigid side keeps its folded outer definition for `lazy_delta` and
        // `first_order_postponed`.
        let left_flex_app = self.is_flexible_application(&left)?;
        let right_flex_app = self.is_flexible_application(&right)?;
        if left_flex_app || right_flex_app {
            let normalized_left = if left_flex_app {
                self.pattern_whnf(&left, locals)?
            } else {
                left.clone()
            };
            let normalized_right = if right_flex_app {
                self.pattern_whnf(&right, locals)?
            } else {
                right.clone()
            };
            if !same_terms(&left, &normalized_left, &mut self.meter)?
                || !same_terms(&right, &normalized_right, &mut self.meter)?
            {
                // Keep an equivalent equation on the worklist. This also makes
                // fixed-point pruning see the normalized telescope, and lets
                // original equations replay after a shared residual is created.
                pending.push_front((normalized_left, normalized_right, locals.clone()));
                return Ok(());
            }
        }
        let not_a_proof = if self.budget.proof_irrelevance {
            match self.proof_irrelevance(&left, &right, locals, pending)? {
                proof_irrelevance::ProofIrrelevance::Solved => return Ok(()),
                proof_irrelevance::ProofIrrelevance::NotAProof => true,
                proof_irrelevance::ProofIrrelevance::Unresolved => false,
            }
        } else {
            true
        };
        if self.compare_projection_delta(&left, &right, locals, pending)? {
            return Ok(());
        }
        if let Some((left, right)) = self.nat_offset_equation(&left, &right, locals)? {
            pending.push_front((left, right, locals.clone()));
            return Ok(());
        }
        if self.try_definition_congruence(&left, &right, locals, pending)? {
            return Ok(());
        }
        if let Some(id) = self.preserve_pending_opaque_equation(&left, &right)? {
            return Err(UnificationError::Deferred(
                UnificationDeferred::OpaqueMetavariable(id),
            ));
        }
        if self.preserve_first_order_delta(&left, &right, locals)? {
            return Err(UnificationError::Deferred(reason));
        }
        if let Some((left, right)) = self.lazy_delta(&left, &right, locals)? {
            pending.push_front((left, right, locals.clone()));
            return Ok(());
        }
        if let Some((left, right)) = self.align_class_projection_with_proj(&left, &right)? {
            pending.push_front((left, right, locals.clone()));
            return Ok(());
        }
        if self.preserve_first_order_record_eta(&left, &right, locals)? {
            return Err(UnificationError::Deferred(reason));
        }
        if self.record_eta(&left, &right, locals, pending)? {
            return Ok(());
        }
        match (left.node(), right.node()) {
            (ExprNode::Sort { level: a }, ExprNode::Sort { level: b }) => match self.levels(a, b) {
                Ok(()) => {}
                Err(UnificationError::Deferred(UnificationDeferred::UnsupportedEquation))
                    if self.postponed_levels.is_some()
                        && (self.has_assignable_level_mvar(a)?
                            || self.has_assignable_level_mvar(b)?) =>
                {
                    self.postponed_levels.as_mut().expect("checked").push((
                        left.clone(),
                        right.clone(),
                        locals.clone(),
                    ));
                }
                Err(error) => return Err(error),
            },
            (
                ExprNode::Const {
                    name: a,
                    levels: ua,
                },
                ExprNode::Const {
                    name: b,
                    levels: ub,
                },
            ) if a == b && ua.len() == ub.len() => {
                let mut deferred = None;
                for (a, b) in ua.iter().zip(ub) {
                    match self.levels(a, b) {
                        Ok(()) => {}
                        Err(UnificationError::Deferred(
                            UnificationDeferred::UnsupportedEquation,
                        )) if self.postponed_levels.is_some()
                            && (self.has_assignable_level_mvar(a)?
                                || self.has_assignable_level_mvar(b)?) =>
                        {
                            self.postponed_levels.as_mut().expect("checked").push((
                                Expr::sort(a.clone()),
                                Expr::sort(b.clone()),
                                locals.clone(),
                            ));
                        }
                        Err(UnificationError::Deferred(reason)) => {
                            deferred.get_or_insert(reason);
                        }
                        Err(error) => return Err(error),
                    }
                }
                if let Some(reason) = deferred {
                    return Err(UnificationError::Deferred(reason));
                }
            }
            (ExprNode::FVar { id: a }, ExprNode::FVar { id: b }) if a == b => {}
            (ExprNode::BVar { idx: a }, ExprNode::BVar { idx: b }) if a == b => {}
            (ExprNode::Lit { literal: a }, ExprNode::Lit { literal: b }) if a == b => {}
            (ExprNode::App { f: a, a: b }, ExprNode::App { f: c, a: d }) => {
                if self.is_flexible_application(&left)? || self.is_flexible_application(&right)? {
                    // Keep the whole equation for the next assignment generation.
                    // Decomposing it now would guess that the eventual function
                    // is injective. Other rungs, including function eta, remain
                    // available above and below this rigid-congruence case.
                    return Err(UnificationError::Deferred(reason));
                }
                // `PSigma.Lex r s ⟨?a, ?b⟩ ⟨?a, ?c⟩ =?= Nat.le x.succ (x + 1)` (`x < x + 1`
                // unfolded) is refused here. Decomposed, its argument equations went on to
                // unfold `x + 1` against `⟨?a, ?c⟩`: some 28,000 steps for each failed
                // `apply PSigma.Lex.right` of the default `decreasing_by`.
                if let (Some(a), Some(b)) = (
                    self.rigid_app_head(&left, locals)?,
                    self.rigid_app_head(&right, locals)?,
                ) && a != b
                {
                    return Err(UnificationError::Deferred(reason));
                }
                if self.preserve_pending_application(&left, &right, locals)? {
                    // Retain the named projection at its receiver boundary.
                    // Its owner's checked dictionary can reduce the original
                    // application, but cannot repair discarded head equations.
                    return Err(UnificationError::Deferred(reason));
                }
                if let Some(outcome) =
                    self.try_implicit_arg_congruence(&left, &right, locals, pending)?
                {
                    return match outcome {
                        application_congruence::CongruenceResult::Solved => Ok(()),
                        application_congruence::CongruenceResult::Refused { .. } => {
                            Err(UnificationError::Deferred(reason))
                        }
                    };
                }
                if not_a_proof
                    && matches!(a.node(), ExprNode::App { .. })
                    && matches!(c.node(), ExprNode::App { .. })
                    && self.decompose_same_head_spine(&left, &right, locals, pending)?
                {
                    return Ok(());
                }
                pending.push_front((b.clone(), d.clone(), locals.clone()));
                pending.push_front((a.clone(), c.clone(), locals.clone()));
            }
            (
                ExprNode::Lam {
                    binder_type: a,
                    body: b,
                    binder_info,
                    ..
                },
                ExprNode::Lam {
                    binder_type: c,
                    body: d,
                    ..
                },
            )
            | (
                ExprNode::ForallE {
                    binder_type: a,
                    body: b,
                    binder_info,
                    ..
                },
                ExprNode::ForallE {
                    binder_type: c,
                    body: d,
                    ..
                },
            ) => {
                let fresh = self.fresh()?;
                let argument = Expr::fvar(fresh.clone());
                let left_body = self.substitute(b, &argument)?;
                let right_body = self.substitute(d, &argument)?;
                let mut body_locals = locals.clone();
                body_locals.add_param(fresh.clone(), fresh.0, a.clone(), *binder_info);
                pending.push_front((left_body, right_body, body_locals));
                pending.push_front((a.clone(), c.clone(), locals.clone()));
            }
            // Function eta is a comparison under a fresh, typed local, not an
            // assignment shortcut. The non-lambda side stays in its original
            // scope; only the lambda body is opened. Further equations use the
            // ordinary worklist, including pattern checks and shared budgets.
            // Keep this after Lam/Lam so two explicit domains are still compared.
            (
                ExprNode::Lam {
                    binder_type,
                    body,
                    binder_info,
                    ..
                },
                _,
            ) => {
                let fresh = self.fresh()?;
                let argument = Expr::fvar(fresh.clone());
                let body = self.substitute(body, &argument)?;
                let applied = Expr::app(right.clone(), argument);
                self.scan(&applied)?;
                let mut body_locals = locals.clone();
                body_locals.add_param(fresh.clone(), fresh.0, binder_type.clone(), *binder_info);
                pending.push_front((body, applied, body_locals));
            }
            (
                _,
                ExprNode::Lam {
                    binder_type,
                    body,
                    binder_info,
                    ..
                },
            ) => {
                let fresh = self.fresh()?;
                let argument = Expr::fvar(fresh.clone());
                let body = self.substitute(body, &argument)?;
                let applied = Expr::app(left.clone(), argument);
                self.scan(&applied)?;
                let mut body_locals = locals.clone();
                body_locals.add_param(fresh.clone(), fresh.0, binder_type.clone(), *binder_info);
                pending.push_front((applied, body, body_locals));
            }
            (
                ExprNode::Proj {
                    struct_name: a,
                    idx: i,
                    expr: x,
                },
                ExprNode::Proj {
                    struct_name: b,
                    idx: j,
                    expr: y,
                },
            ) if a == b && i == j => {
                // Reducible class projections (`OfNat.ofNat`, `HMul.hMul`, `LE.le`, …)
                // unfold to primitive `Expr::proj` at `Abbreviations` transparency, so
                // their receivers are the class instances compared under `withImplicitConfig`
                // (`withAtLeastTransparency .implicit`, `Lean/Meta/ExprDefEq.lean:323`,
                // `Lean/Meta/WHNF.lean:820-831`).
                let bare_assignable = |expr: &Expr| -> bool {
                    matches!(
                        expr.node(),
                        ExprNode::MVar { id }
                            if !self.work.mvars.is_assigned(id)
                                && self.work.mvars.get_decl(id).is_some_and(|decl| {
                                    decl.kind != MetavarKind::SyntheticOpaque
                                        && decl.depth <= self.budget.max_metavar_depth
                                })
                    )
                };
                if matches!(
                    self.budget.transparency,
                    UnificationTransparency::Abbreviations | UnificationTransparency::Instances
                ) && self.congruence_depth < application_congruence::MAX_CONGRUENCE_DEPTH
                    && !bare_assignable(x)
                    && !bare_assignable(y)
                    && self
                        .projection_registry
                        .read(&self.work.env)
                        .map_err(UnificationError::InstanceRegistry)?
                        .is_class(a)
                {
                    if self.same_up_to_assignment(x, y)? {
                        return Ok(());
                    }
                    let saved_transparency = self.budget.transparency;
                    self.budget.transparency = UnificationTransparency::Implicit;
                    let result = self.try_congruence_equations(
                        &[(x.clone(), y.clone(), locals.clone())],
                        self.fail_fast,
                        true,
                    );
                    self.budget.transparency = saved_transparency;
                    return match result? {
                        application_congruence::CongruenceResult::Solved => Ok(()),
                        application_congruence::CongruenceResult::Refused { .. } => {
                            Err(UnificationError::Deferred(reason))
                        }
                    };
                }
                pending.push_front((x.clone(), y.clone(), locals.clone()));
            }
            // Upstream `Init/Hints.lean`: `unif_hint (p : Prop) where ⊢ Not p =?= p → False`
            // ensures `Not p` unifies with an arrow even at `Abbreviations` (`.reducible`)
            // transparency (e.g., `forall_eq'` matching `∀ a, ¬(b = a)`).
            (ExprNode::ForallE { .. }, _) if self.unfold_canonical_not(&right).is_some() => {
                let unfolded = self.unfold_canonical_not(&right).expect("checked");
                pending.push_front((left, unfolded, locals.clone()));
            }
            (_, ExprNode::ForallE { .. }) if self.unfold_canonical_not(&left).is_some() => {
                let unfolded = self.unfold_canonical_not(&left).expect("checked");
                pending.push_front((unfolded, right, locals.clone()));
            }
            _ => return Err(UnificationError::Deferred(reason)),
        }
        Ok(())
    }

    /// Unfold canonical `Init.Prelude.Not p` (`def Not (a : Prop) : Prop := a → False`)
    /// to `p → False` when matched against a `ForallE`, implementing upstream
    /// `Init/Hints.lean`'s `unif_hint (p : Prop) where ⊢ Not p =?= p → False` even at
    /// `Abbreviations` (`.reducible`) transparency.
    fn unfold_canonical_not(&self, expr: &Expr) -> Option<Expr> {
        if self.budget.transparency == UnificationTransparency::None {
            return None;
        }
        let mut cur = expr;
        while let ExprNode::MData { expr: inner, .. } = cur.node() {
            cur = inner;
        }
        let ExprNode::App { f, a } = cur.node() else {
            return None;
        };
        let mut head = f;
        while let ExprNode::MData { expr: inner, .. } = head.node() {
            head = inner;
        }
        let ExprNode::Const { name, levels } = head.node() else {
            return None;
        };
        if !levels.is_empty() || *name != Name::from_components(["Not"]) {
            return None;
        }
        let ConstantInfo::Defn(def) = self.work.env.find(name)? else {
            return None;
        };
        if def.safety != DefinitionSafety::Safe || !def.base.level_params.is_empty() {
            return None;
        }
        let mut val = &def.value;
        while let ExprNode::MData { expr: inner, .. } = val.node() {
            val = inner;
        }
        let ExprNode::Lam {
            binder_type, body, ..
        } = val.node()
        else {
            return None;
        };
        if !matches!(binder_type.node(), ExprNode::Sort { level } if level.is_zero()) {
            return None;
        }
        let mut inner = body;
        while let ExprNode::MData { expr: next, .. } = inner.node() {
            inner = next;
        }
        let ExprNode::ForallE {
            binder_type: dom,
            body: cod,
            ..
        } = inner.node()
        else {
            return None;
        };
        if !matches!(dom.node(), ExprNode::BVar { idx: 0 }) {
            return None;
        }
        let false_name = Name::from_components(["False"]);
        if !matches!(
            cod.node(),
            ExprNode::Const { name, levels } if *name == false_name && levels.is_empty()
        ) {
            return None;
        }
        Some(Expr::forall_e(
            Name::anonymous(),
            a.clone(),
            Expr::const_(false_name, Vec::new()),
            fln_core::expr::BinderInfo::Default,
        ))
    }

    /// When two non-proof applications share the same non-unfoldable rigid head
    /// and arity, decompose the whole spine at once instead of re-entering
    /// `compare` (WHNF, proof irrelevance, record eta) for every prefix.
    /// By impredicativity of `Prop`, a term whose type lives in `Sort (succ _)`
    /// cannot have any prefix living in `Prop`, and none of the intermediate
    /// function prefixes can trigger record eta, Nat offsets, or lazy delta
    /// once the full application did not.
    fn decompose_same_head_spine(
        &mut self,
        left: &Expr,
        right: &Expr,
        locals: &LocalContext,
        pending: &mut VecDeque<Equation>,
    ) -> Result<bool, UnificationError> {
        let mut left_head = left;
        let mut left_args = Vec::new();
        while let ExprNode::App { f, a } = left_head.node() {
            self.meter.tick()?;
            left_args.push(a);
            left_head = f;
        }
        let mut right_head = right;
        let mut right_args = Vec::new();
        while let ExprNode::App { f, a } = right_head.node() {
            self.meter.tick()?;
            right_args.push(a);
            right_head = f;
        }
        if left_args.len() != right_args.len() || left_args.len() < 2 {
            return Ok(false);
        }
        let heads_compatible = match (left_head.node(), right_head.node()) {
            (ExprNode::FVar { id: a }, ExprNode::FVar { id: b }) => a == b,
            (
                ExprNode::Const {
                    name: a,
                    levels: ua,
                },
                ExprNode::Const {
                    name: b,
                    levels: ub,
                },
            ) => a == b && ua.len() == ub.len(),
            (
                ExprNode::Proj {
                    struct_name: a,
                    idx: i,
                    ..
                },
                ExprNode::Proj {
                    struct_name: b,
                    idx: j,
                    ..
                },
            ) => a == b && i == j,
            _ => false,
        };
        if !heads_compatible {
            return Ok(false);
        }
        // For a ground recursor application (`Int.rec`, `Nat.rec`, `List.rec`, ...),
        // compare the major premise before the motive and lambda minors so mismatched
        // discriminants fail immediately without opening and unfolding minor bodies.
        let ground_major_rev_idx = if !left.has_expr_mvar()
            && !right.has_expr_mvar()
            && let ExprNode::Const { name, .. } = left_head.node()
            && let Some(ConstantInfo::Rec(recursor)) = self.work.env.find(name)
            && let Ok((_, major_idx)) = reduce::recursor_positions(recursor)
            && major_idx < left_args.len()
        {
            Some(left_args.len() - 1 - major_idx)
        } else {
            None
        };
        // When the ground recursor's major premise already differs, check
        // `ground_refused` immediately and defer deep `same_up_to_assignment`
        // walks on huge lambda minors until the major premise succeeds.
        if let Some(major_rev_idx) = ground_major_rev_idx {
            let major_lhs = left_args[major_rev_idx];
            let major_rhs = right_args[major_rev_idx];
            if !self.same_up_to_assignment(major_lhs, major_rhs)? {
                if self.is_ground_refused(major_lhs, major_rhs, locals)? {
                    return Err(UnificationError::Deferred(
                        UnificationDeferred::UnsupportedEquation,
                    ));
                }
                for (rev_idx, (lhs, rhs)) in left_args.into_iter().zip(right_args).enumerate() {
                    if rev_idx != major_rev_idx && !std::ptr::eq(lhs.node(), rhs.node()) {
                        pending.push_front((lhs.clone(), rhs.clone(), locals.clone()));
                    }
                }
                if !self.same_up_to_assignment(left_head, right_head)? {
                    pending.push_front((left_head.clone(), right_head.clone(), locals.clone()));
                }
                pending.push_front((major_lhs.clone(), major_rhs.clone(), locals.clone()));
                return Ok(true);
            }
        }
        // `left_args` and `right_args` are in reverse (outermost-first) order,
        // so pushing them in order leaves the leftmost argument at the front
        // of `pending` — identical to peeling one `App` per `compare` call.
        for (rev_idx, (lhs, rhs)) in left_args.into_iter().zip(right_args).enumerate() {
            if ground_major_rev_idx != Some(rev_idx) && !self.same_up_to_assignment(lhs, rhs)? {
                pending.push_front((lhs.clone(), rhs.clone(), locals.clone()));
            }
        }
        if !self.same_up_to_assignment(left_head, right_head)? {
            pending.push_front((left_head.clone(), right_head.clone(), locals.clone()));
        }
        Ok(true)
    }

    fn solve(
        &mut self,
        equations: &[Equation],
        typings: &[TypingConstraint],
        delayed: &[DelayedConstraint],
    ) -> Result<(), UnificationError> {
        let mut pending = VecDeque::new();
        if self.congruence_depth > 0
            && (self.lctx_reserved || self.pending_reserve_lctx)
            && typings.is_empty()
            && delayed.is_empty()
        {
            // Nested congruence/frozen-query subtrials only receive subterms
            // and contexts derived from the depth-0 batch (plus `self.fresh()`
            // locals already registered in `self.reserved`). Skip redundant
            // context/subterm rescans and queue any mvar-bearing roots
            // lazily in case `self.fresh()` is needed.
            for (left, right, locals) in equations {
                self.meter.tick()?;
                if left.has_loose_bvars() || right.has_loose_bvars() {
                    return Err(UnificationError::LooseBoundVariable);
                }
                if left.has_expr_mvar() {
                    self.pending_reserve_roots.push(left.clone());
                }
                if right.has_expr_mvar() {
                    self.pending_reserve_roots.push(right.clone());
                }
                pending.push_back((left.clone(), right.clone(), locals.clone()));
            }
        } else {
            let mut prev_locals: Option<&LocalContext> = None;
            for (left, right, locals) in equations {
                if left.has_loose_bvars() || right.has_loose_bvars() {
                    return Err(UnificationError::LooseBoundVariable);
                }
                self.scan(left)?;
                self.scan(right)?;
                let already_reserved = prev_locals.is_some_and(|prev| prev == locals)
                    || (self.work_lctx_validated && locals == &self.work.lctx);
                if !already_reserved {
                    self.reserve_context(locals)?;
                    if self.congruence_depth == 0 && locals == &self.work.lctx {
                        self.work_lctx_validated = true;
                    }
                    prev_locals = Some(locals);
                }
                pending.push_back((left.clone(), right.clone(), locals.clone()));
            }
            for typing in typings {
                if typing.expr.has_loose_bvars() || typing.expected_type.has_loose_bvars() {
                    return Err(UnificationError::LooseBoundVariable);
                }
                self.scan(&typing.expr)?;
                self.scan(&typing.expected_type)?;
                let already_reserved = prev_locals.is_some_and(|prev| prev == &typing.locals)
                    || (self.work_lctx_validated && typing.locals == self.work.lctx);
                if !already_reserved {
                    self.reserve_context(&typing.locals)?;
                    if self.congruence_depth == 0 && typing.locals == self.work.lctx {
                        self.work_lctx_validated = true;
                    }
                    prev_locals = Some(&typing.locals);
                }
            }
            for obligation in delayed {
                self.scan(&Expr::mvar(obligation.mvar.clone()))?;
                self.scan(&obligation.val)?;
                let already_reserved = prev_locals.is_some_and(|prev| prev == &obligation.locals)
                    || (self.work_lctx_validated && obligation.locals == self.work.lctx);
                if !already_reserved {
                    self.reserve_context(&obligation.locals)?;
                    if self.congruence_depth == 0 && obligation.locals == self.work.lctx {
                        self.work_lctx_validated = true;
                    }
                    prev_locals = Some(&obligation.locals);
                }
                if obligation.val.has_loose_bvars() {
                    return Err(UnificationError::LooseBoundVariable);
                }
                for local in &obligation.fvars {
                    self.meter.node()?;
                    self.reserve_id(local.clone());
                }
            }
            // Queue the pre-existing mvar-bearing roots a fresh local could meet so
            // `fresh()` reserves them on demand before opening any binder. Plain FVars
            // in `equations`/`typings` were already reserved by `self.scan` above.
            for (left, right, _) in equations {
                if left.has_expr_mvar() {
                    self.pending_reserve_roots.push(left.clone());
                }
                if right.has_expr_mvar() {
                    self.pending_reserve_roots.push(right.clone());
                }
            }
            for typing in typings {
                if typing.expr.has_expr_mvar() {
                    self.pending_reserve_roots.push(typing.expr.clone());
                }
                if typing.expected_type.has_expr_mvar() {
                    self.pending_reserve_roots
                        .push(typing.expected_type.clone());
                }
            }
            for obligation in delayed {
                self.pending_reserve_roots
                    .push(Expr::mvar(obligation.mvar.clone()));
                if obligation.val.has_fvar() || obligation.val.has_expr_mvar() {
                    self.pending_reserve_roots.push(obligation.val.clone());
                }
            }
            if !self.lctx_reserved {
                self.pending_reserve_lctx = true;
            }
        }
        // Revisit assignment-derived typing at most once per generation. A
        // missing Pi/sort at assignment time may become known through a later
        // equation. Rechecking is worklist production, never kernel admission.
        // Nested congruence subtrials start at their own assignment watermark
        // so they cannot re-emit an enclosing assignment's typing equation and
        // recurse back into the same congruence split.
        let assigned_start = if self.congruence_depth > 0 {
            self.assigned.len()
        } else {
            0
        };
        let mut typing_generation = if self.congruence_depth > 0 && typings.is_empty() {
            Some(self.generation())
        } else {
            None
        };
        let mut delayed_generation = None;
        let mut delayed_reason = None;
        loop {
            let generation = self.generation();
            let mut postponed = VecDeque::new();
            let mut min_postponed_generation: Option<usize> = None;
            let mut first_reason = None;
            while let Some(equation) = pending.pop_front() {
                let eq_generation = self.generation();
                match self.compare(&equation, &mut pending) {
                    Ok(()) => {}
                    Err(UnificationError::Deferred(reason))
                        if self.fail_fast || self.is_ground_unblockable(&equation) =>
                    {
                        if !self.fail_fast && self.budget.offset_constraints && !pending.is_empty()
                        {
                            for (l, r, loc) in &pending {
                                self.meter.tick()?;
                                if matches!(
                                    self.class_offset_equation(l, r, loc)?,
                                    reduce::ClassOffset::Refuted
                                ) {
                                    return Err(UnificationError::NatOffsetMismatch);
                                }
                            }
                        }
                        return Err(UnificationError::Deferred(reason));
                    }
                    Err(UnificationError::Deferred(reason)) => {
                        first_reason.get_or_insert(reason);
                        min_postponed_generation = Some(match min_postponed_generation {
                            Some(min_gen) => min_gen.min(eq_generation),
                            None => eq_generation,
                        });
                        postponed.push_back(equation);
                    }
                    Err(error) => return Err(error),
                }
            }
            let current_generation = self.generation();
            if delayed_generation != Some(current_generation) {
                delayed_generation = Some(current_generation);
                delayed_reason = None;
                let mut resumed = VecDeque::new();
                for obligation in delayed {
                    self.meter.node()?;
                    match self.resume_delayed_assignment(obligation, &mut resumed) {
                        Ok(()) => {}
                        Err(UnificationError::Deferred(reason)) => {
                            delayed_reason.get_or_insert(reason);
                        }
                        Err(error) => return Err(error),
                    }
                }
                if !resumed.is_empty() {
                    resumed.extend(postponed);
                    pending = resumed;
                    continue;
                }
            }
            if typing_generation != Some(current_generation) {
                typing_generation = Some(current_generation);
                let raw_typing = self.retry_assignment_types_from(assigned_start)?;
                let mut typing = VecDeque::new();
                for equation in raw_typing {
                    self.enqueue_assignment_type_equation(equation, false, &mut typing)?;
                }
                for obligation in typings {
                    self.meter.node()?;
                    if let Some(equation) = self.value_type_equation(
                        &obligation.expected_type,
                        &obligation.expr,
                        &obligation.locals,
                    )? {
                        typing.push_back(equation);
                    }
                }
                // At implicit transparency, enqueue_assignment_type_equation
                // can solve a hint immediately. Even with an empty queue, that
                // assignment can unblock a previously unavailable hint.
                if !typing.is_empty() || self.generation() != current_generation {
                    // Keep every postponed equation. Type progress may unlock
                    // it; an inferred type is not permission to discard it.
                    typing.extend(postponed);
                    pending = typing;
                    continue;
                }
            }
            if postponed.is_empty() && delayed_reason.is_none() {
                break;
            }
            // Every postponed equation was already attempted at the exact
            // current assignment generation (and `delayed`/`typing` already ran
            // at `current_generation` without advancing state), so replaying
            // `compare` once more would only repeat identical work.
            if self.generation() == generation
                || min_postponed_generation == Some(self.generation())
            {
                // Ordinary assignments get first choice. Only at their fixed
                // point may a pattern intersection introduce a typed residual.
                // Replay every original equation after that progress; creating
                // an assignment is not a license to discard its obligation.
                // Before any approximation, a stuck instance hole whose class
                // inputs this batch has determined is synthesized by its owner
                // (the pin's `synthPending`), and the batch continues.
                let mut progress = self.synthesize_pending(&postponed, &mut pending)?;
                if !progress {
                    for equation in &postponed {
                        if self.prune_flex_flex(equation)? {
                            progress = true;
                            break;
                        }
                    }
                }
                if !progress && !self.first_order_trial {
                    // An application whose arguments are not distinct fresh locals: the pin
                    // approximates it first-order at once, unifying its arguments. Here that
                    // comes after ordinary constraints and pending instances, and before head
                    // recovery, which only aligns suffixes that are already equal.
                    // Inside a `first_order_trial`, `eager_first_order` already invoked
                    // `first_order_approximation` inside `compare` for every postponed
                    // equation at this exact generation, so re-running it here only duplicates
                    // the entire recursive search.
                    //
                    // Once `first_order_postponed` solves both function and argument equations
                    // via `try_congruence_equations_inner` (forwarding any deferred level
                    // equations onto `pending`), remove the discharged equation from
                    // `postponed`. Otherwise a definition unfolding to the same still-open
                    // flexible head (e.g. `ExceptT ?ε ?m ?α =?= ?m (Except ?ε ?α)`) replays
                    // forever without changing `generation`.
                    let mut index = 0;
                    while index < postponed.len() {
                        if self.first_order_postponed(&postponed[index], &mut pending)? {
                            postponed.remove(index);
                            progress = true;
                            break;
                        }
                        index += 1;
                    }
                }
                if !progress {
                    // Rigid-argument applications are not Miller patterns.
                    // Recover an aligned head only after ordinary constraints
                    // and shared-residual intersections have had first choice.
                    for equation in &postponed {
                        if self.recover_application_head(equation, &mut pending)? {
                            progress = true;
                            break;
                        }
                    }
                }
                if !progress {
                    // Mirror the pin's `CheckAssignment.checkMVar` context restriction
                    // (`Lean/Meta/ExprDefEq.lean:1070-1103`): when an otherwise-valid
                    // pattern assignment is blocked only by natural residual holes whose
                    // local contexts carry extra non-pattern locals (e.g. a `let rec`
                    // binding in scope when `[]` created its element-type hole), narrow
                    // those residuals to the common prefix and replay the equation.
                    for equation in &postponed {
                        if self.restrict_pattern_residuals(equation)? {
                            progress = true;
                            break;
                        }
                    }
                }
                if !progress {
                    // If `preserve_first_order_delta` held back unfolding a
                    // definition application so `first_order_postponed` could
                    // try the folded term first, and no fixed-point rule could
                    // make progress, resume that deferred `lazy_delta` step so
                    // definitions unfolding to bare holes or non-applications
                    // still reduce.
                    for (left, right, locals) in &mut postponed {
                        if self.preserve_first_order_delta(left, right, locals)?
                            && let Some((unfolded_left, unfolded_right)) =
                                self.lazy_delta(left, right, locals)?
                        {
                            *left = unfolded_left;
                            *right = unfolded_right;
                            progress = true;
                            break;
                        }
                    }
                }
                if !progress {
                    // If `preserve_first_order_record_eta` held back structure
                    // eta so `first_order_postponed` could try matching the
                    // constructor spine first, and no fixed-point rule could
                    // make progress, fall back to ordinary `record_eta`.
                    let mut index = 0;
                    while index < postponed.len() {
                        let (left, right, locals) = postponed[index].clone();
                        let left = self.instantiate(&left)?;
                        let right = self.instantiate(&right)?;
                        let left = self.whnf(&left, &locals)?;
                        let right = self.whnf(&right, &locals)?;
                        if self.preserve_first_order_record_eta(&left, &right, &locals)? {
                            match self.record_eta(&left, &right, &locals, &mut pending) {
                                Ok(true) => {
                                    postponed.remove(index);
                                    progress = true;
                                    break;
                                }
                                Ok(false) | Err(UnificationError::Deferred(_)) => {}
                                Err(error) => return Err(error),
                            }
                        }
                        index += 1;
                    }
                }
                if !progress
                    && self.budget.univ_approx
                    && self.try_approx_postponed_levels(&postponed)?
                {
                    progress = true;
                }
                if !progress {
                    return Err(UnificationError::Deferred(
                        first_reason
                            .or_else(|| delayed_reason.clone())
                            .expect("a blocked obligation has a reason"),
                    ));
                }
            }
            // Head recovery can produce a type equation. Keep it as well as
            // every original application; neither a candidate nor its type
            // hint is authority to discharge an unchecked obligation.
            pending.extend(postponed);
        }
        // A nested congruence trial that deferred assignable-mvar level
        // equations onto the enclosing worklist cannot K1-validate assignments
        // whose types still reference those unresolved level holes until the
        // enclosing batch solves them. Leave those assignments unmarked in
        // `checked_assignments` so `congruence_depth == 0` still K1-checks
        // every assignment before publication.
        let defer_assignment_checks = self.defer_congruence_checks
            || (self.congruence_depth > 0
                && self
                    .postponed_levels
                    .as_ref()
                    .is_some_and(|levels| !levels.is_empty()));
        if !defer_assignment_checks {
            let to_check: Vec<MVarId> = self.assigned[assigned_start..].to_vec();
            for id in to_check {
                if self.checked_assignments.contains(&id) {
                    continue;
                }
                self.check_assignment(&id)?;
                self.mark_checked_assignment(id);
            }
        }
        let mut checked_delayed = HashSet::new();
        for obligation in delayed {
            self.meter.node()?;
            // An already-assigned target still has to satisfy its queued
            // obligation. It must not be overwritten or trusted unchecked.
            if !self.work.mvars.is_assigned(&obligation.mvar) {
                return Err(UnificationError::Deferred(
                    UnificationDeferred::UnresolvedDelayedAssignment(obligation.id),
                ));
            }
            if checked_delayed.insert(obligation.mvar.clone())
                && !self.assigned.contains(&obligation.mvar)
            {
                self.check_assignment(&obligation.mvar)?;
            }
        }
        for typing in typings {
            self.meter.node()?;
            let target = ValidationTarget::Constraint(typing.id);
            let prepared_check = self.prepare_value_check(
                &target,
                &typing.expr,
                &typing.expected_type,
                &typing.locals,
                typing.depth,
            )?;
            self.check_prepared_value(&target, prepared_check.value, prepared_check.hides_value)?;
        }
        Ok(())
    }

    /// Reserve every free variable reachable from `roots`, following metavariables
    /// through their assignments, declared types and local contexts (whose
    /// identities are reserved too). Every visited node is metered.
    fn reserve_reachable(&mut self, mut pending: Vec<Expr>) -> Result<(), UnificationError> {
        // Visited nodes stay alive in `pending` or `kept`, so no address is reused.
        let mut kept = Vec::new();
        let mut seen = HashSet::new();
        let mut reached = HashSet::new();
        let mut seen_decls: HashSet<(FVarId, usize, Option<usize>)> = HashSet::new();
        while let Some(current) = pending.pop() {
            if !seen.insert(std::ptr::from_ref(current.node())) {
                continue;
            }
            self.meter.node()?;
            if current.has_fvar() || current.has_expr_mvar() {
                match current.node() {
                    ExprNode::FVar { id } => {
                        self.reserved.insert(id.clone());
                    }
                    ExprNode::MVar { id } => {
                        if reached.insert(id.clone()) {
                            if let Some(decl) = self.work.mvars.get_decl(id).cloned() {
                                if decl.type_.has_fvar() || decl.type_.has_expr_mvar() {
                                    pending.push(decl.type_);
                                }
                                for local in decl.lctx.decls() {
                                    let decl_key = (
                                        local.id.clone(),
                                        local.type_.allocation_identity(),
                                        local.value.as_ref().map(Expr::allocation_identity),
                                    );
                                    if !seen_decls.insert(decl_key) {
                                        continue;
                                    }
                                    self.meter.node()?;
                                    self.reserved.insert(local.id.clone());
                                    if local.type_.has_fvar() || local.type_.has_expr_mvar() {
                                        pending.push(local.type_.clone());
                                    }
                                    if let Some(value) = &local.value
                                        && (value.has_fvar() || value.has_expr_mvar())
                                    {
                                        pending.push(value.clone());
                                    }
                                }
                            }
                            if let Some(assignment) = self.work.mvars.get_assignment(id)
                                && (assignment.expr.has_fvar() || assignment.expr.has_expr_mvar())
                            {
                                pending.push(assignment.expr.clone());
                            }
                        }
                    }
                    _ => {
                        for child in children(&current).into_iter().flatten() {
                            if child.has_fvar() || child.has_expr_mvar() {
                                pending.push(child.clone());
                            }
                        }
                    }
                }
            }
            kept.push(current);
        }
        Ok(())
    }

    /// Saved contexts can be absent from the active transaction and from every
    /// metavariable declaration. Validate structure, reserve their identities,
    /// and queue non-ambient type/value roots for lazy reservation on `fresh()`.
    fn reserve_context(&mut self, locals: &LocalContext) -> Result<(), UnificationError> {
        self.meter.tick()?;
        if locals.unique_positions().is_none() {
            return Err(UnificationError::Deferred(
                UnificationDeferred::InvalidLocalContext,
            ));
        }
        // The ambient context is already queued by solve. Only fresh() needs
        // its names and their transitive dependencies, via ensure_reserved.
        if locals == &self.work.lctx {
            return Ok(());
        }
        for local in locals.decls() {
            self.meter.node()?;
            self.reserve_id(local.id.clone());
            if local.type_.has_fvar() || local.type_.has_expr_mvar() {
                self.pending_reserve_roots.push(local.type_.clone());
            }
            if let Some(value) = &local.value
                && (value.has_fvar() || value.has_expr_mvar())
            {
                self.pending_reserve_roots.push(value.clone());
            }
        }
        Ok(())
    }

    fn keep_residuals(&mut self, residuals: Vec<MVarId>) {
        for residual in residuals {
            if !self.residuals.contains(&residual) {
                self.residuals.push(residual);
            }
        }
    }

    fn check_prepared_value(
        &mut self,
        target: &ValidationTarget,
        (value, type_, residuals): (Expr, Expr, Vec<MVarId>),
        hides_value: bool,
    ) -> Result<(), UnificationError> {
        let (value, type_, generalized_universes) =
            self.generalize_assignment_universes(value, type_)?;
        if value.has_expr_mvar()
            || type_.has_expr_mvar()
            || value.has_level_mvar()
            || type_.has_level_mvar()
        {
            return Err(UnificationError::Deferred(target.unresolved()));
        }
        let value_facts = self.scan(&value)?;
        let type_facts = self.scan(&type_)?;
        if !value_facts.fvars.is_empty() || !type_facts.fvars.is_empty() {
            return Err(UnificationError::Deferred(target.escaping()));
        }
        let mut params = type_facts.params;
        for name in value_facts.params {
            if !params.contains(&name) {
                params.push(name);
            }
        }
        // Under fewer unfoldings than a declaration may use, this asks all that the kernel asks of
        // a definition with a new name. So what it accepts, the kernel accepts.
        let conversion = self.check_assignment_type_conversion(target, &value, &type_, &params);
        if conversion.is_ok() && !value.has_loose_bvars() && !type_.has_loose_bvars() {
            self.keep_residuals(residuals);
            return Ok(());
        }
        // Why it was refused depends on what the kernel says without the restriction.
        let mut ordinal = 0_u64;
        let name = loop {
            self.meter.tick()?;
            let suffix = ordinal.to_string();
            let name = Name::from_components(["_fln_unify_check", suffix.as_str()]);
            if !self.work.env.contains(&name) {
                break name;
            }
            ordinal = ordinal
                .checked_add(1)
                .ok_or(UnificationError::ExpressionScope)?;
        };
        let candidate = Declaration::Defn(DefinitionVal {
            base: ConstantVal {
                name: name.clone(),
                level_params: params,
                type_,
            },
            value,
            hints: ReducibilityHints::Regular(1),
            safety: if self.work.allow_unsafe {
                DefinitionSafety::Unsafe
            } else {
                DefinitionSafety::Safe
            },
            all: vec![name],
        });
        self.meter.tick()?;
        self.kernel_checks += 1;
        let outcome = check(&self.work.env, &candidate, self.budget.kernel);
        match &outcome {
            Outcome::Complete(Verdict::Accepted { .. }) => {
                conversion?;
                self.keep_residuals(residuals);
                Ok(())
            }
            Outcome::Complete(Verdict::Rejected { .. })
                if !residuals.is_empty() || generalized_universes || hides_value =>
            {
                // Failure of the universally quantified obligation need not be
                // failure after the remaining expression or universe holes specialize.
                Err(UnificationError::Deferred(target.unresolved()))
            }
            _ => Err(match target {
                ValidationTarget::Assignment(id) => UnificationError::AssignmentCheck {
                    id: id.clone(),
                    outcome: Box::new(outcome),
                },
                ValidationTarget::Constraint(id) => UnificationError::ConstraintCheck {
                    id: *id,
                    outcome: Box::new(outcome),
                },
            }),
        }
    }
}

impl ElabTxn {
    /// The heartbeats this transaction may still spend; unbounded without a limit.
    fn remaining_heartbeats(&self) -> u64 {
        if self.budget.max_heartbeats == 0 {
            u64::MAX
        } else {
            self.budget
                .max_heartbeats
                .saturating_sub(self.budget.heartbeats_consumed)
        }
    }

    /// A solver over a copy of this transaction, metered by `budget` and the heartbeats left.
    fn engine<'a>(
        &self,
        budget: UnificationBudget,
        cancelled: &'a dyn Fn() -> bool,
        pending: Option<&'a mut dyn PendingSynthesis>,
    ) -> Engine<'a> {
        let remaining = self.remaining_heartbeats();
        Engine {
            work: self.clone(),
            budget,
            meter: Meter {
                steps: 0,
                nodes: 0,
                max_steps: budget.max_steps.min(remaining),
                max_nodes: budget.max_visited_nodes,
                heartbeat_bound: remaining <= budget.max_steps,
                cancelled,
            },
            reserved: HashSet::new(),
            reserved_trail: Vec::new(),
            initial_next_local: self.mvars.unify_locals(),
            next_local: self.mvars.unify_locals(),
            assigned: Vec::new(),
            assigned_levels: Vec::new(),
            residuals: Vec::new(),
            awakened: Vec::new(),
            kernel_checks: 0,
            checked_assignments: FastSet::default(),
            checked_trail: Vec::new(),
            fact_cache: FastMap::default(),
            local_facts: self.local_facts_cache.clone(),
            checked_values: self.checked_values_cache.clone(),
            eta_type_cache_policy: None,
            eta_type_cache: FastMap::default(),
            ground_refused: FastSet::default(),
            ground_whnf_top: FastMap::default(),
            ground_whnf_demand: FastMap::default(),
            hit_congruence_depth_limit: false,
            nat_literals_valid: None,
            nat_sub_model_valid: None,
            projection_registry: self.registry_cache.clone(),
            pending: pending::PendingState::new(pending, remaining),
            congruence_depth: 0,
            first_order_trial: false,
            fail_fast: false,
            lctx_reserved: false,
            pending_reserve_lctx: false,
            pending_reserve_roots: Vec::new(),
            work_lctx_validated: false,
            postponed_levels: None,
            defer_congruence_checks: false,
            k_proof_irrelevance_depth: 0,
            matcher_guard_depth: 0,
            matcher_unfold: false,
            barrier: fln_core::divergence_barrier::BarrierMonitorV1::for_mode(
                fln_core::mode::Mode::Faithful,
            ),
        }
    }

    /// Run `whnf_with` under an explicit [`fln_core::divergence_barrier::BarrierConfig`].
    ///
    /// In [`fln_core::mode::Mode::Faithful`], the barrier is strictly observational (guaranteed
    /// `G0-6` bit-identical with barrier ON vs OFF). In `Sound`/`Frontier`, a non-decreasing
    /// unfold cycle returns `Ok(Err(DivergenceWitness))` early instead of waiting for
    /// `maxHeartbeats`.
    pub fn whnf_with_barrier(
        &mut self,
        expr: &Expr,
        locals: &LocalContext,
        budget: UnificationBudget,
        barrier_config: fln_core::divergence_barrier::BarrierConfig,
    ) -> Result<Result<Expr, fln_core::divergence_barrier::DivergenceWitness>, UnificationError>
    {
        let mut engine = self.engine(budget, &|| false, None);
        engine.barrier = fln_core::divergence_barrier::BarrierMonitorV1::new(barrier_config);
        let result = engine.whnf(expr, locals);
        self.budget.heartbeats_consumed = self
            .budget
            .heartbeats_consumed
            .checked_add(engine.meter.steps)
            .ok_or(UnificationError::HeartbeatLimit)?;
        match result {
            Ok(reduced) => Ok(Ok(reduced)),
            Err(UnificationError::StepLimit { .. })
                if barrier_config.mode != fln_core::mode::Mode::Faithful
                    && barrier_config.enabled =>
            {
                if let Some(witness) = engine.barrier.observed_witness() {
                    Ok(Err(witness))
                } else {
                    Err(UnificationError::StepLimit {
                        limit: budget.max_steps,
                    })
                }
            }
            Err(err) => Err(err),
        }
    }

    /// `expr` in weak-head normal form under `locals`, by this solver's reducer at `budget`'s
    /// transparency: beta, zeta, projection, iota, quotient, delta and the pin's `reduceNat?`
    /// rung before delta (`Lean/Meta/WHNF.lean`, `whnfImp`). Nothing is assigned; the work is
    /// charged to this transaction's heartbeats.
    pub fn whnf_with(
        &mut self,
        expr: &Expr,
        locals: &LocalContext,
        budget: UnificationBudget,
    ) -> Result<Expr, UnificationError> {
        let mut engine = self.engine(budget, &|| false, None);
        let result = engine.whnf(expr, locals);
        self.budget.heartbeats_consumed = self
            .budget
            .heartbeats_consumed
            .checked_add(engine.meter.steps)
            .ok_or(UnificationError::HeartbeatLimit)?;
        result
    }

    pub fn unify(
        &mut self,
        lhs: &Expr,
        rhs: &Expr,
        budget: UnificationBudget,
    ) -> Result<UnificationReport, UnificationError> {
        self.unify_many_with(&[(lhs.clone(), rhs.clone())], budget, &|| false)
    }

    /// Solve the entire equation batch or publish none of it. Later equations
    /// may unblock earlier non-pattern equations and assignment-type checks.
    pub fn unify_many_with(
        &mut self,
        equations: &[(Expr, Expr)],
        budget: UnificationBudget,
        cancelled: &dyn Fn() -> bool,
    ) -> Result<UnificationReport, UnificationError> {
        self.unify_many_pending(equations, budget, cancelled, None)
    }

    /// `unify_many_with`, where a fixed point blocked on an opaque hole asks
    /// `pending` to synthesize it (the pin's `synthPending`). Its answer is an
    /// ordinary assignment: scope-checked, typed by the worklist and validated
    /// by K1 with the rest of the batch, all-or-nothing.
    pub fn unify_many_with_pending(
        &mut self,
        equations: &[(Expr, Expr)],
        budget: UnificationBudget,
        cancelled: &dyn Fn() -> bool,
        pending: &mut dyn PendingSynthesis,
    ) -> Result<UnificationReport, UnificationError> {
        self.unify_many_pending(equations, budget, cancelled, Some(pending))
    }

    fn unify_many_pending<'a>(
        &mut self,
        equations: &[(Expr, Expr)],
        budget: UnificationBudget,
        cancelled: &'a dyn Fn() -> bool,
        pending: Option<&'a mut dyn PendingSynthesis>,
    ) -> Result<UnificationReport, UnificationError> {
        if cancelled() {
            return Err(UnificationError::Cancelled);
        }
        if equations
            .len()
            .saturating_mul(self.lctx.len().saturating_add(1))
            > budget.max_visited_nodes
        {
            return Err(UnificationError::NodeLimit {
                limit: budget.max_visited_nodes,
            });
        }
        let mut scoped = Vec::new();
        for (left, right) in equations {
            if cancelled() {
                return Err(UnificationError::Cancelled);
            }
            scoped.push((left.clone(), right.clone(), self.lctx.clone()));
        }
        self.unify_obligations(&scoped, &[], &[], budget, cancelled, pending)
    }

    pub(super) fn unify_obligations_with(
        &mut self,
        equations: &[Equation],
        typings: &[TypingConstraint],
        delayed: &[DelayedConstraint],
        budget: UnificationBudget,
        cancelled: &dyn Fn() -> bool,
    ) -> Result<UnificationReport, UnificationError> {
        self.unify_obligations(equations, typings, delayed, budget, cancelled, None)
    }

    fn unify_obligations<'a>(
        &mut self,
        equations: &[Equation],
        typings: &[TypingConstraint],
        delayed: &[DelayedConstraint],
        budget: UnificationBudget,
        cancelled: &'a dyn Fn() -> bool,
        pending: Option<&'a mut dyn PendingSynthesis>,
    ) -> Result<UnificationReport, UnificationError> {
        if cancelled() {
            return Err(UnificationError::Cancelled);
        }
        if equations
            .len()
            .saturating_add(typings.len())
            .saturating_add(delayed.len())
            .saturating_add(self.mvars.len())
            .saturating_add(self.universes.len())
            > budget.max_visited_nodes
        {
            return Err(UnificationError::NodeLimit {
                limit: budget.max_visited_nodes,
            });
        }
        let mut engine = self.engine(budget, cancelled, pending);
        let result = engine.solve(equations, typings, delayed);
        // Synthesis spends the same heartbeats as the batch that asked for it,
        // including when it, or the batch, stops without an answer.
        self.budget.heartbeats_consumed = self
            .budget
            .heartbeats_consumed
            .checked_add(engine.meter.steps)
            .and_then(|consumed| consumed.checked_add(engine.pending.spent()))
            .ok_or(UnificationError::HeartbeatLimit)?;
        // A completely checked immutable model is reusable even when the
        // equation itself fails. No assignments or spent work are restored.
        if !matches!(result, Err(UnificationError::Cancelled)) {
            if cancelled() {
                return Err(UnificationError::Cancelled);
            }
            self.adopt_checked_locals(&engine.work);
        }
        self.nat_sub_model_cache = engine.work.nat_sub_model_cache;
        result?;
        if cancelled() {
            return Err(UnificationError::Cancelled);
        }
        engine.work.mvars.advance_unify_locals(engine.next_local);
        self.checked_locals = engine.work.checked_locals;
        self.mvars = engine.work.mvars;
        self.universes = engine.work.universes;
        self.constraints = engine.work.constraints;
        engine.awakened.sort_by_key(|constraint| constraint.id);
        Ok(UnificationReport {
            expression_assignments: engine.assigned,
            universe_assignments: engine.assigned_levels,
            residual_metavariables: engine.residuals,
            awakened: engine.awakened,
            unifier_steps: engine.meter.steps,
            visited_nodes: engine.meter.nodes,
            kernel_checks: engine.kernel_checks,
        })
    }
}

#[cfg(test)]
mod facts_tests;
