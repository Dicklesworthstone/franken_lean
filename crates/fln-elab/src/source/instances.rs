//! Transactional, bounded native instance search. Class inputs must be known
//! before search; instance-implicit inputs may first synthesize their own
//! dictionary, and output parameters may be inferred by the selected instance.
//! Search uses an explicit stack and never turns exhaustion into "not found".
use super::*;
use crate::instances::{InstanceRegistry, InstanceRegistryError, result_head};
use fln_env::constants::ConstantInfo;
use std::collections::HashSet;

pub(super) mod audit;
mod first_order;
mod parameters;
mod reconcile;
mod table;
mod tabled;
pub(super) mod waiting;

#[cfg(test)]
mod index_tests;

const MAX_SEARCH_DEPTH: usize = 128;
const MAX_CANDIDATE_ATTEMPTS: usize = 4096;
const DEFAULT_MAX_RESULT_SIZE: u64 = 128;
/// The pin's `maxSynthPendingDepth` default (vendored Meta/Basic.lean). As in
/// `synthPendingImp`, synthesis is refused only once the depth exceeds it.
pub(super) const MAX_SYNTH_PENDING_DEPTH: u8 = 1;

/// Source provenance for a synthetic instance metavariable: its command-relative
/// byte offset and, when created by `elabNumLit` (`Lean/Elab/BuiltinTerm.lean:229-248`),
/// the numeral literal and expected-type metavariable for the pin's extra message.
#[derive(Clone, Debug, Default)]
pub(in crate::source) struct InstanceGoalOrigin {
    pub(in crate::source) offset: Option<BytePos>,
    pub(in crate::source) numeral: Option<(fln_core::expr::NatLit, Expr)>,
}

/// A metavariable a `fun` or `∀` closed over before it was solved: `abstracted` stands in the
/// closed term for the goal over `locals` ([`Context::capture_bound_metavars`]).
#[derive(Clone, Debug)]
pub(super) struct BoundMetavar {
    abstracted: MVarId,
    goal: MVarId,
    locals: Vec<LocalDecl>,
    preserve_lets: bool,
}

/// The pin distinguishes a failed search from a goal whose inputs are still
/// unknown (`Meta.trySynthInstance`). Only the latter remains pending for
/// default instances; a concrete failure must never be rescued by broader
/// default-application conversion (`Elab.synthesizePendingInstMVar`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum SearchResult {
    Solved,
    Stuck,
    Failed,
}

/// The owner of this context's instance holes during one unification request:
/// the pin's `synthPendingImp`. A stuck hole whose class inputs the request
/// has determined is solved by the ordinary search below, on a copy holding
/// the request's working assignments, one level deeper. Only the closed answer
/// returns to the solver, which validates it as any other assignment.
pub(super) struct PendingInstances<'c> {
    context: &'c Context,
    registry: Option<std::sync::Arc<InstanceRegistry>>,
    fault: Option<NatDefinitionElabError>,
}

impl<'c> PendingInstances<'c> {
    /// `context` supplies everything but the transaction, which the solver owns.
    pub(super) fn new(context: &'c Context) -> Self {
        Self {
            context,
            registry: None,
            fault: None,
        }
    }

    /// A search that stopped without an answer, kept with its own type.
    pub(super) fn into_fault(self) -> Option<NatDefinitionElabError> {
        self.fault
    }

    fn search(
        &mut self,
        trial: &mut Context,
        goal: &MVarId,
    ) -> Result<Option<(Expr, Name)>, NatDefinitionElabError> {
        if self.registry.is_none() {
            self.registry = Some(
                self.context
                    .registry_cache
                    .read_with_scopes(&trial.txn.env, &trial.source_scope.instance_scopes)
                    .map_err(registry_error)?,
            );
        }
        let registry = self.registry.as_deref().expect("registry read above");
        if trial.search_instance(goal.clone(), registry)? != SearchResult::Solved {
            return Ok(None);
        }
        let value = trial.instantiate(&Expr::mvar(goal.clone()))?;
        let Some(AssignmentJustification::InstanceSearch { class_name }) = trial
            .txn
            .mvars
            .get_assignment(goal)
            .map(|assignment| assignment.justification.clone())
        else {
            return Ok(None);
        };
        Ok(Some((value, class_name)))
    }
}

impl crate::constraint::unify::PendingSynthesis for PendingInstances<'_> {
    fn owns_postponed_proof(&self, goal: &MVarId) -> bool {
        self.fault.is_none()
            && self
                .context
                .postponed_tactics
                .iter()
                .any(|tactic| &tactic.id == goal)
    }

    fn owns_pending(&self, goal: &MVarId) -> bool {
        self.fault.is_none()
            && (self.context.instance_goals.contains(goal)
                || self.context.pending_synth_holes.contains(goal))
    }

    fn synthesize(
        &mut self,
        state: &ElabTxn,
        goal: &MVarId,
        spent: u64,
    ) -> crate::constraint::unify::PendingAnswer {
        use crate::constraint::unify::PendingAnswer;
        if self.fault.is_some()
            || (!self.context.instance_goals.contains(goal)
                && !self.context.pending_synth_holes.contains(goal))
        {
            return PendingAnswer {
                result: Ok(None),
                spent: 0,
            };
        }
        let mut trial = self.context.clone();
        trial.txn = state.clone();
        trial.txn.budget.heartbeats_consumed =
            state.budget.heartbeats_consumed.saturating_add(spent);
        trial.equations.clear();
        trial.stalled_flush = None;
        trial.synth_pending_depth = trial.synth_pending_depth.saturating_add(1);
        let start = trial.txn.budget.heartbeats_consumed;
        let result = self.search(&mut trial, goal);
        let spent = trial.txn.budget.heartbeats_consumed.saturating_sub(start);
        match result {
            Ok(answer) => PendingAnswer {
                result: Ok(answer),
                spent,
            },
            Err(error) => {
                // The solver stops; its caller reports this error in place of
                // the stand-in, exactly as `resolve_instances` would have.
                self.fault = Some(error);
                PendingAnswer {
                    result: Err(UnificationError::Cancelled),
                    spent,
                }
            }
        }
    }
}

#[derive(Clone)]
enum Candidate {
    Local(FVarId),
    Global(Name),
}
#[derive(Clone)]
struct Expansion {
    value: Expr,
    subgoals: Vec<MVarId>,
}

struct PreparedFrameTarget {
    goal: MVarId,
    class: Name,
    binders: Vec<LocalDecl>,
    prepared: parameters::PreparedTarget,
}
#[derive(Clone)]
struct Frame {
    goal: MVarId,
    target: Expr,
    expected: Expr,
    key: Expr,
    input_mvars: Vec<MVarId>,
    binders: Vec<LocalDecl>,
    // Moving a frame through the search stack, history and retry paths
    // must not copy an entire elaboration context onto the native stack.
    // Pending instance synthesis can re-enter search during unification.
    base: Box<Context>,
    candidates: Vec<Candidate>,
    cursor: usize,
    chosen: Option<Expansion>,
    // Successful prerequisites remain resumable until the enclosing candidate
    // completes. Arena indices keep this history flat, not recursively cloned.
    children: Vec<usize>,
    // Number of prerequisite instances consumed by this candidate. Restoring
    // a historical child also restores the enclosing candidate's prior size.
    size: u64,
    parent_size: u64,
    resumable: bool,
    // A table hit returns the first answer but retains a lazy continuation.
    // On backtracking rebuild its choices, skip that answer once, then resume
    // the original depth-first order. No foreign metavariable IDs are replayed.
    replay_first: bool,
    returned: bool,
    default_application: bool,
}

pub(super) fn registry_error(error: InstanceRegistryError) -> NatDefinitionElabError {
    failure(SourceInferenceError::InstanceRegistry(error))
}

impl Context {
    fn instance_max_result_size(&self) -> u64 {
        static OPTION: std::sync::LazyLock<Name> =
            std::sync::LazyLock::new(|| Name::from_components(["synthInstance", "maxSize"]));
        self.txn.options.get_nat(&OPTION, DEFAULT_MAX_RESULT_SIZE)
    }

    /// The current environment's instance registry, read once per change of
    /// what it reads ([`crate::instances::RegistryCache`]).
    pub(super) fn instance_registry(
        &self,
    ) -> Result<std::sync::Arc<InstanceRegistry>, NatDefinitionElabError> {
        self.registry_cache
            .read(&self.txn.env)
            .map_err(registry_error)
    }

    /// Mirror `synthPendingImp` (`Lean/Meta/SynthInstance.lean:1382`):
    /// a non-opaque implicit class binder (such as `{inst : Zero R}` in
    /// `NeZero.out` or `{inst : Applicative f}` in
    /// `LawfulApplicative.toLawfulFunctor`) can be synthesized on demand when a
    /// projection on it blocks unification.
    pub(super) fn register_pending_synth_hole(
        &mut self,
        hole: &Expr,
        binder_type: &Expr,
    ) -> Result<(), NatDefinitionElabError> {
        if let ExprNode::MVar { id } = hole.node()
            && let Some(class) = result_head(binder_type)
            && self.instance_registry()?.is_class(&class)
        {
            self.pending_synth_holes.insert(id.clone());
        }
        Ok(())
    }

    /// Source and imported instances share one ordered index. Running out of work for native
    /// paths cannot silently switch back to a different candidate order.
    fn instance_search_index<'r>(
        &mut self,
        registry: &'r InstanceRegistry,
    ) -> Result<&'r crate::instances::discr_tree::InstanceIndex, NatDefinitionElabError> {
        self.tick()?;
        registry.search_index(&self.txn.env).map_err(registry_error)
    }
}

/// The distinct default priorities, highest first (`getDefaultInstancesPriorities`).
fn default_priorities(defaults: &[crate::instances::defaults::DefaultInstance]) -> Vec<u32> {
    let mut priorities: Vec<u32> = defaults.iter().map(|row| row.candidate.priority).collect();
    priorities.sort_unstable_by(|a, b| b.cmp(a));
    priorities.dedup();
    priorities
}

pub(super) fn nonmatch(error: &NatDefinitionElabError) -> bool {
    // A completed closed-conversion refusal can start another coercion or
    // instance trial. Exhaustion, cancellation and faults remain terminal.
    if let NatDefinitionElabError::Inference(SourceInferenceError::ConversionRefused(verdict)) =
        error
    {
        return matches!(
            verdict.as_ref(),
            Verdict::Rejected {
                class: fln_kernel::verdict::RejectClass::NotDefEq,
                ..
            }
        );
    }
    // A refuted rigid mismatch is the plainest non-match: a speculative trial moves on.
    if matches!(
        error,
        NatDefinitionElabError::Inference(SourceInferenceError::TypeMismatch { .. })
    ) {
        return true;
    }
    let NatDefinitionElabError::Inference(SourceInferenceError::Unification(error)) = error else {
        return false;
    };
    match error.as_ref() {
        UnificationError::Deferred(_)
        | UnificationError::NatOffsetMismatch
        | UnificationError::Metavariable(MetavarError::OccursCheckFailed { .. }) => true,
        UnificationError::AssignmentCheck { outcome, .. } => matches!(
            outcome.as_ref(),
            Outcome::Complete(Verdict::Rejected { .. })
        ),
        _ => false,
    }
}

impl Context {
    /// The universe holes of `exprs`, instantiated. A shared subterm is walked once, and a subterm
    /// without a universe hole is skipped whole.
    fn level_holes(
        &mut self,
        exprs: &[Expr],
    ) -> Result<std::collections::HashSet<LMVarId>, NatDefinitionElabError> {
        let mut holes = std::collections::HashSet::new();
        let mut seen = std::collections::HashSet::new();
        let mut pending = Vec::with_capacity(exprs.len());
        for expr in exprs {
            pending.push(self.instantiate(expr)?);
        }
        while let Some(expr) = pending.pop() {
            self.tick()?;
            if !expr.has_level_mvar() || !seen.insert(expr.allocation_identity()) {
                continue;
            }
            let mut levels: Vec<Level> = Vec::new();
            match expr.node() {
                ExprNode::Sort { level } => levels.push(level.clone()),
                ExprNode::Const { levels: args, .. } => levels.extend(args.iter().cloned()),
                ExprNode::App { f, a } => pending.extend([f.clone(), a.clone()]),
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => pending.extend([binder_type.clone(), body.clone()]),
                ExprNode::LetE {
                    type_, value, body, ..
                } => pending.extend([type_.clone(), value.clone(), body.clone()]),
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                    pending.push(expr.clone());
                }
                _ => {}
            }
            while let Some(level) = levels.pop() {
                match level.view() {
                    fln_core::level::LevelView::MVar(id) => {
                        holes.insert(id.clone());
                    }
                    fln_core::level::LevelView::Succ(inner) => levels.push(inner.clone()),
                    fln_core::level::LevelView::Max(a, b)
                    | fln_core::level::LevelView::IMax(a, b) => {
                        levels.extend([a.clone(), b.clone()]);
                    }
                    _ => {}
                }
            }
        }
        Ok(holes)
    }

    fn instance_type(&mut self, type_: &Expr) -> Result<Expr, NatDefinitionElabError> {
        // Class discovery unfolds abbreviations, but neither ordinary
        // definitions nor local type aliases. Candidate matching can still
        // use the ordinary unifier after this eligibility check.
        self.whnf_with_transparency(type_, UnificationTransparency::Abbreviations, false)
    }

    /// The pin's `Meta.isClass?` also discovers local providers whose result
    /// becomes a class only after opening their telescope. Ordinary binders
    /// are eligible; candidate matching must still infer every argument before
    /// it can publish an answer. Opening the telescope creates only temporary
    /// local parameters, never arguments to be solved by instance search.
    fn local_instance_class(
        &mut self,
        type_: &Expr,
        registry: &InstanceRegistry,
    ) -> Result<Option<Name>, NatDefinitionElabError> {
        fn can_unfold_at_abbrev(
            env: &Environment,
            name: &Name,
            def: &fln_env::constants::DefinitionVal,
            has_args: bool,
        ) -> Result<bool, NatDefinitionElabError> {
            if def.safety != DefinitionSafety::Safe {
                return Ok(false);
            }
            if has_args && crate::source::matcher::journal::matcher_shaped(name) {
                return Ok(true);
            }
            UnificationTransparency::Abbreviations
                .can_unfold(env, name, def.hints)
                .map_err(|problem| {
                    failure(SourceInferenceError::Unification(Box::new(
                        UnificationError::Reducibility(problem),
                    )))
                })
        }
        // Fast O(1) syntactic classification before spawning an `Engine::whnf`
        // call: `instance_type` uses `Abbreviations` transparency with
        // `zeta_delta = false`, so `Sort`/`Lit`/`BVar`/`FVar`/`Lam` (unapplied),
        // rigid inductives/axioms/ctors, and semireducible/opaque/irreducible
        // definitions (e.g. `LE.le`, `LT.lt`, `Dvd.dvd`, `Int`, `Eq`, `And`)
        // are already in WHNF and cannot unfold to a class or a `ForallE`.
        let mut unwrapped = type_;
        while let ExprNode::MData { expr, .. } = unwrapped.node() {
            unwrapped = expr;
        }
        let mut target = match unwrapped.node() {
            ExprNode::ForallE { .. } => unwrapped.clone(),
            ExprNode::Sort { .. }
            | ExprNode::Lit { .. }
            | ExprNode::BVar { .. }
            | ExprNode::Lam { .. }
            | ExprNode::FVar { .. } => return Ok(None),
            ExprNode::Const { .. } | ExprNode::App { .. } => {
                let mut outer = unwrapped;
                let mut has_args = false;
                loop {
                    match outer.node() {
                        ExprNode::App { f, .. } => {
                            has_args = true;
                            outer = f;
                        }
                        ExprNode::MData { expr, .. } => outer = expr,
                        _ => break,
                    }
                }
                match outer.node() {
                    ExprNode::Const { name, .. } => {
                        if registry.is_class(name) {
                            return Ok(Some(name.clone()));
                        }
                        match self.txn.env.find(name) {
                            Some(ConstantInfo::Defn(def)) => {
                                if !can_unfold_at_abbrev(&self.txn.env, name, def, has_args)? {
                                    return Ok(None);
                                }
                                self.instance_type(type_)?
                            }
                            Some(ConstantInfo::Rec(_) | ConstantInfo::Quot(_)) => {
                                self.instance_type(type_)?
                            }
                            _ => return Ok(None),
                        }
                    }
                    ExprNode::Sort { .. }
                    | ExprNode::Lit { .. }
                    | ExprNode::BVar { .. }
                    | ExprNode::FVar { .. } => return Ok(None),
                    _ => self.instance_type(type_)?,
                }
            }
            _ => self.instance_type(type_)?,
        };
        // `isClassQuick?` can inspect a syntactic class head beneath binders
        // without allocating locals. Most ordinary function types are ruled
        // out here too. Reduce only the uncertain telescope below.
        let mut head = &target;
        let mut has_args = false;
        loop {
            self.tick()?;
            match head.node() {
                ExprNode::ForallE { body, .. } | ExprNode::MData { expr: body, .. } => {
                    has_args = false;
                    head = body;
                }
                ExprNode::App { f, .. } => {
                    has_args = true;
                    head = f;
                    while let ExprNode::App { f, .. } = head.node() {
                        self.tick()?;
                        head = f;
                    }
                    // The pin inspects an application's function without
                    // reducing arbitrary heads. In particular, a let or
                    // projection in function position is not a provider.
                    match head.node() {
                        ExprNode::Const { .. } => {}
                        ExprNode::Lam { .. } | ExprNode::MVar { .. } => break,
                        _ => return Ok(None),
                    }
                }
                ExprNode::Const { name, .. } => {
                    if registry.is_class(name) {
                        return Ok(Some(name.clone()));
                    }
                    match self.txn.env.find(name) {
                        Some(ConstantInfo::Defn(def))
                            if can_unfold_at_abbrev(&self.txn.env, name, def, has_args)? => {}
                        _ => return Ok(None),
                    }
                    break;
                }
                ExprNode::LetE { .. } | ExprNode::Proj { .. } | ExprNode::MVar { .. } => break,
                _ => return Ok(None),
            }
        }
        if !matches!(target.node(), ExprNode::ForallE { .. }) {
            return Ok(None);
        }
        // `isClassExpensive?` uses a reducible telescope, not synthetic
        // arguments to be solved by instance search. Keep these fresh locals
        // and all reduction state in a child context; only spent work survives.
        let mut trial = self.clone();
        let result = (|| {
            while let ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } = target.node()
            {
                trial.tick()?;
                let id = FVarId(trial.fresh_name()?);
                let next = trial.substitute(body, &Expr::fvar(id.clone()))?;
                trial.txn.lctx.add_param(
                    id,
                    binder_name.clone(),
                    binder_type.clone(),
                    *binder_info,
                );
                target = trial.instance_type(&next)?;
            }
            Ok(result_head(&target).filter(|name| registry.is_class(name)))
        })();
        self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        result
    }

    /// Before a `fun` or `∀` closes over `locals`, take unsolved inference and instance goals
    /// whose context holds one of them out of `body`: each becomes `?n x₁ … xₖ` over its locals,
    /// with `?n` outside the binders, in `outer`. A goal solved after the binders close may then
    /// mention them without escaping its scope. The pin's `mkLambdaFVars` does this through
    /// `elimMVarDeps`, delaying `?n`'s assignment until the goal is solved
    /// (`MetavarContext.elimMVar`); [`Context::settle_bound_metavars`] assigns it then.
    /// Ordinary assignable holes redirect to a natural function hole immediately, including
    /// in saved equations and other metavariable types. Opaque instance goals retain delayed
    /// assignments. Dedicated postponed coercion holes retain their separate capture path.
    pub(super) fn capture_bound_metavars(
        &mut self,
        locals: &[LocalDecl],
        outer: &LocalContext,
        body: &mut Typed,
    ) -> Result<(), NatDefinitionElabError> {
        self.capture_bound_metavars_with_lets(locals, outer, body, false)
    }

    /// A source-typing certificate closes an entire lexical context, including
    /// its definitions. Keep those definitions in the captured telescope so a
    /// postponed solution can still use their definitional equalities.
    pub(super) fn capture_source_bound_metavars(
        &mut self,
        locals: &[LocalDecl],
        outer: &LocalContext,
        body: &mut Typed,
    ) -> Result<(), NatDefinitionElabError> {
        self.capture_bound_metavars_with_lets(locals, outer, body, true)
    }

    /// Before a `let` closes over `local`, move each unsolved inference hole and instance goal
    /// of `body` that could still mention it out of its scope: `?n := ?m`, where `?m` stands in
    /// `outer` and its type has the variable's value in place of the variable. A numeral's type
    /// is often settled only after the `let` has closed, and the comparison that waits for it is
    /// then solved outside. The pin's `mkLetFVars` does this through `elimMVarDeps`, whose new
    /// metavariable is not applied to a `let` variable (`mkMVarApp`, vendored
    /// src/Lean/MetavarContext.lean). A `have` is abstracted like a parameter instead
    /// ([`Context::capture_bound_metavars`]).
    pub(super) fn move_goals_past_let(
        &mut self,
        local: &LocalDecl,
        value: &Expr,
        outer: &LocalContext,
        body: &mut Typed,
    ) -> Result<(), NatDefinitionElabError> {
        if !(body.value.has_expr_mvar() || body.type_.has_expr_mvar()) {
            return Ok(());
        }
        let mut present = self.txn.mvars.collect_mvars(&body.value);
        present.extend(self.txn.mvars.collect_mvars(&body.type_));
        let mut moved = false;
        let mut captured = false;
        // Dependencies first: a goal's type may name another goal of the same scope.
        for goal in self.source_capture_goal_order(&present)? {
            self.tick()?;
            if self.txn.mvars.is_assigned(&goal) {
                continue;
            }
            let declaration = self
                .txn
                .mvars
                .get_decl(&goal)
                .cloned()
                .ok_or_else(|| failure(SourceInferenceError::Scope))?;
            if declaration.lctx.find(&local.id).is_none() {
                continue;
            }
            let instance = self.instance_goals.iter().position(|id| id == &goal);
            if instance.is_none() && declaration.kind != MetavarKind::Natural {
                captured |= self
                    .bound_metavars
                    .iter()
                    .any(|bound| bound.abstracted == goal);
                continue;
            }
            let type_ = self
                .instantiate(&declaration.type_)?
                .abstract_fvar(&local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            let type_ = self.substitute(&type_, value)?;
            let name = self.fresh_name()?;
            let outside = MVarId(name.clone());
            self.txn.mvars.declare(
                outside.clone(),
                name,
                type_,
                outer.clone(),
                declaration.kind,
                0,
                None,
            );
            if let Some(count) = declaration.scope_args {
                self.txn
                    .mvars
                    .set_scope_args(&outside, count)
                    .map_err(|error| {
                        failure(SourceInferenceError::Unification(Box::new(
                            UnificationError::Metavariable(error),
                        )))
                    })?;
            }
            if let Some(index) = instance {
                self.instance_goals[index] = outside.clone();
                if let Some(origin) = self.instance_origins.get(&goal).cloned() {
                    self.instance_origins.insert(outside.clone(), origin);
                }
                if let Some(guarded) = &mut self.guarded_instance
                    && guarded.target.as_ref() == Some(&goal)
                {
                    guarded.target = Some(outside.clone());
                }
            }
            self.txn
                .assign_mvar(
                    goal,
                    Expr::mvar(outside),
                    AssignmentJustification::SyntheticHole,
                )
                .map_err(|error| {
                    failure(SourceInferenceError::Unification(Box::new(
                        UnificationError::Metavariable(error),
                    )))
                })?;
            moved = true;
        }
        if moved {
            body.value = self.instantiate(&body.value)?;
            body.type_ = self.instantiate(&body.type_)?;
        }
        if captured {
            // A goal under an inner binder already has a placeholder here; the value it gets
            // later may mention this variable too.
            self.capture_bound_metavars_with_lets(std::slice::from_ref(local), outer, body, true)?;
        }
        Ok(())
    }

    fn capture_bound_metavars_with_lets(
        &mut self,
        locals: &[LocalDecl],
        outer: &LocalContext,
        body: &mut Typed,
        preserve_lets: bool,
    ) -> Result<(), NatDefinitionElabError> {
        if locals.is_empty() || !(body.value.has_expr_mvar() || body.type_.has_expr_mvar()) {
            return Ok(());
        }
        let mut present = self.txn.mvars.collect_mvars(&body.value);
        present.extend(self.txn.mvars.collect_mvars(&body.type_));
        let mut goals = self.instance_goals.clone();
        // A delayed capture can itself cross another enclosing binder before
        // its original goal is solved. Close that placeholder over this scope too.
        for bound in &self.bound_metavars {
            if !goals.contains(&bound.abstracted) {
                goals.push(bound.abstracted.clone());
            }
        }
        let mut inferred: Vec<_> = present
            .iter()
            .filter(|id| {
                !goals.contains(id)
                    && self
                        .txn
                        .mvars
                        .get_decl(id)
                        .is_some_and(|declaration| declaration.kind == MetavarKind::Natural)
            })
            .cloned()
            .collect();
        // Fresh source identities give inference holes a stable order;
        // never let the dependency set's randomized iteration choose fresh names.
        inferred.sort_by(|left, right| left.0.cmp(&right.0));
        // Redirect ordinary dependencies before forming opaque goals' closed types.
        // Keep the existing relative order of the instance goals.
        inferred.extend(goals);
        if preserve_lets {
            // A metavariable's type can hide another scoped metavariable that
            // occurs nowhere in the branch itself. Close dependencies first;
            // refinement holes also need delayed captures, not only instances.
            inferred = self.source_capture_goal_order(&present)?;
            present.extend(inferred.iter().cloned());
        }
        let mut replacements = crate::mvar::MetavarStore::new();
        let mut captured_any = false;
        for goal in inferred {
            self.tick()?;
            if !present.contains(&goal) || self.txn.mvars.is_assigned(&goal) {
                continue;
            }
            let declaration = self
                .txn
                .mvars
                .get_decl(&goal)
                .cloned()
                .ok_or_else(|| failure(SourceInferenceError::Scope))?;
            let mut captured: Vec<LocalDecl> = locals
                .iter()
                .filter(|local| declaration.lctx.find(&local.id).is_some())
                .cloned()
                .collect();
            if captured.is_empty() {
                continue;
            }
            let mut type_ = self.instantiate(&declaration.type_)?;
            if preserve_lets {
                // Opaque dependency captures are deliberately not assignments
                // to their original goals. Their closed placeholders must also
                // appear in a later goal's telescope, not just in the branch.
                type_ = replacements.instantiate(&type_);
                for local in &mut captured {
                    self.tick()?;
                    local.type_ = replacements.instantiate(&self.instantiate(&local.type_)?);
                    if let Some(value) = &local.value {
                        local.value = Some(replacements.instantiate(&self.instantiate(value)?));
                    }
                }
            }
            let type_ = if preserve_lets {
                self.forall_source_captured(&captured, type_)?
            } else {
                self.forall_captured(&captured, type_)?
            };
            let name = self.fresh_name()?;
            let abstracted = MVarId(name.clone());
            self.txn.mvars.declare(
                abstracted.clone(),
                name,
                type_,
                outer.clone(),
                if declaration.kind == MetavarKind::Natural {
                    MetavarKind::Natural
                } else {
                    MetavarKind::SyntheticOpaque
                },
                0,
                None,
            );
            let application = captured
                .iter()
                .filter(|local| !preserve_lets || local.value.is_none())
                .fold(Expr::mvar(abstracted.clone()), |head, local| {
                    Expr::app(head, Expr::fvar(local.id.clone()))
                });
            if declaration.kind == MetavarKind::Natural {
                let scope_args = declaration
                    .scope_args
                    .unwrap_or(0)
                    .checked_add(
                        captured
                            .iter()
                            .filter(|local| !preserve_lets || local.value.is_none())
                            .count(),
                    )
                    .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?;
                self.txn
                    .mvars
                    .set_scope_args(&abstracted, scope_args)
                    .map_err(|error| {
                        failure(SourceInferenceError::Unification(Box::new(
                            UnificationError::Metavariable(error),
                        )))
                    })?;
                self.txn
                    .assign_mvar(goal, application, AssignmentJustification::SyntheticHole)
                    .map_err(|error| {
                        failure(SourceInferenceError::Unification(Box::new(
                            UnificationError::Metavariable(error),
                        )))
                    })?;
                captured_any = true;
                continue;
            }
            replacements.declare(
                goal.clone(),
                goal.0.clone(),
                declaration.type_,
                LocalContext::new(),
                MetavarKind::Natural,
                0,
                None,
            );
            replacements
                .assign(
                    goal.clone(),
                    application,
                    AssignmentJustification::SyntheticHole,
                )
                .map_err(|error| {
                    failure(SourceInferenceError::Unification(Box::new(
                        UnificationError::Metavariable(error),
                    )))
                })?;
            self.bound_metavars.push(BoundMetavar {
                abstracted,
                goal,
                locals: captured,
                preserve_lets,
            });
            captured_any = true;
        }
        if captured_any {
            body.value = replacements.instantiate(&body.value);
            body.type_ = replacements.instantiate(&body.type_);
            body.value = self.instantiate(&body.value)?;
            body.type_ = self.instantiate(&body.type_)?;
        }
        Ok(())
    }

    /// Dependency order for closing a whole source context. The stack is
    /// explicit and each metavariable is visited once, including types of
    /// synthetic holes which ordinary term traversal cannot see.
    pub(super) fn source_capture_goal_order(
        &mut self,
        roots: &HashSet<MVarId>,
    ) -> Result<Vec<MVarId>, NatDefinitionElabError> {
        let mut roots: Vec<_> = roots.iter().cloned().collect();
        roots.sort_by(|left, right| left.0.cmp(&right.0));
        let mut pending: Vec<_> = roots.into_iter().rev().map(|id| (id, false)).collect();
        let mut seen = HashSet::new();
        let mut ordered = Vec::new();
        while let Some((id, exiting)) = pending.pop() {
            self.tick()?;
            if exiting {
                ordered.push(id);
                continue;
            }
            if !seen.insert(id.clone()) {
                continue;
            }
            let declaration = self
                .txn
                .mvars
                .get_decl(&id)
                .cloned()
                .ok_or_else(|| failure(SourceInferenceError::Scope))?;
            let type_ = self.instantiate(&declaration.type_)?;
            let mut dependencies: Vec<_> =
                self.txn.mvars.collect_mvars(&type_).into_iter().collect();
            dependencies.sort_by(|left, right| left.0.cmp(&right.0));
            pending.push((id, true));
            pending.extend(dependencies.into_iter().rev().map(|id| (id, false)));
        }
        Ok(ordered)
    }

    pub(super) fn forall_source_captured(
        &mut self,
        captured: &[LocalDecl],
        mut type_: Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        for local in captured.iter().rev() {
            self.tick()?;
            let domain = self.instantiate(&local.type_)?;
            let body = type_
                .abstract_fvar(&local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            type_ = if let Some(value) = &local.value {
                Expr::let_e(
                    local.user_name.clone(),
                    domain,
                    self.instantiate(value)?,
                    body,
                    false,
                )
            } else {
                Expr::forall_e(local.user_name.clone(), domain, body, local.binder_info)
            };
        }
        Ok(type_)
    }

    /// `∀ x₁ … xₖ, type_` over `captured`, outermost first: the type of a metavariable standing
    /// outside their binders for one inside them.
    pub(super) fn forall_captured(
        &mut self,
        captured: &[LocalDecl],
        mut type_: Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        for local in captured.iter().rev() {
            let domain = self.instantiate(&local.type_)?;
            type_ = Expr::forall_e(
                local.user_name.clone(),
                domain,
                type_
                    .abstract_fvar(&local.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                local.binder_info,
            );
        }
        Ok(type_)
    }

    /// Assign each captured goal's `?n := fun x₁ … xₖ => v` once the goal is solved by `v` and
    /// `v` holds no unsolved hole that could still mention the locals (the pin instantiates a
    /// delayed assignment only then, `instantiateMVars`' `delayed` case).
    pub(super) fn settle_bound_metavars(&mut self) -> Result<(), NatDefinitionElabError> {
        loop {
            let mut settled = None;
            for (index, bound) in self.bound_metavars.iter().enumerate() {
                if !self.txn.mvars.is_assigned(&bound.goal) {
                    continue;
                }
                let value = self
                    .txn
                    .instantiate_expr(&Expr::mvar(bound.goal.clone()))
                    .map_err(|error| failure(SourceInferenceError::Universe(error)))?;
                let open = self.txn.mvars.collect_mvars(&value).into_iter().any(|id| {
                    self.txn.mvars.get_decl(&id).is_none_or(|declaration| {
                        bound
                            .locals
                            .iter()
                            .any(|local| declaration.lctx.find(&local.id).is_some())
                    })
                });
                if !open {
                    settled = Some((index, value));
                    break;
                }
            }
            let Some((index, mut value)) = settled else {
                return Ok(());
            };
            let bound = self.bound_metavars.remove(index);
            for local in bound.locals.iter().rev() {
                self.tick()?;
                let body = value
                    .abstract_fvar(&local.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?;
                // The pin's `mkLambdaFVars` leaves out a `let` that nothing uses (`usedLetOnly`):
                // an instance found late reads like one found at once.
                if bound.preserve_lets && local.value.is_some() && !body.has_loose_bvar(0) {
                    continue;
                }
                let domain = self
                    .txn
                    .instantiate_expr(&local.type_)
                    .map_err(|error| failure(SourceInferenceError::Universe(error)))?;
                value = if bound.preserve_lets
                    && let Some(local_value) = &local.value
                {
                    Expr::let_e(
                        local.user_name.clone(),
                        domain,
                        self.txn
                            .instantiate_expr(local_value)
                            .map_err(|error| failure(SourceInferenceError::Universe(error)))?,
                        body,
                        false,
                    )
                } else {
                    Expr::lam(local.user_name.clone(), domain, body, local.binder_info)
                };
            }
            self.txn
                .assign_mvar(
                    bound.abstracted,
                    value,
                    AssignmentJustification::SyntheticHole,
                )
                .map_err(|error| {
                    failure(SourceInferenceError::Unification(Box::new(
                        UnificationError::Metavariable(error),
                    )))
                })?;
        }
    }

    pub(in crate::source) fn instance_hole(
        &mut self,
        type_: Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        self.instance_hole_with_origin(type_, InstanceGoalOrigin::default())
    }

    pub(super) fn instance_hole_with_origin(
        &mut self,
        type_: Expr,
        origin: InstanceGoalOrigin,
    ) -> Result<Expr, NatDefinitionElabError> {
        let name = self.fresh_name()?;
        let id = MVarId(name.clone());
        self.txn.mvars.declare(
            id.clone(),
            name,
            type_,
            self.txn.lctx.clone(),
            MetavarKind::SyntheticOpaque,
            0,
            None,
        );
        self.instance_goals.push(id.clone());
        if origin.offset.is_some() || origin.numeral.is_some() {
            self.instance_origins.insert(id.clone(), origin);
        }
        Ok(Expr::mvar(id))
    }

    /// Snapshot an unsolved synthetic instance goal as the pin's `synthesizeInstMVarCore`
    /// (`Lean/Elab/Term/TermElabM.lean:1205-1261`) prepares `lean.synthInstanceFailed`.
    pub(super) fn instance_synthesis_failure(
        &mut self,
        id: &MVarId,
    ) -> Result<NatDefinitionElabError, NatDefinitionElabError> {
        let Some(decl) = self.txn.mvars.get_decl(id).cloned() else {
            return Ok(failure(SourceInferenceError::InstanceSynthesisRequired(
                None,
            )));
        };
        let goal = self.instantiate(&decl.type_)?;
        let mut locals = crate::lctx::LocalContext::new();
        for local in decl.lctx.decls() {
            let type_ = self.instantiate(&local.type_)?;
            if let Some(value) = &local.value {
                let value = self.instantiate(value)?;
                locals.add_let(local.id.clone(), local.user_name.clone(), type_, value);
            } else {
                locals.add_param(
                    local.id.clone(),
                    local.user_name.clone(),
                    type_,
                    local.binder_info,
                );
            }
        }
        let origin = self.instance_origins.get(id).cloned();
        let offset = origin.as_ref().and_then(|o| o.offset);
        let numeral = match origin.and_then(|o| o.numeral) {
            Some((literal, expected)) => Some((literal, self.instantiate(&expected)?)),
            None => None,
        };
        Ok(failure(SourceInferenceError::InstanceSynthesisRequired(
            Some(Box::new(super::InstanceSynthesisFailure {
                goal,
                locals,
                offset,
                numeral,
                explicit_synth: false,
                lean_message: None,
                recovery_goal: None,
                waiting: false,
            })),
        )))
    }

    fn failed_instance_search(&mut self, id: &MVarId) -> Result<(), NatDefinitionElabError> {
        let mut problem = self.instance_synthesis_failure(id)?;
        let Some(recovery) = self
            .guarded_instance
            .as_ref()
            .filter(|recovery| recovery.in_body)
        else {
            return Err(problem);
        };
        let NatDefinitionElabError::Inference(SourceInferenceError::InstanceSynthesisRequired(
            Some(diagnostic),
        )) = &mut problem
        else {
            return Err(problem);
        };
        if self.attempt_depth != 0
            || diagnostic.goal.has_expr_mvar()
            || diagnostic.goal.has_level_mvar()
        {
            return Err(problem);
        }
        if recovery.target.as_ref() != Some(id) {
            diagnostic.recovery_goal = Some(id.clone());
            return Err(problem);
        }
        let saved = std::mem::replace(&mut self.txn.lctx, diagnostic.locals.clone());
        let sorry = self.labeled_sorry(&Syntax::Missing, diagnostic.goal.clone(), true);
        self.txn.lctx = saved;
        self.txn
            .assign_mvar(
                id.clone(),
                sorry?.value,
                AssignmentJustification::SyntheticHole,
            )
            .map_err(|error| {
                failure(SourceInferenceError::Unification(Box::new(
                    UnificationError::Metavariable(error),
                )))
            })?;
        self.guarded_instance
            .as_mut()
            .expect("active recovery")
            .target = None;
        self.settle_bound_metavars()?;
        Ok(())
    }

    /// The pin's `checkBinderAnnotations` gates both annotation checks
    /// (Lean/Elab/Binders.lean): the target must be a class, and non-instance
    /// parameters of parametric local instances must have forward dependencies.
    pub(super) fn validate_instance_binder(
        &mut self,
        domain: &Expr,
    ) -> Result<(), NatDefinitionElabError> {
        if !self
            .txn
            .options
            .get_bool(&Name::from_components(["checkBinderAnnotations"]), true)
        {
            return Ok(());
        }
        let registry = self
            .registry_cache
            .read_with_scopes(&self.txn.env, &self.source_scope.instance_scopes)
            .map_err(registry_error)?;
        let mut trial = self.clone();
        let mut target = domain.clone();
        let result = (|| {
            loop {
                trial.tick()?;
                target = trial.instance_type(&target)?;
                let ExprNode::ForallE {
                    binder_type,
                    body,
                    binder_info,
                    ..
                } = target.node()
                else {
                    break;
                };
                if *binder_info != BinderInfo::InstImplicit && !body.has_loose_bvar(0) {
                    return Err(failure(SourceInferenceError::InvalidInstanceBinder));
                }
                let id = FVarId(trial.fresh_name()?);
                let next = trial.substitute(body, &Expr::fvar(id.clone()))?;
                trial.txn.lctx.add_param(
                    id.clone(),
                    id.0.clone(),
                    binder_type.clone(),
                    *binder_info,
                );
                target = next;
            }
            if result_head(&target).is_some_and(|name| registry.is_class(&name)) {
                Ok(())
            } else {
                Err(failure(SourceInferenceError::InvalidInstanceBinder))
            }
        })();
        self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        result
    }

    pub(super) fn resolve_instances(
        &mut self,
        final_pass: bool,
    ) -> Result<(), NatDefinitionElabError> {
        self.resolve_instances_from(0, false, final_pass)
    }

    /// Whether [`Self::resolve_instances_from`] has anything to do.
    pub(super) fn has_waiting_instances(&self, start: usize, scoped: bool) -> bool {
        let goals = self.instance_goals.get(start..).unwrap_or(&[]);
        !goals.iter().all(|id| self.txn.mvars.is_assigned(id))
            || !(scoped
                || (self.postponed_coercions.is_empty()
                    && self.postponed_fields.is_empty()
                    && self.postponed_substs.is_empty()))
    }

    pub(super) fn resolve_instances_from(
        &mut self,
        start: usize,
        scoped: bool,
        final_pass: bool,
    ) -> Result<(), NatDefinitionElabError> {
        if !self.has_waiting_instances(start, scoped) {
            return Ok(());
        }
        self.flush(false)?;
        let registry = self
            .registry_cache
            .read_with_scopes(&self.txn.env, &self.source_scope.instance_scopes)
            .map_err(registry_error)?;
        loop {
            let before = self.txn.mvars.assignments().len();
            let goals: Vec<MVarId> = self
                .instance_goals
                .get(start..)
                .unwrap_or(&[])
                .iter()
                .filter(|id| !self.txn.mvars.is_assigned(id))
                .cloned()
                .collect();
            for id in goals {
                self.tick()?;
                if self.txn.mvars.is_assigned(&id) {
                    continue;
                }
                let seen = self.seen_by_search(&id)?;
                if seen.as_ref().is_some_and(|seen| self.still_waits(seen)) {
                    continue;
                }
                let mut trial = self.clone();
                let saved = trial.txn.lctx.clone();
                // An outer equation may itself need this dictionary's fields.
                // Candidate matching must solve only its own equations, not
                // demand the result of an as-yet unassigned dictionary. Retain
                // all suspended obligations and retry them after publication.
                let suspended = std::mem::take(&mut trial.equations);
                let result = trial.search_instance(id.clone(), &registry);
                self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
                match result {
                    Ok(SearchResult::Solved) => {
                        trial.txn.lctx = saved;
                        // Restore suspended equations without eagerly WHNF-unfolding
                        // their sides: `flush` invokes the unifier, whose quick bare-hole
                        // assignments preserve reducible type aliases (e.g. `ShareCommon.State`)
                        // while still reducing newly available dictionary projections.
                        trial.equations.extend(suspended);
                        *self = trial;
                        if !self.bound_metavars.is_empty() {
                            self.settle_bound_metavars()?;
                        }
                    }
                    Ok(SearchResult::Stuck) => {
                        self.txn.adopt_checked_locals(&trial.txn);
                        self.synth_instance_cache = trial.synth_instance_cache;
                        if let Some(seen) = seen {
                            self.note_waiting(seen, &registry)?;
                        }
                    }
                    Ok(SearchResult::Failed) => {
                        self.txn.adopt_checked_locals(&trial.txn);
                        self.synth_instance_cache = trial.synth_instance_cache;
                        if !scoped {
                            self.failed_instance_search(&id)?;
                        }
                    }
                    Err(error) => return Err(error),
                }
            }
            // A failed/blocked candidate publishes no semantic state: only
            // its spent work survives. The pending equations have already been
            // flushed on entry (or after the previous successful round), so
            // retrying them here cannot make progress. In particular, repeated
            // blocked OfNat/HAdd goals must not exhaust the command budget
            // before the final default-instance phase becomes eligible.
            if self.txn.mvars.assignments().len() == before {
                if scoped {
                    break;
                }
                // As the pin's synthesis loop: resume postponed coercions at
                // the fixed point, and only then try a default instance.
                if self.resume_postponed_coercions()? {
                    self.flush(false)?;
                    continue;
                }
                if self.resume_postponed_fields()? {
                    self.flush(false)?;
                    continue;
                }
                if self.resume_postponed_substs()? {
                    self.flush(false)?;
                    continue;
                }
                if final_pass && self.resolve_default_instance(&registry)? {
                    // As after an ordinary answer: the default's assignments may decide
                    // suspended equations (`?β × ?γ =?= Nat × Nat`) that block other goals.
                    self.flush(false)?;
                    continue;
                }
                break;
            }
            // A selected dictionary may reveal dependent output types or
            // projections. Resume every retained equation after that progress;
            // skipping a redundant pass is not permission to drop obligations.
            self.flush(false)?;
        }
        if final_pass {
            // What is still open is refused as it was found, before any
            // instance goal it left unsolved is reported instead.
            self.finish_postponed_coercions()?;
            self.finish_postponed_fields()?;
            self.finish_postponed_substs()?;
        }
        if final_pass
            && let Some(id) = self
                .instance_goals
                .iter()
                .find(|id| !self.txn.mvars.is_assigned(id))
                .cloned()
        {
            let mut problem = self.instance_synthesis_failure(&id)?;
            if let NatDefinitionElabError::Inference(
                SourceInferenceError::InstanceSynthesisRequired(Some(diagnostic)),
            ) = &mut problem
            {
                diagnostic.waiting = true;
            }
            return Err(problem);
        }
        Ok(())
    }

    /// Field notation needs a concrete receiver type before method lookup.
    /// Match `synthesizeSyntheticMVarsUsingDefault` in the pin: use defaults
    /// after ordinary synthesis, while postponing unrelated instance goals.
    pub(super) fn resolve_instances_with_defaults(&mut self) -> Result<(), NatDefinitionElabError> {
        self.resolve_instances(false)?;
        if self
            .instance_goals
            .iter()
            .all(|id| self.txn.mvars.is_assigned(id))
        {
            return Ok(());
        }
        let registry = self
            .registry_cache
            .read_with_scopes(&self.txn.env, &self.source_scope.instance_scopes)
            .map_err(registry_error)?;
        while self.resolve_default_instance(&registry)? {
            // The final default may solve every instance goal, making ordinary
            // synthesis return immediately. Its assignments still unblock
            // retained typing equations, including a method's receiver type.
            self.flush(false)?;
            self.resolve_instances(false)?;
        }
        Ok(())
    }

    /// The defaults that decide the type of a loop's collection, before the loop's body is
    /// checked against its element type. Every other numeral waits for the body, which may still
    /// decide it: after `let mut sum := 0`, the loop over a `List Int` makes `sum` an `Int`. The
    /// pin's `elabDoFor` (Lean/Elab/BuiltinDo/For.lean) applies no default at this point at all.
    pub(super) fn resolve_collection_defaults(
        &mut self,
        type_: &Expr,
    ) -> Result<(), NatDefinitionElabError> {
        self.resolve_instances(false)?;
        loop {
            let deciding = self.goals_deciding(type_)?;
            if deciding.is_empty() {
                break;
            }
            let all = std::mem::replace(&mut self.instance_goals, deciding);
            let resolved = self.resolve_next_default_instance();
            // A default leaves its own instance arguments behind as new goals.
            for id in std::mem::replace(&mut self.instance_goals, all) {
                if !self.instance_goals.contains(&id) {
                    self.instance_goals.push(id);
                }
            }
            if !resolved? {
                break;
            }
            self.flush(false)?;
            self.resolve_instances(false)?;
        }
        if self.instantiate(type_)?.has_expr_mvar() {
            // Only something outside the goals above can still decide the type.
            self.resolve_instances_with_defaults()?;
        }
        Ok(())
    }

    /// The open instance goals that share an undecided part with `type_`, directly or through one
    /// another, in their own order.
    fn goals_deciding(&mut self, type_: &Expr) -> Result<Vec<MVarId>, NatDefinitionElabError> {
        let mut reached = self.txn.mvars.collect_mvars(type_);
        let mut waiting = Vec::new();
        for id in self.instance_goals.clone() {
            self.tick()?;
            if self.txn.mvars.is_assigned(&id) {
                continue;
            }
            let decl = self
                .txn
                .mvars
                .get_decl(&id)
                .ok_or_else(|| failure(SourceInferenceError::Scope))?;
            let mut mentioned = self.txn.mvars.collect_mvars(&decl.type_);
            mentioned.insert(id);
            waiting.push(mentioned);
        }
        loop {
            let before = waiting.len();
            waiting.retain(|mentioned| {
                let apart = mentioned.is_disjoint(&reached);
                if !apart {
                    reached.extend(mentioned.iter().cloned());
                }
                apart
            });
            if waiting.len() == before {
                break;
            }
        }
        Ok(self
            .instance_goals
            .iter()
            .filter(|id| reached.contains(id) && !self.txn.mvars.is_assigned(id))
            .cloned()
            .collect())
    }

    /// Let the source worklist resume newly available arguments between
    /// defaults. A resumed callback may determine the carrier of another
    /// pending numeral, so defaulting all goals before resuming is too early.
    /// The caller first reaches ordinary synthesis's fixed point.
    pub(super) fn resolve_next_default_instance(&mut self) -> Result<bool, NatDefinitionElabError> {
        if self
            .instance_goals
            .iter()
            .all(|id| self.txn.mvars.is_assigned(id))
        {
            return Ok(false);
        }
        let registry = self
            .registry_cache
            .read_with_scopes(&self.txn.env, &self.source_scope.instance_scopes)
            .map_err(registry_error)?;
        self.resolve_default_instance(&registry)
    }

    /// Defaults are tried only after ordinary synthesis reaches a fixed point.
    /// Higher priorities run across all pending goals before any lower priority.
    /// Commit just one complete result, then rerun ordinary synthesis first.
    fn resolve_default_instance(
        &mut self,
        registry: &InstanceRegistry,
    ) -> Result<bool, NatDefinitionElabError> {
        let unassigned: Vec<MVarId> = self
            .instance_goals
            .iter()
            .filter(|id| !self.txn.mvars.is_assigned(id))
            .cloned()
            .collect();
        if unassigned.is_empty() {
            return Ok(false);
        }
        let defaults = self
            .registry_cache
            .read_defaults(&self.txn.env)
            .map_err(registry_error)?;
        for priority in default_priorities(&defaults) {
            for id in &unassigned {
                self.tick()?;
                if self.txn.mvars.is_assigned(id) {
                    continue;
                }
                let Some(class) = self.goal_class(id)? else {
                    continue;
                };
                if self.default_at_priority(id, &class, priority, registry, &defaults, 0)? {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// The class a pending instance goal asks for, if its type has a class head.
    fn goal_class(&mut self, id: &MVarId) -> Result<Option<Name>, NatDefinitionElabError> {
        let decl = self
            .txn
            .mvars
            .get_decl(id)
            .cloned()
            .ok_or_else(|| failure(SourceInferenceError::Scope))?;
        let mut probe = self.clone();
        probe.txn.lctx = decl.lctx;
        let target = probe.instance_type(&decl.type_);
        self.txn.budget.heartbeats_consumed = probe.txn.budget.heartbeats_consumed;
        Ok(result_head(&target?))
    }

    /// `synthesizeUsingDefaultPrio` (vendored Lean/Elab/SyntheticMVars.lean): the defaults of
    /// `priority` for this goal's class, in list order. The pin prepends each default
    /// registration and tries that list from its head (Meta/Instances.lean); `defaults::read`
    /// already orders rows by descending priority, then newest registration first, so the
    /// order is kept here: `Pow`'s `Pow α α` is tried before the older `instPowNat`.
    fn default_at_priority(
        &mut self,
        id: &MVarId,
        class: &Name,
        priority: u32,
        registry: &InstanceRegistry,
        defaults: &[crate::instances::defaults::DefaultInstance],
        depth: usize,
    ) -> Result<bool, NatDefinitionElabError> {
        for row in defaults {
            self.tick()?;
            if row.candidate.priority != priority || &row.class != class {
                continue;
            }
            if self.apply_default(id, &row.candidate.declaration, registry, defaults, depth)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// `synthesizeUsingDefaultInstance`, under `commitWhen`: apply the default to fresh holes,
    /// then `synthesizePending` its instance arguments. A default whose arguments do not all
    /// resolve now is rolled back and the next one is tried: `Pow α α` applies to `Pow Nat ?β`,
    /// but `HomogeneousPow Nat` has no instance, so `2 ^ 10` takes `instPowNat`.
    fn apply_default(
        &mut self,
        id: &MVarId,
        declaration: &Name,
        registry: &InstanceRegistry,
        defaults: &[crate::instances::defaults::DefaultInstance],
        depth: usize,
    ) -> Result<bool, NatDefinitionElabError> {
        let known: std::collections::HashSet<MVarId> =
            self.instance_goals.iter().cloned().collect();
        let mut trial = self.clone();
        let saved = trial.txn.lctx.clone();
        let suspended = std::mem::take(&mut trial.equations);
        // The pin compares the goal with the default under `withAssignableSyntheticOpaque`:
        // `refine (7 : ?_)` takes `Nat` for its hole.
        let asked = trial.txn.mvars.get_decl(id).map(|goal| goal.type_.clone());
        let apply =
            |trial: &mut Self| trial.search_instance_mode(id.clone(), registry, Some(declaration));
        let result = if trial.holds_synthetic_opaque(&asked)? {
            trial.assigning_synthetic_opaque(apply)
        } else {
            apply(&mut trial)
        };
        self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        if result? != SearchResult::Solved {
            self.synth_instance_cache = trial.synth_instance_cache;
            return Ok(false);
        }
        trial.txn.lctx = saved;
        trial.equations.extend(suspended);
        let pending = trial
            .instance_goals
            .iter()
            .filter(|goal| !known.contains(*goal) && !trial.txn.mvars.is_assigned(goal))
            .cloned()
            .collect();
        let settled = trial.synthesize_pending_arguments(pending, registry, defaults, depth);
        self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        let settled = match settled {
            Ok(settled) => settled,
            Err(error) if nonmatch(&error) => false,
            Err(error) => return Err(error),
        };
        if settled {
            *self = trial;
        } else {
            self.synth_instance_cache = trial.synth_instance_cache;
        }
        Ok(settled)
    }

    /// `synthesizePending`: ordinary synthesis to a fixed point, then one default for the first
    /// goal that takes one (`synthesizeSomeUsingDefault?`), until no goal is left. False when a
    /// goal takes neither. The nesting bound is this engine's own; past it the default is not
    /// applied, so a deeper chain is refused, never accepted.
    fn synthesize_pending_arguments(
        &mut self,
        mut pending: Vec<MVarId>,
        registry: &InstanceRegistry,
        defaults: &[crate::instances::defaults::DefaultInstance],
        depth: usize,
    ) -> Result<bool, NatDefinitionElabError> {
        const MAX_DEFAULT_NESTING: usize = 16;
        loop {
            loop {
                let count = pending.len();
                let mut blocked = Vec::new();
                for goal in pending {
                    self.tick()?;
                    if self.txn.mvars.is_assigned(&goal) {
                        continue;
                    }
                    let mut trial = self.clone();
                    let saved = trial.txn.lctx.clone();
                    let suspended = std::mem::take(&mut trial.equations);
                    let result = trial.search_instance(goal.clone(), registry);
                    self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
                    if result? == SearchResult::Solved {
                        trial.txn.lctx = saved;
                        trial.equations.extend(suspended);
                        *self = trial;
                    } else {
                        self.synth_instance_cache = trial.synth_instance_cache;
                        blocked.push(goal);
                    }
                }
                pending = blocked;
                if pending.is_empty() || pending.len() == count {
                    break;
                }
            }
            if pending.is_empty() {
                return Ok(true);
            }
            if depth >= MAX_DEFAULT_NESTING {
                return Ok(false);
            }
            let mut taken = None;
            'goals: for (index, goal) in pending.iter().enumerate() {
                let Some(class) = self.goal_class(goal)? else {
                    continue;
                };
                for priority in default_priorities(defaults) {
                    if self.default_at_priority(
                        goal,
                        &class,
                        priority,
                        registry,
                        defaults,
                        depth + 1,
                    )? {
                        taken = Some(index);
                        break 'goals;
                    }
                }
            }
            let Some(index) = taken else {
                return Ok(false);
            };
            pending.remove(index);
        }
    }

    /// Build a speculative frame. Unknown ordinary inputs block this goal;
    /// unknown output and semi-output parameters do not.
    fn prepare_instance_frame(
        &mut self,
        goal: MVarId,
        registry: &InstanceRegistry,
        default: Option<&Name>,
        erase_known_outputs: bool,
    ) -> Result<Option<PreparedFrameTarget>, NatDefinitionElabError> {
        let decl = self
            .txn
            .mvars
            .get_decl(&goal)
            .cloned()
            .ok_or_else(|| failure(SourceInferenceError::Scope))?;
        self.txn.lctx = decl.lctx;
        let mut target = self.instance_type(&decl.type_)?;
        let mut binders = Vec::new();
        while let ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = target.node()
        {
            self.tick()?;
            if binder_type.has_expr_mvar() {
                return Ok(None);
            }
            let id = FVarId(self.fresh_name()?);
            let body = self.substitute(body, &Expr::fvar(id.clone()))?;
            binders.push(
                self.txn
                    .lctx
                    .add_param(id, binder_name.clone(), binder_type.clone(), *binder_info)
                    .clone(),
            );
            target = self.instance_type(&body)?;
        }
        let Some(class) = result_head(&target).filter(|c| registry.is_class(c)) else {
            if target.has_expr_mvar() || target.has_level_mvar() {
                return Ok(None);
            }
            return Err(failure(SourceInferenceError::InvalidInstanceBinder));
        };
        let prepared = if default.is_some() {
            // Default application unifies the original goal, including known
            // outputs. Unlike ordinary synthesis, it can fix unknown inputs.
            parameters::PreparedTarget {
                target: target.clone(),
                expected: target.clone(),
                key: target,
                input_mvars: Vec::new(),
            }
        } else {
            let Some(prepared) =
                self.prepare_instance_target(&target, registry, erase_known_outputs)?
            else {
                return Ok(None);
            };
            prepared
        };
        Ok(Some(PreparedFrameTarget {
            goal,
            class,
            binders,
            prepared,
        }))
    }

    fn finish_instance_frame(
        &mut self,
        ready: PreparedFrameTarget,
        registry: &InstanceRegistry,
        ambient: &LocalContext,
        default: Option<&Name>,
    ) -> Result<Frame, NatDefinitionElabError> {
        let PreparedFrameTarget {
            goal,
            class,
            binders,
            prepared,
        } = ready;
        let mut candidates = Vec::new();
        // Lean tries the newest local instance before global registrations.
        let locals = self.txn.lctx.clone();
        for local in locals.decls().iter().rev() {
            // Target binders give candidate terms their scope, but do not
            // extend the local-instance population of this search. This also
            // holds for recursive prerequisites under those binders.
            if !ambient.contains(&local.id)
                || self.is_matrix_hypothesis(local)
                || self.excluded_local_instances.contains(&local.id)
                || (local.value.is_some() && self.is_matrix_input_column(&local.user_name))
            {
                continue;
            }
            let eligible = if local.binder_info == BinderInfo::InstImplicit {
                true
            } else {
                self.local_instance_class(&local.type_, registry)?
                    .is_some_and(|name| name == class)
            };
            if eligible {
                candidates.push(Candidate::Local(local.id.clone()));
            }
        }
        if let Some(default) = default {
            candidates = vec![Candidate::Global(default.clone())];
        } else {
            // The pin tries only the global instances its discrimination tree
            // returns for the goal (`getInstances`, vendored
            // Lean/Meta/SynthInstance.lean:201-240, bead fln-52qv), and in its
            // order (bead fln-vm35). A hole left uninstantiated only widens the query.
            let goal = self
                .txn
                .instantiate_expr(&prepared.target)
                .unwrap_or_else(|_| prepared.target.clone());
            candidates.extend(
                self.instance_search_index(registry)?
                    .narrow(
                        &self.txn.env,
                        &self.txn.lctx,
                        &goal,
                        registry.candidates(&class),
                    )
                    .into_iter()
                    .map(|row| Candidate::Global(row.declaration.clone())),
            );
        }
        // A universe-only unknown is still an open query. A later prerequisite
        // can rule out its first answer and require an alternative universe;
        // only fully ground queries may discard their remaining choices.
        let resumable = prepared.expected.has_expr_mvar() || prepared.expected.has_level_mvar();
        Ok(Frame {
            default_application: default.is_some(),
            resumable,
            replay_first: false,
            returned: false,
            goal,
            target: prepared.target,
            expected: prepared.expected,
            key: prepared.key,
            input_mvars: prepared.input_mvars,
            binders,
            base: Box::new(self.clone()),
            candidates,
            cursor: 0,
            chosen: None,
            children: Vec::new(),
            size: 0,
            parent_size: 0,
        })
    }

    fn instance_frame(
        &mut self,
        goal: MVarId,
        registry: &InstanceRegistry,
        ambient: &LocalContext,
        default: Option<&Name>,
        erase_known_outputs: bool,
    ) -> Result<Option<Frame>, NatDefinitionElabError> {
        let Some(ready) =
            self.prepare_instance_frame(goal, registry, default, erase_known_outputs)?
        else {
            return Ok(None);
        };
        Ok(Some(self.finish_instance_frame(
            ready, registry, ambient, default,
        )?))
    }

    fn expand_instance(
        &mut self,
        candidate: &Candidate,
        target: &Expr,
        default_application: bool,
        registry: &InstanceRegistry,
    ) -> Result<Option<Expansion>, NatDefinitionElabError> {
        let mut term = match candidate {
            Candidate::Local(id) => {
                let local = self
                    .txn
                    .lctx
                    .find(id)
                    .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                Typed {
                    value: Expr::fvar(id.clone()),
                    type_: local.type_.clone(),
                }
            }
            Candidate::Global(name) => self.constant(name)?,
        };
        let mut subgoals = Vec::new();
        let mut positions = Vec::new();
        let mut position = 0u32;
        loop {
            self.tick()?;
            term.type_ = self.whnf(&term.type_)?;
            let ExprNode::ForallE {
                binder_type,
                body,
                binder_info,
                ..
            } = term.type_.node()
            else {
                break;
            };
            let body = body.clone();
            let arg = if *binder_info == BinderInfo::InstImplicit {
                // These are search-internal binders, not source-owned goals.
                // The pin's getSubgoals creates ordinary assignable variables
                // for every binder, including dictionaries. Keeping them
                // opaque forces output preprocessing in prerequisites, losing
                // repeated-variable constraints before candidate selection.
                let arg = self.hole(binder_type.clone())?;
                let ExprNode::MVar { id } = arg.node() else {
                    unreachable!("fresh instance hole")
                };
                // Only tryResolve marks the [..] prerequisites. An ordinary
                // class-typed parameter below can also block a projection,
                // but that alone does not give it the stricter assignment rule.
                if !default_application {
                    self.txn.mvars.mark_instance_typed(id).map_err(|error| {
                        failure(SourceInferenceError::Unification(Box::new(
                            UnificationError::Metavariable(error),
                        )))
                    })?;
                }
                self.instance_goals.push(id.clone());
                subgoals.push(id.clone());
                positions.push(position);
                arg
            } else {
                let arg = self.hole(binder_type.clone())?;
                if let ExprNode::MVar { id } = arg.node()
                    && result_head(binder_type).is_some_and(|class| registry.is_class(&class))
                {
                    // Mirror `synthPendingImp` (`Lean/Meta/SynthInstance.lean:1382`):
                    // a non-opaque implicit class binder (such as `{inst : Applicative f}`
                    // in `LawfulApplicative.toLawfulFunctor`) can be synthesized on demand
                    // when a parent projection like `Applicative.toFunctor ?inst` blocks
                    // candidate-conclusion unification.
                    self.pending_synth_holes.insert(id.clone());
                }
                arg
            };
            term.type_ = self.substitute(&body, &arg)?;
            term.value = Expr::app(term.value, arg);
            position = position
                .checked_add(1)
                .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?;
        }
        let synth_order = if let Candidate::Global(name) = candidate {
            if let Some(index) = registry.local_instance_index(name) {
                Some(index.synth_order.as_slice())
            } else if let Some(parameters) = registry.imported_instance_parameters(name) {
                Some(parameters.synth_order.as_slice())
            } else {
                self.instance_search_index(registry)?
                    .native_synth_order(name)
            }
        } else {
            None
        };
        if let Some(synth_order) = synth_order {
            let mut ordered = Vec::with_capacity(subgoals.len());
            for index in synth_order {
                self.tick()?;
                let Some(slot) = positions.iter().position(|position| position == index) else {
                    // The registry already validated this saved order against
                    // the immutable declaration. A later irreducibility change
                    // can hide its original telescope from current reduction.
                    // This candidate then cannot apply; keep its stored model
                    // and let search try the next candidate in the same frame.
                    return Ok(None);
                };
                ordered.push(subgoals[slot].clone());
            }
            if ordered.len() != subgoals.len() {
                return Ok(None);
            }
            subgoals = ordered;
        }
        // An ordinary candidate is matched once, by the strict selection
        // equation below: the pin's resolution makes a single `isDefEq` of the
        // goal against the instance type at `instances` transparency (vendored
        // Lean/Meta/SynthInstance.lean `tryResolve`, :356; configured at :879).
        // A second, ordinary inference equation here was retried at
        // safe-definition transparency for every candidate that failed, so the
        // goal was re-normalized once per candidate. Against the pinned
        // Init.Core, `Decidable (2 + 2 = 4)` spent 14k-45k heartbeats on each of
        // 39 inapplicable `Decidable` instances and exhausted the budget before
        // reaching `instDecidableEqNat`.
        if default_application {
            self.constrain(&term.type_, target)?;
        }
        // The pin applies an explicitly registered default with ordinary
        // isDefEqGuarded transparency (SyntheticMVars.synthesizeUsingDefaultInstance),
        // then synthesizes its prerequisites using ordinary instance search.
        // Preserve alias inputs during normal selection; only this selected
        // default application may use safe-definition conversion.
        let result_type = term.type_;
        self.equations.push(if default_application {
            SourceEquation::default_instance(result_type.clone(), target.clone())
        } else {
            SourceEquation::selection(result_type.clone(), target.clone())
        });
        match self.flush(true) {
            Err(
                error @ NatDefinitionElabError::Inference(SourceInferenceError::Unification(_)),
            ) if !default_application
                && matches!(
                    &error,
                    NatDefinitionElabError::Inference(SourceInferenceError::Unification(reason))
                        if matches!(reason.as_ref(), UnificationError::Deferred(_))
                ) =>
            {
                if !self.first_order_instance_selection(&result_type, target, registry)? {
                    return Err(error);
                }
            }
            result => result?,
        }
        Ok(Some(Expansion {
            value: term.value,
            subgoals,
        }))
    }

    /// Resume the most recent successful prerequisite, descending through its
    /// own choices first. Its base retains earlier siblings but none of the
    /// abandoned branch's assignments, holes, constraints or local declarations.
    fn retry_instance_choice(
        &mut self,
        frames: &mut Vec<Frame>,
        history: &mut [Option<Frame>],
    ) -> Result<(), NatDefinitionElabError> {
        loop {
            self.tick()?;
            let Some(frame) = frames.last_mut() else {
                return Ok(());
            };
            if let Some(child) = frame.children.pop() {
                let child = history[child].take().expect("live instance choice");
                frame.size = child.parent_size;
                frames.push(child);
                continue;
            }
            frame.chosen = None;
            frame.size = 0;
            let spent = self.txn.budget.heartbeats_consumed;
            self.clone_from(&frame.base);
            self.txn.budget.heartbeats_consumed = spent;
            return Ok(());
        }
    }

    fn discard_instance_choices(
        &mut self,
        frame: Frame,
        history: &mut [Option<Frame>],
    ) -> Result<(), NatDefinitionElabError> {
        let mut pending = frame.children;
        while let Some(index) = pending.pop() {
            self.tick()?;
            if let Some(child) = history[index].take() {
                pending.extend(child.children);
            }
        }
        Ok(())
    }

    /// Close an answer over the target's telescope before assigning the
    /// original function-valued goal. Both search strategies use the pin's
    /// `mkLambdaFVars xs instVal (etaReduce := true)` rule; the fresh target
    /// locals never become ambient instances or escape into the assignment.
    fn close_instance_answer(
        &mut self,
        frame: &Frame,
        mut value: Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        for binder in frame.binders.iter().rev() {
            self.tick()?;
            let domain = self.instantiate(&binder.type_)?;
            value = value
                .abstract_fvar(&binder.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            let eta = match value.node() {
                ExprNode::App { f, a }
                    if matches!(a.node(), ExprNode::BVar { idx: 0 }) && !f.has_loose_bvar(0) =>
                {
                    Some(
                        f.subst_loose(0, &[Expr::sort(Level::zero())])
                            .map_err(|_| failure(SourceInferenceError::Scope))?,
                    )
                }
                _ => None,
            };
            value = match eta {
                Some(function) => function,
                None => Expr::lam(binder.user_name.clone(), domain, value, binder.binder_info),
            };
        }
        Ok(value)
    }

    fn assign_instance_answer(
        &mut self,
        frame: &Frame,
        value: Expr,
    ) -> Result<(), NatDefinitionElabError> {
        let class = result_head(&frame.target)
            .ok_or_else(|| failure(SourceInferenceError::InvalidInstanceBinder))?;
        self.txn
            .assign_mvar(
                frame.goal.clone(),
                value,
                AssignmentJustification::InstanceSearch { class_name: class },
            )
            .map(|_| ())
            .map_err(|error| {
                failure(SourceInferenceError::Unification(Box::new(
                    UnificationError::Metavariable(error),
                )))
            })
    }

    pub(super) fn search_instance(
        &mut self,
        root: MVarId,
        registry: &InstanceRegistry,
    ) -> Result<SearchResult, NatDefinitionElabError> {
        self.search_instance_mode(root, registry, None)
    }

    fn search_instance_mode(
        &mut self,
        root: MVarId,
        registry: &InstanceRegistry,
        default: Option<&Name>,
    ) -> Result<SearchResult, NatDefinitionElabError> {
        if default.is_none() {
            let base = self.clone();
            if let Some(result) = self.search_instances_tabled(root.clone(), registry)? {
                return Ok(result);
            }
            // Open answers and scope fragments not represented by the shared
            // table keep the bounded search below. No speculative assignment
            // or uncharged work survives a change of search strategy.
            let spent = self.txn.budget.heartbeats_consumed;
            *self = base;
            self.txn.budget.heartbeats_consumed = spent;
        }
        self.search_instance_depth_first(root, registry, default)
    }

    fn search_instance_depth_first(
        &mut self,
        root: MVarId,
        registry: &InstanceRegistry,
        default: Option<&Name>,
    ) -> Result<SearchResult, NatDefinitionElabError> {
        let decl = self
            .txn
            .mvars
            .get_decl(&root)
            .ok_or_else(|| failure(SourceInferenceError::Scope))?
            .clone();
        let ambient = decl.lctx;
        // The pin searches under `withNewMCtxDepth (allowLevelAssignments := true)`
        // (vendored Lean/Meta/SynthInstance.lean, `synthInstance?`): a universe hole of the goal or
        // of its local context may stay open in an answer, as `inst : Inhabited.{?u} α` answers
        // `Inhabited.{?u} α` for `{α} [Inhabited α]`, and is generalized with the declaration. Only a
        // hole the search itself opened and left unconstrained (an instance's unsolved universe)
        // leaves an answer open. The scope is read again at each answer, as unification may have
        // solved a goal hole by an instance's universe.
        let mut scope = vec![decl.type_];
        scope.extend(
            ambient
                .decls()
                .iter()
                .filter(|local| local.type_.has_level_mvar())
                .map(|local| local.type_.clone()),
        );
        let Some(first) = self.instance_frame(root, registry, &ambient, default, true)? else {
            return Ok(SearchResult::Stuck);
        };
        let caller_input_mvars: std::collections::HashSet<MVarId> =
            first.input_mvars.iter().cloned().collect();
        let mut frames = vec![first];
        let mut history = Vec::new();
        let mut attempts = 0usize;
        let mut table = table::GroundTable::default();
        while !frames.is_empty() {
            self.tick()?;
            let index = frames.len() - 1;
            if let Some(expansion) = &frames[index].chosen {
                let mut remaining = false;
                let mut ready = None;
                // A later prerequisite may infer the input that blocks an
                // earlier one. Rescan after each successful child, preserving
                // declaration order among ready goals. An all-blocked set is
                // a failed candidate, never permission to guess input values.
                for id in &expansion.subgoals {
                    self.tick()?;
                    if self.txn.mvars.is_assigned(id) {
                        continue;
                    }
                    remaining = true;
                    let mut trial = self.clone();
                    let child = trial.instance_frame(id.clone(), registry, &ambient, None, false);
                    self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
                    if let Some(child) = child? {
                        *self = trial;
                        ready = Some(child);
                        break;
                    }
                    // Drop speculative output holes and opened binders from
                    // blocked preparation, but retain every charged heartbeat.
                }
                if let Some(mut child) = ready {
                    child.parent_size = frames[index].size;
                    let mut cycle = false;
                    for ancestor in &frames {
                        if table::same_goal(self, ancestor, &child)? {
                            cycle = true;
                            break;
                        }
                    }
                    if cycle {
                        self.retry_instance_choice(&mut frames, &mut history)?;
                        continue;
                    }
                    if frames.len() >= MAX_SEARCH_DEPTH {
                        return Err(failure(SourceInferenceError::ResourceLimit));
                    }
                    match table.lookup(self, &child, &frames)? {
                        Some(table::Answer::Solved(value, size)) => {
                            self.assign_instance_answer(&child, value)?;
                            frames[index].size = frames[index].size.saturating_add(size);
                            child.size = size.saturating_sub(1);
                            if child.resumable {
                                child.replay_first = true;
                                child.returned = true;
                                frames[index].children.push(history.len());
                                history.push(Some(child));
                            }
                            continue;
                        }
                        Some(table::Answer::Exhausted) => {
                            self.retry_instance_choice(&mut frames, &mut history)?;
                            continue;
                        }
                        None => {}
                    }
                    frames.push(child);
                    continue;
                }
                if remaining {
                    // `synthesizeUsingDefaultInstance` (vendored Lean/Elab/SyntheticMVars.lean)
                    // assigns the goal to the default instance applied to fresh holes. Its
                    // blocked prerequisites are already instance goals here; `apply_default`
                    // then runs `synthesizePending` on them and rolls the default back unless
                    // each one resolves, by an instance or by another default.
                    if index == 0 && frames[0].default_application {
                        let value = self.instantiate(&expansion.value)?;
                        self.assign_instance_answer(&frames[0], value)?;
                        return Ok(SearchResult::Solved);
                    }
                    // `SizeOf (List ?α)` from `[SizeOf α]` waits for `?α`. A lower-priority
                    // instance would answer it wrongly: `instSizeOfDefault` fits every type.
                    if let Some(unknowns) = (!caller_input_mvars.is_empty())
                        .then(|| self.caller_inputs_preserved(&caller_input_mvars))
                        .flatten()
                    {
                        let subgoals = expansion.subgoals.clone();
                        for id in &subgoals {
                            if !self.txn.mvars.is_assigned(id)
                                && self.instance_goal_waits_for(id, &unknowns, registry)?
                            {
                                return Ok(SearchResult::Stuck);
                            }
                        }
                    }
                    self.retry_instance_choice(&mut frames, &mut history)?;
                    continue;
                }
                if frames[index].size >= self.instance_max_result_size() {
                    self.retry_instance_choice(&mut frames, &mut history)?;
                    continue;
                }
                let mut value = self.instantiate(&expansion.value)?;
                // Judge the selected dictionary's type, as the tabled lane
                // does. The request can retain an unused deferred argument
                // even though the answer is fully known. Reconciliation below
                // still checks it against that original request. If bounded
                // reconstruction has no answer, retain the existing target path.
                let actual = self
                    .known_type(&value)?
                    .unwrap_or_else(|| frames[index].target.clone());
                let actual = self.instantiate(&actual)?;
                // Default application may also leave ordinary parameters open
                // when it has no remaining instance prerequisites. The pin
                // assigns this applied default before synthetic-mvar completion;
                // `apply_default` owns the transaction and checks all instance
                // obligations. Ordinary answers retain the closed-result gate.
                if index == 0
                    && frames[0].default_application
                    && (value.has_expr_mvar() || actual.has_expr_mvar())
                {
                    self.assign_instance_answer(&frames[0], value)?;
                    return Ok(SearchResult::Solved);
                }
                if value.has_expr_mvar() || actual.has_expr_mvar() {
                    let mut residual = self.txn.mvars.collect_mvars(&value);
                    residual.extend(self.txn.mvars.collect_mvars(&actual));
                    let allowed = if caller_input_mvars.is_empty() {
                        None
                    } else {
                        self.caller_inputs_preserved(&caller_input_mvars)
                    };
                    if allowed.is_none_or(|allowed| !residual.is_subset(&allowed)) {
                        self.retry_instance_choice(&mut frames, &mut history)?;
                        continue;
                    }
                }
                // Before reconciling erased outParam outputs with `expected`,
                // allow universe holes that appear in `actual` (at the root) or
                // in this prerequisite's `expected` type (which the parent's
                // reconciliation will unify with the outer goal's outParam
                // level, e.g. `OptionT.instMonadExceptOfPUnit.{u, v, w}`).
                // Reject any internal universe hole that neither `scope` nor
                // the frame's own type mentions.
                if value.has_level_mvar() || actual.has_level_mvar() {
                    let mut pre_allowed = self.level_holes(&scope)?;
                    if index == 0 {
                        pre_allowed.extend(self.level_holes(std::slice::from_ref(&actual))?);
                    } else {
                        pre_allowed.extend(
                            self.level_holes(std::slice::from_ref(&frames[index].expected))?,
                        );
                    }
                    if !self
                        .level_holes(&[value.clone(), actual.clone()])?
                        .is_subset(&pre_allowed)
                    {
                        self.retry_instance_choice(&mut frames, &mut history)?;
                        continue;
                    }
                }
                // Only the outer selection hides existing output values;
                // prerequisites preserve their original output constraints.
                // Reconcile a complete answer in this goal's own local scope.
                // A mismatch ends this goal; trying a lower-priority instance
                // here would silently turn outParam into semiOutParam.
                self.txn.lctx = frames[index].base.txn.lctx.clone();
                let expected = self.instantiate(&frames[index].expected)?;
                // SynthInstance.assignOutParams uses default transparency
                // after selection (including ordinary aliases such as Id or
                // OrderDual). Keep this equation mandatory even when ground;
                // candidate matching above remains abbreviation-only.
                match self.reconcile_instance_outputs(&frames[index], actual.clone(), expected) {
                    Ok(()) => {}
                    Err(error) if nonmatch(&error) => {
                        let failed = frames.pop().expect("current instance frame");
                        self.discard_instance_choices(failed, &mut history)?;
                        if frames.is_empty() {
                            return Ok(SearchResult::Failed);
                        }
                        self.retry_instance_choice(&mut frames, &mut history)?;
                        continue;
                    }
                    Err(error) => return Err(error),
                }
                value = self.instantiate(&value)?;
                if index == 0 && (value.has_level_mvar() || actual.has_level_mvar()) {
                    let actual = self.instantiate(&actual)?;
                    if !self
                        .level_holes(&[value.clone(), actual])?
                        .is_subset(&self.level_holes(&scope)?)
                    {
                        self.retry_instance_choice(&mut frames, &mut history)?;
                        continue;
                    }
                }
                value = self.close_instance_answer(&frames[index], value)?;
                if frames[index].replay_first {
                    frames[index].replay_first = false;
                    self.retry_instance_choice(&mut frames, &mut history)?;
                    continue;
                }
                self.assign_instance_answer(&frames[index], value.clone())?;
                if !frames[index].returned {
                    table.remember(self, &frames[index], &frames[..index], &value)?;
                }
                frames[index].returned = true;
                let complete = frames.pop().expect("completed instance frame");
                if let Some(parent) = frames.last_mut() {
                    parent.size = parent.size.saturating_add(complete.size.saturating_add(1));
                }
                if complete.resumable
                    && let Some(parent) = frames.last_mut()
                {
                    parent.children.push(history.len());
                    history.push(Some(complete));
                } else {
                    // A ground goal has a canonical first solution. Do not
                    // enumerate alternate dictionaries for already fixed inputs.
                    self.discard_instance_choices(complete, &mut history)?;
                }
                continue;
            }
            let frame = &mut frames[index];
            let Some(candidate) = frame.candidates.get(frame.cursor).cloned() else {
                let failed = frames.pop().expect("exhausted instance frame");
                table.exhausted(self, &failed, &frames)?;
                self.discard_instance_choices(failed, &mut history)?;
                if frames.is_empty() {
                    return Ok(if caller_input_mvars.is_empty() {
                        SearchResult::Failed
                    } else {
                        SearchResult::Stuck
                    });
                }
                self.retry_instance_choice(&mut frames, &mut history)?;
                continue;
            };
            frame.cursor += 1;
            attempts += 1;
            if attempts > MAX_CANDIDATE_ATTEMPTS {
                return Err(failure(SourceInferenceError::ResourceLimit));
            }
            let spent = self.txn.budget.heartbeats_consumed;
            self.clone_from(&frame.base);
            self.txn.budget.heartbeats_consumed = spent;
            match self.expand_instance(
                &candidate,
                &frame.target,
                frame.default_application,
                registry,
            ) {
                // The candidate fits only by fixing one of the caller's unknowns. The pin
                // searches with `isDefEqStuckEx` (`synthInstanceConfig`, Lean/Meta/
                // SynthInstance.lean) and the caller's holes read-only, so this comparison
                // throws there: the whole search stops and is retried once the caller
                // knows more. Trying the next candidate instead can also run forever, as
                // `Decidable ?p` from `Decidable (¬ ?p)` does.
                Ok(Some(_expansion))
                    if !frame.default_application
                        && !caller_input_mvars.is_empty()
                        && self.caller_inputs_preserved(&caller_input_mvars).is_none() =>
                {
                    return Ok(SearchResult::Stuck);
                }
                Ok(expansion) => frame.chosen = expansion,
                Err(error) if nonmatch(&error) => {}
                Err(error) => return Err(error),
            }
        }
        Ok(SearchResult::Solved)
    }

    /// Check that every caller expression metavariable from a constructor-headed
    /// input argument (e.g. `?α` in `ForM m (Option ?α) α`) stayed unconstrained:
    /// each must still instantiate to a bare, distinct unassigned metavariable
    /// (allowing harmless aliasing to a fresh candidate/output hole, while
    /// rejecting concrete specialization like `?α := Nat` or identifying two
    /// distinct caller inputs). Returns the live alias set when preserved.
    fn caller_inputs_preserved(
        &self,
        caller_input_mvars: &std::collections::HashSet<MVarId>,
    ) -> Option<std::collections::HashSet<MVarId>> {
        let mut aliases = std::collections::HashSet::with_capacity(caller_input_mvars.len());
        for id in caller_input_mvars {
            let current = self.txn.mvars.instantiate(&Expr::mvar(id.clone()));
            let ExprNode::MVar { id: alias } = current.node() else {
                return None;
            };
            if !aliases.insert(alias.clone()) {
                return None;
            }
        }
        Some(aliases)
    }
}
