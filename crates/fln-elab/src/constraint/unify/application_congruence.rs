//! The metavariable case of the pin's `tryHeuristic`/`unfoldBothDefEq`
//! (`Lean/Meta/ExprDefEq.lean`). Try the arguments of two applications of the
//! same definition before unfolding that definition. This is a reversible
//! guess, never an injectivity rule: a failed guess resumes ordinary delta.
use super::*;
use fln_core::expr::BinderInfo;

// Nested argument comparisons can expose further definition applications.
// At this depth the optional heuristic yields to the ordinary worklist rather
// than growing the Rust stack with the expression's unbounded nesting depth.
pub(super) const MAX_CONGRUENCE_DEPTH: u8 = 16;

pub(super) enum CongruenceResult {
    Solved,
    Refused { made_assignments: bool },
}

#[derive(PartialEq, Eq)]
enum RigidSortHead {
    Sort,
    Forall,
    Induct(Name),
    FVar(FVarId),
}

/// Preserve binder order within each pass. Adjacent equations at one
/// transparency share a worklist, so they can unblock each other.
pub(super) struct ArgumentGroup {
    bump: bool,
    equations: Vec<Equation>,
}

impl ArgumentGroup {
    pub(super) fn single(equation: Equation) -> Self {
        Self {
            bump: false,
            equations: vec![equation],
        }
    }

    fn push(groups: &mut Vec<Self>, bump: bool, equation: Equation) {
        if let Some(group) = groups.last_mut()
            && group.bump == bump
        {
            group.equations.push(equation);
        } else {
            groups.push(Self {
                bump,
                equations: vec![equation],
            });
        }
    }
}

/// The pin's `withImplicitConfig` restores these reductions when comparing
/// instance arguments and their types. `zetaUnused` retains the caller's setting.
fn enable_implicit_reductions(budget: &mut UnificationBudget) {
    budget.beta = true;
    budget.iota = true;
    budget.zeta = true;
    budget.zeta_have = true;
    budget.zeta_delta = true;
    budget.proj = true;
}

impl Engine<'_> {
    pub(super) fn try_definition_congruence(
        &mut self,
        left: &Expr,
        right: &Expr,
        locals: &LocalContext,
        outer_pending: &mut VecDeque<Equation>,
    ) -> Result<bool, UnificationError> {
        if self.budget.transparency != UnificationTransparency::Default {
            return Ok(false);
        }
        self.try_shared_head_congruence(left, right, locals, outer_pending)
    }

    /// The pin's `isNonTrivialRegular` (`Lean/Meta/ExprDefEq.lean:1570-1628`):
    /// a `Regular(d)` definition with height > 2, or with a non-simple body
    /// (such as a typeclass instance or non-alias function), is worth comparing
    /// by arguments even when both sides are ground.
    fn is_non_trivial_regular(
        hints: ReducibilityHints,
        value: &Expr,
        meter: &mut Meter<'_>,
    ) -> Result<bool, UnificationError> {
        let ReducibilityHints::Regular(height) = hints else {
            return Ok(false);
        };
        if height > 2 {
            return Ok(true);
        }
        let mut cursor = value;
        loop {
            meter.tick()?;
            match cursor.node() {
                ExprNode::MData { expr, .. } | ExprNode::Lam { body: expr, .. } => cursor = expr,
                _ => break,
            }
        }
        let mut stack = vec![cursor];
        while let Some(node) = stack.pop() {
            meter.tick()?;
            match node.node() {
                ExprNode::BVar { .. }
                | ExprNode::Sort { .. }
                | ExprNode::Lit { .. }
                | ExprNode::FVar { .. }
                | ExprNode::MVar { .. } => {}
                ExprNode::App { f, a } => {
                    stack.push(a);
                    stack.push(f);
                }
                ExprNode::Proj { expr, .. } | ExprNode::MData { expr, .. } => {
                    stack.push(expr);
                }
                ExprNode::Lam { .. }
                | ExprNode::LetE { .. }
                | ExprNode::ForallE { .. }
                | ExprNode::Const { .. } => return Ok(true),
            }
        }
        Ok(false)
    }

    /// The pin's same-head heuristic without its transparency gate: compare
    /// the arguments, then the universe levels, of two applications of one
    /// unfoldable definition, in a trial that commits only a complete solution
    /// (with assignable-mvar level equations deferred onto `outer_pending`, as
    /// at Lean's `postponeIsLevelDefEq`).
    pub(super) fn try_shared_head_congruence(
        &mut self,
        left: &Expr,
        right: &Expr,
        locals: &LocalContext,
        outer_pending: &mut VecDeque<Equation>,
    ) -> Result<bool, UnificationError> {
        if self.congruence_depth >= MAX_CONGRUENCE_DEPTH {
            self.hit_congruence_depth_limit = true;
            return Ok(false);
        }
        let (left_head, left_arguments) = self.congruence_spine(left)?;
        let (right_head, right_arguments) = self.congruence_spine(right)?;
        if left_arguments.is_empty() || left_arguments.len() != right_arguments.len() {
            return Ok(false);
        }
        let (
            ExprNode::Const { name, levels },
            ExprNode::Const {
                name: right_name,
                levels: right_levels,
            },
        ) = (left_head.node(), right_head.node())
        else {
            return Ok(false);
        };
        if name != right_name || levels.len() != right_levels.len() {
            return Ok(false);
        }
        let Some(ConstantInfo::Defn(definition)) = self.work.env.find(name) else {
            return Ok(false);
        };
        // At `Abbreviations` transparency (`simp`/`rw`), `whnf_for_comparison`
        // only unfolds `can_unfold` (reducible) definitions; non-reducible
        // heads proceed directly to `try_implicit_arg_congruence` without
        // paying a redundant speculative pass here. At `Instances`/`Implicit`/
        // `Default`, semireducible class projections (`Applicative.toPure`,
        // `Monad.toApplicative`, `Monad.toBind`) can still unfold via
        // `projects_instances`, so every non-`Irreducible` definition must try
        // shared-head congruence before `whnf_for_comparison` destroys it.
        let eligible = if self.budget.transparency == UnificationTransparency::Abbreviations {
            self.budget
                .transparency
                .can_unfold(&self.work.env, name, definition.hints)
                .map_err(UnificationError::Reducibility)?
        } else {
            crate::reducibility::table(&self.work.env)
                .map_err(UnificationError::Reducibility)?
                .status(name)
                != crate::reducibility::Reducibility::Irreducible
        };
        if definition.safety != DefinitionSafety::Safe
            || definition.base.level_params.len() != levels.len()
            || !eligible
        {
            return Ok(false);
        }
        let has_mvar = left.has_expr_mvar()
            || right.has_expr_mvar()
            || left.has_level_mvar()
            || right.has_level_mvar();
        let try_regular = has_mvar
            || crate::source::matcher::journal::matcher_shaped(name)
            || Self::is_non_trivial_regular(definition.hints, &definition.value, &mut self.meter)?;

        // Arguments precede universe levels, as at the pin. An early rigid
        // argument can fix the type of a later argument or universe equation.
        // Inspect binders before delta erases them. In particular, comparing
        // two instHAdd applications may require .implicit for their dictionaries
        // even though the enclosing query runs at .instances.
        let binders = if self.budget.transparency == UnificationTransparency::Instances {
            self.congruence_binders(name, left_arguments.len())?
        } else {
            Vec::new()
        };
        // Even an abbreviation can have an implicit dictionary argument.
        // Delta would discard the binder and compare it at the outer mode.
        if !try_regular && binders.iter().all(|(info, _)| *info == BinderInfo::Default) {
            return Ok(false);
        }
        let mut first = Vec::new();
        let mut implicit = Vec::new();
        for (i, (left, right)) in left_arguments.into_iter().zip(right_arguments).enumerate() {
            self.meter.node()?;
            if self.same_up_to_assignment(&left, &right)? {
                continue;
            }
            if !has_mvar {
                let binder = binders.get(i).map(|(info, _)| info);
                let bump = !matches!(binder, None | Some(BinderInfo::Default))
                    && (binder == Some(&BinderInfo::InstImplicit)
                        || self.work.options.is_empty()
                        || self.work.options.get_bool(
                            &Name::from_components(["backward", "isDefEq", "implicitBump"]),
                            true,
                        ));
                let target = if matches!(binder, None | Some(BinderInfo::Default)) {
                    &mut first
                } else {
                    &mut implicit
                };
                target.push(ArgumentGroup {
                    bump,
                    equations: vec![(left, right, locals.clone())],
                });
            } else {
                self.queue_argument(
                    binders.get(i).map(|(info, _)| info),
                    (left, right, locals.clone()),
                    &mut first,
                    &mut implicit,
                );
            }
        }
        for (left, right) in levels.iter().zip(right_levels) {
            self.meter.node()?;
            let equation = (
                Expr::sort(left.clone()),
                Expr::sort(right.clone()),
                locals.clone(),
            );
            ArgumentGroup::push(&mut first, false, equation);
        }
        first.extend(implicit);
        // At `instances` transparency (or on ground pairs, where no assignment
        // can advance generation) this rung precedes the unfolding path it falls
        // back to; a refused trial must abort at its first unsettled argument.
        let fail_fast = self.budget.transparency.projects_instances() || !has_mvar;
        let defer_levels = self.budget.max_assignments > 0 && has_mvar;
        let mut deferred_levels = Vec::new();
        let solved = matches!(
            self.try_congruence_equations_inner(
                &[],
                &first,
                fail_fast,
                true,
                defer_levels.then_some(&mut deferred_levels),
                false,
            )?,
            CongruenceResult::Solved
        );
        if solved {
            for equation in deferred_levels {
                outer_pending.push_back(equation);
            }
        }
        Ok(solved)
    }

    fn congruence_binders(
        &mut self,
        name: &Name,
        arity: usize,
    ) -> Result<Vec<(BinderInfo, bool)>, UnificationError> {
        let Some(constant) = self.work.env.find(name) else {
            return Ok(Vec::new());
        };
        let mut binders = Vec::with_capacity(arity);
        let mut cursor = &constant.constant_val().type_;
        while binders.len() < arity {
            self.meter.node()?;
            match cursor.node() {
                ExprNode::MData { expr, .. } => cursor = expr,
                ExprNode::ForallE {
                    binder_type,
                    binder_info,
                    body,
                    ..
                } => {
                    let mut dom = binder_type;
                    while let ExprNode::MData { expr, .. } = dom.node() {
                        dom = expr;
                    }
                    let is_sort = matches!(dom.node(), ExprNode::Sort { .. });
                    binders.push((*binder_info, is_sort));
                    cursor = body;
                }
                _ => break,
            }
        }
        Ok(binders)
    }

    /// Rigid head of a `Sort`-typed argument (e.g. `{α : Sort u}` on `Exists`/`Eq`).
    /// Two distinct rigid type heads (`Sort`, `Forall`, saturated `Induct`, or
    /// non-let `FVar`) are never definitionally equal at any transparency, since
    /// `Sort`-typed terms are neither proofs nor unit-like values.
    fn rigid_sort_arg_head(
        &mut self,
        expr: &Expr,
        locals: &LocalContext,
    ) -> Result<Option<RigidSortHead>, UnificationError> {
        let mut head = expr;
        let mut arity = 0usize;
        loop {
            self.meter.tick()?;
            match head.node() {
                ExprNode::App { f, .. } => {
                    arity += 1;
                    head = f;
                }
                ExprNode::MData { expr, .. } => head = expr,
                _ => break,
            }
        }
        match head.node() {
            ExprNode::Sort { .. } if arity == 0 => Ok(Some(RigidSortHead::Sort)),
            ExprNode::ForallE { .. } if arity == 0 => Ok(Some(RigidSortHead::Forall)),
            ExprNode::FVar { id } if arity == 0 => {
                if locals.find(id).is_some_and(|local| local.value.is_none()) {
                    Ok(Some(RigidSortHead::FVar(id.clone())))
                } else {
                    Ok(None)
                }
            }
            ExprNode::Const { name, levels } => {
                let Some(ConstantInfo::Induct(family)) = self.work.env.find(name) else {
                    return Ok(None);
                };
                if !family.is_unsafe
                    && levels.len() == family.base.level_params.len()
                    && arity == (family.num_params as usize) + (family.num_indices as usize)
                {
                    Ok(Some(RigidSortHead::Induct(name.clone())))
                } else {
                    Ok(None)
                }
            }
            _ => Ok(None),
        }
    }

    fn queue_argument(
        &self,
        binder: Option<&BinderInfo>,
        equation: Equation,
        first: &mut Vec<ArgumentGroup>,
        implicit: &mut Vec<ArgumentGroup>,
    ) {
        if matches!(binder, None | Some(BinderInfo::Default)) {
            ArgumentGroup::push(first, false, equation);
            return;
        }
        let bare_assignable = |expr: &Expr| {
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
        // A bare hole is solved early, but a fallback to synthesis can
        // require comparing its replacement at this implicit position.
        // The [..] annotation, not the class of the argument, forces a bump.
        let early = bare_assignable(&equation.0) || bare_assignable(&equation.1);
        let bump = binder == Some(&BinderInfo::InstImplicit)
            || self.work.options.is_empty()
            || self.work.options.get_bool(
                &Name::from_components(["backward", "isDefEq", "implicitBump"]),
                true,
            );
        ArgumentGroup::push(if early { first } else { implicit }, bump, equation);
    }

    /// With the pin's default `backward.isDefEq.implicitBump`, all implicit
    /// binder kinds get at least `.implicit` when comparing arguments.
    /// Explicit arguments stay at the caller's transparency (ExprDefEq.lean).
    pub(super) fn try_implicit_arg_congruence(
        &mut self,
        left: &Expr,
        right: &Expr,
        locals: &LocalContext,
        outer_pending: &mut VecDeque<Equation>,
    ) -> Result<Option<CongruenceResult>, UnificationError> {
        if !matches!(
            self.budget.transparency,
            UnificationTransparency::Abbreviations | UnificationTransparency::Instances
        ) {
            return Ok(None);
        }
        if self.congruence_depth >= MAX_CONGRUENCE_DEPTH {
            self.hit_congruence_depth_limit = true;
            return Ok(None);
        }
        let (left_head, left_arguments) = self.congruence_spine(left)?;
        let (right_head, right_arguments) = self.congruence_spine(right)?;
        if left_arguments.is_empty() || left_arguments.len() != right_arguments.len() {
            return Ok(None);
        }
        let (
            ExprNode::Const { name, levels },
            ExprNode::Const {
                name: right_name,
                levels: right_levels,
            },
        ) = (left_head.node(), right_head.node())
        else {
            return Ok(None);
        };
        if name != right_name || levels.len() != right_levels.len() {
            return Ok(None);
        }
        let binder_infos = self.congruence_binders(name, left_arguments.len())?;
        if binder_infos
            .iter()
            .all(|(info, _)| *info == BinderInfo::Default)
        {
            return Ok(None);
        }

        let mut first_pass = Vec::new();
        let mut implicit_pass = Vec::new();
        for (index, (lhs, rhs)) in left_arguments.into_iter().zip(right_arguments).enumerate() {
            self.meter.node()?;
            if self.same_up_to_assignment(&lhs, &rhs)? {
                continue;
            }
            if binder_infos.get(index).is_some_and(|(_, is_sort)| *is_sort) {
                let lhs_inst = if lhs.has_expr_mvar() {
                    self.instantiate(&lhs)?
                } else {
                    lhs.clone()
                };
                let rhs_inst = if rhs.has_expr_mvar() {
                    self.instantiate(&rhs)?
                } else {
                    rhs.clone()
                };
                if let (Some(left_rigid), Some(right_rigid)) = (
                    self.rigid_sort_arg_head(&lhs_inst, locals)?,
                    self.rigid_sort_arg_head(&rhs_inst, locals)?,
                ) && left_rigid != right_rigid
                {
                    return Ok(Some(CongruenceResult::Refused {
                        made_assignments: false,
                    }));
                }
            }
            self.queue_argument(
                binder_infos.get(index).map(|(info, _)| info),
                (lhs, rhs, locals.clone()),
                &mut first_pass,
                &mut implicit_pass,
            );
        }
        if implicit_pass.is_empty() && !first_pass.iter().any(|group| group.bump) {
            return Ok(None);
        }
        for (lhs, rhs) in levels.iter().zip(right_levels) {
            self.meter.node()?;
            let equation = (
                Expr::sort(lhs.clone()),
                Expr::sort(rhs.clone()),
                locals.clone(),
            );
            ArgumentGroup::push(&mut first_pass, false, equation);
        }

        let generation = self.generation();
        let mut deferred_levels = Vec::new();
        let defer_levels = self.budget.max_assignments > 0;
        if !first_pass.is_empty() {
            match self.try_congruence_equations_inner(
                &[],
                &first_pass,
                self.fail_fast,
                true,
                defer_levels.then_some(&mut deferred_levels),
                false,
            )? {
                CongruenceResult::Solved => {}
                refused @ CongruenceResult::Refused { .. } => return Ok(Some(refused)),
            }
        }
        if implicit_pass.is_empty() {
            outer_pending.extend(deferred_levels);
            return Ok(Some(CongruenceResult::Solved));
        }
        // `first_pass` already committed K1-checked assignments (e.g. carrier types
        // and explicit arguments) into `self`, so `implicit_pass` now sees them
        // while checking each group at its selected transparency. If `implicit_pass`
        // defers (e.g. waiting on a sibling outer equation), `self` keeps those
        // checked assignments and postpones the outer application for replay.
        let implicit_result = self.try_congruence_equations_inner(
            &[],
            &implicit_pass,
            self.fail_fast,
            true,
            defer_levels.then_some(&mut deferred_levels),
            false,
        );
        let outcome = match implicit_result? {
            CongruenceResult::Solved => {
                for equation in deferred_levels {
                    outer_pending.push_back(equation);
                }
                CongruenceResult::Solved
            }
            CongruenceResult::Refused { made_assignments } => CongruenceResult::Refused {
                made_assignments: made_assignments || self.generation() != generation,
            },
        };
        Ok(Some(outcome))
    }

    fn congruence_spine(&mut self, expr: &Expr) -> Result<(Expr, Vec<Expr>), UnificationError> {
        let mut head = expr;
        let mut arguments = Vec::new();
        while let ExprNode::App { f, a } = head.node() {
            self.meter.node()?;
            arguments.push(a.clone());
            head = f;
        }
        arguments.reverse();
        Ok((head.clone(), arguments))
    }

    pub(super) fn try_congruence_equations(
        &mut self,
        equations: &[Equation],
        fail_fast: bool,
        allow_pending: bool,
    ) -> Result<CongruenceResult, UnificationError> {
        self.try_congruence_equations_inner(equations, &[], fail_fast, allow_pending, None, false)
    }

    pub(super) fn try_congruence_equations_inner(
        &mut self,
        equations: &[Equation],
        groups: &[ArgumentGroup],
        fail_fast: bool,
        allow_pending: bool,
        deferred_levels_out: Option<&mut Vec<Equation>>,
        defer_checks_if_nested: bool,
    ) -> Result<CongruenceResult, UnificationError> {
        // In-place speculative trial with O(delta) undo trails: only mutations
        // actually performed inside this trial are rolled back and metered,
        // avoiding O(mvars.len() + universes.len()) cloning per congruence call.
        self.meter.node()?;
        let saved_constraints = if self.work.constraints.is_empty() {
            None
        } else {
            for _ in 0..self.work.constraints.len() {
                self.meter.node()?;
            }
            Some(self.work.constraints.clone())
        };
        let generation = self.generation();
        let mvar_mark = self.work.mvars.begin_trial();
        let uvar_mark = self.work.universes.begin_trial();
        let reserved_mark = self.reserved_trail.len();
        let checked_mark = self.checked_trail.len();
        let saved_assigned = self.assigned.len();
        let saved_assigned_levels = self.assigned_levels.len();
        let saved_residuals = self.residuals.len();
        let saved_awakened = self.awakened.len();
        let saved_next_local = self.next_local;
        let saved_nat_literals_valid = self.nat_literals_valid;
        let saved_nat_sub_model_valid = self.nat_sub_model_valid;
        let saved_fail_fast = self.fail_fast;
        let saved_defer_checks = self.defer_congruence_checks;
        // Same-head definition congruence mirrors the pin's `checkpointDefEq`
        // around `isDefEqArgs` (`Lean/Meta/ExprDefEq.lean:1510-1512`), where
        // `synthPending` can discharge an instance hole whose carrier an earlier
        // argument just fixed (e.g. `Nat.succ 3 =?= @OfNat.ofNat ?α 4 ?inst`
        // after `?α := Nat`). Record-eta and first-order trials pass
        // `allow_pending = false` so failed probes do not pre-ask the owner.
        let subtrial_pending = if allow_pending {
            self.pending.take_for_subtrial()
        } else {
            pending::PendingState::new(None, u64::MAX)
        };
        let saved_pending = std::mem::replace(&mut self.pending, subtrial_pending);
        let saved_postponed_levels = std::mem::replace(
            &mut self.postponed_levels,
            deferred_levels_out.is_some().then(Vec::new),
        );
        let saved_hit_depth_limit = std::mem::replace(&mut self.hit_congruence_depth_limit, false);
        self.congruence_depth += 1;
        self.fail_fast = saved_fail_fast || fail_fast;
        self.defer_congruence_checks = true;

        // A speculative same-definition comparison must roll back *both*
        // phases if an implicit argument refuses. Restore the caller's budget
        // before handling any result, including cancellation or exhaustion.
        let mut failed_ground_eq = None;
        let mut result = if equations.is_empty() {
            Ok(())
        } else {
            let r = self.solve(equations, &[], &[]);
            if equations.len() == 1
                && matches!(
                    &r,
                    Err(UnificationError::Deferred(_) | UnificationError::NatOffsetMismatch)
                )
            {
                let (l, r_expr, loc) = &equations[0];
                failed_ground_eq = Some((
                    l.clone(),
                    r_expr.clone(),
                    loc.clone(),
                    self.ground_defeq_policy(),
                ));
            }
            r
        };
        for group in groups {
            if result.is_err() {
                break;
            }
            let saved_budget = self.budget;
            if group.bump {
                self.budget.transparency = UnificationTransparency::Implicit;
                enable_implicit_reductions(&mut self.budget);
            }
            result = self.solve(&group.equations, &[], &[]);
            if group.equations.len() == 1
                && matches!(
                    &result,
                    Err(UnificationError::Deferred(_) | UnificationError::NatOffsetMismatch)
                )
            {
                let (l, r_expr, loc) = &group.equations[0];
                failed_ground_eq = Some((
                    l.clone(),
                    r_expr.clone(),
                    loc.clone(),
                    self.ground_defeq_policy(),
                ));
            }
            self.budget = saved_budget;
        }
        self.defer_congruence_checks = saved_defer_checks;
        let has_deferred_levels = self
            .postponed_levels
            .as_ref()
            .is_some_and(|levels| !levels.is_empty());
        // When nested inside an enclosing trial (`saved_defer_checks`) and the
        // caller has no alternative unfolding branch to take on K1 rejection
        // (`defer_checks_if_nested`), leave newly added assignments unmarked so
        // the enclosing trial K1-validates them once if the whole trial succeeds,
        // avoiding redundant K1 checks inside trials that subsequently fail.
        let defer_to_enclosing = defer_checks_if_nested && saved_defer_checks;
        if result.is_ok() && !has_deferred_levels && !defer_to_enclosing {
            let to_check: Vec<MVarId> = self.assigned[saved_assigned..].to_vec();
            for id in to_check {
                if self.checked_assignments.contains(&id) {
                    continue;
                }
                if let Err(err) = self.check_assignment(&id) {
                    result = Err(err);
                    break;
                }
                self.mark_checked_assignment(id);
            }
        }

        self.congruence_depth -= 1;
        let subtrial_hit_depth_limit = self.hit_congruence_depth_limit;
        self.hit_congruence_depth_limit = saved_hit_depth_limit || subtrial_hit_depth_limit;
        self.fail_fast = saved_fail_fast;
        let mut used_pending = std::mem::replace(&mut self.pending, saved_pending);
        self.pending.restore_from_subtrial(&mut used_pending);
        let collected_levels =
            std::mem::replace(&mut self.postponed_levels, saved_postponed_levels);
        let made_assignments = self.generation() != generation;

        match result {
            Ok(()) => {
                self.work.mvars.commit_trial(mvar_mark);
                self.work.universes.commit_trial(uvar_mark);
                if self.congruence_depth == 0 {
                    self.reserved_trail.clear();
                    self.checked_trail.clear();
                }
                if let (Some(out), Some(levels)) = (deferred_levels_out, collected_levels) {
                    out.extend(levels);
                }
                Ok(CongruenceResult::Solved)
            }
            Err(error) => {
                let mut undone = self.work.mvars.rollback_trial(mvar_mark);
                undone += self.work.universes.rollback_trial(uvar_mark);
                if undone > 0 {
                    self.invalidate_eta_type_cache();
                }
                while self.reserved_trail.len() > reserved_mark {
                    if let Some(id) = self.reserved_trail.pop() {
                        self.reserved.remove(&id);
                        undone += 1;
                    }
                }
                while self.checked_trail.len() > checked_mark {
                    if let Some(id) = self.checked_trail.pop() {
                        self.checked_assignments.remove(&id);
                        undone += 1;
                    }
                }
                self.assigned.truncate(saved_assigned);
                self.assigned_levels.truncate(saved_assigned_levels);
                self.residuals.truncate(saved_residuals);
                self.awakened.truncate(saved_awakened);
                self.next_local = saved_next_local;
                self.nat_literals_valid = saved_nat_literals_valid;
                self.nat_sub_model_valid = saved_nat_sub_model_valid;
                if let Some(constraints) = saved_constraints {
                    self.work.constraints = constraints;
                }
                let recoverable = matches!(
                    &error,
                    UnificationError::Deferred(_)
                        | UnificationError::NatOffsetMismatch
                        | UnificationError::Metavariable(MetavarError::OccursCheckFailed { .. })
                ) || matches!(
                    &error,
                    UnificationError::AssignmentCheck { outcome, .. }
                        if matches!(&**outcome, Outcome::Complete(Verdict::Rejected { .. }))
                );
                if recoverable {
                    for _ in 0..undone {
                        self.meter.node()?;
                    }
                    if !subtrial_hit_depth_limit
                        && let Some((lhs, rhs, loc, policy)) = failed_ground_eq
                    {
                        self.remember_ground_refused(&lhs, &rhs, &loc, policy)?;
                    }
                    Ok(CongruenceResult::Refused { made_assignments })
                } else {
                    Err(error)
                }
            }
        }
    }

    /// Run a read-only (`max_assignments = 0`)
    /// definitional-equality check in-place without cloning `self.work.mvars`
    /// or `self.work.universes`, rolling back any scratch state afterwards.
    pub(super) fn try_frozen_query(
        &mut self,
        left: Expr,
        right: Expr,
        locals: LocalContext,
        transparency: UnificationTransparency,
    ) -> Result<bool, UnificationError> {
        self.meter.node()?;
        if self.congruence_depth >= MAX_CONGRUENCE_DEPTH {
            self.hit_congruence_depth_limit = true;
            return Ok(false);
        }
        let saved_budget = self.budget;
        let mut query_budget = self.budget;
        query_budget.transparency = transparency;
        // Only implicit and instance checks use withImplicitConfig. A closed
        // proof-type query at Default changes delta transparency alone, so
        // independent switches such as zeta_delta must survive the query.
        if matches!(
            transparency,
            UnificationTransparency::Implicit | UnificationTransparency::Instances
        ) {
            enable_implicit_reductions(&mut query_budget);
        }
        query_budget.max_assignments = 0;

        let saved_constraints = if self.work.constraints.is_empty() {
            None
        } else {
            for _ in 0..self.work.constraints.len() {
                self.meter.node()?;
            }
            Some(self.work.constraints.clone())
        };
        let mvar_mark = self.work.mvars.begin_trial();
        let uvar_mark = self.work.universes.begin_trial();
        let reserved_mark = self.reserved_trail.len();
        let saved_next_local = self.next_local;
        let saved_assigned = std::mem::take(&mut self.assigned);
        let saved_assigned_levels = std::mem::take(&mut self.assigned_levels);
        let saved_residuals = std::mem::take(&mut self.residuals);
        let saved_awakened = std::mem::take(&mut self.awakened);
        let saved_checked = std::mem::take(&mut self.checked_assignments);
        let saved_checked_trail = std::mem::take(&mut self.checked_trail);
        let saved_fail_fast = self.fail_fast;
        let saved_first_order = self.first_order_trial;
        let saved_pending = std::mem::replace(
            &mut self.pending,
            pending::PendingState::new(None, u64::MAX),
        );
        let saved_postponed_levels = self.postponed_levels.take();

        let saved_hit_depth_limit = std::mem::replace(&mut self.hit_congruence_depth_limit, false);
        let query_policy = {
            self.budget = query_budget;
            self.ground_defeq_policy()
        };
        self.fail_fast = false;
        self.first_order_trial = false;
        self.congruence_depth += 1;

        let result = self.solve(&[(left.clone(), right.clone(), locals.clone())], &[], &[]);

        self.congruence_depth -= 1;
        let subtrial_hit_depth_limit = self.hit_congruence_depth_limit;
        self.hit_congruence_depth_limit = saved_hit_depth_limit || subtrial_hit_depth_limit;
        self.budget = saved_budget;
        self.fail_fast = saved_fail_fast;
        self.first_order_trial = saved_first_order;
        self.pending = saved_pending;
        self.postponed_levels = saved_postponed_levels;
        let mut undone = self.work.mvars.rollback_trial(mvar_mark);
        undone += self.work.universes.rollback_trial(uvar_mark);
        if undone > 0 {
            self.invalidate_eta_type_cache();
        }
        while self.reserved_trail.len() > reserved_mark {
            if let Some(id) = self.reserved_trail.pop() {
                self.reserved.remove(&id);
                undone += 1;
            }
        }
        self.next_local = saved_next_local;
        self.assigned = saved_assigned;
        self.assigned_levels = saved_assigned_levels;
        self.residuals = saved_residuals;
        self.awakened = saved_awakened;
        self.checked_assignments = saved_checked;
        self.checked_trail = saved_checked_trail;
        if let Some(constraints) = saved_constraints {
            self.work.constraints = constraints;
        }

        match result {
            Ok(()) => {
                for _ in 0..undone {
                    self.meter.node()?;
                }
                Ok(true)
            }
            Err(UnificationError::Deferred(_)) | Err(UnificationError::NatOffsetMismatch) => {
                for _ in 0..undone {
                    self.meter.node()?;
                }
                if !subtrial_hit_depth_limit {
                    self.remember_ground_refused(&left, &right, &locals, query_policy)?;
                }
                Ok(false)
            }
            // This zero is the query's deliberate freeze, not exhaustion of
            // the caller's assignment allowance.
            Err(UnificationError::AssignmentLimit { limit: 0 })
            | Err(UnificationError::Metavariable(MetavarError::OccursCheckFailed { .. })) => {
                for _ in 0..undone {
                    self.meter.node()?;
                }
                Ok(false)
            }
            Err(error) => Err(error),
        }
    }

    /// Instance candidate selection may determine parameters of the
    /// prerequisite. Keep those assignments only if the types agree at
    /// exactly .instances, and restore the ambient mode even on exhaustion.
    pub(super) fn try_instance_type_equation(
        &mut self,
        equation: Equation,
    ) -> Result<bool, UnificationError> {
        if self.congruence_depth >= MAX_CONGRUENCE_DEPTH {
            self.hit_congruence_depth_limit = true;
            return Ok(false);
        }
        let saved_budget = self.budget;
        self.budget.transparency = UnificationTransparency::Instances;
        enable_implicit_reductions(&mut self.budget);
        let result = self.try_congruence_equations(&[equation], self.fail_fast, true);
        self.budget = saved_budget;
        Ok(matches!(result?, CongruenceResult::Solved))
    }

    /// The pin's respectTransparencyAtTypes (Lean/Meta/ExprDefEq.lean).
    /// Type inference itself still runs at least at Default.
    pub(super) fn assignment_transparency(&self) -> UnificationTransparency {
        let options = &self.work.options;
        if !options.is_empty() {
            let key = Name::from_components(["backward", "isDefEq", "respectTransparency"]);
            if !options.get_bool(&key, true) || !options.get_bool(&Name::str(key, "types"), true) {
                return self
                    .budget
                    .transparency
                    .max(UnificationTransparency::Default);
            }
        }
        self.budget
            .transparency
            .max(UnificationTransparency::Implicit)
    }

    /// Solve a non-instance metavariable's assignment-type equation
    /// (`mvarType =?= vType`) under the pin's `checkTypesAndAssign` with
    /// default `backward.isDefEq.respectTransparency.types := true`
    /// (`withImplicitConfig`, `withAtLeastTransparency .implicit`, vendored
    /// `Lean/Meta/ExprDefEq.lean:666-675`). Commits only on a complete
    /// solution, forwarding any deferred level equations to `outer_pending`;
    /// otherwise rolls back cleanly so the caller can retain the equation.
    pub(super) fn try_assignment_type_equation(
        &mut self,
        equation: &Equation,
        outer_pending: &mut VecDeque<Equation>,
    ) -> Result<bool, UnificationError> {
        if self.congruence_depth >= MAX_CONGRUENCE_DEPTH {
            self.hit_congruence_depth_limit = true;
            return Ok(false);
        }
        let saved_budget = self.budget;
        self.budget.transparency = self.assignment_transparency();
        enable_implicit_reductions(&mut self.budget);
        let defer_levels = self.budget.max_assignments > 0;
        let mut deferred_levels = Vec::new();
        let result = self.try_congruence_equations_inner(
            std::slice::from_ref(equation),
            &[],
            self.fail_fast,
            true,
            defer_levels.then_some(&mut deferred_levels),
            true,
        );
        self.budget = saved_budget;
        let solved = matches!(result?, CongruenceResult::Solved);
        if solved {
            for level_eq in deferred_levels {
                outer_pending.push_back(level_eq);
            }
        }
        Ok(solved)
    }
}
