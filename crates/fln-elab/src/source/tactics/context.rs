//! Dependency-aware proof-context transformations. Reversion builds a new
//! telescope and applies its proof to the old locals; it never changes a local
//! variable's type or widens an existing metavariable's scope.
use super::*;
use std::collections::HashSet;

fn app<const N: usize>(head: Expr, arguments: [Expr; N]) -> Expr {
    arguments.into_iter().fold(head, Expr::app)
}

/// A named pattern binder can be a let alias of a private numeric matrix
/// column. A source let referring to another named binder is independent.
fn private_pattern_field<'a>(
    context: &'a LocalContext,
    local: &LocalDecl,
) -> Option<&'a LocalDecl> {
    let ExprNode::FVar { id } = local.value.as_ref()?.node() else {
        return None;
    };
    context.find(id).filter(|field| {
        field.user_name.parent().is_anonymous()
            && matches!(field.user_name.leaf_view(), LeafView::Num(_))
    })
}

impl Context {
    pub(super) fn generalization_locations(
        &mut self,
        syntax: &Syntax,
    ) -> Result<Vec<FVarId>, NatDefinitionElabError> {
        let Some(location) = self.rewrite_locations(syntax)? else {
            return Ok(Vec::new());
        };
        if location.all {
            // getLocalHyps includes shadowed hypotheses by identity.
            return Ok(self
                .txn
                .lctx
                .decls()
                .iter()
                .filter(|local| !self.is_matrix_hypothesis(local))
                .map(|local| local.id.clone())
                .collect());
        }
        location
            .hypotheses
            .into_iter()
            .map(|name| {
                self.txn
                    .lctx
                    .find_by_user_name(&name)
                    .filter(|local| !self.is_matrix_hypothesis(local))
                    .map(|local| local.id.clone())
                    .ok_or_else(|| failure(SourceInferenceError::UnknownConstant(name)))
            })
            .collect()
    }

    /// Lean.Meta.generalizeHyp reverts only selected hypotheses whose types
    /// contain a generalized expression, together with their dependents.
    /// The goal is always generalized, even with an explicit hypothesis location.
    pub(in crate::source) fn generalize_proof_terms(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        mut targets: Vec<(Name, Option<Name>, Typed)>,
        hypotheses: Vec<FVarId>,
    ) -> Result<(), NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        self.resolve_instances_with_defaults()?;
        self.flush(false)?;
        for (_, _, term) in &mut targets {
            self.tick()?;
            term.value = self.instantiate(&term.value)?;
            term.type_ = self.instantiate(&term.type_)?;
            self.require_resolved(&[term.value.clone(), term.type_.clone()])?;
        }
        let mut removed = HashSet::new();
        for id in hypotheses {
            self.tick()?;
            let ty = goal
                .lctx
                .find(&id)
                .ok_or_else(|| error(TacticError::InvalidGeneralization))?;
            let ty = self.instantiate(&ty.type_)?;
            for (_, _, term) in &targets {
                if self.kabstract_template(&ty, &term.value, &term.value)?.1 {
                    removed.insert(id);
                    break;
                }
            }
        }
        let (goal, reverted) = if removed.is_empty() {
            (goal, Vec::new())
        } else {
            let (child, reverted) = self.reverted_proof_goal(proof, goal, removed)?;
            // The original expressions are arguments to the universal theorem in
            // the reduced context. A reverted variable cannot be such an argument.
            let absent: HashSet<_> = reverted.iter().map(|local| local.id.clone()).collect();
            for (_, _, term) in &targets {
                if !self.elimination_reads(&term.value)?.is_disjoint(&absent)
                    || !self.elimination_reads(&term.type_)?.is_disjoint(&absent)
                {
                    return Err(error(TacticError::InvalidGeneralization));
                }
            }
            (child, reverted)
        };
        let (mut child, _) = self.generalize_targets(proof, goal, targets)?;
        for local in reverted {
            self.introduce_proof_binder(&mut child, local.user_name)?;
        }
        child.lctx = self.txn.lctx.clone();
        proof.work.push(Work::Goal(child));
        Ok(())
    }

    /// Return the fresh discriminant identity explicitly so elimination never
    /// has to recover it from a user name or consume a synthetic instruction.
    pub(super) fn generalized_proof_goal(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        name: Name,
        equality: Option<Name>,
        term: Typed,
    ) -> Result<(ProofGoal, FVarId), NatDefinitionElabError> {
        self.generalized_proof_goal_with(
            proof,
            goal,
            name,
            equality,
            term,
            |context, target, expression, marker| {
                context
                    .kabstract_template(target, expression, marker)
                    .map(|(target, _)| target)
            },
        )
    }

    /// Generalize a consumer-selected set of occurrences. `split` abstracts only matcher
    /// discriminants, while ordinary `generalize` abstracts every matching occurrence.
    /// Both paths check the complete universal statement and specialize it with the actual
    /// expression and reflexivity; a transformation never grants an unchecked equality.
    pub(super) fn generalized_proof_goal_with(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        name: Name,
        equality: Option<Name>,
        term: Typed,
        transform: impl FnOnce(&mut Self, &Expr, &Expr, &Expr) -> Result<Expr, NatDefinitionElabError>,
    ) -> Result<(ProofGoal, FVarId), NatDefinitionElabError> {
        self.generalized_proof_goal_with_eq(
            proof,
            goal,
            name,
            equality,
            term,
            |ctx, target, expr, marker, _| transform(ctx, target, expr, marker),
        )
    }

    pub(super) fn generalized_proof_goal_with_eq(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        name: Name,
        equality: Option<Name>,
        term: Typed,
        transform: impl FnOnce(
            &mut Self,
            &Expr,
            &Expr,
            &Expr,
            Option<&Expr>,
        ) -> Result<Expr, NatDefinitionElabError>,
    ) -> Result<(ProofGoal, FVarId), NatDefinitionElabError> {
        self.tick()?;
        if name.is_anonymous()
            || equality
                .as_ref()
                .is_some_and(|h| h.is_anonymous() || h == &name)
        {
            return Err(error(TacticError::InvalidGeneralization));
        }
        self.txn.lctx = goal.lctx.clone();
        // The pin elaborates the generalized term with `Tactic.elabTerm`, whose
        // `synthesizeSyntheticMVars (postpone := .no)` applies default instances:
        // `generalize 3 = x` generalizes `(3 : Nat)`.
        self.resolve_instances_with_defaults()?;
        self.flush(false)?;
        let expression = self.instantiate(&term.value)?;
        let domain = self.instantiate(&term.type_)?;
        let target = self.instantiate(&goal.target)?;
        self.require_resolved(&[expression.clone(), domain.clone()])?;
        let marker = FVarId(self.fresh_name()?);
        let eq_marker = equality
            .as_ref()
            .map(|_| self.fresh_name().map(FVarId))
            .transpose()?;
        let eq_marker_expr = eq_marker.as_ref().map(|id| Expr::fvar(id.clone()));
        let mut target = transform(
            self,
            &target,
            &expression,
            &Expr::fvar(marker.clone()),
            eq_marker_expr.as_ref(),
        )?;
        let mut reflexivity = None;
        if let Some(equality) = &equality {
            let sort = self
                .known_type(&domain)?
                .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
            let level = self.sort_level(&Typed {
                value: domain.clone(),
                type_: sort,
            })?;
            let equation = app(
                Expr::const_(Name::from_components(["Eq"]), vec![level.clone()]),
                [
                    domain.clone(),
                    expression.clone(),
                    Expr::fvar(marker.clone()),
                ],
            );
            let eq_body = match &eq_marker {
                Some(id) => target
                    .abstract_fvar(id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                None => target,
            };
            target = Expr::forall_e(equality.clone(), equation, eq_body, BinderInfo::Default);
            reflexivity = Some(app(
                Expr::const_(Name::from_components(["Eq", "refl"]), vec![level]),
                [domain.clone(), expression.clone()],
            ));
        }
        target = Expr::forall_e(
            name.clone(),
            domain,
            target
                .abstract_fvar(&marker, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
            BinderInfo::Default,
        );
        // Generalizing an index can invalidate the types of untouched terms.
        // Validate the entire new telescope before a speculative branch may
        // commit. Type reconstruction merely proposes a sort; K1 checks it.
        let sort = self
            .known_type(&target)?
            .ok_or_else(|| error(TacticError::InvalidGeneralization))?;
        let check = self.hole(sort)?;
        let mut budget = UnificationBudget::new(self.kernel);
        budget.transparency = UnificationTransparency::SafeDefinitions;
        let report = self
            .txn
            .unify(&check, &target, budget)
            .map_err(|reason| failure(SourceInferenceError::Unification(Box::new(reason))))?;
        assert!(report.awakened.is_empty(), "private source queue");
        let (root, mut child) = self.proof_goal(target.clone())?;
        self.inherit_goal_tag(&goal, &child);
        self.introduce_proof_binder(&mut child, name)?;
        let discriminant = child
            .introduced
            .last()
            .expect("generalized discriminant binder")
            .id
            .clone();
        if let Some(equality) = equality {
            self.introduce_proof_binder(&mut child, equality)?;
        }
        child.lctx = self.txn.lctx.clone();
        let mut value = Expr::app(
            Expr::bvar(0).expect("generalized theorem binder"),
            expression,
        );
        if let Some(reflexivity) = reflexivity {
            value = Expr::app(value, reflexivity);
        }
        // Retain the universal theorem's asserted type in the final term.
        // Otherwise beta reduction of its immediate application could discard
        // an ill-typed generic proof that only works at the original argument.
        let value = Expr::let_e(self.fresh_name()?, target, root, value, false);
        proof.work.push(Work::Close(goal, value));
        Ok((child, discriminant))
    }

    /// Preserve a visible let binder before weak-head normalization erases it.
    /// Reintroduced lets retain their values in both the context and final proof.
    pub(super) fn introduce_proof_binder(
        &mut self,
        goal: &mut ProofGoal,
        name: Name,
    ) -> Result<(), NatDefinitionElabError> {
        let mut target = self.instantiate(&goal.target)?;
        while let ExprNode::MData { expr, .. } = target.node() {
            self.tick()?;
            target = expr.clone();
        }
        if !matches!(target.node(), ExprNode::LetE { .. }) {
            target = self.whnf(&target)?;
        }
        let id = FVarId(self.fresh_name()?);
        match target.node() {
            ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                self.trace_introduced_name(&id, &name, binder_name);
                let next_target = self.substitute(body, &Expr::fvar(id.clone()))?;
                goal.target = self.head_beta(next_target)?;
                self.txn
                    .lctx
                    .add_param(id.clone(), name, binder_type.clone(), *binder_info);
            }
            ExprNode::LetE {
                decl_name: binder_name,
                type_,
                value,
                body,
                ..
            } => {
                self.trace_introduced_name(&id, &name, binder_name);
                let next_target = self.substitute(body, &Expr::fvar(id.clone()))?;
                goal.target = self.head_beta(next_target)?;
                self.txn
                    .lctx
                    .add_let(id.clone(), name, type_.clone(), value.clone());
            }
            _ => return Err(failure(SourceInferenceError::ExpectedFunction)),
        }
        goal.introduced
            .push(self.txn.lctx.find(&id).expect("introduced local").clone());
        Ok(())
    }

    pub(super) fn revert_proof_locals(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        args: &[Syntax],
    ) -> Result<(), NatDefinitionElabError> {
        let [keyword, names] = args else {
            return Err(error(TacticError::MalformedScript));
        };
        expect_atom(keyword, "revert", "revert keyword")?;
        let names = expect_null_args(names, "revert names")?;
        if names.is_empty() {
            return Err(error(TacticError::MalformedScript));
        }
        self.txn.lctx = goal.lctx.clone();
        self.flush(false)?;
        let mut removed = HashSet::new();
        for name in names {
            self.tick()?;
            let Syntax::Ident { val, .. } = name else {
                return Err(error(TacticError::MalformedScript));
            };
            let local = goal
                .lctx
                .find_by_user_name(val)
                .ok_or_else(|| error(TacticError::InvalidGeneralization))?;
            if self.is_matrix_hypothesis(local) || !removed.insert(local.id.clone()) {
                return Err(error(TacticError::InvalidGeneralization));
            }
        }
        let (child, _) = self.reverted_proof_goal(proof, goal, removed)?;
        proof.work.push(Work::Goal(child));
        Ok(())
    }

    /// Revert selected locals and their full dependency cone, returning the closed telescope
    /// for consumers that perform another checked transformation before reintroducing it.
    pub(super) fn reverted_proof_goal(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        mut removed: HashSet<FVarId>,
    ) -> Result<(ProofGoal, Vec<LocalDecl>), NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        // Types AND let values contribute forward dependencies. Context order
        // is already topological, so one charged pass computes the whole cone.
        let mut reverted = Vec::new();
        let mut retained = LocalContext::new();
        for local in goal.lctx.decls() {
            self.tick()?;
            let mut reads = self.elimination_reads(&local.type_)?;
            if let Some(value) = &local.value {
                reads.extend(self.elimination_reads(value)?);
            }
            if removed.contains(&local.id) || !reads.is_disjoint(&removed) {
                removed.insert(local.id.clone());
                // The definition's own name is cleared, never reverted (`MVarId.revert`).
                if !self.is_private_self(&local.id) {
                    reverted.push(local.clone());
                }
            } else {
                eliminate::add_local(&mut retained, local);
            }
        }
        let mut target = self.instantiate(&goal.target)?;
        for local in reverted.iter().rev() {
            self.tick()?;
            target = target
                .abstract_fvar(&local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            let domain = self.instantiate(&local.type_)?;
            target = if let Some(value) = &local.value {
                Expr::let_e(
                    local.user_name.clone(),
                    domain,
                    self.instantiate(value)?,
                    target,
                    false,
                )
            } else {
                Expr::forall_e(local.user_name.clone(), domain, target, local.binder_info)
            };
        }
        self.txn.lctx = retained;
        let (mut value, child) = self.proof_goal(target)?;
        self.inherit_goal_tag(&goal, &child);
        for local in &reverted {
            self.tick()?;
            if local.value.is_none() {
                value = Expr::app(value, Expr::fvar(local.id.clone()));
            }
        }
        // Delaying the parent closure preserves earlier `intro`/`have` frames
        // and makes failure inside `first`/`try` use the ordinary rollback path.
        proof.work.push(Work::Close(goal, value));
        Ok((child, reverted))
    }

    /// `clear h₁ … hₙ` (`evalClear`, vendored src/Lean/Elab/Tactic/BuiltinTactic.lean): the
    /// named locals leave the goal, the latest first, as `MVarId.clear` removes each.
    pub(super) fn clear_proof_locals(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        args: &[Syntax],
    ) -> Result<(), NatDefinitionElabError> {
        let [keyword, names] = args else {
            return Err(error(TacticError::MalformedScript));
        };
        expect_atom(keyword, "clear", "clear keyword")?;
        self.require_declared_tactic(&["Lean", "Parser", "Tactic", "clear"])?;
        let names = expect_null_args(names, "cleared names")?;
        if names.is_empty() {
            return Err(error(TacticError::MalformedScript));
        }
        let mut removed = HashSet::new();
        for name in names {
            self.tick()?;
            let Syntax::Ident { val, .. } = name else {
                return Err(error(TacticError::MalformedScript));
            };
            // The pin elaborates each name to a free variable; a hidden recursion local is
            // not one the source can name, and naming a local twice clears a missing one.
            let local = goal
                .lctx
                .find_by_user_name(val)
                .filter(|local| !self.is_matrix_hypothesis(local))
                .ok_or_else(|| failure(SourceInferenceError::UnknownConstant(val.clone())))?;
            if self.pattern_equality_aliases.contains(&local.id) {
                return Err(error(TacticError::ClearNamedPatternEquality));
            }
            if !removed.insert(local.id.clone()) {
                return Err(failure(SourceInferenceError::UnknownConstant(val.clone())));
            }
            // The pin binds this constructor field once. Leaving behind its
            // private column would let instance search still use the cleared
            // field, and would miss dependencies written against that column.
            if let Some(field) = private_pattern_field(&goal.lctx, local) {
                removed.insert(field.id.clone());
            }
        }
        if let Some(mut blocked) = self.clear_blocker(&goal, &removed)? {
            if let TacticError::ClearDependency { local, dependent } = &mut blocked {
                for name in std::iter::once(local).chain(dependent.iter_mut()) {
                    for alias in goal.lctx.decls().iter().rev() {
                        self.tick()?;
                        if private_pattern_field(&goal.lctx, alias)
                            .is_some_and(|field| field.user_name == *name)
                        {
                            *name = alias.user_name.clone();
                            break;
                        }
                    }
                }
            }
            return Err(error(blocked));
        }
        self.push_cleared_goal(proof, goal, &removed)
    }

    /// The pin's `tryClear`: `local` leaves the goal unless something still reads it, in which
    /// case the goal is kept as it is.
    pub(super) fn try_clear_proof_local(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        local: FVarId,
    ) -> Result<(), NatDefinitionElabError> {
        let removed = HashSet::from([local]);
        if self.clear_blocker(&goal, &removed)?.is_some() {
            proof.work.push(Work::Goal(goal));
            return Ok(());
        }
        self.push_cleared_goal(proof, goal, &removed)
    }

    /// Why `removed` cannot leave the goal. `MVarId.clear` (vendored
    /// src/Lean/Meta/Tactic/Clear.lean), applied to the latest local first, refuses one that
    /// a remaining local reads (the first in context order) or that the target reads.
    pub(super) fn clear_blocker(
        &mut self,
        goal: &ProofGoal,
        removed: &HashSet<FVarId>,
    ) -> Result<Option<TacticError>, NatDefinitionElabError> {
        let mut reads = Vec::with_capacity(goal.lctx.len());
        for local in goal.lctx.decls() {
            self.tick()?;
            let mut read = self.elimination_reads(&local.type_)?;
            if let Some(value) = &local.value {
                read.extend(self.elimination_reads(value)?);
            }
            reads.push(read);
        }
        let target = self.elimination_reads(&goal.target)?;
        for cleared in goal.lctx.decls().iter().rev() {
            if !removed.contains(&cleared.id) {
                continue;
            }
            for (local, read) in goal.lctx.decls().iter().zip(&reads) {
                self.tick()?;
                if !removed.contains(&local.id) && read.contains(&cleared.id) {
                    return Ok(Some(TacticError::ClearDependency {
                        local: cleared.user_name.clone(),
                        dependent: Some(local.user_name.clone()),
                    }));
                }
            }
            if target.contains(&cleared.id) {
                return Ok(Some(TacticError::ClearDependency {
                    local: cleared.user_name.clone(),
                    dependent: None,
                }));
            }
        }
        Ok(None)
    }

    /// A fresh goal over the context without `removed`, which closes `goal`. Like the pin's
    /// new metavariable, it keeps the goal's tag.
    fn push_cleared_goal(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        removed: &HashSet<FVarId>,
    ) -> Result<(), NatDefinitionElabError> {
        let child = self.cleared_proof_goal(proof, goal, removed)?;
        proof.work.push(Work::Goal(child));
        Ok(())
    }

    /// The pin's `tryClearMany`: of `candidates`, those nothing else in the goal reads leave
    /// it, the latest first. The goal that remains closes `goal`; it is returned unchanged
    /// when none can leave.
    pub(super) fn try_clear_proof_locals(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        candidates: &[FVarId],
    ) -> Result<ProofGoal, NatDefinitionElabError> {
        let mut removed = HashSet::new();
        for candidate in candidates.iter().rev() {
            self.tick()?;
            let mut trial = removed.clone();
            trial.insert(candidate.clone());
            if self.clear_blocker(&goal, &trial)?.is_none() {
                removed = trial;
            }
        }
        if removed.is_empty() {
            return Ok(goal);
        }
        self.cleared_proof_goal(proof, goal, &removed)
    }

    /// `goal` without `removed`, as a fresh goal that closes it; `removed` must be clearable
    /// ([`Self::clear_blocker`]).
    pub(super) fn cleared_proof_goal(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        removed: &HashSet<FVarId>,
    ) -> Result<ProofGoal, NatDefinitionElabError> {
        let mut retained = LocalContext::new();
        for local in goal.lctx.decls() {
            self.tick()?;
            if !removed.contains(&local.id) {
                eliminate::add_local(&mut retained, local);
            }
        }
        let target = self.instantiate(&goal.target)?;
        self.txn.lctx = retained;
        let (value, mut child) = self.proof_goal(target)?;
        child.no_implicit_lambda = goal.no_implicit_lambda;
        self.inherit_goal_tag(&goal, &child);
        proof.work.push(Work::Close(goal, value));
        Ok(child)
    }

    /// `rename e => h` (`evalRename`, vendored src/Lean/Elab/Tactic/ElabTerm.lean:344-359): the
    /// last hypothesis, implementation details aside, whose type unifies with `e` at the ambient
    /// transparency (`findDeclRevM?`), the search's unifications undone
    /// (`withoutModifyingState`), is renamed `h` in a fresh goal that closes `goal`
    /// (`MVarId.rename`, vendored src/Lean/Meta/Tactic/Rename.lean).
    pub(super) fn rename_proof_goal(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        args: &[Syntax],
    ) -> Result<ProofGoal, NatDefinitionElabError> {
        let [keyword, pattern, arrow, Syntax::Ident { val: name, .. }] = args else {
            return Err(error(TacticError::MalformedScript));
        };
        expect_atom(keyword, "rename", "rename keyword")?;
        expect_atom(arrow, "=>", "rename arrow")?;
        self.require_declared_tactic(&["Lean", "Parser", "Tactic", "rename"])?;
        let snapshot = self.clone();
        let found = (|| {
            self.txn.lctx = goal.lctx.clone();
            let pattern = self.term(pattern, None)?;
            let pending = self.equations.len();
            for local in goal.lctx.decls().iter().rev() {
                self.tick()?;
                if self.is_matrix_hypothesis(local)
                    || (local.user_name.is_anonymous() && !self.unnamed_fields.contains(&local.id))
                {
                    continue;
                }
                // `isDefEq`, which synthesizes a pattern's pending instance once its type is
                // known (`synthPending`): `rename 1 = 1 => h` meets `@Eq Nat 1 1`.
                let candidate = self.clone();
                let matched = (|| {
                    self.constrain(&pattern.value, &local.type_)?;
                    self.resolve_instances(false)?;
                    self.flush(false)?;
                    Ok(self.equations.len() <= pending)
                })();
                match matched {
                    Ok(true) => return Ok(Some(local.id.clone())),
                    Ok(false) => {}
                    Err(problem) if backtrack::recoverable(&problem) => {}
                    Err(problem) => return Err(problem),
                }
                let spent = self.txn.budget.heartbeats_consumed;
                *self = candidate;
                self.txn.budget.heartbeats_consumed = spent;
            }
            Ok(None)
        })();
        let spent = self.txn.budget.heartbeats_consumed;
        *self = snapshot;
        self.txn.budget.heartbeats_consumed = spent;
        let id = found?.ok_or_else(|| error(TacticError::RenameNoHypothesis))?;
        let mut context = LocalContext::new();
        for local in goal.lctx.decls() {
            self.tick()?;
            let mut updated = local.clone();
            if local.id == id {
                updated.user_name = name.clone();
                self.trace_local_names.remove(&local.id);
                self.unnamed_fields.remove(&local.id);
            }
            eliminate::add_local(&mut context, &updated);
        }
        let target = self.instantiate(&goal.target)?;
        self.txn.lctx = context;
        let (value, mut child) = self.proof_goal(target)?;
        child.no_implicit_lambda = goal.no_implicit_lambda;
        self.inherit_goal_tag(&goal, &child);
        proof.work.push(Work::Close(goal, value));
        Ok(child)
    }

    pub(super) fn inherit_goal_tag(&mut self, parent: &ProofGoal, child: &ProofGoal) {
        if let Some(tag) = self.goal_tags.get(&parent.id).cloned() {
            self.goal_tags.insert(child.id.clone(), tag);
        }
    }

    /// `rename_i x₁ … xₙ` and `next x₁ … xₙ =>` (`renameInaccessibles`, vendored
    /// src/Lean/Elab/Tactic/RenameInaccessibles.lean): from the end of the context, each
    /// inaccessible or shadowed hypothesis takes the next name from the right, a `_` leaving
    /// it as it is. With no name at all the goal is returned unchanged; otherwise the renamed
    /// goal is a fresh one that closes `goal`. Names left over are refused, as the pin
    /// reports them.
    pub(super) fn renamed_proof_goal(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        names: &[Syntax],
    ) -> Result<ProofGoal, NatDefinitionElabError> {
        let mut pending = Vec::with_capacity(names.len());
        for name in names {
            self.tick()?;
            let [inner] = expect_node(
                name,
                &Name::from_components(["Lean", "binderIdent"]),
                1,
                "renamed hypothesis",
            )?
            else {
                return Err(error(TacticError::MalformedScript));
            };
            pending.push(match inner {
                Syntax::Ident { val, .. } => Some(val.clone()),
                hole if hole.kind() == Some(&parser_kind(&["Term", "hole"])) => None,
                _ => return Err(error(TacticError::MalformedScript)),
            });
        }
        if pending.iter().all(Option::is_none) {
            return Ok(goal);
        }
        let internal = Name::from_components(["_fln_source"]);
        let mut renamed = std::collections::HashMap::new();
        let mut later = HashSet::new();
        let lctx_ids: HashSet<FVarId> = goal.lctx.decls().iter().map(|d| d.id.clone()).collect();
        let mut regular_candidates = HashSet::new();
        let mut anchored: std::collections::HashMap<FVarId, Vec<FVarId>> =
            std::collections::HashMap::new();
        let mut unanchored = Vec::new();
        for local in goal.lctx.decls().iter().rev() {
            self.tick()?;
            // The pin skips implementation details. Here those are the hidden recursion
            // locals and the anonymous locals this engine binds for itself (a structure
            // instance's `with` source, a match discriminant); an unnamed elimination field is
            // the pin's inaccessible `n✝` instead.
            let unnamed_field = self.unnamed_fields.contains(&local.id);
            if self.is_matrix_hypothesis(local)
                || (local.user_name.is_anonymous() && !unnamed_field)
            {
                continue;
            }
            let inaccessible = unnamed_field
                || local.user_name.has_macro_scopes()
                || local.user_name.parent() == internal;
            if inaccessible || later.contains(&local.user_name) {
                if let Some(anchor) = self.reverted_match_discriminants.get(&local.id) {
                    if lctx_ids.contains(anchor) {
                        anchored
                            .entry(anchor.clone())
                            .or_default()
                            .push(local.id.clone());
                    } else {
                        unanchored.push(local.id.clone());
                    }
                } else {
                    regular_candidates.insert(local.id.clone());
                }
            }
            later.insert(local.user_name.clone());
        }
        let mut ordered_candidates = Vec::new();
        for local in goal.lctx.decls().iter().rev() {
            if regular_candidates.contains(&local.id) {
                ordered_candidates.push(local.id.clone());
            }
            if let Some(before_anchor) = anchored.remove(&local.id) {
                ordered_candidates.extend(before_anchor);
            }
        }
        ordered_candidates.extend(unanchored);
        for id in ordered_candidates {
            if let Some(Some(name)) = pending.pop() {
                renamed.insert(id, name);
            }
            if pending.is_empty() {
                break;
            }
        }
        if !pending.is_empty() {
            return Err(error(TacticError::RenameTooManyNames));
        }
        let mut context = LocalContext::new();
        let mut id_positions: std::collections::HashMap<FVarId, usize> =
            std::collections::HashMap::new();
        let mut assigned_positions: std::collections::HashMap<Name, usize> =
            std::collections::HashMap::new();
        for (pos, local) in goal.lctx.decls().iter().enumerate() {
            self.tick()?;
            id_positions.insert(local.id.clone(), pos);
            let mut updated = local.clone();
            if let Some(name) = renamed.get(&local.id) {
                updated.user_name = name.clone();
                assigned_positions.insert(name.clone(), pos);
                // A trace shows the new name, not the hygienic one it replaced.
                self.trace_local_names.remove(&local.id);
                self.reverted_match_discriminants.remove(&local.id);
            } else if let Some(anchor) = self.reverted_match_discriminants.get(&local.id)
                && let Some(&assigned_pos) = assigned_positions.get(&updated.user_name)
                && id_positions
                    .get(anchor)
                    .is_none_or(|&anchor_pos| assigned_pos >= anchor_pos)
            {
                // A match discriminant reverted past a tactic elimination's fields
                // belongs logically before its anchor; when `case`/`rename_i` gives
                // an anchored field the same user name, the new binder shadows the
                // old discriminant rather than the other way around.
                updated.user_name = self.fresh_inaccessible(&updated.user_name)?;
            }
            eliminate::add_local(&mut context, &updated);
        }
        let target = self.instantiate(&goal.target)?;
        self.txn.lctx = context;
        let (value, mut child) = self.proof_goal(target)?;
        child.no_implicit_lambda = goal.no_implicit_lambda;
        self.inherit_goal_tag(&goal, &child);
        proof.work.push(Work::Close(goal, value));
        Ok(child)
    }
}
