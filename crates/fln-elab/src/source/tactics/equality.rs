//! Proof-producing equality substitution. Context changes are justified by an
//! ordinary Eq.rec term, never by assigning a free variable in the live context.
//! The entire dependency cone is abstracted before substitution and reintroduced
//! under fresh identities, including proof-dependent hypotheses and let values.
use super::*;
use std::collections::HashSet;

fn app<const N: usize>(head: Expr, args: [Expr; N]) -> Expr {
    args.into_iter().fold(head, Expr::app)
}

pub(super) fn equation(level: Level, alpha: Expr, left: Expr, right: Expr) -> Expr {
    app(
        Expr::const_(Name::from_components(["Eq"]), vec![level]),
        [alpha, left, right],
    )
}
pub(super) fn reflexivity(level: Level, alpha: Expr, value: Expr) -> Expr {
    app(
        Expr::const_(Name::from_components(["Eq", "refl"]), vec![level]),
        [alpha, value],
    )
}

/// An equation between proofs (`Eq.{0}` or `HEq.{0}`), as injection makes for a proof field.
/// The pin's `noConfusion` makes none, since proofs are irrelevant, so `injection` gives
/// such an equation no user name and `tryAssumption` never sees one.
pub(super) fn proof_equation(type_: &Expr) -> bool {
    equality_target(type_)
        .map(|(level, ..)| level)
        .or_else(|| heterogeneous_target(type_).map(|(universe, ..)| universe))
        .is_some_and(|universe| universe.normalize_fixpoint().is_zero())
}

/// A bounded shape inspection, not a typing judgment. The supplied proof and
/// every derived bridge application remain in the final kernel input.
pub(super) fn heterogeneous_target(expr: &Expr) -> Option<(Level, Expr, Expr, Expr, Expr)> {
    let mut head = expr;
    let mut args = Vec::new();
    while let ExprNode::App { f, a } = head.node() {
        if args.len() == 4 {
            return None;
        }
        args.push(a.clone());
        head = f;
    }
    let ExprNode::Const { name, levels } = head.node() else {
        return None;
    };
    if name != &Name::from_components(["HEq"]) || levels.len() != 1 || args.len() != 4 {
        return None;
    }
    Some((
        levels[0].clone(),
        args[3].clone(),
        args[2].clone(),
        args[1].clone(),
        args[0].clone(),
    ))
}

impl Context {
    /// Turn same-type HEq evidence into an ordinary Eq proof using the checked
    /// seed theorem. Distinct domains are not identified by this operation.
    pub(super) fn homogeneous_equality_evidence(
        &mut self,
        evidence: &Typed,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        self.tick()?;
        let type_ = self.whnf(&evidence.type_)?;
        if equality_target(&type_).is_some() {
            return Ok(Some(Typed {
                value: evidence.value.clone(),
                type_,
            }));
        }
        let Some((universe, alpha, left, beta, right)) = heterogeneous_target(&type_) else {
            return Ok(None);
        };
        let alpha_whnf = self.whnf(&alpha)?;
        let beta_whnf = self.whnf(&beta)?;
        if !self.proof_types_match_default(&alpha_whnf, &beta_whnf)? {
            return Ok(None);
        }
        Ok(Some(Typed {
            value: app(
                Expr::const_(Name::from_components(["eq_of_heq"]), vec![universe.clone()]),
                [
                    alpha.clone(),
                    left.clone(),
                    right.clone(),
                    evidence.value.clone(),
                ],
            ),
            type_: equation(universe, alpha, left, right),
        }))
    }

    pub(in crate::source) fn close_equality_binder(
        &mut self,
        local: &LocalDecl,
        body: Expr,
        lambda: bool,
    ) -> Result<Expr, NatDefinitionElabError> {
        self.tick()?;
        let body = body
            .abstract_fvar(&local.id, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        let domain = self.instantiate(&local.type_)?;
        Ok(if let Some(value) = &local.value {
            Expr::let_e(
                local.user_name.clone(),
                domain,
                self.instantiate(value)?,
                body,
                false,
            )
        } else if lambda {
            Expr::lam(local.user_name.clone(), domain, body, local.binder_info)
        } else {
            Expr::forall_e(local.user_name.clone(), domain, body, local.binder_info)
        })
    }

    pub(in crate::source) fn equality_local(
        &mut self,
        type_: Expr,
    ) -> Result<LocalDecl, NatDefinitionElabError> {
        let name = self.fresh_name()?;
        Ok(LocalDecl {
            id: FVarId(name.clone()),
            user_name: name,
            type_,
            value: None,
            binder_info: BinderInfo::Default,
            index: 0,
        })
    }

    pub(super) fn symmetric_equality(
        &mut self,
        level: &Level,
        alpha: &Expr,
        left: &Expr,
        right: &Expr,
        proof: Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        let endpoint = self.equality_local(alpha.clone())?;
        let witness = self.equality_local(equation(
            level.clone(),
            alpha.clone(),
            left.clone(),
            Expr::fvar(endpoint.id.clone()),
        ))?;
        let result = equation(
            level.clone(),
            alpha.clone(),
            Expr::fvar(endpoint.id.clone()),
            left.clone(),
        );
        let result = self.close_equality_binder(&witness, result, true)?;
        let motive = self.close_equality_binder(&endpoint, result, true)?;
        Ok(app(
            Expr::const_(
                Name::from_components(["Eq", "rec"]),
                vec![Level::zero(), level.clone()],
            ),
            [
                alpha.clone(),
                left.clone(),
                motive,
                reflexivity(level.clone(), alpha.clone(), left.clone()),
                right.clone(),
                proof,
            ],
        ))
    }

    /// Expose the endpoint of a generated equality cast once its two types
    /// coincide. This is only a tactic orientation aid: the original equality
    /// witness and its type remain in the parent transport/checking obligation.
    /// In particular this does not authorize deleting an ill-typed cast from
    /// source. K1 and the independent checker still validate the complete term.
    /// Use this view only to recognize the variable being eliminated; retain
    /// the opposite endpoint for dependency checks and the generated term.
    pub(in crate::source) fn substitution_endpoint(
        &mut self,
        expr: &Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        let rec_name = Name::from_components(["Eq", "rec"]);
        let Some(fln_env::constants::ConstantInfo::Rec(rec)) = self.txn.env.find(&rec_name) else {
            return self.whnf(expr);
        };
        if !rec.k
            || rec.is_unsafe
            || rec.num_params != 2
            || rec.num_indices != 1
            || rec.num_motives != 1
            || rec.num_minors != 1
            || rec.rules.len() != 1
            || rec.rules[0].nfields != 0
        {
            return self.whnf(expr);
        }
        let mut value = self.whnf(expr)?;
        loop {
            self.tick()?;
            let mut head = &value;
            let mut args = Vec::new();
            while let ExprNode::App { f, a } = head.node() {
                self.tick()?;
                args.push(a.clone());
                head = f;
            }
            if !matches!(head.node(), ExprNode::Const { name, levels } if name == &rec_name && levels.len() == 2)
                || args.len() < 6
            {
                return Ok(value);
            }
            args.reverse();
            let left = self.whnf(&args[1])?;
            let right = self.whnf(&args[4])?;
            if !self.proof_types_match(&left, &right)? {
                return Ok(value);
            }
            value = self.whnf(&args[6..].iter().cloned().fold(args[3].clone(), Expr::app))?;
        }
    }

    /// Validate an orientation before changing any context. Dependencies hidden
    /// by local let aliases count as occurrences, just like visible occurrences.
    pub(in crate::source) fn substitution_orientation(
        &mut self,
        variable: &FVarId,
        witness: &FVarId,
        replacement: &Expr,
        locals: &LocalContext,
    ) -> Result<Option<HashSet<FVarId>>, NatDefinitionElabError> {
        let Some(local) = locals.find(variable) else {
            return Ok(None);
        };
        if local.value.is_some() || variable == witness {
            return Ok(None);
        }
        let mut removed = HashSet::from([variable.clone(), witness.clone()]);
        for local in locals.decls() {
            self.tick()?;
            let mut reads = self.elimination_reads(&local.type_)?;
            if let Some(value) = &local.value {
                reads.extend(self.elimination_reads(value)?);
            }
            if reads.iter().any(|id| removed.contains(id)) {
                removed.insert(local.id.clone());
            }
        }
        if self
            .elimination_reads(replacement)?
            .iter()
            .any(|id| removed.contains(id))
            || self
                .elimination_reads(&local.type_)?
                .iter()
                .any(|id| removed.contains(id))
        {
            return Ok(None);
        }
        Ok(Some(removed))
    }

    /// Lean.MVarId.substEqs is casesRec on Eq and HEq. Use the checked
    /// eliminator, including index refinement and impossible branches. A
    /// successful split can replace dependent locals, so rescan its child.
    pub(super) fn substitute_equations(
        &mut self,
        proof: &mut ProofState<'_>,
        mut goal: ProofGoal,
    ) -> Result<(), NatDefinitionElabError> {
        let input = eliminate::EliminationSyntax::RCases(Default::default());
        // Follow source hypotheses through each transport. The internal
        // reflexivity witnesses introduced by index refinement are not new
        // equations to split, and their number need not decrease.
        let mut pending: HashSet<_> = goal.lctx.decls().iter().map(|d| d.id.clone()).collect();
        'rescan: loop {
            self.txn.lctx = goal.lctx.clone();
            for local in goal.lctx.decls() {
                self.tick()?;
                if !pending.contains(&local.id) || self.is_matrix_hypothesis(local) {
                    continue;
                }
                let type_ = self.instantiate(&local.type_)?;
                let equality = equality_target(&type_);
                if equality.is_none() && heterogeneous_target(&type_).is_none() {
                    continue;
                }
                if let Some((_, _, left, right)) = &equality
                    && left == right
                {
                    let removed = HashSet::from([local.id.clone()]);
                    if self.clear_blocker(&goal, &removed)?.is_none() {
                        pending.remove(&local.id);
                        goal = self.cleared_proof_goal(proof, goal, &removed)?;
                        continue 'rescan;
                    }
                }
                if let Some((level, alpha, left, right)) = &equality {
                    // unifyEq? substitutes the later local regardless of the
                    // equation's direction. A plain cases split would remove
                    // the right endpoint even when it is the older binder.
                    if let (ExprNode::FVar { id: a }, ExprNode::FVar { id: b }) =
                        (left.node(), right.node())
                        && let (Some(a), Some(b)) = (goal.lctx.find(a), goal.lctx.find(b))
                        && a.index > b.index
                        && !a.is_let()
                        && !b.is_let()
                    {
                        let replacements = self.substitute_homogeneous_proof_goal(
                            proof,
                            goal.clone(),
                            local,
                            None,
                            false,
                            false,
                        )?;
                        let Some(Work::Goal(child)) = proof.work.pop() else {
                            return Err(failure(SourceInferenceError::Scope));
                        };
                        pending.remove(&local.id);
                        self.transport_pending_equations(&mut pending, replacements, 1)?;
                        goal = child;
                        continue 'rescan;
                    }
                    if *alpha == Expr::const_(Name::from_components(["Nat"]), vec![])
                        && let Some(term) =
                            self.refute_nat_cycle(&goal.target, local, level, left, right)?
                    {
                        return self.close_proof_goal(goal, term);
                    }
                }
                let saved = self.clone();
                let start = proof.work.len();
                let attempt = self.eliminate_proof_goal_with_substitutions(
                    proof,
                    goal.clone(),
                    &input,
                    false,
                    Some(&local.id),
                    None,
                );
                let mut branches = match attempt {
                    Ok(branches) => branches,
                    Err(problem) if backtrack::recoverable(&problem) => {
                        proof.work.truncate(start);
                        let spent = self.txn.budget.heartbeats_consumed;
                        let aux_names = self.aux_names.take();
                        *self = saved;
                        self.txn.budget.heartbeats_consumed = spent;
                        self.aux_names = aux_names;
                        continue;
                    }
                    Err(problem) => return Err(problem),
                };
                // Both families have one constructor. A contradiction leaves
                // only the pending proof closures.
                if branches.is_empty() {
                    return Ok(());
                }
                let Some(Work::Goal(child)) = proof.work.pop() else {
                    return Err(failure(SourceInferenceError::Scope));
                };
                let branch = branches
                    .remove(&child.id)
                    .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                pending.remove(&local.id);
                for step in branch.substitutions {
                    self.transport_pending_equations(
                        &mut pending,
                        step.replacements,
                        step.eliminated,
                    )?;
                }
                goal = child;
                continue 'rescan;
            }
            proof.work.push(Work::Goal(goal));
            return Ok(());
        }
    }

    /// `subst_vars` (`Lean.Meta.substVars`): substitute the first local, in context order,
    /// that `subst` accepts, and start over until none is left. A variable is met before the
    /// equation that solves it, so `h : a = b` eliminates `a` here where `subst h` eliminates
    /// `b`. With nothing to substitute the goal is returned unchanged.
    pub(super) fn substitute_variables(
        &mut self,
        proof: &mut ProofState<'_>,
        mut goal: ProofGoal,
    ) -> Result<(), NatDefinitionElabError> {
        'rescan: loop {
            self.txn.lctx = goal.lctx.clone();
            for local in goal.lctx.decls() {
                self.tick()?;
                // `substVar` refuses a let-declaration.
                if self.is_matrix_hypothesis(local) || local.is_let() {
                    continue;
                }
                let saved = self.clone();
                let start = proof.work.len();
                let attempt = (|| {
                    let type_ = self.whnf(&local.type_)?;
                    if equality_target(&type_).is_some() || heterogeneous_target(&type_).is_some() {
                        self.substitute_equality_local(proof, goal.clone(), local)
                    } else {
                        self.substitute_homogeneous_proof_goal(
                            proof,
                            goal.clone(),
                            local,
                            None,
                            false,
                            false,
                        )
                    }
                })();
                match attempt {
                    Ok(_) => {
                        let Some(Work::Goal(child)) = proof.work.pop() else {
                            return Err(failure(SourceInferenceError::Scope));
                        };
                        goal = child;
                        continue 'rescan;
                    }
                    Err(problem) if backtrack::recoverable(&problem) => {
                        proof.work.truncate(start);
                        let spent = self.txn.budget.heartbeats_consumed;
                        let aux_names = self.aux_names.take();
                        *self = saved;
                        self.txn.budget.heartbeats_consumed = spent;
                        self.aux_names = aux_names;
                    }
                    Err(problem) => return Err(problem),
                }
            }
            proof.work.push(Work::Goal(goal));
            return Ok(());
        }
    }

    /// The Nat case of unifyEq?'s acyclicity check. For a positive number
    /// of successors k, prove (n = succ^k n) → target by induction on n.
    /// Zero contradicts a successor, and injection supplies the IH argument.
    fn refute_nat_cycle(
        &mut self,
        target: &Expr,
        local: &LocalDecl,
        level: &Level,
        left: &Expr,
        right: &Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let (x, chain, reverse) = match (left.node(), right.node()) {
            (ExprNode::FVar { .. }, ExprNode::App { .. }) => (left, right, false),
            (ExprNode::App { .. }, ExprNode::FVar { .. }) => (right, left, true),
            _ => return Ok(None),
        };
        let succ = Expr::const_(Name::from_components(["Nat", "succ"]), vec![]);
        let mut cursor = chain;
        while let ExprNode::App { f, a } = cursor.node() {
            self.tick()?;
            if f != &succ {
                return Ok(None);
            }
            cursor = a;
        }
        if cursor != x {
            return Ok(None);
        }
        let nat = Expr::const_(Name::from_components(["Nat"]), vec![]);
        let zero = Expr::const_(Name::from_components(["Nat", "zero"]), vec![]);
        let ExprNode::FVar { id } = x.node() else {
            return Err(failure(SourceInferenceError::Scope));
        };
        let pattern = equation(level.clone(), nat.clone(), x.clone(), chain.clone())
            .abstract_fvar(id, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        let n = self.equality_local(nat.clone())?;
        let var = Expr::fvar(n.id.clone());
        let at_n = self.substitute(&pattern, &var)?;
        let hypothesis = self.equality_local(at_n)?;
        let motive_at_n = self.close_equality_binder(&hypothesis, target.clone(), false)?;
        let motive = self.close_equality_binder(&n, motive_at_n.clone(), true)?;
        let ih = self.equality_local(motive_at_n)?;
        let universe = self
            .known_type(target)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let universe = self.sort_level(&Typed {
            value: target.clone(),
            type_: universe,
        })?;
        let saved = self.txn.lctx.clone();
        let result = (|| -> Result<_, NatDefinitionElabError> {
            let at_zero = self.substitute(&pattern, &zero)?;
            let base_eq = self.equality_local(at_zero)?;
            eliminate::add_local(&mut self.txn.lctx, &base_eq);
            let evidence = |d: &LocalDecl| Typed {
                value: Expr::fvar(d.id.clone()),
                type_: d.type_.clone(),
            };
            let base = self
                .refute_index_evidence(&evidence(&base_eq), target)?
                .ok_or_else(|| error(TacticError::UnsupportedEliminator))?;
            let base = self.close_equality_binder(&base_eq, base, true)?;
            self.txn.lctx = saved.clone();
            eliminate::add_local(&mut self.txn.lctx, &n);
            eliminate::add_local(&mut self.txn.lctx, &ih);
            let at_succ = self.substitute(&pattern, &Expr::app(succ, var))?;
            let step_eq = self.equality_local(at_succ)?;
            eliminate::add_local(&mut self.txn.lctx, &step_eq);
            let predecessor = self
                .constructor_injection_evidence(&evidence(&step_eq), 0)?
                .ok_or_else(|| error(TacticError::UnsupportedEliminator))?;
            let step = Expr::app(Expr::fvar(ih.id.clone()), predecessor.value);
            let step = self.close_equality_binder(&step_eq, step, true)?;
            let step = self.close_equality_binder(&ih, step, true)?;
            let step = self.close_equality_binder(&n, step, true)?;
            Ok((base, step))
        })();
        self.txn.lctx = saved;
        let (base, step) = result?;
        let mut witness = Expr::fvar(local.id.clone());
        if reverse {
            witness = self.symmetric_equality(level, &nat, left, right, witness)?;
        }
        Ok(Some(app(
            Expr::const_(Name::from_components(["Nat", "rec"]), vec![universe]),
            [motive, base, step, x.clone(), witness],
        )))
    }

    fn transport_pending_equations(
        &mut self,
        pending: &mut HashSet<FVarId>,
        replacements: Vec<(FVarId, Expr)>,
        eliminated: usize,
    ) -> Result<(), NatDefinitionElabError> {
        for (old, value) in replacements.into_iter().skip(eliminated) {
            self.tick()?;
            if pending.remove(&old)
                && let ExprNode::FVar { id } = value.node()
            {
                pending.insert(id.clone());
            }
        }
        Ok(())
    }

    /// Substitute a named equality, or locate an equality solving a named local.
    /// The returned child has no original variable/witness in scope. The parent
    /// closes only after the child proof is available, preserving introduced scopes.
    pub(super) fn substitute_proof_goal(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        name: &Name,
    ) -> Result<(), NatDefinitionElabError> {
        // The `subst` tactic, as the pin's: an `HEq` is substituted only when its two types
        // are definitionally equal (`heqToEq`). Index unification in `cases` still transports
        // heterogeneous equations through `substitute_proof_goal_preserving_names`.
        self.txn.lctx = goal.lctx.clone();
        if let Some(selected) = goal.lctx.find_by_user_name(name).cloned() {
            if selected.value.is_some() {
                // If `selected` is a compiler-generated pattern-matrix alias (`let h := 53`),
                // it stands for a pattern-bound parameter rather than a user-written `let`:
                // zeta-reduce the alias wrapper, then continue substituting the underlying local.
                let matrix_target =
                    self.matrix_aliases
                        .get(&selected.id)
                        .and_then(|expr| match expr.node() {
                            ExprNode::FVar { id } => Some(self.resolve_matrix_alias_fvar(id)),
                            _ => None,
                        });
                // evalSubst reverts the let and its dependents, zeta-reduces
                // the leading binder, then introduces the dependent suffix.
                let (mut child, reverted) =
                    self.reverted_proof_goal(proof, goal, HashSet::from([selected.id]))?;
                let ExprNode::LetE { body, value, .. } = child.target.node() else {
                    return Err(failure(SourceInferenceError::Scope));
                };
                child.target = self.substitute(body, value)?;
                for local in reverted.into_iter().skip(1) {
                    self.introduce_proof_binder(&mut child, local.user_name)?;
                }
                child.lctx = self.txn.lctx.clone();
                if let Some(underlying_id) = matrix_target
                    && let Some(underlying) = child.lctx.find(&underlying_id).cloned()
                    && underlying.value.is_none()
                {
                    let type_ = self.whnf(&underlying.type_)?;
                    if equality_target(&type_).is_some() || heterogeneous_target(&type_).is_some() {
                        return self
                            .substitute_equality_local(proof, child, &underlying)
                            .map(|_| ());
                    }
                    return self
                        .substitute_homogeneous_proof_goal(
                            proof,
                            child,
                            &underlying,
                            None,
                            false,
                            false,
                        )
                        .map(|_| ());
                }
                proof.work.push(Work::Goal(child));
                return Ok(());
            }
            let type_ = self.whnf(&selected.type_)?;
            if equality_target(&type_).is_some() || heterogeneous_target(&type_).is_some() {
                return self
                    .substitute_rcases_equality(proof, goal, &selected.id)
                    .map(|_| ());
            }
        }
        self.substitute_proof_goal_preserving_names(proof, goal, name, false)
    }

    /// Named equality witnesses and the `rfl` case pattern use the pin's
    /// `substEq`: prefer the right endpoint when it reduces to a variable.
    /// Return the actual transports so subsequent patterns follow dependents.
    pub(super) fn substitute_rcases_equality(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        id: &FVarId,
    ) -> Result<Vec<(FVarId, Expr)>, NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        self.resolve_instances(false)?;
        self.flush(false)?;
        let selected = goal
            .lctx
            .find(id)
            .cloned()
            .ok_or_else(|| error(TacticError::SubstitutionLocal))?;
        // A named rcases pattern still requires its witness to be visible.
        // The transport itself uses the selected declaration's identity.
        if goal
            .lctx
            .find_by_user_name(&selected.user_name)
            .is_none_or(|visible| visible.id != selected.id)
        {
            return Err(error(TacticError::SubstitutionLocal));
        }
        self.substitute_equality_local(proof, goal, &selected)
    }

    fn substitute_equality_local(
        &mut self,
        proof: &mut ProofState<'_>,
        mut goal: ProofGoal,
        selected: &LocalDecl,
    ) -> Result<Vec<(FVarId, Expr)>, NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        let type_ = self.whnf(&selected.type_)?;
        let evidence = self
            .homogeneous_equality_evidence(&Typed {
                value: Expr::fvar(selected.id.clone()),
                type_: type_.clone(),
            })?
            .ok_or_else(|| {
                error(TacticError::SubstitutionNoEquation {
                    local: selected.user_name.clone(),
                })
            })?;
        let witness = if equality_target(&type_).is_some() {
            selected.clone()
        } else {
            let derived = FVarId(self.fresh_name()?);
            let name = derived.0.clone();
            self.txn.lctx.add_let(
                derived.clone(),
                name.clone(),
                evidence.type_,
                evidence.value,
            );
            let bridge = self
                .txn
                .lctx
                .find(&derived)
                .expect("inserted equality bridge")
                .clone();
            goal.introduced.push(bridge.clone());
            goal.lctx = self.txn.lctx.clone();
            bridge
        };
        self.substitute_homogeneous_proof_goal(
            proof,
            goal,
            &witness,
            Some(&selected.id),
            false,
            true,
        )
    }

    pub(super) fn substitute_proof_goal_preserving_names(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        name: &Name,
        aliases: bool,
    ) -> Result<(), NatDefinitionElabError> {
        self.substitute_proof_goal_with_substitutions(proof, goal, name, aliases)
            .map(|_| ())
    }

    /// Preserve the exact context maps of both heterogeneous transport stages.
    /// A dependent local recreated by the first stage can be substituted by the
    /// second; callers must apply the steps in order, without name lookup.
    pub(super) fn substitute_proof_goal_with_substitutions(
        &mut self,
        proof: &mut ProofState<'_>,
        mut goal: ProofGoal,
        name: &Name,
        aliases: bool,
    ) -> Result<Vec<eliminate::CaseSubstitution>, NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        self.resolve_instances(false)?;
        self.flush(false)?;
        let selected = goal
            .lctx
            .find_by_user_name(name)
            .cloned()
            .ok_or_else(|| error(TacticError::SubstitutionLocal))?;
        let type_ = self.whnf(&selected.type_)?;
        if heterogeneous_target(&type_).is_none() {
            return self
                .substitute_homogeneous_proof_goal(proof, goal, &selected, None, aliases, false)
                .map(|replacements| {
                    vec![eliminate::CaseSubstitution {
                        eliminated: 1,
                        replacements,
                    }]
                });
        }
        let mut substitutions = Vec::new();
        // At most two dependent transports: first identify local endpoint
        // types, then identify their values. Arbitrary equations between type
        // applications are not assumed injective and remain unsupported.
        for stage in 0..2 {
            self.tick()?;
            self.txn.lctx = goal.lctx.clone();
            let selected = goal
                .lctx
                .find_by_user_name(name)
                .cloned()
                .ok_or_else(|| error(TacticError::SubstitutionLocal))?;
            let type_ = self.whnf(&selected.type_)?;
            let (universe, alpha, left, beta, right) = heterogeneous_target(&type_)
                .ok_or_else(|| error(TacticError::SubstitutionLocal))?;
            let alpha_whnf = self.whnf(&alpha)?;
            let beta_whnf = self.whnf(&beta)?;
            let same_type = self.proof_types_match_default(&alpha_whnf, &beta_whnf)?;
            if !same_type && stage != 0 {
                return Err(error(TacticError::SubstitutionLocal));
            }
            let derived = if same_type {
                Typed {
                    value: app(
                        Expr::const_(Name::from_components(["eq_of_heq"]), vec![universe.clone()]),
                        [
                            alpha.clone(),
                            left.clone(),
                            right.clone(),
                            Expr::fvar(selected.id.clone()),
                        ],
                    ),
                    type_: equation(universe, alpha, left, right),
                }
            } else {
                let type_universe = universe
                    .clone()
                    .succ()
                    .map_err(|_| failure(SourceInferenceError::Scope))?;
                Typed {
                    value: app(
                        Expr::const_(
                            Name::from_components(["type_eq_of_heq"]),
                            vec![universe.clone()],
                        ),
                        [
                            alpha.clone(),
                            left,
                            beta.clone(),
                            right,
                            Expr::fvar(selected.id.clone()),
                        ],
                    ),
                    type_: equation(type_universe, Expr::sort(universe), alpha, beta),
                }
            };
            let id = FVarId(self.fresh_name()?);
            let derived_name = id.0.clone();
            self.txn.lctx.add_let(
                id.clone(),
                derived_name.clone(),
                derived.type_,
                derived.value,
            );
            let bridge = self
                .txn
                .lctx
                .find(&id)
                .expect("inserted bridge proof")
                .clone();
            goal.introduced.push(bridge.clone());
            goal.lctx = self.txn.lctx.clone();
            let replacements = self.substitute_homogeneous_proof_goal(
                proof,
                goal,
                &bridge,
                same_type.then_some(&selected.id),
                aliases,
                false,
            )?;
            substitutions.push(eliminate::CaseSubstitution {
                eliminated: 1,
                replacements,
            });
            if same_type {
                return Ok(substitutions);
            }
            let Some(Work::Goal(child)) = proof.work.pop() else {
                return Err(error(TacticError::MalformedScript));
            };
            goal = child;
        }
        Err(error(TacticError::SubstitutionLocal))
    }

    fn substitute_homogeneous_proof_goal(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        selected: &LocalDecl,
        hide: Option<&FVarId>,
        aliases: bool,
        right_first: bool,
    ) -> Result<Vec<(FVarId, Expr)>, NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        self.resolve_instances(false)?;
        self.flush(false)?;
        let selected_type = self.whnf(&selected.type_)?;
        let selected_is_eq = equality_target(&selected_type).is_some();
        let selected_id = selected.id.clone();
        let candidates: Vec<_> = if selected_is_eq {
            vec![selected.clone()]
        } else {
            // substVar uses findDeclM? in declaration order.
            goal.lctx
                .decls()
                .iter()
                .filter(|local| !self.is_matrix_hypothesis(local))
                .cloned()
                .collect()
        };
        let mut solution = None;
        for witness in candidates {
            self.tick()?;
            let type_ = self.whnf(&witness.type_)?;
            let Some((level, alpha, left, right)) = equality_target(&type_) else {
                continue;
            };
            // substEq normalizes endpoints of the named equality. substVar only
            // instantiates metavariables when searching for an equation about x.
            let (left_variable, right_variable) = if selected_is_eq {
                (
                    self.substitution_endpoint(&left)?,
                    self.substitution_endpoint(&right)?,
                )
            } else {
                (self.instantiate(&left)?, self.instantiate(&right)?)
            };
            let orientations = [
                (&left_variable, &right, true),
                (&right_variable, &left, false),
            ];
            let orientations = if right_first {
                // `substEq` commits to the RHS when it is a variable. A cyclic
                // RHS does not authorize trying the opposite orientation.
                if matches!(right_variable.node(), ExprNode::FVar { .. }) {
                    &orientations[1..]
                } else {
                    &orientations[..1]
                }
            } else {
                &orientations[..]
            };
            for &(candidate, replacement, reverse) in orientations {
                let ExprNode::FVar { id } = candidate.node() else {
                    continue;
                };
                if !selected_is_eq && *id != selected_id {
                    continue;
                }
                if let Some(removed) =
                    self.substitution_orientation(id, &witness.id, replacement, &goal.lctx)?
                {
                    solution = Some((
                        witness.clone(),
                        level.clone(),
                        alpha.clone(),
                        id.clone(),
                        replacement.clone(),
                        reverse,
                        removed,
                    ));
                    break;
                }
            }
            if solution.is_some() {
                break;
            }
        }
        let (witness, level, alpha, variable, replacement, reverse, removed) = solution
            .ok_or_else(|| {
                if selected_is_eq {
                    error(TacticError::SubstitutionLocal)
                } else {
                    error(TacticError::SubstitutionNoEquation {
                        local: selected.user_name.clone(),
                    })
                }
            })?;
        let reverted: Vec<_> = goal
            .lctx
            .decls()
            .iter()
            // The definition's own name is cleared, never reverted (`MVarId.revert`).
            .filter(|local| {
                removed.contains(&local.id)
                    && local.id != variable
                    && !self.is_private_self(&local.id)
            })
            .cloned()
            .collect();
        let mut retained = LocalContext::new();
        for local in goal.lctx.decls() {
            if !removed.contains(&local.id) {
                eliminate::add_local(&mut retained, local);
            }
        }
        let mut generalized = self.instantiate(&goal.target)?;
        for local in reverted.iter().rev() {
            generalized = self.close_equality_binder(local, generalized, false)?;
        }
        let type_ = self
            .known_type(&generalized)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let universe = self.sort_level(&Typed {
            value: generalized.clone(),
            type_,
        })?;
        let endpoint = self.equality_local(alpha.clone())?;
        let evidence = self.equality_local(equation(
            level.clone(),
            alpha.clone(),
            replacement.clone(),
            Expr::fvar(endpoint.id.clone()),
        ))?;
        // Generalize the original equality as well as its dependent locals.
        // Passing it back explicitly avoids requiring proof irrelevance to
        // identify h with symm (symm h) in proof-dependent hypotheses.
        let body = self.specialize_locals(
            &generalized,
            &[(variable.clone(), Expr::fvar(endpoint.id.clone()))],
        )?;
        let body = self.close_equality_binder(&evidence, body, true)?;
        let motive = self.close_equality_binder(&endpoint, body, true)?;
        let mut replacements = vec![(variable.clone(), replacement.clone())];
        let target = self.specialize_locals(&generalized, &replacements)?;
        self.txn.lctx = retained;
        let (hole, mut child) = self.proof_goal(target)?;
        for local in &reverted {
            let name = if local.id == witness.id
                || hide == Some(&local.id)
                || (aliases
                    && goal
                        .lctx
                        .find_by_user_name(&local.user_name)
                        .is_some_and(|active| active.id != local.id))
            {
                Name::anonymous()
            } else {
                local.user_name.clone()
            };
            let type_ = self.specialize_locals(&local.type_, &replacements)?;
            let value = local
                .value
                .as_ref()
                .map(|value| self.specialize_locals(value, &replacements))
                .transpose()?;
            let id = FVarId(self.fresh_name()?);
            if self.matrix_aliases.contains_key(&local.id)
                && let Some(alias) = &value
                && matches!(alias.node(), ExprNode::FVar { .. })
            {
                self.matrix_aliases.insert(id.clone(), alias.clone());
            }
            let fresh = LocalDecl {
                id: id.clone(),
                user_name: name,
                type_,
                value,
                binder_info: local.binder_info,
                index: self.txn.lctx.len(),
            };
            eliminate::add_local(&mut self.txn.lctx, &fresh);
            child.introduced.push(fresh);
            replacements.push((local.id.clone(), Expr::fvar(id)));
        }
        child.target = self.specialize_locals(&goal.target, &replacements)?;
        if aliases {
            let old = goal
                .lctx
                .find(&variable)
                .expect("selected substitution local");
            if !old.user_name.is_anonymous()
                && goal
                    .lctx
                    .find_by_user_name(&old.user_name)
                    .is_some_and(|local| local.id == variable)
            {
                // Automatic index refinement must not make a user-named
                // constructor field disappear. Its new name denotes the
                // transported value through a checked let, never a retyped fvar.
                let id = FVarId(self.fresh_name()?);
                let alias = LocalDecl {
                    id,
                    user_name: old.user_name.clone(),
                    type_: self.instantiate(&old.type_)?,
                    value: Some(replacement.clone()),
                    binder_info: old.binder_info,
                    index: self.txn.lctx.len(),
                };
                eliminate::add_local(&mut self.txn.lctx, &alias);
                child.introduced.push(alias);
            }
        }
        child.lctx = self.txn.lctx.clone();
        if let Some(tag) = self.goal_tags.get(&goal.id).cloned() {
            self.goal_tags.insert(child.id.clone(), tag);
        }
        self.txn.lctx = goal.lctx.clone();
        let value = Expr::fvar(variable);
        let evidence = if reverse {
            self.symmetric_equality(&level, &alpha, &value, &replacement, Expr::fvar(witness.id))?
        } else {
            Expr::fvar(witness.id)
        };
        let mut result = app(
            Expr::const_(Name::from_components(["Eq", "rec"]), vec![universe, level]),
            [alpha, replacement, motive, hole, value, evidence],
        );
        for local in &reverted {
            if local.value.is_none() {
                result = Expr::app(result, Expr::fvar(local.id.clone()));
            }
        }
        proof.work.push(Work::Close(goal, result));
        proof.work.push(Work::Goal(child));
        Ok(replacements)
    }
}
