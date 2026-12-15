//! Applying registered `@[congr]` theorems during `simp` (mirroring
//! `Lean/Meta/Tactic/Simp/Main.lean`'s `tryUserCongr` / `simpAppUsingCongr`).
use super::*;

enum CongrArgStrategy<'a, 'b> {
    Simp {
        rules: &'b [SimpRule<'a>],
        post_index: Option<&'b PostRuleIndex>,
    },
    Direct {
        occurrence: &'b Expr,
        eq_rule: &'b Typed,
    },
}

impl Context {
    pub(in crate::source::tactics) fn has_any_congr_theorems(&self) -> bool {
        !self.source_scope.congr_theorems.is_empty()
            || self
                .txn
                .env
                .extension(&crate::congr::journal_name())
                .is_some_and(|ext| !ext.is_empty())
    }

    pub(in crate::source::tactics) fn active_congr_theorems(
        &self,
    ) -> Result<Vec<scope::congr::CongrEntry>, NatDefinitionElabError> {
        let mut entries = Vec::new();
        if self
            .txn
            .env
            .extension(&crate::congr::journal_name())
            .is_some()
        {
            for stored in crate::congr::read(&self.txn.env).map_err(|error| {
                if error == crate::congr::CongrRegistryError::Limit {
                    failure(SourceInferenceError::ResourceLimit)
                } else {
                    failure(SourceInferenceError::Congr(error))
                }
            })? {
                let active = match &stored.namespace {
                    None => true,
                    Some(ns) => {
                        self.source_scope.opened.contains(ns) || {
                            let mut cur = self.source_scope.namespace.clone();
                            let mut matched = false;
                            while !cur.is_anonymous() {
                                if &cur == ns {
                                    matched = true;
                                    break;
                                }
                                cur = cur.parent();
                            }
                            matched
                        }
                    }
                };
                if active
                    && self.txn.env.contains(&stored.entry.theorem)
                    && !entries.contains(&stored.entry)
                {
                    entries.push(stored.entry);
                }
            }
        }
        for entry in &self.source_scope.congr_theorems {
            if self.txn.env.contains(&entry.theorem) && !entries.contains(entry) {
                entries.push(entry.clone());
            }
        }
        Ok(entries)
    }

    /// Try one rewrite step on `goal.target` using any registered `@[congr]`
    /// theorem whose target function matches a closed subterm of `goal.target`.
    pub(super) fn simp_congr_theorem_goal_step(
        &mut self,
        goal: &ProofGoal,
        rules: &[SimpRule<'_>],
        post_index: Option<&PostRuleIndex>,
    ) -> Result<Option<(ProofGoal, Expr)>, NatDefinitionElabError> {
        self.simp_congr_theorem_goal_with(goal, &CongrArgStrategy::Simp { rules, post_index })
    }

    /// Try one rewrite step on `goal.target` using any registered `@[congr]`
    /// theorem by applying a single pre-built equality proof `eq_rule` (e.g.
    /// `if_pos`/`if_neg`/`dif_pos`/`dif_neg` inside `split`) to `occurrence`.
    pub(in crate::source::tactics) fn simp_congr_theorem_with_eq_rule(
        &mut self,
        goal: &ProofGoal,
        occurrence: &Expr,
        eq_rule: &Typed,
    ) -> Result<Option<(ProofGoal, Expr)>, NatDefinitionElabError> {
        self.simp_congr_theorem_goal_with(
            goal,
            &CongrArgStrategy::Direct {
                occurrence,
                eq_rule,
            },
        )
    }

    fn simp_congr_theorem_goal_with(
        &mut self,
        goal: &ProofGoal,
        strategy: &CongrArgStrategy<'_, '_>,
    ) -> Result<Option<(ProofGoal, Expr)>, NatDefinitionElabError> {
        if !self.has_any_congr_theorems() {
            return Ok(None);
        }
        self.txn.lctx = goal.lctx.clone();
        let target = self.instantiate(&goal.target)?;
        if target.has_expr_mvar() || target.has_level_mvar() {
            return Ok(None);
        }
        let Some((evidence, occurrence)) = self.simp_congr_theorem_expr(&target, strategy)? else {
            return Ok(None);
        };
        match self.rewrite_transport(goal, evidence, &occurrence, false, false) {
            Ok((next_goal, value)) => Ok(Some((next_goal, value))),
            Err(NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                TacticError::RewriteNoMatch,
            ))) => Ok(None),
            Err(error) => Err(error),
        }
    }

    fn simp_congr_theorem_expr(
        &mut self,
        target: &Expr,
        strategy: &CongrArgStrategy<'_, '_>,
    ) -> Result<Option<(Typed, Expr)>, NatDefinitionElabError> {
        let entries = self.active_congr_theorems()?;
        if entries.is_empty() {
            return Ok(None);
        }
        let mut pending = vec![target];
        let mut visited = HashSet::new();
        while let Some(sub) = pending.pop() {
            self.tick()?;
            if !visited.insert(sub.allocation_identity()) {
                continue;
            }
            if !sub.has_loose_bvars() {
                let (head, args) = simp_key_spine(sub);
                if let ExprNode::Const { name, .. } = head.node() {
                    let mut matching: Vec<(usize, &scope::congr::CongrEntry)> = entries
                        .iter()
                        .enumerate()
                        .filter(|(_, entry)| entry.target_fn == *name && entry.arity == args.len())
                        .collect();
                    if !matching.is_empty() {
                        // Highest priority first; break ties by later registration first.
                        matching.sort_by(|(i_a, a), (i_b, b)| {
                            b.priority.cmp(&a.priority).then_with(|| i_b.cmp(i_a))
                        });
                        for (_, entry) in matching {
                            if let Some(evidence) =
                                self.try_congr_theorem_at_node(entry, sub, strategy)?
                            {
                                return Ok(Some((evidence, sub.clone())));
                            }
                        }
                    }
                }
            }
            for child in self.simp_visited_children(sub).into_iter().rev() {
                pending.push(child);
            }
        }
        Ok(None)
    }

    fn try_congr_theorem_at_node(
        &mut self,
        entry: &scope::congr::CongrEntry,
        sub: &Expr,
        strategy: &CongrArgStrategy<'_, '_>,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        if !self.txn.env.contains(&entry.theorem) {
            return Ok(None);
        }
        let mut trial = self.rewrite_trial();
        let attempt = (|| -> Result<Option<Typed>, NatDefinitionElabError> {
            let mut thm = trial.constant(&entry.theorem)?;
            let mut params: Vec<(MVarId, BinderInfo, Expr)> = Vec::new();
            loop {
                trial.tick()?;
                thm.type_ = trial.whnf_with_transparency(
                    &thm.type_,
                    UnificationTransparency::Instances,
                    true,
                )?;
                let ExprNode::ForallE {
                    binder_type,
                    body,
                    binder_info,
                    ..
                } = thm.type_.node()
                else {
                    break;
                };
                let domain = binder_type.clone();
                let body = body.clone();
                let info = *binder_info;
                let arg = if info == BinderInfo::InstImplicit {
                    trial.instance_hole(domain.clone())?
                } else {
                    trial.hole(domain.clone())?
                };
                if let ExprNode::MVar { id } = arg.node() {
                    params.push((id.clone(), info, domain));
                }
                thm.type_ = trial.substitute(&body, &arg)?;
                thm.value = Expr::app(thm.value, arg);
            }
            let Some((_, eq_lhs, _)) = congr_eq_or_iff(&thm.type_) else {
                return Ok(None);
            };
            let eq_lhs = eq_lhs.clone();
            let mut match_budget = UnificationBudget::new(trial.kernel);
            match_budget.transparency = UnificationTransparency::Abbreviations;
            match_budget.zeta_delta = false;
            match_budget.offset_constraints = true;
            if let Err(err) =
                trial
                    .txn
                    .unify_many_with(&[(eq_lhs, sub.clone())], match_budget, &|| false)
            {
                let wrapped = failure(SourceInferenceError::Unification(Box::new(err)));
                if Self::rewrite_nonmatch(&wrapped) {
                    return Ok(None);
                }
                return Err(wrapped);
            }
            let mut any_changed = false;
            for (param_id, binder_info, _) in &params {
                trial.tick()?;
                if *binder_info != BinderInfo::Default || trial.txn.mvars.is_assigned(param_id) {
                    continue;
                }
                let Some(decl) = trial.txn.mvars.get_decl(param_id).cloned() else {
                    return Ok(None);
                };
                let mut hyp_ty = trial.instantiate(&decl.type_)?;
                let saved_lctx = trial.txn.lctx.clone();
                let mut y_locals = Vec::new();
                loop {
                    trial.tick()?;
                    hyp_ty = trial.whnf_with_transparency(
                        &hyp_ty,
                        UnificationTransparency::Instances,
                        true,
                    )?;
                    let ExprNode::ForallE {
                        binder_name,
                        binder_type,
                        body,
                        binder_info: y_info,
                    } = hyp_ty.node()
                    else {
                        break;
                    };
                    let y_id = FVarId(trial.fresh_name()?);
                    let y_decl = trial
                        .txn
                        .lctx
                        .add_param(
                            y_id.clone(),
                            binder_name.clone(),
                            binder_type.clone(),
                            *y_info,
                        )
                        .clone();
                    y_locals.push(y_decl);
                    hyp_ty = trial.substitute(body, &Expr::fvar(y_id))?;
                }
                let Some((hyp_is_iff, x_lhs, x_rhs)) = congr_eq_or_iff(&hyp_ty) else {
                    trial.txn.lctx = saved_lctx;
                    continue;
                };
                let eq_parts = if !hyp_is_iff {
                    equality_target(&hyp_ty)
                } else {
                    None
                };
                let x_lhs = trial.instantiate(x_lhs)?;
                let x_rhs = trial.instantiate(x_rhs)?;
                if y_locals.is_empty() {
                    trial.txn.lctx = saved_lctx;
                    let ExprNode::MVar { id: rhs_id } = x_rhs.node() else {
                        return Ok(None);
                    };
                    if trial.txn.mvars.is_assigned(rhs_id) {
                        return Ok(None);
                    }
                    let rewritten = if !x_lhs.has_expr_mvar() && !x_lhs.has_level_mvar() {
                        match strategy {
                            CongrArgStrategy::Simp { rules, post_index } => {
                                trial.simp_congr_arg_step(&x_lhs, rules, *post_index)?
                            }
                            CongrArgStrategy::Direct {
                                occurrence,
                                eq_rule,
                            } => trial.simp_congr_direct_arg_step(&x_lhs, occurrence, eq_rule)?,
                        }
                    } else {
                        None
                    };
                    let (rhs_val, hyp_proof) = if let Some((new_lhs, eq_proof)) = rewritten {
                        any_changed = true;
                        let proof = if hyp_is_iff {
                            trial.congr_eq_to_iff(&x_lhs, &new_lhs, eq_proof)?
                        } else {
                            eq_proof
                        };
                        (new_lhs, proof)
                    } else {
                        let proof = if hyp_is_iff {
                            trial.congr_iff_refl(&x_lhs)?
                        } else {
                            let Some((level, alpha, _, _)) = eq_parts else {
                                return Ok(None);
                            };
                            app(
                                Expr::const_(Name::from_components(["Eq", "refl"]), vec![level]),
                                [alpha, x_lhs.clone()],
                            )
                        };
                        (x_lhs, proof)
                    };
                    let mut budget = UnificationBudget::new(trial.kernel);
                    budget.transparency = UnificationTransparency::Default;
                    if let Err(err) = trial.txn.unify_many_with(
                        &[
                            (Expr::mvar(rhs_id.clone()), rhs_val),
                            (Expr::mvar(param_id.clone()), hyp_proof),
                        ],
                        budget,
                        &|| false,
                    ) {
                        let wrapped = failure(SourceInferenceError::Unification(Box::new(err)));
                        if Self::rewrite_nonmatch(&wrapped) {
                            return Ok(None);
                        }
                        return Err(wrapped);
                    }
                } else {
                    let (rhs_head, rhs_args) = simp_key_spine(&x_rhs);
                    let ExprNode::MVar { id: rhs_fn_id } = rhs_head.node() else {
                        trial.txn.lctx = saved_lctx;
                        return Ok(None);
                    };
                    if trial.txn.mvars.is_assigned(rhs_fn_id) || rhs_args.len() != y_locals.len() {
                        trial.txn.lctx = saved_lctx;
                        return Ok(None);
                    }
                    // Verify `x_rhs` applies `rhs_fn_id` to `y_locals` in exact order.
                    for (arg, local) in rhs_args.iter().zip(&y_locals) {
                        if !matches!(arg.node(), ExprNode::FVar { id } if *id == local.id) {
                            trial.txn.lctx = saved_lctx;
                            return Ok(None);
                        }
                    }
                    let mut rhs_fn_val = x_lhs.clone();
                    let mut hyp_proof = if hyp_is_iff {
                        trial.congr_iff_refl(&x_lhs)?
                    } else {
                        let Some((level, alpha, _, _)) = eq_parts else {
                            trial.txn.lctx = saved_lctx;
                            return Ok(None);
                        };
                        app(
                            Expr::const_(Name::from_components(["Eq", "refl"]), vec![level]),
                            [alpha, x_lhs.clone()],
                        )
                    };
                    for local in y_locals.iter().rev() {
                        let domain = trial.instantiate(&local.type_)?;
                        rhs_fn_val = rhs_fn_val
                            .abstract_fvar(&local.id, 0)
                            .map_err(|_| failure(SourceInferenceError::Scope))?;
                        rhs_fn_val = Expr::lam(
                            local.user_name.clone(),
                            domain.clone(),
                            rhs_fn_val,
                            local.binder_info,
                        );
                        hyp_proof = hyp_proof
                            .abstract_fvar(&local.id, 0)
                            .map_err(|_| failure(SourceInferenceError::Scope))?;
                        hyp_proof = Expr::lam(
                            local.user_name.clone(),
                            domain,
                            hyp_proof,
                            local.binder_info,
                        );
                    }
                    trial.txn.lctx = saved_lctx;
                    let mut budget = UnificationBudget::new(trial.kernel);
                    budget.transparency = UnificationTransparency::Default;
                    if let Err(err) = trial.txn.unify_many_with(
                        &[
                            (Expr::mvar(rhs_fn_id.clone()), rhs_fn_val),
                            (Expr::mvar(param_id.clone()), hyp_proof),
                        ],
                        budget,
                        &|| false,
                    ) {
                        let wrapped = failure(SourceInferenceError::Unification(Box::new(err)));
                        if Self::rewrite_nonmatch(&wrapped) {
                            return Ok(None);
                        }
                        return Err(wrapped);
                    }
                }
            }
            if !any_changed {
                return Ok(None);
            }
            if let Err(err) = trial.resolve_instances(false) {
                if Self::rewrite_nonmatch(&err)
                    || matches!(
                        err,
                        NatDefinitionElabError::Inference(
                            SourceInferenceError::InstanceSynthesisRequired(_)
                                | SourceInferenceError::TypeMismatch { .. }
                        )
                    )
                {
                    return Ok(None);
                }
                return Err(err);
            }
            if let Err(err) = trial.flush(false) {
                if Self::rewrite_nonmatch(&err)
                    || matches!(
                        err,
                        NatDefinitionElabError::Inference(
                            SourceInferenceError::InstanceSynthesisRequired(_)
                                | SourceInferenceError::TypeMismatch { .. }
                        )
                    )
                {
                    return Ok(None);
                }
                return Err(err);
            }
            let final_val = trial.instantiate(&thm.value)?;
            let final_ty = trial.instantiate(&thm.type_)?;
            if final_val.has_expr_mvar()
                || final_ty.has_expr_mvar()
                || final_val.has_level_mvar()
                || final_ty.has_level_mvar()
            {
                return Ok(None);
            }
            let eq_rule = trial.equivalence_rewrite_rule(Typed {
                value: final_val,
                type_: final_ty,
            })?;
            let Some((_, _, from, to)) = equality_target(&eq_rule.type_) else {
                return Ok(None);
            };
            if trial.rewrite_same(&from, &to)? {
                return Ok(None);
            }
            Ok(Some(eq_rule))
        })();
        self.charge_rewrite_trial(&trial);
        match attempt? {
            Some(evidence) => {
                let spent = self.txn.budget.heartbeats_consumed;
                *self = trial;
                self.txn.budget.heartbeats_consumed = spent;
                Ok(Some(evidence))
            }
            None => Ok(None),
        }
    }

    fn simp_congr_direct_arg_step(
        &mut self,
        arg: &Expr,
        occurrence: &Expr,
        eq_rule: &Typed,
    ) -> Result<Option<(Expr, Expr)>, NatDefinitionElabError> {
        let before = self.rewrite_trial();
        match self.simp_occurrence_equality(arg, occurrence, eq_rule.clone(), false) {
            Ok((next, eq)) if !self.rewrite_same(arg, &next)? => Ok(Some((next, eq.value))),
            Ok(_)
            | Err(NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                TacticError::RewriteNoMatch | TacticError::ApplyMismatch,
            ))) => {
                self.restore_simp_trial(before);
                Ok(None)
            }
            Err(error) => Err(error),
        }
    }

    fn simp_congr_arg_step(
        &mut self,
        arg: &Expr,
        rules: &[SimpRule<'_>],
        post_index: Option<&PostRuleIndex>,
    ) -> Result<Option<(Expr, Expr)>, NatDefinitionElabError> {
        // 0. Try conditional reductions (`if_pos`/`if_neg`/`dif_pos`/`dif_neg`) and pre-theorems.
        let run_pre = match post_index {
            Some(index) => {
                let pre_index = self.simp_visited_target_index(arg)?;
                self.simp_pre_may_apply(arg, rules, index, pre_index.as_ref())?
            }
            None => true,
        };
        if run_pre {
            let before = self.rewrite_trial();
            if let Some((_, (evidence, occurrence, reverse))) =
                self.simp_pre_rewrite(rules, arg, |this, rule| {
                    Ok(this
                        .simp_rule_evidence(arg, rule, rules, None, false)?
                        .map(|(ev, occ, rev, place)| ((ev, occ, rev), place)))
                })?
            {
                let evidence = self.equivalence_rewrite_rule(evidence)?;
                match self.simp_occurrence_equality(arg, &occurrence, evidence, reverse) {
                    Ok((next, eq)) if !self.rewrite_same(arg, &next)? => {
                        return Ok(Some((next, eq.value)));
                    }
                    Ok(_)
                    | Err(NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                        TacticError::RewriteNoMatch | TacticError::ApplyMismatch,
                    ))) => self.restore_simp_trial(before),
                    Err(error) => return Err(error),
                }
            } else {
                self.restore_simp_trial(before);
            }
        }
        // 1. Try explicit/registered definition unfolding rules first (e.g. `simp only [guard]`).
        let unfold_indices: Vec<usize> = match post_index {
            Some(index) => index.unfold_rules.clone(),
            None => (0..rules.len()).collect(),
        };
        for idx in unfold_indices {
            let rule = &rules[idx];
            if let UnfoldResult::Changed(unfolded) = self.unfold_simp_rule(rule, arg)?
                && !self.rewrite_same(arg, &unfolded)?
            {
                let Some(alpha) = self.known_type(arg)? else {
                    continue;
                };
                let Some(sort) = self.known_type(&alpha)? else {
                    continue;
                };
                let level = self.sort_level(&Typed {
                    value: alpha.clone(),
                    type_: sort,
                })?;
                let proof = app(
                    Expr::const_(Name::from_components(["Eq", "refl"]), vec![level]),
                    [alpha, arg.clone()],
                );
                return Ok(Some((unfolded, proof)));
            }
        }
        // 2. Try post-order node-first theorem rewrites (e.g. `simp only [filter_some]`).
        let mut run_fallback = post_index.is_none();
        if let Some(index) = post_index {
            let before = self.rewrite_trial();
            match self.simp_post_node_first_expr(arg, rules, rules, index, true)? {
                NodeFirstExpr::Matched(evidence, occurrence, reverse) => {
                    let evidence = self.equivalence_rewrite_rule(evidence)?;
                    let (next, eq) =
                        self.simp_occurrence_equality(arg, &occurrence, evidence, reverse)?;
                    if !self.rewrite_same(arg, &next)? {
                        return Ok(Some((next, eq.value)));
                    }
                    self.restore_simp_trial(before);
                }
                NodeFirstExpr::NoClosedMatch => {
                    self.restore_simp_trial(before);
                }
                NodeFirstExpr::FallbackFull => {
                    self.restore_simp_trial(before);
                    run_fallback = true;
                }
            }
        }
        // 3. Fallback to ordinary theorem rule evidence when `post_index` is absent or deferred.
        if run_fallback {
            for rule in rules {
                if !rule.post()
                    || matches!(
                        rule,
                        SimpRule::Conditional { .. }
                            | SimpRule::Decide
                            | SimpRule::Ac
                            | SimpRule::Arith
                            | SimpRule::Simprocs(_)
                            | SimpRule::SetBoundary(_)
                            | SimpRule::AutoUnfold(_)
                    )
                    || self.simp_unfold_selection_for_rule(rule)?.is_some()
                {
                    continue;
                }
                let before = self.rewrite_trial();
                if let Some((evidence, occurrence, reverse, _)) =
                    self.simp_rule_evidence(arg, rule, rules, None, false)?
                {
                    let evidence = self.equivalence_rewrite_rule(evidence)?;
                    let (next, eq) =
                        self.simp_occurrence_equality(arg, &occurrence, evidence, reverse)?;
                    if !self.rewrite_same(arg, &next)? {
                        return Ok(Some((next, eq.value)));
                    }
                }
                self.restore_simp_trial(before);
            }
        }
        Ok(None)
    }

    fn congr_iff_refl(&mut self, prop: &Expr) -> Result<Expr, NatDefinitionElabError> {
        let name = Name::from_components(["Iff", "refl"]);
        let _ = self.constant(&name)?;
        Ok(Expr::app(Expr::const_(name, Vec::new()), prop.clone()))
    }

    fn congr_eq_to_iff(
        &mut self,
        lhs: &Expr,
        rhs: &Expr,
        eq_proof: Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        let name = Name::from_components(["Iff", "of_eq"]);
        let _ = self.constant(&name)?;
        Ok(app(
            Expr::const_(name, Vec::new()),
            [lhs.clone(), rhs.clone(), eq_proof],
        ))
    }
}

fn congr_eq_or_iff(expr: &Expr) -> Option<(bool, &Expr, &Expr)> {
    let (head, args) = simp_key_spine(expr);
    let ExprNode::Const { name, .. } = head.node() else {
        return None;
    };
    if *name == Name::from_components(["Eq"]) && args.len() == 3 {
        Some((false, args[1], args[2]))
    } else if *name == Name::from_components(["Iff"]) && args.len() == 2 {
        Some((true, args[0], args[1]))
    } else {
        None
    }
}
