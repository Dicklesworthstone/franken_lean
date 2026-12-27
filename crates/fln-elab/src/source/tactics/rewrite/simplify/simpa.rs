//! Simplify the goal and evidence independently, then require actual closure.
//! Evidence enters through the outer heap term driver; attempts retain work.
use super::*;

fn replace_mvars_with_fvars(expr: &Expr, map: &HashMap<MVarId, FVarId>) -> Expr {
    if map.is_empty() || !expr.has_expr_mvar() {
        return expr.clone();
    }
    enum Frame<'a> {
        Visit(&'a Expr),
        Rebuild(&'a Expr),
    }
    let mut stack = vec![Frame::Visit(expr)];
    let mut results: HashMap<usize, Expr> = HashMap::new();
    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Visit(node) => {
                let id = node.allocation_identity();
                if results.contains_key(&id) {
                    continue;
                }
                if !node.has_expr_mvar() {
                    results.insert(id, node.clone());
                    continue;
                }
                match node.node() {
                    ExprNode::MVar { id: mvar_id } => {
                        let replaced = map
                            .get(mvar_id)
                            .map(|fvar| Expr::fvar(fvar.clone()))
                            .unwrap_or_else(|| node.clone());
                        results.insert(id, replaced);
                    }
                    ExprNode::App { f, a } => {
                        stack.push(Frame::Rebuild(node));
                        stack.push(Frame::Visit(a));
                        stack.push(Frame::Visit(f));
                    }
                    ExprNode::Lam {
                        binder_type, body, ..
                    }
                    | ExprNode::ForallE {
                        binder_type, body, ..
                    } => {
                        stack.push(Frame::Rebuild(node));
                        stack.push(Frame::Visit(body));
                        stack.push(Frame::Visit(binder_type));
                    }
                    ExprNode::LetE {
                        type_, value, body, ..
                    } => {
                        stack.push(Frame::Rebuild(node));
                        stack.push(Frame::Visit(body));
                        stack.push(Frame::Visit(value));
                        stack.push(Frame::Visit(type_));
                    }
                    ExprNode::Proj { expr: inner, .. } | ExprNode::MData { expr: inner, .. } => {
                        stack.push(Frame::Rebuild(node));
                        stack.push(Frame::Visit(inner));
                    }
                    ExprNode::BVar { .. }
                    | ExprNode::FVar { .. }
                    | ExprNode::Sort { .. }
                    | ExprNode::Const { .. }
                    | ExprNode::Lit { .. } => {
                        results.insert(id, node.clone());
                    }
                }
            }
            Frame::Rebuild(node) => {
                let id = node.allocation_identity();
                if results.contains_key(&id) {
                    continue;
                }
                let rebuilt = match node.node() {
                    ExprNode::App { f, a } => {
                        let nf = &results[&f.allocation_identity()];
                        let na = &results[&a.allocation_identity()];
                        if nf.allocation_identity() == f.allocation_identity()
                            && na.allocation_identity() == a.allocation_identity()
                        {
                            node.clone()
                        } else {
                            Expr::app(nf.clone(), na.clone())
                        }
                    }
                    ExprNode::Lam {
                        binder_name,
                        binder_type,
                        body,
                        binder_info,
                    } => {
                        let nt = &results[&binder_type.allocation_identity()];
                        let nb = &results[&body.allocation_identity()];
                        if nt.allocation_identity() == binder_type.allocation_identity()
                            && nb.allocation_identity() == body.allocation_identity()
                        {
                            node.clone()
                        } else {
                            Expr::lam(binder_name.clone(), nt.clone(), nb.clone(), *binder_info)
                        }
                    }
                    ExprNode::ForallE {
                        binder_name,
                        binder_type,
                        body,
                        binder_info,
                    } => {
                        let nt = &results[&binder_type.allocation_identity()];
                        let nb = &results[&body.allocation_identity()];
                        if nt.allocation_identity() == binder_type.allocation_identity()
                            && nb.allocation_identity() == body.allocation_identity()
                        {
                            node.clone()
                        } else {
                            Expr::forall_e(
                                binder_name.clone(),
                                nt.clone(),
                                nb.clone(),
                                *binder_info,
                            )
                        }
                    }
                    ExprNode::LetE {
                        decl_name,
                        type_,
                        value,
                        body,
                        non_dep,
                    } => {
                        let nt = &results[&type_.allocation_identity()];
                        let nv = &results[&value.allocation_identity()];
                        let nb = &results[&body.allocation_identity()];
                        if nt.allocation_identity() == type_.allocation_identity()
                            && nv.allocation_identity() == value.allocation_identity()
                            && nb.allocation_identity() == body.allocation_identity()
                        {
                            node.clone()
                        } else {
                            Expr::let_e(
                                decl_name.clone(),
                                nt.clone(),
                                nv.clone(),
                                nb.clone(),
                                *non_dep,
                            )
                        }
                    }
                    ExprNode::Proj {
                        struct_name,
                        idx,
                        expr: inner,
                    } => {
                        let ni = &results[&inner.allocation_identity()];
                        if ni.allocation_identity() == inner.allocation_identity() {
                            node.clone()
                        } else {
                            Expr::proj(struct_name.clone(), *idx, ni.clone())
                        }
                    }
                    ExprNode::MData { data, expr: inner } => {
                        let ni = &results[&inner.allocation_identity()];
                        if ni.allocation_identity() == inner.allocation_identity() {
                            node.clone()
                        } else {
                            Expr::mdata(data.clone(), ni.clone())
                        }
                    }
                    _ => node.clone(),
                };
                results.insert(id, rebuilt);
            }
        }
    }
    results
        .remove(&expr.allocation_identity())
        .unwrap_or_else(|| expr.clone())
}

fn replace_fvars_with_mvars(expr: &Expr, map: &HashMap<FVarId, MVarId>) -> Expr {
    if map.is_empty() || !expr.has_fvar() {
        return expr.clone();
    }
    enum Frame<'a> {
        Visit(&'a Expr),
        Rebuild(&'a Expr),
    }
    let mut stack = vec![Frame::Visit(expr)];
    let mut results: HashMap<usize, Expr> = HashMap::new();
    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Visit(node) => {
                let id = node.allocation_identity();
                if results.contains_key(&id) {
                    continue;
                }
                if !node.has_fvar() {
                    results.insert(id, node.clone());
                    continue;
                }
                match node.node() {
                    ExprNode::FVar { id: fvar_id } => {
                        let replaced = map
                            .get(fvar_id)
                            .map(|mvar| Expr::mvar(mvar.clone()))
                            .unwrap_or_else(|| node.clone());
                        results.insert(id, replaced);
                    }
                    ExprNode::App { f, a } => {
                        stack.push(Frame::Rebuild(node));
                        stack.push(Frame::Visit(a));
                        stack.push(Frame::Visit(f));
                    }
                    ExprNode::Lam {
                        binder_type, body, ..
                    }
                    | ExprNode::ForallE {
                        binder_type, body, ..
                    } => {
                        stack.push(Frame::Rebuild(node));
                        stack.push(Frame::Visit(body));
                        stack.push(Frame::Visit(binder_type));
                    }
                    ExprNode::LetE {
                        type_, value, body, ..
                    } => {
                        stack.push(Frame::Rebuild(node));
                        stack.push(Frame::Visit(body));
                        stack.push(Frame::Visit(value));
                        stack.push(Frame::Visit(type_));
                    }
                    ExprNode::Proj { expr: inner, .. } | ExprNode::MData { expr: inner, .. } => {
                        stack.push(Frame::Rebuild(node));
                        stack.push(Frame::Visit(inner));
                    }
                    ExprNode::BVar { .. }
                    | ExprNode::MVar { .. }
                    | ExprNode::Sort { .. }
                    | ExprNode::Const { .. }
                    | ExprNode::Lit { .. } => {
                        results.insert(id, node.clone());
                    }
                }
            }
            Frame::Rebuild(node) => {
                let id = node.allocation_identity();
                if results.contains_key(&id) {
                    continue;
                }
                let rebuilt = match node.node() {
                    ExprNode::App { f, a } => {
                        let nf = &results[&f.allocation_identity()];
                        let na = &results[&a.allocation_identity()];
                        if nf.allocation_identity() == f.allocation_identity()
                            && na.allocation_identity() == a.allocation_identity()
                        {
                            node.clone()
                        } else {
                            Expr::app(nf.clone(), na.clone())
                        }
                    }
                    ExprNode::Lam {
                        binder_name,
                        binder_type,
                        body,
                        binder_info,
                    } => {
                        let nt = &results[&binder_type.allocation_identity()];
                        let nb = &results[&body.allocation_identity()];
                        if nt.allocation_identity() == binder_type.allocation_identity()
                            && nb.allocation_identity() == body.allocation_identity()
                        {
                            node.clone()
                        } else {
                            Expr::lam(binder_name.clone(), nt.clone(), nb.clone(), *binder_info)
                        }
                    }
                    ExprNode::ForallE {
                        binder_name,
                        binder_type,
                        body,
                        binder_info,
                    } => {
                        let nt = &results[&binder_type.allocation_identity()];
                        let nb = &results[&body.allocation_identity()];
                        if nt.allocation_identity() == binder_type.allocation_identity()
                            && nb.allocation_identity() == body.allocation_identity()
                        {
                            node.clone()
                        } else {
                            Expr::forall_e(
                                binder_name.clone(),
                                nt.clone(),
                                nb.clone(),
                                *binder_info,
                            )
                        }
                    }
                    ExprNode::LetE {
                        decl_name,
                        type_,
                        value,
                        body,
                        non_dep,
                    } => {
                        let nt = &results[&type_.allocation_identity()];
                        let nv = &results[&value.allocation_identity()];
                        let nb = &results[&body.allocation_identity()];
                        if nt.allocation_identity() == type_.allocation_identity()
                            && nv.allocation_identity() == value.allocation_identity()
                            && nb.allocation_identity() == body.allocation_identity()
                        {
                            node.clone()
                        } else {
                            Expr::let_e(
                                decl_name.clone(),
                                nt.clone(),
                                nv.clone(),
                                nb.clone(),
                                *non_dep,
                            )
                        }
                    }
                    ExprNode::Proj {
                        struct_name,
                        idx,
                        expr: inner,
                    } => {
                        let ni = &results[&inner.allocation_identity()];
                        if ni.allocation_identity() == inner.allocation_identity() {
                            node.clone()
                        } else {
                            Expr::proj(struct_name.clone(), *idx, ni.clone())
                        }
                    }
                    ExprNode::MData { data, expr: inner } => {
                        let ni = &results[&inner.allocation_identity()];
                        if ni.allocation_identity() == inner.allocation_identity() {
                            node.clone()
                        } else {
                            Expr::mdata(data.clone(), ni.clone())
                        }
                    }
                    _ => node.clone(),
                };
                results.insert(id, rebuilt);
            }
        }
    }
    results
        .remove(&expr.allocation_identity())
        .unwrap_or_else(|| expr.clone())
}

impl Context {
    /// Freeze unassigned `Natural` non-instance `evidence_holes` appearing in
    /// `term.type_` into temporary opaque FVars in a working `LocalContext`
    /// while running `simp` on `term.type_`, then thaw them back to their
    /// original `MVarId`s before unifying with `goal.target`.
    ///
    /// This mirrors Lean 4's `simp` treating caller-owned metavariables as
    /// opaque during rewriting (so rules like `exists_prop` fire on
    /// `∃ m, ∃ _ : m < ?n + 1, p m` without prematurely instantiating `?n`).
    #[allow(clippy::too_many_arguments)]
    fn simpa_candidate_frozen(
        &mut self,
        mut goal: ProofGoal,
        rules: &[SimpRule<'_>],
        term: Typed,
        deferred_evidence: Option<Typed>,
        evidence_holes: Vec<MVarId>,
        prior_holes: HashSet<MVarId>,
        use_reducible: bool,
        tactic_start: usize,
        freeze_candidates: Vec<(MVarId, FVarId, Name, Expr)>,
    ) -> Result<(), NatDefinitionElabError> {
        goal.no_implicit_lambda = true;
        let mut base_work_lctx = goal.lctx.clone();
        let mut mvar_to_fvar = HashMap::with_capacity(freeze_candidates.len());
        let mut fvar_to_mvar = HashMap::with_capacity(freeze_candidates.len());
        for (mvar_id, fvar_id, fvar_name, fvar_type) in freeze_candidates {
            base_work_lctx.add_param(fvar_id.clone(), fvar_name, fvar_type, BinderInfo::Default);
            mvar_to_fvar.insert(mvar_id.clone(), fvar_id.clone());
            fvar_to_mvar.insert(fvar_id, mvar_id);
        }
        let name = self.fresh_name()?;
        let init_id = FVarId(self.fresh_name()?);
        let init_type = replace_mvars_with_fvars(&term.type_, &mvar_to_fvar);
        let mut current_id = init_id.clone();
        let mut current_type = init_type;
        let mut step_chain: Vec<(FVarId, Expr, Expr)> = Vec::new();
        let mut history = Vec::new();
        let mut steps = 0;
        let post_index = self.build_post_rule_index(rules)?;
        let permute = post_index.permute;

        let saved_lctx = goal.lctx.clone();
        let loop_result: Result<Expr, NatDefinitionElabError> = (|| {
            loop {
                self.tick()?;
                let mut work_lctx = base_work_lctx.clone();
                work_lctx.add_param(
                    current_id.clone(),
                    name.clone(),
                    current_type.clone(),
                    BinderInfo::Default,
                );
                let local = work_lctx
                    .find(&current_id)
                    .cloned()
                    .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                self.txn.lctx = work_lctx;
                let target = self.instantiate(&local.type_)?;
                for old in &history {
                    self.tick()?;
                    if self.rewrite_same(old, &target)? {
                        return Err(error(TacticError::SimplificationCycle));
                    }
                }
                let index = self.simp_target_index(&target)?;
                history.push(target.clone());
                let pre_index = self.simp_visited_target_index(&target)?;
                let mut next_replacement: Option<Typed> = None;

                if self.simp_pre_may_apply(&target, rules, &post_index, pre_index.as_ref())? {
                    let original = self.rewrite_trial();
                    if let Some((_, (replacement, _))) =
                        self.simp_pre_rewrite(rules, &target, |this, rule| {
                            this.simp_hypothesis_step(&local, rule, rules)
                        })?
                    {
                        if self.simpa_replacement_leaks_mvar(
                            &replacement,
                            &prior_holes,
                            &evidence_holes,
                        ) {
                            self.restore_simp_trial(original);
                        } else {
                            next_replacement = Some(replacement);
                        }
                    } else {
                        self.restore_simp_trial(original);
                    }
                }
                if next_replacement.is_none()
                    && let Some(normalized) = self.simp_normalize(&target)?
                {
                    next_replacement = Some(Typed {
                        value: Expr::fvar(local.id.clone()),
                        type_: normalized,
                    });
                }
                if next_replacement.is_none() {
                    let mut fallback_full = post_index.has_auto_unfold
                        || target.has_expr_mvar()
                        || target.has_level_mvar();
                    if !fallback_full {
                        let original = self.rewrite_trial();
                        match self.simp_post_node_first_expr(
                            &target,
                            rules,
                            rules,
                            &post_index,
                            permute,
                        )? {
                            NodeFirstExpr::Matched(evidence, occurrence, reverse, _) => {
                                match self.rewrite_hypothesis_value(
                                    &local,
                                    evidence,
                                    &occurrence,
                                    reverse,
                                    false,
                                ) {
                                    Ok(replacement)
                                        if !self.simpa_replacement_leaks_mvar(
                                            &replacement,
                                            &prior_holes,
                                            &evidence_holes,
                                        ) =>
                                    {
                                        next_replacement = Some(replacement);
                                    }
                                    Ok(_) => self.restore_simp_trial(original),
                                    Err(NatDefinitionElabError::Inference(
                                        SourceInferenceError::Tactic(TacticError::RewriteNoMatch),
                                    )) => self.restore_simp_trial(original),
                                    Err(error) => return Err(error),
                                }
                            }
                            NodeFirstExpr::NoClosedMatch => {
                                self.restore_simp_trial(original);
                                if index.as_ref().is_none_or(|idx| idx.has_binder) {
                                    let before_binder = self.rewrite_trial();
                                    match self.simp_post_node_first_binder(
                                        &target,
                                        rules,
                                        rules,
                                        &post_index,
                                        permute,
                                    )? {
                                        NodeFirstExpr::Matched(
                                            evidence,
                                            occurrence,
                                            reverse,
                                            _,
                                        ) => {
                                            match self.rewrite_hypothesis_value(
                                                &local,
                                                evidence,
                                                &occurrence,
                                                reverse,
                                                false,
                                            ) {
                                                Ok(replacement)
                                                    if !self.simpa_replacement_leaks_mvar(
                                                        &replacement,
                                                        &prior_holes,
                                                        &evidence_holes,
                                                    ) =>
                                                {
                                                    next_replacement = Some(replacement);
                                                }
                                                Ok(_) => self.restore_simp_trial(before_binder),
                                                Err(NatDefinitionElabError::Inference(
                                                    SourceInferenceError::Tactic(
                                                        TacticError::RewriteNoMatch,
                                                    ),
                                                )) => self.restore_simp_trial(before_binder),
                                                Err(error) => return Err(error),
                                            }
                                        }
                                        NodeFirstExpr::NoClosedMatch => {
                                            self.restore_simp_trial(before_binder);
                                        }
                                        NodeFirstExpr::FallbackFull => {
                                            self.restore_simp_trial(before_binder);
                                            fallback_full = true;
                                        }
                                    }
                                }
                            }
                            NodeFirstExpr::FallbackFull => {
                                self.restore_simp_trial(original);
                                fallback_full = true;
                            }
                        }
                    }
                    if next_replacement.is_none() {
                        let extra_indices: Vec<usize> = if fallback_full {
                            let places = post_index.places(rules, index.as_ref());
                            places.unwrap_or_else(|| (0..rules.len()).collect())
                        } else {
                            let mut extra = Vec::new();
                            extra.extend_from_slice(&post_index.unfold_rules);
                            extra.extend_from_slice(&post_index.procedure_rules);
                            if post_index.has_decide {
                                for (idx, rule) in rules.iter().enumerate() {
                                    if matches!(rule, SimpRule::Decide) {
                                        extra.push(idx);
                                    }
                                }
                            }
                            extra.sort_unstable();
                            extra
                        };
                        for rule_idx in extra_indices {
                            let rule = &rules[rule_idx];
                            if !self.simp_rule_admitted(rule, index.as_ref(), SimpKeySide::Rewrite)
                            {
                                continue;
                            }
                            self.tick()?;
                            let original = self.rewrite_trial();
                            let Some(((replacement, _), _)) =
                                self.simp_hypothesis_step(&local, rule, rules)?
                            else {
                                self.restore_simp_trial(original);
                                continue;
                            };
                            if self.simpa_replacement_leaks_mvar(
                                &replacement,
                                &prior_holes,
                                &evidence_holes,
                            ) {
                                self.restore_simp_trial(original);
                                continue;
                            }
                            next_replacement = Some(replacement);
                            break;
                        }
                    }
                }
                if let Some(replacement) = next_replacement {
                    if steps >= MAX_SIMPLIFICATION_STEPS {
                        return Err(failure(SourceInferenceError::ResourceLimit));
                    }
                    let next_type = self.instantiate(&replacement.type_)?;
                    let next_value = self.instantiate(&replacement.value)?;
                    let next_id = FVarId(self.fresh_name()?);
                    step_chain.push((next_id.clone(), next_type.clone(), next_value));
                    current_id = next_id;
                    current_type = next_type;
                    steps += 1;
                    continue;
                }
                return Ok(target);
            }
        })();
        self.txn.lctx = saved_lctx;
        let final_frozen_type = loop_result?;

        let final_type = replace_fvars_with_mvars(&final_frozen_type, &fvar_to_mvar);
        let final_value = if step_chain.is_empty() {
            term.value
        } else {
            let mut thawed: Vec<(FVarId, Expr, Expr)> = step_chain
                .into_iter()
                .map(|(id, ty, val)| {
                    (
                        id,
                        replace_fvars_with_mvars(&ty, &fvar_to_mvar),
                        replace_fvars_with_mvars(&val, &fvar_to_mvar),
                    )
                })
                .collect();
            let (_, _, mut acc) = thawed.pop().expect("non-empty step_chain");
            while let Some((step_id, step_ty, step_val)) = thawed.pop() {
                let body = acc
                    .abstract_fvar(&step_id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?;
                acc = if body.has_loose_bvar(0) {
                    Expr::let_e(name.clone(), step_ty, step_val, body, false)
                } else {
                    body
                };
            }
            let body = acc
                .abstract_fvar(&init_id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            if body.has_loose_bvar(0) {
                Expr::let_e(name, term.type_, term.value, body, false)
            } else {
                body
            }
        };

        let completion = SimpaCompletion {
            evidence: Typed {
                value: final_value,
                type_: final_type,
            },
            deferred_evidence,
            holes: evidence_holes,
            prior_holes,
            use_reducible,
            tactic_start,
        };
        self.finish_simpa_completion(goal, &completion)
    }

    fn simpa_replacement_leaks_mvar(
        &self,
        replacement: &Typed,
        prior_holes: &HashSet<MVarId>,
        evidence_holes: &[MVarId],
    ) -> bool {
        self.txn
            .mvars
            .collect_mvars(&replacement.type_)
            .into_iter()
            .chain(self.txn.mvars.collect_mvars(&replacement.value))
            .any(|mvar| {
                !self.txn.mvars.is_assigned(&mvar)
                    && !prior_holes.contains(&mvar)
                    && !evidence_holes.contains(&mvar)
            })
    }

    fn collect_simpa_freezable_holes(
        &mut self,
        goal: &ProofGoal,
        term_type: &Expr,
        evidence_holes: &[MVarId],
    ) -> Result<Vec<(MVarId, FVarId, Name, Expr)>, NatDefinitionElabError> {
        if !term_type.has_expr_mvar() || evidence_holes.is_empty() {
            return Ok(Vec::new());
        }
        let evidence_set: HashSet<&MVarId> = evidence_holes.iter().collect();
        let mut needed = Vec::new();
        let mut seen = HashSet::new();
        let mut queue: Vec<MVarId> = self
            .txn
            .mvars
            .collect_mvars(term_type)
            .into_iter()
            .collect();
        queue.sort_by(|a, b| a.0.cmp(&b.0));
        while let Some(mvar) = queue.pop() {
            self.tick()?;
            if !evidence_set.contains(&mvar) || !seen.insert(mvar.clone()) {
                continue;
            }
            if let Some(decl) = self.txn.mvars.get_decl(&mvar).cloned() {
                let ty = self.instantiate(&decl.type_)?;
                let mut deps: Vec<MVarId> = self.txn.mvars.collect_mvars(&ty).into_iter().collect();
                deps.sort_by(|a, b| a.0.cmp(&b.0));
                for dep in deps {
                    if evidence_set.contains(&dep) && !seen.contains(&dep) {
                        queue.push(dep);
                    }
                }
            }
            needed.push(mvar);
        }
        needed.sort_by(|a, b| a.0.cmp(&b.0));
        if needed.is_empty() {
            return Ok(Vec::new());
        }
        // Order dependencies before dependents via bounded fixed-point passes.
        let mut frozen = Vec::new();
        let mut mvar_to_fvar: HashMap<MVarId, FVarId> = HashMap::new();
        let mut known_fvars: HashSet<FVarId> =
            goal.lctx.decls().iter().map(|d| d.id.clone()).collect();
        let mut remaining = needed;
        loop {
            let mut progressed = false;
            let mut next_remaining = Vec::new();
            for mvar in remaining {
                self.tick()?;
                if self.txn.mvars.is_assigned(&mvar) || self.instance_goals.contains(&mvar) {
                    continue;
                }
                let Some(decl) = self.txn.mvars.get_decl(&mvar).cloned() else {
                    continue;
                };
                if decl.kind != crate::mvar::MetavarKind::Natural || decl.delayed.is_some() {
                    continue;
                }
                let raw_type = self.instantiate(&decl.type_)?;
                let frozen_type = replace_mvars_with_fvars(&raw_type, &mvar_to_fvar);
                if frozen_type.has_expr_mvar() {
                    next_remaining.push(mvar);
                    continue;
                }
                let fvars_in_scope = collect_expr_fvars(&[&frozen_type])
                    .into_iter()
                    .all(|id| known_fvars.contains(&id));
                if !fvars_in_scope {
                    continue;
                }
                let fvar_name = self.fresh_name()?;
                let fvar_id = FVarId(fvar_name.clone());
                known_fvars.insert(fvar_id.clone());
                mvar_to_fvar.insert(mvar.clone(), fvar_id.clone());
                frozen.push((mvar, fvar_id, fvar_name, frozen_type));
                progressed = true;
            }
            if !progressed || next_remaining.is_empty() {
                break;
            }
            remaining = next_remaining;
        }
        Ok(frozen)
    }

    /// Mirror `Lean/Elab/Tactic/Simpa.lean:74-88`: select rules and simplify the
    /// goal target before elaborating any `using` evidence. Returns `None` if
    /// `simp` already closed the goal outright; otherwise returns the (possibly
    /// simplified) goal to be closed by the `using` evidence.
    pub(in crate::source) fn simpa_simplify_goal(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        args: &[Syntax],
    ) -> Result<Option<ProofGoal>, NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        let store = SimpRuleStore::default();
        let (rules, config) = self.simp_selection(args, &store)?;
        self.with_simp_config(config, |ctx| {
            let start = proof.work.len();
            match ctx.simplify_goal_with_rules(proof, goal.clone(), &rules, 0, None) {
                Ok(()) => {}
                Err(NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                    TacticError::SimplificationNoProgress,
                ))) => return Ok(Some(goal)),
                Err(other) => return Err(other),
            }
            for index in start..proof.work.len() {
                ctx.tick()?;
                if let Work::Goal(child) = &proof.work[index]
                    && !ctx.txn.mvars.is_assigned(&child.id)
                {
                    let Work::Goal(next_goal) = proof.work.remove(index) else {
                        unreachable!();
                    };
                    return Ok(Some(next_goal));
                }
            }
            Ok(None)
        })
    }

    pub(in crate::source) fn simpa_proof_term(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        args: &[Syntax],
        using: Option<Typed>,
        tactic_start: usize,
    ) -> Result<(), NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        let use_reducible = !matches!(
            args,
            [_, _, _, Syntax::Node { kind, .. }]
                if kind == &parser_kind(&["Tactic", "simpaUsingBangArgsRest"])
        );
        // Freeze selection before adding private evidence, so `[*]` cannot
        // acquire a synthetic assumption or use it as its own rewrite rule.
        // `failIfUnchanged` changes nothing here: simp's no-progress refusal below is already
        // `simpa`'s fallback to an assumption, as the pin's `simpa` makes no progress silently.
        let store = SimpRuleStore::default();
        let (rules, config) = self.simp_selection(args, &store)?;
        self.with_simp_config(config, |ctx| {
            ctx.simpa_with_rules(proof, goal, &rules, using, use_reducible, tactic_start)
        })
    }

    fn simpa_with_rules(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        rules: &[SimpRule<'_>],
        using: Option<Typed>,
        use_reducible: bool,
        tactic_start: usize,
    ) -> Result<(), NatDefinitionElabError> {
        if let Some(term) = using {
            return self.simpa_candidate(proof, goal, rules, term, use_reducible, tactic_start);
        }
        // Mirror `Lean/Elab/Tactic/Simpa.lean:139-149`: bare `simpa` without
        // `using` simplifies the goal, then — ONLY when the local context has a
        // hypothesis named `this` — simplifies `this` (never arbitrary other
        // hypotheses like `h`, keeping `reference_differential.tsv` Reference 16
        // refused), and finally closes the remaining goal with `assumption`.
        // A goal closed outright by simplifying the goal or `this` succeeds.
        let start = proof.work.len();
        match self.simplify_goal_with_rules(proof, goal.clone(), rules, 0, None) {
            Ok(()) => {}
            Err(NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                TacticError::SimplificationNoProgress,
            ))) => {
                // Bare `simpa` still simplifies `this` (if present) and closes
                // by assumption when goal simp makes no progress.
                return self.simpa_close_bare_goal(proof, goal, rules);
            }
            Err(other) => return Err(other),
        }
        let mut open_goals = Vec::new();
        let mut index = start;
        while index < proof.work.len() {
            self.tick()?;
            if matches!(&proof.work[index], Work::Goal(child) if !self.txn.mvars.is_assigned(&child.id))
            {
                let Work::Goal(child) = proof.work.remove(index) else {
                    unreachable!();
                };
                open_goals.push(child);
                continue;
            }
            index += 1;
        }
        for child in open_goals {
            self.tick()?;
            if self.txn.mvars.is_assigned(&child.id) {
                continue;
            }
            self.simpa_close_bare_goal(proof, child, rules)?;
        }
        Ok(())
    }

    fn simpa_close_bare_goal(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        rules: &[SimpRule<'_>],
    ) -> Result<(), NatDefinitionElabError> {
        let this_name = Name::from_components(["this"]);
        let goal = if let Some(ldecl) = goal.lctx.find_by_user_name(&this_name).cloned() {
            let sub_start = proof.work.len();
            let loc = super::super::locations::RewriteLocations {
                hypotheses: vec![this_name],
                target: false,
                all: false,
            };
            match self.simplify_location_rules(
                proof,
                &goal,
                loc,
                Some(vec![ldecl.id]),
                rules.to_vec(),
                false,
            ) {
                Ok(()) => {
                    let mut next_goal = None;
                    let mut idx = sub_start;
                    while idx < proof.work.len() {
                        self.tick()?;
                        if matches!(&proof.work[idx], Work::Goal(child) if !self.txn.mvars.is_assigned(&child.id))
                        {
                            let Work::Goal(child) = proof.work.remove(idx) else {
                                unreachable!();
                            };
                            next_goal = Some(child);
                            break;
                        }
                        idx += 1;
                    }
                    match next_goal {
                        Some(next) => next,
                        None => return Ok(()),
                    }
                }
                Err(NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                    TacticError::SimplificationNoProgress,
                ))) => goal,
                Err(other) => return Err(other),
            }
        } else {
            goal
        };
        // `g.assumption` runs outside `withSimpMetaConfig` as well.
        let previous = self.simp_reductions.take();
        let value = self.matching_assumption(&goal);
        self.simp_reductions = previous;
        let value = value?.ok_or_else(|| error(TacticError::NoMatchingAssumption))?;
        self.close_proof_goal(goal, value)
    }

    /// Validate an unreduced term before choosing a successful alternative.
    /// Unifying a hole directly with the term could normalize away invalid
    /// annotations or unused arguments before assignment checking sees them.
    /// A non-unfoldable reference forces K1's existing assignment guard to
    /// check the original typed let in its captured local telescope instead.
    pub(super) fn validate_simpa_evidence(
        &mut self,
        term: &Typed,
    ) -> Result<(), NatDefinitionElabError> {
        let saved = self.txn.lctx.clone();
        let name = self.fresh_name()?;
        let id = FVarId(name.clone());
        self.txn
            .lctx
            .add_let(id.clone(), name, term.type_.clone(), term.value.clone());
        let result = (|| {
            let check = self.hole(term.type_.clone())?;
            let mut budget = UnificationBudget::new(self.kernel);
            budget.transparency = UnificationTransparency::SafeDefinitions;
            budget.zeta_delta = false;
            let report = self
                .txn
                .unify(&check, &Expr::fvar(id), budget)
                .map_err(|error| failure(SourceInferenceError::Unification(Box::new(error))))?;
            assert!(report.awakened.is_empty(), "private source queue");
            Ok(())
        })();
        self.txn.lctx = saved;
        result
    }

    fn simpa_candidate(
        &mut self,
        proof: &mut ProofState<'_>,
        mut goal: ProofGoal,
        rules: &[SimpRule<'_>],
        term: Typed,
        use_reducible: bool,
        tactic_start: usize,
    ) -> Result<(), NatDefinitionElabError> {
        self.resolve_instances(false)?;
        self.flush(false)?;
        let term = Typed {
            type_: self.instantiate(&term.type_)?,
            value: self.instantiate(&term.value)?,
        };
        let mut deferred_evidence = None;
        match self.validate_simpa_evidence(&term) {
            Ok(()) => {}
            Err(NatDefinitionElabError::Inference(SourceInferenceError::Unification(err)))
                if matches!(
                    err.as_ref(),
                    UnificationError::Deferred(UnificationDeferred::UnresolvedAssignmentType(_))
                ) && (self.postponed_tactics.len() > tactic_start
                    || term.value.has_expr_mvar()
                    || term.type_.has_expr_mvar()) =>
            {
                // When the `using` term contains deferred `by ...` tactics or open
                // holes that will be resolved by unifying with the simplified goal,
                // postpone K1 evidence validation until `finish_simpa_completion`.
                deferred_evidence = Some(term.clone());
            }
            Err(err) => return Err(err),
        }
        let mut prior_holes = std::collections::HashSet::new();
        prior_holes.extend(self.txn.mvars.collect_mvars(&goal.target));
        for decl in goal.lctx.decls() {
            prior_holes.extend(self.txn.mvars.collect_mvars(&decl.type_));
            if let Some(val) = &decl.value {
                prior_holes.extend(self.txn.mvars.collect_mvars(val));
            }
        }
        let mut evidence_holes = Vec::new();
        for hole in self
            .txn
            .mvars
            .collect_mvars(&term.value)
            .into_iter()
            .chain(self.txn.mvars.collect_mvars(&term.type_))
        {
            if !prior_holes.contains(&hole) && !evidence_holes.contains(&hole) {
                evidence_holes.push(hole);
            }
        }
        let freeze_candidates =
            self.collect_simpa_freezable_holes(&goal, &term.type_, &evidence_holes)?;
        if !freeze_candidates.is_empty() {
            return self.simpa_candidate_frozen(
                goal,
                rules,
                term,
                deferred_evidence,
                evidence_holes,
                prior_holes,
                use_reducible,
                tactic_start,
                freeze_candidates,
            );
        }
        let name = self.fresh_name()?;
        self.txn.lctx = goal.lctx.clone();
        self.add_proof_local(&mut goal, name.clone(), term, true, None)?;
        goal.no_implicit_lambda = true;
        let post_index = self.build_post_rule_index(rules)?;
        let permute = post_index.permute;
        let mut history = Vec::new();
        let mut steps = 0;
        loop {
            self.tick()?;
            self.txn.lctx = goal.lctx.clone();
            let local = goal
                .lctx
                .find_by_user_name(&name)
                .cloned()
                .ok_or_else(|| failure(SourceInferenceError::Scope))?;
            let target = self.instantiate(&local.type_)?;
            for old in &history {
                self.tick()?;
                if self.rewrite_same(old, &target)? {
                    return Err(error(TacticError::SimplificationCycle));
                }
            }
            let index = self.simp_target_index(&target)?;
            history.push(target.clone());
            let pre_index = self.simp_visited_target_index(&target)?;
            if self.simp_pre_may_apply(&target, rules, &post_index, pre_index.as_ref())?
                && let Some((_, (replacement, _))) =
                    self.simp_pre_rewrite(rules, &target, |this, rule| {
                        this.simp_hypothesis_step(&local, rule, rules)
                    })?
            {
                if steps >= MAX_SIMPLIFICATION_STEPS {
                    return Err(failure(SourceInferenceError::ResourceLimit));
                }
                let (next, parent, value) =
                    self.replace_rewritten_hypothesis(goal, &local, replacement, false)?;
                proof.work.push(Work::Close(parent, value));
                goal = next;
                steps += 1;
                continue;
            }
            if let Some(normalized) = self.simp_normalize(&target)? {
                if steps >= MAX_SIMPLIFICATION_STEPS {
                    return Err(failure(SourceInferenceError::ResourceLimit));
                }
                let replacement = Typed {
                    value: Expr::fvar(local.id.clone()),
                    type_: normalized,
                };
                let (next, parent, value) =
                    self.replace_rewritten_hypothesis(goal, &local, replacement, false)?;
                proof.work.push(Work::Close(parent, value));
                goal = next;
                steps += 1;
                continue;
            }
            let mut changed = false;
            let mut fallback_full =
                post_index.has_auto_unfold || target.has_expr_mvar() || target.has_level_mvar();
            if !fallback_full {
                let original = self.rewrite_trial();
                match self.simp_post_node_first_expr(&target, rules, rules, &post_index, permute)? {
                    NodeFirstExpr::Matched(evidence, occurrence, reverse, _) => {
                        match self.rewrite_hypothesis_value(
                            &local,
                            evidence,
                            &occurrence,
                            reverse,
                            false,
                        ) {
                            Ok(replacement) => {
                                if steps >= MAX_SIMPLIFICATION_STEPS {
                                    return Err(failure(SourceInferenceError::ResourceLimit));
                                }
                                let (next, parent, value) = self.replace_rewritten_hypothesis(
                                    goal,
                                    &local,
                                    replacement,
                                    false,
                                )?;
                                proof.work.push(Work::Close(parent, value));
                                goal = next;
                                steps += 1;
                                changed = true;
                            }
                            Err(NatDefinitionElabError::Inference(
                                SourceInferenceError::Tactic(TacticError::RewriteNoMatch),
                            )) => self.restore_simp_trial(original),
                            Err(error) => return Err(error),
                        }
                    }
                    NodeFirstExpr::NoClosedMatch => {
                        self.restore_simp_trial(original);
                        if index.as_ref().is_none_or(|idx| idx.has_binder) {
                            let before_binder = self.rewrite_trial();
                            match self.simp_post_node_first_binder(
                                &target,
                                rules,
                                rules,
                                &post_index,
                                permute,
                            )? {
                                NodeFirstExpr::Matched(evidence, occurrence, reverse, _) => {
                                    match self.rewrite_hypothesis_value(
                                        &local,
                                        evidence,
                                        &occurrence,
                                        reverse,
                                        false,
                                    ) {
                                        Ok(replacement) => {
                                            if steps >= MAX_SIMPLIFICATION_STEPS {
                                                return Err(failure(
                                                    SourceInferenceError::ResourceLimit,
                                                ));
                                            }
                                            let (next, parent, value) = self
                                                .replace_rewritten_hypothesis(
                                                    goal,
                                                    &local,
                                                    replacement,
                                                    false,
                                                )?;
                                            proof.work.push(Work::Close(parent, value));
                                            goal = next;
                                            steps += 1;
                                            changed = true;
                                        }
                                        Err(NatDefinitionElabError::Inference(
                                            SourceInferenceError::Tactic(
                                                TacticError::RewriteNoMatch,
                                            ),
                                        )) => self.restore_simp_trial(before_binder),
                                        Err(error) => return Err(error),
                                    }
                                }
                                NodeFirstExpr::NoClosedMatch => {
                                    self.restore_simp_trial(before_binder);
                                }
                                NodeFirstExpr::FallbackFull => {
                                    self.restore_simp_trial(before_binder);
                                    fallback_full = true;
                                }
                            }
                        }
                    }
                    NodeFirstExpr::FallbackFull => {
                        self.restore_simp_trial(original);
                        fallback_full = true;
                    }
                }
            }
            if !changed {
                let extra_indices: Vec<usize> = if fallback_full {
                    let places = post_index.places(rules, index.as_ref());
                    places.unwrap_or_else(|| (0..rules.len()).collect())
                } else {
                    let mut extra = Vec::new();
                    extra.extend_from_slice(&post_index.unfold_rules);
                    extra.extend_from_slice(&post_index.procedure_rules);
                    if post_index.has_decide {
                        for (idx, rule) in rules.iter().enumerate() {
                            if matches!(rule, SimpRule::Decide) {
                                extra.push(idx);
                            }
                        }
                    }
                    extra.sort_unstable();
                    extra
                };
                for rule_idx in extra_indices {
                    let rule = &rules[rule_idx];
                    if !self.simp_rule_admitted(rule, index.as_ref(), SimpKeySide::Rewrite) {
                        continue;
                    }
                    self.tick()?;
                    let original = self.rewrite_trial();
                    let Some(((replacement, _), _)) =
                        self.simp_hypothesis_step(&local, rule, rules)?
                    else {
                        self.restore_simp_trial(original);
                        continue;
                    };
                    if steps >= MAX_SIMPLIFICATION_STEPS {
                        return Err(failure(SourceInferenceError::ResourceLimit));
                    }
                    let (next, parent, value) =
                        self.replace_rewritten_hypothesis(goal, &local, replacement, false)?;
                    proof.work.push(Work::Close(parent, value));
                    goal = next;
                    steps += 1;
                    changed = true;
                    break;
                }
            }
            if !changed {
                let completion = SimpaCompletion {
                    evidence: Typed {
                        value: Expr::fvar(local.id),
                        type_: local.type_,
                    },
                    deferred_evidence: deferred_evidence.clone(),
                    holes: evidence_holes,
                    prior_holes,
                    use_reducible,
                    tactic_start,
                };
                // The goal was already simplified by `simpa_simplify_goal` before
                // elaborating `using` (`Lean/Elab/Tactic/Simpa.lean:82-127`, where
                // the second `simpGoal` sets `simplifyTarget := false`), so match
                // the simplified `using` evidence directly against `goal`.
                return self.finish_simpa_completion(goal, &completion);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn context() -> (Context, Expr) {
        use fln_env::environment::{DeclarationBudget, DeclarationCommitted};
        use fln_env::pmap::CollisionBudget;
        use fln_kernel::capability::{Published, admit};
        use fln_kernel::council::{Council, CouncilOutcome, convene};
        let budget = Budget::for_stack_bytes(2 * 1024 * 1024);
        let mut env = Environment::new();
        for declaration in crate::seed::source_seed_declarations() {
            let Outcome::Complete(admitted) = admit(&env, declaration, budget) else {
                panic!("seed nonanswer");
            };
            let CouncilOutcome::Agreed(checked) = convene(&Council::nobody_was_asked(), admitted)
            else {
                panic!("seed rejected");
            };
            env = match checked.publish(
                DeclarationBudget::default(),
                CollisionBudget::default(),
                None,
            ) {
                Outcome::Complete(Published::Committed(DeclarationCommitted::Published(
                    result,
                ))) => result.environment,
                Outcome::Complete(Published::BlockCommitted(result)) => result.environment,
                other => panic!("seed publication {other:?}"),
            };
        }
        let mut ctx = Context::new(&env, budget);
        let mut target = None;
        for name in ["P", "Q"] {
            let id = FVarId(Name::from_components([name]));
            ctx.txn.lctx.add_param(
                id.clone(),
                id.0.clone(),
                Expr::sort(Level::zero()),
                BinderInfo::Default,
            );
            let type_ = Expr::fvar(id);
            if name == "P" {
                target = Some(type_.clone());
            }
            let id = FVarId(Name::from_components([if name == "P" { "p" } else { "q" }]));
            ctx.txn
                .lctx
                .add_param(id.clone(), id.0.clone(), type_, BinderInfo::Default);
        }
        (ctx, target.unwrap())
    }

    #[test]
    fn exhausted_completion_attempts_are_nonanswers_not_successful_fallbacks() {
        for body in [
            "simpa only []",
            "simpa only [] using p",
            "simpa only [*] using p",
            "first | simpa only [] using q | exact p",
        ] {
            let parsed = fln_parse::parse_definition(
                format!("theorem test (P Q : Prop) (p : P) (q : Q) : P := by {body}").as_bytes(),
            )
            .unwrap();
            let mut pending = vec![parsed.syntax()];
            let syntax = loop {
                let node = pending.pop().expect("by proof");
                if node.kind() == Some(&parser_kind(&["Term", "byTactic"])) {
                    break node;
                }
                if let Syntax::Node { args, .. } = node {
                    pending.extend(args);
                }
            };
            let (mut completed, target) = context();
            completed.term(syntax, Some(target.clone())).unwrap();
            let total = completed.txn.budget.heartbeats_consumed;
            assert!(total > 4);
            for limit in [1, total / 4, total / 2] {
                let (mut ctx, _) = context();
                let environment = ctx.txn.env.clone();
                ctx.txn.budget.max_heartbeats = limit;
                let error = ctx
                    .term(syntax, Some(target.clone()))
                    .err()
                    .expect("budget stop");
                let stopped = match &error {
                    NatDefinitionElabError::Inference(SourceInferenceError::ResourceLimit) => true,
                    NatDefinitionElabError::Inference(SourceInferenceError::Unification(
                        reason,
                    )) => {
                        matches!(reason.as_ref(), UnificationError::HeartbeatLimit)
                    }
                    _ => false,
                };
                assert!(stopped, "{body} at {limit}: {error:?}");
                assert!(!crate::source::tactics::backtrack::recoverable(&error));
                assert!(ctx.txn.budget.heartbeats_consumed >= limit);
                assert_eq!(ctx.txn.env, environment);
            }
        }
    }
}
