//! Simplification of local types retains every transport and selected proof.
//! Whole-context saturation shares its productive budget with goal simplification.
use super::*;

type SimpHypStep = (usize, (Typed, bool));

enum NodeFirstHypStep {
    Matched(Option<usize>, (Typed, bool)),
    NoTheoremMatch,
    FallbackFull,
}

impl Context {
    /// One rewriting step on a located hypothesis, and whether it unfolded a definition,
    /// which needs no proof.
    pub(super) fn simp_hypothesis_step(
        &mut self,
        local: &LocalDecl,
        rule: &SimpRule<'_>,
        rules: &[SimpRule<'_>],
    ) -> Result<SimpRewrite<(Typed, bool)>, NatDefinitionElabError> {
        self.simp_hypothesis_step_indexed(local, rule, rules, None, None, None)
    }

    #[allow(clippy::too_many_arguments)]
    fn simp_hypothesis_step_indexed(
        &mut self,
        local: &LocalDecl,
        rule: &SimpRule<'_>,
        rules: &[SimpRule<'_>],
        target_index: Option<&SimpTargetIndex>,
        post_index: Option<&PostRuleIndex>,
        no_match: Option<&mut SimpNoMatchCache>,
    ) -> Result<SimpRewrite<(Typed, bool)>, NatDefinitionElabError> {
        let target = self.instantiate(&local.type_)?;
        if !self.simp_rule_may_rewrite(rule, &target)? {
            return Ok(None);
        }
        match self.unfold_simp_rule(rule, &target)? {
            UnfoldResult::Unchanged => Ok(None),
            UnfoldResult::Changed(type_) => Ok(Some((
                (
                    Typed {
                        value: Expr::fvar(local.id.clone()),
                        type_,
                    },
                    true,
                ),
                SimpPlace::of(SimpReach::Unfold),
            ))),
            UnfoldResult::NotDefinition => {
                let Some((term, occurrence, reverse, place)) = self.simp_rule_evidence_indexed(
                    &target,
                    rule,
                    rules,
                    target_index,
                    false,
                    post_index,
                    no_match,
                )?
                else {
                    return Ok(None);
                };
                match self.rewrite_hypothesis_value(local, term, &occurrence, reverse, false) {
                    Ok(replacement) => Ok(Some(((replacement, false), place))),
                    Err(NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                        TacticError::RewriteNoMatch,
                    ))) => Ok(None),
                    Err(error) => Err(error),
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn simp_pre_hypothesis_step(
        &mut self,
        local: &LocalDecl,
        target: &Expr,
        rules: &[SimpRule<'_>],
        post_index: Option<&PostRuleIndex>,
        pre_index: Option<&SimpTargetIndex>,
        mut no_match: Option<&mut SimpNoMatchCache>,
    ) -> Result<Option<SimpHypStep>, NatDefinitionElabError> {
        let pre_kind = match post_index {
            Some(pi) => {
                self.simp_pre_may_apply_kind(target, rules, pi, pre_index, no_match.as_deref_mut())?
            }
            None => PreMayApply::Full,
        };
        match pre_kind {
            PreMayApply::None => Ok(None),
            PreMayApply::ConditionalOnly => {
                let pi = post_index.expect("ConditionalOnly requires post_index");
                for &idx in &pi.conditional_rules {
                    let rule = &rules[idx];
                    self.tick()?;
                    let mut trial = Box::new(self.rewrite_trial());
                    let hit = trial.simp_hypothesis_step_indexed(
                        local,
                        rule,
                        rules,
                        None,
                        post_index,
                        no_match.as_deref_mut(),
                    );
                    self.charge_rewrite_trial(&trial);
                    if let Some((step, _)) = hit? {
                        let spent = self.txn.budget.heartbeats_consumed;
                        *self = *trial;
                        self.txn.budget.heartbeats_consumed = spent;
                        return Ok(Some((idx, step)));
                    }
                }
                Ok(None)
            }
            PreMayApply::Full => self.simp_pre_rewrite_indexed(
                rules,
                post_index,
                pre_index,
                target,
                no_match,
                |this, rule, nm| {
                    let nm = if this.simp_reach_limit.is_none() {
                        nm
                    } else {
                        None
                    };
                    this.simp_hypothesis_step_indexed(local, rule, rules, None, post_index, nm)
                },
            ),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn simp_post_node_first_hypothesis_step(
        &mut self,
        local: &LocalDecl,
        target: &Expr,
        rules: &[SimpRule<'_>],
        post_index: &PostRuleIndex,
        target_index: Option<&SimpTargetIndex>,
        permute: bool,
        mut no_match: Option<&mut SimpNoMatchCache>,
    ) -> Result<NodeFirstHypStep, NatDefinitionElabError> {
        if post_index.has_auto_unfold || target.has_expr_mvar() || target.has_level_mvar() {
            return Ok(NodeFirstHypStep::FallbackFull);
        }
        if post_index.has_decide
            && let Some((evidence, occurrence)) = self.simp_decide_evidence(target)?
        {
            match self.rewrite_hypothesis_value(local, evidence, &occurrence, false, false) {
                Ok(replacement) => {
                    let decide_idx = rules.iter().position(|r| matches!(r, SimpRule::Decide));
                    return Ok(NodeFirstHypStep::Matched(decide_idx, (replacement, false)));
                }
                Err(NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                    TacticError::RewriteNoMatch,
                ))) => {}
                Err(error) => return Err(error),
            }
        }
        for &idx in &post_index.unfold_rules {
            let rule = &rules[idx];
            if post_index.unfold_rule_absent(idx, target_index)
                || self.simp_definition_absent(rule, target_index)
            {
                continue;
            }
            let unfold_head = post_index
                .unfold_rule_defs
                .get(&idx)
                .cloned()
                .or_else(|| simp_rule_entry(rule).map(|entry| entry.declaration.clone()));
            if let Some(head) = unfold_head {
                let theorems = post_index.by_head.rules(&head);
                let mut earlier: Vec<(usize, &SimpKey)> =
                    theorems.filter(|(i, _)| *i < idx).collect();
                if !earlier.is_empty() {
                    if earlier.len() > 1 {
                        let priority_of = |i: usize| match &rules[i] {
                            SimpRule::Global(entry) => entry.priority,
                            _ => 1000,
                        };
                        earlier.sort_unstable_by(|&(a_idx, a_key), &(b_idx, b_key)| {
                            post_index.groups[a_idx]
                                .cmp(&post_index.groups[b_idx])
                                .then_with(|| priority_of(b_idx).cmp(&priority_of(a_idx)))
                                .then_with(|| a_key.discr_cmp(b_key))
                                .then_with(|| a_idx.cmp(&b_idx))
                        });
                        earlier.dedup_by_key(|(i, _)| *i);
                    }
                    for (rule_idx, _) in earlier {
                        let earlier_rule = &rules[rule_idx];
                        if !self.simp_rule_admitted(
                            earlier_rule,
                            target_index,
                            SimpKeySide::Rewrite,
                        ) || self.simp_definition_absent(earlier_rule, target_index)
                        {
                            continue;
                        }
                        self.tick()?;
                        let mut trial = Box::new(self.rewrite_trial());
                        let hit = trial.simp_hypothesis_step_indexed(
                            local,
                            earlier_rule,
                            rules,
                            target_index,
                            Some(post_index),
                            no_match.as_deref_mut(),
                        );
                        self.charge_rewrite_trial(&trial);
                        if let Some((found, _)) = hit? {
                            let spent = self.txn.budget.heartbeats_consumed;
                            *self = *trial;
                            self.txn.budget.heartbeats_consumed = spent;
                            return Ok(NodeFirstHypStep::Matched(Some(rule_idx), found));
                        }
                    }
                }
            }
            if !self.simp_rule_may_rewrite(rule, target)? {
                continue;
            }
            match self.unfold_simp_rule(rule, target)? {
                UnfoldResult::Changed(type_) => {
                    return Ok(NodeFirstHypStep::Matched(
                        Some(idx),
                        (
                            Typed {
                                value: Expr::fvar(local.id.clone()),
                                type_,
                            },
                            true,
                        ),
                    ));
                }
                UnfoldResult::Unchanged | UnfoldResult::NotDefinition => {}
            }
        }
        let mut trial = Box::new(self.rewrite_trial());
        let hit = trial
            .simp_post_node_first_root(target, rules, rules, post_index, permute, no_match, None);
        self.charge_rewrite_trial(&trial);
        match hit? {
            NodeFirstExpr::Matched(evidence, occurrence, reverse, rule_idx) => {
                if rule_idx.is_none()
                    && !reverse
                    && is_eq_refl_app(&evidence.value)
                    && let Some((_, _, _, repl)) = equality_target(&evidence.type_)
                {
                    let next_type = trial.simp_procedure_replace(target, &occurrence, &repl)?;
                    if !trial.rewrite_same(target, &next_type)? {
                        self.charge_rewrite_trial(&trial);
                        let spent = self.txn.budget.heartbeats_consumed;
                        *self = *trial;
                        self.txn.budget.heartbeats_consumed = spent;
                        return Ok(NodeFirstHypStep::Matched(
                            None,
                            (
                                Typed {
                                    value: Expr::fvar(local.id.clone()),
                                    type_: next_type,
                                },
                                true,
                            ),
                        ));
                    }
                }
                match trial.rewrite_hypothesis_value(
                    local,
                    evidence.clone(),
                    &occurrence,
                    reverse,
                    false,
                ) {
                    Ok(replacement) => {
                        self.charge_rewrite_trial(&trial);
                        let spent = self.txn.budget.heartbeats_consumed;
                        *self = *trial;
                        self.txn.budget.heartbeats_consumed = spent;
                        Ok(NodeFirstHypStep::Matched(rule_idx, (replacement, false)))
                    }
                    Err(NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                        TacticError::RewriteNoMatch,
                    ))) => {
                        if trial.has_any_congr_theorems() {
                            let mut congr_trial = Box::new(trial.rewrite_trial());
                            let lifted = (|| -> Result<Option<Typed>, NatDefinitionElabError> {
                                if let Some(eq_rule) =
                                    congr_trial.orient_congr_eq_rule(evidence, reverse)?
                                    && let Some((congr_ev, congr_occ)) = congr_trial
                                        .simp_congr_theorem_expr_with_eq_rule(
                                            target,
                                            &occurrence,
                                            &eq_rule,
                                        )?
                                {
                                    match congr_trial.rewrite_hypothesis_value(
                                        local, congr_ev, &congr_occ, false, false,
                                    ) {
                                        Ok(replacement) => return Ok(Some(replacement)),
                                        Err(NatDefinitionElabError::Inference(
                                            SourceInferenceError::Tactic(
                                                TacticError::RewriteNoMatch,
                                            ),
                                        )) => {}
                                        Err(error) => return Err(error),
                                    }
                                }
                                Ok(None)
                            })();
                            trial.charge_rewrite_trial(&congr_trial);
                            match lifted {
                                Ok(Some(replacement)) => {
                                    self.charge_rewrite_trial(&trial);
                                    let spent = self.txn.budget.heartbeats_consumed;
                                    *self = *congr_trial;
                                    self.txn.budget.heartbeats_consumed = spent;
                                    return Ok(NodeFirstHypStep::Matched(
                                        rule_idx,
                                        (replacement, false),
                                    ));
                                }
                                Ok(None) => {}
                                Err(error) => {
                                    self.charge_rewrite_trial(&trial);
                                    return Err(error);
                                }
                            }
                        }
                        self.charge_rewrite_trial(&trial);
                        Ok(NodeFirstHypStep::FallbackFull)
                    }
                    Err(error) => {
                        self.charge_rewrite_trial(&trial);
                        Err(error)
                    }
                }
            }
            NodeFirstExpr::FallbackFull => Ok(NodeFirstHypStep::FallbackFull),
            NodeFirstExpr::NoClosedMatch => Ok(NodeFirstHypStep::NoTheoremMatch),
        }
    }

    /// Whether a rule rewrites definitionally, as the pin's `isRflProof` classifies a simp
    /// theorem's proof: a defeq-tagged constant or a structural `rfl`. A local hypothesis is
    /// never one. The tags are read once per tactic, on the first step that asks.
    fn simp_rule_reflexive(
        &mut self,
        rule: &SimpRule<'_>,
        tagged: &mut Option<Arc<crate::ordered::OrdSet<Name>>>,
    ) -> Result<bool, NatDefinitionElabError> {
        // A linear normalization's or a decision's proof is a reflection proof, not `rfl`; a
        // procedure's definitional rewrite comes as an unfolding, so one reaching here has a proof.
        if matches!(
            rule,
            SimpRule::Local(_)
                | SimpRule::Discharger(_)
                | SimpRule::LocalAssumption
                | SimpRule::Ac
                | SimpRule::Arith
                | SimpRule::Decide
                | SimpRule::Conditional { .. }
                | SimpRule::Simprocs(_)
                | SimpRule::AutoUnfold(_)
                | SimpRule::SetBoundary(_)
        ) {
            return Ok(false);
        }
        let tagged = match tagged {
            Some(tagged) => Arc::clone(tagged),
            None => Arc::clone(tagged.insert(self.cached_defeq_tags()?)),
        };
        if let SimpRule::Global(entry) = rule {
            let name = entry.proof.as_ref().unwrap_or(&entry.declaration);
            if matches!(self.txn.env.find(name), Some(ConstantInfo::Thm(_))) {
                return Ok(tagged.contains(name));
            }
        }
        let mut trial = self.rewrite_trial();
        let reflexive = (|| {
            let term = trial.selected_simp_term(rule)?;
            trial.dsimp_rfl_proof(term, &tagged)
        })();
        self.charge_rewrite_trial(&trial);
        reflexive
    }

    /// `simp_all` selects the current propositional evidence and revisits
    /// earlier hypotheses whenever a later one changes. This is not a loop of
    /// independent `simp` calls: identities, cycle history and spent work survive
    /// every round, and the goal consumes the same productive-step budget.
    pub(in crate::source) fn simplify_all_proof_goal(
        &mut self,
        proof: &mut ProofState<'_>,
        initial: ProofGoal,
        args: &[Syntax],
    ) -> Result<(), NatDefinitionElabError> {
        let [keyword, config, discharger, only, arguments] = args else {
            return Err(error(TacticError::MalformedScript));
        };
        let bang = matches!(keyword, Syntax::Atom { val, .. } if val == "simp_all!");
        expect_atom(
            keyword,
            if bang { "simp_all!" } else { "simp_all" },
            "whole-context simplification keyword",
        )?;
        expect_empty_null(discharger, "simp_all without a discharger")?;
        // The configuration is read, and `+arith` admitted, by the ordinary set parser.
        // Reuse the ordinary set parser without reparsing source or changing
        // the persistent registry. Its location slot is an empty null node.
        let no_location = Syntax::node(Name::from_components(["null"]), Vec::new());
        let selection = [
            Syntax::Atom {
                info: keyword.info(),
                val: if bang { "simp_all!" } else { "simp_all" }.to_string(),
            },
            config.clone(),
            discharger.clone(),
            only.clone(),
            arguments.clone(),
            no_location,
        ];
        self.txn.lctx = initial.lctx.clone();
        let store = SimpRuleStore::default();
        let (mut rules, config) = self.simp_selection(&selection, &store)?;
        let mut hypothesis_ids = Vec::new();
        // Every fact is a rule, but only one that nothing depends on is simplified
        // (`initEntries`, vendored Lean/Meta/Tactic/Simp/SimpAll.lean:39-54).
        let nondependent: HashSet<FVarId> = self
            .dsimp_nondependent_hypotheses(&initial)?
            .into_iter()
            .collect();
        let mut selected = HashSet::new();
        for rule in &rules {
            self.tick()?;
            if let SimpRule::Local(id) = rule {
                selected.insert(id.clone());
            }
        }
        // Context facts join the initial theorem set, before named extensions.
        let mut local_position = rules
            .iter()
            .position(|rule| matches!(rule, SimpRule::SetBoundary(_)))
            .unwrap_or(rules.len());
        for local in initial.lctx.decls() {
            self.tick()?;
            if self.is_matrix_hypothesis(local) {
                continue;
            }
            let type_ = self.instantiate(&local.type_)?;
            let Some(sort) = self.known_type(&type_)? else {
                continue;
            };
            let sort = self.whnf(&sort)?;
            if sort.has_expr_mvar()
                || sort.has_level_mvar()
                || !self.proof_types_match(&sort, &Expr::sort(Level::zero()))?
            {
                continue;
            }
            if selected.insert(local.id.clone()) {
                rules.insert(local_position, SimpRule::Local(local.id.clone()));
                local_position += 1;
            }
            // By `FVarId`, including inaccessible hypotheses introduced by `split`/`cases`.
            if nondependent.contains(&local.id) {
                hypothesis_ids.push(local.id.clone());
            }
        }
        // The procedures and then `+arith`'s normalization stay after every rule, the context's
        // facts included.
        if let Some(index) = rules
            .iter()
            .position(|rule| matches!(rule, SimpRule::Simprocs(_)))
        {
            let procedures = rules.remove(index);
            rules.push(procedures);
        }
        if let Some(index) = rules
            .iter()
            .position(|rule| matches!(rule, SimpRule::Arith))
        {
            let arith = rules.remove(index);
            rules.push(arith);
        }
        let locations = super::super::locations::RewriteLocations {
            hypotheses: Vec::new(),
            target: true,
            all: true,
        };
        let start = proof.work.len();
        let result = self.with_simp_config(config, |ctx| {
            ctx.simplify_location_rules(
                proof,
                &initial,
                locations,
                Some(hypothesis_ids),
                rules,
                true,
            )
        });
        if config.fail_if_unchanged {
            result
        } else {
            simp_unchanged(proof, initial, start, result)
        }
    }

    pub(super) fn simplify_at_locations(
        &mut self,
        proof: &mut ProofState<'_>,
        initial: &ProofGoal,
        args: &[Syntax],
    ) -> Result<bool, NatDefinitionElabError> {
        let [_, _, _, _, _, location] = args else {
            return Err(error(TacticError::MalformedScript));
        };
        self.txn.lctx = initial.lctx.clone();
        let Some(locations) = self.rewrite_locations(location)? else {
            return Ok(false);
        };
        let store = SimpRuleStore::default();
        let (rules, config) = self.simp_selection(args, &store)?;
        let explicit_ids = if locations.all {
            Some(self.dsimp_nondependent_hypotheses(initial)?)
        } else {
            None
        };
        let start = proof.work.len();
        let result = self.with_simp_config(config, |ctx| {
            ctx.simplify_location_rules(proof, initial, locations, explicit_ids, rules, false)
        });
        if config.fail_if_unchanged {
            result?;
        } else {
            simp_unchanged(proof, initial.clone(), start, result)?;
        }
        Ok(true)
    }

    pub(super) fn simplify_location_rules(
        &mut self,
        proof: &mut ProofState<'_>,
        initial: &ProofGoal,
        locations: super::super::locations::RewriteLocations,
        explicit_ids: Option<Vec<FVarId>>,
        rules: Vec<SimpRule<'_>>,
        saturate: bool,
    ) -> Result<(), NatDefinitionElabError> {
        let mut protected = HashSet::new();
        if locations.all {
            // Preserve explicitly selected evidence for the entire traversal.
            // Automatically selected locals are remapped after each transport.
            for rule in &rules {
                self.tick()?;
                if !matches!(rule, SimpRule::Explicit(_)) {
                    continue;
                }
                let mut trial = self.rewrite_trial();
                let inspected = (|| {
                    let term = trial.selected_simp_term(rule)?;
                    trial.flush(false)?;
                    trial.wildcard_rule_dependencies(&term)
                })();
                self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
                protected.extend(inspected?);
            }
        }
        let mut hyp_ids = match explicit_ids {
            Some(ids) => ids,
            None => {
                let mut ids = Vec::with_capacity(locations.hypotheses.len());
                for name in &locations.hypotheses {
                    self.tick()?;
                    let local = initial
                        .lctx
                        .find_by_user_name(name)
                        .ok_or_else(|| error(TacticError::RewriteLocation))?;
                    ids.push(local.id.clone());
                }
                ids
            }
        };
        let mut histories = Vec::with_capacity(hyp_ids.len());
        for id in &hyp_ids {
            self.tick()?;
            let local = initial
                .lctx
                .find(id)
                .ok_or_else(|| error(TacticError::RewriteLocation))?;
            histories.push(vec![self.instantiate(&local.type_)?]);
        }
        let mut steps = 0;
        let mut tagged = None;
        let mut rules = rules;
        // Track only the indices of `SimpRule::Local` entries (~handful) so
        // exclusion checks and hypothesis remaps stay O(|locals|) instead of
        // scanning all ~1,800 global `@[simp]` rules on every rewrite step.
        let local_rule_indices: Vec<usize> = rules
            .iter()
            .enumerate()
            .filter_map(|(idx, rule)| matches!(rule, SimpRule::Local(_)).then_some(idx))
            .collect();
        // `simp_all` hypotheses it reduced to `True` and cleared, never asserted again.
        let mut cleared = HashSet::new();
        let mut post_index: Option<PostRuleIndex> = None;
        let mut no_match: Option<SimpNoMatchCache> = None;
        let mut no_match_ready = false;
        let mut any_let_modified = false;
        let mut norm_clean = unfold::NormCleanCache::default();
        let mut cached_excluded: Option<FVarId> = None;
        let saved_excluded = self.simp_excluded_local.take();
        let loop_result: Result<Option<ProofGoal>, NatDefinitionElabError> = (|| {
            let mut goal = initial.clone();
            loop {
                let previous_steps = steps;
                for (hyp_slot, (hyp_id, history)) in
                    hyp_ids.iter_mut().zip(&mut histories).enumerate()
                {
                    if cleared.contains(&hyp_slot) {
                        continue;
                    }
                    self.txn.lctx = goal.lctx.clone();
                    let local = goal
                        .lctx
                        .find(hyp_id)
                        .cloned()
                        .ok_or_else(|| error(TacticError::RewriteLocation))?;
                    if protected.contains(&local.id) {
                        continue;
                    }
                    let mut hyp_modified = false;
                    let mut hyp_let_value_changed = false;
                    let rules_allow_inner_no_match = !rules.iter().any(|r| {
                        matches!(r, SimpRule::LocalAssumption)
                            || matches!(r, SimpRule::Explicit(e) if e.global.is_none())
                    });
                    loop {
                        self.tick()?;
                        self.txn.lctx = goal.lctx.clone();
                        let local = goal
                            .lctx
                            .find(hyp_id)
                            .cloned()
                            .ok_or_else(|| error(TacticError::RewriteLocation))?;
                        let mut advanced = false;
                        // Self evidence is also unavailable for premise discharge.
                        let excluded = local_rule_indices
                            .iter()
                            .any(|&idx| {
                                matches!(&rules[idx], SimpRule::Local(id) if id == &local.id)
                            })
                            .then(|| local.id.clone());
                        if excluded != cached_excluded {
                            if let Some(cache) = no_match.as_mut() {
                                cache.clear();
                            }
                            cached_excluded = excluded.clone();
                        }
                        self.simp_excluded_local = excluded;
                        if post_index.is_none() && !self.simp_single_pass {
                            post_index = Some(self.build_post_rule_index(&rules)?);
                        }
                        if !no_match_ready {
                            no_match = self
                                .simp_can_cache_no_match(&goal.lctx, &rules)?
                                .then(SimpNoMatchCache::default);
                            no_match_ready = true;
                        }
                        let permute = match post_index.as_ref() {
                            Some(pi) => pi.permute,
                            None => self.simp_rules_permute(&rules)?,
                        };
                        let target = self.instantiate(&local.type_)?;
                        let pre_index = if post_index.is_some() {
                            self.simp_visited_target_index(&target)?
                        } else {
                            None
                        };
                        let pre = self.simp_pre_hypothesis_step(
                            &local,
                            &target,
                            &rules,
                            post_index.as_ref(),
                            pre_index.as_ref(),
                            no_match.as_mut(),
                        )?;
                        let transition: Option<(Option<usize>, (Typed, bool))> =
                            if let Some((chosen, found)) = pre {
                                Some((Some(chosen), found))
                            } else if let Some(normalized) =
                                self.simp_normalize_cached(&target, Some(&mut norm_clean))?
                            {
                                Some((
                                    None,
                                    (
                                        Typed {
                                            value: Expr::fvar(local.id.clone()),
                                            type_: normalized,
                                        },
                                        true,
                                    ),
                                ))
                            } else {
                                let index = match pre_index {
                                    Some(idx) => Some(idx),
                                    None => self.simp_visited_target_index(&target)?,
                                };
                                let (node_hit, procedures_only) =
                                    if let Some(pi) = post_index.as_ref() {
                                        match self.simp_post_node_first_hypothesis_step(
                                            &local,
                                            &target,
                                            &rules,
                                            pi,
                                            index.as_ref(),
                                            permute,
                                            no_match.as_mut(),
                                        )? {
                                            NodeFirstHypStep::Matched(chosen, found) => {
                                                (Some((chosen, found)), false)
                                            }
                                            NodeFirstHypStep::NoTheoremMatch => (None, true),
                                            NodeFirstHypStep::FallbackFull => (None, false),
                                        }
                                    } else {
                                        (None, false)
                                    };
                                match node_hit {
                                    Some(hit) => Some(hit),
                                    None if procedures_only => {
                                        let pi = post_index
                                            .as_ref()
                                            .expect("procedures_only requires post_index");
                                        if pi.procedure_rules.is_empty() {
                                            None
                                        } else {
                                            let proc_rules: Vec<SimpRule<'_>> = pi
                                                .procedure_rules
                                                .iter()
                                                .map(|&i| rules[i].clone())
                                                .collect();
                                            self.simp_first_rewrite(
                                                &proc_rules,
                                                permute,
                                                Some(&target),
                                                |_, _| Ok(true),
                                                |this, rule| {
                                                    this.simp_hypothesis_step_indexed(
                                                        &local,
                                                        rule,
                                                        &rules,
                                                        index.as_ref(),
                                                        Some(pi),
                                                        None,
                                                    )
                                                },
                                            )?
                                            .map(
                                                |(proc_slot, found)| {
                                                    (Some(pi.procedure_rules[proc_slot]), found)
                                                },
                                            )
                                        }
                                    }
                                    None => self
                                        .simp_first_rewrite_among(
                                            &rules,
                                            post_index
                                                .as_ref()
                                                .and_then(|pi| pi.places(&rules, index.as_ref())),
                                            permute,
                                            Some(&target),
                                            |this, rule| {
                                                Ok(rule.post()
                                                    && this.simp_rule_admitted(
                                                        rule,
                                                        index.as_ref(),
                                                        SimpKeySide::Rewrite,
                                                    )
                                                    && !this.simp_definition_absent(
                                                        rule,
                                                        index.as_ref(),
                                                    ))
                                            },
                                            |this, rule| {
                                                this.simp_hypothesis_step_indexed(
                                                    &local,
                                                    rule,
                                                    &rules,
                                                    index.as_ref(),
                                                    post_index.as_ref(),
                                                    None,
                                                )
                                            },
                                        )?
                                        .map(|(chosen, found)| (Some(chosen), found)),
                                }
                            };
                        if let Some((chosen, (replacement, unfolded))) = transition {
                            let rule = chosen.map(|index| &rules[index]);
                            if steps >= MAX_SIMPLIFICATION_STEPS {
                                return Err(failure(SourceInferenceError::ResourceLimit));
                            }
                            let target = self.instantiate(&replacement.type_)?;
                            for previous in history.iter() {
                                self.tick()?;
                                if self.rewrite_same(previous, &target)? {
                                    return Err(error(TacticError::SimplificationCycle));
                                }
                            }
                            history.push(target);
                            // A hypothesis simplified to `False` closes the goal (`applySimpResult`,
                            // `Simp/Main.lean:808`): `False.elim` of the rewritten evidence.
                            if is_false(&self.instantiate(&replacement.type_)?) {
                                let target = self.instantiate(&goal.target)?;
                                let sort = self
                                    .known_type(&target)?
                                    .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
                                let level = self.sort_level(&Typed {
                                    value: target.clone(),
                                    type_: sort,
                                })?;
                                self.constant(&Name::from_components(["False", "elim"]))?;
                                let value = app(
                                    Expr::const_(
                                        Name::from_components(["False", "elim"]),
                                        vec![level],
                                    ),
                                    [target, replacement.value],
                                );
                                self.close_proof_goal(goal, value)?;
                                return Ok(None);
                            }
                            // `SimpAll.main` asserts no hypothesis that became `True`: it leaves
                            // the goal, and its rewriting proof never enters the term.
                            let removed = HashSet::from([local.id.clone()]);
                            if saturate
                                && is_true(&self.instantiate(&replacement.type_)?)
                                && self.clear_blocker(&goal, &removed)?.is_none()
                            {
                                for &idx in &local_rule_indices {
                                    if matches!(&rules[idx], SimpRule::Local(id) if id == &local.id)
                                    {
                                        rules[idx] = SimpRule::Local(FVarId(Name::anonymous()));
                                        if let Some(pi) = post_index.as_mut() {
                                            self.post_index_remove_local(pi, idx);
                                        }
                                    }
                                }
                                no_match_ready = false;
                                no_match = None;
                                goal = self.cleared_proof_goal(proof, goal, &removed)?;
                                cleared.insert(hyp_slot);
                                steps += 1;
                                break;
                            }
                            // `simpGoal` asserts a hypothesis whose simplification needs a proof
                            // after every local, in located order, and changes one simplified only
                            // definitionally in place (`replaceLocalDeclDefEq`). Measured at
                            // v4.32.0: `h : 1 = 1` becomes the last local, `h : a + 0 = 1` stays.
                            // `simp_all` re-asserts by its own rule.
                            let at_end = !saturate
                                && !unfolded
                                && match rule {
                                    Some(rule) => !self.simp_rule_reflexive(rule, &mut tagged)?,
                                    None => true,
                                };
                            let replacement_mvar_free = !replacement.type_.has_expr_mvar()
                                && !replacement.type_.has_level_mvar();
                            let (next, parent, value) = self.replace_rewritten_hypothesis(
                                goal,
                                &local,
                                replacement,
                                at_end,
                            )?;
                            let was_excluded = self.simp_excluded_local.as_ref() == Some(&local.id);
                            let let_value_changed = local.is_let()
                                && next
                                    .lctx
                                    .find(&local.id)
                                    .is_some_and(|after| after.value != local.value);
                            let preserve_inner_no_match = rules_allow_inner_no_match
                                && !let_value_changed
                                && parent.introduced.len() == 1
                                && replacement_mvar_free;
                            let replacement_id = parent
                                .introduced
                                .last()
                                .ok_or_else(|| failure(SourceInferenceError::Scope))?
                                .id
                                .clone();
                            *hyp_id = replacement_id.clone();
                            self.txn.lctx = next.lctx.clone();
                            if saturate {
                                for &idx in &local_rule_indices {
                                    self.tick()?;
                                    if let SimpRule::Local(id) = &mut rules[idx]
                                        && id == &local.id
                                    {
                                        *id = replacement_id.clone();
                                        if let Some(pi) = post_index.as_mut() {
                                            self.post_index_update_local(pi, idx, &rules[idx])?;
                                        }
                                    }
                                }
                            } else {
                                // The pin builds its simp set once, so a located
                                // hypothesis that was actually rewritten keeps no
                                // rule for the rest of the tactic — measured at
                                // v4.32.0: neither its old form nor its rewritten
                                // form fires afterwards, while an unrewritten
                                // located hypothesis's rule stays live. Only
                                // `simp_all`'s saturating revisits remap.
                                let _ = &replacement_id;
                                for &idx in &local_rule_indices {
                                    if matches!(&rules[idx], SimpRule::Local(id) if id == &local.id)
                                    {
                                        rules[idx] = SimpRule::Local(FVarId(Name::anonymous()));
                                        if let Some(pi) = post_index.as_mut() {
                                            self.post_index_remove_local(pi, idx);
                                        }
                                    }
                                }
                            }
                            // Rewriting the currently excluded hypothesis does not change
                            // the active rule set `rules \ {excluded}` for subsequent steps
                            // of the same hypothesis; keep `no_match` alive within this
                            // inner loop and invalidate it once this hypothesis finishes.
                            if let_value_changed {
                                any_let_modified = true;
                                hyp_let_value_changed = true;
                                norm_clean.clear();
                            }
                            if preserve_inner_no_match {
                                cached_excluded = if saturate && was_excluded {
                                    Some(replacement_id.clone())
                                } else {
                                    None
                                };
                            } else {
                                no_match_ready = false;
                                no_match = None;
                            }
                            proof.work.push(Work::Close(parent, value));
                            goal = next;
                            steps += 1;
                            advanced = true;
                            hyp_modified = true;
                        }
                        if !advanced {
                            break;
                        }
                    }
                    if hyp_modified
                        && (!local_rule_indices.is_empty()
                            || !rules_allow_inner_no_match
                            || hyp_let_value_changed)
                    {
                        no_match_ready = false;
                        no_match = None;
                    }
                }
                if !saturate || steps == previous_steps {
                    break;
                }
            }
            Ok(Some(goal))
        })();
        self.simp_excluded_local = saved_excluded;
        let Some(mut goal) = loop_result? else {
            return Ok(());
        };
        if saturate {
            // `simp_all` keeps no hypothesis left as `True` (`SimpAll.main`'s `tryClearMany`),
            // one it was given as `True` included, while `simp at h` does.
            let mut trivial = Vec::new();
            for (hyp_slot, hyp_id) in hyp_ids.iter().enumerate() {
                self.tick()?;
                if cleared.contains(&hyp_slot) {
                    continue;
                }
                let Some(local) = goal.lctx.find(hyp_id) else {
                    continue;
                };
                if is_true(&self.instantiate(&local.type_)?) {
                    trivial.push(local.id.clone());
                }
            }
            if !trivial.is_empty() {
                let before: HashSet<_> = goal
                    .lctx
                    .decls()
                    .iter()
                    .map(|local| local.id.clone())
                    .collect();
                goal = self.try_clear_proof_locals(proof, goal, &trivial)?;
                let after: HashSet<_> = goal
                    .lctx
                    .decls()
                    .iter()
                    .map(|local| local.id.clone())
                    .collect();
                for &idx in &local_rule_indices {
                    if matches!(&rules[idx], SimpRule::Local(id) if before.contains(id) && !after.contains(id))
                    {
                        rules[idx] = SimpRule::Local(FVarId(Name::anonymous()));
                        if let Some(pi) = post_index.as_mut() {
                            self.post_index_remove_local(pi, idx);
                        }
                    }
                }
            }
            // `SimpAll.main` re-asserts the first hypothesis whose type changed and every
            // hypothesis after it, at the end of the context in their order, and clears the
            // originals: measured at v4.32.0, `(h₁ : a + 0 = 1) (q : Prop) (h₃ : b = 2)
            // (r : Prop)` ends as `q r : Prop`, `h₁ : a = 1`, `h₃ : b = 2`. A hypothesis left as
            // `True` is not asserted, and one that other locals or the target read is not one
            // of its entries.
            let mut moving = false;
            for (hyp_slot, (hyp_id, history)) in hyp_ids.iter_mut().zip(&histories).enumerate() {
                self.tick()?;
                if cleared.contains(&hyp_slot) {
                    continue;
                }
                let Some(local) = goal.lctx.find(hyp_id).cloned() else {
                    continue;
                };
                if is_true(&self.instantiate(&local.type_)?) {
                    continue;
                }
                moving |= history.len() > 1;
                if !moving
                    || self
                        .clear_blocker(&goal, &HashSet::from([local.id.clone()]))?
                        .is_some()
                {
                    continue;
                }
                self.txn.lctx = goal.lctx.clone();
                let moved = Typed {
                    value: Expr::fvar(local.id.clone()),
                    type_: local.type_.clone(),
                };
                let (next, parent, value) =
                    self.replace_rewritten_hypothesis(goal, &local, moved, true)?;
                let moved_id = parent
                    .introduced
                    .last()
                    .ok_or_else(|| failure(SourceInferenceError::Scope))?
                    .id
                    .clone();
                *hyp_id = moved_id.clone();
                for &idx in &local_rule_indices {
                    self.tick()?;
                    if let SimpRule::Local(id) = &mut rules[idx]
                        && id == &local.id
                    {
                        *id = moved_id.clone();
                    }
                }
                proof.work.push(Work::Close(parent, value));
                goal = next;
            }
        }
        if locations.target {
            let reuse_no_match = if !saturate
                && local_rule_indices.is_empty()
                && !any_let_modified
                && !rules.iter().any(|r| {
                    matches!(r, SimpRule::LocalAssumption)
                        || matches!(r, SimpRule::Explicit(e) if e.global.is_none())
                }) {
                no_match
            } else {
                None
            };
            return self.simplify_goal_with_rules_indexed(
                proof,
                goal,
                &rules,
                steps,
                None,
                post_index,
                reuse_no_match,
            );
        }
        if steps == 0 {
            return Err(error(TacticError::SimplificationNoProgress));
        }
        proof.work.push(Work::Goal(goal));
        Ok(())
    }
}

fn is_true(type_: &Expr) -> bool {
    matches!(type_.node(), ExprNode::Const { name, levels }
        if levels.is_empty() && *name == Name::from_components(["True"]))
}

fn is_false(type_: &Expr) -> bool {
    matches!(type_.node(), ExprNode::Const { name, levels }
        if levels.is_empty() && *name == Name::from_components(["False"]))
}
