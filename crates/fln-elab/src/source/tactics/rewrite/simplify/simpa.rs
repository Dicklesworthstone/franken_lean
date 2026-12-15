//! Simplify the goal and evidence independently, then require actual closure.
//! Evidence enters through the outer heap term driver; attempts retain work.
use super::*;

impl Context {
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
        let (rules, config) = self.simp_selection(args)?;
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
        let (rules, config) = self.simp_selection(args)?;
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
        // The pin's bare `simpa` simplifies the GOAL and then closes with a
        // plain `assumption` against the UNSIMPLIFIED hypotheses — measured at
        // v4.32.0, where its failure is "Tactic `assumption` failed". Evidence
        // types are never simplified here; that is the `using` form's job, and
        // trying each hypothesis as implicit `using` evidence accepted goals
        // the pin rejects (reference_differential.tsv, native_simpa Reference
        // 16). A goal simp closes outright still succeeds.
        let start = proof.work.len();
        match self.simplify_goal_with_rules(proof, goal.clone(), rules, 0, None) {
            Ok(()) => {}
            Err(NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                TacticError::SimplificationNoProgress,
            ))) => {
                // The pin's bare `simpa` still closes by assumption when simp
                // makes no progress — measured at v4.32.0: `simpa only []`
                // with `h : P` proves `P`. The no-progress path commits
                // nothing, so the original goal is intact for assumption.
                let value = self
                    .matching_assumption(&goal)?
                    .ok_or_else(|| error(TacticError::NoMatchingAssumption))?;
                return self.close_proof_goal(goal, value);
            }
            Err(other) => return Err(other),
        }
        let mut index = start;
        while index < proof.work.len() {
            self.tick()?;
            if let Work::Goal(child) = &proof.work[index] {
                let child = child.clone();
                if self.txn.mvars.is_assigned(&child.id) {
                    index += 1;
                    continue;
                }
                let value = self
                    .matching_assumption(&child)?
                    .ok_or_else(|| error(TacticError::NoMatchingAssumption))?;
                self.close_proof_goal(child, value)?;
            }
            index += 1;
        }
        Ok(())
    }

    /// Validate an unreduced term before choosing a successful alternative.
    /// Unifying a hole directly with the term could normalize away invalid
    /// annotations or unused arguments before assignment checking sees them.
    /// A non-unfoldable reference forces K1's existing assignment guard to
    /// check the original typed let in its captured local telescope instead.
    fn validate_simpa_evidence(&mut self, term: &Typed) -> Result<(), NatDefinitionElabError> {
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
        self.validate_simpa_evidence(&term)?;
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
        let name = self.fresh_name()?;
        self.txn.lctx = goal.lctx.clone();
        self.add_proof_local(&mut goal, name.clone(), term, true, None)?;
        goal.no_implicit_lambda = true;
        let post_index = self.build_post_rule_index(rules)?;
        let permute = self.simp_rules_permute(rules)?;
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
                    NodeFirstExpr::Matched(evidence, occurrence, reverse) => {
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
                                NodeFirstExpr::Matched(evidence, occurrence, reverse) => match self
                                    .rewrite_hypothesis_value(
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
                                        SourceInferenceError::Tactic(TacticError::RewriteNoMatch),
                                    )) => self.restore_simp_trial(before_binder),
                                    Err(error) => return Err(error),
                                },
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
                    (0..rules.len()).collect()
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
