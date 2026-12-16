//! Definitional goal replacement, with the written target retained in the
//! proof term. A successful equality probe is not declaration admission.

use super::*;

impl Context {
    pub(in crate::source) fn change_proof_goal(
        &mut self,
        proof: &mut ProofState<'_>,
        mut goal: ProofGoal,
        annotation: Typed,
        locations: Option<rewrite::RewriteLocations>,
    ) -> Result<(), NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        self.resolve_instances(false)?;
        self.flush(false)?;
        self.sort_level(&annotation)?;

        let (hypothesis_ids, change_target, all): (Vec<FVarId>, bool, bool) = match locations {
            None => (Vec::new(), true, false),
            Some(loc) if loc.all => {
                let hyps: Vec<FVarId> = goal
                    .lctx
                    .decls()
                    .iter()
                    .filter(|local| !self.is_matrix_hypothesis(local))
                    .map(|local| local.id.clone())
                    .collect();
                (hyps, true, true)
            }
            Some(loc) => {
                let mut hyps = Vec::with_capacity(loc.hypotheses.len());
                for name in loc.hypotheses {
                    let local = goal
                        .lctx
                        .find_by_user_name(&name)
                        .filter(|local| !self.is_matrix_hypothesis(local))
                        .ok_or_else(|| error(TacticError::RewriteLocation))?;
                    hyps.push(local.id.clone());
                }
                (hyps, loc.target, false)
            }
        };

        let mut any_changed = false;
        let mut defaults_applied = false;
        let mut passes = 0u8;
        loop {
            passes += 1;
            for id in &hypothesis_ids {
                self.tick()?;
                self.txn.lctx = goal.lctx.clone();
                let local = goal
                    .lctx
                    .find(id)
                    .cloned()
                    .ok_or_else(|| error(TacticError::RewriteLocation))?;
                let matched = if all {
                    let mut trial = self.clone();
                    trial.show_result_hint(&annotation.value, &local.type_)?;
                    let ok = trial.coercion_eq(&annotation.value, &local.type_)?;
                    self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
                    if ok {
                        *self = trial;
                    }
                    ok
                } else {
                    self.show_result_hint(&annotation.value, &local.type_)?;
                    let mut ok = self.coercion_eq(&annotation.value, &local.type_)?;
                    if !ok {
                        if !defaults_applied {
                            self.resolve_instances_with_defaults()?;
                            self.flush(false)?;
                            defaults_applied = true;
                        }
                        ok = self.coercion_eq(&annotation.value, &local.type_)?;
                    }
                    ok
                };
                if !matched {
                    if all {
                        continue;
                    }
                    return Err(error(TacticError::ChangeMismatch));
                }
                let next_type = self.instantiate(&annotation.value)?;
                let (child, parent, body) = self.replace_rewritten_hypothesis(
                    goal,
                    &local,
                    Typed {
                        value: Expr::fvar(local.id.clone()),
                        type_: next_type,
                    },
                    false,
                )?;
                proof.work.push(Work::Close(parent, body));
                goal = child;
                any_changed = true;
            }

            if change_target {
                self.txn.lctx = goal.lctx.clone();
                // This equality must hold before subsequent tactics run, not merely
                // during final admission. Otherwise `first` could select a branch
                // which changed the target to an unrelated proposition.
                // The pin's `elabChange` (vendored Tactic/Change.lean:30-48) retries
                // after pending synthesis, and `runTermElab` applies default instances
                // before its final `isDefEq`, so `change 5 = 5` meets `2 + 3 = 5`.
                // As the pin's `isDefEq`, assign what the written target and the goal determine
                // (`change 0 + 0 = 0` at `(0 : Int) + 0 = 0` fixes `?α := Int`) before any default.
                let matched = if all {
                    let mut trial = self.clone();
                    trial.show_result_hint(&annotation.value, &goal.target)?;
                    let ok = trial.coercion_eq(&annotation.value, &goal.target)?;
                    self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
                    if ok {
                        *self = trial;
                    }
                    ok
                } else {
                    self.show_result_hint(&annotation.value, &goal.target)?;
                    let mut ok = self.coercion_eq(&annotation.value, &goal.target)?;
                    if !ok {
                        if !defaults_applied {
                            self.resolve_instances_with_defaults()?;
                            self.flush(false)?;
                            defaults_applied = true;
                        }
                        ok = self.coercion_eq(&annotation.value, &goal.target)?;
                    }
                    ok
                };
                if matched {
                    let target = self.instantiate(&annotation.value)?;
                    let (witness, child) = self.proof_goal(target.clone())?;

                    // Retain the full written target as a checked annotation. Erasing it
                    // after the conversion probe could erase an invalid subterm that the
                    // elaborator left for K1 (for example inside a discarded argument).
                    let value = Expr::let_e(
                        Name::anonymous(),
                        target,
                        witness,
                        Expr::bvar(0).expect("fixed target-replacement identity binder"),
                        false,
                    );
                    proof.work.push(Work::Close(goal, value));
                    proof.work.push(Work::Goal(child));
                    return Ok(());
                } else if !all {
                    return Err(error(TacticError::ChangeMismatch));
                }
            }

            if any_changed || !all || defaults_applied || passes >= 2 {
                break;
            }
            self.txn.lctx = goal.lctx.clone();
            self.resolve_instances_with_defaults()?;
            self.flush(false)?;
            defaults_applied = true;
        }

        if !any_changed {
            return Err(error(TacticError::ChangeMismatch));
        }
        proof.work.push(Work::Goal(goal));
        Ok(())
    }
}
