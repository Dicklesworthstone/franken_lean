//! Simplification beneath binders opens fresh locals and lifts actual evidence.
//! The traversal and its closing continuations live on the heap. No raw bound
//! variable is ever assigned to a rewrite metavariable from an outer context.
use super::*;
pub(super) mod quantifiers;
#[cfg(test)]
mod tests;

struct BinderFrame {
    parent: Option<usize>,
    root: Expr,
    binder: Expr,
    /// `Some(local)` when opening a binder body; `None` when descending into
    /// the non-dependent domain `P` of a propositional implication `P → Q`.
    local: Option<LocalDecl>,
    outer: LocalContext,
    inner: LocalContext,
}

struct Scan {
    root: Expr,
    term: Expr,
    parent: Option<usize>,
    /// Already known to inhabit `Prop` (e.g. body of an enclosing known-Prop `∀`).
    known_prop: bool,
}

fn is_simp_template_nonmatch(error: &NatDefinitionElabError) -> bool {
    Context::rewrite_nonmatch(error)
        || matches!(
            error,
            NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                TacticError::RewriteNoMatch | TacticError::ApplyMismatch
            ))
        )
}

impl Context {
    /// Goal, hypothesis and `simpa using` simplification select identical
    /// evidence. A scoped rewrite lifts to an equality of the whole target;
    /// ordinary closed occurrences keep their existing transport direction.
    pub(super) fn simp_rule_evidence(
        &mut self,
        target: &Expr,
        rule: &SimpRule<'_>,
        premises: &[SimpRule<'_>],
        target_index: Option<&SimpTargetIndex>,
        binder_only: bool,
    ) -> Result<Option<(Typed, Expr, bool, SimpPlace)>, NatDefinitionElabError> {
        self.simp_rule_evidence_indexed(
            target,
            rule,
            premises,
            target_index,
            binder_only,
            None,
            None,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn simp_rule_evidence_indexed(
        &mut self,
        target: &Expr,
        rule: &SimpRule<'_>,
        premises: &[SimpRule<'_>],
        target_index: Option<&SimpTargetIndex>,
        binder_only: bool,
        post_index: Option<&PostRuleIndex>,
        mut no_match: Option<&mut SimpNoMatchCache>,
    ) -> Result<Option<(Typed, Expr, bool, SimpPlace)>, NatDefinitionElabError> {
        if matches!(rule, SimpRule::Discharger(_) | SimpRule::LocalAssumption) {
            return Ok(None);
        }
        // A rewrite at a node is already chosen: one beneath a binder or by `+arith` comes later.
        let limited = self.simp_reach_limit.is_some();
        if matches!(rule, SimpRule::Ac) {
            if limited {
                self.simp_reach_limit = None;
                return Ok(None);
            }
            let place = SimpPlace::of(SimpReach::Procedure);
            let evidence = match self.simp_ac_evidence(target)? {
                Some(evidence) => Some(evidence),
                None => self.simp_binder_rule(target, rule, premises)?,
            };
            return Ok(evidence.map(|evidence| (evidence, target.clone(), false, place)));
        }
        if let SimpRule::Conditional { depth, ite, dite } = rule {
            if !self.simp_target_may_contain_conditional_cached(
                target,
                premises,
                post_index,
                *ite,
                *dite,
                no_match.as_deref_mut(),
            )? {
                self.simp_reach_limit = None;
                return Ok(None);
            }
            let target_ground = !target.has_expr_mvar() && !target.has_level_mvar();
            let cache_for_call = if target_ground {
                no_match.as_deref_mut()
            } else {
                None
            };
            if let Some((evidence, occurrence, position)) = self.simp_conditional_evidence_indexed(
                target,
                premises,
                *depth,
                *ite,
                *dite,
                post_index,
                cache_for_call,
                0,
            )? {
                return Ok(Some((
                    evidence,
                    occurrence,
                    false,
                    SimpPlace::of(SimpReach::PreNode(position)),
                )));
            }
            if limited {
                return Ok(None);
            }
            let binder_cache = if target_ground { no_match } else { None };
            return Ok(self
                .simp_binder_rule_indexed(target, rule, premises, None, post_index, binder_cache)?
                .map(|evidence| {
                    (
                        evidence,
                        target.clone(),
                        false,
                        SimpPlace::of(SimpReach::PreBinder),
                    )
                }));
        }
        if matches!(rule, SimpRule::Decide) {
            // The walk reaches every closed proposition, under binders too: one mentioning a
            // bound variable is never decided (`simpUsingDecide` skips free variables).
            return Ok(self
                .simp_decide_evidence(target)?
                .map(|(evidence, occurrence)| {
                    (
                        evidence,
                        occurrence,
                        false,
                        SimpPlace::of(SimpReach::Decide),
                    )
                }));
        }
        if matches!(rule, SimpRule::Arith) {
            if limited {
                self.simp_reach_limit = None;
                return Ok(None);
            }
            let place = SimpPlace::of(SimpReach::Arith);
            if let Some((evidence, occurrence)) = self.simp_arith_evidence(target)? {
                return Ok(Some((evidence, occurrence, false, place)));
            }
            return Ok(self
                .simp_binder_rule(target, rule, premises)?
                .map(|evidence| (evidence, target.clone(), false, place)));
        }
        if let SimpRule::Simprocs(set) = rule {
            // The procedures run after every theorem: a chosen theorem rewrite comes first.
            if limited {
                self.simp_reach_limit = None;
                return Ok(None);
            }
            let place = SimpPlace::of(SimpReach::Procedure);
            if let Some((evidence, occurrence)) = self.simp_procedure_evidence(target, *set)? {
                return Ok(Some((evidence, occurrence, false, place)));
            }
            return Ok(self
                .simp_binder_rule(target, rule, premises)?
                .map(|evidence| (evidence, target.clone(), false, place)));
        }
        // The admitted statement is the rule's pattern. Unfolding selected
        // definitions here can erase that pattern before it ever meets the
        // target (for example, a generated equation for a matched definition).
        // Only instantiated premises go through simp_premise_target; the pin's
        // tryTheoremCore likewise matches the original lhs before discharge.
        if rule.is_cleared_local() {
            return Ok(None);
        }
        let key = self.simp_rule_node_key(rule)?;
        let try_closed = !binder_only
            && match (target_index, key.as_ref()) {
                (Some(index), Some(key)) => index.admits_closed(key),
                _ => true,
            };
        if try_closed {
            let term = self.selected_simp_term(rule)?;
            let failed_discharges = no_match.as_deref_mut().map(|cache| FailedDischargeCache {
                failed_discharges: &mut cache.failed_discharges,
                no_match_entries: &cache.entries,
                scope: 0,
            });
            if let Some(found) = self.instantiate_simp_rule(
                term,
                target,
                rule.reverse(),
                rule.post(),
                premises,
                key.as_ref(),
                post_index.filter(|pi| pi.groups.len() == premises.len()),
                failed_discharges,
            )? {
                assert!(
                    found.premises.is_empty(),
                    "simp discharges its own premises"
                );
                let place = SimpPlace {
                    reach: if rule.post() {
                        SimpReach::Node(found.position)
                    } else {
                        SimpReach::PreNode(found.position)
                    },
                    pattern: found.pattern,
                };
                return Ok(Some((found.rule, found.occurrence, rule.reverse(), place)));
            }
        }
        if limited {
            return Ok(None);
        }
        let try_binder = match target_index {
            Some(index) if !index.has_binder => false,
            Some(index) => key.as_ref().is_none_or(|key| index.admits_in_binder(key)),
            None => true,
        };
        if !try_binder {
            return Ok(None);
        }
        Ok(self
            .simp_binder_rule_indexed(
                target,
                rule,
                premises,
                Some(key.as_ref()),
                post_index,
                no_match,
            )?
            .map(|evidence| {
                (
                    evidence,
                    target.clone(),
                    false,
                    SimpPlace::of(if rule.post() {
                        SimpReach::Binder
                    } else {
                        SimpReach::PreBinder
                    }),
                )
            }))
    }

    /// Lift equality of an occurrence through a constant-result context. A
    /// dependent context is not silently coerced into homogeneous congruence.
    pub(super) fn simp_occurrence_equality(
        &mut self,
        root: &Expr,
        occurrence: &Expr,
        evidence: Typed,
        reverse: bool,
    ) -> Result<(Expr, Typed), NatDefinitionElabError> {
        // The rewrite has already been selected. Congruence proof construction
        // uses ordinary conversion, independently of the matching policy.
        let previous = self.simp_reductions.take();
        let result =
            self.simp_occurrence_equality_unconfigured(root, occurrence, evidence, reverse);
        self.simp_reductions = previous;
        result
    }

    fn simp_occurrence_equality_unconfigured(
        &mut self,
        root: &Expr,
        occurrence: &Expr,
        mut evidence: Typed,
        reverse: bool,
    ) -> Result<(Expr, Typed), NatDefinitionElabError> {
        // Matching a rule can assign open universe/expression metavariables
        // shared with `root` (for example in a declaration header before
        // universe generalization). Instantiate all inputs before comparing.
        let root = self.instantiate(root)?;
        let occurrence = self.instantiate(occurrence)?;
        evidence.type_ = self.instantiate(&evidence.type_)?;
        evidence.value = self.instantiate(&evidence.value)?;
        let (level, domain, left, right) =
            equality_target(&evidence.type_).ok_or_else(|| error(TacticError::ExpectedEquality))?;
        let (from, replacement) = if reverse {
            evidence.value =
                self.symmetric_equality(&level, &domain, &left, &right, evidence.value)?;
            evidence.type_ =
                equality::equation(level.clone(), domain.clone(), right.clone(), left.clone());
            (right, left)
        } else {
            (left, right)
        };
        if self.rewrite_same(&root, &occurrence)? {
            return Ok((replacement, evidence));
        }
        let result_type = self
            .known_type(&root)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let result_sort = self
            .known_type(&result_type)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let universe = self.sort_level(&Typed {
            value: result_type.clone(),
            type_: result_sort,
        })?;
        let marker = self.equality_local(domain.clone())?;
        let witness = FVarId(self.fresh_name()?);
        let cast_ctx = crate::source::tactics::rewrite::SimpCastContext {
            u: &level,
            alpha: &domain,
            start: &from,
            witness: &witness,
        };
        let (template, matched, used_witness) = self.select_simp_template_with_cast(
            &root,
            &occurrence,
            &marker.id,
            &domain,
            &result_type,
            Some(cast_ctx),
        )?;
        if !matched {
            return Err(error(TacticError::RewriteNoMatch));
        }
        if used_witness {
            let with_witness = template
                .abstract_fvar(&witness, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            let with_witness = self.substitute(&with_witness, &evidence.value)?;
            let abstracted = with_witness
                .abstract_fvar(&marker.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            let next = self.substitute(&abstracted, &replacement)?;
            let eq_domain = app(
                Expr::const_(Name::from_components(["Eq"]), vec![level.clone()]),
                [domain.clone(), from.clone(), Expr::fvar(marker.id.clone())],
            );
            let motive_eq = equality::equation(
                universe.clone(),
                result_type.clone(),
                root.clone(),
                template,
            )
            .abstract_fvar(&witness, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?;
            let motive_body = Expr::lam(
                Name::from_components(["t"]),
                eq_domain,
                motive_eq,
                BinderInfo::Default,
            )
            .abstract_fvar(&marker.id, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?;
            let motive = Expr::lam(
                marker.id.0,
                domain.clone(),
                motive_body,
                BinderInfo::Default,
            );
            let minor = app(
                Expr::const_(
                    Name::from_components(["Eq", "refl"]),
                    vec![universe.clone()],
                ),
                [result_type.clone(), root.clone()],
            );
            let value = app(
                Expr::const_(
                    Name::from_components(["Eq", "rec"]),
                    vec![Level::zero(), level],
                ),
                [domain, from, motive, minor, replacement, evidence.value],
            );
            return Ok((
                next.clone(),
                Typed {
                    value,
                    type_: equality::equation(universe, result_type, root, next),
                },
            ));
        }
        let next = {
            let abstracted = template
                .abstract_fvar(&marker.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            self.substitute(&abstracted, &replacement)?
        };
        let selector = self.close_equality_binder(&marker, template, true)?;
        let Some(selector_type) = self.known_type(&selector)? else {
            return Err(error(TacticError::ApplyMismatch));
        };
        let expected = Expr::forall_e(
            Name::anonymous(),
            domain,
            result_type.clone(),
            BinderInfo::Default,
        );
        if !self.proof_types_match(&selector_type, &expected)? {
            return Err(error(TacticError::ApplyMismatch));
        }
        let result = self.selector_congruence(&evidence, &result_type, &universe, &selector)?;
        Ok((
            next.clone(),
            Typed {
                value: result.value,
                type_: equality::equation(universe, result_type, root, next),
            },
        ))
    }

    fn simp_open_body_rule(
        &mut self,
        body: &Expr,
        rule: &SimpRule<'_>,
        premises: &[SimpRule<'_>],
        key: Option<&SimpKey>,
    ) -> Result<Option<(Expr, Typed)>, NatDefinitionElabError> {
        self.simp_open_body_rule_indexed(body, rule, premises, key, None, None, 0)
    }

    #[allow(clippy::too_many_arguments)]
    fn simp_open_body_rule_indexed(
        &mut self,
        body: &Expr,
        rule: &SimpRule<'_>,
        premises: &[SimpRule<'_>],
        key: Option<&SimpKey>,
        post_index: Option<&PostRuleIndex>,
        no_match: Option<&mut SimpNoMatchCache>,
        scope_id: usize,
    ) -> Result<Option<(Expr, Typed)>, NatDefinitionElabError> {
        // Decision never opens a binder: its walk already reaches every closed proposition.
        if matches!(rule, SimpRule::Decide) {
            return Ok(None);
        }
        if matches!(rule, SimpRule::Ac) {
            let Some(evidence) = self.simp_ac_evidence(body)? else {
                return Ok(None);
            };
            return self
                .simp_occurrence_equality(body, body, evidence, false)
                .map(Some);
        }
        if let SimpRule::Conditional { depth, ite, dite } = rule {
            let Some((evidence, occurrence, _)) = self.simp_conditional_evidence_indexed(
                body, premises, *depth, *ite, *dite, post_index, no_match, scope_id,
            )?
            else {
                return Ok(None);
            };
            return self
                .simp_occurrence_equality(body, &occurrence, evidence, false)
                .map(Some);
        }
        if matches!(rule, SimpRule::Arith) {
            let Some((evidence, occurrence)) = self.simp_arith_evidence(body)? else {
                return Ok(None);
            };
            return self
                .simp_occurrence_equality(body, &occurrence, evidence, false)
                .map(Some);
        }
        if let SimpRule::Simprocs(set) = rule {
            let Some((evidence, occurrence)) = self.simp_procedure_evidence(body, *set)? else {
                return Ok(None);
            };
            return self
                .simp_occurrence_equality(body, &occurrence, evidence, false)
                .map(Some);
        }
        // Keep the admitted rule pattern intact beneath binders too, matching
        // `simp_rule_evidence` and the pin's `tryTheoremCore`: unfolding
        // `.toUnfold` definitions into a theorem's statement before matching
        // erases patterns and burns work on every candidate rule under binders.
        if rule.is_cleared_local() {
            return Ok(None);
        }
        let term = self.selected_simp_term(rule)?;
        let failed_discharges = no_match.map(|cache| FailedDischargeCache {
            failed_discharges: &mut cache.failed_discharges,
            no_match_entries: &cache.entries,
            scope: scope_id,
        });
        let Some(found) = self.instantiate_simp_rule(
            term,
            body,
            rule.reverse(),
            rule.post(),
            premises,
            key,
            post_index.filter(|pi| pi.groups.len() == premises.len()),
            failed_discharges,
        )?
        else {
            return Ok(None);
        };
        assert!(found.premises.is_empty(), "simp discharges its premises");
        match self.simp_occurrence_equality(body, &found.occurrence, found.rule, rule.reverse()) {
            Ok(pair) => Ok(Some(pair)),
            Err(e) if is_simp_template_nonmatch(&e) => Ok(None),
            Err(e) => Err(e),
        }
    }

    /// For a known-Prop dependent `∀` (`body.has_loose_bvar(0)`) or a `fun` whose body has
    /// loose bvars, `simp_binder_walk` is guaranteed to open the binder on the next iteration.
    /// When the rule's key does not admit that binder node itself, skip cloning a trial context
    /// and elaborating the rule on this intermediate binder layer (any closed subterms inside
    /// the body are visited once the binder opens).
    fn simp_open_body_cannot_match(
        &mut self,
        opened: &Expr,
        parent_known_prop: bool,
        rule: &SimpRule<'_>,
        key: Option<&SimpKey>,
    ) -> Result<bool, NatDefinitionElabError> {
        if matches!(
            rule,
            SimpRule::Ac
                | SimpRule::Conditional { .. }
                | SimpRule::Decide
                | SimpRule::Arith
                | SimpRule::Simprocs(_)
        ) {
            return Ok(false);
        }
        let Some(key) = key else {
            return Ok(false);
        };
        let will_open_next = match opened.node() {
            ExprNode::ForallE { body, .. } => parent_known_prop && body.has_loose_bvar(0),
            ExprNode::Lam { body, .. } => body.has_loose_bvars(),
            _ => false,
        };
        if !will_open_next {
            return Ok(false);
        }
        Ok(!self.simp_node_admits(key, opened)?)
    }

    fn simp_close_lambda(
        &mut self,
        frame: &BinderFrame,
        body: Expr,
        evidence: Typed,
    ) -> Result<(Expr, Typed), NatDefinitionElabError> {
        let ExprNode::Lam {
            binder_name,
            binder_type,
            binder_info,
            ..
        } = frame.binder.node()
        else {
            return Err(error(TacticError::MalformedScript));
        };
        let Some(local) = &frame.local else {
            return Err(error(TacticError::MalformedScript));
        };
        // Fast direct proof via canonical `Init.Prelude.funext`: avoids re-typing
        // the full lambda body (`known_type`), constructing a synthetic `ProofGoal`,
        // running `funext_step`, and invoking the unifier in `close_proof_goal`.
        if let Some((v, codomain, _, _)) = equality_target(&evidence.type_)
            && let Some(u_first) = canonical_funext_level_order(&self.txn.env)
        {
            let closed = body
                .abstract_fvar(&local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            let codomain_body = codomain
                .abstract_fvar(&local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            let next = Expr::lam(
                binder_name.clone(),
                binder_type.clone(),
                closed,
                *binder_info,
            );
            let pointwise = self.close_equality_binder(local, evidence.value, true)?;
            self.txn.lctx = frame.outer.clone();
            if let Some(domain_sort) = self.known_type(binder_type)? {
                let u = self.sort_level(&Typed {
                    value: binder_type.clone(),
                    type_: domain_sort,
                })?;
                let fn_level = Level::try_smart_imax(u.clone(), v.clone())
                    .map_err(|_| failure(SourceInferenceError::ResourceLimit))?;
                let beta = Expr::lam(
                    binder_name.clone(),
                    binder_type.clone(),
                    codomain_body.clone(),
                    *binder_info,
                );
                let fn_type = Expr::forall_e(
                    binder_name.clone(),
                    binder_type.clone(),
                    codomain_body,
                    *binder_info,
                );
                let levels = if u_first { vec![u, v] } else { vec![v, u] };
                let value = [
                    binder_type.clone(),
                    beta,
                    frame.binder.clone(),
                    next.clone(),
                    pointwise,
                ]
                .into_iter()
                .fold(
                    Expr::const_(Name::from_components(["funext"]), levels),
                    Expr::app,
                );
                let equation =
                    equality::equation(fn_level, fn_type, frame.binder.clone(), next.clone());
                return Ok((
                    next,
                    Typed {
                        value,
                        type_: equation,
                    },
                ));
            }
            return Err(failure(SourceInferenceError::ExpectedType));
        }
        let closed = body
            .abstract_fvar(&local.id, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        let next = Expr::lam(
            binder_name.clone(),
            binder_type.clone(),
            closed,
            *binder_info,
        );
        // Abstract the body evidence before restoring the enclosing context.
        let pointwise = self.close_equality_binder(local, evidence.value, true)?;
        self.txn.lctx = frame.outer.clone();
        let type_ = self
            .known_type(&frame.binder)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let sort = self
            .known_type(&type_)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let level = self.sort_level(&Typed {
            value: type_.clone(),
            type_: sort,
        })?;
        let equation = equality::equation(level, type_, frame.binder.clone(), next.clone());
        let (_, goal) = self.proof_goal(equation.clone())?;
        let (value, child) = self.funext_step(&goal)?;
        self.close_proof_goal(child, pointwise)?;
        let value = self.instantiate(&value)?;
        Ok((
            next,
            Typed {
                value,
                type_: equation,
            },
        ))
    }

    /// A retained `have` keeps its value and binder after rewriting the body.
    /// Abstract the actual body equality under that same let: its type is
    /// definitionally the equality of the original and rebuilt expressions.
    fn simp_close_have(
        &mut self,
        frame: &BinderFrame,
        body: Expr,
        evidence: Typed,
    ) -> Result<(Expr, Typed), NatDefinitionElabError> {
        let ExprNode::LetE {
            decl_name,
            type_,
            value,
            non_dep: true,
            ..
        } = frame.binder.node()
        else {
            return Err(error(TacticError::MalformedScript));
        };
        let Some(local) = &frame.local else {
            return Err(error(TacticError::MalformedScript));
        };
        let close = |expression: &Expr, non_dep| {
            expression
                .abstract_fvar(&local.id, 0)
                .map(|body| {
                    Expr::let_e(
                        decl_name.clone(),
                        type_.clone(),
                        value.clone(),
                        body,
                        non_dep,
                    )
                })
                .map_err(|_| failure(SourceInferenceError::Scope))
        };
        let next = close(&body, true)?;
        // The equation proved by the evidence mentions the opened local even
        // though the rewritten expression's result type does not.
        let proof = close(&evidence.value, false)?;
        self.txn.lctx = frame.outer.clone();
        let result_type = self
            .known_type(&frame.binder)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let sort = self
            .known_type(&result_type)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let level = self.sort_level(&Typed {
            value: result_type.clone(),
            type_: sort,
        })?;
        Ok((
            next.clone(),
            Typed {
                value: proof,
                type_: equality::equation(level, result_type, frame.binder.clone(), next),
            },
        ))
    }

    fn simp_close_binder_equality(
        &mut self,
        frame: &BinderFrame,
        body: Expr,
        evidence: Typed,
    ) -> Result<Typed, NatDefinitionElabError> {
        let previous = self.simp_reductions.take();
        let result = match frame.binder.node() {
            ExprNode::Lam { .. } => self.simp_close_lambda(frame, body, evidence),
            ExprNode::ForallE { .. } if frame.local.is_none() => {
                self.simp_close_forall_domain(frame, body, evidence)
            }
            _ if frame.local.is_none() && quantifiers::exists_prop_app(&frame.binder).is_some() => {
                self.simp_close_exists_domain(frame, body, evidence)
            }
            ExprNode::ForallE { .. } => self.simp_close_forall(frame, body, evidence),
            ExprNode::LetE { non_dep: true, .. } => self.simp_close_have(frame, body, evidence),
            _ => unreachable!("only opened binders have frames"),
        };
        self.simp_reductions = previous;
        result.map(|(_, evidence)| evidence)
    }

    fn simp_binder_walk(
        &mut self,
        target: &Expr,
        rule: &SimpRule<'_>,
        premises: &[SimpRule<'_>],
        precomputed_key: Option<Option<&SimpKey>>,
        post_index: Option<&PostRuleIndex>,
        mut no_match: Option<&mut SimpNoMatchCache>,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        let computed_key = match precomputed_key {
            Some(_) => None,
            None => self.simp_rule_node_key(rule)?,
        };
        let key = match precomputed_key {
            Some(key) => key,
            None => computed_key.as_ref(),
        };
        let mut frames = Vec::<BinderFrame>::new();
        let mut frame_scopes = Vec::<Option<usize>>::new();
        let matched_index = post_index.filter(|pi| pi.groups.len() == premises.len());
        let owned_conditional;
        let conditional = if !rule.post() {
            Some(match matched_index {
                Some(pi) => &*pi.conditional_selections,
                None => {
                    owned_conditional = self.conditional_selections(premises)?;
                    &owned_conditional
                }
            })
        } else {
            None
        };
        let outer = self.txn.lctx.clone();
        let mut pending = vec![Scan {
            root: target.clone(),
            term: target.clone(),
            parent: None,
            known_prop: false,
        }];
        // Allocation identity alone is insufficient after opening binders.
        // Keep every traversed term alive and distinguish lexical contexts.
        let mut visited = HashSet::new();
        let mut retained = Vec::new();
        while let Some(scan) = pending.pop() {
            self.tick()?;
            if !visited.insert((scan.parent, scan.term.allocation_identity())) {
                continue;
            }
            retained.push(scan.term.clone());
            if scan.term.has_loose_bvars() {
                continue;
            }
            if let Some(selections) = conditional {
                self.txn.lctx = match scan.parent {
                    Some(index) => frames[index].inner.clone(),
                    None => outer.clone(),
                };
                if self.simp_conditional_head_exposed(&scan.term, selections)? {
                    continue;
                }
            }
            let binding = match scan.term.node() {
                ExprNode::Lam {
                    binder_type,
                    body,
                    binder_info,
                    ..
                }
                | ExprNode::ForallE {
                    binder_type,
                    body,
                    binder_info,
                    ..
                } => Some((binder_type, body, *binder_info, None)),
                ExprNode::LetE {
                    type_,
                    value,
                    body,
                    non_dep: true,
                    ..
                } => Some((type_, body, BinderInfo::Default, Some(value))),
                _ => None,
            };
            if let Some((binder_type, body, binder_info, value)) = binding {
                // Applications share an arena context index; cloning a whole
                // local telescope at every expression edge is unnecessary.
                self.txn.lctx = match scan.parent {
                    Some(index) => frames[index].inner.clone(),
                    None => outer.clone(),
                };
                let is_forall = matches!(scan.term.node(), ExprNode::ForallE { .. });
                if is_forall && !scan.known_prop && !self.simp_known_proposition(&scan.term)? {
                    // The pin's dependent non-Prop Pi path only performs
                    // definitional simplification, not theorem rewriting.
                    continue;
                }
                let enclosing = self.txn.lctx.clone();
                let parent_scope = match scan.parent {
                    Some(index) => frame_scopes[index],
                    None => Some(0),
                };
                let (local, child_scope) = if let Some(p_scope) = parent_scope
                    && let Some((child_scope, id)) = no_match.as_deref_mut().and_then(|cache| {
                        cache.open_binder(p_scope, binder_type, binder_info, value, &enclosing)
                    }) {
                    (
                        LocalDecl {
                            id: id.clone(),
                            user_name: id.0,
                            type_: binder_type.clone(),
                            value: value.cloned(),
                            binder_info,
                            index: 0,
                        },
                        Some(child_scope),
                    )
                } else {
                    let mut local = self.equality_local(binder_type.clone())?;
                    local.binder_info = binder_info;
                    local.value = value.cloned();
                    (local, None)
                };
                // Generated names cannot capture a selected source lemma.
                let opened = self.substitute(body, &Expr::fvar(local.id.clone()))?;
                eliminate::add_local(&mut self.txn.lctx, &local);
                // `simp_visited_target_index(&opened)` partitions closed subterms
                // of `opened` from subterms strictly beneath nested binders in one
                // pass, skipping both `simp_open_body_rule` (when `key` only lives
                // inside nested binders) and deeper binder walks (when `opened` has
                // no further binders admitting `key`).
                let opened_index = match key {
                    Some(_) => self.simp_visited_target_index(&opened)?,
                    None => None,
                };
                let body_admits = match (key, opened_index.as_ref()) {
                    (Some(key), Some(index)) => index.admits(key),
                    _ => true,
                };
                if body_admits {
                    let top_admits = match (key, opened_index.as_ref()) {
                        (Some(key), Some(index)) => index.admits_closed(key),
                        _ => true,
                    };
                    let nested_admits = match (key, opened_index.as_ref()) {
                        (Some(key), Some(index)) => index.admits_in_binder(key),
                        _ => true,
                    };
                    let frame = BinderFrame {
                        parent: scan.parent,
                        root: scan.root.clone(),
                        binder: scan.term.clone(),
                        local: Some(local.clone()),
                        outer: enclosing.clone(),
                        inner: self.txn.lctx.clone(),
                    };
                    let index = frames.len();
                    frames.push(frame);
                    frame_scopes.push(child_scope);
                    if top_admits
                        && !self.simp_open_body_cannot_match(&opened, is_forall, rule, key)?
                    {
                        let (body_cache, body_scope) = match child_scope {
                            Some(scope) => (no_match.as_deref_mut(), scope),
                            None => (None, 0),
                        };
                        let before = self.rewrite_trial();
                        match self.simp_open_body_rule_indexed(
                            &opened,
                            rule,
                            premises,
                            key,
                            matched_index,
                            body_cache,
                            body_scope,
                        ) {
                            Ok(Some((next, evidence))) => {
                                if let Some((_, evidence)) =
                                    self.simp_lift_binder_frames(&frames, index, next, evidence)?
                                {
                                    return Ok(Some(evidence));
                                }
                                self.restore_simp_trial(before);
                            }
                            Ok(None) => self.restore_simp_trial(before),
                            Err(problem) => return Err(problem),
                        }
                    }
                    if nested_admits {
                        pending.push(Scan {
                            root: opened.clone(),
                            term: opened,
                            parent: Some(index),
                            // `∀ x, B` inhabits `Prop` iff `B` inhabits `Prop`.
                            known_prop: is_forall,
                        });
                    }
                }
                // A propositional arrow `P → Q` simplifies binders inside `P` (`simpArrow` at
                // the pin), lifting `P = P'` via `congrArg (fun X => X → Q)` when non-dependent,
                // or via `forall_prop_congr_dom` (`Lean/Meta/Tactic/Simp/Main.lean:372-402`) when
                // `Q` depends on the proof `h : P` and `P : Prop`.
                let simplify_domain = is_forall
                    && (!body.has_loose_bvars()
                        || ({
                            self.txn.lctx = enclosing.clone();
                            self.simp_known_proposition(binder_type)?
                                && self.has_canonical_forall_prop_congr_dom()
                        }));
                if simplify_domain {
                    let domain_index = match key {
                        Some(_) => {
                            self.txn.lctx = enclosing.clone();
                            self.simp_visited_target_index(binder_type)?
                        }
                        None => None,
                    };
                    let domain_admits = match (key, domain_index.as_ref()) {
                        (Some(key), Some(index)) => index.admits(key),
                        _ => true,
                    };
                    if domain_admits {
                        let domain_top_admits = match (key, domain_index.as_ref()) {
                            (Some(key), Some(index)) => index.admits_closed(key),
                            _ => true,
                        };
                        let domain_nested_admits = match (key, domain_index.as_ref()) {
                            (Some(key), Some(index)) => index.admits_in_binder(key),
                            _ => true,
                        };
                        let domain_index = frames.len();
                        frames.push(BinderFrame {
                            parent: scan.parent,
                            root: scan.root.clone(),
                            binder: scan.term.clone(),
                            local: None,
                            outer: enclosing.clone(),
                            inner: enclosing,
                        });
                        frame_scopes.push(parent_scope);
                        // Direct top-level occurrence matching skips dependent `ForallE` domains
                        // because rewriting them requires `forall_prop_congr_dom` (`Eq.substr`
                        // transport of the bound proof in the body). Try the rule on `binder_type`
                        // here before descending into any nested binders inside `binder_type`.
                        if body.has_loose_bvars() && domain_top_admits {
                            self.txn.lctx = frames[domain_index].outer.clone();
                            if !self.simp_open_body_cannot_match(binder_type, true, rule, key)? {
                                let (dom_cache, dom_scope) = match parent_scope {
                                    Some(scope) => (no_match.as_deref_mut(), scope),
                                    None => (None, 0),
                                };
                                let before = self.rewrite_trial();
                                match self.simp_open_body_rule_indexed(
                                    binder_type,
                                    rule,
                                    premises,
                                    key,
                                    matched_index,
                                    dom_cache,
                                    dom_scope,
                                ) {
                                    Ok(Some((next, evidence))) => {
                                        if let Some((_, evidence)) = self.simp_lift_binder_frames(
                                            &frames,
                                            domain_index,
                                            next,
                                            evidence,
                                        )? {
                                            return Ok(Some(evidence));
                                        }
                                        self.restore_simp_trial(before);
                                    }
                                    Ok(None) => self.restore_simp_trial(before),
                                    Err(problem) => return Err(problem),
                                }
                            }
                        }
                        if domain_nested_admits {
                            pending.push(Scan {
                                root: binder_type.clone(),
                                term: binder_type.clone(),
                                parent: Some(domain_index),
                                known_prop: false,
                            });
                        }
                    }
                }
                continue;
            }
            // Dependent lets only admit definitional simplification at the pin.
            // Domains and arbitrary type-level Pi congruence are not rewrite targets.
            if matches!(scan.term.node(), ExprNode::LetE { .. }) {
                continue;
            }
            // Propositional existentials `∃ h : p, q h` simplify their Prop domain `p`
            // via `exists_prop_congr_dom` (`Init/SimpLemmas.lean:126-128`), mirroring
            // dependent `ForallE` domain simplification above.
            if let Some((exists_domain, _)) = quantifiers::exists_prop_app(&scan.term)
                && self.has_canonical_exists_prop_congr_dom()
            {
                let exists_domain = exists_domain.clone();
                self.txn.lctx = match scan.parent {
                    Some(index) => frames[index].inner.clone(),
                    None => outer.clone(),
                };
                if self.simp_known_proposition(&exists_domain)? {
                    let enclosing = self.txn.lctx.clone();
                    let parent_scope = match scan.parent {
                        Some(index) => frame_scopes[index],
                        None => Some(0),
                    };
                    let domain_index_map = match key {
                        Some(_) => self.simp_visited_target_index(&exists_domain)?,
                        None => None,
                    };
                    let domain_admits = match (key, domain_index_map.as_ref()) {
                        (Some(key), Some(index)) => index.admits(key),
                        _ => true,
                    };
                    if domain_admits {
                        let domain_top_admits = match (key, domain_index_map.as_ref()) {
                            (Some(key), Some(index)) => index.admits_closed(key),
                            _ => true,
                        };
                        let domain_nested_admits = match (key, domain_index_map.as_ref()) {
                            (Some(key), Some(index)) => index.admits_in_binder(key),
                            _ => true,
                        };
                        let domain_index = frames.len();
                        frames.push(BinderFrame {
                            parent: scan.parent,
                            root: scan.root.clone(),
                            binder: scan.term.clone(),
                            local: None,
                            outer: enclosing.clone(),
                            inner: enclosing,
                        });
                        frame_scopes.push(parent_scope);
                        if domain_top_admits {
                            self.txn.lctx = frames[domain_index].outer.clone();
                            if !self.simp_open_body_cannot_match(&exists_domain, true, rule, key)? {
                                let (dom_cache, dom_scope) = match parent_scope {
                                    Some(scope) => (no_match.as_deref_mut(), scope),
                                    None => (None, 0),
                                };
                                let before = self.rewrite_trial();
                                match self.simp_open_body_rule_indexed(
                                    &exists_domain,
                                    rule,
                                    premises,
                                    key,
                                    matched_index,
                                    dom_cache,
                                    dom_scope,
                                ) {
                                    Ok(Some((next, evidence))) => {
                                        if let Some((_, evidence)) = self.simp_lift_binder_frames(
                                            &frames,
                                            domain_index,
                                            next,
                                            evidence,
                                        )? {
                                            return Ok(Some(evidence));
                                        }
                                        self.restore_simp_trial(before);
                                    }
                                    Ok(None) => self.restore_simp_trial(before),
                                    Err(problem) => return Err(problem),
                                }
                            }
                        }
                        if domain_nested_admits {
                            pending.push(Scan {
                                root: exists_domain.clone(),
                                term: exists_domain,
                                parent: Some(domain_index),
                                known_prop: false,
                            });
                        }
                    }
                }
            }
            // This search only discovers binders. Known constant/local heads
            // have none; computed heads are included by the fallback. Retain
            // the application's argument policy for every rule, so a proof's
            // internal motive is not mistaken for a term to rewrite.
            for child in self.simp_visited_children(&scan.term).into_iter().rev() {
                self.tick()?;
                pending.push(Scan {
                    root: scan.root.clone(),
                    term: child.clone(),
                    parent: scan.parent,
                    known_prop: false,
                });
            }
        }
        Ok(None)
    }

    /// Under `simp +contextual`, open non-dependent propositional implications
    /// `P → Q` inside `goal.target` and try rewriting `Q` using the antecedent
    /// `h : P` as a local simp rule, lifting `Q = Q'` via `forall_congr`.
    pub(super) fn simp_contextual_arrow_step(
        &mut self,
        goal: &ProofGoal,
        rules: &[SimpRule<'_>],
    ) -> Result<Option<(ProofGoal, Expr)>, NatDefinitionElabError> {
        let target = self.instantiate(&goal.target)?;
        let outer = goal.lctx.clone();
        let mut frames = Vec::<BinderFrame>::new();
        let mut antecedents = Vec::<Vec<FVarId>>::new();
        let mut pending = vec![Scan {
            root: target.clone(),
            term: target.clone(),
            parent: None,
            known_prop: true,
        }];
        let mut visited = HashSet::new();
        let mut retained = Vec::new();
        while let Some(scan) = pending.pop() {
            self.tick()?;
            if !visited.insert((scan.parent, scan.term.allocation_identity())) {
                continue;
            }
            retained.push(scan.term.clone());
            if scan.term.has_loose_bvars() {
                continue;
            }
            if let ExprNode::ForallE {
                binder_type,
                body,
                binder_info,
                ..
            } = scan.term.node()
            {
                self.txn.lctx = match scan.parent {
                    Some(index) => frames[index].inner.clone(),
                    None => outer.clone(),
                };
                if !scan.known_prop && !self.simp_known_proposition(&scan.term)? {
                    continue;
                }
                let is_prop_antecedent =
                    !body.has_loose_bvars() && self.simp_known_proposition(binder_type)?;
                let enclosing = self.txn.lctx.clone();
                let mut local = self.equality_local(binder_type.clone())?;
                local.binder_info = *binder_info;
                let opened = self.substitute(body, &Expr::fvar(local.id.clone()))?;
                eliminate::add_local(&mut self.txn.lctx, &local);
                let mut local_antecedents = match scan.parent {
                    Some(index) => antecedents[index].clone(),
                    None => Vec::new(),
                };
                if is_prop_antecedent {
                    local_antecedents.push(local.id.clone());
                }
                let index = frames.len();
                frames.push(BinderFrame {
                    parent: scan.parent,
                    root: scan.root.clone(),
                    binder: scan.term.clone(),
                    local: Some(local.clone()),
                    outer: enclosing,
                    inner: self.txn.lctx.clone(),
                });
                antecedents.push(local_antecedents.clone());
                if !local_antecedents.is_empty() {
                    let mut contextual_premises: Vec<SimpRule<'_>> = local_antecedents
                        .iter()
                        .map(|id| SimpRule::Local(id.clone()))
                        .collect();
                    contextual_premises.extend(rules.iter().cloned());
                    let mut candidate_rules: Vec<SimpRule<'_>> = local_antecedents
                        .iter()
                        .rev()
                        .map(|id| SimpRule::Local(id.clone()))
                        .collect();
                    let opened_index = self.simp_visited_target_index(&opened)?;
                    for rule in rules {
                        if !rule.post()
                            || matches!(
                                rule,
                                SimpRule::SetBoundary(_)
                                    | SimpRule::Discharger(_)
                                    | SimpRule::LocalAssumption
                                    | SimpRule::AutoUnfold(_)
                                    | SimpRule::Simprocs(_)
                                    | SimpRule::Conditional { .. }
                                    | SimpRule::Arith
                                    | SimpRule::Ac
                                    | SimpRule::Decide
                            )
                        {
                            continue;
                        }
                        if self.simp_rule_admitted(
                            rule,
                            opened_index.as_ref(),
                            SimpKeySide::Rewrite,
                        ) && !self.simp_definition_absent(rule, opened_index.as_ref())
                        {
                            candidate_rules.push(rule.clone());
                        }
                    }
                    for rule in &candidate_rules {
                        if rule.is_cleared_local() {
                            continue;
                        }
                        let key = self.simp_rule_node_key(rule)?;
                        if self.simp_open_body_cannot_match(&opened, true, rule, key.as_ref())? {
                            continue;
                        }
                        let before = self.rewrite_trial();
                        match self.simp_open_body_rule(
                            &opened,
                            rule,
                            &contextual_premises,
                            key.as_ref(),
                        ) {
                            Ok(Some((next, evidence))) => {
                                let Some((_, evidence)) =
                                    self.simp_lift_binder_frames(&frames, index, next, evidence)?
                                else {
                                    self.restore_simp_trial(before);
                                    continue;
                                };
                                self.txn.lctx = outer.clone();
                                return match self
                                    .rewrite_transport(goal, evidence, &target, false, false)
                                {
                                    Ok(step) => Ok(Some(step)),
                                    Err(NatDefinitionElabError::Inference(
                                        SourceInferenceError::Tactic(TacticError::RewriteNoMatch),
                                    )) => {
                                        self.restore_simp_trial(before);
                                        self.txn.lctx = outer.clone();
                                        return Ok(None);
                                    }
                                    Err(err) => Err(err),
                                };
                            }
                            Ok(None) => self.restore_simp_trial(before),
                            Err(err) => return Err(err),
                        }
                    }
                }
                pending.push(Scan {
                    root: opened.clone(),
                    term: opened,
                    parent: Some(index),
                    known_prop: true,
                });
                continue;
            }
            for child in self.simp_visited_children(&scan.term).into_iter().rev() {
                self.tick()?;
                pending.push(Scan {
                    root: scan.root.clone(),
                    term: child.clone(),
                    parent: scan.parent,
                    known_prop: false,
                });
            }
        }
        self.txn.lctx = outer;
        Ok(None)
    }

    pub(super) fn simp_binder_rule(
        &mut self,
        target: &Expr,
        rule: &SimpRule<'_>,
        premises: &[SimpRule<'_>],
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        self.simp_binder_rule_with_key(target, rule, premises, None)
    }

    fn simp_binder_rule_with_key(
        &mut self,
        target: &Expr,
        rule: &SimpRule<'_>,
        premises: &[SimpRule<'_>],
        precomputed_key: Option<Option<&SimpKey>>,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        self.simp_binder_rule_indexed(target, rule, premises, precomputed_key, None, None)
    }

    fn simp_binder_rule_indexed(
        &mut self,
        target: &Expr,
        rule: &SimpRule<'_>,
        premises: &[SimpRule<'_>],
        precomputed_key: Option<Option<&SimpKey>>,
        post_index: Option<&PostRuleIndex>,
        no_match: Option<&mut SimpNoMatchCache>,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        let before = self.rewrite_trial();
        let result = self.simp_binder_walk(
            target,
            rule,
            premises,
            precomputed_key,
            post_index,
            no_match,
        );
        if !matches!(result, Ok(Some(_))) {
            self.restore_simp_trial(before);
        }
        result
    }

    /// Descend beneath binders (`∀`, `fun`, non-dependent `let`) to apply
    /// registered `@[congr]` theorems and built-in `decide` subsingleton
    /// congruence, lifting the resulting equality back to `target`.
    pub(super) fn simp_congr_theorem_binder(
        &mut self,
        target: &Expr,
        strategy: &congr::CongrArgStrategy<'_, '_>,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        let mut frames = Vec::<BinderFrame>::new();
        let outer = self.txn.lctx.clone();
        let mut pending = vec![Scan {
            root: target.clone(),
            term: target.clone(),
            parent: None,
            known_prop: false,
        }];
        let mut visited = HashSet::new();
        let mut retained = Vec::new();
        while let Some(scan) = pending.pop() {
            self.tick()?;
            if !visited.insert((scan.parent, scan.term.allocation_identity())) {
                continue;
            }
            retained.push(scan.term.clone());
            if scan.term.has_loose_bvars() {
                continue;
            }
            let binding = match scan.term.node() {
                ExprNode::Lam {
                    binder_type,
                    body,
                    binder_info,
                    ..
                }
                | ExprNode::ForallE {
                    binder_type,
                    body,
                    binder_info,
                    ..
                } => Some((binder_type, body, *binder_info, None)),
                ExprNode::LetE {
                    type_,
                    value,
                    body,
                    non_dep: true,
                    ..
                } => Some((type_, body, BinderInfo::Default, Some(value))),
                _ => None,
            };
            if let Some((binder_type, body, binder_info, value)) = binding {
                self.txn.lctx = match scan.parent {
                    Some(index) => frames[index].inner.clone(),
                    None => outer.clone(),
                };
                let is_forall = matches!(scan.term.node(), ExprNode::ForallE { .. });
                if is_forall && !scan.known_prop && !self.simp_known_proposition(&scan.term)? {
                    continue;
                }
                let enclosing = self.txn.lctx.clone();
                let mut local = self.equality_local(binder_type.clone())?;
                local.binder_info = binder_info;
                local.value = value.cloned();
                let opened = self.substitute(body, &Expr::fvar(local.id.clone()))?;
                eliminate::add_local(&mut self.txn.lctx, &local);
                let frame_index = frames.len();
                frames.push(BinderFrame {
                    parent: scan.parent,
                    root: scan.root.clone(),
                    binder: scan.term.clone(),
                    local: Some(local),
                    outer: enclosing.clone(),
                    inner: self.txn.lctx.clone(),
                });
                let before = self.rewrite_trial();
                if let Some((evidence, occurrence)) =
                    self.simp_congr_theorem_expr(&opened, strategy, None)?
                {
                    match self.simp_occurrence_equality(&opened, &occurrence, evidence, false) {
                        Ok((next, evidence)) => {
                            if let Some((_, evidence)) =
                                self.simp_lift_binder_frames(&frames, frame_index, next, evidence)?
                            {
                                self.txn.lctx = outer;
                                return Ok(Some(evidence));
                            }
                            self.restore_simp_trial(before);
                        }
                        Err(e) if is_simp_template_nonmatch(&e) => {
                            self.restore_simp_trial(before);
                        }
                        Err(e) => {
                            self.restore_simp_trial(before);
                            self.txn.lctx = outer;
                            return Err(e);
                        }
                    }
                } else {
                    self.restore_simp_trial(before);
                }
                pending.push(Scan {
                    root: opened.clone(),
                    term: opened,
                    parent: Some(frame_index),
                    known_prop: is_forall,
                });
                let simplify_domain = is_forall
                    && (!body.has_loose_bvars()
                        || ({
                            self.txn.lctx = enclosing.clone();
                            self.simp_known_proposition(binder_type)?
                                && self.has_canonical_forall_prop_congr_dom()
                        }));
                if simplify_domain {
                    let domain_index = frames.len();
                    frames.push(BinderFrame {
                        parent: scan.parent,
                        root: scan.root.clone(),
                        binder: scan.term.clone(),
                        local: None,
                        outer: enclosing.clone(),
                        inner: enclosing,
                    });
                    if body.has_loose_bvars() {
                        self.txn.lctx = frames[domain_index].outer.clone();
                        let before = self.rewrite_trial();
                        if let Some((evidence, occurrence)) =
                            self.simp_congr_theorem_expr(binder_type, strategy, None)?
                        {
                            match self.simp_occurrence_equality(
                                binder_type,
                                &occurrence,
                                evidence,
                                false,
                            ) {
                                Ok((next, evidence)) => {
                                    if let Some((_, evidence)) = self.simp_lift_binder_frames(
                                        &frames,
                                        domain_index,
                                        next,
                                        evidence,
                                    )? {
                                        self.txn.lctx = outer;
                                        return Ok(Some(evidence));
                                    }
                                    self.restore_simp_trial(before);
                                }
                                Err(e) if is_simp_template_nonmatch(&e) => {
                                    self.restore_simp_trial(before);
                                }
                                Err(e) => {
                                    self.restore_simp_trial(before);
                                    self.txn.lctx = outer;
                                    return Err(e);
                                }
                            }
                        } else {
                            self.restore_simp_trial(before);
                        }
                    }
                    pending.push(Scan {
                        root: binder_type.clone(),
                        term: binder_type.clone(),
                        parent: Some(domain_index),
                        known_prop: false,
                    });
                }
                continue;
            }
            if matches!(scan.term.node(), ExprNode::LetE { .. }) {
                continue;
            }
            for child in self.simp_visited_children(&scan.term).into_iter().rev() {
                self.tick()?;
                pending.push(Scan {
                    root: scan.root.clone(),
                    term: child.clone(),
                    parent: scan.parent,
                    known_prop: false,
                });
            }
        }
        self.txn.lctx = outer;
        Ok(None)
    }

    fn simp_try_open_congr(
        &mut self,
        opened: &Expr,
        rules: &[SimpRule<'_>],
        post_index: Option<&PostRuleIndex>,
    ) -> Result<Option<(Expr, Typed)>, NatDefinitionElabError> {
        if !self.has_open_congr_candidate(opened)? {
            return Ok(None);
        }
        let before = self.rewrite_trial();
        let Some((evidence, occurrence)) =
            self.simp_congr_theorem_open_expr(opened, rules, post_index)?
        else {
            self.restore_simp_trial(before);
            return Ok(None);
        };
        match self.simp_occurrence_equality(opened, &occurrence, evidence, false) {
            Ok((next, evidence)) => Ok(Some((next, evidence))),
            Err(e) if is_simp_template_nonmatch(&e) => {
                self.restore_simp_trial(before);
                Ok(None)
            }
            Err(e) => {
                self.restore_simp_trial(before);
                Err(e)
            }
        }
    }

    /// True post-order binder descent for a single closed binder node (`Lam`,
    /// dependent `ForallE`, or non-dep `LetE` whose body references the binder).
    /// Mirrors Lean 4's `simpLambda`/`simpForall` so subterms inside `∃ b c, ...`
    /// simplify before post-rules fire on enclosing `Exists`/`Iff`/`And`/`Or`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn simp_post_node_first_single_binder(
        &mut self,
        term: &Expr,
        rules: &[SimpRule<'_>],
        premise_rules: &[SimpRule<'_>],
        post_index: &PostRuleIndex,
        permute: bool,
        mut no_match: Option<&mut SimpNoMatchCache>,
        scope_id: usize,
        fixed_point_nodes: Option<&HashSet<Expr>>,
    ) -> Result<NodeFirstExpr, NatDefinitionElabError> {
        let (binder_type, body, binder_info, value, is_forall) = match term.node() {
            ExprNode::Lam {
                binder_type,
                body,
                binder_info,
                ..
            } if body.has_loose_bvars() => {
                if self
                    .txn
                    .env
                    .find(&Name::from_components(["funext"]))
                    .is_none()
                {
                    return Ok(NodeFirstExpr::NoClosedMatch);
                }
                (binder_type, body, *binder_info, None, false)
            }
            ExprNode::ForallE {
                binder_type,
                body,
                binder_info,
                ..
            } if body.has_loose_bvars() => (binder_type, body, *binder_info, None, true),
            ExprNode::LetE {
                type_,
                value,
                body,
                non_dep: true,
                ..
            } if body.has_loose_bvars() => (type_, body, BinderInfo::Default, Some(value), false),
            _ => return Ok(NodeFirstExpr::NoClosedMatch),
        };
        if is_forall && !self.simp_known_proposition(term)? {
            return Ok(NodeFirstExpr::NoClosedMatch);
        }
        let outer = self.txn.lctx.clone();
        let before = self.rewrite_trial();
        let (local, child_scope) = match no_match.as_deref_mut().and_then(|cache| {
            cache.open_binder(scope_id, binder_type, binder_info, value, &self.txn.lctx)
        }) {
            Some((child_scope, id)) => (
                LocalDecl {
                    id: id.clone(),
                    user_name: id.0,
                    type_: binder_type.clone(),
                    value: value.cloned(),
                    binder_info,
                    index: 0,
                },
                Some(child_scope),
            ),
            None => {
                let mut local = self.equality_local(binder_type.clone())?;
                local.binder_info = binder_info;
                local.value = value.cloned();
                (local, None)
            }
        };
        if let (Some(child_scope), Some(cache)) = (child_scope, no_match.as_deref_mut())
            && !is_forall
            && value.is_none()
            && binder_info != BinderInfo::InstImplicit
            && !self.simp_known_proposition(binder_type)?
        {
            let registry = self.instance_registry()?;
            if !self.ac_is_class(binder_type, &registry)? {
                cache.set_inheritable_parent(child_scope, scope_id);
            }
        }
        let opened = self.substitute(body, &Expr::fvar(local.id.clone()))?;
        eliminate::add_local(&mut self.txn.lctx, &local);
        let frame = BinderFrame {
            parent: None,
            root: term.clone(),
            binder: term.clone(),
            local: Some(local),
            outer: outer.clone(),
            inner: self.txn.lctx.clone(),
        };
        let (body_cache, body_scope) = match child_scope {
            Some(child_scope) => (no_match.as_deref_mut(), child_scope),
            None => (None, 0),
        };
        match self.simp_post_node_first_expr_cached(
            &opened,
            rules,
            premise_rules,
            post_index,
            permute,
            body_cache,
            body_scope,
            fixed_point_nodes,
            true,
        )? {
            NodeFirstExpr::Matched(evidence, occurrence, reverse, rule_idx) => {
                match self
                    .simp_occurrence_equality(&opened, &occurrence, evidence, reverse)
                    .and_then(|(next, evidence)| {
                        self.simp_close_binder_equality(&frame, next, evidence)
                    }) {
                    Ok(lifted) => {
                        self.txn.lctx = outer;
                        return Ok(NodeFirstExpr::Matched(
                            lifted,
                            term.clone(),
                            false,
                            rule_idx,
                        ));
                    }
                    Err(e) if is_simp_template_nonmatch(&e) => {
                        self.restore_simp_trial(before);
                        let retry = self.rewrite_trial();
                        self.txn.lctx = frame.inner.clone();
                        if let Some((next, evidence)) =
                            self.simp_try_open_congr(&opened, rules, Some(post_index))?
                        {
                            let lifted = self.simp_close_binder_equality(&frame, next, evidence)?;
                            self.txn.lctx = outer;
                            return Ok(NodeFirstExpr::Matched(lifted, term.clone(), false, None));
                        }
                        self.restore_simp_trial(retry);
                        return Ok(NodeFirstExpr::FallbackFull);
                    }
                    Err(e) => {
                        self.restore_simp_trial(before);
                        return Err(e);
                    }
                }
            }
            NodeFirstExpr::NoClosedMatch => {
                self.restore_simp_trial(before);
                let opened_is_handled_lam =
                    matches!(
                        opened.node(),
                        ExprNode::Lam { body, .. } if body.has_loose_bvars()
                    ) && self.txn.env.contains(&Name::from_components(["funext"]));
                if !opened_is_handled_lam && self.has_open_congr_candidate(&opened)? {
                    let retry = self.rewrite_trial();
                    self.txn.lctx = frame.inner.clone();
                    if let Some((next, evidence)) =
                        self.simp_try_open_congr(&opened, rules, Some(post_index))?
                    {
                        let lifted = self.simp_close_binder_equality(&frame, next, evidence)?;
                        self.txn.lctx = outer;
                        return Ok(NodeFirstExpr::Matched(lifted, term.clone(), false, None));
                    }
                    self.restore_simp_trial(retry);
                }
            }
            NodeFirstExpr::FallbackFull => {
                self.restore_simp_trial(before);
                return Ok(NodeFirstExpr::FallbackFull);
            }
        }
        if is_forall
            && self.simp_known_proposition(binder_type)?
            && self.has_canonical_forall_prop_congr_dom()
        {
            let before = self.rewrite_trial();
            let frame = BinderFrame {
                parent: None,
                root: term.clone(),
                binder: term.clone(),
                local: None,
                outer: outer.clone(),
                inner: outer.clone(),
            };
            match self.simp_post_node_first_expr_cached(
                binder_type,
                rules,
                premise_rules,
                post_index,
                permute,
                no_match,
                scope_id,
                fixed_point_nodes,
                true,
            )? {
                NodeFirstExpr::Matched(evidence, occurrence, reverse, rule_idx) => {
                    match self
                        .simp_occurrence_equality(binder_type, &occurrence, evidence, reverse)
                        .and_then(|(next, evidence)| {
                            self.simp_close_binder_equality(&frame, next, evidence)
                        }) {
                        Ok(lifted) => {
                            self.txn.lctx = outer;
                            return Ok(NodeFirstExpr::Matched(
                                lifted,
                                term.clone(),
                                false,
                                rule_idx,
                            ));
                        }
                        Err(e) if is_simp_template_nonmatch(&e) => {
                            self.restore_simp_trial(before);
                            let retry = self.rewrite_trial();
                            self.txn.lctx = outer.clone();
                            if let Some((next, evidence)) =
                                self.simp_try_open_congr(binder_type, rules, Some(post_index))?
                            {
                                let lifted =
                                    self.simp_close_binder_equality(&frame, next, evidence)?;
                                self.txn.lctx = outer;
                                return Ok(NodeFirstExpr::Matched(
                                    lifted,
                                    term.clone(),
                                    false,
                                    None,
                                ));
                            }
                            self.restore_simp_trial(retry);
                            return Ok(NodeFirstExpr::FallbackFull);
                        }
                        Err(e) => {
                            self.restore_simp_trial(before);
                            return Err(e);
                        }
                    }
                }
                NodeFirstExpr::NoClosedMatch => {
                    self.restore_simp_trial(before);
                    if self.has_open_congr_candidate(binder_type)? {
                        let retry = self.rewrite_trial();
                        self.txn.lctx = outer.clone();
                        if let Some((next, evidence)) =
                            self.simp_try_open_congr(binder_type, rules, Some(post_index))?
                        {
                            let lifted = self.simp_close_binder_equality(&frame, next, evidence)?;
                            self.txn.lctx = outer;
                            return Ok(NodeFirstExpr::Matched(lifted, term.clone(), false, None));
                        }
                        self.restore_simp_trial(retry);
                    }
                }
                NodeFirstExpr::FallbackFull => {
                    self.restore_simp_trial(before);
                    return Ok(NodeFirstExpr::FallbackFull);
                }
            }
        }
        Ok(NodeFirstExpr::NoClosedMatch)
    }

    /// Simplify the proposition domain `P` of `@Exists P (fun h : P => Q h)` in
    /// post-order using the caller's `no_match` cache and `scope_id`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn simp_post_node_first_exists_prop_domain(
        &mut self,
        term: &Expr,
        rules: &[SimpRule<'_>],
        premise_rules: &[SimpRule<'_>],
        post_index: &PostRuleIndex,
        permute: bool,
        no_match: Option<&mut SimpNoMatchCache>,
        scope_id: usize,
        fixed_point_nodes: Option<&HashSet<Expr>>,
    ) -> Result<NodeFirstExpr, NatDefinitionElabError> {
        let Some((exists_domain, _)) = quantifiers::exists_prop_app(term) else {
            return Ok(NodeFirstExpr::NoClosedMatch);
        };
        if !self.has_canonical_exists_prop_congr_dom()
            || !self.simp_known_proposition(exists_domain)?
        {
            return Ok(NodeFirstExpr::NoClosedMatch);
        }
        let exists_domain = exists_domain.clone();
        let outer = self.txn.lctx.clone();
        let before = self.rewrite_trial();
        let frame = BinderFrame {
            parent: None,
            root: term.clone(),
            binder: term.clone(),
            local: None,
            outer: outer.clone(),
            inner: outer.clone(),
        };
        match self.simp_post_node_first_expr_cached(
            &exists_domain,
            rules,
            premise_rules,
            post_index,
            permute,
            no_match,
            scope_id,
            fixed_point_nodes,
            true,
        )? {
            NodeFirstExpr::Matched(evidence, occurrence, reverse, rule_idx) => {
                match self
                    .simp_occurrence_equality(&exists_domain, &occurrence, evidence, reverse)
                    .and_then(|(next, evidence)| {
                        self.simp_close_binder_equality(&frame, next, evidence)
                    }) {
                    Ok(lifted) => {
                        self.txn.lctx = outer;
                        Ok(NodeFirstExpr::Matched(
                            lifted,
                            term.clone(),
                            false,
                            rule_idx,
                        ))
                    }
                    Err(e) if is_simp_template_nonmatch(&e) => {
                        self.restore_simp_trial(before);
                        let retry = self.rewrite_trial();
                        self.txn.lctx = outer.clone();
                        if let Some((next, evidence)) =
                            self.simp_try_open_congr(&exists_domain, rules, Some(post_index))?
                        {
                            let lifted = self.simp_close_binder_equality(&frame, next, evidence)?;
                            self.txn.lctx = outer;
                            return Ok(NodeFirstExpr::Matched(lifted, term.clone(), false, None));
                        }
                        self.restore_simp_trial(retry);
                        Ok(NodeFirstExpr::FallbackFull)
                    }
                    Err(e) => {
                        self.restore_simp_trial(before);
                        Err(e)
                    }
                }
            }
            NodeFirstExpr::NoClosedMatch => {
                self.restore_simp_trial(before);
                if self.has_open_congr_candidate(&exists_domain)? {
                    let retry = self.rewrite_trial();
                    self.txn.lctx = outer.clone();
                    if let Some((next, evidence)) =
                        self.simp_try_open_congr(&exists_domain, rules, Some(post_index))?
                    {
                        let lifted = self.simp_close_binder_equality(&frame, next, evidence)?;
                        self.txn.lctx = outer;
                        return Ok(NodeFirstExpr::Matched(lifted, term.clone(), false, None));
                    }
                    self.restore_simp_trial(retry);
                }
                Ok(NodeFirstExpr::NoClosedMatch)
            }
            NodeFirstExpr::FallbackFull => {
                self.restore_simp_trial(before);
                Ok(NodeFirstExpr::FallbackFull)
            }
        }
    }

    /// Node-first post-order dispatch beneath binders: opens each visited
    /// binder (`Lam`, `ForallE`, non-dep `LetE`) at most once and runs
    /// `simp_post_node_first_expr` on the opened body (and dependent Prop
    /// `ForallE` domain), lifting the first rewrite back to `target`.
    /// Close and lift a binder rewrite back through `frames` to the outer `target`.
    /// Returns `Ok(None)` when an enclosing dependent application (such as `@decide p inst`
    /// or `ite`/`dite`) refuses direct occurrence abstraction so the caller can hand off to
    /// congruence-theorem rewriting instead of failing with `RewriteNoMatch`.
    fn simp_lift_binder_frames(
        &mut self,
        frames: &[BinderFrame],
        start: usize,
        mut next: Expr,
        mut evidence: Typed,
    ) -> Result<Option<(Expr, Typed)>, NatDefinitionElabError> {
        let mut current = Some(start);
        while let Some(at) = current {
            self.tick()?;
            let frame = &frames[at];
            let lifted = self.simp_close_binder_equality(frame, next, evidence)?;
            match self.simp_occurrence_equality(&frame.root, &frame.binder, lifted, false) {
                Ok((lifted_next, lifted_ev)) => {
                    next = lifted_next;
                    evidence = lifted_ev;
                }
                Err(e) if is_simp_template_nonmatch(&e) => return Ok(None),
                Err(e) => return Err(e),
            }
            current = frame.parent;
        }
        Ok(Some((next, evidence)))
    }

    pub(super) fn simp_post_node_first_binder(
        &mut self,
        target: &Expr,
        rules: &[SimpRule<'_>],
        premise_rules: &[SimpRule<'_>],
        post_index: &PostRuleIndex,
        permute: bool,
    ) -> Result<NodeFirstExpr, NatDefinitionElabError> {
        let mut frames = Vec::<BinderFrame>::new();
        let outer = self.txn.lctx.clone();
        let mut pending = vec![Scan {
            root: target.clone(),
            term: target.clone(),
            parent: None,
            known_prop: false,
        }];
        let mut visited = HashSet::new();
        let mut retained = Vec::new();
        while let Some(scan) = pending.pop() {
            self.tick()?;
            if !visited.insert((scan.parent, scan.term.allocation_identity())) {
                continue;
            }
            retained.push(scan.term.clone());
            if scan.term.has_loose_bvars() {
                continue;
            }
            let binding = match scan.term.node() {
                ExprNode::Lam {
                    binder_type,
                    body,
                    binder_info,
                    ..
                }
                | ExprNode::ForallE {
                    binder_type,
                    body,
                    binder_info,
                    ..
                } => Some((binder_type, body, *binder_info, None)),
                ExprNode::LetE {
                    type_,
                    value,
                    body,
                    non_dep: true,
                    ..
                } => Some((type_, body, BinderInfo::Default, Some(value))),
                _ => None,
            };
            if let Some((binder_type, body, binder_info, value)) = binding {
                self.txn.lctx = match scan.parent {
                    Some(index) => frames[index].inner.clone(),
                    None => outer.clone(),
                };
                let is_forall = matches!(scan.term.node(), ExprNode::ForallE { .. });
                if is_forall && !scan.known_prop && !self.simp_known_proposition(&scan.term)? {
                    continue;
                }
                let enclosing = self.txn.lctx.clone();
                let mut local = self.equality_local(binder_type.clone())?;
                local.binder_info = binder_info;
                local.value = value.cloned();
                let opened = self.substitute(body, &Expr::fvar(local.id.clone()))?;
                eliminate::add_local(&mut self.txn.lctx, &local);
                let frame_index = frames.len();
                frames.push(BinderFrame {
                    parent: scan.parent,
                    root: scan.root.clone(),
                    binder: scan.term.clone(),
                    local: Some(local),
                    outer: enclosing.clone(),
                    inner: self.txn.lctx.clone(),
                });
                let before = self.rewrite_trial();
                match self.simp_post_node_first_expr(
                    &opened,
                    rules,
                    premise_rules,
                    post_index,
                    permute,
                )? {
                    NodeFirstExpr::Matched(evidence, occurrence, reverse, rule_idx) => {
                        let (lifted_body, rollback) = match self.simp_occurrence_equality(
                            &opened,
                            &occurrence,
                            evidence,
                            reverse,
                        ) {
                            Ok(pair) => (Some((pair, rule_idx)), before),
                            Err(e) if is_simp_template_nonmatch(&e) => {
                                self.restore_simp_trial(before);
                                let retry = self.rewrite_trial();
                                self.txn.lctx = frames[frame_index].inner.clone();
                                let pair = self
                                    .simp_try_open_congr(&opened, rules, Some(post_index))?
                                    .map(|pair| (pair, None));
                                (pair, retry)
                            }
                            Err(e) => return Err(e),
                        };
                        let Some(((next, evidence), rule_idx)) = lifted_body else {
                            self.txn.lctx = outer;
                            return Ok(NodeFirstExpr::FallbackFull);
                        };
                        if let Some((_, evidence)) =
                            self.simp_lift_binder_frames(&frames, frame_index, next, evidence)?
                        {
                            self.txn.lctx = outer;
                            return Ok(NodeFirstExpr::Matched(
                                evidence,
                                target.clone(),
                                false,
                                rule_idx,
                            ));
                        }
                        self.restore_simp_trial(rollback);
                        continue;
                    }
                    NodeFirstExpr::NoClosedMatch => {
                        self.restore_simp_trial(before);
                        if self.has_open_congr_candidate(&opened)? {
                            let retry = self.rewrite_trial();
                            self.txn.lctx = frames[frame_index].inner.clone();
                            if let Some((next, evidence)) =
                                self.simp_try_open_congr(&opened, rules, Some(post_index))?
                            {
                                if let Some((_, evidence)) = self.simp_lift_binder_frames(
                                    &frames,
                                    frame_index,
                                    next,
                                    evidence,
                                )? {
                                    self.txn.lctx = outer;
                                    return Ok(NodeFirstExpr::Matched(
                                        evidence,
                                        target.clone(),
                                        false,
                                        None,
                                    ));
                                }
                                self.restore_simp_trial(retry);
                                continue;
                            }
                            self.restore_simp_trial(retry);
                        }
                        pending.push(Scan {
                            root: opened.clone(),
                            term: opened,
                            parent: Some(frame_index),
                            known_prop: is_forall,
                        });
                    }
                    NodeFirstExpr::FallbackFull => {
                        self.restore_simp_trial(before);
                        self.txn.lctx = outer;
                        return Ok(NodeFirstExpr::FallbackFull);
                    }
                }
                let simplify_domain = is_forall
                    && (!body.has_loose_bvars()
                        || ({
                            self.txn.lctx = enclosing.clone();
                            self.simp_known_proposition(binder_type)?
                                && self.has_canonical_forall_prop_congr_dom()
                        }));
                if simplify_domain {
                    let domain_index = frames.len();
                    frames.push(BinderFrame {
                        parent: scan.parent,
                        root: scan.root.clone(),
                        binder: scan.term.clone(),
                        local: None,
                        outer: enclosing.clone(),
                        inner: enclosing,
                    });
                    if body.has_loose_bvars() {
                        self.txn.lctx = frames[domain_index].outer.clone();
                        let before = self.rewrite_trial();
                        match self.simp_post_node_first_expr(
                            binder_type,
                            rules,
                            premise_rules,
                            post_index,
                            permute,
                        )? {
                            NodeFirstExpr::Matched(evidence, occurrence, reverse, rule_idx) => {
                                let (lifted_dom, rollback) = match self.simp_occurrence_equality(
                                    binder_type,
                                    &occurrence,
                                    evidence,
                                    reverse,
                                ) {
                                    Ok(pair) => (Some((pair, rule_idx)), before),
                                    Err(e) if is_simp_template_nonmatch(&e) => {
                                        self.restore_simp_trial(before);
                                        let retry = self.rewrite_trial();
                                        self.txn.lctx = frames[domain_index].outer.clone();
                                        let pair = self
                                            .simp_try_open_congr(
                                                binder_type,
                                                rules,
                                                Some(post_index),
                                            )?
                                            .map(|pair| (pair, None));
                                        (pair, retry)
                                    }
                                    Err(e) => return Err(e),
                                };
                                let Some(((next, evidence), rule_idx)) = lifted_dom else {
                                    self.txn.lctx = outer;
                                    return Ok(NodeFirstExpr::FallbackFull);
                                };
                                if let Some((_, evidence)) = self.simp_lift_binder_frames(
                                    &frames,
                                    domain_index,
                                    next,
                                    evidence,
                                )? {
                                    self.txn.lctx = outer;
                                    return Ok(NodeFirstExpr::Matched(
                                        evidence,
                                        target.clone(),
                                        false,
                                        rule_idx,
                                    ));
                                }
                                self.restore_simp_trial(rollback);
                                continue;
                            }
                            NodeFirstExpr::NoClosedMatch => {
                                self.restore_simp_trial(before);
                            }
                            NodeFirstExpr::FallbackFull => {
                                self.restore_simp_trial(before);
                                self.txn.lctx = outer;
                                return Ok(NodeFirstExpr::FallbackFull);
                            }
                        }
                    }
                    pending.push(Scan {
                        root: binder_type.clone(),
                        term: binder_type.clone(),
                        parent: Some(domain_index),
                        known_prop: false,
                    });
                }
                continue;
            }
            if matches!(scan.term.node(), ExprNode::LetE { .. }) {
                continue;
            }
            if let Some((exists_domain, _)) = quantifiers::exists_prop_app(&scan.term)
                && self.has_canonical_exists_prop_congr_dom()
            {
                let exists_domain = exists_domain.clone();
                self.txn.lctx = match scan.parent {
                    Some(index) => frames[index].inner.clone(),
                    None => outer.clone(),
                };
                if self.simp_known_proposition(&exists_domain)? {
                    let enclosing = self.txn.lctx.clone();
                    let domain_index = frames.len();
                    frames.push(BinderFrame {
                        parent: scan.parent,
                        root: scan.root.clone(),
                        binder: scan.term.clone(),
                        local: None,
                        outer: enclosing.clone(),
                        inner: enclosing,
                    });
                    self.txn.lctx = frames[domain_index].outer.clone();
                    let before = self.rewrite_trial();
                    match self.simp_post_node_first_expr(
                        &exists_domain,
                        rules,
                        premise_rules,
                        post_index,
                        permute,
                    )? {
                        NodeFirstExpr::Matched(evidence, occurrence, reverse, rule_idx) => {
                            let lifted_dom = match self.simp_occurrence_equality(
                                &exists_domain,
                                &occurrence,
                                evidence,
                                reverse,
                            ) {
                                Ok(pair) => Some(pair),
                                Err(e) if is_simp_template_nonmatch(&e) => None,
                                Err(e) => return Err(e),
                            };
                            if let Some((next, evidence)) = lifted_dom
                                && let Some((_, evidence)) = self.simp_lift_binder_frames(
                                    &frames,
                                    domain_index,
                                    next,
                                    evidence,
                                )?
                            {
                                self.txn.lctx = outer;
                                return Ok(NodeFirstExpr::Matched(
                                    evidence,
                                    target.clone(),
                                    false,
                                    rule_idx,
                                ));
                            }
                            self.restore_simp_trial(before);
                            continue;
                        }
                        NodeFirstExpr::NoClosedMatch => {
                            self.restore_simp_trial(before);
                        }
                        NodeFirstExpr::FallbackFull => {
                            self.restore_simp_trial(before);
                            self.txn.lctx = outer;
                            return Ok(NodeFirstExpr::FallbackFull);
                        }
                    }
                    pending.push(Scan {
                        root: exists_domain.clone(),
                        term: exists_domain,
                        parent: Some(domain_index),
                        known_prop: false,
                    });
                }
            }
            for child in self.simp_visited_children(&scan.term).into_iter().rev() {
                self.tick()?;
                pending.push(Scan {
                    root: scan.root.clone(),
                    term: child.clone(),
                    parent: scan.parent,
                    known_prop: false,
                });
            }
        }
        self.txn.lctx = outer;
        Ok(NodeFirstExpr::NoClosedMatch)
    }
}

/// Whether `env` declares the canonical `Init.Prelude.funext`:
/// `∀ {α : Sort u} {β : α → Sort v} {f g : (x : α) → β x} (h : ∀ x, Eq (f x) (g x)), Eq f g`.
/// Returns `Some(true)` if `level_params` is `[u, v]`, `Some(false)` if `[v, u]`.
fn canonical_funext_level_order(env: &Environment) -> Option<bool> {
    let info = env.find(&Name::from_components(["funext"]))?;
    if matches!(info, ConstantInfo::Axiom(a) if a.is_unsafe)
        || matches!(info, ConstantInfo::Defn(d) if d.safety != fln_env::constants::DefinitionSafety::Safe)
    {
        return None;
    }
    let val = info.constant_val();
    let [p0, p1] = val.level_params.as_slice() else {
        return None;
    };
    let is_bvar =
        |e: &Expr, expected: u32| matches!(e.node(), ExprNode::BVar { idx } if *idx == expected);
    let is_app_bvar = |e: &Expr, f_idx: u32, a_idx: u32| matches!(e.node(), ExprNode::App { f, a } if is_bvar(f, f_idx) && is_bvar(a, a_idx));
    let ExprNode::ForallE {
        binder_type: alpha_ty,
        body: b1,
        ..
    } = val.type_.node()
    else {
        return None;
    };
    let ExprNode::Sort { level: u_level } = alpha_ty.node() else {
        return None;
    };
    let LevelView::Param(u_name) = u_level.view() else {
        return None;
    };
    let (u_first, v_name) = if u_name == p0 {
        (true, p1)
    } else if u_name == p1 {
        (false, p0)
    } else {
        return None;
    };
    let ExprNode::ForallE {
        binder_type: beta_ty,
        body: b2,
        ..
    } = b1.node()
    else {
        return None;
    };
    if !matches!(
        beta_ty.node(),
        ExprNode::ForallE { binder_type, body, .. }
            if is_bvar(binder_type, 0)
                && matches!(body.node(), ExprNode::Sort { level } if matches!(level.view(), LevelView::Param(n) if n == v_name))
    ) {
        return None;
    }
    let ExprNode::ForallE {
        binder_type: f_ty,
        body: b3,
        ..
    } = b2.node()
    else {
        return None;
    };
    if !matches!(
        f_ty.node(),
        ExprNode::ForallE { binder_type, body, .. }
            if is_bvar(binder_type, 1) && is_app_bvar(body, 1, 0)
    ) {
        return None;
    }
    let ExprNode::ForallE {
        binder_type: g_ty,
        body: b4,
        ..
    } = b3.node()
    else {
        return None;
    };
    if !matches!(
        g_ty.node(),
        ExprNode::ForallE { binder_type, body, .. }
            if is_bvar(binder_type, 2) && is_app_bvar(body, 2, 0)
    ) {
        return None;
    }
    let ExprNode::ForallE {
        binder_type: h_ty,
        body: concl,
        ..
    } = b4.node()
    else {
        return None;
    };
    let ExprNode::ForallE {
        binder_type: hx_dom,
        body: hx_body,
        ..
    } = h_ty.node()
    else {
        return None;
    };
    if !is_bvar(hx_dom, 3) {
        return None;
    }
    let (h_lvl, h_dom, h_lhs, h_rhs) = equality_target(hx_body)?;
    if !matches!(h_lvl.view(), LevelView::Param(n) if n == v_name)
        || !is_app_bvar(&h_dom, 3, 0)
        || !is_app_bvar(&h_lhs, 2, 0)
        || !is_app_bvar(&h_rhs, 1, 0)
    {
        return None;
    }
    let (c_lvl, c_dom, c_lhs, c_rhs) = equality_target(concl)?;
    let expected_imax =
        Level::try_smart_imax(Level::param(u_name.clone()), Level::param(v_name.clone())).ok()?;
    if c_lvl.normalize() != expected_imax.normalize()
        || !matches!(
            c_dom.node(),
            ExprNode::ForallE { binder_type, body, .. }
                if is_bvar(binder_type, 4) && is_app_bvar(body, 4, 0)
        )
        || !is_bvar(&c_lhs, 2)
        || !is_bvar(&c_rhs, 1)
    {
        return None;
    }
    Some(u_first)
}
