//! Simplification beneath binders opens fresh locals and lifts actual evidence.
//! The traversal and its closing continuations live on the heap. No raw bound
//! variable is ever assigned to a rewrite metavariable from an outer context.
use super::*;
mod quantifiers;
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
    ) -> Result<Option<(Typed, Expr, bool, SimpPlace)>, NatDefinitionElabError> {
        if matches!(rule, SimpRule::Discharger(_)) {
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
            if let Some((evidence, occurrence, position)) =
                self.simp_conditional_evidence(target, premises, *depth, *ite, *dite)?
            {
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
            return Ok(self
                .simp_binder_rule(target, rule, premises)?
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
        let term = self.selected_simp_term(rule)?;
        let key = self.simp_rule_node_key(rule)?;
        if let Some(found) = self.instantiate_simp_rule(
            term,
            target,
            rule.reverse(),
            rule.post(),
            premises,
            key.as_ref(),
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
        if limited {
            return Ok(None);
        }
        Ok(self
            .simp_binder_rule(target, rule, premises)?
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
    fn simp_occurrence_equality(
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
        let (level, domain, left, right) =
            equality_target(&evidence.type_).ok_or_else(|| error(TacticError::ExpectedEquality))?;
        let replacement = if reverse { left.clone() } else { right.clone() };
        if reverse {
            evidence.value =
                self.symmetric_equality(&level, &domain, &left, &right, evidence.value)?;
            evidence.type_ = equality::equation(level, domain.clone(), right, left);
        }
        if self.rewrite_same(root, occurrence)? {
            return Ok((replacement, evidence));
        }
        let result_type = self
            .known_type(root)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let result_sort = self
            .known_type(&result_type)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let universe = self.sort_level(&Typed {
            value: result_type.clone(),
            type_: result_sort,
        })?;
        let marker = self.equality_local(domain.clone())?;
        let (template, matched) =
            self.rewrite_template(root, occurrence, &Expr::fvar(marker.id.clone()))?;
        if !matched {
            return Err(error(TacticError::RewriteNoMatch));
        }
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
        let next = self.rewrite_template(root, occurrence, &replacement)?.0;
        let result = self.selector_congruence(&evidence, &result_type, &universe, &selector)?;
        Ok((
            next.clone(),
            Typed {
                value: result.value,
                type_: equality::equation(universe, result_type, root.clone(), next.clone()),
            },
        ))
    }

    fn simp_open_body_rule(
        &mut self,
        body: &Expr,
        rule: &SimpRule<'_>,
        premises: &[SimpRule<'_>],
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
            let Some((evidence, occurrence, _)) =
                self.simp_conditional_evidence(body, premises, *depth, *ite, *dite)?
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
        let term = self.selected_simp_term(rule)?;
        let key = self.simp_rule_node_key(rule)?;
        let Some(found) = self.instantiate_simp_rule(
            term,
            body,
            rule.reverse(),
            rule.post(),
            premises,
            key.as_ref(),
        )?
        else {
            return Ok(None);
        };
        assert!(found.premises.is_empty(), "simp discharges its premises");
        self.simp_occurrence_equality(body, &found.occurrence, found.rule, rule.reverse())
            .map(Some)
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
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        let mut frames = Vec::<BinderFrame>::new();
        let conditional = if !rule.post() {
            Some(self.conditional_selections(premises)?)
        } else {
            None
        };
        let outer = self.txn.lctx.clone();
        let mut pending = vec![Scan {
            root: target.clone(),
            term: target.clone(),
            parent: None,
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
            if let Some(selections) = &conditional {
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
                if matches!(scan.term.node(), ExprNode::ForallE { .. })
                    && !self.simp_known_proposition(&scan.term)?
                {
                    // The pin's dependent non-Prop Pi path only performs
                    // definitional simplification, not theorem rewriting.
                    continue;
                }
                let enclosing = self.txn.lctx.clone();
                let mut local = self.equality_local(binder_type.clone())?;
                local.binder_info = binder_info;
                local.value = value.cloned();
                // Generated names cannot capture a selected source lemma.
                let opened = self.substitute(body, &Expr::fvar(local.id.clone()))?;
                eliminate::add_local(&mut self.txn.lctx, &local);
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
                let before = self.rewrite_trial();
                match self.simp_open_body_rule(&opened, rule, premises) {
                    Ok(Some((mut next, mut evidence))) => {
                        let mut current = Some(index);
                        while let Some(at) = current {
                            self.tick()?;
                            let frame = &frames[at];
                            let lifted = self.simp_close_binder_equality(frame, next, evidence)?;
                            (next, evidence) = self.simp_occurrence_equality(
                                &frame.root,
                                &frame.binder,
                                lifted,
                                false,
                            )?;
                            current = frame.parent;
                        }
                        return Ok(Some(evidence));
                    }
                    Ok(None) => self.restore_simp_trial(before),
                    Err(problem) => return Err(problem),
                }
                pending.push(Scan {
                    root: opened.clone(),
                    term: opened,
                    parent: Some(index),
                });
                // A non-dependent propositional arrow `P → Q` also simplifies
                // binders inside `P` (`simpArrow` at the pin), lifting `P = P'`
                // via `congrArg (fun X => X → Q)` without disturbing `Q`.
                if matches!(scan.term.node(), ExprNode::ForallE { .. }) && !body.has_loose_bvars() {
                    let domain_index = frames.len();
                    frames.push(BinderFrame {
                        parent: scan.parent,
                        root: scan.root.clone(),
                        binder: scan.term.clone(),
                        local: None,
                        outer: enclosing.clone(),
                        inner: enclosing,
                    });
                    pending.push(Scan {
                        root: binder_type.clone(),
                        term: binder_type.clone(),
                        parent: Some(domain_index),
                    });
                }
                continue;
            }
            // Dependent lets only admit definitional simplification at the pin.
            // Domains and arbitrary type-level Pi congruence are not rewrite targets.
            if matches!(scan.term.node(), ExprNode::LetE { .. }) {
                continue;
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
                });
            }
        }
        Ok(None)
    }

    pub(super) fn simp_binder_rule(
        &mut self,
        target: &Expr,
        rule: &SimpRule<'_>,
        premises: &[SimpRule<'_>],
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        let before = self.rewrite_trial();
        let result = self.simp_binder_walk(target, rule, premises);
        if !matches!(result, Ok(Some(_))) {
            self.restore_simp_trial(before);
        }
        result
    }
}
