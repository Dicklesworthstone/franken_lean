//! Hypothesis rewriting constructs a checked transport and a fresh local.
//! Old identities are never retagged with new types. Dependents keep the old
//! identity under an inaccessible name; otherwise it leaves the live context.
use super::*;

/// A rewrite rule's term: as written, or one of the equation theorems `rw [f]` tries.
#[derive(Clone, Copy)]
enum RuleTerm<'a> {
    Written(&'a Syntax),
    Equation(&'a Name),
}

pub(in crate::source) struct RewriteLocations {
    pub(in crate::source) hypotheses: Vec<Name>,
    pub(in crate::source) target: bool,
    pub(in crate::source) all: bool,
}

impl Context {
    pub(in crate::source) fn rewrite_locations(
        &mut self,
        syntax: &Syntax,
    ) -> Result<Option<RewriteLocations>, NatDefinitionElabError> {
        let optional = expect_null_args(syntax, "optional rewrite location")?;
        let [location] = optional else {
            return if optional.is_empty() {
                Ok(None)
            } else {
                Err(error(TacticError::MalformedScript))
            };
        };
        let parts = expect_node(
            location,
            &parser_kind(&["Tactic", "location"]),
            2,
            "rewrite location",
        )?;
        expect_atom(&parts[0], "at", "location keyword")?;
        if matches!(&parts[1], Syntax::Node { kind, .. }
            if kind == &parser_kind(&["Tactic", "locationWildcard"]))
        {
            let marker = expect_node(
                &parts[1],
                &parser_kind(&["Tactic", "locationWildcard"]),
                1,
                "wildcard location",
            )?;
            expect_atom(&marker[0], "*", "wildcard location marker")?;
            let mut hypotheses = Vec::new();
            // Snapshot source-visible names in context order. Hidden transport
            // identities and shadowed binders must not become new locations.
            for local in self.txn.lctx.decls().to_vec() {
                self.tick()?;
                if local.user_name.is_anonymous()
                    || scope::components(&local.user_name).is_err()
                    || self.is_matrix_hypothesis(&local)
                    || !self
                        .txn
                        .lctx
                        .find_by_user_name(&local.user_name)
                        .is_some_and(|visible| visible.id == local.id)
                {
                    continue;
                }
                hypotheses.push(local.user_name);
            }
            return Ok(Some(RewriteLocations {
                hypotheses,
                target: true,
                all: true,
            }));
        }
        let parts = expect_node(
            &parts[1],
            &parser_kind(&["Tactic", "locationHyp"]),
            1,
            "hypothesis locations",
        )?;
        let names = expect_null_args(&parts[0], "hypothesis location list")?;
        if names.is_empty() {
            return Err(error(TacticError::MalformedScript));
        }
        let mut result = RewriteLocations {
            hypotheses: Vec::new(),
            target: false,
            all: false,
        };
        for name in names {
            self.tick()?;
            match name {
                Syntax::Ident { val, .. } if !val.is_anonymous() => {
                    result.hypotheses.push(val.clone());
                }
                Syntax::Node { kind, args, .. }
                    if kind == &parser_kind(&["Tactic", "locationType"]) =>
                {
                    // `patternIgnore(token.«⊢»)` or `patternIgnore(group("|" "-"))`.
                    let [Syntax::Node { kind, args, .. }] = args.as_slice() else {
                        return Err(error(TacticError::MalformedScript));
                    };
                    let [
                        Syntax::Node {
                            kind: marker,
                            args: atoms,
                            ..
                        },
                    ] = args.as_slice()
                    else {
                        return Err(error(TacticError::MalformedScript));
                    };
                    let goal = match atoms.as_slice() {
                        [Syntax::Atom { val, .. }] => {
                            marker == &Name::from_components(["token", "⊢"]) && val == "⊢"
                        }
                        [
                            Syntax::Atom { val: bar, .. },
                            Syntax::Atom { val: dash, .. },
                        ] => {
                            marker == &Name::from_components(["group"]) && bar == "|" && dash == "-"
                        }
                        _ => false,
                    };
                    if kind != &Name::from_components(["patternIgnore"]) || !goal {
                        return Err(error(TacticError::MalformedScript));
                    }
                    result.target = true;
                }
                _ => return Err(error(TacticError::MalformedScript)),
            }
        }
        Ok(Some(result))
    }

    fn located_rule(&mut self, rule: RuleTerm<'_>) -> Result<Typed, NatDefinitionElabError> {
        match rule {
            RuleTerm::Written(syntax) => self.located_rule_term(syntax),
            RuleTerm::Equation(name) => self.constant(name),
        }
    }

    /// The terms to try for one rule, in order: its equation theorems when it names a
    /// definition (`rw [f]`), else the rule as written.
    fn rule_terms<'n>(
        &mut self,
        syntax: &'n Syntax,
        equations: &'n Option<(Name, Vec<Name>)>,
    ) -> Vec<RuleTerm<'n>> {
        match equations {
            Some((_, names)) => names.iter().map(RuleTerm::Equation).collect(),
            None => vec![RuleTerm::Written(syntax)],
        }
    }

    /// Run `body` once per candidate term, from the same state, keeping the first that
    /// succeeds. A single written rule is run directly, as before.
    fn first_rule_term<'a, T>(
        &mut self,
        proof: &mut ProofState<'a>,
        terms: &[RuleTerm<'_>],
        equations: &Option<(Name, Vec<Name>)>,
        mut body: impl FnMut(
            &mut Self,
            &mut ProofState<'a>,
            RuleTerm<'_>,
        ) -> Result<T, NatDefinitionElabError>,
    ) -> Result<T, NatDefinitionElabError> {
        let Some((declaration, names)) = equations else {
            return body(self, proof, terms[0]);
        };
        for term in terms {
            self.tick()?;
            let mut trial = self.rewrite_trial();
            let mut trial_proof = proof.clone();
            match body(&mut trial, &mut trial_proof, *term) {
                Ok(result) => {
                    *self = trial;
                    *proof = trial_proof;
                    return Ok(result);
                }
                Err(problem)
                    if backtrack::recoverable(&problem) || Self::rewrite_nonmatch(&problem) =>
                {
                    self.charge_rewrite_trial(&trial);
                }
                Err(problem) => return Err(problem),
            }
        }
        Err(error(TacticError::RewriteEquations {
            declaration: declaration.clone(),
            hint: names.len() != 1,
        }))
    }

    fn located_rule_term(&mut self, syntax: &Syntax) -> Result<Typed, NatDefinitionElabError> {
        self.term(syntax, None)
    }

    fn located_rule_with_holes(
        &mut self,
        rule: RuleTerm<'_>,
    ) -> Result<(Typed, refine::RefinementFrame), NatDefinitionElabError> {
        let depth = self.begin_refinement();
        let term = match self.located_rule(rule) {
            Ok(term) => term,
            Err(problem) => {
                let _ = self.pop_refinement_frame(depth);
                return Err(problem);
            }
        };
        let frame = self.pop_refinement_frame(depth)?;
        Ok((term, frame))
    }

    /// Keep explicitly selected evidence and its local dependency telescope
    /// unchanged during wildcard traversal. Otherwise `rw [h] at *` can turn
    /// h : x = y into h : y = y before reaching a hypothesis that needs it.
    pub(super) fn wildcard_rule_dependencies(
        &mut self,
        rule: &Typed,
    ) -> Result<HashSet<FVarId>, NatDefinitionElabError> {
        let value = self.instantiate(&rule.value)?;
        let type_ = self.instantiate(&rule.type_)?;
        let mut needed: HashSet<_> = self.elimination_reads(&value)?.into_iter().collect();
        needed.extend(self.elimination_reads(&type_)?);
        for local in self.txn.lctx.decls().to_vec().into_iter().rev() {
            self.tick()?;
            if needed.contains(&local.id) {
                let type_ = self.instantiate(&local.type_)?;
                needed.extend(self.elimination_reads(&type_)?);
                if let Some(value) = &local.value {
                    let value = self.instantiate(value)?;
                    needed.extend(self.elimination_reads(&value)?);
                }
            }
        }
        Ok(needed)
    }

    /// Produce a forward map T a -> T b rather than the contravariant map
    /// used for goals. Reverse rewriting first builds genuine symmetric evidence.
    pub(super) fn rewrite_hypothesis_value(
        &mut self,
        local: &LocalDecl,
        rule: Typed,
        occurrence: &Expr,
        reverse: bool,
        kabstract: bool,
    ) -> Result<Typed, NatDefinitionElabError> {
        self.rewrite_hypothesis_value_with_template(
            local, rule, occurrence, reverse, kabstract, None,
        )
    }

    pub(super) fn rewrite_hypothesis_value_with_template(
        &mut self,
        local: &LocalDecl,
        rule: Typed,
        occurrence: &Expr,
        reverse: bool,
        kabstract: bool,
        pre_abstracted: Option<(FVarId, Expr)>,
    ) -> Result<Typed, NatDefinitionElabError> {
        let rule_type = self.whnf(&rule.type_)?;
        let (u, alpha, from, to) =
            equality_target(&rule_type).ok_or_else(|| error(TacticError::ExpectedEquality))?;
        let alpha = self.instantiate(&alpha)?;
        let from = self.instantiate(&from)?;
        let to = self.instantiate(&to)?;
        let mut evidence = self.instantiate(&rule.value)?;
        let (start, end) = if reverse {
            evidence = self.symmetric_equality(&u, &alpha, &from, &to, evidence)?;
            (to, from)
        } else {
            (from, to)
        };
        let original = self.instantiate(&local.type_)?;
        let occurrence = self.instantiate(occurrence)?;
        if !self.rewrite_mvars_known(&occurrence, &original)?
            || occurrence.has_loose_bvars()
            || !self.rewrite_levels_known(&occurrence, &original)?
        {
            return Err(error(TacticError::ExpectedEquality));
        }
        let mut cached_orig_sort: Option<Expr> = None;
        let (marker, witness, template, matched, used_witness) = match pre_abstracted {
            Some((id, template)) => (
                LocalDecl {
                    user_name: id.0.clone(),
                    id,
                    type_: alpha.clone(),
                    value: None,
                    binder_info: BinderInfo::Default,
                    index: 0,
                },
                None,
                template,
                true,
                false,
            ),
            None => {
                let marker = self.equality_local(alpha.clone())?;
                if kabstract {
                    let (template, matched) = self.rewrite_kabstract(
                        &original,
                        &occurrence,
                        &Expr::fvar(marker.id.clone()),
                    )?;
                    (marker, None, template, matched, false)
                } else {
                    let orig_sort = if self.dsimp_type_is_syntactic_prop(&original) {
                        Expr::sort(Level::zero())
                    } else {
                        self.known_type(&original)?
                            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?
                    };
                    let witness = self.equality_local(equality::equation(
                        u.clone(),
                        alpha.clone(),
                        start.clone(),
                        Expr::fvar(marker.id.clone()),
                    ))?;
                    let cast_ctx = Some(SimpCastContext {
                        u: &u,
                        alpha: &alpha,
                        start: &start,
                        witness: &witness.id,
                    });
                    let (template, matched, used_witness) = self.select_simp_template_with_cast(
                        &original,
                        &occurrence,
                        &marker.id,
                        &alpha,
                        &orig_sort,
                        cast_ctx,
                    )?;
                    cached_orig_sort = Some(orig_sort);
                    (marker, Some(witness), template, matched, used_witness)
                }
            }
        };
        if !matched {
            if !kabstract && self.proof_types_match_default(&occurrence, &end)? {
                let (next_type, replaced) = self.rewrite_template(&original, &occurrence, &end)?;
                if replaced
                    && !self.rewrite_same(&original, &next_type)?
                    && self.known_type(&next_type)?.is_some()
                    && self.proof_types_match_default(&next_type, &original)?
                {
                    return Ok(Typed {
                        value: Expr::fvar(local.id.clone()),
                        type_: next_type,
                    });
                }
            }
            return Err(error(TacticError::RewriteNoMatch));
        }
        let witness = match witness {
            Some(witness) => witness,
            None => self.equality_local(equality::equation(
                u.clone(),
                alpha.clone(),
                start.clone(),
                Expr::fvar(marker.id.clone()),
            ))?,
        };
        let target = if used_witness {
            self.specialize_locals(
                &template,
                &[
                    (witness.id.clone(), evidence.clone()),
                    (marker.id.clone(), end.clone()),
                ],
            )?
        } else {
            self.specialize_locals(&template, &[(marker.id.clone(), end.clone())])?
        };
        let sort = match cached_orig_sort {
            Some(sort) => sort,
            None if self.dsimp_type_is_syntactic_prop(&original) => Expr::sort(Level::zero()),
            None => self
                .known_type(&original)?
                .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?,
        };
        let v = if let ExprNode::Sort { level } = sort.node() {
            level.clone()
        } else {
            self.sort_level(&Typed {
                value: original,
                type_: sort,
            })?
        };
        let motive = self.close_equality_binder(&witness, template, true)?;
        let motive = self.close_equality_binder(&marker, motive, true)?;
        if !kabstract && self.simp_single_pass {
            self.simp_single_pass_frozen.push(end.clone());
        }
        let value = [
            alpha,
            start,
            motive,
            Expr::fvar(local.id.clone()),
            end,
            evidence,
        ]
        .into_iter()
        .fold(
            Expr::const_(Name::from_components(["Eq", "rec"]), vec![v, u]),
            Expr::app,
        );
        Ok(Typed {
            value,
            type_: target,
        })
    }

    /// `at_end` asserts the replacement after every local, as the pin's `simpGoal` asserts a
    /// hypothesis whose simplification needs a proof; otherwise it goes right after the old
    /// local and the locals its new type reads, as `replaceLocalDecl` places it for `rw`.
    pub(in crate::source) fn replace_rewritten_hypothesis(
        &mut self,
        mut parent: ProofGoal,
        local: &LocalDecl,
        replacement: Typed,
        at_end: bool,
    ) -> Result<(ProofGoal, ProofGoal, Expr), NatDefinitionElabError> {
        let target = if parent.target.has_expr_mvar() || parent.target.has_level_mvar() {
            self.instantiate(&parent.target)?
        } else {
            parent.target.clone()
        };
        let mut needed = target.has_expr_mvar()
            || (target.has_fvar() && self.expr_contains_fvar(&target, &local.id)?);
        if !needed {
            for other in parent.lctx.decls() {
                self.tick()?;
                if other.id == local.id {
                    continue;
                }
                if other.index <= local.index
                    && !other.type_.has_expr_mvar()
                    && other.value.as_ref().is_none_or(|v| !v.has_expr_mvar())
                {
                    continue;
                }
                let other_type = if other.type_.has_expr_mvar() || other.type_.has_level_mvar() {
                    self.instantiate(&other.type_)?
                } else {
                    other.type_.clone()
                };
                if other_type.has_expr_mvar()
                    || (other_type.has_fvar() && self.expr_contains_fvar(&other_type, &local.id)?)
                {
                    needed = true;
                    break;
                }
                if let Some(value) = &other.value {
                    let value = if value.has_expr_mvar() || value.has_level_mvar() {
                        self.instantiate(value)?
                    } else {
                        value.clone()
                    };
                    if value.has_expr_mvar()
                        || (value.has_fvar() && self.expr_contains_fvar(&value, &local.id)?)
                    {
                        needed = true;
                        break;
                    }
                }
            }
        }
        let id = FVarId(self.fresh_name()?);
        let binding = LocalDecl {
            id: id.clone(),
            user_name: local.user_name.clone(),
            type_: replacement.type_.clone(),
            value: Some(replacement.value),
            binder_info: local.binder_info,
            index: 0,
        };
        let replacement_type =
            if replacement.type_.has_expr_mvar() || replacement.type_.has_level_mvar() {
                self.instantiate(&replacement.type_)?
            } else {
                replacement.type_.clone()
            };
        let insert_after = if at_end {
            needed |= replacement_type.has_expr_mvar()
                || (replacement_type.has_fvar()
                    && self.expr_contains_fvar(&replacement_type, &local.id)?);
            parent
                .lctx
                .decls()
                .iter()
                .map(|other| other.index)
                .max()
                .ok_or_else(|| error(TacticError::RewriteLocation))?
        } else {
            let dependencies = self.elimination_reads(&replacement_type)?;
            needed |= replacement_type.has_expr_mvar() || dependencies.contains(&local.id);
            parent
                .lctx
                .decls()
                .iter()
                .filter(|other| other.id == local.id || dependencies.contains(&other.id))
                .map(|other| other.index)
                .max()
                .ok_or_else(|| error(TacticError::RewriteLocation))?
        };
        let mut context = LocalContext::new();
        let hidden = self.fresh_name()?;
        for other in parent.lctx.decls() {
            self.tick()?;
            if other.id != local.id {
                eliminate::add_local(&mut context, other);
            } else if needed {
                let mut original = other.clone();
                original.user_name = hidden.clone();
                eliminate::add_local(&mut context, &original);
            }
            if other.index == insert_after {
                context.add_param(
                    id.clone(),
                    local.user_name.clone(),
                    replacement.type_.clone(),
                    local.binder_info,
                );
            }
        }
        self.txn.lctx = context.clone();
        let (child, mut next) = self.proof_goal(target)?;
        next.no_implicit_lambda = parent.no_implicit_lambda;
        if let Some(tag) = self.goal_tags.get(&parent.id).cloned() {
            self.goal_tags.insert(next.id.clone(), tag);
        }
        if self.unnamed_fields.contains(&local.id) {
            self.unnamed_fields.insert(id.clone());
        }
        // The pin asserts the rewritten hypothesis and applies the new goal to its proof, which
        // `instantiateMVars` beta-reduces away when nothing reads it; so does this binding.
        self.discarded_lets.insert(id.clone());
        // Delay abstraction until the child and all rule premises are solved.
        // The parent retains the old variable needed by the transport's RHS.
        parent.introduced.push(binding);
        parent.lctx = context;
        Ok((next, parent, child))
    }

    pub(in crate::source) fn rewrite_at_locations<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        initial: &ProofGoal,
        args: &'a [Syntax],
        close: bool,
    ) -> Result<bool, NatDefinitionElabError> {
        let [_, _, _, location] = args else {
            return Err(error(TacticError::MalformedScript));
        };
        self.txn.lctx = initial.lctx.clone();
        let Some(locations) = self.rewrite_locations(location)? else {
            return Ok(false);
        };
        let rules = self.rewrite_rules(args, close)?;
        if locations.all {
            return self.rewrite_at_all(proof, initial, rules, close);
        }
        let goal = self.rewrite_explicit_locations(proof, initial.clone(), rules, &locations)?;
        if !close || !self.rewrite_reflexivity(&goal)? {
            proof.work.push(Work::Goal(goal));
        }
        Ok(true)
    }

    pub(super) fn rewrite_single_rule_at_location<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        goal: ProofGoal,
        rule: RewriteRule<'a>,
        location: &Syntax,
    ) -> Result<ProofGoal, NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        let locations = self
            .rewrite_locations(location)?
            .unwrap_or(RewriteLocations {
                hypotheses: Vec::new(),
                target: true,
                all: false,
            });
        let equations = self.rewrite_rule_equations(rule.syntax)?;
        let terms = self.rule_terms(rule.syntax, &equations);
        if locations.all {
            let start = goal.clone();
            return self.first_rule_term(proof, &terms, &equations, |cx, proof, term| {
                cx.rewrite_rule_everywhere(proof, start.clone(), term, rule.reverse, &rule.occs)
            });
        }
        let mut single = VecDeque::with_capacity(1);
        single.push_back(rule);
        self.rewrite_explicit_locations(proof, goal, single, &locations)
    }

    fn rewrite_explicit_locations(
        &mut self,
        proof: &mut ProofState<'_>,
        mut goal: ProofGoal,
        rules: VecDeque<RewriteRule<'_>>,
        locations: &RewriteLocations,
    ) -> Result<ProofGoal, NatDefinitionElabError> {
        // Resolve every requested name before making a successful prefix.
        for name in &locations.hypotheses {
            if goal.lctx.find_by_user_name(name).is_none() {
                return Err(error(TacticError::RewriteLocation));
            }
        }
        for rule in rules {
            self.txn.lctx = goal.lctx.clone();
            let equations = self.rewrite_rule_equations(rule.syntax)?;
            let terms = self.rule_terms(rule.syntax, &equations);
            let start = goal.clone();
            goal = self.first_rule_term(proof, &terms, &equations, |cx, proof, term| {
                cx.rewrite_rule_at_locations(
                    proof,
                    start.clone(),
                    term,
                    rule.reverse,
                    &rule.occs,
                    locations,
                )
            })?;
        }
        Ok(goal)
    }

    /// The pin's two builtins (Lean/Elab/Tactic/Rwa.lean). After rewriting
    /// a hypothesis only that new local can discharge the main goal.
    pub(in crate::source) fn rewrite_and_close(
        &mut self,
        proof: &mut ProofState<'_>,
        initial: ProofGoal,
        args: &[Syntax],
        at: bool,
    ) -> Result<(), NatDefinitionElabError> {
        let (keyword, sequence, locations, single_hypothesis) = match (at, args) {
            (false, [kw, rules]) => (
                kw,
                rules,
                RewriteLocations {
                    hypotheses: Vec::new(),
                    target: true,
                    all: false,
                },
                false,
            ),
            (false, [kw, rules, location]) => {
                self.txn.lctx = initial.lctx.clone();
                let locations = self
                    .rewrite_locations(location)?
                    .unwrap_or(RewriteLocations {
                        hypotheses: Vec::new(),
                        target: true,
                        all: false,
                    });
                let single = !locations.target && !locations.all && locations.hypotheses.len() == 1;
                (kw, rules, locations, single)
            }
            (true, [kw, rules, loc, term]) => {
                expect_atom(loc, "at", "rwa location")?;
                // The grammar accepts a term. Resolve it in the original
                // context and require one local, as getFVarId does. Do not
                // turn an application or a shadowed name into a location.
                self.txn.lctx = initial.lctx.clone();
                let value = self.located_rule_term(term)?.value;
                let ExprNode::FVar { id } = value.node() else {
                    return Err(error(TacticError::RewriteLocation));
                };
                let local = initial
                    .lctx
                    .find(id)
                    .ok_or_else(|| error(TacticError::RewriteLocation))?;
                if local.user_name.is_anonymous()
                    || initial
                        .lctx
                        .find_by_user_name(&local.user_name)
                        .map(|d| &d.id)
                        != Some(id)
                {
                    return Err(error(TacticError::RewriteLocation));
                }
                (
                    kw,
                    rules,
                    RewriteLocations {
                        hypotheses: vec![local.user_name.clone()],
                        target: false,
                        all: false,
                    },
                    true,
                )
            }
            _ => return Err(error(TacticError::MalformedScript)),
        };
        expect_atom(keyword, "rwa", "rwa keyword")?;
        let rules = self.rewrite_rule_sequence(sequence)?;
        let boundary = proof.work.len();
        let goal = if locations.all {
            let mut goal = initial;
            for rule in rules {
                self.txn.lctx = goal.lctx.clone();
                let equations = self.rewrite_rule_equations(rule.syntax)?;
                let terms = self.rule_terms(rule.syntax, &equations);
                let start = goal.clone();
                goal = self.first_rule_term(proof, &terms, &equations, |cx, proof, term| {
                    cx.rewrite_rule_everywhere(proof, start.clone(), term, rule.reverse, &rule.occs)
                })?;
            }
            goal
        } else {
            self.rewrite_explicit_locations(proof, initial, rules, &locations)?
        };
        self.txn.lctx = goal.lctx.clone();
        if !self.rewrite_reflexivity(&goal)? {
            let value = if single_hypothesis && let Some(name) = locations.hypotheses.first() {
                let local = goal
                    .lctx
                    .find_by_user_name(name)
                    .ok_or_else(|| error(TacticError::RewriteLocation))?;
                self.flush(false)?;
                let mut budget = UnificationBudget::new(self.kernel);
                budget.transparency = UnificationTransparency::Default;
                let budget = self.tactic_comparison_budget(budget);
                if !self.assigning_synthetic_opaque(|cx| {
                    cx.unify_proof_types(&local.type_, &goal.target, budget)
                })? {
                    return Err(error(TacticError::NoMatchingAssumption));
                }
                Expr::fvar(local.id.clone())
            } else {
                self.assumption_tactic_match(&goal)?
                    .ok_or_else(|| error(TacticError::NoMatchingAssumption))?
            };
            self.close_proof_goal(goal, value)?;
        }
        // Only premises generated by this rewrite are in focus. Leave
        // unsolved ones in their original position for the next tactic.
        for item in proof.work[boundary..].iter().rev() {
            let Work::Goal(side) = item else { continue };
            self.tick()?;
            if self.txn.mvars.is_assigned(&side.id) {
                continue;
            }
            self.txn.lctx = side.lctx.clone();
            if !self.rewrite_reflexivity(side)?
                && let Some(value) = self.assumption_tactic_match(side)?
            {
                self.close_proof_goal(side.clone(), value)?;
            }
        }
        Ok(())
    }

    /// One rule at explicit locations: the named hypotheses first, then the target,
    /// regardless of where its marker appeared in the list.
    fn rewrite_rule_at_locations<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        mut goal: ProofGoal,
        rule: RuleTerm<'_>,
        reverse: bool,
        occs: &RewriteOccs,
        locations: &RewriteLocations,
    ) -> Result<ProofGoal, NatDefinitionElabError> {
        for name in &locations.hypotheses {
            self.tick()?;
            self.txn.lctx = goal.lctx.clone();
            let local = goal
                .lctx
                .find_by_user_name(name)
                .cloned()
                .ok_or_else(|| error(TacticError::RewriteLocation))?;
            let (term, frame) = self.located_rule_with_holes(rule)?;
            self.flush(false)?;
            let target = self.instantiate(&local.type_)?;
            let RewriteMatch {
                rule: term,
                occurrence,
                mut premises,
                pre_abstracted,
                ..
            } = self
                .instantiate_rewrite_rule_occs(term, &target, reverse, false, &[], occs)?
                .ok_or_else(|| error(TacticError::RewriteNoMatch))?;
            self.settle_rewrite_postponed_tactics(&mut premises)?;
            self.collect_rewrite_refinement_holes(&goal, frame, &mut premises)?;
            let replacement = self.rewrite_hypothesis_value_with_template(
                &local,
                term,
                &occurrence,
                reverse,
                true,
                pre_abstracted,
            )?;
            let (next, parent, value) =
                self.replace_rewritten_hypothesis(goal, &local, replacement, false)?;
            proof.work.push(Work::Close(parent, value));
            proof
                .work
                .extend(premises.into_iter().rev().map(Work::Goal));
            goal = next;
        }
        if locations.target {
            self.tick()?;
            self.txn.lctx = goal.lctx.clone();
            let (term, frame) = self.located_rule_with_holes(rule)?;
            self.flush(false)?;
            let target = self.instantiate(&goal.target)?;
            let RewriteMatch {
                rule: term,
                occurrence,
                mut premises,
                pre_abstracted,
                ..
            } = self
                .instantiate_rewrite_rule_occs(term, &target, reverse, false, &[], occs)?
                .ok_or_else(|| error(TacticError::RewriteNoMatch))?;
            self.settle_rewrite_postponed_tactics(&mut premises)?;
            self.collect_rewrite_refinement_holes(&goal, frame, &mut premises)?;
            let (next, value) = self.rewrite_transport_with_template(
                &goal,
                term,
                &occurrence,
                reverse,
                true,
                pre_abstracted,
            )?;
            proof.work.push(Work::Close(goal, value));
            proof
                .work
                .extend(premises.into_iter().rev().map(Work::Goal));
            goal = next;
        }
        Ok(goal)
    }

    fn rewrite_at_all<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        initial: &ProofGoal,
        rules: VecDeque<RewriteRule<'a>>,
        close: bool,
    ) -> Result<bool, NatDefinitionElabError> {
        let mut goal = initial.clone();
        for rule in rules {
            self.txn.lctx = goal.lctx.clone();
            let equations = self.rewrite_rule_equations(rule.syntax)?;
            let terms = self.rule_terms(rule.syntax, &equations);
            let start = goal.clone();
            goal = self.first_rule_term(proof, &terms, &equations, |cx, proof, term| {
                cx.rewrite_rule_everywhere(proof, start.clone(), term, rule.reverse, &rule.occs)
            })?;
        }
        if !close || !self.rewrite_reflexivity(&goal)? {
            proof.work.push(Work::Goal(goal));
        }
        Ok(true)
    }

    /// One rule at the target and every non-implementation-detail hypothesis
    /// (including inaccessible/hygienic locals from `split`/`cases`, matching
    /// `Lean.Elab.Tactic.withLocation`), skipping hypotheses that support the rule;
    /// at least one location must rewrite.
    fn rewrite_rule_everywhere<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        mut goal: ProofGoal,
        rule: RuleTerm<'_>,
        reverse: bool,
        occs: &RewriteOccs,
    ) -> Result<ProofGoal, NatDefinitionElabError> {
        {
            self.txn.lctx = goal.lctx.clone();
            // Inspect in isolation; do not leave the inspection's implicit
            // metavariables behind. Every actual location elaborates afresh.
            let mut trial = self.rewrite_trial();
            let inspected = (|| {
                let (term, _frame) = trial.located_rule_with_holes(rule)?;
                trial.flush(false)?;
                trial.wildcard_rule_dependencies(&term)
            })();
            self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
            let protected = inspected?;
            let mut changed = false;
            // Mirror `Lean.Elab.Tactic.withLocation`: try target first, then live
            // hypotheses in reverse context order by identity (so inaccessible
            // locals like `h✝` from `split` and shadowed binders are rewritten).
            {
                self.txn.lctx = goal.lctx.clone();
                let mut trial = self.rewrite_trial();
                let result: Result<_, NatDefinitionElabError> = (|| {
                    let (term, frame) = trial.located_rule_with_holes(rule)?;
                    trial.flush(false)?;
                    let target = trial.instantiate(&goal.target)?;
                    let Some(RewriteMatch {
                        rule: term,
                        occurrence,
                        mut premises,
                        pre_abstracted,
                        ..
                    }) = trial.instantiate_rewrite_rule_occs(
                        term,
                        &target,
                        reverse,
                        false,
                        &[],
                        occs,
                    )?
                    else {
                        return Ok(None);
                    };
                    trial.settle_rewrite_postponed_tactics(&mut premises)?;
                    trial.collect_rewrite_refinement_holes(&goal, frame, &mut premises)?;
                    let (next, value) = trial.rewrite_transport_with_template(
                        &goal,
                        term,
                        &occurrence,
                        reverse,
                        true,
                        pre_abstracted,
                    )?;
                    Ok(Some((next, value, premises)))
                })();
                self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
                match result {
                    Ok(Some((next, value, premises))) => {
                        *self = trial;
                        proof.work.push(Work::Close(goal, value));
                        proof
                            .work
                            .extend(premises.into_iter().rev().map(Work::Goal));
                        goal = next;
                        changed = true;
                    }
                    Ok(None) => {}
                    Err(problem) if backtrack::recoverable(&problem) => {}
                    Err(problem) => return Err(problem),
                }
            }
            let internal = Name::from_components(["_fln_source"]);
            let hypothesis_ids: Vec<FVarId> = goal
                .lctx
                .decls()
                .iter()
                .rev()
                .filter(|local| {
                    !self.is_matrix_hypothesis(local)
                        && local.user_name.parent() != internal
                        && (!local.user_name.is_anonymous()
                            || self.unnamed_fields.contains(&local.id))
                })
                .map(|local| local.id.clone())
                .collect();
            for hyp_id in hypothesis_ids {
                self.tick()?;
                if protected.contains(&hyp_id) {
                    continue;
                }
                self.txn.lctx = goal.lctx.clone();
                let Some(local) = goal.lctx.find(&hyp_id).cloned() else {
                    continue;
                };
                let mut trial = self.rewrite_trial();
                let result: Result<_, NatDefinitionElabError> = (|| {
                    let (term, frame) = trial.located_rule_with_holes(rule)?;
                    trial.flush(false)?;
                    let target = trial.instantiate(&local.type_)?;
                    let Some(RewriteMatch {
                        rule: term,
                        occurrence,
                        mut premises,
                        pre_abstracted,
                        ..
                    }) = trial.instantiate_rewrite_rule_occs(
                        term,
                        &target,
                        reverse,
                        false,
                        &[],
                        occs,
                    )?
                    else {
                        return Ok(None);
                    };
                    trial.settle_rewrite_postponed_tactics(&mut premises)?;
                    trial.collect_rewrite_refinement_holes(&goal, frame, &mut premises)?;
                    let replacement = trial.rewrite_hypothesis_value_with_template(
                        &local,
                        term,
                        &occurrence,
                        reverse,
                        true,
                        pre_abstracted,
                    )?;
                    let (next, parent, value) = trial.replace_rewritten_hypothesis(
                        goal.clone(),
                        &local,
                        replacement,
                        false,
                    )?;
                    Ok(Some((next, parent, value, premises)))
                })();
                self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
                match result {
                    Ok(Some((next, parent, value, premises))) => {
                        *self = trial;
                        proof.work.push(Work::Close(parent, value));
                        proof
                            .work
                            .extend(premises.into_iter().rev().map(Work::Goal));
                        goal = next;
                        changed = true;
                    }
                    Ok(None) => {}
                    Err(problem) if backtrack::recoverable(&problem) => {}
                    Err(problem) => return Err(problem),
                }
            }
            if !changed {
                return Err(error(TacticError::RewriteNoMatch));
            }
        }
        Ok(goal)
    }
}
