//! Reflexivity classification is structural, never proof-irrelevance conversion.
use super::*;

impl Context {
    pub(super) fn dsimp_set<'a>(
        &mut self,
        args: &'a [Syntax],
    ) -> Result<DsimpSet<'a>, NatDefinitionElabError> {
        let (rules, config) = self.simp_selection(args)?;
        self.dsimp_set_from_rules(rules, config, true)
    }

    pub(in crate::source::tactics::rewrite::simplify) fn dsimp_set_from_rules<'a>(
        &mut self,
        rules: Vec<SimpRule<'a>>,
        config: super::config::SimpConfig,
        strict_dsimp: bool,
    ) -> Result<DsimpSet<'a>, NatDefinitionElabError> {
        let environment = self.txn.env.clone();
        let tagged = self.cached_defeq_tags()?;
        let table = crate::reducibility::table(&environment).map_err(|error| {
            failure(SourceInferenceError::Unification(Box::new(
                UnificationError::Reducibility(error),
            )))
        })?;
        let mut set = DsimpSet {
            definitions: Vec::new(),
            automatic: None,
            rewrites: Vec::new(),
            rewrites_by_head: HashMap::new(),
            unkeyed_rewrites: Vec::new(),
            pre_rewrites_by_head: HashMap::new(),
            pre_unkeyed_rewrites: Vec::new(),
            indexed: true,
            has_pre_rewrites: false,
            tagged,
            procedures: NatSimprocs::default(),
            fail_if_unchanged: config.fail_if_unchanged,
            unfold_partial_app: config.unfold_partial_app,
            reductions: config.reductions,
        };
        let mut global_heads: Vec<Option<Name>> = Vec::new();
        let mut cached_global_unfold: HashMap<Name, bool> = HashMap::new();
        let mut cached_global_rfl: HashMap<DsimpRflKey, bool> = HashMap::new();
        let mut new_global_unfold: Vec<(Name, bool)> = Vec::new();
        let mut new_global_rfl: Vec<(DsimpRflKey, bool)> = Vec::new();
        if rules.iter().any(|rule| matches!(rule, SimpRule::Global(_))) {
            let cache = Arc::clone(&self.simp_key_cache.0);
            let mut memo = cache.lock().unwrap_or_else(PoisonError::into_inner);
            if !memo.matches(&environment) {
                memo.reset_for(environment.clone());
            }
            global_heads.reserve(rules.len());
            for rule in &rules {
                let head = if let SimpRule::Global(entry) = rule {
                    let name = entry.proof.as_ref().unwrap_or(&entry.declaration);
                    if !entry.reverse
                        && entry.proof.is_none()
                        && let Some(&flag) = memo.dsimp_global_unfold.get(&entry.declaration)
                    {
                        cached_global_unfold.insert(entry.declaration.clone(), flag);
                    }
                    let rfl_key = (
                        entry.declaration.clone(),
                        entry.proof.clone(),
                        entry.reverse,
                        strict_dsimp,
                    );
                    if let Some(&flag) = memo.dsimp_global_rfl.get(&rfl_key) {
                        cached_global_rfl.insert(rfl_key, flag);
                    }
                    let needs_head = match self.txn.env.find(name) {
                        Some(
                            ConstantInfo::Thm(_) | ConstantInfo::Axiom(_) | ConstantInfo::Ctor(_),
                        ) => set.tagged.contains(name),
                        _ => !self.simp_rule_may_unfold(rule),
                    };
                    if needs_head {
                        let identity = (
                            entry.declaration.clone(),
                            entry.proof.clone(),
                            entry.reverse,
                        );
                        let keys = memo
                            .rules
                            .entry(identity)
                            .or_insert_with(|| simp_rule_keys(&self.txn.env, &table, entry));
                        keys[SimpKeySide::Rewrite as usize]
                            .as_ref()
                            .map(|key| key.head.clone())
                    } else {
                        None
                    }
                } else {
                    None
                };
                global_heads.push(head);
            }
        }
        for (rule_idx, rule) in rules.into_iter().enumerate() {
            // Dsimp retains the sets' sequence while classifying their rules;
            // boundaries and simp-only procedures carry no dsimp theorem or unfolding evidence.
            if rule.is_cleared_local()
                || matches!(
                    rule,
                    SimpRule::SetBoundary(_)
                        | SimpRule::Discharger(_)
                        | SimpRule::LocalAssumption
                        | SimpRule::Ac
                        | SimpRule::Arith
                        | SimpRule::Decide
                        | SimpRule::Conditional { .. }
                )
            {
                continue;
            }
            if let SimpRule::AutoUnfold(policy) = rule {
                if strict_dsimp {
                    set.automatic = Some(policy);
                }
                continue;
            }
            if let SimpRule::Simprocs(procedures) = rule {
                if strict_dsimp {
                    set.procedures = procedures;
                }
                continue;
            }
            // A named, admitted theorem (or its public Axiom interface under
            // `module`) already has a proposition telescope. The pin's
            // isRflProof classifies a constant by its defeq tag, without
            // instantiating universes or re-inferring that telescope. Test the
            // actual proof, not its attribute origin: imported rules may store
            // a distinct, already-oriented proof declaration.
            if let SimpRule::Global(entry) = &rule {
                let name = entry.proof.as_ref().unwrap_or(&entry.declaration);
                if matches!(
                    self.txn.env.find(name),
                    Some(ConstantInfo::Thm(_) | ConstantInfo::Axiom(_) | ConstantInfo::Ctor(_))
                ) {
                    if set.tagged.contains(name) {
                        let head = global_heads.get_mut(rule_idx).and_then(Option::take);
                        set.push_rewrite(rule, Some(true), head);
                    }
                    continue;
                }
            }
            // Other registered proof forms retain the existing lazy validation.
            // Missing declarations, axioms and definition-backed proofs must
            // not gain theorem authority from their journal entry alone.
            if matches!(rule, SimpRule::Global(_)) && !self.simp_rule_may_unfold(&rule) {
                let head = global_heads.get_mut(rule_idx).and_then(Option::take);
                set.push_rewrite(rule, None, head);
                continue;
            }
            // A registered definition selects itself by name: no elaboration, so no
            // speculative copy of the context, which cost one clone per registered
            // definition per call. Only an explicit term needs the trial below.
            if let SimpRule::Global(entry) = &rule {
                let is_unfold = if !entry.reverse && entry.proof.is_none() {
                    if let Some(&flag) = cached_global_unfold.get(&entry.declaration) {
                        flag
                    } else {
                        let computed = match self.txn.env.find(&entry.declaration) {
                            Some(ConstantInfo::Defn(def))
                                if def.safety == DefinitionSafety::Safe =>
                            {
                                self.dsimp_type_is_syntactic_non_prop(&def.base.type_)
                                    || self.simp_unfold_selection_for_rule(&rule)?.is_some()
                            }
                            _ => false,
                        };
                        cached_global_unfold.insert(entry.declaration.clone(), computed);
                        new_global_unfold.push((entry.declaration.clone(), computed));
                        computed
                    }
                } else {
                    false
                };
                if is_unfold
                    && let Some(ConstantInfo::Defn(def)) = self.txn.env.find(&entry.declaration)
                {
                    set.definitions.push(Selection::Global(def.clone()));
                    continue;
                }
                let rfl_key = (
                    entry.declaration.clone(),
                    entry.proof.clone(),
                    entry.reverse,
                    strict_dsimp,
                );
                let is_rfl = if let Some(&flag) = cached_global_rfl.get(&rfl_key) {
                    flag
                } else {
                    self.tick()?;
                    let mut trial = self.rewrite_trial();
                    let classified = match trial.dsimp_reflexive_rule(&rule, &set.tagged) {
                        Ok(reflexive) => Ok(reflexive),
                        Err(NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                            TacticError::InvalidSimpTheorem | TacticError::ExpectedEquality,
                        ))) if !strict_dsimp => Ok(false),
                        Err(err) => Err(err),
                    };
                    self.charge_rewrite_trial(&trial);
                    let computed = classified?;
                    cached_global_rfl.insert(rfl_key.clone(), computed);
                    new_global_rfl.push((rfl_key, computed));
                    computed
                };
                if is_rfl {
                    let head = global_heads.get_mut(rule_idx).and_then(Option::take);
                    set.push_rewrite(rule, Some(true), head);
                }
                continue;
            }
            self.tick()?;
            // Eligibility probes are not instance-synthesis/admission effects.
            // Resolve fully and charge each candidate without keeping its holes.
            let mut trial = self.rewrite_trial();
            let classified = (|| {
                if let Some(selection) = trial.simp_unfold_selection_for_rule(&rule)? {
                    return Ok((Some(selection), false));
                }
                match trial.dsimp_reflexive_rule(&rule, &set.tagged) {
                    Ok(reflexive) => Ok((None, reflexive)),
                    Err(NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                        TacticError::InvalidSimpTheorem | TacticError::ExpectedEquality,
                    ))) if !strict_dsimp => Ok((None, false)),
                    Err(err) => Err(err),
                }
            })();
            self.charge_rewrite_trial(&trial);
            let (selection, reflexive) = classified?;
            if let Some(selection) = selection {
                set.definitions.push(selection);
            }
            if reflexive {
                set.push_rewrite(rule, Some(true), None);
            }
        }
        if !new_global_unfold.is_empty() || !new_global_rfl.is_empty() {
            let cache = Arc::clone(&self.simp_key_cache.0);
            let mut memo = cache.lock().unwrap_or_else(PoisonError::into_inner);
            if memo.matches(&environment) {
                for (name, flag) in new_global_unfold {
                    memo.dsimp_global_unfold.insert(name, flag);
                }
                for (key, flag) in new_global_rfl {
                    memo.dsimp_global_rfl.insert(key, flag);
                }
            }
        }
        Ok(set)
    }

    /// Whether a theorem rule is structurally reflexive: a proposition whose proof is
    /// `rfl` (or carries the pin's `rfl` tag). A non-proposition is a malformed rule.
    fn dsimp_reflexive_rule(
        &mut self,
        rule: &SimpRule<'_>,
        tagged: &std::collections::BTreeSet<Name>,
    ) -> Result<bool, NatDefinitionElabError> {
        let term = self.selected_simp_term(rule)?;
        if !self.dsimp_is_proposition(&term.type_)? {
            return Err(error(TacticError::InvalidSimpTheorem));
        }
        self.dsimp_rfl_proof(term, tagged)
    }

    pub(in crate::source::tactics::rewrite::simplify) fn dsimp_spine(
        &mut self,
        term: &Expr,
    ) -> Result<(Expr, Vec<Expr>), NatDefinitionElabError> {
        let mut head = term.clone();
        let mut arguments = Vec::new();
        loop {
            self.tick()?;
            match head.node() {
                ExprNode::App { f, a } => {
                    arguments.push(a.clone());
                    head = f.clone();
                }
                ExprNode::MData { expr, .. } => head = expr.clone(),
                _ => break,
            }
        }
        arguments.reverse();
        Ok((head, arguments))
    }

    /// Constant proofs are classified by source metadata, not by unfolding
    /// theorem bodies. Parenthesized/tactic proofs do not implicitly acquire the
    /// pin's automatic `:= rfl` tag. Nonconstant reflexivity proofs retain the
    /// structural Eq.refl / rfl / Eq.symm cases from the pinned implementation.
    pub(in crate::source) fn dsimp_rfl_proof(
        &mut self,
        mut term: Typed,
        tagged: &std::collections::BTreeSet<Name>,
    ) -> Result<bool, NatDefinitionElabError> {
        loop {
            self.tick()?;
            if let ExprNode::Const { name, .. } = term.value.node() {
                return Ok(tagged.contains(name));
            }
            while let ExprNode::ForallE {
                body: type_body, ..
            } = term.type_.node()
            {
                self.tick()?;
                let ExprNode::Lam { body, .. } = term.value.node() else {
                    return Ok(false);
                };
                term = Typed {
                    value: body.clone(),
                    type_: type_body.clone(),
                };
            }
            if equality_target(&term.type_).is_none() {
                return Ok(false);
            }
            let (head, arguments) = self.dsimp_spine(&term.value)?;
            let ExprNode::Const { name, .. } = head.node() else {
                return Ok(false);
            };
            if arguments.len() == 2
                && (name == &Name::from_components(["Eq", "refl"])
                    || name == &Name::from_components(["rfl"]))
            {
                return Ok(true);
            }
            if name == &Name::from_components(["Eq", "symm"]) && arguments.len() == 4 {
                term.value = arguments[3].clone();
                continue;
            }
            return Ok(tagged.contains(name));
        }
    }

    /// Validate the whole user theorem with rigid parameters, never a lucky
    /// use-site specialization. Naked source `:= rfl` prepends the explicit
    /// defeq attribute in the pin (`Lean/DefEqAttrib.lean:33-35`,
    /// `isDefEqCareful`): try `Default` transparency first so `@[irreducible]`
    /// helpers like `Nat.modCore` do not blow past the step budget, and fall
    /// back to `SafeDefinitions` (`.all`) only if `Default` returns `false`.
    /// Generated-equation inference is a different API. Arbitrary local
    /// equality evidence does not enter this metadata path.
    pub(in crate::source) fn dsimp_generic_defeq(
        &mut self,
        type_: &Expr,
        levels: &[Name],
    ) -> Result<bool, NatDefinitionElabError> {
        self.dsimp_generic_defeq_careful(
            type_,
            levels,
            &[
                UnificationTransparency::Default,
                UnificationTransparency::SafeDefinitions,
            ],
        )
    }

    /// Generated-theorem inference compares the two sides at implicit
    /// transparency. As the pin's `withEqLhsRhs` does, opening the type's
    /// telescope still permits safe delta to expose its final equality.
    pub(in crate::source) fn dsimp_generic_defeq_at(
        &mut self,
        type_: &Expr,
        levels: &[Name],
        transparency: UnificationTransparency,
    ) -> Result<bool, NatDefinitionElabError> {
        self.dsimp_generic_defeq_careful(type_, levels, &[transparency])
    }

    fn dsimp_generic_defeq_careful(
        &mut self,
        type_: &Expr,
        levels: &[Name],
        transparencies: &[UnificationTransparency],
    ) -> Result<bool, NatDefinitionElabError> {
        let mut trial = self.rewrite_trial();
        let result = (|| {
            for level in levels {
                trial.tick()?;
                if !trial.level_params.contains(level) {
                    trial.level_params.push(level.clone());
                }
            }
            let mut target = type_.clone();
            loop {
                trial.tick()?;
                target = trial.whnf_with_transparency(
                    &target,
                    UnificationTransparency::SafeDefinitions,
                    false,
                )?;
                let ExprNode::ForallE {
                    binder_type,
                    body,
                    binder_info,
                    ..
                } = target.node()
                else {
                    break;
                };
                let mut local = trial.equality_local(binder_type.clone())?;
                local.binder_info = *binder_info;
                eliminate::add_local(&mut trial.txn.lctx, &local);
                target = trial.substitute(body, &Expr::fvar(local.id))?;
            }
            let Some((_, _, left, right)) = equality_target(&target) else {
                return Ok(false);
            };
            for &transparency in transparencies {
                let mut budget = UnificationBudget::new(trial.kernel);
                budget.transparency = transparency;
                budget.zeta_delta = false;
                if trial.proof_types_match_with_budget(&left, &right, budget)? {
                    return Ok(true);
                }
            }
            Ok(false)
        })();
        self.charge_rewrite_trial(&trial);
        result
    }

    /// Try at this exact node. The caller has already selected which children
    /// are eligible; a recursive rule search would violate that decision.
    pub(super) fn dsimp_rewrite(
        &mut self,
        target: &Expr,
        set: &DsimpSet<'_>,
        post: bool,
    ) -> Result<Expr, NatDefinitionElabError> {
        if set.rewrites.is_empty() {
            return Ok(target.clone());
        }
        let (by_head, unkeyed) = if post {
            (&set.rewrites_by_head, &set.unkeyed_rewrites)
        } else {
            (&set.pre_rewrites_by_head, &set.pre_unkeyed_rewrites)
        };
        if set.indexed && by_head.is_empty() && unkeyed.is_empty() {
            return Ok(target.clone());
        }
        if set.indexed && unkeyed.is_empty() {
            let mut head = target;
            while let ExprNode::App { f, .. } | ExprNode::MData { expr: f, .. } = head.node() {
                head = f;
            }
            if let ExprNode::Const { name, .. } = head.node()
                && !by_head.contains_key(name)
            {
                let table = crate::reducibility::table(&self.txn.env).map_err(|error| {
                    failure(SourceInferenceError::Unification(Box::new(
                        UnificationError::Reducibility(error),
                    )))
                })?;
                if !simp_key_unfolds(&self.txn.env, &table, name)
                    && !matches!(
                        self.txn.env.find(name),
                        Some(ConstantInfo::Rec(_) | ConstantInfo::Quot(_))
                    )
                {
                    return Ok(target.clone());
                }
            } else if matches!(
                head.node(),
                ExprNode::Sort { .. } | ExprNode::BVar { .. } | ExprNode::Lam { .. }
            ) || matches!(
                head.node(),
                ExprNode::FVar { id }
                    if self
                        .txn
                        .lctx
                        .find(id)
                        .is_none_or(|local| local.value.is_none())
            ) {
                return Ok(target.clone());
            }
        }
        let index = self.simp_root_index(target)?;
        let candidate_indices: Option<Vec<usize>> = if set.indexed
            && let Some(idx) = index.as_ref()
        {
            let mut candidates = Vec::new();
            for head in idx.head_keys() {
                if let Some(bucket) = by_head.get(head) {
                    candidates.extend_from_slice(bucket);
                }
            }
            candidates.extend_from_slice(unkeyed);
            if candidates.is_empty() {
                return Ok(target.clone());
            }
            candidates.sort_unstable();
            candidates.dedup();
            Some(candidates)
        } else {
            None
        };
        let count = candidate_indices
            .as_ref()
            .map_or(set.rewrites.len(), Vec::len);
        for slot in 0..count {
            let rule_index = candidate_indices.as_ref().map_or(slot, |list| list[slot]);
            let (rule, reflexive) = &set.rewrites[rule_index];
            if rule.post() != post
                || !self.simp_rule_admitted(rule, index.as_ref(), SimpKeySide::Rewrite)
            {
                continue;
            }
            if !post {
                let mut trial = self.rewrite_trial();
                let permitted = (|| {
                    let term = trial.selected_simp_term(rule)?;
                    trial.require_unconditional_pre_rule(&term.type_, rule.reverse())
                })();
                self.charge_rewrite_trial(&trial);
                permitted?;
            }
            if reflexive.get().is_none() {
                self.tick()?;
                let mut trial = self.rewrite_trial();
                let classified = trial.dsimp_reflexive_rule(rule, &set.tagged);
                self.charge_rewrite_trial(&trial);
                reflexive.set(Some(classified?));
            }
            if reflexive.get() != Some(true) {
                continue;
            }
            self.tick()?;
            let mut trial = self.rewrite_trial();
            let attempt = (|| {
                let term = trial.selected_simp_term(rule)?;
                let Some(found) =
                    trial.instantiate_dsimp_rule(term, target, rule.reverse(), rule.post())?
                else {
                    return Ok(None);
                };
                if !found.premises.is_empty() || !trial.rewrite_same(target, &found.occurrence)? {
                    return Err(error(TacticError::MalformedScript));
                }
                let (_, _, left, right) = equality_target(&found.rule.type_)
                    .ok_or_else(|| error(TacticError::ExpectedEquality))?;
                let replacement = if rule.reverse() { left } else { right };
                // Matching remains at the selected-rule policy. Only after a
                // tagged, admitted reflexivity rule matches may its replacement
                // use the attribute validator's stronger conversion policy.
                let mut budget = UnificationBudget::new(trial.kernel);
                budget.transparency = UnificationTransparency::SafeDefinitions;
                budget.zeta_delta = false;
                if !trial.proof_types_match_with_budget(target, &replacement, budget)? {
                    return Ok(None);
                }
                let replacement = trial.instantiate(&replacement)?;
                if trial.rewrite_same(target, &replacement)? {
                    return Ok(None);
                }
                Ok(Some(replacement))
            })();
            self.charge_rewrite_trial(&trial);
            match attempt? {
                Some(next) => {
                    *self = trial;
                    return Ok(next);
                }
                None => continue,
            }
        }
        Ok(target.clone())
    }
}

#[cfg(test)]
mod selection_tests {
    use super::*;
    use fln_env::constants::{ConstantVal, TheoremVal};
    use fln_env::environment::{DeclarationBudget, DeclarationCommitted};
    use fln_env::pmap::CollisionBudget;
    use fln_kernel::capability::{Published, admit};
    use fln_kernel::council::{Council, CouncilOutcome, convene};
    use fln_syntax::source::SourceInfo;

    fn n(label: &str) -> Name {
        Name::from_components(label.split('.'))
    }
    fn budget() -> Budget {
        Budget::for_stack_bytes(2 * 1024 * 1024)
    }
    fn publish(env: &Environment, decl: Declaration) -> Environment {
        let Outcome::Complete(admitted) = admit(env, decl, budget()) else {
            panic!("fixture admission must complete")
        };
        let CouncilOutcome::Agreed(checked) = convene(&Council::nobody_was_asked(), admitted)
        else {
            panic!("fixture must pass the kernel")
        };
        match checked.publish(
            DeclarationBudget::default(),
            CollisionBudget::default(),
            None,
        ) {
            Outcome::Complete(Published::Committed(DeclarationCommitted::Published(result))) => {
                result.environment
            }
            Outcome::Complete(Published::BlockCommitted(result)) => result.environment,
            other => panic!("fixture publication: {other:?}"),
        }
    }
    fn theorem(env: &Environment, label: &str, depth: usize) -> Environment {
        let u = Level::param(n("u"));
        let a = Expr::bvar(1).unwrap();
        let x = Expr::bvar(0).unwrap();
        let mut type_ = Expr::forall_e(
            n("A"),
            Expr::sort(u.clone()),
            Expr::forall_e(
                n("x"),
                Expr::bvar(0).unwrap(),
                app(
                    Expr::const_(n("Eq"), vec![u.clone()]),
                    [a.clone(), x.clone(), x.clone()],
                ),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        );
        let mut value = Expr::lam(
            n("A"),
            Expr::sort(u.clone()),
            Expr::lam(
                n("x"),
                Expr::bvar(0).unwrap(),
                app(Expr::const_(n("Eq.refl"), vec![u]), [a, x]),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        );
        for _ in 0..depth {
            type_ = Expr::forall_e(
                n("unused"),
                Expr::sort(Level::one()),
                type_,
                BinderInfo::Default,
            );
            value = Expr::lam(
                n("unused"),
                Expr::sort(Level::one()),
                value,
                BinderInfo::Default,
            );
        }
        publish(
            env,
            Declaration::Thm(TheoremVal {
                base: ConstantVal {
                    name: n(label),
                    level_params: vec![n("u")],
                    type_,
                },
                value,
                all: vec![n(label)],
            }),
        )
    }
    fn environment() -> Environment {
        publish(&Environment::new(), crate::seed::eq_seed_declaration())
    }
    fn args() -> Vec<Syntax> {
        let null = || Syntax::node(n("null"), vec![]);
        vec![
            Syntax::atom(SourceInfo::None, "dsimp"),
            Syntax::node(parser_kind(&["Tactic", "optConfig"]), vec![null()]),
            null(),
            null(),
            null(),
            null(),
        ]
    }
    fn registered(env: &Environment, origin: &str, proof: &str) -> Environment {
        scope::simp::register_imported_proof(env, &n(origin), &n(proof), 1000).unwrap()
    }

    #[test]
    fn tags_classify_the_selected_proof_not_its_attribute_origin() {
        let env = theorem(&theorem(&environment(), "origin", 0), "selected", 0);
        let env = registered(&env, "origin", "selected");
        let env = scope::simp::defeq::register_imported(&env, &n("origin")).unwrap();
        let mut ctx = Context::new(&env, budget());
        let arguments = args();
        let before = ctx.txn.clone();
        let start = ctx.next;
        assert!(ctx.dsimp_set(&arguments).unwrap().rewrites.is_empty());
        ctx.txn.budget = before.budget.clone();
        assert_eq!(ctx.txn, before);
        assert_eq!(ctx.next, start);
        let tagged = scope::simp::defeq::register_imported(&env, &n("selected")).unwrap();
        let mut ctx = Context::new(&tagged, budget());
        let set = ctx.dsimp_set(&arguments).unwrap();
        assert_eq!(set.rewrites.len(), 1);
        let (SimpRule::Global(entry), reflexive) = &set.rewrites[0] else {
            panic!("named proof")
        };
        assert_eq!(entry.declaration, n("origin"));
        assert_eq!(entry.proof, Some(n("selected")));
        assert_eq!(reflexive.get(), Some(true));
    }

    #[test]
    fn named_theorem_selection_does_not_reinfer_its_generic_telescope() {
        let mut charged = Vec::new();
        for depth in [0, 64] {
            let env = theorem(&environment(), "theorem", depth);
            let env = registered(&env, "theorem", "theorem");
            for tagged in [false, true] {
                let env = if tagged {
                    scope::simp::defeq::register_imported(&env, &n("theorem")).unwrap()
                } else {
                    env.clone()
                };
                let mut ctx = Context::new(&env, budget());
                let before = ctx.clone();
                let arguments = args();
                let set = ctx.dsimp_set(&arguments).unwrap();
                assert_eq!(set.rewrites.len(), usize::from(tagged));
                charged.push(
                    ctx.txn.budget.heartbeats_consumed - before.txn.budget.heartbeats_consumed,
                );
                ctx.txn.budget = before.txn.budget.clone();
                assert_eq!(ctx.txn, before.txn);
                assert_eq!(ctx.next, before.next);
                assert_eq!(ctx.instance_goals, before.instance_goals);
            }
        }
        assert_eq!(charged[0], charged[2]);
        assert_eq!(charged[1], charged[3]);
    }

    #[test]
    fn malformed_tag_journals_are_not_hidden_by_skipping_unselected_theorems() {
        let env = theorem(&environment(), "theorem", 0);
        let env = registered(&env, "theorem", "theorem");
        let env = scope::simp::defeq::register_imported(&env, &n("theorem")).unwrap();
        let damaged = env
            .push_extension_entry(&n("FrankenLean.sourceDefEq.v1"), vec![0])
            .unwrap();
        let arguments = args();
        let error = Context::new(&damaged, budget())
            .dsimp_set(&arguments)
            .err()
            .expect("bad metadata refuses");
        assert!(!backtrack::recoverable(&error));
        assert_eq!(
            Context::new(&env, budget())
                .dsimp_set(&arguments)
                .unwrap()
                .rewrites
                .len(),
            1
        );
    }

    #[test]
    fn named_selection_resource_stops_preserve_the_transaction_and_retry() {
        let env = theorem(&environment(), "theorem", 8);
        let env = registered(&env, "theorem", "theorem");
        let env = scope::simp::defeq::register_imported(&env, &n("theorem")).unwrap();
        let original = Context::new(&env, budget());
        let arguments = args();
        let mut full = original.clone();
        assert_eq!(full.dsimp_set(&arguments).unwrap().rewrites.len(), 1);
        let used = full.txn.budget.heartbeats_consumed;
        // ElabBudget uses zero for an unlimited heartbeat allowance.
        for allowance in 1..used {
            let mut limited = original.clone();
            limited.txn.budget.max_heartbeats = allowance;
            let error = limited
                .dsimp_set(&arguments)
                .err()
                .expect("bounded selection must stop");
            assert!(!backtrack::recoverable(&error), "{allowance}: {error:?}");
            limited.txn.budget = original.txn.budget.clone();
            assert_eq!(limited.txn, original.txn);
            assert_eq!(limited.next, original.next);
        }
        let mut retry = original.clone();
        assert_eq!(retry.dsimp_set(&arguments).unwrap().rewrites.len(), 1);
        assert_eq!(retry.txn.budget.heartbeats_consumed, used);
    }
}
