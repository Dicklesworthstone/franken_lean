//! Applying registered `@[congr]` theorems during `simp` (mirroring
//! `Lean/Meta/Tactic/Simp/Main.lean`'s `tryUserCongr` / `simpAppUsingCongr`).
use super::*;

pub(super) enum CongrArgStrategy<'a, 'b> {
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
    fn decide_const_name(&self) -> Option<Name> {
        let pinned = Name::from_components(["Decidable", "decide"]);
        if self.txn.env.contains(&pinned) {
            return Some(pinned);
        }
        let seed = Name::from_components(["decide"]);
        self.txn.env.contains(&seed).then_some(seed)
    }

    pub(in crate::source::tactics) fn has_any_congr_theorems(&self) -> bool {
        !self.source_scope.congr_theorems.is_empty()
            || self
                .txn
                .env
                .extension(&crate::congr::journal_name())
                .is_some_and(|ext| !ext.is_empty())
            || self.decide_const_name().is_some()
            || self.txn.env.contains(&Name::from_components(["ite_congr"]))
            || self
                .txn
                .env
                .contains(&Name::from_components(["dite_congr"]))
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
            for stored in self.cached_congr_journal()?.iter() {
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
                    entries.push(stored.entry.clone());
                }
            }
        }
        for entry in &self.source_scope.congr_theorems {
            if self.txn.env.contains(&entry.theorem) && !entries.contains(entry) {
                entries.push(entry.clone());
            }
        }
        // Standard `@[congr]` theorems from `Init.SimpLemmas` for `ite`/`dite`,
        // ensuring `simp only` rewrites inside `if` conditions even when imported
        // `.olean`s do not carry the `congr` extension journal.
        for (thm, target_fn) in [("ite_congr", "ite"), ("dite_congr", "dite")] {
            let theorem = Name::from_components([thm]);
            let target_fn = Name::from_components([target_fn]);
            if self.txn.env.contains(&theorem)
                && self.txn.env.contains(&target_fn)
                && !entries.iter().any(|entry| entry.theorem == theorem)
            {
                entries.push(scope::congr::CongrEntry {
                    theorem,
                    target_fn,
                    arity: 5,
                    hypotheses_pos: Vec::new(),
                    priority: 1000,
                });
            }
        }
        Ok(entries)
    }

    /// Try one rewrite step on `current` using any registered `@[congr]`
    /// theorem (including built-in `decide` subsingleton-instance congruence).
    pub(super) fn simp_congr_theorem_expr_step(
        &mut self,
        current: &Expr,
        rules: &[SimpRule<'_>],
        post_index: Option<&PostRuleIndex>,
        no_match: Option<&mut SimpNoMatchCache>,
    ) -> Result<Option<(Expr, Expr)>, NatDefinitionElabError> {
        if !self.has_any_congr_theorems() || current.has_expr_mvar() || current.has_level_mvar() {
            return Ok(None);
        }
        let strategy = CongrArgStrategy::Simp { rules, post_index };
        let found = match self.simp_congr_theorem_expr(current, &strategy, no_match)? {
            Some(found) => Some(found),
            None => self
                .simp_congr_theorem_binder(current, &strategy)?
                .map(|evidence| (evidence, current.clone())),
        };
        let Some((evidence, occurrence)) = found else {
            return Ok(None);
        };
        let before = self.rewrite_trial();
        match self.conv_congr_arg_step(current, evidence, &occurrence, false, false) {
            Ok((next, step)) => Ok(Some((next, step))),
            Err(NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                TacticError::RewriteNoMatch,
            ))) => {
                self.restore_simp_trial(before);
                Ok(None)
            }
            Err(error) => Err(error),
        }
    }

    /// Try one rewrite step on `goal.target` using any registered `@[congr]`
    /// theorem whose target function matches a closed subterm of `goal.target`.
    pub(super) fn simp_congr_theorem_goal_step(
        &mut self,
        goal: &ProofGoal,
        rules: &[SimpRule<'_>],
        post_index: Option<&PostRuleIndex>,
        no_match: Option<&mut SimpNoMatchCache>,
    ) -> Result<Option<(ProofGoal, Expr)>, NatDefinitionElabError> {
        self.simp_congr_theorem_goal_with(
            goal,
            &CongrArgStrategy::Simp { rules, post_index },
            no_match,
        )
    }

    /// Orient a matched rewrite proof (`Eq` or `Iff`, optionally reversed) into
    /// a forward `Eq` proof suitable for `CongrArgStrategy::Direct`.
    pub(super) fn orient_congr_eq_rule(
        &mut self,
        rule: Typed,
        reverse: bool,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        let eq_rule = self.equivalence_rewrite_rule(rule)?;
        if !reverse {
            return Ok(Some(eq_rule));
        }
        let rule_type = self.whnf(&eq_rule.type_)?;
        let Some((u, alpha, from, to)) = equality_target(&rule_type) else {
            return Ok(None);
        };
        let from = self.instantiate(&from)?;
        let to = self.instantiate(&to)?;
        let alpha = self.instantiate(&alpha)?;
        let rule_value = self.instantiate(&eq_rule.value)?;
        let eq_symm_name = Name::from_components(["Eq", "symm"]);
        let symm_value = if self.txn.env.contains(&eq_symm_name) {
            app(
                Expr::const_(eq_symm_name, vec![u.clone()]),
                [alpha.clone(), from.clone(), to.clone(), rule_value],
            )
        } else {
            let eq_refl = app(
                Expr::const_(Name::from_components(["Eq", "refl"]), vec![u.clone()]),
                [alpha.clone(), from.clone()],
            );
            let symm_motive = Expr::lam(
                Name::from_components(["_x"]),
                alpha.clone(),
                Expr::lam(
                    Name::from_components(["_h"]),
                    equality::equation(
                        u.clone(),
                        alpha.clone(),
                        from.clone(),
                        Expr::bvar(0).expect("zero bvar"),
                    ),
                    equality::equation(
                        u.clone(),
                        alpha.clone(),
                        Expr::bvar(1).expect("one bvar"),
                        from.clone(),
                    ),
                    BinderInfo::Default,
                ),
                BinderInfo::Default,
            );
            app(
                Expr::const_(
                    Name::from_components(["Eq", "rec"]),
                    vec![Level::zero(), u.clone()],
                ),
                [
                    alpha.clone(),
                    from.clone(),
                    symm_motive,
                    eq_refl,
                    to.clone(),
                    rule_value,
                ],
            )
        };
        Ok(Some(Typed {
            value: symm_value,
            type_: equality::equation(u, alpha, to, from),
        }))
    }

    /// Try lifting a single pre-built equality proof `eq_rule` on `occurrence`
    /// through a registered `@[congr]` theorem or built-in `decide` congruence
    /// on expression `current`.
    pub(super) fn simp_congr_theorem_expr_with_eq_rule(
        &mut self,
        current: &Expr,
        occurrence: &Expr,
        eq_rule: &Typed,
    ) -> Result<Option<(Typed, Expr)>, NatDefinitionElabError> {
        if !self.has_any_congr_theorems() || current.has_expr_mvar() || current.has_level_mvar() {
            return Ok(None);
        }
        let strategy = CongrArgStrategy::Direct {
            occurrence,
            eq_rule,
        };
        match self.simp_congr_theorem_expr(current, &strategy, None)? {
            Some(found) => Ok(Some(found)),
            None => Ok(self
                .simp_congr_theorem_binder(current, &strategy)?
                .map(|evidence| (evidence, current.clone()))),
        }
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
            None,
        )
    }

    fn simp_congr_theorem_goal_with(
        &mut self,
        goal: &ProofGoal,
        strategy: &CongrArgStrategy<'_, '_>,
        no_match: Option<&mut SimpNoMatchCache>,
    ) -> Result<Option<(ProofGoal, Expr)>, NatDefinitionElabError> {
        if !self.has_any_congr_theorems() {
            return Ok(None);
        }
        self.txn.lctx = goal.lctx.clone();
        let target = self.instantiate(&goal.target)?;
        if target.has_expr_mvar() || target.has_level_mvar() {
            return Ok(None);
        }
        let found = match self.simp_congr_theorem_expr(&target, strategy, no_match)? {
            Some(found) => Some(found),
            None => self
                .simp_congr_theorem_binder(&target, strategy)?
                .map(|evidence| (evidence, target.clone())),
        };
        let Some((evidence, occurrence)) = found else {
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

    /// Fast pre-check before cloning a speculative trial to test `@[congr]`
    /// theorems on an opened binder body: returns `false` when `target` contains
    /// no closed application matching an active `@[congr]` theorem or `decide`.
    pub(super) fn has_open_congr_candidate(
        &mut self,
        target: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        if !self.has_any_congr_theorems() || target.has_expr_mvar() || target.has_level_mvar() {
            return Ok(false);
        }
        let entries = self.active_congr_theorems()?;
        let decidable_decide = Name::from_components(["Decidable", "decide"]);
        let plain_decide = Name::from_components(["decide"]);
        let has_decidable_decide = self.txn.env.contains(&decidable_decide);
        let has_plain_decide = self.txn.env.contains(&plain_decide);
        if entries.is_empty() && !has_decidable_decide && !has_plain_decide {
            return Ok(false);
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
                    if entries
                        .iter()
                        .any(|entry| entry.target_fn == *name && entry.arity == args.len())
                    {
                        return Ok(true);
                    }
                    if args.len() == 2
                        && ((has_decidable_decide && *name == decidable_decide)
                            || (has_plain_decide && *name == plain_decide))
                    {
                        return Ok(true);
                    }
                }
            }
            for child in self.simp_visited_children(sub).into_iter().rev() {
                pending.push(child);
            }
        }
        Ok(false)
    }

    /// Try registered `@[congr]` theorems (and built-in `decide` subsingleton
    /// congruence) on a closed expression `target` in the current local context
    /// (for example an opened binder body inside `binders.rs`).
    pub(super) fn simp_congr_theorem_open_expr(
        &mut self,
        target: &Expr,
        rules: &[SimpRule<'_>],
        post_index: Option<&PostRuleIndex>,
    ) -> Result<Option<(Typed, Expr)>, NatDefinitionElabError> {
        if !self.has_any_congr_theorems() || target.has_expr_mvar() || target.has_level_mvar() {
            return Ok(None);
        }
        self.simp_congr_theorem_expr(target, &CongrArgStrategy::Simp { rules, post_index }, None)
    }

    pub(super) fn simp_congr_theorem_expr(
        &mut self,
        target: &Expr,
        strategy: &CongrArgStrategy<'_, '_>,
        mut no_match: Option<&mut SimpNoMatchCache>,
    ) -> Result<Option<(Typed, Expr)>, NatDefinitionElabError> {
        let entries = self.active_congr_theorems()?;
        let decidable_decide = Name::from_components(["Decidable", "decide"]);
        let plain_decide = Name::from_components(["decide"]);
        let has_decidable_decide = self.txn.env.contains(&decidable_decide);
        let has_plain_decide = self.txn.env.contains(&plain_decide);
        if entries.is_empty() && !has_decidable_decide && !has_plain_decide {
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
                            if let Some(evidence) = self.try_congr_theorem_at_node(
                                entry,
                                sub,
                                strategy,
                                no_match.as_deref_mut(),
                            )? {
                                return Ok(Some((evidence, sub.clone())));
                            }
                        }
                    }
                    let is_decide = (has_decidable_decide && *name == decidable_decide)
                        || (has_plain_decide && *name == plain_decide);
                    if is_decide
                        && args.len() == 2
                        && let Some(evidence) = self.try_decide_congr_at_node(
                            name,
                            sub,
                            args[0],
                            args[1],
                            strategy,
                            no_match.as_deref_mut(),
                        )?
                    {
                        return Ok(Some((evidence, sub.clone())));
                    }
                }
            }
            for child in self.simp_visited_children(sub).into_iter().rev() {
                pending.push(child);
            }
        }
        Ok(None)
    }

    /// Built-in subsingleton-instance congruence for `@decide p inst`
    /// (mirroring `Lean/Meta/CongrTheorems.lean`'s `mkCongrSimpCore?` subsingleton
    /// parameter handling): simplify `p` to `p'` with `h : p = p'`, synthesize
    /// `inst' : Decidable p'`, and prove `@decide p inst = @decide p' inst'` using
    /// only `Eq.rec`, `Eq.refl`, `Decidable.rec`, and `False.rec`.
    fn try_decide_congr_at_node(
        &mut self,
        decide_name: &Name,
        sub: &Expr,
        prop_arg: &Expr,
        inst_arg: &Expr,
        strategy: &CongrArgStrategy<'_, '_>,
        no_match: Option<&mut SimpNoMatchCache>,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        if prop_arg.has_expr_mvar()
            || prop_arg.has_level_mvar()
            || inst_arg.has_expr_mvar()
            || inst_arg.has_level_mvar()
        {
            return Ok(None);
        }
        let decide_name = decide_name.clone();
        let decidable_name = Name::from_components(["Decidable"]);
        let false_true_cases = Name::from_components(["Decidable", "falseTrueCases"]);
        let dec_rec_name = if self.txn.env.contains(&false_true_cases) {
            false_true_cases
        } else {
            Name::from_components(["Decidable", "rec"])
        };
        let dec_is_false_name = Name::from_components(["Decidable", "isFalse"]);
        let dec_is_true_name = Name::from_components(["Decidable", "isTrue"]);
        let eq_name = Name::from_components(["Eq"]);
        let eq_rec_name = Name::from_components(["Eq", "rec"]);
        let eq_refl_name = Name::from_components(["Eq", "refl"]);
        let false_name = Name::from_components(["False"]);
        let false_rec_name = Name::from_components(["False", "rec"]);
        let bool_name = Name::from_components(["Bool"]);
        let not_name = Name::from_components(["Not"]);
        for req in [
            &decide_name,
            &decidable_name,
            &dec_rec_name,
            &dec_is_false_name,
            &dec_is_true_name,
            &eq_name,
            &eq_rec_name,
            &eq_refl_name,
            &false_name,
            &false_rec_name,
            &bool_name,
            &not_name,
        ] {
            if !self.txn.env.contains(req) {
                return Ok(None);
            }
        }
        let mut trial = self.rewrite_trial();
        let attempt = (|| -> Result<Option<Typed>, NatDefinitionElabError> {
            let rewritten = match strategy {
                CongrArgStrategy::Simp { rules, post_index } => {
                    trial.simp_congr_prop_chain(prop_arg, rules, *post_index, no_match)?
                }
                CongrArgStrategy::Direct {
                    occurrence,
                    eq_rule,
                } => trial.simp_congr_direct_arg_step(prop_arg, occurrence, eq_rule)?,
            };
            let Some((prop_next, h_eq)) = rewritten else {
                return Ok(None);
            };
            let prop_next = trial.instantiate(&prop_next)?;
            let h_eq = trial.instantiate(&h_eq)?;
            if prop_next.has_expr_mvar()
                || prop_next.has_level_mvar()
                || h_eq.has_expr_mvar()
                || h_eq.has_level_mvar()
            {
                return Ok(None);
            }
            let inst_next = if let Some(inst) = trial.try_canonical_decidable(&prop_next)? {
                inst
            } else {
                let dec_next = Expr::app(
                    Expr::const_(decidable_name.clone(), Vec::new()),
                    prop_next.clone(),
                );
                let inst_start = trial.instance_goals.len();
                let inst_next_hole = trial.instance_hole(dec_next)?;
                for step in [
                    trial.resolve_instances_from(inst_start, true, false),
                    trial.flush(false),
                ] {
                    if let Err(err) = step {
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
                }
                let inst_next = trial.instantiate(&inst_next_hole)?;
                if inst_next.has_expr_mvar() || inst_next.has_level_mvar() {
                    return Ok(None);
                }
                inst_next
            };
            let new_sub = app(
                Expr::const_(decide_name.clone(), Vec::new()),
                [prop_next.clone(), inst_next.clone()],
            );
            if trial.rewrite_same(sub, &new_sub)? {
                return Ok(None);
            }
            let prop_sort = Expr::sort(Level::zero());
            let bool_ty = Expr::const_(bool_name.clone(), Vec::new());
            let false_ty = Expr::const_(false_name.clone(), Vec::new());
            let dec_p = Expr::app(
                Expr::const_(decidable_name.clone(), Vec::new()),
                prop_arg.clone(),
            );
            let not_p = Expr::app(Expr::const_(not_name.clone(), Vec::new()), prop_arg.clone());
            let eq_bool = |a: Expr, b: Expr| {
                app(
                    Expr::const_(eq_name.clone(), vec![Level::one()]),
                    [bool_ty.clone(), a, b],
                )
            };
            let eq_dec = |a: Expr, b: Expr| {
                app(
                    Expr::const_(eq_name.clone(), vec![Level::one()]),
                    [dec_p.clone(), a, b],
                )
            };
            let decide_p = |i: Expr| {
                app(
                    Expr::const_(decide_name.clone(), Vec::new()),
                    [prop_arg.clone(), i],
                )
            };
            // Prove `∀ (ip : Decidable p), Eq.{1} (Decidable p) inst ip` via `Decidable.rec`.
            let ip_id = FVarId(trial.fresh_name()?);
            let ip_expr = Expr::fvar(ip_id.clone());
            let outer_i = FVarId(trial.fresh_name()?);
            let outer_motive = Expr::lam(
                Name::from_components(["i"]),
                dec_p.clone(),
                eq_dec(inst_arg.clone(), Expr::fvar(outer_i.clone()))
                    .abstract_fvar(&outer_i, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                BinderInfo::Default,
            );
            // Case `ip = isFalse hnp`
            let hnp_id = FVarId(trial.fresh_name()?);
            let hnp_expr = Expr::fvar(hnp_id.clone());
            let ip_f = app(
                Expr::const_(dec_is_false_name.clone(), Vec::new()),
                [prop_arg.clone(), hnp_expr.clone()],
            );
            let jf_id = FVarId(trial.fresh_name()?);
            let inner_motive_f = Expr::lam(
                Name::from_components(["j"]),
                dec_p.clone(),
                eq_dec(Expr::fvar(jf_id.clone()), ip_f.clone())
                    .abstract_fvar(&jf_id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                BinderInfo::Default,
            );
            let hnp2_id = FVarId(trial.fresh_name()?);
            let inst_f_refl = app(
                Expr::const_(eq_refl_name.clone(), vec![Level::one()]),
                [
                    dec_p.clone(),
                    app(
                        Expr::const_(dec_is_false_name.clone(), Vec::new()),
                        [prop_arg.clone(), Expr::fvar(hnp2_id.clone())],
                    ),
                ],
            );
            let case_ff = Expr::lam(
                Name::from_components(["hnp2"]),
                not_p.clone(),
                inst_f_refl
                    .abstract_fvar(&hnp2_id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                BinderInfo::Default,
            );
            let hp2_id = FVarId(trial.fresh_name()?);
            let inst_t_expr = app(
                Expr::const_(dec_is_true_name.clone(), Vec::new()),
                [prop_arg.clone(), Expr::fvar(hp2_id.clone())],
            );
            let false_motive_tf = Expr::lam(
                Name::anonymous(),
                false_ty.clone(),
                eq_dec(inst_t_expr, ip_f),
                BinderInfo::Default,
            );
            let case_tf = Expr::lam(
                Name::from_components(["hp2"]),
                prop_arg.clone(),
                app(
                    Expr::const_(false_rec_name.clone(), vec![Level::zero()]),
                    [
                        false_motive_tf,
                        Expr::app(hnp_expr, Expr::fvar(hp2_id.clone())),
                    ],
                )
                .abstract_fvar(&hp2_id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
                BinderInfo::Default,
            );
            let case_ip_false = Expr::lam(
                Name::from_components(["hnp"]),
                not_p.clone(),
                app(
                    Expr::const_(dec_rec_name.clone(), vec![Level::zero()]),
                    [
                        prop_arg.clone(),
                        inner_motive_f,
                        case_ff,
                        case_tf,
                        inst_arg.clone(),
                    ],
                )
                .abstract_fvar(&hnp_id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
                BinderInfo::Default,
            );
            // Case `ip = isTrue hp`
            let hp_id = FVarId(trial.fresh_name()?);
            let hp_expr = Expr::fvar(hp_id.clone());
            let ip_t = app(
                Expr::const_(dec_is_true_name.clone(), Vec::new()),
                [prop_arg.clone(), hp_expr.clone()],
            );
            let jt_id = FVarId(trial.fresh_name()?);
            let inner_motive_t = Expr::lam(
                Name::from_components(["j"]),
                dec_p.clone(),
                eq_dec(Expr::fvar(jt_id.clone()), ip_t.clone())
                    .abstract_fvar(&jt_id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                BinderInfo::Default,
            );
            let hnp3_id = FVarId(trial.fresh_name()?);
            let inst_f_expr = app(
                Expr::const_(dec_is_false_name.clone(), Vec::new()),
                [prop_arg.clone(), Expr::fvar(hnp3_id.clone())],
            );
            let false_motive_ft = Expr::lam(
                Name::anonymous(),
                false_ty,
                eq_dec(inst_f_expr, ip_t),
                BinderInfo::Default,
            );
            let case_ft = Expr::lam(
                Name::from_components(["hnp3"]),
                not_p,
                app(
                    Expr::const_(false_rec_name, vec![Level::zero()]),
                    [
                        false_motive_ft,
                        Expr::app(Expr::fvar(hnp3_id.clone()), hp_expr),
                    ],
                )
                .abstract_fvar(&hnp3_id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
                BinderInfo::Default,
            );
            let hp3_id = FVarId(trial.fresh_name()?);
            let inst_t_refl = app(
                Expr::const_(eq_refl_name.clone(), vec![Level::one()]),
                [
                    dec_p.clone(),
                    app(
                        Expr::const_(dec_is_true_name, Vec::new()),
                        [prop_arg.clone(), Expr::fvar(hp3_id.clone())],
                    ),
                ],
            );
            let case_tt = Expr::lam(
                Name::from_components(["hp3"]),
                prop_arg.clone(),
                inst_t_refl
                    .abstract_fvar(&hp3_id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                BinderInfo::Default,
            );
            let case_ip_true = Expr::lam(
                Name::from_components(["hp"]),
                prop_arg.clone(),
                app(
                    Expr::const_(dec_rec_name.clone(), vec![Level::zero()]),
                    [
                        prop_arg.clone(),
                        inner_motive_t,
                        case_ft,
                        case_tt,
                        inst_arg.clone(),
                    ],
                )
                .abstract_fvar(&hp_id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
                BinderInfo::Default,
            );
            let inst_eq_ip = app(
                Expr::const_(dec_rec_name, vec![Level::zero()]),
                [
                    prop_arg.clone(),
                    outer_motive,
                    case_ip_false,
                    case_ip_true,
                    ip_expr.clone(),
                ],
            );
            // Transport `@decide p inst = @decide p ip` along `inst_eq_ip`.
            let j_id = FVarId(trial.fresh_name()?);
            let eq_inst_j = eq_dec(inst_arg.clone(), Expr::fvar(j_id.clone()));
            let inner_eq_motive = Expr::lam(
                Name::from_components(["j"]),
                dec_p.clone(),
                Expr::lam(
                    Name::anonymous(),
                    eq_inst_j,
                    eq_bool(sub.clone(), decide_p(Expr::fvar(j_id.clone()))),
                    BinderInfo::Default,
                )
                .abstract_fvar(&j_id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
                BinderInfo::Default,
            );
            let refl_decide = app(
                Expr::const_(eq_refl_name, vec![Level::one()]),
                [bool_ty.clone(), sub.clone()],
            );
            let base_proof = Expr::lam(
                Name::from_components(["ip"]),
                dec_p.clone(),
                app(
                    Expr::const_(eq_rec_name.clone(), vec![Level::zero(), Level::one()]),
                    [
                        dec_p,
                        inst_arg.clone(),
                        inner_eq_motive,
                        refl_decide,
                        ip_expr,
                        inst_eq_ip,
                    ],
                )
                .abstract_fvar(&ip_id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
                BinderInfo::Default,
            );
            // Transport across `h_eq : p = p'` to `@decide p inst = @decide p' inst'`.
            let q_id = FVarId(trial.fresh_name()?);
            let q_expr = Expr::fvar(q_id.clone());
            let iq_id = FVarId(trial.fresh_name()?);
            let eq_p_q = app(
                Expr::const_(eq_name.clone(), vec![Level::one()]),
                [prop_sort.clone(), prop_arg.clone(), q_expr.clone()],
            );
            let decide_q_iq = app(
                Expr::const_(decide_name, Vec::new()),
                [q_expr.clone(), Expr::fvar(iq_id.clone())],
            );
            let forall_iq = Expr::forall_e(
                Name::from_components(["iq"]),
                Expr::app(Expr::const_(decidable_name, Vec::new()), q_expr),
                eq_bool(sub.clone(), decide_q_iq)
                    .abstract_fvar(&iq_id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                BinderInfo::Default,
            );
            let outer_eq_motive = Expr::lam(
                Name::from_components(["q"]),
                prop_sort.clone(),
                Expr::lam(Name::anonymous(), eq_p_q, forall_iq, BinderInfo::Default)
                    .abstract_fvar(&q_id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                BinderInfo::Default,
            );
            let final_proof = app(
                Expr::const_(eq_rec_name, vec![Level::zero(), Level::one()]),
                [
                    prop_sort,
                    prop_arg.clone(),
                    outer_eq_motive,
                    base_proof,
                    prop_next,
                    h_eq,
                    inst_next,
                ],
            );
            Ok(Some(Typed {
                value: final_proof,
                type_: eq_bool(sub.clone(), new_sub),
            }))
        })();
        self.charge_rewrite_trial(&trial);
        match attempt? {
            Some(evidence) => {
                self.adopt_congr_trial(trial);
                Ok(Some(evidence))
            }
            None => Ok(None),
        }
    }

    fn adopt_congr_trial(&mut self, trial: Self) {
        if let Some(uses) = trial.deprecated_uses.get(self.deprecated_uses.len()..) {
            self.deprecated_uses.extend_from_slice(uses);
        }
        self.simp_arg_lints = trial.simp_arg_lints;
        self.synth_instance_cache = trial.synth_instance_cache;
        self.next = self.next.max(trial.next);
    }

    fn ite_congr_has_standard_signature(&self) -> bool {
        let ite_congr_name = Name::from_components(["ite_congr"]);
        let Some(info) = self.txn.env.find(&ite_congr_name) else {
            return false;
        };
        let base = info.constant_val();
        if base.level_params.len() != 1 {
            return false;
        }
        let u = Level::param(base.level_params[0].clone());
        let mut cursor = &base.type_;
        for idx in 0..12 {
            let ExprNode::ForallE {
                body, binder_info, ..
            } = cursor.node()
            else {
                return false;
            };
            if idx == 8 && *binder_info != BinderInfo::InstImplicit {
                return false;
            }
            cursor = body;
        }
        let (head, args) = simp_key_spine(cursor);
        let ExprNode::Const { name, levels } = head.node() else {
            return false;
        };
        if *name != Name::from_components(["Eq"]) || *levels != [u.clone()] || args.len() != 3 {
            return false;
        }
        let is_bvar =
            |e: &Expr, idx: u32| matches!(e.node(), ExprNode::BVar { idx: k } if *k == idx);
        if !is_bvar(args[0], 11) {
            return false;
        }
        let ite_name = Name::from_components(["ite"]);
        let check_ite = |expr: &Expr, cond_idx: u32, dec_idx: u32, t_idx: u32, e_idx: u32| {
            let (h, a) = simp_key_spine(expr);
            matches!(
                h.node(),
                ExprNode::Const { name, levels } if *name == ite_name && *levels == [u.clone()]
            ) && a.len() == 5
                && is_bvar(a[0], 11)
                && is_bvar(a[1], cond_idx)
                && is_bvar(a[2], dec_idx)
                && is_bvar(a[3], t_idx)
                && is_bvar(a[4], e_idx)
        };
        check_ite(args[1], 10, 4, 8, 7) && check_ite(args[2], 9, 3, 6, 5)
    }

    /// Fast path for `ite_congr`: simplifies the condition (and branches) to a
    /// fixed point without speculative `unify_many_with` K1 checks when nothing
    /// changes, reuses the existing `Decidable` instance when the condition is
    /// unchanged, and synthesizes the new `Decidable` instance once via a
    /// scoped instance-goal slice when the condition changes.
    fn try_ite_congr_fast(
        &mut self,
        sub: &Expr,
        strategy: &CongrArgStrategy<'_, '_>,
        mut no_match: Option<&mut SimpNoMatchCache>,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        let (head, args) = simp_key_spine(sub);
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(None);
        };
        let ite_name = Name::from_components(["ite"]);
        if *name != ite_name || levels.len() != 1 || args.len() != 5 {
            return Ok(None);
        }
        let u = levels[0].clone();
        let [alpha, b, s, x, y] = [args[0], args[1], args[2], args[3], args[4]];
        for arg in [alpha, b, s, x, y] {
            if arg.has_loose_bvars() || arg.has_expr_mvar() || arg.has_level_mvar() {
                return Ok(None);
            }
        }
        let eq_name = Name::from_components(["Eq"]);
        let eq_refl_name = Name::from_components(["Eq", "refl"]);
        let not_name = Name::from_components(["Not"]);
        let decidable_name = Name::from_components(["Decidable"]);
        let ite_congr_name = Name::from_components(["ite_congr"]);
        for req in [
            &eq_name,
            &eq_refl_name,
            &not_name,
            &decidable_name,
            &ite_congr_name,
        ] {
            if !self.txn.env.contains(req) {
                return Ok(None);
            }
        }
        let mut trial = self.rewrite_trial();
        let attempt = (|| -> Result<Option<Typed>, NatDefinitionElabError> {
            let prop_sort = Expr::sort(Level::zero());
            let b_res = trial.simp_congr_arg_fixed_point(
                b,
                &Level::one(),
                &prop_sort,
                strategy,
                no_match.as_deref_mut(),
            )?;
            let b_changed = b_res.is_some();
            let (b_next, b_proof) = match b_res {
                Some((next, proof)) => (next, Some(proof)),
                None => (b.clone(), None),
            };
            let b_decided_const = matches!(strategy, CongrArgStrategy::Simp { .. })
                && b_changed
                && matches!(
                    b_next.node(),
                    ExprNode::Const { name, .. }
                        if *name == Name::from_components(["True"])
                            || *name == Name::from_components(["False"])
                );
            let x_res = if b_decided_const {
                None
            } else {
                trial.simp_congr_arg_fixed_point(x, &u, alpha, strategy, no_match.as_deref_mut())?
            };
            let y_res = if b_decided_const {
                None
            } else {
                trial.simp_congr_arg_fixed_point(y, &u, alpha, strategy, no_match)?
            };
            if !b_changed && x_res.is_none() && y_res.is_none() {
                return Ok(None);
            }
            let (x_next, x_proof) = match x_res {
                Some((next, proof)) => (next, Some(proof)),
                None => (x.clone(), None),
            };
            let (y_next, y_proof) = match y_res {
                Some((next, proof)) => (next, Some(proof)),
                None => (y.clone(), None),
            };
            let s_next = if b_changed {
                if let Some(inst_next) = trial.try_canonical_decidable(&b_next)? {
                    inst_next
                } else {
                    let dec_next = Expr::app(
                        Expr::const_(decidable_name.clone(), Vec::new()),
                        b_next.clone(),
                    );
                    let inst_start = trial.instance_goals.len();
                    let inst_hole = trial.instance_hole(dec_next)?;
                    if let Err(err) = trial.resolve_instances_from(inst_start, true, false) {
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
                    let inst_next = trial.instantiate(&inst_hole)?;
                    if inst_next.has_expr_mvar()
                        || inst_next.has_level_mvar()
                        || inst_next.has_loose_bvars()
                    {
                        return Ok(None);
                    }
                    inst_next
                }
            } else {
                s.clone()
            };
            let new_sub = app(
                Expr::const_(ite_name.clone(), vec![u.clone()]),
                [
                    alpha.clone(),
                    b_next.clone(),
                    s_next.clone(),
                    x_next.clone(),
                    y_next.clone(),
                ],
            );
            if trial.rewrite_same(sub, &new_sub)? {
                return Ok(None);
            }
            let h1 = b_proof.unwrap_or_else(|| {
                app(
                    Expr::const_(eq_refl_name.clone(), vec![Level::one()]),
                    [prop_sort, b.clone()],
                )
            });
            let eq_x = x_proof.unwrap_or_else(|| {
                app(
                    Expr::const_(eq_refl_name.clone(), vec![u.clone()]),
                    [alpha.clone(), x.clone()],
                )
            });
            let eq_y = y_proof.unwrap_or_else(|| {
                app(
                    Expr::const_(eq_refl_name.clone(), vec![u.clone()]),
                    [alpha.clone(), y.clone()],
                )
            });
            if h1.has_loose_bvars() || eq_x.has_loose_bvars() || eq_y.has_loose_bvars() {
                return Ok(None);
            }
            let h2 = Expr::lam(Name::anonymous(), b_next.clone(), eq_x, BinderInfo::Default);
            let not_b_next = Expr::app(Expr::const_(not_name, Vec::new()), b_next.clone());
            let h3 = Expr::lam(Name::anonymous(), not_b_next, eq_y, BinderInfo::Default);
            let proof = app(
                Expr::const_(ite_congr_name, vec![u.clone()]),
                [
                    alpha.clone(),
                    b.clone(),
                    b_next,
                    x.clone(),
                    y.clone(),
                    x_next,
                    y_next,
                    s.clone(),
                    s_next,
                    h1,
                    h2,
                    h3,
                ],
            );
            let ty = app(
                Expr::const_(eq_name, vec![u]),
                [alpha.clone(), sub.clone(), new_sub],
            );
            if proof.has_expr_mvar()
                || proof.has_level_mvar()
                || ty.has_expr_mvar()
                || ty.has_level_mvar()
            {
                return Ok(None);
            }
            Ok(Some(Typed {
                value: proof,
                type_: ty,
            }))
        })();
        self.charge_rewrite_trial(&trial);
        match attempt? {
            Some(evidence) => {
                self.adopt_congr_trial(trial);
                Ok(Some(evidence))
            }
            None => Ok(None),
        }
    }

    fn try_congr_theorem_at_node(
        &mut self,
        entry: &scope::congr::CongrEntry,
        sub: &Expr,
        strategy: &CongrArgStrategy<'_, '_>,
        mut no_match: Option<&mut SimpNoMatchCache>,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        if !self.txn.env.contains(&entry.theorem) {
            return Ok(None);
        }
        if entry.theorem == Name::from_components(["ite_congr"])
            && self.ite_congr_has_standard_signature()
        {
            return self.try_ite_congr_fast(sub, strategy, no_match);
        }
        let mut trial = self.rewrite_trial();
        let attempt = (|| -> Result<Option<Typed>, NatDefinitionElabError> {
            let inst_start = trial.instance_goals.len();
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
                        if hyp_is_iff {
                            trial.simp_congr_arg_fixed_point(
                                &x_lhs,
                                &Level::one(),
                                &Expr::sort(Level::zero()),
                                strategy,
                                no_match.as_deref_mut(),
                            )?
                        } else if let Some((ref level, ref alpha, _, _)) = eq_parts {
                            trial.simp_congr_arg_fixed_point(
                                &x_lhs,
                                level,
                                alpha,
                                strategy,
                                no_match.as_deref_mut(),
                            )?
                        } else {
                            match strategy {
                                CongrArgStrategy::Simp { rules, post_index } => trial
                                    .simp_congr_arg_step(
                                        &x_lhs,
                                        rules,
                                        *post_index,
                                        no_match.as_deref_mut(),
                                    )?,
                                CongrArgStrategy::Direct {
                                    occurrence,
                                    eq_rule,
                                } => {
                                    trial.simp_congr_direct_arg_step(&x_lhs, occurrence, eq_rule)?
                                }
                            }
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
                    if trial.txn.mvars.is_assigned(rhs_fn_id) {
                        trial.txn.lctx = saved_lctx;
                        return Ok(None);
                    }
                    if rhs_args.is_empty() {
                        // Non-dependent contextual hypothesis (e.g. `ite_congr`'s
                        // `h₂ : c → x = ?u` / `h₃ : ¬c → y = ?v`): `?u` lives in
                        // `saved_lctx` without taking `y_locals`, while `hyp_proof`
                        // abstracts over `y_locals`.
                        trial.txn.lctx = saved_lctx;
                        let rewritten = if !x_lhs.has_expr_mvar() && !x_lhs.has_level_mvar() {
                            if hyp_is_iff {
                                trial.simp_congr_arg_fixed_point(
                                    &x_lhs,
                                    &Level::one(),
                                    &Expr::sort(Level::zero()),
                                    strategy,
                                    no_match.as_deref_mut(),
                                )?
                            } else if let Some((ref level, ref alpha, _, _)) = eq_parts {
                                trial.simp_congr_arg_fixed_point(
                                    &x_lhs,
                                    level,
                                    alpha,
                                    strategy,
                                    no_match.as_deref_mut(),
                                )?
                            } else {
                                match strategy {
                                    CongrArgStrategy::Simp { rules, post_index } => trial
                                        .simp_congr_arg_step(
                                            &x_lhs,
                                            rules,
                                            *post_index,
                                            no_match.as_deref_mut(),
                                        )?,
                                    CongrArgStrategy::Direct {
                                        occurrence,
                                        eq_rule,
                                    } => trial
                                        .simp_congr_direct_arg_step(&x_lhs, occurrence, eq_rule)?,
                                }
                            }
                        } else {
                            None
                        };
                        let (rhs_val, mut hyp_proof) = if let Some((new_lhs, eq_proof)) = rewritten
                        {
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
                                    Expr::const_(
                                        Name::from_components(["Eq", "refl"]),
                                        vec![level],
                                    ),
                                    [alpha, x_lhs.clone()],
                                )
                            };
                            (x_lhs, proof)
                        };
                        for local in y_locals.iter().rev() {
                            let domain = trial.instantiate(&local.type_)?;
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
                        let mut budget = UnificationBudget::new(trial.kernel);
                        budget.transparency = UnificationTransparency::Default;
                        if let Err(err) = trial.txn.unify_many_with(
                            &[
                                (Expr::mvar(rhs_fn_id.clone()), rhs_val),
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
                        if rhs_args.len() != y_locals.len() {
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
            }
            if !any_changed {
                return Ok(None);
            }
            if let Err(err) = trial.resolve_instances_from(inst_start, true, false) {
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
                self.adopt_congr_trial(trial);
                Ok(Some(evidence))
            }
            None => Ok(None),
        }
    }

    fn simp_congr_arg_fixed_point(
        &mut self,
        arg: &Expr,
        eq_level: &Level,
        eq_type: &Expr,
        strategy: &CongrArgStrategy<'_, '_>,
        mut no_match: Option<&mut SimpNoMatchCache>,
    ) -> Result<Option<(Expr, Expr)>, NatDefinitionElabError> {
        let (rules, post_index) = match strategy {
            CongrArgStrategy::Direct {
                occurrence,
                eq_rule,
            } => return self.simp_congr_direct_arg_step(arg, occurrence, eq_rule),
            CongrArgStrategy::Simp { rules, post_index } => (*rules, *post_index),
        };
        let Some((mut current, mut proof)) =
            self.simp_congr_arg_step(arg, rules, post_index, no_match.as_deref_mut())?
        else {
            return Ok(None);
        };
        let eq_trans_name = Name::from_components(["Eq", "trans"]);
        if !self.txn.env.contains(&eq_trans_name) {
            return Ok(Some((current, proof)));
        }
        const MAX_CONGR_ARG_STEPS: usize = 64;
        let mut seen = vec![arg.clone(), current.clone()];
        for _ in 1..MAX_CONGR_ARG_STEPS {
            self.tick()?;
            let Some((next, step_proof)) =
                self.simp_congr_arg_step(&current, rules, post_index, no_match.as_deref_mut())?
            else {
                break;
            };
            let mut repeated = false;
            for prev in &seen {
                self.tick()?;
                if self.rewrite_same(prev, &next)? {
                    repeated = true;
                    break;
                }
            }
            if repeated {
                break;
            }
            proof = app(
                Expr::const_(eq_trans_name.clone(), vec![eq_level.clone()]),
                [
                    eq_type.clone(),
                    arg.clone(),
                    current,
                    next.clone(),
                    proof,
                    step_proof,
                ],
            );
            seen.push(next.clone());
            current = next;
        }
        Ok(Some((current, proof)))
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

    /// Simplify a `Prop` argument (such as the proposition inside `@decide p inst`)
    /// to normal form before synthesizing its new `Decidable` instance, chaining steps
    /// via `Eq.trans.{1} Prop` so intermediate non-decidable forms (e.g.
    /// `∀ j ≤ 0, P j` -> `∀ j, j = 0 → P j` -> `P 0`) reach a decidable normal form.
    fn simp_congr_prop_chain(
        &mut self,
        prop_arg: &Expr,
        rules: &[SimpRule<'_>],
        post_index: Option<&PostRuleIndex>,
        mut no_match: Option<&mut SimpNoMatchCache>,
    ) -> Result<Option<(Expr, Expr)>, NatDefinitionElabError> {
        let Some((mut current, mut proof)) =
            self.simp_congr_arg_step(prop_arg, rules, post_index, no_match.as_deref_mut())?
        else {
            return Ok(None);
        };
        let eq_trans_name = Name::from_components(["Eq", "trans"]);
        if !self.txn.env.contains(&eq_trans_name) {
            return Ok(Some((current, proof)));
        }
        let prop_sort = Expr::sort(Level::zero());
        let mut history = vec![prop_arg.clone(), current.clone()];
        for _ in 1..MAX_SIMPLIFICATION_STEPS {
            self.tick()?;
            let before = self.rewrite_trial();
            let Some((next, step_proof)) =
                self.simp_congr_arg_step(&current, rules, post_index, no_match.as_deref_mut())?
            else {
                self.restore_simp_trial(before);
                break;
            };
            let mut seen = false;
            for previous in &history {
                self.tick()?;
                if self.rewrite_same(previous, &next)? {
                    seen = true;
                    break;
                }
            }
            if seen {
                self.restore_simp_trial(before);
                break;
            }
            proof = app(
                Expr::const_(eq_trans_name.clone(), vec![Level::one()]),
                [
                    prop_sort.clone(),
                    prop_arg.clone(),
                    current,
                    next.clone(),
                    proof,
                    step_proof,
                ],
            );
            history.push(next.clone());
            current = next;
        }
        Ok(Some((current, proof)))
    }

    fn simp_congr_arg_step(
        &mut self,
        arg: &Expr,
        rules: &[SimpRule<'_>],
        post_index: Option<&PostRuleIndex>,
        no_match: Option<&mut SimpNoMatchCache>,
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
            match self.simp_post_node_first_expr_cached(
                arg,
                rules,
                rules,
                index,
                index.permute,
                no_match,
                0,
                None,
                false,
            )? {
                NodeFirstExpr::Matched(evidence, occurrence, reverse, _) => {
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
                }
                NodeFirstExpr::NoClosedMatch => {
                    self.restore_simp_trial(before);
                    if self
                        .simp_visited_target_index(arg)?
                        .is_none_or(|ti| ti.has_binder)
                    {
                        let binder_before = self.rewrite_trial();
                        match self.simp_post_node_first_binder(
                            arg,
                            rules,
                            rules,
                            index,
                            index.permute,
                        )? {
                            NodeFirstExpr::Matched(evidence, occurrence, reverse, _) => {
                                let evidence = self.equivalence_rewrite_rule(evidence)?;
                                match self.simp_occurrence_equality(
                                    arg,
                                    &occurrence,
                                    evidence,
                                    reverse,
                                ) {
                                    Ok((next, eq)) if !self.rewrite_same(arg, &next)? => {
                                        return Ok(Some((next, eq.value)));
                                    }
                                    Ok(_)
                                    | Err(NatDefinitionElabError::Inference(
                                        SourceInferenceError::Tactic(
                                            TacticError::RewriteNoMatch
                                            | TacticError::ApplyMismatch,
                                        ),
                                    )) => self.restore_simp_trial(binder_before),
                                    Err(error) => return Err(error),
                                }
                            }
                            NodeFirstExpr::NoClosedMatch => {
                                self.restore_simp_trial(binder_before);
                            }
                            NodeFirstExpr::FallbackFull => {
                                self.restore_simp_trial(binder_before);
                                run_fallback = true;
                            }
                        }
                    }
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
                    match self.simp_occurrence_equality(arg, &occurrence, evidence, reverse) {
                        Ok((next, eq)) if !self.rewrite_same(arg, &next)? => {
                            return Ok(Some((next, eq.value)));
                        }
                        Ok(_)
                        | Err(NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                            TacticError::RewriteNoMatch | TacticError::ApplyMismatch,
                        ))) => {}
                        Err(error) => return Err(error),
                    }
                }
                self.restore_simp_trial(before);
            }
        }
        // 4. Try post-order simprocs (`SimpRule::Simprocs`) and `+decide` (`SimpRule::Decide`)
        //    inside `@[congr]` / `decide` arguments (e.g. `Int.reduceLT` on `1 < 0` inside
        //    `decide (0 - 0 < -(2 ^ (0 - 1))) = false`).
        let proc_indices: Vec<usize> = match post_index {
            Some(index) => index.procedure_rules.clone(),
            None => (0..rules.len())
                .filter(|&i| matches!(rules[i], SimpRule::Simprocs(_)))
                .collect(),
        };
        for idx in proc_indices {
            let SimpRule::Simprocs(set) = rules[idx] else {
                continue;
            };
            let before = self.rewrite_trial();
            if let Some((evidence, occurrence)) = self.simp_procedure_evidence(arg, set)? {
                let evidence = self.equivalence_rewrite_rule(evidence)?;
                match self.simp_occurrence_equality(arg, &occurrence, evidence, false) {
                    Ok((next, eq)) if !self.rewrite_same(arg, &next)? => {
                        return Ok(Some((next, eq.value)));
                    }
                    Ok(_)
                    | Err(NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                        TacticError::RewriteNoMatch | TacticError::ApplyMismatch,
                    ))) => {}
                    Err(error) => return Err(error),
                }
            }
            self.restore_simp_trial(before);
        }
        let has_decide = match post_index {
            Some(index) => index.has_decide,
            None => rules.iter().any(|rule| matches!(rule, SimpRule::Decide)),
        };
        if has_decide {
            let before = self.rewrite_trial();
            if let Some((evidence, occurrence)) = self.simp_decide_evidence(arg)? {
                let evidence = self.equivalence_rewrite_rule(evidence)?;
                match self.simp_occurrence_equality(arg, &occurrence, evidence, false) {
                    Ok((next, eq)) if !self.rewrite_same(arg, &next)? => {
                        return Ok(Some((next, eq.value)));
                    }
                    Ok(_)
                    | Err(NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                        TacticError::RewriteNoMatch | TacticError::ApplyMismatch,
                    ))) => {}
                    Err(error) => return Err(error),
                }
            }
            self.restore_simp_trial(before);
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
