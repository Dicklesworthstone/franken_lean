//! The default conditional pre-simprocs, before branch congruence (vendored
//! `Lean/Meta/Tactic/Simp/BuiltinSimprocs/Core.lean:14-36`). Simplify the condition
//! with the same selected rules, then use `ite_cond_eq_true/false` or
//! `dite_cond_eq_true/false` to select a branch. Every result is an ordinary
//! equality proof checked with its enclosing declaration.
//!
//! Selected head definitions are exposed before looking for the conditional,
//! as the pin's `Simp.reduceStep` does before `simpStep`. This matters for
//! `simp [g, f]` when `g` calls `f` with recursive branches: searching for `g`
//! through both arguments of `f` first duplicates work exponentially. No
//! descendant rewrite is committed in a discarded branch. A symbolic condition leaves the existing
//! congruence path available, and `simp only` has no default simprocs.

use super::*;
use fln_env::constants::DefinitionVal;

/// Bound native-stack re-entry while simplifying nested conditions. Head
/// discovery is an optional bounded search; longer chains use ordinary simp.
const MAX_CONDITION_DEPTH: usize = 64;
const MAX_HEAD_REDUCTIONS: usize = 64;

#[derive(Clone, Default)]
pub(in crate::source::tactics::rewrite) struct Selections {
    pub(super) definitions: HashMap<Name, DefinitionVal>,
    pub(super) locals: HashMap<FVarId, Expr>,
}

struct Conditional {
    level: Level,
    type_: Expr,
    condition: Expr,
    dictionary: Expr,
    yes: Expr,
    no: Expr,
    dependent: bool,
}

fn constant(name: &str) -> Expr {
    Expr::const_(Name::from_components([name]), Vec::new())
}

fn truth(term: &Expr) -> Option<bool> {
    match term.node() {
        ExprNode::Const { name, levels } if levels.is_empty() => {
            if name == &Name::from_components(["True"]) {
                Some(true)
            } else if name == &Name::from_components(["False"]) {
                Some(false)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// The imported `ite`/`dite` shape, or the equivalent constant-motive recursor
/// this elaborator emits for a source `if`.
fn conditional(term: &Expr) -> Option<Conditional> {
    let (head, args) = simp_key_spine(term);
    let ExprNode::Const { name, levels } = head.node() else {
        return None;
    };
    let [level] = levels.as_slice() else {
        return None;
    };
    let [a, b, c, d, e] = args.as_slice() else {
        return None;
    };
    if name == &Name::from_components(["ite"]) || name == &Name::from_components(["dite"]) {
        return Some(Conditional {
            level: level.clone(),
            type_: (*a).clone(),
            condition: (*b).clone(),
            dictionary: (*c).clone(),
            yes: (*d).clone(),
            no: (*e).clone(),
            dependent: name == &Name::from_components(["dite"]),
        });
    }
    if name != &Name::from_components(["Decidable", "rec"])
        && name != &Name::from_components(["Decidable", "falseTrueCases"])
    {
        return None;
    }
    let ExprNode::Lam { body, .. } = b.node() else {
        return None;
    };
    if body.has_loose_bvar(0) {
        return None;
    }
    let type_ = body.subst_loose(0, &[Expr::sort(Level::zero())]).ok()?;
    Some(Conditional {
        level: level.clone(),
        type_,
        condition: (*a).clone(),
        dictionary: (*e).clone(),
        yes: (*d).clone(),
        no: (*c).clone(),
        dependent: true,
    })
}

impl Context {
    /// Run pre theorems and the conditional pre-step before normalization.
    /// Compare their shared preorder positions; at one node theorems precede
    /// the conditional procedure. Supported unconditional candidates do not discharge
    /// premises; a candidate in a discarded branch cannot commit ahead of the
    /// enclosing conditional, even with a higher theorem priority.
    pub(super) fn simp_pre_rewrite<T>(
        &mut self,
        rules: &[SimpRule<'_>],
        target: &Expr,
        try_rule: impl FnMut(&mut Self, &SimpRule<'_>) -> Result<SimpRewrite<T>, NatDefinitionElabError>,
    ) -> Result<Option<(usize, T)>, NatDefinitionElabError> {
        let ordered = rules
            .iter()
            .any(|rule| !rule.post() && !matches!(rule, SimpRule::Conditional { .. }));
        let index = if ordered {
            self.simp_visited_target_index(target)?
        } else {
            None
        };
        self.simp_first_rewrite(
            rules,
            ordered,
            None,
            |this, rule| {
                Ok(!rule.post()
                    && this.simp_rule_admitted(rule, index.as_ref(), SimpKeySide::Rewrite))
            },
            try_rule,
        )
    }

    /// Indexed variant of [`Self::simp_pre_rewrite`]: reuses the already-built
    /// `pre_index` and visits only the pre-theorems admitted by `pre_index` plus
    /// conditional rules (preserving `SetBoundary` group numbers and mapping the
    /// winning index back to `rules`) instead of scanning all ~2,000 rules.
    pub(super) fn simp_pre_rewrite_indexed<T>(
        &mut self,
        rules: &[SimpRule<'_>],
        post_index: Option<&PostRuleIndex>,
        pre_index: Option<&SimpTargetIndex>,
        target: &Expr,
        mut no_match: Option<&mut SimpNoMatchCache>,
        mut try_rule: impl FnMut(
            &mut Self,
            &SimpRule<'_>,
            Option<&mut SimpNoMatchCache>,
        ) -> Result<SimpRewrite<T>, NatDefinitionElabError>,
    ) -> Result<Option<(usize, T)>, NatDefinitionElabError> {
        let Some(pi) = post_index else {
            return self.simp_pre_rewrite(rules, target, |this, rule| {
                try_rule(this, rule, no_match.as_deref_mut())
            });
        };
        let mut active: Vec<(usize, SimpRule<'_>)> = Vec::new();
        for &(idx, ref key) in pi.pre_theorems.iter() {
            let admitted = match (pre_index, key) {
                (Some(index), Some(key)) => index.admits(key),
                _ => true,
            };
            if admitted {
                active.push((idx, rules[idx].clone()));
            }
        }
        let ordered = !active.is_empty();
        for (&idx, &(ite, dite)) in pi.conditional_rules.iter().zip(&pi.conditionals) {
            if self.simp_target_may_contain_conditional_cached(
                target,
                rules,
                Some(pi),
                ite,
                dite,
                no_match.as_deref_mut(),
            )? {
                active.push((idx, rules[idx].clone()));
            }
        }
        if active.is_empty() {
            return Ok(None);
        }
        active.sort_unstable_by_key(|(idx, _)| *idx);
        let mut compact: Vec<SimpRule<'_>> = Vec::with_capacity(active.len());
        let mut orig_indices: Vec<usize> = Vec::with_capacity(active.len());
        let mut current_group = 0usize;
        for (orig_idx, rule) in active {
            let group = pi.groups[orig_idx];
            while current_group < group {
                compact.push(SimpRule::SetBoundary(Arc::new(BTreeSet::new())));
                orig_indices.push(usize::MAX);
                current_group += 1;
            }
            compact.push(rule);
            orig_indices.push(orig_idx);
        }
        let hit = self.simp_first_rewrite(
            &compact,
            ordered,
            None,
            |this, rule| {
                Ok(!rule.post() && this.simp_rule_admitted(rule, pre_index, SimpKeySide::Rewrite))
            },
            |this, rule| try_rule(this, rule, no_match.as_deref_mut()),
        )?;
        Ok(hit.map(|(slot, value)| (orig_indices[slot], value)))
    }

    pub(in crate::source::tactics::rewrite) fn conditional_selections(
        &mut self,
        rules: &[SimpRule<'_>],
    ) -> Result<Selections, NatDefinitionElabError> {
        let mut selections = Selections {
            definitions: HashMap::new(),
            locals: HashMap::new(),
        };
        for rule in rules {
            if !self.simp_rule_may_unfold(rule) {
                continue;
            }
            match self.simp_unfold_selection_for_rule(rule)? {
                Some(unfold::Selection::Global(definition)) => {
                    selections
                        .definitions
                        .insert(definition.base.name.clone(), definition);
                }
                Some(unfold::Selection::Local(id, value)) => {
                    selections.locals.insert(id, value);
                }
                Some(unfold::Selection::Automatic(_)) | None => {}
            }
        }
        Ok(selections)
    }

    /// Expose just a node's head. Its arguments are borrowed unchanged: an
    /// unselected definition never unfolds, and no branch receives a rewrite.
    fn conditional_head(
        &mut self,
        original: &Expr,
        selections: &Selections,
    ) -> Result<(Option<Conditional>, bool), NatDefinitionElabError> {
        let mut term = original.clone();
        let mut changed = false;
        for _ in 0..MAX_HEAD_REDUCTIONS {
            self.tick()?;
            // Metadata is handled by visiting its child, retaining the wrapper.
            if matches!(term.node(), ExprNode::MData { .. }) {
                return Ok((None, changed));
            }
            if let Some(found) = conditional(&term) {
                return Ok((Some(found), changed));
            }
            let (head, _) = simp_key_spine(&term);
            // At this transparency a rigid ordinary constant or parameter
            // cannot expose a conditional. Avoid a WHNF query for every such
            // node of every default-simp target.
            let reduces = match head.node() {
                ExprNode::Const { name, .. } => matches!(
                    self.txn.env.find(name),
                    Some(ConstantInfo::Rec(_) | ConstantInfo::Quot(_))
                ),
                ExprNode::FVar { .. }
                | ExprNode::MVar { .. }
                | ExprNode::Sort { .. }
                | ExprNode::Lit { .. } => false,
                _ => true,
            };
            if reduces {
                let reduced = self.simp_beta_zeta(&term)?;
                if !self.rewrite_same(&term, &reduced)? {
                    term = reduced;
                    changed = true;
                    continue;
                }
            }
            let unfolded = match head.node() {
                ExprNode::Const { name, .. } => {
                    let Some(definition) = selections.definitions.get(name) else {
                        return Ok((None, changed));
                    };
                    self.unfold_simp_definition(&term, definition, self.simp_unfold_partial_app)?
                }
                ExprNode::FVar { id } => {
                    let Some(value) = selections.locals.get(id) else {
                        return Ok((None, changed));
                    };
                    let (_, arguments) = simp_key_spine(&term);
                    arguments.into_iter().fold(value.clone(), |function, arg| {
                        Expr::app(function, arg.clone())
                    })
                }
                _ => return Ok((None, changed)),
            };
            if self.rewrite_same(&term, &unfolded)? {
                return Ok((None, changed));
            }
            term = unfolded;
            changed = true;
        }
        Ok((None, changed))
    }

    /// The binder traversal must respect the same head reductions as the
    /// direct pre-step, or it could reopen a lambda in an erased argument.
    pub(in crate::source::tactics::rewrite) fn simp_conditional_head_exposed(
        &mut self,
        term: &Expr,
        selections: &Selections,
    ) -> Result<bool, NatDefinitionElabError> {
        Ok(self.conditional_head(term, selections)?.1)
    }

    /// Soundly checks whether `target` (including under binders, reducible
    /// abbreviations, local lets, or selected unfoldable definitions) can
    /// possibly expose an `ite`, `dite`, `Decidable.rec`, or
    /// `Decidable.falseTrueCases` head. Skipping `simp_conditional_evidence`
    /// and its binder walk when none is reachable avoids rebuilding
    /// `Selections` and unfolding unrelated definitions on every simp step.
    pub(super) fn simp_target_may_contain_conditional_cached(
        &mut self,
        target: &Expr,
        rules: &[SimpRule<'_>],
        post_index: Option<&PostRuleIndex>,
        ite: bool,
        dite: bool,
        mut no_match: Option<&mut SimpNoMatchCache>,
    ) -> Result<bool, NatDefinitionElabError> {
        let ground = !target.has_expr_mvar() && !target.has_level_mvar();
        if ground
            && let Some(cache) = no_match.as_deref()
            && let Some(cached) = cache.get_cond_scan(target, ite, dite)
        {
            return Ok(cached);
        }
        let result = self.simp_target_may_contain_conditional_core(
            target,
            rules,
            post_index,
            ite,
            dite,
            no_match.as_deref_mut(),
        )?;
        if ground && let Some(cache) = no_match {
            cache.insert_cond_scan(target, ite, dite, result);
        }
        Ok(result)
    }

    fn simp_target_may_contain_conditional_core(
        &mut self,
        target: &Expr,
        rules: &[SimpRule<'_>],
        post_index: Option<&PostRuleIndex>,
        ite: bool,
        dite: bool,
        no_match: Option<&mut SimpNoMatchCache>,
    ) -> Result<bool, NatDefinitionElabError> {
        const MAX_SCAN_NODES: usize = 4_096;
        let allow_ite = ite
            && self
                .txn
                .env
                .contains(&Name::from_components(["ite_cond_eq_true"]));
        let allow_dite = dite
            && self
                .txn
                .env
                .contains(&Name::from_components(["dite_cond_eq_true"]));
        if !allow_ite && !allow_dite {
            return Ok(false);
        }
        let matched_index = post_index.filter(|pi| pi.groups.len() == rules.len());
        if let Some(pi) = matched_index {
            if pi.has_auto_unfold {
                return Ok(true);
            }
        } else if rules
            .iter()
            .any(|rule| matches!(rule, SimpRule::AutoUnfold(_)))
        {
            return Ok(true);
        }
        let table = crate::reducibility::table(&self.txn.env).map_err(|error| {
            failure(SourceInferenceError::Unification(Box::new(
                UnificationError::Reducibility(error),
            )))
        })?;
        // Collect only the names of selected unfoldable definitions in O(|rules|)
        // without allocating `DefinitionVal` clones or running type inference.
        let owned_defs;
        let selected_defs: &FastSet<Name> = if let Some(pi) = matched_index {
            &pi.unfold_def_names
        } else {
            let mut defs: FastSet<Name> = FastSet::default();
            for rule in rules {
                match rule {
                    SimpRule::Global(entry) if entry.proof.is_none() && !entry.reverse => {
                        if let Some(ConstantInfo::Defn(def)) = self.txn.env.find(&entry.declaration)
                            && def.safety == DefinitionSafety::Safe
                        {
                            defs.insert(entry.declaration.clone());
                        }
                    }
                    SimpRule::Explicit(explicit) if !explicit.reverse => {
                        if let Some(name) = &explicit.global
                            && let Some(ConstantInfo::Defn(def)) = self.txn.env.find(name)
                            && def.safety == DefinitionSafety::Safe
                        {
                            defs.insert(name.clone());
                        } else if let Syntax::Ident { val, .. } = explicit.syntax
                            && self.txn.lctx.find_by_user_name(val).is_none()
                            && let Some(resolved) = self.resolve_source_name(val)?
                            && let Some(ConstantInfo::Defn(def)) = self.txn.env.find(&resolved)
                            && def.safety == DefinitionSafety::Safe
                        {
                            defs.insert(resolved);
                        }
                    }
                    _ => {}
                }
            }
            owned_defs = defs;
            &owned_defs
        };
        let ite_name = Name::from_components(["ite"]);
        let dite_name = Name::from_components(["dite"]);
        let dec_rec = Name::from_components(["Decidable", "rec"]);
        let dec_ftc = Name::from_components(["Decidable", "falseTrueCases"]);
        let mut visited_exprs: FastSet<usize> = FastSet::default();
        let mut expanded_defs: HashSet<Name> = HashSet::new();
        let mut expanded_locals: HashSet<FVarId> = HashSet::new();
        let mut retained: Vec<Expr> = Vec::new();
        let mut work: Vec<Expr> = vec![target.clone()];
        while let Some(term) = work.pop() {
            self.tick()?;
            if !visited_exprs.insert(term.allocation_identity()) {
                continue;
            }
            if !term.has_expr_mvar()
                && !term.has_level_mvar()
                && !term.has_loose_bvars()
                && no_match.as_deref().is_some_and(|cache| {
                    cache.has_cond_subexpr_absent(&term, allow_ite, allow_dite)
                })
            {
                continue;
            }
            if visited_exprs.len() > MAX_SCAN_NODES {
                return Ok(true);
            }
            match term.node() {
                ExprNode::Const { name, .. } => {
                    if (allow_ite && *name == ite_name)
                        || (allow_dite
                            && (*name == dite_name || *name == dec_rec || *name == dec_ftc))
                    {
                        return Ok(true);
                    }
                    if no_match.as_deref().is_some_and(|cache| {
                        cache.has_cond_const_absent(name, allow_ite, allow_dite)
                    }) {
                        retained.push(term);
                        continue;
                    }
                    let may_unfold = selected_defs.contains(name)
                        || simp_key_unfolds(&self.txn.env, &table, name)
                        || matches!(
                            table.get(name),
                            Some(crate::reducibility::Reducibility::Reducible)
                        );
                    if may_unfold
                        && expanded_defs.insert(name.clone())
                        && let Some(ConstantInfo::Defn(def)) = self.txn.env.find(name)
                        && def.safety == DefinitionSafety::Safe
                    {
                        work.push(def.value.clone());
                    }
                }
                ExprNode::FVar { id } => {
                    if expanded_locals.insert(id.clone())
                        && let Some(local) = self.txn.lctx.find(id)
                        && let Some(value) = &local.value
                    {
                        work.push(value.clone());
                    }
                }
                ExprNode::MVar { id } => {
                    if let Some(assigned) = self.txn.mvars.get_assigned_expr(id) {
                        work.push(assigned.clone());
                    }
                }
                ExprNode::App { .. } => {
                    let (app_head, app_args) = simp_key_spine(&term);
                    if let Some(proof_args) =
                        self.simp_application_proof_args(app_head, app_args.len())
                    {
                        for (arg, is_proof) in app_args.into_iter().zip(proof_args).rev() {
                            if !is_proof {
                                work.push(arg.clone());
                            }
                        }
                        work.push(app_head.clone());
                    } else {
                        work.extend(children(&term).into_iter().rev().flatten().cloned());
                    }
                }
                ExprNode::LetE {
                    non_dep: true,
                    type_,
                    body,
                    ..
                } if self.simp_arith_is_proof_type(type_, &[])
                    || (!type_.has_loose_bvars() && self.simp_known_proposition(type_)?) =>
                {
                    work.push(body.clone());
                    work.push(type_.clone());
                }
                _ => {
                    work.extend(children(&term).into_iter().rev().flatten().cloned());
                }
            }
            retained.push(term);
        }
        if let Some(cache) = no_match {
            for name in expanded_defs {
                cache.insert_cond_const_absent(name, allow_ite, allow_dite);
            }
            for expr in &retained {
                if !expr.has_expr_mvar() && !expr.has_level_mvar() && !expr.has_loose_bvars() {
                    cache.insert_cond_subexpr_absent(expr, allow_ite, allow_dite);
                }
            }
        }
        Ok(false)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn simp_conditional_evidence_indexed(
        &mut self,
        target: &Expr,
        rules: &[SimpRule<'_>],
        depth: usize,
        ite: bool,
        dite: bool,
        post_index: Option<&PostRuleIndex>,
        mut no_match: Option<&mut SimpNoMatchCache>,
        scope_id: usize,
    ) -> Result<Option<(Typed, Expr, usize)>, NatDefinitionElabError> {
        let reach_limit = self.simp_reach_limit.take();
        // The seed has no imported simproc proof lemmas. It keeps its existing
        // simplification semantics rather than manufacturing their authority.
        let allow_ite = ite
            && self
                .txn
                .env
                .contains(&Name::from_components(["ite_cond_eq_true"]));
        let allow_dite = dite
            && self
                .txn
                .env
                .contains(&Name::from_components(["dite_cond_eq_true"]));
        if !allow_ite && !allow_dite {
            return Ok(None);
        }
        let matched_index = post_index.filter(|pi| pi.groups.len() == rules.len());
        let owned_selections;
        let selections = match matched_index {
            Some(pi) => &*pi.conditional_selections,
            None => {
                owned_selections = self.conditional_selections(rules)?;
                &owned_selections
            }
        };
        let mut stack = vec![(target.clone(), false)];
        let mut seen = HashSet::new();
        let mut position = 0usize;
        while let Some((term, prefix_only)) = stack.pop() {
            self.tick()?;
            if !seen.insert((term.allocation_identity(), prefix_only)) {
                continue;
            }
            position += 1;
            if reach_limit.is_some_and(|limit| position > limit) {
                break;
            }
            // Binder-aware lifting opens these nodes under fresh locals; raw
            // bound variables must not escape into a condition's proof.
            if !term.has_loose_bvars() {
                let (found, exposed) = self.conditional_head(&term, selections)?;
                if let Some(found) = found
                    && ((found.dependent && allow_dite) || (!found.dependent && allow_ite))
                {
                    let can_cache = depth == 0
                        && reach_limit.is_none()
                        && !found.condition.has_expr_mvar()
                        && !found.condition.has_level_mvar();
                    if can_cache
                        && no_match.as_deref().is_some_and(|cache| {
                            cache.contains_cond_no_progress(
                                scope_id,
                                found.dependent,
                                &found.condition,
                            )
                        })
                    {
                        if exposed {
                            continue;
                        }
                    } else {
                        let cond_dep = found.dependent;
                        let cond_expr = found.condition.clone();
                        let original = self.rewrite_trial();
                        let evidence =
                            self.simp_conditional_node(&term, found, rules, depth, matched_index)?;
                        if let Some(evidence) = evidence {
                            return Ok(Some((evidence, term, position)));
                        }
                        self.restore_simp_trial(original);
                        if can_cache && let Some(cache) = no_match.as_deref_mut() {
                            cache.insert_cond_no_progress(scope_id, cond_dep, cond_expr);
                        }
                    }
                }
                // A selected head can discard its arguments entirely. If its
                // unfolding has no decidable conditional at the head, let the
                // ordinary unfolding expose its new children before visiting
                // them; never simplify a condition in an erased argument.
                if exposed {
                    continue;
                }
            }
            stack.extend(
                self.simp_pre_children(&term, prefix_only)
                    .into_iter()
                    .rev()
                    .map(|(child, prefix)| (child.clone(), prefix)),
            );
        }
        Ok(None)
    }

    fn simp_conditional_node(
        &mut self,
        original: &Expr,
        found: Conditional,
        rules: &[SimpRule<'_>],
        depth: usize,
        post_index: Option<&PostRuleIndex>,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        if depth >= MAX_CONDITION_DEPTH {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        let nested: Vec<_> = rules
            .iter()
            .map(|rule| match rule {
                SimpRule::Conditional { ite, dite, .. } => SimpRule::Conditional {
                    depth: depth + 1,
                    ite: *ite,
                    dite: *dite,
                },
                rule => rule.clone(),
            })
            .collect();
        let (condition, proof) =
            self.simp_expression_with_rules_indexed(&nested, &found.condition, post_index)?;
        let Some(yes) = truth(&condition) else {
            if !found.dependent
                && let Some(condition_proof) = proof
                && !self.rewrite_same(&found.condition, &condition)?
            {
                let lemma_name = Name::from_components(["ite_cond_congr"]);
                if self.txn.env.contains(&lemma_name) {
                    let before = self.rewrite_trial();
                    let before_eqs = self.equations.len();
                    let synthesized = if let Some(dec) = self.try_canonical_decidable(&condition)? {
                        Ok(Some(dec))
                    } else {
                        let dec_type = app(
                            Expr::const_(Name::from_components(["Decidable"]), Vec::new()),
                            [condition.clone()],
                        );
                        (|| {
                            let dec = self.instance_hole(dec_type)?;
                            self.resolve_instances(false)?;
                            self.flush(false)?;
                            if self.equations.len() != before_eqs {
                                return Ok(None);
                            }
                            let dec = self.instantiate(&dec)?;
                            if dec.has_expr_mvar() || dec.has_level_mvar() {
                                return Ok(None);
                            }
                            Ok(Some(dec))
                        })()
                    };
                    match synthesized {
                        Ok(Some(dec_c)) => {
                            let result = app(
                                Expr::const_(
                                    Name::from_components(["ite"]),
                                    vec![found.level.clone()],
                                ),
                                [
                                    found.type_.clone(),
                                    condition.clone(),
                                    dec_c.clone(),
                                    found.yes.clone(),
                                    found.no.clone(),
                                ],
                            );
                            let value = app(
                                Expr::const_(lemma_name, vec![found.level.clone()]),
                                [
                                    found.type_.clone(),
                                    found.condition,
                                    condition,
                                    found.dictionary,
                                    dec_c,
                                    found.yes,
                                    found.no,
                                    condition_proof,
                                ],
                            );
                            return Ok(Some(Typed {
                                value,
                                type_: equality::equation(
                                    found.level,
                                    found.type_,
                                    original.clone(),
                                    result,
                                ),
                            }));
                        }
                        Ok(None) => {
                            let spent = self.txn.budget.heartbeats_consumed;
                            *self = before;
                            self.txn.budget.heartbeats_consumed = spent;
                        }
                        Err(problem) if backtrack::recoverable(&problem) => {
                            let spent = self.txn.budget.heartbeats_consumed;
                            *self = before;
                            self.txn.budget.heartbeats_consumed = spent;
                        }
                        Err(problem) => return Err(problem),
                    }
                }
            }
            return Ok(None);
        };
        let condition_proof = proof.unwrap_or_else(|| {
            app(
                Expr::const_(Name::from_components(["Eq", "refl"]), vec![Level::one()]),
                [Expr::sort(Level::zero()), condition],
            )
        });
        let lemma = match (found.dependent, yes) {
            (false, true) => "ite_cond_eq_true",
            (false, false) => "ite_cond_eq_false",
            (true, true) => "dite_cond_eq_true",
            (true, false) => "dite_cond_eq_false",
        };
        // Refuse a malformed/incomplete imported environment rather than
        // constructing a reference to an absent proof declaration.
        let lemma_name = Name::from_components([lemma]);
        if !self.txn.env.contains(&lemma_name) {
            return Err(failure(SourceInferenceError::UnknownConstant(lemma_name)));
        }
        let branch = if yes {
            found.yes.clone()
        } else {
            found.no.clone()
        };
        let result = if found.dependent {
            let lemma = if yes { "of_eq_true" } else { "of_eq_false" };
            let name = Name::from_components([lemma]);
            if !self.txn.env.contains(&name) {
                return Err(failure(SourceInferenceError::UnknownConstant(name)));
            }
            let evidence = app(
                constant(lemma),
                [found.condition.clone(), condition_proof.clone()],
            );
            self.whnf_with_transparency(
                &Expr::app(branch, evidence),
                UnificationTransparency::None,
                false,
            )?
        } else {
            branch
        };
        let value = app(
            Expr::const_(lemma_name, vec![found.level.clone()]),
            [
                found.type_.clone(),
                found.condition,
                found.dictionary,
                found.yes,
                found.no,
                condition_proof,
            ],
        );
        Ok(Some(Typed {
            value,
            type_: equality::equation(found.level, found.type_, original.clone(), result),
        }))
    }
}
