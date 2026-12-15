//! Selected-definition expansion and beta/zeta normalization on a shared DAG.
//! Only the named safe definition or local let is unfolded. Its actual body is
//! instantiated at each occurrence's universe arguments, never at guessed levels.

use super::*;
use fln_env::constants::{ConstantInfo, DefinitionVal};

#[derive(Clone)]
pub(super) enum Selection {
    Global(DefinitionVal),
    Local(FVarId, Expr),
    Automatic(Arc<AutoUnfold>),
}

pub(super) enum UnfoldResult {
    NotDefinition,
    Unchanged,
    Changed(Expr),
}

struct StructuralExpansion {
    call: Expr,
    expanded: Expr,
    // A stuck matcher already needed its equation to expose the right side.
    equation: Option<Typed>,
}

impl Context {
    pub(super) fn unfold_simp_rule(
        &mut self,
        rule: &SimpRule<'_>,
        target: &Expr,
    ) -> Result<UnfoldResult, NatDefinitionElabError> {
        // A `dsimproc`'s rewrite is definitional, as an unfolding is (`simproc.rs`).
        if let SimpRule::Simprocs(set) = rule {
            return self.simp_procedure_unfold(target, *set);
        }
        match self.simp_unfold_selection_for_rule(rule)? {
            Some(selection) => self.unfold_simp_selection(target, &selection),
            None => Ok(UnfoldResult::NotDefinition),
        }
    }

    /// Whether `simp_unfold_selection_for_rule` may select a definition for `rule`, or
    /// report its unknown constant. Deciding it charges nothing: a registered
    /// theorem and a local never unfold.
    pub(super) fn simp_rule_may_unfold(&self, rule: &SimpRule<'_>) -> bool {
        match rule {
            SimpRule::Explicit(_) | SimpRule::AutoUnfold(_) => true,
            SimpRule::Local(_)
            | SimpRule::Discharger(_)
            | SimpRule::Ac
            | SimpRule::Arith
            | SimpRule::Decide
            | SimpRule::Conditional { .. }
            | SimpRule::Simprocs(_)
            | SimpRule::SetBoundary(_) => false,
            SimpRule::Global(rule) => {
                rule.proof.is_none()
                    && match self.txn.env.find(&rule.declaration) {
                        Some(ConstantInfo::Defn(definition)) => {
                            definition.safety == DefinitionSafety::Safe && !rule.reverse
                        }
                        Some(_) => false,
                        None => true,
                    }
            }
        }
    }

    pub(super) fn simp_unfold_selection_for_rule(
        &mut self,
        rule: &SimpRule<'_>,
    ) -> Result<Option<Selection>, NatDefinitionElabError> {
        match rule {
            SimpRule::AutoUnfold(policy) => Ok(Some(Selection::Automatic(Arc::clone(policy)))),
            SimpRule::Explicit(rule) => {
                self.simp_unfold_selection_for_term(rule.syntax, rule.reverse)
            }
            SimpRule::Local(_)
            | SimpRule::Discharger(_)
            | SimpRule::Ac
            | SimpRule::Arith
            | SimpRule::Decide
            | SimpRule::Conditional { .. }
            | SimpRule::Simprocs(_)
            | SimpRule::SetBoundary(_) => Ok(None),
            SimpRule::Global(rule) => {
                self.tick()?;
                if rule.proof.is_some() {
                    return Ok(None);
                }
                match self.txn.env.find(&rule.declaration) {
                    Some(ConstantInfo::Defn(definition))
                        if definition.safety == DefinitionSafety::Safe && !rule.reverse =>
                    {
                        Ok(Some(Selection::Global(definition.clone())))
                    }
                    Some(_) => Ok(None),
                    None => Err(failure(SourceInferenceError::UnknownConstant(
                        rule.declaration.clone(),
                    ))),
                }
            }
        }
    }

    /// Selection respects local shadowing. A local proof/parameter with this
    /// name must not accidentally request expansion of a same-named global.
    /// Only a bare identifier is an unfolding request, as at the pin: `(f)` is a
    /// term rule (`simp_rule_global`).
    pub(super) fn unfold_simp_term(
        &mut self,
        syntax: &Syntax,
        reverse: bool,
        target: &Expr,
    ) -> Result<UnfoldResult, NatDefinitionElabError> {
        match self.simp_unfold_selection_for_term(syntax, reverse)? {
            Some(selection) => self.unfold_simp_selection(target, &selection),
            None => Ok(UnfoldResult::NotDefinition),
        }
    }

    pub(super) fn simp_unfold_selection_for_term(
        &mut self,
        syntax: &Syntax,
        reverse: bool,
    ) -> Result<Option<Selection>, NatDefinitionElabError> {
        self.tick()?;
        let resolved = match syntax {
            Syntax::Ident { val: name, .. } => {
                // The public IH remains a conditional parameter via a checked alias.
                // It was never an unfolding request. Avoid reconstructing its entire
                // dependent type just to rediscover that fact at every simp occurrence.
                if self.specialized_induction_rule(syntax)?.is_some() {
                    return Ok(None);
                }
                if self.txn.lctx.find_by_user_name(name).is_some() {
                    name.clone()
                } else {
                    self.resolve_source_name(name)?
                        .unwrap_or_else(|| name.clone())
                }
            }
            _ => match self.simp_cdot_function_alias(syntax)? {
                Some(name) => name,
                None => return Ok(None),
            },
        };
        let name = &resolved;
        let selection = if let Some(local) = self
            .txn
            .lctx
            .decls()
            .iter()
            .rev()
            .find(|l| &l.user_name == name)
            .cloned()
        {
            // A checked local theorem remains a rewrite rule even when its
            // evidence is held in a let. Treating it as an unfolding request
            // would never apply its equality to the goal (the goal need not
            // contain the proof variable at all).
            if let Some(sort) = self.known_type(&local.type_)?
                && !sort.has_expr_mvar()
                && !sort.has_level_mvar()
                && self.proof_types_match(&sort, &Expr::sort(Level::zero()))?
            {
                return Ok(None);
            }
            match &local.value {
                Some(value) => Selection::Local(local.id.clone(), value.clone()),
                None => return Ok(None),
            }
        } else {
            match self.txn.env.find(name) {
                Some(ConstantInfo::Defn(definition))
                    if definition.safety == DefinitionSafety::Safe =>
                {
                    let definition = definition.clone();
                    // A definition may contain theorem evidence just as a
                    // local let does. Selecting that proof rewrites its
                    // proposition; the goal need not contain the proof name.
                    if let Some(sort) = self.known_type(&definition.base.type_)?
                        && !sort.has_expr_mvar()
                        && !sort.has_level_mvar()
                        && self.proof_types_match(&sort, &Expr::sort(Level::zero()))?
                    {
                        return Ok(None);
                    }
                    Selection::Global(definition)
                }
                _ => return Ok(None),
            }
        };
        if reverse {
            return Err(error(TacticError::MalformedScript));
        }
        Ok(Some(selection))
    }

    fn unfold_simp_selection(
        &mut self,
        target: &Expr,
        selection: &Selection,
    ) -> Result<UnfoldResult, NatDefinitionElabError> {
        let result = self.simp_unfold_selected(target, Some(selection))?;
        // Unfolding normalizes every node it rebuilds, as the pin's simp beta- and
        // zeta-reduces. Removing a source ascription's `let` is not progress: the pin's
        // term has none, so `simp` on `(10 : USize) + 2 = x` makes no progress there.
        if self.simp_same_up_to_ascriptions(&result, target)? {
            Ok(UnfoldResult::Unchanged)
        } else {
            Ok(UnfoldResult::Changed(result))
        }
    }

    /// Equality after removing source ascriptions. This elaborator keeps `(e : T)` as
    /// `let _ : T := e; _` so the kernel checks the annotation; the pin's term has no `let`
    /// there. Its zeta reduction is therefore not progress: `dsimp only` on
    /// `(x : Nat) + 2 = 7`, or `simp` on `(10 : USize) + 2 = x`, makes none at the pin.
    pub(super) fn simp_same_up_to_ascriptions(
        &mut self,
        left: &Expr,
        right: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        if self.rewrite_same(left, right)? {
            return Ok(true);
        }
        let left = self.without_source_ascriptions(left)?;
        let right = self.without_source_ascriptions(right)?;
        self.rewrite_same(&left, &right)
    }

    /// `expr` with every `let _ : T := e; _` that a non-`show` ascription elaborates to
    /// replaced by `e`.
    pub(in crate::source) fn without_source_ascriptions(
        &mut self,
        root: &Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        let mut done: HashMap<usize, Expr> = HashMap::new();
        let mut retained = Vec::new();
        let mut work = vec![(root.clone(), false)];
        while let Some((term, exit)) = work.pop() {
            self.tick()?;
            let key = term.allocation_identity();
            if done.contains_key(&key) {
                continue;
            }
            if !exit {
                work.push((term.clone(), true));
                work.extend(
                    children(&term)
                        .into_iter()
                        .rev()
                        .flatten()
                        .map(|child| (child.clone(), false)),
                );
                continue;
            }
            let child = |term: &Expr| done[&term.allocation_identity()].clone();
            let rebuilt = match term.node() {
                ExprNode::LetE {
                    decl_name,
                    value,
                    body,
                    non_dep: false,
                    ..
                } if decl_name.is_anonymous()
                    && matches!(body.node(), ExprNode::BVar { idx: 0 }) =>
                {
                    child(value)
                }
                ExprNode::App { f, a } => {
                    let nf = child(f);
                    let na = child(a);
                    if nf.allocation_identity() == f.allocation_identity()
                        && na.allocation_identity() == a.allocation_identity()
                    {
                        term.clone()
                    } else {
                        Expr::app(nf, na)
                    }
                }
                ExprNode::Lam {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } => {
                    let nd = child(binder_type);
                    let nb = child(body);
                    if nd.allocation_identity() == binder_type.allocation_identity()
                        && nb.allocation_identity() == body.allocation_identity()
                    {
                        term.clone()
                    } else {
                        Expr::lam(binder_name.clone(), nd, nb, *binder_info)
                    }
                }
                ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } => {
                    let nd = child(binder_type);
                    let nb = child(body);
                    if nd.allocation_identity() == binder_type.allocation_identity()
                        && nb.allocation_identity() == body.allocation_identity()
                    {
                        term.clone()
                    } else {
                        Expr::forall_e(binder_name.clone(), nd, nb, *binder_info)
                    }
                }
                ExprNode::LetE {
                    decl_name,
                    type_,
                    value,
                    body,
                    non_dep,
                } => {
                    let nt = child(type_);
                    let nv = child(value);
                    let nb = child(body);
                    if nt.allocation_identity() == type_.allocation_identity()
                        && nv.allocation_identity() == value.allocation_identity()
                        && nb.allocation_identity() == body.allocation_identity()
                    {
                        term.clone()
                    } else {
                        Expr::let_e(decl_name.clone(), nt, nv, nb, *non_dep)
                    }
                }
                ExprNode::MData { data, expr } => {
                    let ne = child(expr);
                    if ne.allocation_identity() == expr.allocation_identity() {
                        term.clone()
                    } else {
                        Expr::mdata(data.clone(), ne)
                    }
                }
                ExprNode::Proj {
                    struct_name,
                    idx,
                    expr,
                } => {
                    let ne = child(expr);
                    if ne.allocation_identity() == expr.allocation_identity() {
                        term.clone()
                    } else {
                        Expr::proj(struct_name.clone(), *idx, ne)
                    }
                }
                _ => term.clone(),
            };
            done.insert(key, rebuilt);
            // Keep every visited term alive: an allocation identity must not be reused.
            retained.push(term);
        }
        Ok(done[&root.allocation_identity()].clone())
    }

    /// Whether the current context has any compiler-generated pattern-matrix alias
    /// `let`s (either named `matrix_aliases` or numeric match-column FVar `let`s).
    pub(in crate::source) fn has_matrix_aliases(&self) -> bool {
        !self.matrix_aliases.is_empty()
            || self.txn.lctx.decls().iter().any(|local| {
                local
                    .value
                    .as_ref()
                    .is_some_and(|v| matches!(v.node(), ExprNode::FVar { .. }))
                    && local.user_name.parent().is_anonymous()
                    && matches!(local.user_name.leaf_view(), LeafView::Num(_))
            })
    }

    fn is_matrix_alias_fvar(&self, id: &FVarId) -> bool {
        self.matrix_aliases.contains_key(id)
            || self.txn.lctx.find(id).is_some_and(|local| {
                local
                    .value
                    .as_ref()
                    .is_some_and(|v| matches!(v.node(), ExprNode::FVar { .. }))
                    && local.user_name.parent().is_anonymous()
                    && matches!(local.user_name.leaf_view(), LeafView::Num(_))
            })
    }

    /// Replace compiler-generated pattern-matrix aliases (`self.matrix_aliases` and
    /// numeric match-column FVar `let`s) with their underlying checked local column
    /// definitions, leaving all user-written `let` bindings untouched. At the pin a
    /// match branch renames the discriminant local rather than adding an alias `let`,
    /// so `simp` (`zetaDelta := false`) matches `ih` against the goal directly.
    pub(in crate::source) fn without_matrix_aliases(
        &mut self,
        root: &Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        if !root.has_fvar() || !self.has_matrix_aliases() {
            return Ok(root.clone());
        }
        let mut done: HashMap<usize, Expr> = HashMap::new();
        let mut retained = Vec::new();
        let mut work = vec![(root.clone(), false)];
        while let Some((term, exit)) = work.pop() {
            self.tick()?;
            let key = term.allocation_identity();
            if done.contains_key(&key) {
                continue;
            }
            if !term.has_fvar() {
                done.insert(key, term.clone());
                retained.push(term);
                continue;
            }
            if !exit {
                work.push((term.clone(), true));
                work.extend(
                    children(&term)
                        .into_iter()
                        .rev()
                        .flatten()
                        .map(|child| (child.clone(), false)),
                );
                continue;
            }
            let child = |term: &Expr| done[&term.allocation_identity()].clone();
            let rebuilt = match term.node() {
                ExprNode::FVar { id } if self.is_matrix_alias_fvar(id) => {
                    let mut current = term.clone();
                    let mut seen = HashSet::new();
                    while let ExprNode::FVar { id: cur_id } = current.node()
                        && self.is_matrix_alias_fvar(cur_id)
                        && seen.insert(cur_id.clone())
                        && let Some(value) = self
                            .txn
                            .lctx
                            .find(cur_id)
                            .and_then(|local| local.value.clone())
                    {
                        self.tick()?;
                        current = value;
                    }
                    current
                }
                ExprNode::App { f, a } => {
                    let nf = child(f);
                    let na = child(a);
                    if nf.allocation_identity() == f.allocation_identity()
                        && na.allocation_identity() == a.allocation_identity()
                    {
                        term.clone()
                    } else {
                        Expr::app(nf, na)
                    }
                }
                ExprNode::Lam {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } => {
                    let nd = child(binder_type);
                    let nb = child(body);
                    if nd.allocation_identity() == binder_type.allocation_identity()
                        && nb.allocation_identity() == body.allocation_identity()
                    {
                        term.clone()
                    } else {
                        Expr::lam(binder_name.clone(), nd, nb, *binder_info)
                    }
                }
                ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } => {
                    let nd = child(binder_type);
                    let nb = child(body);
                    if nd.allocation_identity() == binder_type.allocation_identity()
                        && nb.allocation_identity() == body.allocation_identity()
                    {
                        term.clone()
                    } else {
                        Expr::forall_e(binder_name.clone(), nd, nb, *binder_info)
                    }
                }
                ExprNode::LetE {
                    decl_name,
                    type_,
                    value,
                    body,
                    non_dep,
                } => {
                    let nt = child(type_);
                    let nv = child(value);
                    let nb = child(body);
                    if nt.allocation_identity() == type_.allocation_identity()
                        && nv.allocation_identity() == value.allocation_identity()
                        && nb.allocation_identity() == body.allocation_identity()
                    {
                        term.clone()
                    } else {
                        Expr::let_e(decl_name.clone(), nt, nv, nb, *non_dep)
                    }
                }
                ExprNode::MData { data, expr } => {
                    let ne = child(expr);
                    if ne.allocation_identity() == expr.allocation_identity() {
                        term.clone()
                    } else {
                        Expr::mdata(data.clone(), ne)
                    }
                }
                ExprNode::Proj {
                    struct_name,
                    idx,
                    expr,
                } => {
                    let ne = child(expr);
                    if ne.allocation_identity() == expr.allocation_identity() {
                        term.clone()
                    } else {
                        Expr::proj(struct_name.clone(), *idx, ne)
                    }
                }
                _ => term.clone(),
            };
            done.insert(key, rebuilt);
            retained.push(term);
        }
        Ok(done[&root.allocation_identity()].clone())
    }

    /// `target` beta-, zeta- and iota-reduced at every node, as the pin's simp reduces before
    /// rewriting (`Simp.Config.beta`, `zeta`, `iota`, `proj`), or `None` where that changes
    /// nothing but source ascriptions. This happened here only while unfolding a selected
    /// definition, so `simp only []` made no progress on `(fun z => z) x + 2 = y`.
    pub(super) fn simp_normalize(
        &mut self,
        target: &Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let result = if self.simp_reductions.is_some_and(|config| !config.zeta) {
            // Retained lets must be visited in their binder scope. In particular,
            // zetaUnused sees outer locals rather than raw loose de Bruijn indices.
            self.dsimp_normalize_retained_lets(target)?
        } else {
            self.simp_unfold_selected(target, None)?
        };
        if self.simp_same_up_to_ascriptions(&result, target)? {
            Ok(None)
        } else {
            Ok(Some(result))
        }
    }

    pub(super) fn simp_unfold_selected(
        &mut self,
        root: &Expr,
        selection: Option<&Selection>,
    ) -> Result<Expr, NatDefinitionElabError> {
        self.unfold_selected_recording(root, selection, None)
    }

    /// A structural unfolding need not be a conversion. Keep the original
    /// applications selected by the walk so that proof reconstruction visits
    /// neither an inner call nor a recursive call exposed by this step.
    pub(in crate::source::tactics) fn unfold_with_proof(
        &mut self,
        syntax: &Syntax,
        target: &Expr,
    ) -> Result<(Expr, bool, Option<Typed>), NatDefinitionElabError> {
        let Syntax::Ident { val, .. } = syntax else {
            return Err(error(TacticError::MalformedScript));
        };
        let selected = if self.txn.lctx.find_by_user_name(val).is_none()
            && let Some(name) = self.resolve_source_name(val)?
            && scope::structurally_recursive(&self.txn.env, &name)
        {
            self.simp_unfold_selection_for_term(syntax, false)?
        } else {
            None
        };
        let Some(Selection::Global(definition)) = &selected else {
            let (result, changed) =
                self.unfold_tactic_expression(std::slice::from_ref(syntax), target)?;
            return Ok((result, changed, None));
        };
        let name = &definition.base.name;
        let mut calls = Vec::new();
        let saved = std::mem::replace(&mut self.unfold_tactic, true);
        let result = self.unfold_selected_recording(target, selected.as_ref(), Some(&mut calls));
        self.unfold_tactic = saved;
        let result = result?;
        if self.simp_same_up_to_ascriptions(&result, target)? {
            return Ok((target.clone(), false, None));
        }
        if !matches!(
            self.kernel_conversion(target.clone(), result.clone(), true)?,
            coercions::Conversion::Refuted(_)
        ) {
            return Ok((result, true, None));
        }

        let original = self.instantiate(target)?;
        let alpha = self
            .known_type(&original)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let alpha = self.instantiate(&alpha)?;
        let level = self.sort_level_of(&alpha)?;
        let stuck = || error(TacticError::UnfoldStuckMatch(name.clone()));
        let mut current = original.clone();
        let mut proof = None;
        // Rebuild each motive from the original DAG. Searching the partially
        // unfolded target for equal terms would also rewrite occurrences
        // returned by an earlier reduction, e.g. f (f x) = f x.
        // A nested copy can share its allocation with an independent call.
        // Keep every selected root opaque until it is that root's turn.
        let mut slots: HashMap<_, _> = calls
            .iter()
            .map(|item| (item.call.allocation_identity(), item.call.clone()))
            .collect();
        let (scoped, closed): (Vec<_>, Vec<_>) = calls
            .into_iter()
            .partition(|item| item.call.has_loose_bvars());
        for item in closed.into_iter().chain(scoped) {
            self.tick()?;
            let StructuralExpansion {
                call,
                expanded,
                equation,
            } = item;
            let (next, step) = if call.has_loose_bvars() {
                // Binder congruence can cover several calls in one step.
                if self.coercion_kernel_eq(current.clone(), result.clone())? {
                    break;
                }
                let term = self.structural_unfold_rule(name)?.ok_or_else(stuck)?;
                self.unfold_binder_step(syntax, &current, term)?
                    .ok_or_else(stuck)?
            } else {
                if slots.len() > 1 && self.coercion_kernel_eq(call.clone(), expanded.clone())? {
                    continue;
                }
                let evidence = match equation {
                    Some(evidence) => evidence,
                    None => self.unfold_call_equation(name, &call)?,
                };
                let marker = FVarId(self.fresh_name()?);
                let key = call.allocation_identity();
                slots.insert(key, Expr::fvar(marker.clone()));
                let (template, _) = self.transform_subterms(target, |_, term| {
                    Ok(slots.get(&term.allocation_identity()).cloned())
                })?;
                slots.insert(key, expanded);
                self.conv_congr_arg_step_with_template(
                    &current,
                    evidence,
                    &call,
                    false,
                    true,
                    Some((marker, template)),
                )?
            };
            proof = Some(match proof {
                None => step,
                Some(previous) => self.conv_eq_trans(
                    &level,
                    &alpha,
                    [&original, &current, &next],
                    previous,
                    step,
                )?,
            });
            current = next;
        }
        // A partial rewrite cannot justify the requested target.
        if !self.coercion_kernel_eq(current, result.clone())? {
            return Err(stuck());
        }
        let evidence = Typed {
            type_: equality::equation(level, alpha, original, result.clone()),
            value: proof.ok_or_else(stuck)?,
        };
        Ok((result, true, Some(evidence)))
    }

    fn structural_expansion(
        &mut self,
        call: &Expr,
        definition: &DefinitionVal,
    ) -> Result<Option<StructuralExpansion>, NatDefinitionElabError> {
        let (expanded, equation) = match self.unfold_selected_definition(call, definition) {
            Ok(value) if value.allocation_identity() == call.allocation_identity() => {
                return Ok(None);
            }
            Ok(value) => (value, None),
            // With an unknown discriminant, expose the equation's actual
            // matcher. Leaving this call folded could make rfl succeed
            // after unfolding only the opposite side of an equality.
            Err(NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                TacticError::UnfoldStuckMatch(name),
            ))) if name == definition.base.name && !call.has_loose_bvars() => {
                let proof = self.unfold_call_equation(&name, call)?;
                let (_, _, _, rhs) = equality_target(&self.whnf(&proof.type_)?)
                    .ok_or_else(|| error(TacticError::UnfoldStuckMatch(name)))?;
                (self.instantiate(&rhs)?, Some(proof))
            }
            Err(problem) => return Err(problem),
        };
        Ok(Some(StructuralExpansion {
            call: call.clone(),
            expanded: self.simp_beta_zeta(&expanded)?,
            equation,
        }))
    }

    fn unfold_call_equation(
        &mut self,
        name: &Name,
        call: &Expr,
    ) -> Result<Typed, NatDefinitionElabError> {
        let stuck = || error(TacticError::UnfoldStuckMatch(name.clone()));
        let rule = self.structural_unfold_rule(name)?.ok_or_else(stuck)?;
        let matched = self
            .instantiate_rewrite_rule_occs(rule, call, false, false, &[], &RewriteOccs::All)?
            .ok_or_else(stuck)?;
        if !matched.premises.is_empty() || !self.rewrite_same(&matched.occurrence, call)? {
            return Err(stuck());
        }
        Ok(matched.rule)
    }

    // Open the binder with fresh locals and lift the pointwise equation
    // through the simplifier's existing forall_congr and funext proofs.
    fn unfold_binder_step(
        &mut self,
        syntax: &Syntax,
        current: &Expr,
        term: Typed,
    ) -> Result<Option<(Expr, Expr)>, NatDefinitionElabError> {
        let rule = SimpRule::Explicit(RewriteRule {
            syntax,
            reverse: false,
            post: true,
            global: None,
            occs: RewriteOccs::All,
            preelaborated: Some(Arc::new(PreelaboratedSimpRule {
                fvars: collect_expr_fvars(&[&term.value, &term.type_]),
                keys: [None, None],
                term,
            })),
        });
        let Some(step) = self.simp_binder_rule(current, &rule, &[])? else {
            return Ok(None);
        };
        Ok(equality_target(&step.type_).map(|(_, _, _, next)| (next, step.value)))
    }

    fn unfold_selected_recording(
        &mut self,
        root: &Expr,
        selection: Option<&Selection>,
        mut calls: Option<&mut Vec<StructuralExpansion>>,
    ) -> Result<Expr, NatDefinitionElabError> {
        enum UnfoldTask<'a> {
            Visit {
                term: &'a Expr,
                function_position: bool,
                scope_id: usize,
            },
            Finish {
                term: &'a Expr,
                function_position: bool,
                scope_id: usize,
                body_scope_id: usize,
            },
            EnterBinder {
                type_term: &'a Expr,
                outer_scope_id: usize,
            },
            ExitBinder,
        }
        let cache_key = |term: &Expr, function_position: bool, scope_id: usize| {
            (
                term.allocation_identity(),
                function_position,
                if term.has_loose_bvars() { scope_id } else { 0 },
            )
        };
        // A curried function prefix belongs to its enclosing application.
        // Unfolding it first can expose a lambda and lose the original
        // arguments' permission to instantiate a selected definition under
        // `-beta`. Standalone occurrences still need their own reduction.
        // Enclosing binder types are pushed onto `self.source_bvar_types` so
        // `source_structure_eta_iota` can eta-reduce single-constructor
        // structure matchers applied to loose `BVar`s beneath binders.
        let saved_bvars = self.source_bvar_types.len();
        let result = (|| -> Result<Expr, NatDefinitionElabError> {
            let mut done: HashMap<(usize, bool, usize), Expr> = HashMap::new();
            let mut next_scope_id = 0usize;
            let mut work = vec![UnfoldTask::Visit {
                term: root,
                function_position: false,
                scope_id: 0,
            }];
            while let Some(task) = work.pop() {
                self.tick()?;
                match task {
                    UnfoldTask::EnterBinder {
                        type_term,
                        outer_scope_id,
                    } => {
                        let ty = done[&cache_key(type_term, false, outer_scope_id)].clone();
                        self.source_bvar_types.push(ty);
                    }
                    UnfoldTask::ExitBinder => {
                        self.source_bvar_types.pop();
                    }
                    UnfoldTask::Visit {
                        term,
                        function_position,
                        scope_id,
                    } => {
                        let key = cache_key(term, function_position, scope_id);
                        if done.contains_key(&key) {
                            continue;
                        }
                        // Lean.Meta.unfold stops at a successful pre-rewrite.
                        // Do not enter its arguments even if it returns one.
                        if !function_position
                            && let Some(calls) = calls.as_deref_mut()
                            && let Some(Selection::Global(definition)) = selection
                            && let Some(item) = self.structural_expansion(term, definition)?
                        {
                            done.insert(key, item.expanded.clone());
                            calls.push(item);
                            continue;
                        }
                        match term.node() {
                            ExprNode::App { f, a } => {
                                work.push(UnfoldTask::Finish {
                                    term,
                                    function_position,
                                    scope_id,
                                    body_scope_id: scope_id,
                                });
                                work.push(UnfoldTask::Visit {
                                    term: a,
                                    function_position: false,
                                    scope_id,
                                });
                                work.push(UnfoldTask::Visit {
                                    term: f,
                                    function_position: true,
                                    scope_id,
                                });
                            }
                            ExprNode::Lam {
                                binder_type, body, ..
                            }
                            | ExprNode::ForallE {
                                binder_type, body, ..
                            } => {
                                next_scope_id += 1;
                                let body_scope_id = next_scope_id;
                                work.push(UnfoldTask::Finish {
                                    term,
                                    function_position,
                                    scope_id,
                                    body_scope_id,
                                });
                                work.push(UnfoldTask::ExitBinder);
                                work.push(UnfoldTask::Visit {
                                    term: body,
                                    function_position: false,
                                    scope_id: body_scope_id,
                                });
                                work.push(UnfoldTask::EnterBinder {
                                    type_term: binder_type,
                                    outer_scope_id: scope_id,
                                });
                                work.push(UnfoldTask::Visit {
                                    term: binder_type,
                                    function_position: false,
                                    scope_id,
                                });
                            }
                            ExprNode::LetE {
                                type_, value, body, ..
                            } => {
                                next_scope_id += 1;
                                let body_scope_id = next_scope_id;
                                work.push(UnfoldTask::Finish {
                                    term,
                                    function_position,
                                    scope_id,
                                    body_scope_id,
                                });
                                work.push(UnfoldTask::ExitBinder);
                                work.push(UnfoldTask::Visit {
                                    term: body,
                                    function_position: false,
                                    scope_id: body_scope_id,
                                });
                                work.push(UnfoldTask::EnterBinder {
                                    type_term: type_,
                                    outer_scope_id: scope_id,
                                });
                                work.push(UnfoldTask::Visit {
                                    term: value,
                                    function_position: false,
                                    scope_id,
                                });
                                work.push(UnfoldTask::Visit {
                                    term: type_,
                                    function_position: false,
                                    scope_id,
                                });
                            }
                            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                                work.push(UnfoldTask::Finish {
                                    term,
                                    function_position,
                                    scope_id,
                                    body_scope_id: scope_id,
                                });
                                work.push(UnfoldTask::Visit {
                                    term: expr,
                                    function_position: false,
                                    scope_id,
                                });
                            }
                            _ => {
                                work.push(UnfoldTask::Finish {
                                    term,
                                    function_position,
                                    scope_id,
                                    body_scope_id: scope_id,
                                });
                            }
                        }
                    }
                    UnfoldTask::Finish {
                        term,
                        function_position,
                        scope_id,
                        body_scope_id,
                    } => {
                        let key = cache_key(term, function_position, scope_id);
                        if done.contains_key(&key) {
                            continue;
                        }
                        let child = |term: &Expr, child_scope: usize| {
                            done[&cache_key(term, false, child_scope)].clone()
                        };
                        let rebuilt = match term.node() {
                            ExprNode::App { f, a } => Expr::app(
                                done[&cache_key(f, true, scope_id)].clone(),
                                child(a, scope_id),
                            ),
                            ExprNode::Lam {
                                binder_name,
                                binder_type,
                                body,
                                binder_info,
                            } => Expr::lam(
                                binder_name.clone(),
                                child(binder_type, scope_id),
                                child(body, body_scope_id),
                                *binder_info,
                            ),
                            ExprNode::ForallE {
                                binder_name,
                                binder_type,
                                body,
                                binder_info,
                            } => Expr::forall_e(
                                binder_name.clone(),
                                child(binder_type, scope_id),
                                child(body, body_scope_id),
                                *binder_info,
                            ),
                            ExprNode::LetE {
                                decl_name,
                                type_,
                                value,
                                body,
                                non_dep,
                            } => Expr::let_e(
                                decl_name.clone(),
                                child(type_, scope_id),
                                child(value, scope_id),
                                child(body, body_scope_id),
                                *non_dep,
                            ),
                            ExprNode::MData { data, expr } => {
                                Expr::mdata(data.clone(), child(expr, scope_id))
                            }
                            ExprNode::Proj {
                                struct_name,
                                idx,
                                expr,
                            } => Expr::proj(struct_name.clone(), *idx, child(expr, scope_id)),
                            ExprNode::FVar { id } => match selection {
                                Some(Selection::Local(selected, value)) if selected == id => {
                                    value.clone()
                                }
                                _ => term.clone(),
                            },
                            _ => term.clone(),
                        };
                        let rebuilt = match selection {
                            _ if function_position => rebuilt,
                            _ if calls.is_some() => rebuilt,
                            Some(Selection::Global(definition)) if self.unfold_tactic => {
                                self.unfold_selected_definition(&rebuilt, definition)?
                            }
                            Some(Selection::Global(definition)) => self.unfold_simp_definition(
                                &rebuilt,
                                definition,
                                self.simp_unfold_partial_app,
                            )?,
                            Some(Selection::Automatic(policy)) => {
                                self.simp_auto_unfold_head(&rebuilt, policy)?
                            }
                            _ => rebuilt,
                        };
                        // Metadata already on `term` is kept, as the pin's `Simp.visit` keeps it
                        // (`mkMData m r.expr`): its child is already reduced, and reducing the node again
                        // would only strip the annotation (such as `borrowed` from `Nat.add`'s `@&` binder).
                        // When unfolding a definition just produced a fresh `MData` wrapper (e.g. a compiled
                        // match's `split_info`), its body has not been reduced yet and must still normalize.
                        let normalized = if function_position
                            || (matches!(term.node(), ExprNode::MData { .. })
                                && matches!(rebuilt.node(), ExprNode::MData { .. }))
                        {
                            rebuilt
                        } else {
                            self.simp_beta_zeta(&rebuilt)?
                        };
                        // Different occurrence roles must not split an unchanged shared
                        // DAG. Compare with metered pair memoization, then reuse the node.
                        let normalized = if let Some(other) =
                            done.get(&(key.0, !key.1, key.2)).cloned()
                            && self.rewrite_same(&normalized, &other)?
                        {
                            other
                        } else {
                            normalized
                        };
                        done.insert(key, normalized);
                    }
                }
            }
            Ok(done
                .remove(&cache_key(root, false, 0))
                .expect("selected unfolding finishes the root"))
        })();
        self.source_bvar_types.truncate(saved_bvars);
        result
    }

    /// No head delta: selected definitions remain under the simp set's control.
    /// Constructor demands use full reducible WHNF, as in the pin's simp meta
    /// configuration, without broadening local-let or reduction controls.
    /// Mirrors `Simp.reduceProjFn?` (`Lean/Meta/Tactic/Simp/Rewrite.lean`) when
    /// `proj` reduction is enabled: non-class structure projection functions
    /// (such as `Prod.fst (Prod.mk a b)` / `Prod.snd (Prod.mk a b)`) reduce
    /// when applied to their constructor, matching `dsimp_post`.
    pub(super) fn simp_beta_zeta(&mut self, root: &Expr) -> Result<Expr, NatDefinitionElabError> {
        self.with_simp_reduction_config(|this| {
            let mut current =
                this.reduce_source_core(root, UnificationTransparency::Abbreviations, false)?;
            if this.simp_reductions.is_some_and(|config| !config.proj) {
                return Ok(current);
            }
            loop {
                this.tick()?;
                let Some(next) = this.simp_reduce_proj_fn(&current)? else {
                    return Ok(current);
                };
                current =
                    this.reduce_source_core(&next, UnificationTransparency::Abbreviations, false)?;
            }
        })
    }

    fn simp_reduce_proj_fn(&mut self, term: &Expr) -> Result<Option<Expr>, NatDefinitionElabError> {
        let (head, arguments) = self.dsimp_spine(term)?;
        let ExprNode::Const { name, .. } = head.node() else {
            return Ok(None);
        };
        let Some(ConstantInfo::Defn(definition)) = self.txn.env.find(name).cloned() else {
            return Ok(None);
        };
        let environment = self.txn.env.clone();
        let Some(projection) =
            crate::records::projection::generated_projection(&environment, &definition, || {
                self.tick()
            })?
        else {
            return Ok(None);
        };
        let Some(receiver) = arguments.get(projection.parameters) else {
            return Ok(None);
        };
        if self.instance_registry()?.is_class(&projection.structure) {
            return Ok(None);
        }
        let receiver = if receiver.has_loose_bvars() {
            self.reduce_source_core(receiver, UnificationTransparency::Abbreviations, false)?
        } else {
            self.whnf_with_transparency(receiver, UnificationTransparency::Instances, false)?
        };
        let (receiver_head, mut receiver_args) = self.dsimp_spine(&receiver)?;
        receiver_args.reverse();
        let Some(field) = crate::records::constructor_field(
            &environment,
            &projection.structure,
            projection.index,
            &receiver_head,
            &receiver_args,
        ) else {
            return Ok(None);
        };
        Ok(Some(
            arguments
                .iter()
                .skip(projection.parameters + 1)
                .cloned()
                .fold(field, Expr::app),
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unfolding_selects_only_the_requested_global_even_below_binders() {
        let name = Name::from_components(["selected"]);
        let other = Name::from_components(["unselected"]);
        let ty = Expr::sort(Level::one());
        let body = Expr::lam(
            Name::anonymous(),
            ty.clone(),
            Expr::bvar(0).unwrap(),
            BinderInfo::Default,
        );
        let definition = DefinitionVal {
            base: ConstantVal {
                name: name.clone(),
                level_params: Vec::new(),
                type_: Expr::forall_e(
                    Name::anonymous(),
                    ty.clone(),
                    ty.clone(),
                    BinderInfo::Default,
                ),
            },
            value: body,
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Safe,
            all: vec![name.clone()],
        };
        let selected = Expr::const_(name, Vec::new());
        let untouched = Expr::const_(other, Vec::new());
        let input = Expr::lam(
            Name::anonymous(),
            ty.clone(),
            Expr::app(
                untouched.clone(),
                Expr::app(selected, Expr::bvar(0).unwrap()),
            ),
            BinderInfo::Default,
        );
        let expected = Expr::lam(
            Name::anonymous(),
            ty,
            Expr::app(untouched, Expr::bvar(0).unwrap()),
            BinderInfo::Default,
        );
        let mut ctx = Context::new(&Environment::new(), Budget::for_stack_bytes(1024 * 1024));
        assert_eq!(
            ctx.simp_unfold_selected(&input, Some(&Selection::Global(definition)))
                .unwrap(),
            expected
        );
    }

    #[test]
    fn selected_local_unfolding_preserves_shared_dags_and_respects_work_limits() {
        let id = FVarId(Name::from_components(["selected"]));
        let value = Expr::sort(Level::zero());
        let mut input = Expr::fvar(id.clone());
        for _ in 0..40 {
            input = Expr::app(input.clone(), input);
        }
        let selection = Selection::Local(id, value);
        let mut ctx = Context::new(&Environment::new(), Budget::for_stack_bytes(1024 * 1024));
        let mut output = ctx.simp_unfold_selected(&input, Some(&selection)).unwrap();
        for _ in 0..40 {
            let ExprNode::App { f, a } = output.node() else {
                panic!("application retained");
            };
            assert_eq!(f.allocation_identity(), a.allocation_identity());
            output = f.clone();
        }
        ctx.txn.budget.max_heartbeats = 1;
        assert!(matches!(
            ctx.simp_unfold_selected(&input, Some(&selection)),
            Err(NatDefinitionElabError::Inference(
                SourceInferenceError::ResourceLimit
            ))
        ));
    }
}
