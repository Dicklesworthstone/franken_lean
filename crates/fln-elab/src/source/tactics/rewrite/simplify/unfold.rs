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

#[derive(Default)]
pub(super) struct NormCleanCache {
    entries: HashSet<(usize, bool)>,
    retained: Vec<Expr>,
}

impl NormCleanCache {
    pub(super) fn contains(&self, expr: &Expr, function_position: bool) -> bool {
        let id = expr.allocation_identity();
        self.entries.contains(&(id, function_position))
            || (function_position && self.entries.contains(&(id, false)))
    }

    pub(super) fn insert(&mut self, expr: &Expr, function_position: bool) {
        if self.entries.len() < 16_384
            && self
                .entries
                .insert((expr.allocation_identity(), function_position))
        {
            self.retained.push(expr.clone());
        }
    }

    pub(super) fn clear(&mut self) {
        self.entries.clear();
        self.retained.clear();
    }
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
            SimpRule::Explicit(rule) => rule.preelaborated.is_none(),
            SimpRule::AutoUnfold(_) => true,
            SimpRule::Local(_)
            | SimpRule::Discharger(_)
            | SimpRule::LocalAssumption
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
                if rule.preelaborated.is_some() {
                    Ok(None)
                } else {
                    self.simp_unfold_selection_for_term(rule.syntax, rule.reverse)
                }
            }
            SimpRule::Local(_)
            | SimpRule::Discharger(_)
            | SimpRule::LocalAssumption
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
        self.rewrite_same_up_to_ascriptions(left, right)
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

    /// Follow compiler-generated pattern-matrix alias `let`s (never user-written
    /// `let`s) to their underlying local variable identity.
    pub(in crate::source) fn resolve_matrix_alias_fvar(&self, id: &FVarId) -> FVarId {
        if !self.has_matrix_aliases() {
            return id.clone();
        }
        let mut current = id.clone();
        let mut seen = HashSet::new();
        while self.is_matrix_alias_fvar(&current)
            && seen.insert(current.clone())
            && let Some(value) = self
                .txn
                .lctx
                .find(&current)
                .and_then(|local| local.value.as_ref())
            && let ExprNode::FVar { id: next } = value.node()
        {
            current = next.clone();
        }
        current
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
        self.simp_normalize_cached(target, None)
    }

    pub(super) fn simp_normalize_cached(
        &mut self,
        target: &Expr,
        clean_closed: Option<&mut NormCleanCache>,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let result = if self.simp_reductions.is_some_and(|config| !config.zeta) {
            // Retained lets must be visited in their binder scope. In particular,
            // zetaUnused sees outer locals rather than raw loose de Bruijn indices.
            self.dsimp_normalize_retained_lets(target)?
        } else {
            self.unfold_selected_recording(target, None, None, None, false, clean_closed)?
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
        self.unfold_selected_recording(root, selection, None, None, false, None)
    }

    fn is_wf_unfoldable_definition(
        &mut self,
        definition: &DefinitionVal,
    ) -> Result<bool, NatDefinitionElabError> {
        if definition.safety != DefinitionSafety::Safe {
            return Ok(false);
        }
        let mut body = &definition.value;
        let mut lam_count = 0usize;
        while let ExprNode::Lam { body: inner, .. } = body.node() {
            self.tick()?;
            lam_count += 1;
            body = inner;
        }
        if lam_count == 0 {
            return Ok(false);
        }
        let (head, args) = simp_key_spine(body);
        let ExprNode::Const { name, .. } = head.node() else {
            return Ok(false);
        };
        if (*name == Name::from_components(["WellFounded", "Nat", "fix"])
            || *name == Name::from_components(["WellFounded", "fix"]))
            && !args.is_empty()
        {
            return Ok(true);
        }
        let unary_name = Name::str(definition.base.name.clone(), "_unary");
        if *name == unary_name
            && !args.is_empty()
            && let Some(ConstantInfo::Defn(helper)) = self.txn.env.find(&unary_name).cloned()
        {
            return self.uses_well_founded_recursion(&helper.value);
        }
        Ok(false)
    }

    fn admitted_eq_def(
        &mut self,
        name: &Name,
        definition: &DefinitionVal,
    ) -> Result<Option<(fln_env::constants::TheoremVal, usize)>, NatDefinitionElabError> {
        let eq_def_name = Name::str(name.clone(), "eq_def");
        let Some(ConstantInfo::Thm(theorem)) = self.txn.env.find(&eq_def_name).cloned() else {
            return Ok(None);
        };
        if theorem.base.level_params != definition.base.level_params {
            return Ok(None);
        }
        let expected_levels: Vec<Level> = definition
            .base
            .level_params
            .iter()
            .cloned()
            .map(Level::param)
            .collect();
        let mut cursor = &theorem.base.type_;
        let mut arity = 0usize;
        while let ExprNode::ForallE { body, .. } = cursor.node() {
            self.tick()?;
            arity += 1;
            cursor = body;
        }
        let Some((_, _, lhs, _)) = equality_target(cursor) else {
            return Ok(None);
        };
        let (lhs_head, lhs_args) = simp_key_spine(&lhs);
        if !matches!(
            lhs_head.node(),
            ExprNode::Const { name: head_name, levels }
                if head_name == name && levels == &expected_levels
        ) || lhs_args.len() != arity
        {
            return Ok(None);
        }
        for (index, arg) in lhs_args.iter().enumerate() {
            let expected_idx = u32::try_from(arity - 1 - index).ok();
            if !matches!(arg.node(), ExprNode::BVar { idx } if Some(*idx) == expected_idx) {
                return Ok(None);
            }
        }
        Ok(Some((theorem, arity)))
    }

    fn uses_well_founded_recursion(
        &mut self,
        value: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        let wf_fix = Name::from_components(["WellFounded", "fix"]);
        let wf_nat_fix = Name::from_components(["WellFounded", "Nat", "fix"]);
        let wf_rec = Name::from_components(["WellFounded", "wfRecursion"]);
        let acc_rec = Name::from_components(["Acc", "rec"]);
        let mut seen = HashSet::new();
        let mut pending = vec![value];
        while let Some(term) = pending.pop() {
            if !seen.insert(term.allocation_identity()) {
                continue;
            }
            self.tick()?;
            match term.node() {
                ExprNode::Const { name, .. }
                    if *name == wf_fix
                        || *name == wf_nat_fix
                        || *name == wf_rec
                        || *name == acc_rec =>
                {
                    return Ok(true);
                }
                ExprNode::App { f, a } => pending.extend([f, a]),
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => pending.extend([binder_type, body]),
                ExprNode::LetE {
                    type_, value, body, ..
                } => pending.extend([type_, value, body]),
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => pending.push(expr),
                _ => {}
            }
        }
        Ok(false)
    }

    fn eq_def_expansion(
        &mut self,
        call: &Expr,
        definition: &DefinitionVal,
        eq_def: &fln_env::constants::TheoremVal,
        arity: usize,
    ) -> Result<Option<StructuralExpansion>, NatDefinitionElabError> {
        let (head, arguments) = simp_key_spine(call);
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(None);
        };
        if name != &definition.base.name
            || levels.len() != eq_def.base.level_params.len()
            || arguments.len() != arity
        {
            return Ok(None);
        }
        if call.has_loose_bvars() {
            let unfold_name = Name::str(name.clone(), "eq_unfold");
            let Some(ConstantInfo::Thm(unfold_thm)) = self.txn.env.find(&unfold_name).cloned()
            else {
                return Ok(None);
            };
            if unfold_thm.base.level_params != eq_def.base.level_params {
                return Ok(None);
            }
            let inst_type = self.instantiate_params(
                &unfold_thm.base.type_,
                &unfold_thm.base.level_params,
                levels,
            )?;
            let Some((_, _, lhs, rhs)) = equality_target(&inst_type) else {
                return Ok(None);
            };
            if !self.rewrite_same(&lhs, head)? {
                return Ok(None);
            }
            let applied = arguments.into_iter().cloned().fold(rhs, Expr::app);
            let expanded = self.simp_beta_zeta(&applied)?;
            return Ok(Some(StructuralExpansion {
                call: call.clone(),
                expanded,
                equation: Some(Typed {
                    value: Expr::const_(unfold_name, levels.clone()),
                    type_: inst_type,
                }),
            }));
        }
        let mut rule_type =
            self.instantiate_params(&eq_def.base.type_, &eq_def.base.level_params, levels)?;
        let mut rule_value = Expr::const_(eq_def.base.name.clone(), levels.clone());
        for argument in arguments {
            self.tick()?;
            let ExprNode::ForallE { body, .. } = rule_type.node() else {
                return Ok(None);
            };
            rule_type = self.substitute(body, argument)?;
            rule_value = Expr::app(rule_value, argument.clone());
        }
        let Some((_, _, lhs, rhs)) = equality_target(&rule_type) else {
            return Ok(None);
        };
        if !self.rewrite_same(&lhs, call)? {
            return Ok(None);
        }
        let expanded = self.simp_beta_zeta(&rhs)?;
        Ok(Some(StructuralExpansion {
            call: call.clone(),
            expanded,
            equation: Some(Typed {
                value: rule_value,
                type_: rule_type,
            }),
        }))
    }

    fn extract_wf_packed_projections(
        expr: &Expr,
        base: &Expr,
        lam_count: usize,
        out: &mut HashMap<usize, Expr>,
    ) -> bool {
        match expr.node() {
            ExprNode::BVar { idx } => {
                let Some(param) = lam_count.checked_sub(1 + (*idx as usize)) else {
                    return false;
                };
                out.insert(param, base.clone());
                true
            }
            _ => {
                let (head, args) = simp_key_spine(expr);
                let ExprNode::Const { name, .. } = head.node() else {
                    return false;
                };
                let (struct_name, fields): (Name, &[&Expr]) =
                    if *name == Name::from_components(["PSigma", "mk"]) && args.len() == 4 {
                        (Name::from_components(["PSigma"]), &args[2..4])
                    } else if *name == Name::from_components(["Prod", "mk"]) && args.len() == 4 {
                        (Name::from_components(["Prod"]), &args[2..4])
                    } else if *name == Name::from_components(["PProd", "mk"]) && args.len() == 4 {
                        (Name::from_components(["PProd"]), &args[2..4])
                    } else {
                        return false;
                    };
                let fst = Expr::proj(struct_name.clone(), 0, base.clone());
                let snd = Expr::proj(struct_name, 1, base.clone());
                Self::extract_wf_packed_projections(fields[0], &fst, lam_count, out)
                    && Self::extract_wf_packed_projections(fields[1], &snd, lam_count, out)
            }
        }
    }

    /// Mirror `Lean.Meta.unfold`'s `getSimpUnfoldContext` (`Lean/Meta/Tactic/Unfold.lean:14-17`):
    /// preserve `let`/`have` bindings (`zeta := false`, `zeta_have := false`,
    /// `zeta_unused := false`, `zeta_delta := false`) while still beta/iota/proj-reducing
    /// the unfolded definition's arguments and matchers.
    pub(super) fn with_unfold_tactic_reduction_config<T>(
        &mut self,
        run: impl FnOnce(&mut Self) -> Result<T, NatDefinitionElabError>,
    ) -> Result<T, NatDefinitionElabError> {
        let saved_config = self.simp_reductions;
        let saved_active = self.simp_active_reductions;
        if saved_config.is_none() {
            let preserve_lets = crate::source::reduce::SimpReductionConfig {
                beta: true,
                iota: true,
                proj: true,
                zeta: false,
                zeta_have: false,
                zeta_unused: false,
                zeta_delta: false,
            };
            self.simp_reductions = Some(preserve_lets);
            self.simp_active_reductions = Some(preserve_lets);
        }
        let result = run(self);
        self.simp_reductions = saved_config;
        self.simp_active_reductions = saved_active;
        result
    }

    /// Normalize the RHS produced by `WellFounded.fix_eq` / `WellFounded.Nat.fix_eq`
    /// after substituting the folded recursive callback: beta/iota/proj-reduce
    /// (preserving `let`/`have` bindings so recursive results like `r + r` are
    /// never duplicated), then collapse non-dependent `dite` into definitionally
    /// equal `ite` once the erased termination proofs leave the condition proof
    /// variable unused.
    fn normalize_wf_unfolded_body(&mut self, root: &Expr) -> Result<Expr, NatDefinitionElabError> {
        let saved_config = self.simp_reductions;
        let saved_active = self.simp_active_reductions;
        let preserve_lets = crate::source::reduce::SimpReductionConfig {
            beta: true,
            iota: true,
            proj: true,
            zeta: false,
            zeta_have: false,
            zeta_unused: false,
            zeta_delta: false,
        };
        self.simp_reductions = Some(preserve_lets);
        self.simp_active_reductions = Some(preserve_lets);
        let result = self.normalize_wf_unfolded_node(root);
        self.simp_reductions = saved_config;
        self.simp_active_reductions = saved_active;
        result
    }

    fn normalize_wf_unfolded_node(&mut self, expr: &Expr) -> Result<Expr, NatDefinitionElabError> {
        self.tick()?;
        // Preserve source match annotations (`split_info` / `compiledMatch`)
        // across well-founded unfolding normalization: `reduce_source_core`
        // strips leading `MData`, which would otherwise hide a `match` from
        // a following `split` tactic.
        if let ExprNode::MData { data, expr: inner } = expr.node()
            && (data.contains(&crate::source::matching::split_info::key())
                || data.contains(&crate::source::matching::split_info::compiled_match_key()))
        {
            let normalized = self.normalize_wf_unfolded_node(inner)?;
            let (head, _) = simp_key_spine(&normalized);
            if matches!(
                head.node(),
                ExprNode::Const { name, .. }
                    if matches!(self.txn.env.find(name), Some(ConstantInfo::Rec(_)))
            ) {
                return Ok(Expr::mdata(data.clone(), normalized));
            }
            return Ok(normalized);
        }
        // Zeta-unfold internal `_fln` generalization `let` wrappers (emitted by
        // `generalized_proof_goal` for `match h : e with ...`) before
        // `reduce_source_core`, preserving user `let` bindings while exposing
        // the annotated `match` term.
        if let ExprNode::LetE {
            decl_name,
            value,
            body,
            ..
        } = expr.node()
            && decl_name.to_display_string().starts_with("_fln")
        {
            let unfolded = self.substitute(body, value)?;
            return self.normalize_wf_unfolded_node(&unfolded);
        }
        // Step `PSigma.casesOn` on a `PSigma.mk` directly and beta-reduce head
        // lambda applications before `reduce_source_core`, so an annotated
        // `match` inside a well-founded functional keeps its `MData` wrapper.
        if matches!(expr.node(), ExprNode::App { .. }) {
            let (head, args) = simp_key_spine(expr);
            if let ExprNode::Const { name, .. } = head.node()
                && *name == Name::from_components(["PSigma", "casesOn"])
                && args.len() >= 5
            {
                let mut packed = args[3];
                while let ExprNode::MData { expr: inner, .. } = packed.node() {
                    packed = inner;
                }
                let (phead, pargs) = simp_key_spine(packed);
                if let ExprNode::Const { name: pname, .. } = phead.node()
                    && *pname == Name::from_components(["PSigma", "mk"])
                    && pargs.len() == 4
                {
                    let mut stepped = Expr::app(
                        Expr::app(args[4].clone(), pargs[2].clone()),
                        pargs[3].clone(),
                    );
                    for rest in &args[5..] {
                        stepped = Expr::app(stepped, (*rest).clone());
                    }
                    return self.normalize_wf_unfolded_node(&stepped);
                }
            }
            if matches!(head.node(), ExprNode::Lam { .. }) {
                let mut cur = head.clone();
                let mut idx = 0usize;
                while idx < args.len() {
                    let ExprNode::Lam { body, .. } = cur.node() else {
                        break;
                    };
                    self.tick()?;
                    cur = self.substitute(body, args[idx])?;
                    idx += 1;
                }
                for rest in &args[idx..] {
                    cur = Expr::app(cur, (*rest).clone());
                }
                return self.normalize_wf_unfolded_node(&cur);
            }
        }
        let reduced =
            self.reduce_source_core(expr, UnificationTransparency::Abbreviations, false)?;
        let rebuilt = match reduced.node() {
            ExprNode::App { f, a } => {
                let nf = self.normalize_wf_unfolded_node(f)?;
                let na = self.normalize_wf_unfolded_node(a)?;
                let app = if nf.allocation_identity() == f.allocation_identity()
                    && na.allocation_identity() == a.allocation_identity()
                {
                    reduced.clone()
                } else {
                    Expr::app(nf, na)
                };
                self.reduce_source_core(&app, UnificationTransparency::Abbreviations, false)?
            }
            ExprNode::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let nt = self.normalize_wf_unfolded_node(binder_type)?;
                let nb = self.normalize_wf_unfolded_node(body)?;
                if nt.allocation_identity() == binder_type.allocation_identity()
                    && nb.allocation_identity() == body.allocation_identity()
                {
                    reduced.clone()
                } else {
                    Expr::lam(binder_name.clone(), nt, nb, *binder_info)
                }
            }
            ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let nt = self.normalize_wf_unfolded_node(binder_type)?;
                let nb = self.normalize_wf_unfolded_node(body)?;
                if nt.allocation_identity() == binder_type.allocation_identity()
                    && nb.allocation_identity() == body.allocation_identity()
                {
                    reduced.clone()
                } else {
                    Expr::forall_e(binder_name.clone(), nt, nb, *binder_info)
                }
            }
            ExprNode::LetE {
                decl_name,
                type_,
                value,
                body,
                non_dep,
            } => {
                let nt = self.normalize_wf_unfolded_node(type_)?;
                let nv = self.normalize_wf_unfolded_node(value)?;
                let nb = self.normalize_wf_unfolded_node(body)?;
                if nt.allocation_identity() == type_.allocation_identity()
                    && nv.allocation_identity() == value.allocation_identity()
                    && nb.allocation_identity() == body.allocation_identity()
                {
                    reduced.clone()
                } else {
                    Expr::let_e(decl_name.clone(), nt, nv, nb, *non_dep)
                }
            }
            ExprNode::MData { data, expr } => {
                let ne = self.normalize_wf_unfolded_node(expr)?;
                if ne.allocation_identity() == expr.allocation_identity() {
                    reduced.clone()
                } else {
                    Expr::mdata(data.clone(), ne)
                }
            }
            ExprNode::Proj {
                struct_name,
                idx,
                expr,
            } => {
                let ne = self.normalize_wf_unfolded_node(expr)?;
                let proj = if ne.allocation_identity() == expr.allocation_identity() {
                    reduced.clone()
                } else {
                    Expr::proj(struct_name.clone(), *idx, ne)
                };
                self.reduce_source_core(&proj, UnificationTransparency::Abbreviations, false)?
            }
            _ => reduced,
        };
        // Collapse non-dependent `dite α c dec (fun _ => t) (fun _ => e)` into
        // `ite α c dec t e` (`dite_eq_ite` is definitional `rfl`).
        let (head, args) = simp_key_spine(&rebuilt);
        if let ExprNode::Const { name, levels } = head.node()
            && *name == Name::from_components(["dite"])
            && levels.len() == 1
            && args.len() == 5
            && self.txn.env.contains(&Name::from_components(["ite"]))
            && let ExprNode::Lam { body: t_body, .. } = args[3].node()
            && let ExprNode::Lam { body: e_body, .. } = args[4].node()
            && !t_body.has_loose_bvar(0)
            && !e_body.has_loose_bvar(0)
        {
            let dummy = Expr::sort(Level::zero());
            let t_expr = self.substitute(t_body, &dummy)?;
            let e_expr = self.substitute(e_body, &dummy)?;
            let ite = [
                args[0].clone(),
                args[1].clone(),
                args[2].clone(),
                t_expr,
                e_expr,
            ]
            .into_iter()
            .fold(
                Expr::const_(Name::from_components(["ite"]), levels.clone()),
                Expr::app,
            );
            return Ok(ite);
        }
        Ok(rebuilt)
    }

    /// Synthesize a kernel-checked one-step unfolding equality proof for a
    /// well-founded recursive definition (`WellFounded.Nat.fix` or
    /// `WellFounded.fix`, direct or via a `f._unary` helper) using
    /// `WellFounded.Nat.fix_eq` / `WellFounded.fix_eq`.
    fn wf_unfold_call_proof(
        &mut self,
        definition: &DefinitionVal,
        levels: &[Level],
        arguments: &[Expr],
        call: &Expr,
    ) -> Result<Option<(Expr, Typed)>, NatDefinitionElabError> {
        if definition.safety != DefinitionSafety::Safe
            || definition.base.level_params.len() != levels.len()
        {
            return Ok(None);
        }
        let inst_value =
            self.instantiate_params(&definition.value, &definition.base.level_params, levels)?;
        let mut template = &inst_value;
        let mut lam_count = 0usize;
        while let ExprNode::Lam { body, .. } = template.node() {
            self.tick()?;
            lam_count += 1;
            template = body;
        }
        if lam_count == 0 || arguments.len() != lam_count {
            return Ok(None);
        }
        let y_var = Expr::bvar(1).map_err(|_| failure(SourceInferenceError::Scope))?;
        let mut projections: HashMap<usize, Expr> = HashMap::new();
        let (tpl_head, tpl_args) = simp_key_spine(template);
        let unary_name = Name::str(definition.base.name.clone(), "_unary");
        let is_unary = matches!(
            tpl_head.node(),
            ExprNode::Const { name, .. } if *name == unary_name
        ) && !tpl_args.is_empty();
        if is_unary {
            let packed_tpl = tpl_args.last().expect("non-empty _unary args");
            if !Self::extract_wf_packed_projections(packed_tpl, &y_var, lam_count, &mut projections)
            {
                return Ok(None);
            }
        } else if matches!(
            tpl_head.node(),
            ExprNode::Const { name, .. }
                if *name == Name::from_components(["WellFounded", "Nat", "fix"])
                    || *name == Name::from_components(["WellFounded", "fix"])
        ) && let Some(packed_tpl) = tpl_args.last()
        {
            if !Self::extract_wf_packed_projections(packed_tpl, &y_var, lam_count, &mut projections)
            {
                return Ok(None);
            }
        } else {
            return Ok(None);
        }
        if projections.is_empty() {
            return Ok(None);
        }
        // Substitute the call arguments into the definition body (`template`
        // lives under `lam_count` nested lambdas, so `arguments.last()` is
        // `BVar(0)` and `arguments[0]` is `BVar(lam_count - 1)`).
        let mut body = template.clone();
        for arg in arguments.iter().rev() {
            self.tick()?;
            body = self.substitute(&body, arg)?;
        }
        // Unwrap `f._unary` if present to expose `WellFounded.(Nat.)fix`.
        let fix_app = if is_unary {
            let (body_head, body_args) = simp_key_spine(&body);
            let ExprNode::Const {
                name: helper_name,
                levels: helper_levels,
            } = body_head.node()
            else {
                return Ok(None);
            };
            let Some(ConstantInfo::Defn(helper_def)) = self.txn.env.find(helper_name).cloned()
            else {
                return Ok(None);
            };
            if helper_def.safety != DefinitionSafety::Safe
                || helper_def.base.level_params.len() != helper_levels.len()
            {
                return Ok(None);
            }
            let mut helper_val = self.instantiate_params(
                &helper_def.value,
                &helper_def.base.level_params,
                helper_levels,
            )?;
            for arg in body_args {
                self.tick()?;
                if let ExprNode::Lam { body: inner, .. } = helper_val.node() {
                    helper_val = self.substitute(inner, arg)?;
                } else {
                    helper_val = Expr::app(helper_val, arg.clone());
                }
            }
            helper_val
        } else {
            body
        };
        let (fix_head, fix_args) = simp_key_spine(&fix_app);
        let ExprNode::Const {
            name: fix_name,
            levels: fix_levels,
        } = fix_head.node()
        else {
            return Ok(None);
        };
        let (eq_thm_name, alpha_arg, motive_arg, step_arg, packed_arg) = if *fix_name
            == Name::from_components(["WellFounded", "Nat", "fix"])
            && fix_levels.len() == 2
            && fix_args.len() == 5
        {
            (
                Name::from_components(["WellFounded", "Nat", "fix_eq"]),
                fix_args[0].clone(),
                fix_args[1].clone(),
                fix_args[3].clone(),
                fix_args[4].clone(),
            )
        } else if *fix_name == Name::from_components(["WellFounded", "fix"])
            && fix_levels.len() == 2
            && fix_args.len() == 6
        {
            (
                Name::from_components(["WellFounded", "fix_eq"]),
                fix_args[0].clone(),
                fix_args[1].clone(),
                fix_args[4].clone(),
                fix_args[5].clone(),
            )
        } else {
            return Ok(None);
        };
        if !self.txn.env.contains(&eq_thm_name) {
            return Ok(None);
        }
        let proof_value = fix_args
            .into_iter()
            .cloned()
            .fold(Expr::const_(eq_thm_name, fix_levels.clone()), Expr::app);
        let eq_type =
            self.normalize_wf_unfolded_body(&Expr::app(motive_arg, packed_arg.clone()))?;
        // Build the folded callback `fun (y : α) (_ : Prop) => f args_or_projs(y)`.
        // Since `arguments` are closed (no loose BVars), they remain valid under
        // the two lambda binders.
        if arguments.iter().any(Expr::has_loose_bvars) {
            return Ok(None);
        }
        let mut fold_body = Expr::const_(definition.base.name.clone(), levels.to_vec());
        for (idx, arg) in arguments.iter().enumerate() {
            let piece = projections
                .get(&idx)
                .cloned()
                .unwrap_or_else(|| arg.clone());
            fold_body = Expr::app(fold_body, piece);
        }
        let fold_cb = Expr::lam(
            Name::str(Name::anonymous(), "y"),
            alpha_arg,
            Expr::lam(
                Name::anonymous(),
                Expr::sort(Level::zero()),
                fold_body,
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        );
        let raw_rhs = Expr::app(Expr::app(step_arg, packed_arg), fold_cb);
        let unfolded_rhs = self.normalize_wf_unfolded_body(&raw_rhs)?;
        let evidence = Typed {
            type_: equality::equation(
                fix_levels[1].clone(),
                eq_type,
                call.clone(),
                unfolded_rhs.clone(),
            ),
            value: proof_value,
        };
        Ok(Some((unfolded_rhs, evidence)))
    }

    fn wf_unfold_expansion(
        &mut self,
        call: &Expr,
        definition: &DefinitionVal,
    ) -> Result<Option<StructuralExpansion>, NatDefinitionElabError> {
        if call.has_loose_bvars() {
            return Ok(None);
        }
        let (head, arguments) = simp_key_spine(call);
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(None);
        };
        if name != &definition.base.name {
            return Ok(None);
        }
        let args: Vec<Expr> = arguments.into_iter().cloned().collect();
        let Some((unfolded_rhs, evidence)) =
            self.wf_unfold_call_proof(definition, levels, &args, call)?
        else {
            return Ok(None);
        };
        Ok(Some(StructuralExpansion {
            call: call.clone(),
            expanded: unfolded_rhs,
            equation: Some(evidence),
        }))
    }

    /// Synthesize a closed `PreelaboratedSimpRule` (`∀ xs, f xs = rhs`) for a
    /// monomorphic well-founded recursive definition passed explicitly to `simp [f]`.
    pub(super) fn wf_unfold_simp_rule(
        &mut self,
        definition: &DefinitionVal,
    ) -> Result<Option<Arc<PreelaboratedSimpRule>>, NatDefinitionElabError> {
        if definition.safety != DefinitionSafety::Safe || !definition.base.level_params.is_empty() {
            return Ok(None);
        }
        let mut lam_count = 0usize;
        let mut cursor = &definition.value;
        while let ExprNode::Lam { body, .. } = cursor.node() {
            self.tick()?;
            lam_count += 1;
            cursor = body;
        }
        if lam_count == 0 {
            return Ok(None);
        }
        let saved_lctx = self.txn.lctx.clone();
        let result = (|| -> Result<Option<Arc<PreelaboratedSimpRule>>, NatDefinitionElabError> {
            let mut binders = Vec::with_capacity(lam_count);
            let mut fvar_args = Vec::with_capacity(lam_count);
            let mut ty_cursor = definition.base.type_.clone();
            for _ in 0..lam_count {
                self.tick()?;
                let reduced = self.whnf(&ty_cursor)?;
                let ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } = reduced.node()
                else {
                    return Ok(None);
                };
                let id = FVarId(self.fresh_name()?);
                self.txn.lctx.add_param(
                    id.clone(),
                    binder_name.clone(),
                    binder_type.clone(),
                    *binder_info,
                );
                let fvar = Expr::fvar(id.clone());
                ty_cursor = self.substitute(body, &fvar)?;
                binders.push((id, binder_name.clone(), binder_type.clone(), *binder_info));
                fvar_args.push(fvar);
            }
            let call = fvar_args.iter().cloned().fold(
                Expr::const_(definition.base.name.clone(), Vec::new()),
                Expr::app,
            );
            let Some((_, evidence)) =
                self.wf_unfold_call_proof(definition, &[], &fvar_args, &call)?
            else {
                return Ok(None);
            };
            let mut thm_type = evidence.type_;
            let mut thm_value = evidence.value;
            for (id, binder_name, binder_type, binder_info) in binders.into_iter().rev() {
                self.tick()?;
                thm_type = Expr::forall_e(
                    binder_name.clone(),
                    binder_type.clone(),
                    thm_type
                        .abstract_fvar(&id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?,
                    binder_info,
                );
                thm_value = Expr::lam(
                    binder_name,
                    binder_type,
                    thm_value
                        .abstract_fvar(&id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?,
                    binder_info,
                );
            }
            let term = Typed {
                type_: thm_type,
                value: thm_value,
            };
            let table = crate::reducibility::table(&self.txn.env).map_err(|error| {
                failure(SourceInferenceError::Unification(Box::new(
                    UnificationError::Reducibility(error),
                )))
            })?;
            let mut keys = simp_type_keys(&self.txn.env, &table, &term.type_, false, true);
            for key in keys.iter_mut().flatten() {
                key.args.clear();
            }
            Ok(Some(Arc::new(PreelaboratedSimpRule {
                level_params: Vec::new(),
                term,
                keys,
                fvars: Vec::new(),
            })))
        })();
        self.txn.lctx = saved_lctx;
        result
    }

    /// A structural, `eq_def`-backed, or well-founded unfolding need not be a
    /// conversion. Keep the original applications selected by the walk so that
    /// proof reconstruction visits neither an inner call nor a recursive call
    /// exposed by this step.
    pub(in crate::source::tactics) fn unfold_with_proof(
        &mut self,
        syntax: &Syntax,
        target: &Expr,
    ) -> Result<(Expr, bool, Option<Typed>), NatDefinitionElabError> {
        let Syntax::Ident { val, .. } = syntax else {
            return Err(error(TacticError::MalformedScript));
        };
        let mut eq_def_target = None;
        let mut wf_target = false;
        let selected = if self.txn.lctx.find_by_user_name(val).is_none()
            && let Some(name) = self.resolve_source_name(val)?
        {
            if scope::structurally_recursive(&self.txn.env, &name) {
                self.simp_unfold_selection_for_term(syntax, false)?
            } else if let Some(Selection::Global(definition)) =
                self.simp_unfold_selection_for_term(syntax, false)?
            {
                if let Some(eq_def) = self.admitted_eq_def(&name, &definition)? {
                    eq_def_target = Some(eq_def);
                    Some(Selection::Global(definition))
                } else if self.is_wf_unfoldable_definition(&definition)? {
                    wf_target = true;
                    Some(Selection::Global(definition))
                } else {
                    None
                }
            } else {
                None
            }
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
        let eq_def_ref = eq_def_target
            .as_ref()
            .map(|(theorem, arity)| (theorem, *arity));
        let result = self.with_unfold_tactic_reduction_config(|this| {
            this.unfold_selected_recording(
                target,
                selected.as_ref(),
                Some(&mut calls),
                eq_def_ref,
                wf_target,
                None,
            )
        });
        self.unfold_tactic = saved;
        let result = result?;
        if calls.is_empty() && (eq_def_target.is_some() || wf_target) {
            if !wf_target && !self.uses_well_founded_recursion(&definition.value)? {
                let (delta_result, changed) =
                    self.unfold_tactic_expression(std::slice::from_ref(syntax), target)?;
                return Ok((delta_result, changed, None));
            }
            return Ok((target.clone(), false, None));
        }
        if self.simp_same_up_to_ascriptions(&result, target)? {
            return Ok((target.clone(), false, None));
        }
        let has_equations = calls.iter().any(|item| item.equation.is_some());
        if !wf_target
            && !has_equations
            && !matches!(
                self.kernel_conversion(target.clone(), result.clone(), true)?,
                coercions::Conversion::Refuted(_)
            )
        {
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
        for item in calls {
            self.tick()?;
            let StructuralExpansion {
                call,
                expanded,
                equation,
            } = item;
            let key = call.allocation_identity();
            if slots[&key].allocation_identity() != key {
                // The same open term can occur in more than one scope.
                continue;
            }
            if !wf_target
                && !call.has_loose_bvars()
                && slots.len() > 1
                && self.coercion_kernel_eq(call.clone(), expanded.clone())?
            {
                continue;
            }
            let evidence = match equation {
                Some(evidence) => evidence,
                None => self.unfold_call_equation(name, &call)?,
            };
            let marker = FVarId(self.fresh_name()?);
            let variable = Expr::fvar(marker.clone());
            // Abstract only the selected head under a binder. The motive
            // keeps its original arguments, including every bound index.
            // Searching for another redex here could enter a new match.
            let (pattern, hole) = if call.has_loose_bvars() {
                let (head, args) = simp_key_spine(&call);
                (head, args.into_iter().cloned().fold(variable, Expr::app))
            } else {
                (&call, variable)
            };
            slots.insert(key, hole);
            let (template, _) = self.transform_subterms(target, |_, term| {
                Ok(slots.get(&term.allocation_identity()).cloned())
            })?;
            slots.insert(key, expanded);
            let (next, step) = self.conv_congr_arg_step_with_template(
                &current,
                evidence,
                pattern,
                false,
                true,
                Some((marker, template)),
            )?;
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
            ))) if name == definition.base.name => {
                let proof = self.unfold_call_equation(&name, call)?;
                let (_, _, _, mut rhs) = equality_target(&proof.type_)
                    .ok_or_else(|| error(TacticError::UnfoldStuckMatch(name)))?;
                if call.has_loose_bvars() {
                    let (_, arguments) = simp_key_spine(call);
                    rhs = arguments.into_iter().cloned().fold(rhs, Expr::app);
                }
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
        let mut rule = self.structural_unfold_rule(call)?.ok_or_else(stuck)?;
        let (head, arguments) = simp_key_spine(call);
        let pattern = if call.has_loose_bvars() {
            head
        } else {
            for argument in arguments {
                let ExprNode::ForallE { body, .. } = rule.type_.node() else {
                    return Err(stuck());
                };
                rule.type_ = self.substitute(body, argument)?;
                rule.value = Expr::app(rule.value, argument.clone());
            }
            call
        };
        let (_, _, lhs, _) = equality_target(&rule.type_).ok_or_else(stuck)?;
        if !self.rewrite_same(&lhs, pattern)? {
            return Err(stuck());
        }
        Ok(rule)
    }

    fn unfold_selected_recording(
        &mut self,
        root: &Expr,
        selection: Option<&Selection>,
        mut calls: Option<&mut Vec<StructuralExpansion>>,
        eq_def: Option<(&fln_env::constants::TheoremVal, usize)>,
        wf_target: bool,
        mut clean_closed: Option<&mut NormCleanCache>,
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
                keep_arg: bool,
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
                        if selection.is_none()
                            && calls.is_none()
                            && !term.has_loose_bvars()
                            && !term.has_expr_mvar()
                            && !term.has_level_mvar()
                            && clean_closed
                                .as_deref()
                                .is_some_and(|clean| clean.contains(term, function_position))
                        {
                            done.insert(key, term.clone());
                            continue;
                        }
                        // Lean.Meta.unfold stops at a successful pre-rewrite.
                        // Do not enter its arguments even if it returns one.
                        if !function_position
                            && let Some(calls) = calls.as_deref_mut()
                            && let Some(Selection::Global(definition)) = selection
                            && let Some(item) = match eq_def {
                                Some((theorem, arity)) => {
                                    self.eq_def_expansion(term, definition, theorem, arity)?
                                }
                                None if wf_target => self.wf_unfold_expansion(term, definition)?,
                                None => self.structural_expansion(term, definition)?,
                            }
                        {
                            done.insert(key, item.expanded.clone());
                            calls.push(item);
                            continue;
                        }
                        match term.node() {
                            ExprNode::App { f, a } => {
                                if !function_position {
                                    let mut head = term;
                                    let mut spine = Vec::new();
                                    while let ExprNode::App { f: hf, a: ha } = head.node() {
                                        spine.push((head, ha));
                                        head = hf;
                                    }
                                    if let Some(proof_args) =
                                        self.simp_application_proof_args(head, spine.len())
                                    {
                                        // Mirror Lean 4's `Simp.doNotVisitProofs` / `Simp.simpImpl`:
                                        // do not descend into proof arguments (such as `GetElem.getElem`'s
                                        // validity proof or `Fin.mk`'s bound proof), avoiding unfolding or
                                        // beta/zeta-reducing large `by omega` / tactic proof terms.
                                        let mut stop_at_cached = false;
                                        for (rev_idx, &(prefix, arg)) in spine.iter().enumerate() {
                                            let fp = rev_idx != 0;
                                            if fp {
                                                let prefix_key = cache_key(prefix, true, scope_id);
                                                if done.contains_key(&prefix_key) {
                                                    stop_at_cached = true;
                                                    break;
                                                }
                                                if selection.is_none()
                                                    && calls.is_none()
                                                    && !prefix.has_loose_bvars()
                                                    && !prefix.has_expr_mvar()
                                                    && !prefix.has_level_mvar()
                                                    && clean_closed.as_deref().is_some_and(
                                                        |clean| clean.contains(prefix, true),
                                                    )
                                                {
                                                    done.insert(prefix_key, prefix.clone());
                                                    stop_at_cached = true;
                                                    break;
                                                }
                                            }
                                            let arg_idx = spine.len() - 1 - rev_idx;
                                            let keep_arg = proof_args[arg_idx];
                                            work.push(UnfoldTask::Finish {
                                                term: prefix,
                                                function_position: fp,
                                                scope_id,
                                                body_scope_id: scope_id,
                                                keep_arg,
                                            });
                                            if !keep_arg {
                                                work.push(UnfoldTask::Visit {
                                                    term: arg,
                                                    function_position: false,
                                                    scope_id,
                                                });
                                            }
                                        }
                                        if !stop_at_cached {
                                            work.push(UnfoldTask::Visit {
                                                term: head,
                                                function_position: true,
                                                scope_id,
                                            });
                                        }
                                        continue;
                                    }
                                }
                                work.push(UnfoldTask::Finish {
                                    term,
                                    function_position,
                                    scope_id,
                                    body_scope_id: scope_id,
                                    keep_arg: false,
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
                                    keep_arg: false,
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
                                type_,
                                value,
                                body,
                                non_dep,
                                ..
                            } => {
                                let keep_value = *non_dep
                                    && !type_.has_loose_bvars()
                                    && self.simp_known_proposition(type_)?;
                                next_scope_id += 1;
                                let body_scope_id = next_scope_id;
                                work.push(UnfoldTask::Finish {
                                    term,
                                    function_position,
                                    scope_id,
                                    body_scope_id,
                                    keep_arg: keep_value,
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
                                if !keep_value {
                                    work.push(UnfoldTask::Visit {
                                        term: value,
                                        function_position: false,
                                        scope_id,
                                    });
                                }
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
                                    keep_arg: false,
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
                                    keep_arg: false,
                                });
                            }
                        }
                    }
                    UnfoldTask::Finish {
                        term,
                        function_position,
                        scope_id,
                        body_scope_id,
                        keep_arg,
                    } => {
                        let key = cache_key(term, function_position, scope_id);
                        if done.contains_key(&key) {
                            continue;
                        }
                        if selection.is_none()
                            && calls.is_none()
                            && !term.has_loose_bvars()
                            && !term.has_expr_mvar()
                            && !term.has_level_mvar()
                            && clean_closed
                                .as_deref()
                                .is_some_and(|clean| clean.contains(term, function_position))
                        {
                            done.insert(key, term.clone());
                            continue;
                        }
                        let child = |term: &Expr, child_scope: usize| {
                            done[&cache_key(term, false, child_scope)].clone()
                        };
                        let rebuilt = match term.node() {
                            ExprNode::App { f, a } => {
                                let nf = done[&cache_key(f, true, scope_id)].clone();
                                let na = if keep_arg {
                                    a.clone()
                                } else {
                                    child(a, scope_id)
                                };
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
                                let nd = child(binder_type, scope_id);
                                let nb = child(body, body_scope_id);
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
                                let nd = child(binder_type, scope_id);
                                let nb = child(body, body_scope_id);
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
                                let nt = child(type_, scope_id);
                                let nv = if keep_arg {
                                    value.clone()
                                } else {
                                    child(value, scope_id)
                                };
                                let nb = child(body, body_scope_id);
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
                                let ne = child(expr, scope_id);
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
                                let ne = child(expr, scope_id);
                                if ne.allocation_identity() == expr.allocation_identity() {
                                    term.clone()
                                } else {
                                    Expr::proj(struct_name.clone(), *idx, ne)
                                }
                            }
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
                        if selection.is_none()
                            && calls.is_none()
                            && !term.has_loose_bvars()
                            && !term.has_expr_mvar()
                            && !term.has_level_mvar()
                            && normalized.allocation_identity() == term.allocation_identity()
                            && let Some(clean) = clean_closed.as_deref_mut()
                        {
                            clean.insert(term, function_position);
                        }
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
        if let ExprNode::MData { data, expr } = root.node()
            && (data.contains(&crate::source::matching::split_info::key())
                || data.contains(&crate::source::matching::split_info::compiled_match_key()))
        {
            let reduced = self.simp_beta_zeta(expr)?;
            let (head, _) = simp_key_spine(&reduced);
            if matches!(
                head.node(),
                ExprNode::Const { name, .. }
                    if matches!(self.txn.env.find(name), Some(ConstantInfo::Rec(_)))
            ) {
                return Ok(Expr::mdata(data.clone(), reduced));
            }
            return Ok(reduced);
        }
        let zeta_delta = self.simp_reductions.is_some_and(|config| config.zeta_delta);
        match root.node() {
            ExprNode::BVar { .. }
            | ExprNode::Sort { .. }
            | ExprNode::Lit { .. }
            | ExprNode::Const { .. }
            | ExprNode::Lam { .. }
            | ExprNode::ForallE { .. } => return Ok(root.clone()),
            ExprNode::MVar { id } if !self.txn.mvars.is_assigned(id) => return Ok(root.clone()),
            ExprNode::FVar { id }
                if !zeta_delta
                    || self
                        .txn
                        .lctx
                        .find(id)
                        .is_none_or(|local| local.value.is_none()) =>
            {
                return Ok(root.clone());
            }
            ExprNode::App { .. } if !root.has_expr_mvar() && !root.has_level_mvar() => {
                let mut cur = root;
                while let ExprNode::App { f, .. } = cur.node() {
                    cur = f;
                }
                match cur.node() {
                    ExprNode::BVar { .. } | ExprNode::Sort { .. } | ExprNode::Lit { .. } => {
                        return Ok(root.clone());
                    }
                    ExprNode::FVar { id }
                        if !zeta_delta
                            || self
                                .txn
                                .lctx
                                .find(id)
                                .is_none_or(|local| local.value.is_none()) =>
                    {
                        return Ok(root.clone());
                    }
                    ExprNode::Const { name, .. } => {
                        let kind = self.txn.env.find(name).map(|info| match info {
                            ConstantInfo::Induct(_)
                            | ConstantInfo::Ctor(_)
                            | ConstantInfo::Axiom(_)
                            | ConstantInfo::Opaque(_) => 1u8,
                            ConstantInfo::Defn(_) => 2u8,
                            _ => 0u8,
                        });
                        if kind == Some(1) {
                            return Ok(root.clone());
                        }
                        if kind == Some(2)
                            && !self.matcher_unfold
                            && !crate::source::matcher::journal::matcher_shaped(name)
                            && !self.is_auxiliary_recursor(name)?
                        {
                            if self.simp_reductions.is_some_and(|config| !config.proj) {
                                return Ok(root.clone());
                            }
                            return self.with_simp_reduction_config(|this| {
                                let Some(first) = this.simp_reduce_proj_fn(root)? else {
                                    return Ok(root.clone());
                                };
                                let mut current = this.reduce_source_core(
                                    &first,
                                    UnificationTransparency::Abbreviations,
                                    false,
                                )?;
                                loop {
                                    this.tick()?;
                                    let Some(next) = this.simp_reduce_proj_fn(&current)? else {
                                        return Ok(current);
                                    };
                                    current = this.reduce_source_core(
                                        &next,
                                        UnificationTransparency::Abbreviations,
                                        false,
                                    )?;
                                }
                            });
                        }
                    }
                    _ => {}
                }
            }
            _ => {}
        }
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
        let mut head = term;
        let mut has_args = false;
        loop {
            match head.node() {
                ExprNode::App { f, .. } => {
                    has_args = true;
                    head = f;
                }
                ExprNode::MData { expr, .. } => head = expr,
                _ => break,
            }
        }
        if !has_args {
            return Ok(None);
        }
        let ExprNode::Const { name, .. } = head.node() else {
            return Ok(None);
        };
        let Some(ConstantInfo::Defn(definition)) = self.txn.env.find(name) else {
            return Ok(None);
        };
        // Fast precheck: `generated_projection` only matches a lambda telescope
        // wrapping a single `ExprNode::Proj`.
        let mut body = &definition.value;
        while let ExprNode::Lam { body: inner, .. } = body.node() {
            body = inner;
        }
        let ExprNode::Proj { struct_name, .. } = body.node() else {
            return Ok(None);
        };
        let struct_name = struct_name.clone();
        let definition = definition.clone();
        if self.instance_registry()?.is_class(&struct_name) {
            return Ok(None);
        }
        let environment = self.txn.env.clone();
        let Some(projection) =
            crate::records::projection::generated_projection(&environment, &definition, || {
                self.tick()
            })?
        else {
            return Ok(None);
        };
        let mut arguments = Vec::new();
        let mut cur = term;
        loop {
            match cur.node() {
                ExprNode::App { f, a } => {
                    arguments.push(a);
                    cur = f;
                }
                ExprNode::MData { expr, .. } => cur = expr,
                _ => break,
            }
        }
        arguments.reverse();
        let Some(&receiver) = arguments.get(projection.parameters) else {
            return Ok(None);
        };
        let mut peeled_receiver = receiver;
        while let ExprNode::MData { expr, .. } = peeled_receiver.node() {
            peeled_receiver = expr;
        }
        if matches!(
            peeled_receiver.node(),
            ExprNode::FVar { .. } | ExprNode::BVar { .. } | ExprNode::Sort { .. }
        ) {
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
                .fold(field, |acc, arg| Expr::app(acc, (*arg).clone())),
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
