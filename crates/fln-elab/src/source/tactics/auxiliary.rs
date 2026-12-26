//! `as_aux_lemma` isolates the current goal, closes its proof over ordinary
//! local dependencies, and replaces it by an application of a checked theorem.
//! The returned declaration effect still needs the engine's independent seat.
use super::*;
use fln_env::constants::{ConstantVal, TheoremVal};

const MAX_AUXILIARY_LEMMAS: usize = 256;

#[derive(Clone, Default)]
pub(in crate::source) struct AuxLemmaCache(Vec<CachedLemma>);

#[derive(Clone)]
struct CachedLemma {
    type_: Expr,
    levels: Vec<Name>,
    name: Name,
    private: bool,
}

/// Per-declaration cache for closed `Prop`-valued `by ...` proofs already
/// elaborated and kernel-checked in the private world at a specific original
/// source span. Reused across recursion elaboration retries (`ordinary`,
/// `course`, `obligation`, `capture_equation_info`) so expensive private
/// proofs (e.g. `by simp [...]` inside `@[expose] public` recursive defs)
/// are not re-run from scratch on every pass while still verifying every
/// admitted declaration through the kernel.
#[derive(Clone, Default)]
pub(in crate::source) struct PrivateProofCache(Vec<CachedPrivateProof>);

#[derive(Clone)]
struct CachedPrivateProof {
    span: (usize, usize),
    type_: Expr,
    levels: Vec<Name>,
    value: Expr,
    admitted_name: Name,
    capture_fvars: Vec<FVarId>,
    capture_names: Vec<Name>,
    target_only: bool,
}

/// Expand local `let`-bindings from `lctx` inside `expr` (bounded recursion) so
/// cached private proof conclusions that wrapped pattern `let` aliases match
/// targets referencing fresh `let` aliases in retry contexts.
fn zeta_expand_local_lets(expr: &Expr, lctx: &LocalContext, fuel: &mut usize) -> Option<Expr> {
    if *fuel == 0 {
        return None;
    }
    *fuel -= 1;
    if !expr.has_fvar() {
        return Some(expr.clone());
    }
    match expr.node() {
        ExprNode::FVar { id } => {
            if let Some(val) = lctx.find(id).and_then(|decl| decl.value.as_ref()) {
                zeta_expand_local_lets(val, lctx, fuel)
            } else {
                Some(expr.clone())
            }
        }
        ExprNode::App { f, a } => {
            let nf = zeta_expand_local_lets(f, lctx, fuel)?;
            let na = zeta_expand_local_lets(a, lctx, fuel)?;
            if nf == *f && na == *a {
                Some(expr.clone())
            } else {
                Some(Expr::app(nf, na))
            }
        }
        ExprNode::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let nt = zeta_expand_local_lets(binder_type, lctx, fuel)?;
            let nb = zeta_expand_local_lets(body, lctx, fuel)?;
            if nt == *binder_type && nb == *body {
                Some(expr.clone())
            } else {
                Some(Expr::lam(binder_name.clone(), nt, nb, *binder_info))
            }
        }
        ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let nt = zeta_expand_local_lets(binder_type, lctx, fuel)?;
            let nb = zeta_expand_local_lets(body, lctx, fuel)?;
            if nt == *binder_type && nb == *body {
                Some(expr.clone())
            } else {
                Some(Expr::forall_e(binder_name.clone(), nt, nb, *binder_info))
            }
        }
        ExprNode::LetE {
            decl_name,
            type_,
            value,
            body,
            non_dep,
        } => {
            let nt = zeta_expand_local_lets(type_, lctx, fuel)?;
            let nv = zeta_expand_local_lets(value, lctx, fuel)?;
            let nb = zeta_expand_local_lets(body, lctx, fuel)?;
            if nt == *type_ && nv == *value && nb == *body {
                Some(expr.clone())
            } else {
                Some(Expr::let_e(decl_name.clone(), nt, nv, nb, *non_dep))
            }
        }
        ExprNode::Proj {
            struct_name,
            idx,
            expr: inner,
        } => {
            let ni = zeta_expand_local_lets(inner, lctx, fuel)?;
            if ni == *inner {
                Some(expr.clone())
            } else {
                Some(Expr::proj(struct_name.clone(), *idx, ni))
            }
        }
        ExprNode::MData { data, expr: inner } => {
            let ni = zeta_expand_local_lets(inner, lctx, fuel)?;
            if ni == *inner {
                Some(expr.clone())
            } else {
                Some(Expr::mdata(data.clone(), ni))
            }
        }
        _ => Some(expr.clone()),
    }
}

/// Structurally match `pattern` (a cached theorem conclusion with `n` leading
/// `ForallE` binders abstracted at de Bruijn indices `0..n`) against `actual`,
/// recording the exact `FVar` expression bound to each outer binder `0..n`.
fn match_abstracted_target(
    pattern: &Expr,
    actual: &Expr,
    binder_count: usize,
    matched: &mut [Option<Expr>],
) -> bool {
    let mut stack = vec![(pattern, actual, 0u32)];
    while let Some((pat, act, depth)) = stack.pop() {
        match pat.node() {
            ExprNode::BVar { idx } if *idx >= depth => {
                let outer = (*idx - depth) as usize;
                if outer >= binder_count {
                    return false;
                }
                let slot = binder_count - 1 - outer;
                if !matches!(act.node(), ExprNode::FVar { .. }) {
                    return false;
                }
                match &matched[slot] {
                    Some(prev) if prev != act => return false,
                    Some(_) => {}
                    None => matched[slot] = Some(act.clone()),
                }
            }
            ExprNode::BVar { idx } => {
                if !matches!(act.node(), ExprNode::BVar { idx: b } if b == idx) {
                    return false;
                }
            }
            ExprNode::FVar { id } => {
                if !matches!(act.node(), ExprNode::FVar { id: b } if b == id) {
                    return false;
                }
            }
            ExprNode::MVar { id } => {
                if !matches!(act.node(), ExprNode::MVar { id: b } if b == id) {
                    return false;
                }
            }
            ExprNode::Sort { level } => {
                if !matches!(act.node(), ExprNode::Sort { level: b } if b == level) {
                    return false;
                }
            }
            ExprNode::Const { name, levels } => {
                if !matches!(act.node(), ExprNode::Const { name: b, levels: bl } if b == name && bl == levels)
                {
                    return false;
                }
            }
            ExprNode::Lit { literal } => {
                if !matches!(act.node(), ExprNode::Lit { literal: b } if b == literal) {
                    return false;
                }
            }
            ExprNode::App { f: pf, a: pa } => {
                let ExprNode::App { f: af, a: aa } = act.node() else {
                    return false;
                };
                stack.push((pa, aa, depth));
                stack.push((pf, af, depth));
            }
            ExprNode::Lam {
                binder_type: pt,
                body: pb,
                ..
            } => {
                let ExprNode::Lam {
                    binder_type: at,
                    body: ab,
                    ..
                } = act.node()
                else {
                    return false;
                };
                let Some(next) = depth.checked_add(1) else {
                    return false;
                };
                stack.push((pb, ab, next));
                stack.push((pt, at, depth));
            }
            ExprNode::ForallE {
                binder_type: pt,
                body: pb,
                ..
            } => {
                let ExprNode::ForallE {
                    binder_type: at,
                    body: ab,
                    ..
                } = act.node()
                else {
                    return false;
                };
                let Some(next) = depth.checked_add(1) else {
                    return false;
                };
                stack.push((pb, ab, next));
                stack.push((pt, at, depth));
            }
            ExprNode::LetE {
                type_: pt,
                value: pv,
                body: pb,
                ..
            } => {
                let ExprNode::LetE {
                    type_: at,
                    value: av,
                    body: ab,
                    ..
                } = act.node()
                else {
                    return false;
                };
                let Some(next) = depth.checked_add(1) else {
                    return false;
                };
                stack.push((pb, ab, next));
                stack.push((pv, av, depth));
                stack.push((pt, at, depth));
            }
            ExprNode::Proj {
                struct_name: ps,
                idx: pi,
                expr: pe,
            } => {
                let ExprNode::Proj {
                    struct_name: as_,
                    idx: ai,
                    expr: ae,
                } = act.node()
                else {
                    return false;
                };
                if ps != as_ || pi != ai {
                    return false;
                }
                stack.push((pe, ae, depth));
            }
            ExprNode::MData {
                data: pd, expr: pe, ..
            } => {
                let ExprNode::MData {
                    data: ad, expr: ae, ..
                } = act.node()
                else {
                    return false;
                };
                if pd != ad {
                    return false;
                }
                stack.push((pe, ae, depth));
            }
        }
    }
    true
}

fn syntax_original_span(syntax: &Syntax) -> Option<(usize, usize)> {
    let mut stack = vec![syntax];
    let mut first: Option<usize> = None;
    let mut last: Option<usize> = None;
    while let Some(node) = stack.pop() {
        match node {
            Syntax::Missing => return None,
            Syntax::Node { args, .. } => {
                for child in args.iter().rev() {
                    stack.push(child);
                }
            }
            Syntax::Atom { info, .. } | Syntax::Ident { info, .. } => {
                let fln_syntax::source::SourceInfo::Original { pos, end_pos, .. } = *info else {
                    return None;
                };
                if first.is_none() {
                    first = Some(pos.0);
                }
                last = Some(end_pos.0);
            }
        }
    }
    match (first, last) {
        (Some(start), Some(end)) if start <= end => Some((start, end)),
        _ => None,
    }
}

impl Context {
    /// Match a previously hoisted `aux_lemma_cache` theorem (`∀ x₀ … x_{m-1}, body`,
    /// already instantiated to `self.level_params`) against the current open proof
    /// target and captured locals, allowing binder renaming, binder permutation, and
    /// definitional equality of binder domains (e.g. `Nat.succ k` vs `k + 1` between
    /// `Nat.brecOn` and `f.match_1` in `<f>._sunfold`).
    fn match_cached_aux_lemma_args(
        &mut self,
        cached_type: &Expr,
        open_target: &Expr,
        open_captures: &[(FVarId, Expr)],
    ) -> Result<Option<Vec<Expr>>, NatDefinitionElabError> {
        const MAX_BINDERS: usize = 16;
        const MAX_SEARCH_STEPS: usize = 256;

        let mut target_foralls = 0usize;
        let mut tcur = open_target;
        while let ExprNode::ForallE { body, .. } = tcur.node() {
            target_foralls += 1;
            tcur = body;
        }
        let mut cached_foralls = 0usize;
        let mut ccur = cached_type;
        while let ExprNode::ForallE { body, .. } = ccur.node() {
            cached_foralls += 1;
            ccur = body;
        }
        let Some(m) = cached_foralls.checked_sub(target_foralls) else {
            return Ok(None);
        };
        if m == 0 || m > MAX_BINDERS || m > open_captures.len() {
            return Ok(None);
        }
        let mut domains = Vec::with_capacity(m);
        let mut cursor = cached_type;
        for _ in 0..m {
            let ExprNode::ForallE {
                binder_type, body, ..
            } = cursor.node()
            else {
                return Ok(None);
            };
            domains.push(binder_type);
            cursor = body;
        }
        let mut prefilled = vec![None; m];
        if !match_abstracted_target(cursor, open_target, m, &mut prefilled) {
            return Ok(None);
        }
        for slot in prefilled.iter().flatten() {
            let ExprNode::FVar { id } = slot.node() else {
                return Ok(None);
            };
            if !open_captures.iter().any(|(fid, _)| fid == id) {
                return Ok(None);
            }
        }
        let level_params = self.level_params.clone();

        struct AuxMatchSpec<'a> {
            level_params: &'a [Name],
            domains: &'a [&'a Expr],
            body: &'a Expr,
            open_target: &'a Expr,
            open_captures: &'a [(FVarId, Expr)],
            prefilled: &'a [Option<Expr>],
        }

        fn types_match(
            ctx: &mut Context,
            a: &Expr,
            b: &Expr,
            level_params: &[Name],
        ) -> Result<bool, NatDefinitionElabError> {
            if a.is_alpha_equiv(b) {
                return Ok(true);
            }
            ctx.closed_defeq(a, b, level_params)
        }

        fn solve(
            ctx: &mut Context,
            spec: &AuxMatchSpec<'_>,
            resolved: &mut Vec<Expr>,
            steps: &mut usize,
        ) -> Result<bool, NatDefinitionElabError> {
            if *steps == 0 {
                return Ok(false);
            }
            *steps -= 1;
            let idx = resolved.len();
            if idx == spec.domains.len() {
                let Ok(inst_body) = spec.body.subst_loose(0, resolved) else {
                    return Ok(false);
                };
                if inst_body.has_loose_bvars() {
                    return Ok(false);
                }
                return types_match(ctx, &inst_body, spec.open_target, spec.level_params);
            }
            let expected_ty = if idx == 0 {
                spec.domains[idx].clone()
            } else {
                let Ok(sub) = spec.domains[idx].subst_loose(0, resolved) else {
                    return Ok(false);
                };
                sub
            };
            if expected_ty.has_loose_bvars() {
                return Ok(false);
            }
            if let Some(arg) = &spec.prefilled[idx] {
                let ExprNode::FVar { id } = arg.node() else {
                    return Ok(false);
                };
                let Some((_, cap_ty)) = spec.open_captures.iter().find(|(fid, _)| fid == id) else {
                    return Ok(false);
                };
                if !types_match(ctx, cap_ty, &expected_ty, spec.level_params)? {
                    return Ok(false);
                }
                resolved.push(arg.clone());
                if solve(ctx, spec, resolved, steps)? {
                    return Ok(true);
                }
                resolved.pop();
                return Ok(false);
            }
            // Prefer exact alpha-equiv captures before falling back to defeq so
            // trivial binder hits avoid `closed_defeq` checks.
            for pass in 0..2 {
                for (fid, ty) in spec.open_captures {
                    let ok = if pass == 0 {
                        ty.is_alpha_equiv(&expected_ty)
                    } else {
                        !ty.is_alpha_equiv(&expected_ty)
                            && ctx.closed_defeq(ty, &expected_ty, spec.level_params)?
                    };
                    if !ok {
                        continue;
                    }
                    resolved.push(Expr::fvar(fid.clone()));
                    if solve(ctx, spec, resolved, steps)? {
                        return Ok(true);
                    }
                    resolved.pop();
                    if *steps == 0 {
                        return Ok(false);
                    }
                }
            }
            Ok(false)
        }

        let spec = AuxMatchSpec {
            level_params: &level_params,
            domains: &domains,
            body: cursor,
            open_target,
            open_captures,
            prefilled: &prefilled,
        };
        let mut resolved = Vec::with_capacity(m);
        let mut steps = MAX_SEARCH_STEPS;
        if solve(self, &spec, &mut resolved, &mut steps)? {
            Ok(Some(resolved))
        } else {
            Ok(None)
        }
    }
    /// A child proof owns one fresh goal. Its sibling work and outer control
    /// barriers remain on the ordinary term task stack until this child closes.
    pub(in crate::source) fn start_auxiliary_proof<'a>(
        &mut self,
        goal: &ProofGoal,
        body: &'a Syntax,
    ) -> Result<ProofState<'a>, NatDefinitionElabError> {
        if !self.allow_auxiliary_declarations || self.aux_names.is_none() {
            return Err(error(TacticError::AuxLemmaUnsupported(
                "an entry point or declaration header that does not return auxiliary declarations",
            )));
        }
        self.txn.lctx = goal.lctx.clone();
        let target = self.instantiate(&goal.target)?;
        let sort = self
            .known_type(&target)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        if !matches!(self.whnf(&sort)?.node(), ExprNode::Sort { level } if level.is_always_zero()) {
            return Err(error(TacticError::ExpectedProposition));
        }
        let instructions = self.proof_instructions(body)?;
        let (root, mut child) = self.proof_goal(target.clone())?;
        child.no_implicit_lambda = goal.no_implicit_lambda;
        if let Some(tag) = self.goal_tags.get(&goal.id).cloned() {
            self.goal_tags.insert(child.id.clone(), tag);
        }
        Ok(ProofState {
            extent: self.observation_extent(body)?.map(Box::new),
            saved: goal.lctx.clone(),
            target,
            root,
            instructions,
            cursor: 0,
            work: vec![Work::Goal(child)],
            controls: Vec::new(),
            owned_frame: None,
        })
    }

    pub(in crate::source) fn finish_auxiliary_proof(
        &mut self,
        goal: ProofGoal,
        term: Typed,
    ) -> Result<(), NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        let mut term = self.finish_open_universes(term)?;
        // Ordinary proof holes have already failed. Declaration finalization
        // may defer a local recursive function, but an auxiliary predecessor
        // cannot refer to that still-unassigned expression obligation.
        if term.value.has_expr_mvar() || term.type_.has_expr_mvar() {
            return Err(error(TacticError::AuxLemmaUnsupported(
                "deferred expression obligations in an auxiliary closure",
            )));
        }
        if term.value.has_level_mvar() || term.type_.has_level_mvar() {
            return Err(error(TacticError::AuxLemmaUnsupported(
                "unresolved universe variables in an auxiliary closure",
            )));
        }

        // A cache hit can replace this proof by an earlier theorem of the
        // same type. Check the completed child before its body can disappear,
        // using the same metered assignment check as a speculative exact.
        let check = self.hole(term.type_.clone())?;
        let mut budget = UnificationBudget::new(self.kernel);
        budget.transparency = UnificationTransparency::SafeDefinitions;
        let report = self
            .txn
            .unify(&check, &term.value, budget)
            .map_err(|reason| failure(SourceInferenceError::Unification(Box::new(reason))))?;
        assert!(report.awakened.is_empty(), "private source queue");

        // Closure visits the target and proof before processing free-variable
        // declarations, in reverse local order. Preserve that universe order
        // while using the ordinary local telescope for expression arguments.
        let mut parameters = Vec::new();
        for root in [&term.type_, &term.value] {
            for parameter in decision::level_params_in_order(root, || self.tick())? {
                if !parameters.contains(&parameter) {
                    parameters.push(parameter);
                }
            }
        }
        let mut reads = self.elimination_reads(&term.type_)?;
        reads.extend(self.elimination_reads(&term.value)?);
        let mut captures = Vec::new();
        for local in goal.lctx.decls().iter().rev() {
            self.tick()?;
            if !reads.remove(&local.id) {
                continue;
            }
            // Lean's default closure decides which let values require zeta
            // expansion by tracking type-checker reductions. Lambda-abstracting
            // one blindly can change definitional equality. Keep this boundary
            // explicit until that tracking is supported by the native checker.
            if local.value.is_some() {
                return Err(error(TacticError::AuxLemmaUnsupported(
                    "captured let variables requiring zetaDelta closure tracking",
                )));
            }
            let mut local = local.clone();
            local.type_ = self.instantiate(&local.type_)?;
            if local.type_.has_expr_mvar() || local.type_.has_level_mvar() {
                return Err(error(TacticError::AuxLemmaUnsupported(
                    "unresolved dependencies in an auxiliary closure",
                )));
            }
            reads.extend(self.elimination_reads(&local.type_)?);
            for parameter in decision::level_params_in_order(&local.type_, || self.tick())? {
                if !parameters.contains(&parameter) {
                    parameters.push(parameter);
                }
            }
            captures.push(local);
        }
        if !reads.is_empty() {
            return Err(error(TacticError::AuxLemmaUnsupported(
                "a local dependency outside the captured telescope",
            )));
        }
        let arguments: Vec<_> = captures
            .iter()
            .rev()
            .map(|local| Expr::fvar(local.id.clone()))
            .collect();
        for local in captures {
            self.tick()?;
            term.value = Expr::lam(
                local.user_name.clone(),
                local.type_.clone(),
                term.value
                    .abstract_fvar(&local.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                local.binder_info,
            );
            term.type_ = Expr::forall_e(
                local.user_name,
                local.type_,
                term.type_
                    .abstract_fvar(&local.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                local.binder_info,
            );
        }
        if term.value.has_fvar()
            || term.type_.has_fvar()
            || term.value.has_loose_bvars()
            || term.type_.has_loose_bvars()
        {
            return Err(failure(SourceInferenceError::Scope));
        }
        let levels: Vec<_> = parameters
            .iter()
            .enumerate()
            .map(|(index, _)| Name::str(Name::anonymous(), format!("u_{}", index + 1)))
            .collect();
        let renamed: Vec<_> = levels.iter().cloned().map(Level::param).collect();
        term.type_ = self.instantiate_params(&term.type_, &parameters, &renamed)?;
        term.value = self.instantiate_params(&term.value, &parameters, &renamed)?;
        let name = self.checked_auxiliary_lemma(term.type_, term.value, levels)?;
        let value = arguments.into_iter().fold(
            Expr::const_(name, parameters.into_iter().map(Level::param).collect()),
            Expr::app,
        );
        self.close_proof_goal(goal, value)
    }

    pub(super) fn checked_auxiliary_lemma(
        &mut self,
        type_: Expr,
        value: Expr,
        levels: Vec<Name>,
    ) -> Result<Name, NatDefinitionElabError> {
        let private = self.auxiliary_declarations_are_private();
        for index in 0..self.aux_lemma_cache.0.len() {
            self.tick()?;
            let entry = &self.aux_lemma_cache.0[index];
            if (!entry.private || private)
                && entry.type_.is_alpha_equiv(&type_)
                && entry.levels == levels
            {
                return Ok(entry.name.clone());
            }
        }
        if self.aux_lemma_cache.0.len() >= MAX_AUXILIARY_LEMMAS {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        let name = self.aux_decl_name(&Name::from_components(["_proof"]))?;
        self.expose_auxiliary_declaration(Declaration::Thm(TheoremVal {
            base: ConstantVal {
                name: name.clone(),
                level_params: levels.clone(),
                type_: type_.clone(),
            },
            value,
            all: vec![name.clone()],
        }))?;
        self.aux_lemma_cache.0.push(CachedLemma {
            type_,
            levels,
            name: name.clone(),
            private,
        });
        Ok(name)
    }

    /// Enter `private_decl% e` (`elabPrivateDecl`, `Lean/Elab/BuiltinTerm.lean:465-482`):
    /// reserve a public auxiliary name while exporting, then switch to the private world
    /// (`withoutExporting`) to elaborate `e`.
    pub(in crate::source) fn enter_private_decl(
        &mut self,
        infer_head_implicits: bool,
    ) -> Result<PrivateDeclState, NatDefinitionElabError> {
        self.enter_private_decl_inner(false, infer_head_implicits, None)
    }

    /// Header and body generators are independent. Select the public spelling
    /// while retaining the private environment for collision checks.
    fn public_auxiliary_name(
        &mut self,
        infix: &str,
        batch: bool,
    ) -> Result<Name, NatDefinitionElabError> {
        let temporary_names = self.aux_names.is_none();
        if temporary_names {
            let owner = self
                .diagnostic_declaration
                .clone()
                .ok_or_else(|| failure(SourceInferenceError::Scope))?;
            self.aux_names = Some(
                self.header_aux_names
                    .take()
                    .unwrap_or_else(|| tactics::AuxNames::new(owner, false)),
            );
        }
        let private = std::mem::replace(&mut self.private_auxiliary_declarations, false);
        let aux_name_result = self.aux_decl_name(&Name::from_components([infix]));
        self.private_auxiliary_declarations = private;
        let aux_name_result = aux_name_result.and_then(|name| {
            if batch {
                // A batch checks interfaces only after closing all goals. The
                // next lookup cannot yet see this name in either environment.
                self.aux_names
                    .as_mut()
                    .ok_or_else(|| failure(SourceInferenceError::Scope))?
                    .advance(1)?;
            }
            Ok(name)
        });
        if temporary_names {
            self.header_aux_names = self.aux_names.take();
        }
        aux_name_result
    }

    /// Reuse an already-elaborated, target-closed private proof for the exact
    /// same original `by ...` syntax span and closed goal type across retries
    /// of the same declaration (e.g. structural/course-of-values/equation passes),
    /// still admitting and kernel-checking both the private `Thm` and its public
    /// `Axiom` interface.
    pub(in crate::source) fn try_reuse_private_proof_tactic(
        &mut self,
        syntax: &Syntax,
        expected: Option<&Expr>,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        use fln_env::constants::AxiomVal;

        if self.private_proof_cache.0.is_empty() {
            return Ok(None);
        }
        let Some(span) = syntax_original_span(syntax) else {
            return Ok(None);
        };
        if !self
            .private_proof_cache
            .0
            .iter()
            .any(|entry| entry.span == span)
        {
            return Ok(None);
        }
        let Some(expected) = expected else {
            return Ok(None);
        };
        if !self.allow_auxiliary_declarations
            || (self.aux_names.is_none() && self.diagnostic_declaration.is_none())
            || self.private_decl_world.is_none()
        {
            return Ok(None);
        }
        let mut target = self.instantiate(expected)?;
        if target.has_expr_mvar() || target.has_level_mvar() {
            self.flush(false)?;
            self.resolve_instances(false)?;
            target = self.instantiate(expected)?;
        }
        if target.has_expr_mvar() || target.has_level_mvar() {
            return Ok(None);
        }
        struct ProofMatch {
            entry_index: usize,
            cached_value: Expr,
            closed_type: Expr,
            levels: Vec<Name>,
            arguments: Vec<Expr>,
            old_params: Vec<Name>,
        }
        let mut matched_entry = None;
        if self
            .private_proof_cache
            .0
            .iter()
            .any(|entry| entry.span == span && entry.target_only)
        {
            let mut sig_sources = Vec::new();
            let mut sig_ok = true;
            for source in decision::level_sources_in_order(&target, || self.tick())? {
                if matches!(source, decision::LevelSource::MVar(_)) {
                    sig_ok = false;
                    break;
                }
                if !sig_sources.contains(&source) {
                    sig_sources.push(source);
                }
            }
            let mut reads = self.elimination_reads(&target)?;
            let lctx = self.txn.lctx.clone();
            let mut captures = Vec::new();
            if sig_ok {
                for local in lctx.decls().iter().rev() {
                    self.tick()?;
                    if !reads.remove(&local.id) {
                        continue;
                    }
                    if local.value.is_some() {
                        sig_ok = false;
                        break;
                    }
                    let mut local = local.clone();
                    local.type_ = self.instantiate(&local.type_)?;
                    if local.type_.has_expr_mvar() || local.type_.has_level_mvar() {
                        sig_ok = false;
                        break;
                    }
                    reads.extend(self.elimination_reads(&local.type_)?);
                    for source in decision::level_sources_in_order(&local.type_, || self.tick())? {
                        if matches!(source, decision::LevelSource::MVar(_)) {
                            sig_ok = false;
                            break;
                        }
                        if !sig_sources.contains(&source) {
                            sig_sources.push(source);
                        }
                    }
                    if !sig_ok {
                        break;
                    }
                    captures.push(local);
                }
            }
            if sig_ok && reads.is_empty() {
                let arguments: Vec<_> = captures
                    .iter()
                    .rev()
                    .map(|local| Expr::fvar(local.id.clone()))
                    .collect();
                let mut closed_type = target.clone();
                for local in captures {
                    self.tick()?;
                    closed_type = Expr::forall_e(
                        local.user_name,
                        local.type_,
                        closed_type
                            .abstract_fvar(&local.id, 0)
                            .map_err(|_| failure(SourceInferenceError::Scope))?,
                        local.binder_info,
                    );
                }
                if !closed_type.has_fvar() && !closed_type.has_loose_bvars() {
                    let levels: Vec<_> = sig_sources
                        .iter()
                        .enumerate()
                        .map(|(index, _)| Name::str(Name::anonymous(), format!("u_{}", index + 1)))
                        .collect();
                    let old_params: Vec<_> = sig_sources
                        .iter()
                        .map(|source| match source {
                            decision::LevelSource::Param(name) => name.clone(),
                            decision::LevelSource::MVar(_) => unreachable!(),
                        })
                        .collect();
                    let new_param_levels: Vec<_> =
                        levels.iter().cloned().map(Level::param).collect();
                    if !old_params.is_empty() {
                        closed_type =
                            self.instantiate_params(&closed_type, &old_params, &new_param_levels)?;
                    }
                    for index in 0..self.private_proof_cache.0.len() {
                        self.tick()?;
                        let entry = &self.private_proof_cache.0[index];
                        if entry.target_only
                            && entry.span == span
                            && entry.type_ == closed_type
                            && entry.levels == levels
                        {
                            matched_entry = Some(ProofMatch {
                                entry_index: index,
                                cached_value: entry.value.clone(),
                                closed_type,
                                levels,
                                arguments,
                                old_params,
                            });
                            break;
                        }
                    }
                }
            }
        }
        // General path: entries that also captured extra context hypotheses (e.g.
        // `by omega` inside a recursive `where` helper using `hi : i ≠ 0`, `hk`, `h`).
        // Match the conclusion against `target` to bind target FVars, then resolve
        // every remaining hypothesis binder against exact type matches in `lctx`.
        if matched_entry.is_none() {
            let mut zeta_fuel = 1024usize;
            let target_zeta = zeta_expand_local_lets(&target, &self.txn.lctx, &mut zeta_fuel)
                .unwrap_or_else(|| target.clone());
            let lctx_decls: Vec<_> = self.txn.lctx.decls().to_vec();
            let mut instantiated_locals: Vec<(FVarId, Name, Expr, Expr, bool)> =
                Vec::with_capacity(lctx_decls.len());
            for local in &lctx_decls {
                self.tick()?;
                let ty = self.instantiate(&local.type_)?;
                let mut local_fuel = 512usize;
                let ty_zeta = zeta_expand_local_lets(&ty, &self.txn.lctx, &mut local_fuel)
                    .unwrap_or_else(|| ty.clone());
                instantiated_locals.push((
                    local.id.clone(),
                    local.user_name.clone(),
                    ty,
                    ty_zeta,
                    local.value.is_none(),
                ));
            }
            let cache_len = self.private_proof_cache.0.len();
            for index in 0..cache_len {
                self.tick()?;
                let entry = self.private_proof_cache.0[index].clone();
                if entry.target_only || entry.span != span || !entry.levels.is_empty() {
                    continue;
                }
                let capture_count = entry.capture_fvars.len();
                let mut binder_types = Vec::with_capacity(capture_count);
                let mut cursor = entry.type_.clone();
                let mut peeled = true;
                while binder_types.len() < capture_count {
                    match cursor.node() {
                        ExprNode::ForallE {
                            binder_type, body, ..
                        } => {
                            binder_types.push(binder_type.clone());
                            cursor = body.clone();
                        }
                        ExprNode::LetE { value, body, .. } => {
                            let Ok(next) = body.subst_loose(0, std::slice::from_ref(value)) else {
                                peeled = false;
                                break;
                            };
                            cursor = next;
                        }
                        _ => {
                            peeled = false;
                            break;
                        }
                    }
                }
                if !peeled {
                    continue;
                }
                while let ExprNode::LetE { value, body, .. } = cursor.node() {
                    let Ok(next) = body.subst_loose(0, std::slice::from_ref(value)) else {
                        peeled = false;
                        break;
                    };
                    cursor = next;
                }
                if !peeled {
                    continue;
                }
                let mut matched = vec![None; capture_count];
                if !match_abstracted_target(&cursor, &target_zeta, capture_count, &mut matched) {
                    continue;
                }
                let mut resolved_args: Vec<Expr> = Vec::with_capacity(capture_count);
                let mut all_ok = true;
                for (j, raw_binder_ty) in binder_types.iter().enumerate() {
                    self.tick()?;
                    let expected_ty = if j == 0 {
                        raw_binder_ty.clone()
                    } else {
                        let Ok(sub) = raw_binder_ty.subst_loose(0, &resolved_args) else {
                            all_ok = false;
                            break;
                        };
                        sub
                    };
                    if expected_ty.has_loose_bvars() {
                        all_ok = false;
                        break;
                    }
                    if let Some(arg) = matched[j].clone() {
                        let ExprNode::FVar { id } = arg.node() else {
                            all_ok = false;
                            break;
                        };
                        let found_ok =
                            instantiated_locals.iter().any(|(fid, _, ty, ty_zeta, _)| {
                                fid == id && (ty == &expected_ty || ty_zeta == &expected_ty)
                            });
                        if !found_ok {
                            all_ok = false;
                            break;
                        }
                        resolved_args.push(arg);
                    } else {
                        let orig_id = &entry.capture_fvars[j];
                        let orig_name = &entry.capture_names[j];
                        let ty_matches = |ty: &Expr, ty_zeta: &Expr| {
                            ty == &expected_ty || ty_zeta == &expected_ty
                        };
                        let chosen = instantiated_locals
                            .iter()
                            .find(|(fid, _, ty, ty_zeta, _)| {
                                fid == orig_id && ty_matches(ty, ty_zeta)
                            })
                            .or_else(|| {
                                (!orig_name.is_anonymous())
                                    .then(|| {
                                        instantiated_locals.iter().rev().find(
                                            |(_, uname, ty, ty_zeta, is_param)| {
                                                *is_param
                                                    && uname == orig_name
                                                    && ty_matches(ty, ty_zeta)
                                            },
                                        )
                                    })
                                    .flatten()
                            })
                            .or_else(|| {
                                instantiated_locals.iter().rev().find(
                                    |(_, _, ty, ty_zeta, is_param)| {
                                        *is_param && ty_matches(ty, ty_zeta)
                                    },
                                )
                            })
                            .or_else(|| {
                                instantiated_locals
                                    .iter()
                                    .rev()
                                    .find(|(_, _, ty, ty_zeta, _)| ty_matches(ty, ty_zeta))
                            });
                        let Some((fid, _, _, _, _)) = chosen else {
                            all_ok = false;
                            break;
                        };
                        resolved_args.push(Expr::fvar(fid.clone()));
                    }
                }
                if !all_ok {
                    continue;
                }
                let Ok(instantiated_body) = cursor.subst_loose(0, &resolved_args) else {
                    continue;
                };
                if instantiated_body != target_zeta {
                    continue;
                }
                matched_entry = Some(ProofMatch {
                    entry_index: index,
                    cached_value: entry.value,
                    closed_type: entry.type_,
                    levels: entry.levels,
                    arguments: resolved_args,
                    old_params: Vec::new(),
                });
                break;
            }
        }
        let Some(ProofMatch {
            entry_index,
            cached_value,
            closed_type,
            levels,
            arguments,
            old_params,
        }) = matched_entry
        else {
            return Ok(None);
        };
        let call_levels: Vec<_> = old_params.into_iter().map(Level::param).collect();
        let existing_name = self.private_proof_cache.0[entry_index]
            .admitted_name
            .clone();
        if let Some(info) = self.txn.env.find(&existing_name)
            && info.constant_val().type_ == closed_type
            && info.constant_val().level_params == levels
            && self
                .private_decl_world
                .as_ref()
                .is_some_and(|(priv_env, _)| priv_env.contains(&existing_name))
        {
            let value = arguments
                .into_iter()
                .fold(Expr::const_(existing_name, call_levels), Expr::app);
            return Ok(Some(Typed {
                value,
                type_: target,
            }));
        }
        let aux_name = self.public_auxiliary_name("_proof", false)?;
        let base = ConstantVal {
            name: aux_name.clone(),
            level_params: levels,
            type_: closed_type,
        };
        let full_decl = Declaration::Thm(TheoremVal {
            base: base.clone(),
            value: cached_value,
            all: vec![aux_name.clone()],
        });
        if let Some((mut raw_priv_env, _)) = self.private_decl_world.clone() {
            let existing: Vec<_> = self.auxiliary_declarations.clone();
            for decl in existing {
                if declaration_name(&decl).is_some_and(|name| !raw_priv_env.contains(name)) {
                    raw_priv_env = self.admit_auxiliary_into_env(&raw_priv_env, decl)?;
                }
            }
            raw_priv_env = self.admit_auxiliary_into_env(&raw_priv_env, full_decl.clone())?;
            if let Some((stored_env, _)) = self.private_decl_world.as_mut() {
                *stored_env = raw_priv_env;
            }
        } else {
            return Ok(None);
        }
        let interface = Declaration::Axiom(AxiomVal {
            base,
            is_unsafe: false,
        });
        let public_env = self.txn.env.clone();
        self.txn.env = self.admit_auxiliary_into_env(&public_env, interface)?;
        self.auxiliary_declarations.push(full_decl);
        self.auxiliary_visibility
            .private_bridge
            .insert(aux_name.clone());
        self.private_proof_cache.0[entry_index].admitted_name = aux_name.clone();
        let value = arguments
            .into_iter()
            .fold(Expr::const_(aux_name, call_levels), Expr::app);
        Ok(Some(Typed {
            value,
            type_: target,
        }))
    }

    /// Exit exporting mode for a `Prop`-valued `by ...` proof tactic inside a public
    /// declaration (`Lean/Elab/SyntheticMVars.lean:474-528`), abstracting the proof
    /// into a kernel-checked auxiliary theorem on exit.
    pub(in crate::source) fn enter_private_proof_tactic(
        &mut self,
        syntax: Option<&Syntax>,
    ) -> Result<PrivateDeclState, NatDefinitionElabError> {
        let span = syntax.and_then(syntax_original_span);
        self.enter_private_decl_inner(true, false, span)
    }

    fn enter_private_decl_inner(
        &mut self,
        for_proof_tactic: bool,
        infer_head_implicits: bool,
        syntax_span: Option<(usize, usize)>,
    ) -> Result<PrivateDeclState, NatDefinitionElabError> {
        if !self.allow_auxiliary_declarations
            || (self.aux_names.is_none() && self.diagnostic_declaration.is_none())
        {
            return Err(error(TacticError::AuxLemmaUnsupported(
                "private_decl% in a context that does not return auxiliary declarations",
            )));
        }
        let Some((mut priv_env, priv_scope)) = self.private_decl_world.clone() else {
            return Err(error(TacticError::AuxLemmaUnsupported(
                "private_decl% without a private module world",
            )));
        };
        // Only explicit private_decl% reserves its name before elaboration.
        // A tactic may create nested proofs or return a local directly.
        let private_decl_name = (!for_proof_tactic)
            .then(|| self.public_auxiliary_name("_private", false))
            .transpose()?;
        // Replay any earlier auxiliaries created in this declaration so the private world
        // stays coherent with the public world's prefix.
        let existing: Vec<_> = self.auxiliary_declarations.clone();
        for decl in existing {
            if declaration_name(&decl).is_some_and(|name| !priv_env.contains(name)) {
                priv_env = self.admit_auxiliary_into_env(&priv_env, decl)?;
            }
        }
        if let Some((stored_env, _)) = self.private_decl_world.as_mut() {
            *stored_env = priv_env.clone();
        }
        let priv_with_reducibility = priv_scope
            .local_reducibility
            .environment(&priv_env)
            .map_err(|error| {
                failure(SourceInferenceError::Unification(Box::new(
                    UnificationError::Reducibility(error),
                )))
            })?;
        let state = PrivateDeclState {
            private_decl_name,
            infer_head_implicits,
            syntax_span,
            aux_start: self.auxiliary_declarations.len(),
            saved_env: std::mem::replace(&mut self.txn.env, priv_with_reducibility),
            saved_instance_scopes: std::mem::replace(
                &mut self.source_scope.instance_scopes,
                priv_scope.instance_scopes.clone(),
            ),
            saved_symm_scopes: std::mem::replace(
                &mut self.source_scope.symm_scopes,
                priv_scope.symm_scopes.clone(),
            ),
            saved_ext_scopes: std::mem::replace(
                &mut self.source_scope.ext_scopes,
                priv_scope.ext_scopes.clone(),
            ),
            saved_custom_eliminator_scopes: std::mem::replace(
                &mut self.source_scope.custom_eliminator_scopes,
                priv_scope.custom_eliminator_scopes.clone(),
            ),
            saved_named_simp: std::mem::replace(
                &mut self.source_scope.named_simp,
                priv_scope.named_simp.clone(),
            ),
            saved_local_reducibility: std::mem::replace(
                &mut self.source_scope.local_reducibility,
                priv_scope.local_reducibility.clone(),
            ),
            saved_computability: std::mem::replace(
                &mut self.source_scope.computability,
                priv_scope.computability.clone(),
            ),
            saved_native: std::mem::replace(&mut self.native, priv_scope.native.clone()),
            saved_lctx: self.txn.lctx.clone(),
            saved_postponed_tactics: std::mem::take(&mut self.postponed_tactics),
            saved_postponed_eliminators: std::mem::take(&mut self.postponed_eliminators),
            saved_postponed_fields: std::mem::take(&mut self.postponed_fields),
            saved_postponed_coercions: std::mem::take(&mut self.postponed_coercions),
            saved_postponed_substs: std::mem::take(&mut self.postponed_substs),
            saved_instance_goals: std::mem::take(&mut self.instance_goals),
        };
        self.private_auxiliary_declarations = true;
        self.clear_world_caches();
        Ok(state)
    }

    fn restore_private_decl_postponed(&mut self, state: &mut PrivateDeclState) {
        let mut tactics = std::mem::take(&mut state.saved_postponed_tactics);
        tactics.append(&mut self.postponed_tactics);
        self.postponed_tactics = tactics;
        let mut eliminators = std::mem::take(&mut state.saved_postponed_eliminators);
        eliminators.append(&mut self.postponed_eliminators);
        self.postponed_eliminators = eliminators;
        let mut fields = std::mem::take(&mut state.saved_postponed_fields);
        fields.append(&mut self.postponed_fields);
        self.postponed_fields = fields;
        let mut coercions = std::mem::take(&mut state.saved_postponed_coercions);
        coercions.append(&mut self.postponed_coercions);
        self.postponed_coercions = coercions;
        let mut substs = std::mem::take(&mut state.saved_postponed_substs);
        substs.append(&mut self.postponed_substs);
        self.postponed_substs = substs;
        let mut instances = std::mem::take(&mut state.saved_instance_goals);
        instances.append(&mut self.instance_goals);
        self.instance_goals = instances;
    }

    /// Restore the public world cleanly after an aborted private proof attempt,
    /// discarding any nested auxiliaries created during the failed attempt while
    /// keeping spent heartbeats.
    pub(in crate::source) fn abort_private_decl(&mut self, mut state: PrivateDeclState) {
        self.txn.env = state.saved_env;
        self.source_scope.instance_scopes = state.saved_instance_scopes;
        self.source_scope.symm_scopes = state.saved_symm_scopes;
        self.source_scope.ext_scopes = state.saved_ext_scopes;
        self.source_scope.custom_eliminator_scopes = state.saved_custom_eliminator_scopes;
        self.source_scope.named_simp = state.saved_named_simp;
        self.source_scope.local_reducibility = state.saved_local_reducibility;
        self.source_scope.computability = state.saved_computability;
        self.native = state.saved_native;
        self.private_auxiliary_declarations = false;
        self.txn.lctx = state.saved_lctx;
        self.postponed_tactics = std::mem::take(&mut state.saved_postponed_tactics);
        self.postponed_eliminators = std::mem::take(&mut state.saved_postponed_eliminators);
        self.postponed_fields = std::mem::take(&mut state.saved_postponed_fields);
        self.postponed_coercions = std::mem::take(&mut state.saved_postponed_coercions);
        self.postponed_substs = std::mem::take(&mut state.saved_postponed_substs);
        self.instance_goals = std::mem::take(&mut state.saved_instance_goals);
        self.auxiliary_declarations.truncate(state.aux_start);
        self.clear_world_caches();
    }

    /// Enter the private module world for a speculative probe whose snapshot will
    /// be discarded afterwards (e.g. GuessLex termination-measure probing), without
    /// reserving an auxiliary declaration name. Returns `true` if the world changed.
    pub(in crate::source) fn enter_private_probe_world(
        &mut self,
    ) -> Result<bool, NatDefinitionElabError> {
        if self.private_auxiliary_declarations {
            return Ok(false);
        }
        let Some((mut priv_env, priv_scope)) = self.private_decl_world.clone() else {
            return Ok(false);
        };
        let existing: Vec<_> = self.auxiliary_declarations.clone();
        for decl in existing {
            if declaration_name(&decl).is_some_and(|name| !priv_env.contains(name)) {
                priv_env = self.admit_auxiliary_into_env(&priv_env, decl)?;
            }
        }
        let priv_with_reducibility = priv_scope
            .local_reducibility
            .environment(&priv_env)
            .map_err(|error| {
                failure(SourceInferenceError::Unification(Box::new(
                    UnificationError::Reducibility(error),
                )))
            })?;
        self.txn.env = priv_with_reducibility;
        self.source_scope.instance_scopes = priv_scope.instance_scopes.clone();
        self.source_scope.local_reducibility = priv_scope.local_reducibility.clone();
        self.source_scope.computability = priv_scope.computability.clone();
        self.native = priv_scope.native.clone();
        self.private_auxiliary_declarations = true;
        self.clear_world_caches();
        Ok(true)
    }

    /// Exit `private_decl% e`: close the privately elaborated term over captured locals,
    /// admit the full declaration in the private world, restore the public world, and admit
    /// only its public `Axiom` interface there (refusing any leaked private type).
    pub(in crate::source) fn finish_private_decl(
        &mut self,
        mut state: PrivateDeclState,
        term: Typed,
    ) -> Result<Typed, NatDefinitionElabError> {
        use fln_env::constants::{AxiomVal, DefinitionSafety, DefinitionVal, ReducibilityHints};

        self.flush(false)?;
        self.resolve_instances(false)?;
        self.txn.lctx = state.saved_lctx.clone();
        let mut term = self.finish_open_universes(term)?;
        let for_proof_tactic = state.private_decl_name.is_none();
        if for_proof_tactic
            && !term.type_.has_expr_mvar()
            && matches!(
                term.value.node(),
                ExprNode::FVar { id } if state.saved_lctx.find(id).is_some()
            )
        {
            // Match Lean 4 `SyntheticMVars.lean:522` (`if !e.isFVar`): a direct
            // public local hypothesis needs no auxiliary bridge theorem.
            self.restore_private_decl_postponed(&mut state);
            self.txn.env = state.saved_env;
            self.source_scope.instance_scopes = state.saved_instance_scopes;
            self.source_scope.symm_scopes = state.saved_symm_scopes;
            self.source_scope.ext_scopes = state.saved_ext_scopes;
            self.source_scope.custom_eliminator_scopes = state.saved_custom_eliminator_scopes;
            self.source_scope.named_simp = state.saved_named_simp;
            self.source_scope.local_reducibility = state.saved_local_reducibility;
            self.source_scope.computability = state.saved_computability;
            self.native = state.saved_native;
            self.private_auxiliary_declarations = false;
            self.clear_world_caches();
            return Ok(term);
        }
        if term.value.has_expr_mvar() || term.type_.has_expr_mvar() {
            return Err(error(TacticError::AuxLemmaUnsupported(
                "unresolved expression metavariables in private_decl%",
            )));
        }
        let mut call_type = term.type_.clone();
        // private_decl% parses at maxPrec. In `private_decl% f x` the
        // auxiliary closes over f before the outer application sees x.
        // Lean.Meta.Closure turns inferred metavariables into explicit
        // parameters. Keep @f, strict implicits and expected types intact.
        let mut parameters = Vec::new();
        if state.infer_head_implicits {
            let mut tail = term.type_.clone();
            while let ExprNode::ForallE {
                binder_type,
                binder_info: BinderInfo::Implicit,
                body,
                ..
            } = tail.node()
            {
                self.tick()?;
                parameters.push(binder_type.clone());
                tail = body.clone();
            }
            if !parameters.is_empty() {
                if term.value.has_loose_bvars() {
                    return Err(failure(SourceInferenceError::Scope));
                }
                term.type_ = tail;
                for index in (0..parameters.len()).rev() {
                    let index = u32::try_from(index)
                        .map_err(|_| failure(SourceInferenceError::ResourceLimit))?;
                    let arg =
                        Expr::bvar(index).map_err(|_| failure(SourceInferenceError::Scope))?;
                    term.value = Expr::app(term.value, arg);
                }
                for ty in parameters.iter().rev() {
                    term.value = Expr::lam(
                        Name::anonymous(),
                        ty.clone(),
                        term.value,
                        BinderInfo::Default,
                    );
                    term.type_ = Expr::forall_e(
                        Name::anonymous(),
                        ty.clone(),
                        term.type_,
                        BinderInfo::Default,
                    );
                }
            }
        }
        let mut sig_sources = Vec::new();
        for source in decision::level_sources_in_order(&term.type_, || self.tick())? {
            if !sig_sources.contains(&source) {
                sig_sources.push(source);
            }
        }
        let mut val_sources = Vec::new();
        for source in decision::level_sources_in_order(&term.value, || self.tick())? {
            if !val_sources.contains(&source) {
                val_sources.push(source);
            }
        }
        let mut type_closure_reads = self.elimination_reads(&term.type_)?;
        let mut reads = type_closure_reads.clone();
        reads.extend(self.elimination_reads(&term.value)?);
        let mut target_only_captures = true;
        let mut captures = Vec::new();
        for local in state.saved_lctx.decls().iter().rev() {
            self.tick()?;
            if !reads.remove(&local.id) {
                continue;
            }
            let in_type_closure = type_closure_reads.remove(&local.id);
            if local.value.is_some() || !in_type_closure {
                target_only_captures = false;
            }
            let mut local = local.clone();
            local.type_ = self.instantiate(&local.type_)?;
            if local.type_.has_expr_mvar() {
                return Err(error(TacticError::AuxLemmaUnsupported(
                    "unresolved local dependencies in private_decl%",
                )));
            }
            let local_type_reads = self.elimination_reads(&local.type_)?;
            if in_type_closure {
                type_closure_reads.extend(local_type_reads.iter().cloned());
            }
            reads.extend(local_type_reads);
            for source in decision::level_sources_in_order(&local.type_, || self.tick())? {
                if !sig_sources.contains(&source) {
                    sig_sources.push(source);
                }
            }
            if let Some(val) = local.value.as_mut() {
                *val = self.instantiate(val)?;
                if val.has_expr_mvar() {
                    return Err(error(TacticError::AuxLemmaUnsupported(
                        "unresolved let dependencies in private_decl%",
                    )));
                }
                reads.extend(self.elimination_reads(val)?);
                for source in decision::level_sources_in_order(val, || self.tick())? {
                    if !sig_sources.contains(&source) {
                        sig_sources.push(source);
                    }
                }
            }
            captures.push(local);
        }
        if !reads.is_empty() {
            return Err(error(TacticError::AuxLemmaUnsupported(
                "a local dependency outside the captured telescope in private_decl%",
            )));
        }
        let arguments: Vec<_> = captures
            .iter()
            .rev()
            .filter(|local| local.value.is_none())
            .map(|local| Expr::fvar(local.id.clone()))
            .collect();
        let capture_fvars: Vec<_> = captures
            .iter()
            .rev()
            .filter(|local| local.value.is_none())
            .map(|local| local.id.clone())
            .collect();
        let capture_names: Vec<_> = captures
            .iter()
            .rev()
            .filter(|local| local.value.is_none())
            .map(|local| local.user_name.clone())
            .collect();
        for local in captures {
            self.tick()?;
            if let Some(val) = local.value {
                term.value = Expr::let_e(
                    local.user_name.clone(),
                    local.type_.clone(),
                    val.clone(),
                    term.value
                        .abstract_fvar(&local.id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?,
                    false,
                );
                let abs_ty = term
                    .type_
                    .abstract_fvar(&local.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?;
                if abs_ty.has_loose_bvar(0) {
                    term.type_ = Expr::let_e(local.user_name, local.type_, val, abs_ty, false);
                }
            } else {
                term.value = Expr::lam(
                    local.user_name.clone(),
                    local.type_.clone(),
                    term.value
                        .abstract_fvar(&local.id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?,
                    local.binder_info,
                );
                term.type_ = Expr::forall_e(
                    local.user_name,
                    local.type_,
                    term.type_
                        .abstract_fvar(&local.id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?,
                    local.binder_info,
                );
            }
        }
        if term.value.has_fvar()
            || term.type_.has_fvar()
            || term.value.has_loose_bvars()
            || term.type_.has_loose_bvars()
        {
            return Err(failure(SourceInferenceError::Scope));
        }
        // Keep every level parameter from signature/body/captures plus every
        // open level mvar referenced in the signature or captured telescope.
        // Any open level mvar appearing ONLY inside the proof value is defaulted
        // to `0` so proof-internal holes never leak extra universe parameters
        // into public theorem signatures.
        let levels_from_sig_only = sig_sources
            .iter()
            .all(|source| matches!(source, decision::LevelSource::Param(_)))
            && val_sources.iter().all(|source| {
                !matches!(source, decision::LevelSource::Param(_)) || sig_sources.contains(source)
            });
        let mut sources = sig_sources;
        let mut proof_only_mvars = Vec::new();
        for source in val_sources {
            match &source {
                decision::LevelSource::Param(_) => {
                    if !sources.contains(&source) {
                        sources.push(source);
                    }
                }
                decision::LevelSource::MVar(id) => {
                    if !sources.contains(&source) {
                        proof_only_mvars.push(id.clone());
                    }
                }
            }
        }
        let levels: Vec<_> = sources
            .iter()
            .enumerate()
            .map(|(index, _)| Name::str(Name::anonymous(), format!("u_{}", index + 1)))
            .collect();
        let mut old_params = Vec::new();
        let mut new_param_levels = Vec::new();
        let mut uctx = crate::universe::UniverseStore::new();
        for (source, level_name) in sources.iter().zip(levels.iter()) {
            match source {
                decision::LevelSource::Param(name) => {
                    old_params.push(name.clone());
                    new_param_levels.push(Level::param(level_name.clone()));
                }
                decision::LevelSource::MVar(id) => {
                    uctx.assign(id.clone(), Level::param(level_name.clone()));
                }
            }
        }
        for id in proof_only_mvars {
            uctx.assign(id, Level::zero());
        }
        if !old_params.is_empty() {
            term.type_ = self.instantiate_params(&term.type_, &old_params, &new_param_levels)?;
            term.value = self.instantiate_params(&term.value, &old_params, &new_param_levels)?;
        }
        if term.type_.has_level_mvar() {
            term.type_ = uctx
                .instantiate_expr(&term.type_)
                .map_err(|_| failure(SourceInferenceError::ResourceLimit))?;
        }
        if term.value.has_level_mvar() {
            term.value = uctx
                .instantiate_expr(&term.value)
                .map_err(|_| failure(SourceInferenceError::ResourceLimit))?;
        }
        let sort = self
            .known_type(&term.type_)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let is_prop = matches!(self.whnf(&sort)?.node(), ExprNode::Sort { level } if level.normalize().is_zero());
        let aux_name = match &state.private_decl_name {
            Some(name) => name.clone(),
            None => self.public_auxiliary_name("_proof", false)?,
        };
        let base = ConstantVal {
            name: aux_name.clone(),
            level_params: levels,
            type_: term.type_.clone(),
        };
        let mut computable_data_bridge = false;
        // A tactic proof is a theorem. Explicit private_decl% uses
        // mkAuxDefinitionFor even when its result is a proof (BuiltinTerm.lean).
        let full_decl = if for_proof_tactic && is_prop {
            Declaration::Thm(TheoremVal {
                base: base.clone(),
                value: term.value,
                all: vec![aux_name.clone()],
            })
        } else {
            // Check computability in the private world before switching back to the
            // public world's `Axiom` interface (`Lean/Elab/BuiltinTerm.lean:477-478`).
            if !is_prop && !self.declaration_is_noncomputable && !self.noncomputable_definition {
                let saved_lctx = std::mem::take(&mut self.txn.lctx);
                let codegen = self.check_definition_codegen(&Typed {
                    value: term.value.clone(),
                    type_: term.type_.clone(),
                });
                self.txn.lctx = saved_lctx;
                let noncomp = codegen?;
                if noncomp {
                    self.noncomputable_definition = true;
                } else {
                    computable_data_bridge = true;
                }
            }
            Declaration::Defn(DefinitionVal {
                base: base.clone(),
                value: term.value,
                hints: ReducibilityHints::Regular(1),
                safety: DefinitionSafety::Safe,
                all: vec![aux_name.clone()],
            })
        };
        // Any auxiliaries generated inside `private_decl%` (before the bridge itself)
        // stay strictly private to the private world.
        let nested_aux: Vec<_> = self.auxiliary_declarations[state.aux_start..].to_vec();
        let nested_aux_empty = nested_aux.is_empty();
        for decl in &nested_aux {
            if let Some(name) = declaration_name(decl) {
                self.auxiliary_visibility.private_only.insert(name.clone());
            }
        }
        // Admit the full declaration once into the private world (kernel-checked!).
        if let Some((mut raw_priv_env, _)) = self.private_decl_world.clone() {
            for decl in nested_aux {
                if declaration_name(&decl).is_some_and(|name| !raw_priv_env.contains(name)) {
                    raw_priv_env = self.admit_auxiliary_into_env(&raw_priv_env, decl)?;
                }
            }
            raw_priv_env = self.admit_auxiliary_into_env(&raw_priv_env, full_decl.clone())?;
            if let Some((stored_env, _)) = self.private_decl_world.as_mut() {
                *stored_env = raw_priv_env;
            }
        } else {
            let priv_checked_env = self.txn.env.clone();
            let _ = self.admit_auxiliary_into_env(&priv_checked_env, full_decl.clone())?;
        }
        // Restore the public world, then admit ONLY the public `Axiom` interface
        // (mechanically rejecting any private constant leaking into the type).
        self.restore_private_decl_postponed(&mut state);
        self.txn.env = state.saved_env;
        self.source_scope.instance_scopes = state.saved_instance_scopes;
        self.source_scope.symm_scopes = state.saved_symm_scopes;
        self.source_scope.ext_scopes = state.saved_ext_scopes;
        self.source_scope.custom_eliminator_scopes = state.saved_custom_eliminator_scopes;
        self.source_scope.named_simp = state.saved_named_simp;
        self.source_scope.local_reducibility = state.saved_local_reducibility;
        self.source_scope.computability = state.saved_computability;
        self.native = state.saved_native;
        self.private_auxiliary_declarations = false;
        self.clear_world_caches();
        let interface = Declaration::Axiom(AxiomVal {
            base,
            is_unsafe: false,
        });
        let public_env = self.txn.env.clone();
        self.txn.env = self.admit_auxiliary_into_env(&public_env, interface)?;
        if let (Some(span), Declaration::Thm(thm)) = (state.syntax_span, &full_decl)
            && for_proof_tactic
            && is_prop
            && levels_from_sig_only
            && nested_aux_empty
            && parameters.is_empty()
            && self.private_proof_cache.0.len() < MAX_AUXILIARY_LEMMAS
            && !self.private_proof_cache.0.iter().any(|entry| {
                entry.span == span
                    && entry.type_ == thm.base.type_
                    && entry.levels == thm.base.level_params
            })
        {
            self.private_proof_cache.0.push(CachedPrivateProof {
                span,
                type_: thm.base.type_.clone(),
                levels: thm.base.level_params.clone(),
                value: thm.value.clone(),
                admitted_name: aux_name.clone(),
                capture_fvars,
                capture_names,
                target_only: target_only_captures,
            });
        }
        self.auxiliary_declarations.push(full_decl);
        self.auxiliary_visibility
            .private_bridge
            .insert(aux_name.clone());
        if computable_data_bridge {
            self.auxiliary_visibility
                .computable_private_bridge
                .insert(aux_name.clone());
        }
        let call_levels = sources
            .into_iter()
            .map(|source| match source {
                decision::LevelSource::Param(name) => Level::param(name),
                decision::LevelSource::MVar(id) => Level::mvar(id),
            })
            .collect();
        let mut value = arguments
            .into_iter()
            .fold(Expr::const_(aux_name, call_levels), Expr::app);
        // Allocate the application holes after restoring the public world.
        // Later arguments solve them with the ordinary source unifier.
        for _ in parameters {
            let ExprNode::ForallE {
                binder_type, body, ..
            } = call_type.node()
            else {
                return Err(failure(SourceInferenceError::Scope));
            };
            let argument = self.hole(binder_type.clone())?;
            call_type = self.substitute(body, &argument)?;
            value = Expr::app(value, argument);
        }
        Ok(Typed {
            value,
            type_: call_type,
        })
    }

    /// Exit private proof mode for a batch of `Prop`-valued goals solved together
    /// (such as `where finally` inside an `@[expose] public def`): admit each
    /// non-trivial proof as a private auxiliary theorem in the private world,
    /// restore the public world once, and admit each public `Axiom` interface
    /// there so no private constant can leak into an exposed signature or body.
    pub(in crate::source) fn finish_private_proof_batch(
        &mut self,
        mut state: PrivateDeclState,
        proofs: Vec<(LocalContext, Typed)>,
    ) -> Result<Vec<Typed>, NatDefinitionElabError> {
        let build = self.prepare_private_proof_batch(state.aux_start, proofs);
        let (prepared, full_decls, public_interfaces) = match build {
            Ok(ready) => ready,
            Err(err) => {
                self.abort_private_decl(state);
                return Err(err);
            }
        };
        self.restore_private_decl_postponed(&mut state);
        self.txn.env = state.saved_env;
        self.source_scope.instance_scopes = state.saved_instance_scopes;
        self.source_scope.symm_scopes = state.saved_symm_scopes;
        self.source_scope.ext_scopes = state.saved_ext_scopes;
        self.source_scope.custom_eliminator_scopes = state.saved_custom_eliminator_scopes;
        self.source_scope.named_simp = state.saved_named_simp;
        self.source_scope.local_reducibility = state.saved_local_reducibility;
        self.source_scope.computability = state.saved_computability;
        self.native = state.saved_native;
        self.private_auxiliary_declarations = false;
        self.txn.lctx = state.saved_lctx;
        self.clear_world_caches();
        for (aux_name, interface) in public_interfaces {
            let public_env = self.txn.env.clone();
            self.txn.env = self.admit_auxiliary_into_env(&public_env, interface)?;
            self.auxiliary_visibility.private_bridge.insert(aux_name);
        }
        self.auxiliary_declarations.extend(full_decls);
        Ok(prepared)
    }

    #[allow(clippy::type_complexity)]
    fn prepare_private_proof_batch(
        &mut self,
        aux_start: usize,
        proofs: Vec<(LocalContext, Typed)>,
    ) -> Result<(Vec<Typed>, Vec<Declaration>, Vec<(Name, Declaration)>), NatDefinitionElabError>
    {
        use fln_env::constants::AxiomVal;

        self.flush(false)?;
        self.resolve_instances(false)?;
        let mut prepared = Vec::with_capacity(proofs.len());
        let mut full_decls = Vec::new();
        let mut public_interfaces = Vec::new();
        for (goal_lctx, raw_term) in proofs {
            self.txn.lctx = goal_lctx.clone();
            let mut term = self.finish_open_universes(raw_term)?;
            if !term.type_.has_expr_mvar()
                && matches!(
                    term.value.node(),
                    ExprNode::FVar { id } if goal_lctx.find(id).is_some()
                )
            {
                prepared.push(term);
                continue;
            }
            if term.value.has_expr_mvar() || term.type_.has_expr_mvar() {
                return Err(error(TacticError::AuxLemmaUnsupported(
                    "unresolved expression metavariables in private where-finally proof",
                )));
            }
            let call_type = term.type_.clone();
            let mut sig_sources = Vec::new();
            for source in decision::level_sources_in_order(&term.type_, || self.tick())? {
                if !sig_sources.contains(&source) {
                    sig_sources.push(source);
                }
            }
            let mut val_sources = Vec::new();
            for source in decision::level_sources_in_order(&term.value, || self.tick())? {
                if !val_sources.contains(&source) {
                    val_sources.push(source);
                }
            }
            let mut reads = self.elimination_reads(&term.type_)?;
            reads.extend(self.elimination_reads(&term.value)?);
            let mut captures = Vec::new();
            for local in goal_lctx.decls().iter().rev() {
                self.tick()?;
                if !reads.remove(&local.id) {
                    continue;
                }
                let mut local = local.clone();
                local.type_ = self.instantiate(&local.type_)?;
                if local.type_.has_expr_mvar() {
                    return Err(error(TacticError::AuxLemmaUnsupported(
                        "unresolved local dependencies in private where-finally proof",
                    )));
                }
                reads.extend(self.elimination_reads(&local.type_)?);
                for source in decision::level_sources_in_order(&local.type_, || self.tick())? {
                    if !sig_sources.contains(&source) {
                        sig_sources.push(source);
                    }
                }
                if let Some(val) = local.value.as_mut() {
                    *val = self.instantiate(val)?;
                    if val.has_expr_mvar() {
                        return Err(error(TacticError::AuxLemmaUnsupported(
                            "unresolved let dependencies in private where-finally proof",
                        )));
                    }
                    reads.extend(self.elimination_reads(val)?);
                    for source in decision::level_sources_in_order(val, || self.tick())? {
                        if !sig_sources.contains(&source) {
                            sig_sources.push(source);
                        }
                    }
                }
                captures.push(local);
            }
            if !reads.is_empty() {
                return Err(error(TacticError::AuxLemmaUnsupported(
                    "a local dependency outside the captured telescope in private where-finally proof",
                )));
            }
            let arguments: Vec<_> = captures
                .iter()
                .rev()
                .filter(|local| local.value.is_none())
                .map(|local| Expr::fvar(local.id.clone()))
                .collect();
            for local in captures {
                self.tick()?;
                if let Some(val) = local.value {
                    term.value = Expr::let_e(
                        local.user_name.clone(),
                        local.type_.clone(),
                        val.clone(),
                        term.value
                            .abstract_fvar(&local.id, 0)
                            .map_err(|_| failure(SourceInferenceError::Scope))?,
                        false,
                    );
                    let abs_ty = term
                        .type_
                        .abstract_fvar(&local.id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?;
                    if abs_ty.has_loose_bvar(0) {
                        term.type_ = Expr::let_e(local.user_name, local.type_, val, abs_ty, false);
                    }
                } else {
                    term.value = Expr::lam(
                        local.user_name.clone(),
                        local.type_.clone(),
                        term.value
                            .abstract_fvar(&local.id, 0)
                            .map_err(|_| failure(SourceInferenceError::Scope))?,
                        local.binder_info,
                    );
                    term.type_ = Expr::forall_e(
                        local.user_name,
                        local.type_,
                        term.type_
                            .abstract_fvar(&local.id, 0)
                            .map_err(|_| failure(SourceInferenceError::Scope))?,
                        local.binder_info,
                    );
                }
            }
            if term.value.has_fvar()
                || term.type_.has_fvar()
                || term.value.has_loose_bvars()
                || term.type_.has_loose_bvars()
            {
                return Err(failure(SourceInferenceError::Scope));
            }
            let mut sources = sig_sources;
            let mut proof_only_mvars = Vec::new();
            for source in val_sources {
                match &source {
                    decision::LevelSource::Param(_) => {
                        if !sources.contains(&source) {
                            sources.push(source);
                        }
                    }
                    decision::LevelSource::MVar(id) => {
                        if !sources.contains(&source) {
                            proof_only_mvars.push(id.clone());
                        }
                    }
                }
            }
            let levels: Vec<_> = sources
                .iter()
                .enumerate()
                .map(|(index, _)| Name::str(Name::anonymous(), format!("u_{}", index + 1)))
                .collect();
            let mut old_params = Vec::new();
            let mut new_param_levels = Vec::new();
            let mut uctx = crate::universe::UniverseStore::new();
            for (source, level_name) in sources.iter().zip(levels.iter()) {
                match source {
                    decision::LevelSource::Param(name) => {
                        old_params.push(name.clone());
                        new_param_levels.push(Level::param(level_name.clone()));
                    }
                    decision::LevelSource::MVar(id) => {
                        uctx.assign(id.clone(), Level::param(level_name.clone()));
                    }
                }
            }
            for id in proof_only_mvars {
                uctx.assign(id, Level::zero());
            }
            if !old_params.is_empty() {
                term.type_ =
                    self.instantiate_params(&term.type_, &old_params, &new_param_levels)?;
                term.value =
                    self.instantiate_params(&term.value, &old_params, &new_param_levels)?;
            }
            if term.type_.has_level_mvar() {
                term.type_ = uctx
                    .instantiate_expr(&term.type_)
                    .map_err(|_| failure(SourceInferenceError::ResourceLimit))?;
            }
            if term.value.has_level_mvar() {
                term.value = uctx
                    .instantiate_expr(&term.value)
                    .map_err(|_| failure(SourceInferenceError::ResourceLimit))?;
            }
            let aux_name = self.public_auxiliary_name("_proof", true)?;
            let base = ConstantVal {
                name: aux_name.clone(),
                level_params: levels,
                type_: term.type_,
            };
            full_decls.push(Declaration::Thm(TheoremVal {
                base: base.clone(),
                value: term.value,
                all: vec![aux_name.clone()],
            }));
            public_interfaces.push((
                aux_name.clone(),
                Declaration::Axiom(AxiomVal {
                    base,
                    is_unsafe: false,
                }),
            ));
            let call_levels = sources
                .into_iter()
                .map(|source| match source {
                    decision::LevelSource::Param(name) => Level::param(name),
                    decision::LevelSource::MVar(id) => Level::mvar(id),
                })
                .collect();
            let value = arguments
                .into_iter()
                .fold(Expr::const_(aux_name, call_levels), Expr::app);
            prepared.push(Typed {
                value,
                type_: call_type,
            });
        }
        let nested_aux: Vec<_> = self.auxiliary_declarations[aux_start..].to_vec();
        for decl in &nested_aux {
            if let Some(name) = declaration_name(decl) {
                self.auxiliary_visibility.private_only.insert(name.clone());
            }
        }
        if let Some((mut raw_priv_env, _)) = self.private_decl_world.clone() {
            for decl in nested_aux {
                if declaration_name(&decl).is_some_and(|name| !raw_priv_env.contains(name)) {
                    raw_priv_env = self.admit_auxiliary_into_env(&raw_priv_env, decl)?;
                }
            }
            for full_decl in &full_decls {
                raw_priv_env = self.admit_auxiliary_into_env(&raw_priv_env, full_decl.clone())?;
            }
            if let Some((stored_env, _)) = self.private_decl_world.as_mut() {
                *stored_env = raw_priv_env;
            }
        } else {
            let mut priv_checked_env = self.txn.env.clone();
            for full_decl in &full_decls {
                priv_checked_env =
                    self.admit_auxiliary_into_env(&priv_checked_env, full_decl.clone())?;
            }
        }
        Ok((prepared, full_decls, public_interfaces))
    }

    /// Mirror Lean 4's `abstractNestedProofs` (`Lean/Meta/AbstractNestedProofs.lean`)
    /// for `Prop`-valued `by ...` proofs embedded inside a non-`module` declaration
    /// header (e.g. subtype witnesses `⟨x, by simpa ...⟩` in a theorem statement):
    /// hoist closed proofs into a kernel-checked auxiliary theorem `<decl>._proof_k`
    /// so later tactics and unification in the proof body do not repeatedly traverse
    /// giant inlined proof terms. Falls back cleanly to `term` unchanged whenever
    /// the proof is trivial or references open expression metavariables.
    pub(in crate::source) fn try_abstract_header_proof(
        &mut self,
        saved_lctx: LocalContext,
        term: Typed,
    ) -> Result<Typed, NatDefinitionElabError> {
        self.flush(false)?;
        self.resolve_instances(false)?;
        self.txn.lctx = saved_lctx.clone();
        let orig_value = self.instantiate(&term.value)?;
        let orig_type = self.instantiate(&term.type_)?;
        let fallback = Typed {
            value: orig_value.clone(),
            type_: orig_type.clone(),
        };
        if matches!(
            orig_value.node(),
            ExprNode::FVar { .. }
                | ExprNode::Const { .. }
                | ExprNode::BVar { .. }
                | ExprNode::Sort { .. }
                | ExprNode::Lit { .. }
        ) || orig_value.has_expr_mvar()
            || orig_type.has_expr_mvar()
            || orig_value.has_loose_bvars()
            || orig_type.has_loose_bvars()
            || self.aux_lemma_cache.0.len() >= MAX_AUXILIARY_LEMMAS
        {
            return Ok(fallback);
        }
        let mut sig_sources = Vec::new();
        for source in decision::level_sources_in_order(&orig_type, || self.tick())? {
            if !sig_sources.contains(&source) {
                sig_sources.push(source);
            }
        }
        let mut val_sources = Vec::new();
        for source in decision::level_sources_in_order(&orig_value, || self.tick())? {
            if !val_sources.contains(&source) {
                val_sources.push(source);
            }
        }
        let mut reads = self.elimination_reads(&orig_type)?;
        reads.extend(self.elimination_reads(&orig_value)?);
        let mut captures = Vec::new();
        for local in saved_lctx.decls().iter().rev() {
            self.tick()?;
            if !reads.remove(&local.id) {
                continue;
            }
            let mut local = local.clone();
            local.type_ = self.instantiate(&local.type_)?;
            if local.type_.has_expr_mvar() {
                return Ok(fallback);
            }
            reads.extend(self.elimination_reads(&local.type_)?);
            for source in decision::level_sources_in_order(&local.type_, || self.tick())? {
                if !sig_sources.contains(&source) {
                    sig_sources.push(source);
                }
            }
            if let Some(val) = local.value.as_mut() {
                *val = self.instantiate(val)?;
                if val.has_expr_mvar() {
                    return Ok(fallback);
                }
                reads.extend(self.elimination_reads(val)?);
                for source in decision::level_sources_in_order(val, || self.tick())? {
                    if !sig_sources.contains(&source) {
                        sig_sources.push(source);
                    }
                }
            }
            captures.push(local);
        }
        if !reads.is_empty() {
            return Ok(fallback);
        }
        let arguments: Vec<_> = captures
            .iter()
            .rev()
            .filter(|local| local.value.is_none())
            .map(|local| Expr::fvar(local.id.clone()))
            .collect();
        let mut closed_value = orig_value;
        let mut closed_type = orig_type.clone();
        for local in captures {
            self.tick()?;
            if let Some(val) = local.value {
                closed_value = Expr::let_e(
                    local.user_name.clone(),
                    local.type_.clone(),
                    val.clone(),
                    closed_value
                        .abstract_fvar(&local.id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?,
                    false,
                );
                let abs_ty = closed_type
                    .abstract_fvar(&local.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?;
                if abs_ty.has_loose_bvar(0) {
                    closed_type = Expr::let_e(local.user_name, local.type_, val, abs_ty, false);
                }
            } else {
                closed_value = Expr::lam(
                    local.user_name.clone(),
                    local.type_.clone(),
                    closed_value
                        .abstract_fvar(&local.id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?,
                    local.binder_info,
                );
                closed_type = Expr::forall_e(
                    local.user_name,
                    local.type_,
                    closed_type
                        .abstract_fvar(&local.id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?,
                    local.binder_info,
                );
            }
        }
        if closed_value.has_fvar()
            || closed_type.has_fvar()
            || closed_value.has_loose_bvars()
            || closed_type.has_loose_bvars()
        {
            return Ok(fallback);
        }
        let mut sources = sig_sources;
        let mut proof_only_mvars = Vec::new();
        for source in val_sources {
            match &source {
                decision::LevelSource::Param(_) => {
                    if !sources.contains(&source) {
                        sources.push(source);
                    }
                }
                decision::LevelSource::MVar(id) => {
                    if !sources.contains(&source) {
                        proof_only_mvars.push(id.clone());
                    }
                }
            }
        }
        let levels: Vec<_> = sources
            .iter()
            .enumerate()
            .map(|(index, _)| Name::str(Name::anonymous(), format!("u_{}", index + 1)))
            .collect();
        let mut old_params = Vec::new();
        let mut new_param_levels = Vec::new();
        let mut uctx = crate::universe::UniverseStore::new();
        for (source, level_name) in sources.iter().zip(levels.iter()) {
            match source {
                decision::LevelSource::Param(name) => {
                    old_params.push(name.clone());
                    new_param_levels.push(Level::param(level_name.clone()));
                }
                decision::LevelSource::MVar(id) => {
                    uctx.assign(id.clone(), Level::param(level_name.clone()));
                }
            }
        }
        for id in proof_only_mvars {
            uctx.assign(id, Level::zero());
        }
        if !old_params.is_empty() {
            closed_type = self.instantiate_params(&closed_type, &old_params, &new_param_levels)?;
            closed_value =
                self.instantiate_params(&closed_value, &old_params, &new_param_levels)?;
        }
        if closed_type.has_level_mvar() {
            closed_type = uctx
                .instantiate_expr(&closed_type)
                .map_err(|_| failure(SourceInferenceError::ResourceLimit))?;
        }
        if closed_value.has_level_mvar() {
            closed_value = uctx
                .instantiate_expr(&closed_value)
                .map_err(|_| failure(SourceInferenceError::ResourceLimit))?;
        }
        let Some(sort) = self.known_type(&closed_type)? else {
            return Ok(fallback);
        };
        if !matches!(self.whnf(&sort)?.node(), ExprNode::Sort { level } if level.normalize().is_zero())
        {
            return Ok(fallback);
        }
        let mut aux_name = None;
        for index in 0..self.aux_lemma_cache.0.len() {
            self.tick()?;
            let entry = &self.aux_lemma_cache.0[index];
            if !entry.private && entry.type_.is_alpha_equiv(&closed_type) && entry.levels == levels
            {
                aux_name = Some(entry.name.clone());
                break;
            }
        }
        let aux_name = match aux_name {
            Some(name) => name,
            None => {
                let temporary_names = self.aux_names.is_none();
                if temporary_names {
                    let Some(owner) = self.diagnostic_declaration.clone() else {
                        return Ok(fallback);
                    };
                    self.aux_names = Some(
                        self.header_aux_names
                            .take()
                            .unwrap_or_else(|| tactics::AuxNames::new(owner, false)),
                    );
                }
                let reserved = self.aux_decl_name(&Name::from_components(["_proof"]));
                if temporary_names {
                    self.header_aux_names = self.aux_names.take();
                }
                let name = reserved?;
                self.expose_auxiliary_declaration(Declaration::Thm(TheoremVal {
                    base: ConstantVal {
                        name: name.clone(),
                        level_params: levels.clone(),
                        type_: closed_type.clone(),
                    },
                    value: closed_value,
                    all: vec![name.clone()],
                }))?;
                self.aux_lemma_cache.0.push(CachedLemma {
                    type_: closed_type,
                    levels,
                    name: name.clone(),
                    private: false,
                });
                name
            }
        };
        let call_levels = sources
            .into_iter()
            .map(|source| match source {
                decision::LevelSource::Param(name) => Level::param(name),
                decision::LevelSource::MVar(id) => Level::mvar(id),
            })
            .collect();
        let value = arguments
            .into_iter()
            .fold(Expr::const_(aux_name, call_levels), Expr::app);
        Ok(Typed {
            value,
            type_: orig_type,
        })
    }

    /// Mirror Lean 4's `Meta.abstractNestedProofs` (`Lean/Meta/AbstractNestedProofs.lean`):
    /// traverse a non-proof expression `expr` and hoist every non-trivial nested proof
    /// subterm (without `sorryAx` and not `Lean.Grind.nestedProof`) into a K1-checked
    /// auxiliary theorem `<owner>._proof_k` before admitting the owner definition.
    fn visit_nested_proofs(
        &mut self,
        expr: &Expr,
        state: &mut NestedProofState,
        depth: usize,
    ) -> Result<Expr, NatDefinitionElabError> {
        self.tick()?;
        if is_atomic_expr(expr) || depth >= MAX_NESTED_PROOF_DEPTH {
            return Ok(expr.clone());
        }
        if let Some(cached) = state.visit_cache.get(expr) {
            return Ok(cached.clone());
        }
        // While the declaration is open, type inference also opens binders.
        // Skipping those visits changes the hygienic names of subsequent
        // binders. A detached post-pass has its own name supply, so it can
        // skip inference entirely for syntactically trivial expressions.
        let candidate = self.nested_proof_candidate(expr, &state.orig_env);
        let proof_type = if state.in_declaration || candidate {
            self.proof_expr_type(expr)?
        } else {
            None
        };
        let result =
            if let Some(raw_type) = proof_type.filter(|_| candidate && !expr_has_sorry(expr)) {
                match self.abstract_nested_proof_subterm(expr, raw_type, state, depth + 1)? {
                    Some(replacement) => replacement,
                    None => self.visit_nested_proof_children(expr, state, depth + 1)?,
                }
            } else {
                self.visit_nested_proof_children(expr, state, depth + 1)?
            };
        if state.visit_cache.len() < MAX_NESTED_PROOF_CACHE && depth + 1 < MAX_NESTED_PROOF_DEPTH {
            state.visit_cache.insert(expr.clone(), result.clone());
        }
        Ok(result)
    }

    fn visit_nested_proof_children(
        &mut self,
        expr: &Expr,
        state: &mut NestedProofState,
        depth: usize,
    ) -> Result<Expr, NatDefinitionElabError> {
        match expr.node() {
            ExprNode::Lam { .. } | ExprNode::LetE { .. } => {
                enum OpenedBinder {
                    Lam {
                        id: FVarId,
                        name: Name,
                        type_: Expr,
                        info: BinderInfo,
                    },
                    Let {
                        id: FVarId,
                        name: Name,
                        type_: Expr,
                        value: Expr,
                        non_dep: bool,
                    },
                }
                let checkpoint = self.txn.lctx.len();
                let mut binders = Vec::new();
                let mut cur = expr.clone();
                let result = (|| -> Result<Expr, NatDefinitionElabError> {
                    loop {
                        self.tick()?;
                        match cur.node() {
                            ExprNode::Lam {
                                binder_name,
                                binder_type,
                                body,
                                binder_info,
                            } => {
                                let name = binder_name.clone();
                                let info = *binder_info;
                                let raw_ty = binder_type.clone();
                                let body = body.clone();
                                let visited_ty = self.visit_nested_proofs(&raw_ty, state, depth)?;
                                let id = FVarId(self.fresh_name()?);
                                self.txn.lctx.add_param(
                                    id.clone(),
                                    name.clone(),
                                    visited_ty.clone(),
                                    info,
                                );
                                cur = self.substitute(&body, &Expr::fvar(id.clone()))?;
                                binders.push(OpenedBinder::Lam {
                                    id,
                                    name,
                                    type_: visited_ty,
                                    info,
                                });
                            }
                            ExprNode::LetE {
                                decl_name,
                                type_,
                                value,
                                body,
                                non_dep,
                            } => {
                                let name = decl_name.clone();
                                let raw_ty = type_.clone();
                                let raw_val = value.clone();
                                let body = body.clone();
                                let non_dep = *non_dep;
                                let synthetic_internal =
                                    name.to_display_string().starts_with("_fln_structural");
                                let (visited_ty, visited_val) = if synthetic_internal {
                                    (raw_ty, raw_val)
                                } else {
                                    (
                                        self.visit_nested_proofs(&raw_ty, state, depth)?,
                                        self.visit_nested_proofs(&raw_val, state, depth)?,
                                    )
                                };
                                let id = FVarId(self.fresh_name()?);
                                self.txn.lctx.add_let(
                                    id.clone(),
                                    name.clone(),
                                    visited_ty.clone(),
                                    visited_val.clone(),
                                );
                                cur = self.substitute(&body, &Expr::fvar(id.clone()))?;
                                binders.push(OpenedBinder::Let {
                                    id,
                                    name,
                                    type_: visited_ty,
                                    value: visited_val,
                                    non_dep,
                                });
                            }
                            _ => break,
                        }
                    }
                    let mut out = self.visit_nested_proofs(&cur, state, depth)?;
                    for binder in binders.into_iter().rev() {
                        self.tick()?;
                        out = match binder {
                            OpenedBinder::Lam {
                                id,
                                name,
                                type_,
                                info,
                            } => Expr::lam(
                                name,
                                type_,
                                out.abstract_fvar(&id, 0)
                                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                                info,
                            ),
                            OpenedBinder::Let {
                                id,
                                name,
                                type_,
                                value,
                                non_dep,
                            } => Expr::let_e(
                                name,
                                type_,
                                value,
                                out.abstract_fvar(&id, 0)
                                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                                non_dep,
                            ),
                        };
                    }
                    Ok(out)
                })();
                self.txn.lctx.truncate(checkpoint);
                result
            }
            ExprNode::ForallE { .. } => {
                let checkpoint = self.txn.lctx.len();
                let mut binders = Vec::new();
                let mut cur = expr.clone();
                let result = (|| -> Result<Expr, NatDefinitionElabError> {
                    while let ExprNode::ForallE {
                        binder_name,
                        binder_type,
                        body,
                        binder_info,
                    } = cur.node()
                    {
                        self.tick()?;
                        let name = binder_name.clone();
                        let info = *binder_info;
                        let raw_ty = binder_type.clone();
                        let body = body.clone();
                        let visited_ty = self.visit_nested_proofs(&raw_ty, state, depth)?;
                        let id = FVarId(self.fresh_name()?);
                        self.txn
                            .lctx
                            .add_param(id.clone(), name.clone(), visited_ty.clone(), info);
                        cur = self.substitute(&body, &Expr::fvar(id.clone()))?;
                        binders.push((id, name, visited_ty, info));
                    }
                    let mut out = self.visit_nested_proofs(&cur, state, depth)?;
                    for (id, name, type_, info) in binders.into_iter().rev() {
                        self.tick()?;
                        out = Expr::forall_e(
                            name,
                            type_,
                            out.abstract_fvar(&id, 0)
                                .map_err(|_| failure(SourceInferenceError::Scope))?,
                            info,
                        );
                    }
                    Ok(out)
                })();
                self.txn.lctx.truncate(checkpoint);
                result
            }
            ExprNode::MData { data, expr } => {
                let inner = self.visit_nested_proofs(expr, state, depth)?;
                Ok(Expr::mdata(data.clone(), inner))
            }
            ExprNode::Proj {
                struct_name,
                idx,
                expr,
            } => {
                let inner = self.visit_nested_proofs(expr, state, depth)?;
                Ok(Expr::proj(struct_name.clone(), *idx, inner))
            }
            ExprNode::App { .. } => {
                let mut args = Vec::new();
                let mut head = expr;
                while let ExprNode::App { f, a } = head.node() {
                    args.push(a.clone());
                    head = f;
                }
                args.reverse();
                let mut out = self.visit_nested_proofs(head, state, depth)?;
                for arg in &args {
                    let visited = self.visit_nested_proofs(arg, state, depth)?;
                    out = Expr::app(out, visited);
                }
                Ok(out)
            }
            _ => Ok(expr.clone()),
        }
    }

    fn proof_expr_type(&mut self, expr: &Expr) -> Result<Option<Expr>, NatDefinitionElabError> {
        let Some(ty) = self.known_type(expr)? else {
            return Ok(None);
        };
        let Some(sort) = self.known_type(&ty)? else {
            return Ok(None);
        };
        if matches!(
            self.whnf(&sort)?.node(),
            ExprNode::Sort { level } if level.normalize().is_zero()
        ) {
            Ok(Some(ty))
        } else {
            Ok(None)
        }
    }

    fn nested_proof_candidate(&self, expr: &Expr, orig_env: &Environment) -> bool {
        if matches!(
            expr.node(),
            ExprNode::ForallE { .. } | ExprNode::Sort { .. } | ExprNode::Lit { .. }
        ) {
            return false;
        }
        // `Lean.Grind.nestedProof` is a grind gadget; never re-abstract it.
        let mut outer_head = expr;
        while let ExprNode::App { f, .. } = outer_head.node() {
            outer_head = f;
        }
        if matches!(
            outer_head.node(),
            ExprNode::Const { name, .. }
                if *name == Name::from_components(["Lean", "Grind", "nestedProof"])
        ) {
            return false;
        }
        // Proofs such as `fun x => f x a` (atomic head + atomic args) are trivial.
        let mut body = expr;
        while let ExprNode::Lam { body: inner, .. } = body.node() {
            body = inner;
        }
        let mut head = body;
        let mut has_non_atomic_arg = false;
        while let ExprNode::App { f, a } = head.node() {
            if !is_atomic_expr(a) {
                has_non_atomic_arg = true;
                break;
            }
            head = f;
        }
        !is_atomic_expr(head)
            || has_non_atomic_arg
            || matches!(
                head.node(),
                ExprNode::Const { name, .. }
                    if !orig_env.contains(name) && !self.txn.env.contains(name)
            )
    }

    pub(in crate::source) fn beta_zeta_reduce_expr(
        &mut self,
        expr: &Expr,
        depth: usize,
    ) -> Result<Expr, NatDefinitionElabError> {
        self.tick()?;
        if is_atomic_expr(expr) || depth >= MAX_NESTED_PROOF_DEPTH {
            return Ok(expr.clone());
        }
        match expr.node() {
            ExprNode::LetE {
                decl_name,
                type_,
                value,
                body,
                non_dep,
            } => {
                if *non_dep {
                    let ty = self.beta_zeta_reduce_expr(type_, depth + 1)?;
                    let val = self.beta_zeta_reduce_expr(value, depth + 1)?;
                    let b = self.beta_zeta_reduce_expr(body, depth + 1)?;
                    Ok(Expr::let_e(decl_name.clone(), ty, val, b, true))
                } else {
                    let reduced_val = self.beta_zeta_reduce_expr(value, depth + 1)?;
                    let inst = self.substitute(body, &reduced_val)?;
                    self.beta_zeta_reduce_expr(&inst, depth + 1)
                }
            }
            ExprNode::App { .. } => {
                let mut args = Vec::new();
                let mut head = expr;
                while let ExprNode::App { f, a } = head.node() {
                    args.push(a.clone());
                    head = f;
                }
                args.reverse();
                let mut reduced_head = self.beta_zeta_reduce_expr(head, depth + 1)?;
                let mut reduced_args = Vec::with_capacity(args.len());
                for arg in &args {
                    reduced_args.push(self.beta_zeta_reduce_expr(arg, depth + 1)?);
                }
                let mut idx = 0;
                while idx < reduced_args.len() {
                    if let ExprNode::Lam { body, .. } = reduced_head.node() {
                        let inst = self.substitute(body, &reduced_args[idx])?;
                        reduced_head = self.beta_zeta_reduce_expr(&inst, depth + 1)?;
                        idx += 1;
                    } else {
                        break;
                    }
                }
                for arg in reduced_args.into_iter().skip(idx) {
                    reduced_head = Expr::app(reduced_head, arg);
                }
                Ok(reduced_head)
            }
            ExprNode::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let ty = self.beta_zeta_reduce_expr(binder_type, depth + 1)?;
                let b = self.beta_zeta_reduce_expr(body, depth + 1)?;
                Ok(Expr::lam(binder_name.clone(), ty, b, *binder_info))
            }
            ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let ty = self.beta_zeta_reduce_expr(binder_type, depth + 1)?;
                let b = self.beta_zeta_reduce_expr(body, depth + 1)?;
                Ok(Expr::forall_e(binder_name.clone(), ty, b, *binder_info))
            }
            ExprNode::MData { data, expr } => {
                let inner = self.beta_zeta_reduce_expr(expr, depth + 1)?;
                Ok(Expr::mdata(data.clone(), inner))
            }
            ExprNode::Proj {
                struct_name,
                idx,
                expr,
            } => {
                let inner = self.beta_zeta_reduce_expr(expr, depth + 1)?;
                Ok(Expr::proj(struct_name.clone(), *idx, inner))
            }
            _ => Ok(expr.clone()),
        }
    }

    fn abstract_nested_proof_subterm(
        &mut self,
        proof: &Expr,
        raw_type: Expr,
        state: &mut NestedProofState,
        depth: usize,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        if proof.has_expr_mvar()
            || proof.has_level_mvar()
            || proof.has_loose_bvars()
            || self.aux_lemma_cache.0.len() >= MAX_AUXILIARY_LEMMAS
        {
            return Ok(None);
        }
        let raw_type = self.instantiate(&raw_type)?;
        if raw_type.has_expr_mvar() || raw_type.has_level_mvar() || raw_type.has_loose_bvars() {
            return Ok(None);
        }
        let reduced_type = self.beta_zeta_reduce_expr(&raw_type, depth)?;
        if (!state.forbidden_consts.is_empty()
            && (expr_contains_const(&reduced_type, |n| state.forbidden_consts.contains(n))
                || expr_contains_const(proof, |n| state.forbidden_consts.contains(n))))
            || expr_contains_const(&reduced_type, |n| !self.txn.env.contains(n))
            || expr_contains_const(proof, |n| !self.txn.env.contains(n))
        {
            return Ok(None);
        }
        let saved_env = self.txn.env.clone();
        let saved_aux_len = self.auxiliary_declarations.len();
        let saved_cache_len = self.aux_lemma_cache.0.len();
        let saved_aux_names_outer = self.aux_names.clone();
        let rollback_nested = |ctx: &mut Context, state: &mut NestedProofState| {
            ctx.txn.env = saved_env;
            ctx.auxiliary_declarations.truncate(saved_aux_len);
            ctx.aux_lemma_cache.0.truncate(saved_cache_len);
            ctx.aux_names = saved_aux_names_outer;
            state.visit_cache.clear();
        };
        // Abstract proofs nested inside the proof's own type first so they
        // precede this auxiliary theorem in dependency order.
        let visited_type = self.visit_nested_proofs(&reduced_type, state, depth)?;
        let mut closed_type = visited_type;
        let mut closed_value = proof.clone();
        let mut reads = self.elimination_reads(&closed_type)?;
        reads.extend(self.elimination_reads(&closed_value)?);
        let lctx_decls = self.txn.lctx.decls().to_vec();
        let mut param_captures: Vec<LocalDecl> = Vec::new();
        let mut expanded_let = false;
        for local in lctx_decls.iter().rev() {
            self.tick()?;
            if !reads.remove(&local.id) {
                continue;
            }
            if let Some(raw_val) = &local.value {
                let val = self.instantiate(raw_val)?;
                expanded_let = true;
                let abs_ty = closed_type
                    .abstract_fvar(&local.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?;
                if abs_ty.has_loose_bvar(0) {
                    closed_type = self.substitute(&abs_ty, &val)?;
                }
                let abs_val = closed_value
                    .abstract_fvar(&local.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?;
                if abs_val.has_loose_bvar(0) {
                    closed_value = self.substitute(&abs_val, &val)?;
                }
                for captured in &mut param_captures {
                    let abs_cap = captured
                        .type_
                        .abstract_fvar(&local.id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?;
                    if abs_cap.has_loose_bvar(0) {
                        captured.type_ = self.substitute(&abs_cap, &val)?;
                    }
                }
                reads.extend(self.elimination_reads(&val)?);
            } else {
                let mut local = local.clone();
                local.type_ = self.instantiate(&local.type_)?;
                reads.extend(self.elimination_reads(&local.type_)?);
                param_captures.push(local);
            }
        }
        if !reads.is_empty() {
            rollback_nested(self, state);
            return Ok(None);
        }
        if expanded_let {
            closed_type = self.beta_zeta_reduce_expr(&closed_type, depth)?;
            if expr_has_sorry(&closed_value) || expr_has_sorry(&closed_type) {
                rollback_nested(self, state);
                return Ok(None);
            }
        }
        // Match `Closure.mkValueTypeClosure` (`finish_auxiliary_proof`): collect universe
        // parameters from the open type and value first, then from captured local types in
        // reverse local order (which `param_captures` already is).
        let mut parameters = Vec::new();
        for root in [&closed_type, &closed_value]
            .into_iter()
            .chain(param_captures.iter().map(|local| &local.type_))
        {
            for parameter in decision::level_params_in_order(root, || self.tick())? {
                if !parameters.contains(&parameter) {
                    parameters.push(parameter);
                }
            }
        }
        let open_type = closed_type.clone();
        let open_captures: Vec<(FVarId, Expr)> = param_captures
            .iter()
            .rev()
            .map(|local| (local.id.clone(), local.type_.clone()))
            .collect();
        let arguments: Vec<Expr> = param_captures
            .iter()
            .rev()
            .map(|local| Expr::fvar(local.id.clone()))
            .collect();
        for local in param_captures {
            self.tick()?;
            closed_value = Expr::lam(
                local.user_name.clone(),
                local.type_.clone(),
                closed_value
                    .abstract_fvar(&local.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                local.binder_info,
            );
            closed_type = Expr::forall_e(
                local.user_name,
                local.type_,
                closed_type
                    .abstract_fvar(&local.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                local.binder_info,
            );
        }
        if closed_value.has_fvar()
            || closed_type.has_fvar()
            || closed_value.has_loose_bvars()
            || closed_type.has_loose_bvars()
            || closed_value.has_expr_mvar()
            || closed_type.has_expr_mvar()
            || closed_value.has_level_mvar()
            || closed_type.has_level_mvar()
        {
            rollback_nested(self, state);
            return Ok(None);
        }
        if !state.forbidden_consts.is_empty()
            && (expr_contains_const(&closed_type, |n| state.forbidden_consts.contains(n))
                || expr_contains_const(&closed_value, |n| state.forbidden_consts.contains(n)))
        {
            rollback_nested(self, state);
            return Ok(None);
        }
        if expr_contains_const(&closed_type, |n| !self.txn.env.contains(n))
            || expr_contains_const(&closed_value, |n| !self.txn.env.contains(n))
        {
            rollback_nested(self, state);
            return Ok(None);
        }
        let levels: Vec<Name> = parameters
            .iter()
            .enumerate()
            .map(|(index, _)| Name::str(Name::anonymous(), format!("u_{}", index + 1)))
            .collect();
        if !parameters.is_empty() {
            let renamed: Vec<Level> = levels.iter().cloned().map(Level::param).collect();
            closed_type = self.instantiate_params(&closed_type, &parameters, &renamed)?;
            closed_value = self.instantiate_params(&closed_value, &parameters, &renamed)?;
        }
        let saved_lctx = std::mem::take(&mut self.txn.lctx);
        let is_prop = (|| -> Result<bool, NatDefinitionElabError> {
            let Some(sort) = self.known_type(&closed_type)? else {
                return Ok(false);
            };
            Ok(matches!(
                self.whnf(&sort)?.node(),
                ExprNode::Sort { level } if level.normalize().is_zero()
            ))
        })();
        self.txn.lctx = saved_lctx;
        if !is_prop? {
            rollback_nested(self, state);
            return Ok(None);
        }
        let private = self.auxiliary_declarations_are_private();
        let mut aux_hit: Option<(Name, Vec<Expr>)> = None;
        for index in 0..self.aux_lemma_cache.0.len() {
            self.tick()?;
            let entry = &self.aux_lemma_cache.0[index];
            if (!entry.private || private)
                && !state.forbidden_consts.contains(&entry.name)
                && entry.levels == levels
                && entry.type_.is_alpha_equiv(&closed_type)
            {
                aux_hit = Some((entry.name.clone(), arguments.clone()));
                break;
            }
        }
        if aux_hit.is_none() {
            let param_levels: Vec<Level> = parameters.iter().cloned().map(Level::param).collect();
            let cache_len = self.aux_lemma_cache.0.len();
            for index in 0..cache_len {
                self.tick()?;
                let (entry_private, entry_levels, entry_name, entry_type) = {
                    let entry = &self.aux_lemma_cache.0[index];
                    (
                        entry.private,
                        entry.levels.clone(),
                        entry.name.clone(),
                        entry.type_.clone(),
                    )
                };
                if (!entry_private || private)
                    && !state.forbidden_consts.contains(&entry_name)
                    && entry_levels == levels
                {
                    let cached_inst = if parameters.is_empty() {
                        entry_type
                    } else {
                        self.instantiate_params(&entry_type, &entry_levels, &param_levels)?
                    };
                    if let Some(reordered) =
                        self.match_cached_aux_lemma_args(&cached_inst, &open_type, &open_captures)?
                    {
                        aux_hit = Some((entry_name, reordered));
                        break;
                    }
                }
            }
        }
        let (aux_name, call_arguments) = match aux_hit {
            Some(hit) => hit,
            None => {
                let name = self.aux_decl_name(&Name::from_components(["_proof"]))?;
                let theorem = Declaration::Thm(TheoremVal {
                    base: ConstantVal {
                        name: name.clone(),
                        level_params: levels.clone(),
                        type_: closed_type.clone(),
                    },
                    value: closed_value,
                    all: vec![name.clone()],
                });
                match self.expose_auxiliary_declaration(theorem) {
                    Ok(()) => {
                        self.aux_lemma_cache.0.push(CachedLemma {
                            type_: closed_type,
                            levels,
                            name: name.clone(),
                            private,
                        });
                        (name, arguments)
                    }
                    Err(NatDefinitionElabError::Inference(
                        SourceInferenceError::TypeObligation(outcome),
                    )) if matches!(
                        outcome.as_ref(),
                        Outcome::Complete(Verdict::Rejected { .. })
                    ) =>
                    {
                        rollback_nested(self, state);
                        return Ok(None);
                    }
                    Err(err) => return Err(err),
                }
            }
        };
        let call_levels: Vec<Level> = parameters.into_iter().map(Level::param).collect();
        let replacement = call_arguments
            .into_iter()
            .fold(Expr::const_(aux_name, call_levels), Expr::app);
        Ok(Some(replacement))
    }

    /// Run `Meta.abstractNestedProofs` directly inside an active declaration `Context`
    /// on a safe non-proof definition value (whose `type_` is the expected type in
    /// `self.txn.lctx`). Used for non-match definitions at `close_partial_reference`
    /// so every entry point (`elaborate_definition_with_body_recovery`, `check_source`,
    /// `elaborate_public_definition`, `trace::elaborate_definition`, `elaborate_public_instance`)
    /// shares one exact path.
    pub(in crate::source) fn abstract_nested_proofs_in_context(
        &mut self,
        value: &mut Expr,
        type_: &Expr,
    ) -> Result<(), NatDefinitionElabError> {
        if !self.allow_auxiliary_declarations
            || self
                .aux_names
                .as_ref()
                .is_none_or(|aux| aux.prefix().to_display_string().starts_with("_fln"))
            || value.has_expr_mvar()
            || value.has_loose_bvars()
            || type_.has_expr_mvar()
            || type_.has_loose_bvars()
        {
            return Ok(());
        }
        if let Some(sort) = self.known_type(type_)?
            && matches!(
                self.whnf(&sort)?.node(),
                ExprNode::Sort { level } if level.normalize().is_zero()
            )
        {
            return Ok(());
        }
        let mut state = NestedProofState {
            in_declaration: true,
            orig_env: self.txn.env.clone(),
            forbidden_consts: std::collections::HashSet::new(),
            visit_cache: std::collections::HashMap::new(),
        };
        *value = self.visit_nested_proofs(value, &mut state, 0)?;
        Ok(())
    }

    /// Run `Meta.abstractNestedProofs` on a newly built matcher-backed definition value
    /// (`built.value`) inside `capture_equation_info`: temporarily admits `matcher` (and its
    /// `sparse_cases`) into `self.txn.env` only for type inference, forbids matcher/sparse
    /// names in hoisted proofs (keeping `without_matchers()` sound), and commits any newly
    /// hoisted `<owner>._proof_k` theorems back onto the clean pre-matcher `self.txn.env`.
    pub(in crate::source) fn abstract_nested_proofs_in_matcher_value(
        &mut self,
        value: &mut Expr,
        type_: &Expr,
        matcher: &matcher::Matcher,
    ) -> Result<(), NatDefinitionElabError> {
        if !self.allow_auxiliary_declarations
            || self
                .aux_names
                .as_ref()
                .is_none_or(|aux| aux.prefix().to_display_string().starts_with("_fln"))
            || value.has_expr_mvar()
            || value.has_fvar()
            || value.has_loose_bvars()
            || type_.has_expr_mvar()
            || type_.has_fvar()
            || type_.has_loose_bvars()
        {
            return Ok(());
        }
        if let Some(sort) = self.known_type(type_)?
            && matches!(
                self.whnf(&sort)?.node(),
                ExprNode::Sort { level } if level.normalize().is_zero()
            )
        {
            return Ok(());
        }
        let clean_env = self.txn.env.clone();
        let aux_before = self.auxiliary_declarations.len();
        let mut forbidden_consts = std::collections::HashSet::new();
        let mut scratch_env = clean_env.clone();
        for sparse in &matcher.sparse_cases {
            forbidden_consts.insert(sparse.base.name.clone());
            if !scratch_env.contains(&sparse.base.name)
                && let Ok(next) =
                    self.admit_auxiliary_into_env(&scratch_env, Declaration::Defn(sparse.clone()))
            {
                scratch_env = next;
            }
        }
        if let Some(decl) = &matcher.declaration {
            forbidden_consts.insert(decl.base.name.clone());
            if !scratch_env.contains(&decl.base.name)
                && let Ok(next) =
                    self.admit_auxiliary_into_env(&scratch_env, Declaration::Defn(decl.clone()))
            {
                scratch_env = next;
            }
        }
        self.txn.env = scratch_env;
        let mut state = NestedProofState {
            in_declaration: true,
            orig_env: self.txn.env.clone(),
            forbidden_consts,
            visit_cache: std::collections::HashMap::new(),
        };
        let visited = self.visit_nested_proofs(value, &mut state, 0);
        // Restore `self.txn.env` to `clean_env` (without the not-yet-admitted matcher),
        // then admit every newly hoisted `_proof_k` theorem onto `clean_env`.
        self.txn.env = clean_env;
        let visited = visited?;
        let added: Vec<Declaration> = self.auxiliary_declarations[aux_before..].to_vec();
        for decl in added {
            let env = self.txn.env.clone();
            self.txn.env = self.admit_auxiliary_into_env(&env, decl)?;
        }
        *value = visited;
        Ok(())
    }
}

const MAX_NESTED_PROOF_DEPTH: usize = 256;
const MAX_NESTED_PROOF_CACHE: usize = 4096;

struct NestedProofState {
    in_declaration: bool,
    orig_env: Environment,
    forbidden_consts: std::collections::HashSet<Name>,
    visit_cache: std::collections::HashMap<Expr, Expr>,
}

fn is_atomic_expr(expr: &Expr) -> bool {
    matches!(
        expr.node(),
        ExprNode::BVar { .. }
            | ExprNode::FVar { .. }
            | ExprNode::MVar { .. }
            | ExprNode::Sort { .. }
            | ExprNode::Const { .. }
            | ExprNode::Lit { .. }
    )
}

fn expr_contains_const(expr: &Expr, pred: impl Fn(&Name) -> bool) -> bool {
    let mut stack = vec![expr];
    let mut seen = std::collections::HashSet::new();
    while let Some(node) = stack.pop() {
        if !seen.insert(node.allocation_identity()) {
            continue;
        }
        match node.node() {
            ExprNode::Const { name, .. } if pred(name) => return true,
            ExprNode::App { f, a } => stack.extend([f, a]),
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => stack.extend([binder_type, body]),
            ExprNode::LetE {
                type_, value, body, ..
            } => stack.extend([type_, value, body]),
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => stack.push(expr),
            _ => {}
        }
    }
    false
}

fn expr_has_sorry(expr: &Expr) -> bool {
    let sorry_ax = Name::from_components(["sorryAx"]);
    expr_contains_const(expr, |name| *name == sorry_ax)
}

/// Mirror Lean 4's `Elab.PreDefinition.abstractNestedProofs` on an elaborated safe
/// non-proof definition: hoist non-trivial nested proofs into `<owner>._proof_k`
/// auxiliary theorems in `elaborated.auxiliary_declarations` before final admission.
pub(in crate::source) fn abstract_nested_proofs_in_elaborated(
    elaborated: &mut ElaboratedDeclaration,
    base_env: &Environment,
    generated_name_env: Option<&Environment>,
    private_auxiliaries: bool,
    kernel: Budget,
    scope: &SourceScope,
) -> Result<(), NatDefinitionElabError> {
    let Declaration::Defn(ref mut defn) = elaborated.declaration else {
        return Ok(());
    };
    if defn.safety != DefinitionSafety::Safe
        || defn.base.name.to_display_string().starts_with("_fln")
        || defn.value.has_expr_mvar()
        || defn.value.has_fvar()
        || defn.value.has_loose_bvars()
        || defn.base.type_.has_expr_mvar()
        || defn.base.type_.has_fvar()
        || defn.base.type_.has_loose_bvars()
    {
        return Ok(());
    }
    let mut context = Context::scoped(base_env, kernel, scope)?;
    context.level_params = defn.base.level_params.clone();
    context.generated_name_environment = generated_name_env.cloned();
    context.private_auxiliary_declarations = private_auxiliaries;
    context.allow_auxiliary_declarations = true;
    context.aux_names = Some(tactics::AuxNames::new(defn.base.name.clone(), false));

    let use_compiled_value = private_auxiliaries && elaborated.compiled_value.is_some();
    let mut forbidden_consts = std::collections::HashSet::new();
    if !use_compiled_value {
        for matcher in &elaborated.matchers {
            for sparse in &matcher.sparse_cases {
                if elaborated.compiled_value.is_some() {
                    forbidden_consts.insert(sparse.base.name.clone());
                }
                if !context.txn.env.contains(&sparse.base.name) {
                    let env = context.txn.env.clone();
                    if let Ok(next) =
                        context.admit_auxiliary_into_env(&env, Declaration::Defn(sparse.clone()))
                    {
                        context.txn.env = next;
                    }
                }
            }
            let Some(decl) = &matcher.declaration else {
                continue;
            };
            if elaborated.compiled_value.is_some() {
                forbidden_consts.insert(decl.base.name.clone());
            }
            if !context.txn.env.contains(&decl.base.name) {
                let env = context.txn.env.clone();
                if let Ok(next) =
                    context.admit_auxiliary_into_env(&env, Declaration::Defn(decl.clone()))
                {
                    context.txn.env = next;
                }
            }
        }
    }
    for aux in &elaborated.auxiliary_declarations {
        let Some(name) = declaration_name(aux) else {
            continue;
        };
        if !private_auxiliaries && elaborated.auxiliary_visibility.private_only.contains(name) {
            continue;
        }
        let to_admit = if !private_auxiliaries
            && elaborated
                .auxiliary_visibility
                .private_bridge
                .contains(name)
        {
            match aux {
                Declaration::Thm(thm) => Declaration::Axiom(fln_env::constants::AxiomVal {
                    base: thm.base.clone(),
                    is_unsafe: false,
                }),
                Declaration::Defn(def) if def.safety == DefinitionSafety::Safe => {
                    Declaration::Axiom(fln_env::constants::AxiomVal {
                        base: def.base.clone(),
                        is_unsafe: false,
                    })
                }
                _ => continue,
            }
        } else {
            aux.clone()
        };
        if !context.txn.env.contains(name) {
            let env = context.txn.env.clone();
            if let Ok(next) = context.admit_auxiliary_into_env(&env, to_admit) {
                context.txn.env = next;
            }
        }
        if let Declaration::Thm(thm) = aux
            && matches!(
                thm.base.name.leaf_view(),
                LeafView::Str(part) if part.starts_with("_proof_")
            )
            && context.aux_lemma_cache.0.len() < MAX_AUXILIARY_LEMMAS
        {
            context.aux_lemma_cache.0.push(CachedLemma {
                type_: thm.base.type_.clone(),
                levels: thm.base.level_params.clone(),
                name: thm.base.name.clone(),
                private: SourceScope::is_private_name(&thm.base.name),
            });
        }
    }

    // `AbstractNestedProofs.lean:112`: if the definition itself is a proof (`: P` where `P : Prop`),
    // do not abstract nested proofs inside it.
    if let Some(sort) = context.known_type(&defn.base.type_)?
        && matches!(
            context.whnf(&sort)?.node(),
            ExprNode::Sort { level } if level.normalize().is_zero()
        )
    {
        return Ok(());
    }

    let mut state = NestedProofState {
        in_declaration: false,
        orig_env: context.txn.env.clone(),
        forbidden_consts,
        visit_cache: std::collections::HashMap::new(),
    };
    if use_compiled_value {
        if let Some(compiled) = elaborated.compiled_value.as_mut() {
            *compiled = context.visit_nested_proofs(compiled, &mut state, 0)?;
        }
    } else {
        defn.value = context.visit_nested_proofs(&defn.value, &mut state, 0)?;
    }
    // Structural recursion and lifted local helpers also produce partial
    // _unsafe_rec groups. Only rewrite the actual well-founded companion
    // of this owner, using the lowering decision recorded by the elaborator.
    let wf_name = elaborated
        .irreducible
        .then(|| Name::str(defn.base.name.clone(), "_unsafe_rec"));
    let is_wf_exec = |group: &[fln_env::constants::DefinitionVal]| {
        matches!(group, [exec] if exec.safety == DefinitionSafety::Partial
            && wf_name.as_ref() == Some(&exec.base.name))
    };
    let has_safe_sunfold_or_wf_exec =
        elaborated.compiled_sunfold.as_ref().is_some_and(|s| {
            s.safety == DefinitionSafety::Safe
                && !s.value.has_expr_mvar()
                && !s.value.has_fvar()
                && !s.value.has_loose_bvars()
        }) || elaborated.local_functions.iter().any(|decl| match decl {
            Declaration::Defn(local_def) => {
                local_def.safety == DefinitionSafety::Safe
                    && matches!(local_def.base.name.leaf_view(), LeafView::Str("_sunfold"))
                    && !local_def.value.has_expr_mvar()
                    && !local_def.value.has_fvar()
                    && !local_def.value.has_loose_bvars()
            }
            Declaration::Mutual(group) => {
                is_wf_exec(group)
                    && !group[0].value.has_expr_mvar()
                    && !group[0].value.has_fvar()
                    && !group[0].value.has_loose_bvars()
            }
            _ => false,
        });
    if has_safe_sunfold_or_wf_exec {
        // `<f>._sunfold` and well-founded `<f>._unsafe_rec` are constructed
        // before `abstract_nested_proofs_in_elaborated` runs, so without
        // visiting them here their bodies retain raw inline tactic proofs
        // (e.g. `by omega`) that get checked twice by the kernel or blow up
        // `unfold f` / `f.eq_def`. Admit the owner and companion signatures as
        // scratch axioms for type inference only, while forbidding any hoisted
        // `_proof_k` theorem from referencing them; existing proofs hoisted
        // from `defn.value` above hit `aux_lemma_cache` in O(1).
        let mut admit_scratch_signature = |base: &fln_env::constants::ConstantVal| {
            state.forbidden_consts.insert(base.name.clone());
            if !context.txn.env.contains(&base.name) {
                let env = context.txn.env.clone();
                let axiom = Declaration::Axiom(fln_env::constants::AxiomVal {
                    base: base.clone(),
                    is_unsafe: false,
                });
                if let Ok(next) = context.admit_auxiliary_into_env(&env, axiom) {
                    context.txn.env = next;
                }
            }
        };
        admit_scratch_signature(&defn.base);
        for decl in &elaborated.local_functions {
            match decl {
                Declaration::Defn(local_def)
                    if local_def.safety == DefinitionSafety::Safe
                        && !matches!(
                            local_def.base.name.leaf_view(),
                            LeafView::Str("_sunfold")
                        ) =>
                {
                    admit_scratch_signature(&local_def.base);
                }
                Declaration::Mutual(group) if is_wf_exec(group) => {
                    admit_scratch_signature(&group[0].base);
                }
                _ => {}
            }
        }
        state.orig_env = context.txn.env.clone();
        state.visit_cache.clear();
        for decl in &mut elaborated.local_functions {
            match decl {
                Declaration::Defn(sunfold)
                    if sunfold.safety == DefinitionSafety::Safe
                        && matches!(sunfold.base.name.leaf_view(), LeafView::Str("_sunfold"))
                        && !sunfold.value.has_expr_mvar()
                        && !sunfold.value.has_fvar()
                        && !sunfold.value.has_loose_bvars() =>
                {
                    let saved_levels = std::mem::replace(
                        &mut context.level_params,
                        sunfold.base.level_params.clone(),
                    );
                    let visited = context.visit_nested_proofs(&sunfold.value, &mut state, 0);
                    context.level_params = saved_levels;
                    sunfold.value = visited?;
                }
                Declaration::Mutual(group)
                    if is_wf_exec(group)
                        && !group[0].value.has_expr_mvar()
                        && !group[0].value.has_fvar()
                        && !group[0].value.has_loose_bvars() =>
                {
                    let exec_def = &mut group[0];
                    let saved_levels = std::mem::replace(
                        &mut context.level_params,
                        exec_def.base.level_params.clone(),
                    );
                    let visited = context.visit_nested_proofs(&exec_def.value, &mut state, 0);
                    context.level_params = saved_levels;
                    exec_def.value = visited?;
                }
                _ => {}
            }
        }
        if let Some(sunfold) = elaborated.compiled_sunfold.as_mut()
            && sunfold.safety == DefinitionSafety::Safe
            && !sunfold.value.has_expr_mvar()
            && !sunfold.value.has_fvar()
            && !sunfold.value.has_loose_bvars()
        {
            let saved_levels =
                std::mem::replace(&mut context.level_params, sunfold.base.level_params.clone());
            let visited = context.visit_nested_proofs(&sunfold.value, &mut state, 0);
            context.level_params = saved_levels;
            sunfold.value = visited?;
        }
    }
    if !context.auxiliary_declarations.is_empty() {
        elaborated
            .auxiliary_declarations
            .extend(std::mem::take(&mut context.auxiliary_declarations));
        let visibility = std::mem::take(&mut context.auxiliary_visibility);
        elaborated
            .auxiliary_visibility
            .private_only
            .extend(visibility.private_only);
        elaborated
            .auxiliary_visibility
            .private_bridge
            .extend(visibility.private_bridge);
    }
    Ok(())
}

pub(in crate::source) fn declaration_name(declaration: &Declaration) -> Option<&Name> {
    match declaration {
        Declaration::Axiom(val) => Some(&val.base.name),
        Declaration::Defn(val) => Some(&val.base.name),
        Declaration::Thm(val) => Some(&val.base.name),
        Declaration::Opaque(val) => Some(&val.base.name),
        _ => None,
    }
}

pub(in crate::source) struct PrivateDeclState {
    private_decl_name: Option<Name>,
    infer_head_implicits: bool,
    syntax_span: Option<(usize, usize)>,
    aux_start: usize,
    saved_env: Environment,
    saved_instance_scopes: crate::instances::scoped::ActiveScopes,
    saved_symm_scopes: crate::symm::ActiveScopes,
    saved_ext_scopes: crate::ext::ActiveScopes,
    saved_custom_eliminator_scopes: crate::custom_eliminators::ActiveScopes,
    saved_named_simp: scope::simp::named::ActiveScopes,
    saved_local_reducibility: crate::reducibility::LocalReducibility,
    saved_computability: Option<scope::computability::ComputabilityProvider>,
    saved_native: Option<crate::native::NativeProvider>,
    saved_lctx: LocalContext,
    saved_postponed_tactics: Vec<PostponedTactic>,
    saved_postponed_eliminators: Vec<eliminator::PostponedEliminator>,
    saved_postponed_fields: Vec<record_terms::PostponedField>,
    saved_postponed_coercions: Vec<coercions::PostponedCoercion>,
    saved_postponed_substs: Vec<subst::PostponedSubst>,
    saved_instance_goals: Vec<MVarId>,
}
