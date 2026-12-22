//! Quantified propositions retain their binders after body rewriting. The
//! family equality is ordinary function extensionality; applying the forall
//! selector transports it back into an equality of propositions.
use super::*;

/// If `expr` is `@Exists.{0} p q` (an existential over a `Prop` domain),
/// return `(p, q)`.
pub(in crate::source::tactics::rewrite::simplify) fn exists_prop_app(
    expr: &Expr,
) -> Option<(&Expr, &Expr)> {
    let mut cursor = expr;
    while let ExprNode::MData { expr, .. } = cursor.node() {
        cursor = expr;
    }
    let ExprNode::App { f, a: pred } = cursor.node() else {
        return None;
    };
    let mut f_cursor = f;
    while let ExprNode::MData { expr, .. } = f_cursor.node() {
        f_cursor = expr;
    }
    let ExprNode::App { f: head, a: domain } = f_cursor.node() else {
        return None;
    };
    let mut head_cursor = head;
    while let ExprNode::MData { expr, .. } = head_cursor.node() {
        head_cursor = expr;
    }
    if matches!(
        head_cursor.node(),
        ExprNode::Const { name, levels }
            if *name == Name::from_components(["Exists"])
                && levels.len() == 1
                && levels[0].normalize().is_zero()
    ) {
        Some((domain, pred))
    } else {
        None
    }
}

impl Context {
    pub(in crate::source::tactics::rewrite) fn simp_known_proposition(
        &mut self,
        expression: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        // Fast structural path: `∀ ..., C a₁ ... aₙ` inhabits `Prop` whenever `C`
        // is an admitted constant whose declared type has exactly `n` binders
        // ending in literal `Prop` (`Sort 0`, e.g. `Eq`, `Iff`, `And`, `True`).
        // This avoids opening the whole telescope, calling `known_type`, and
        // invoking the unifier on every binder step of quantified simp goals.
        let mut cursor = expression;
        loop {
            self.tick()?;
            match cursor.node() {
                ExprNode::ForallE { body, .. } => cursor = body,
                ExprNode::MData { expr, .. } => cursor = expr,
                _ => break,
            }
        }
        let mut head = cursor;
        let mut args = 0usize;
        loop {
            match head.node() {
                ExprNode::App { f, .. } => {
                    args += 1;
                    head = f;
                }
                ExprNode::MData { expr, .. } => head = expr,
                _ => break,
            }
        }
        if let ExprNode::Const { name, levels } = head.node()
            && let Some(info) = self.txn.env.find(name)
            && info.constant_val().level_params.len() == levels.len()
        {
            let mut ty = &info.constant_val().type_;
            let mut arity = 0usize;
            loop {
                match ty.node() {
                    ExprNode::ForallE { body, .. } => {
                        arity += 1;
                        ty = body;
                    }
                    ExprNode::MData { expr, .. } => ty = expr,
                    _ => break,
                }
            }
            if arity == args && matches!(ty.node(), ExprNode::Sort { level } if level.is_zero()) {
                return Ok(true);
            }
        }
        let Some(sort) = self.known_type(expression)? else {
            return Ok(false);
        };
        let sort =
            self.whnf_with_transparency(&sort, UnificationTransparency::Abbreviations, false)?;
        if sort.has_expr_mvar() || sort.has_level_mvar() {
            return Ok(false);
        }
        // Reconstruction may retain imax u 0 rather than a literal zero.
        // Use the metered conversion engine, never an unbounded normalizer
        // or an assignment that guesses an unknown universe to be Prop.
        self.proof_types_match(&sort, &Expr::sort(Level::zero()))
    }

    pub(super) fn simp_close_forall(
        &mut self,
        frame: &BinderFrame,
        body: Expr,
        evidence: Typed,
    ) -> Result<(Expr, Typed), NatDefinitionElabError> {
        let ExprNode::ForallE {
            binder_name,
            binder_type,
            body: original_body,
            binder_info,
        } = frame.binder.node()
        else {
            return Err(error(TacticError::MalformedScript));
        };
        let Some(local) = &frame.local else {
            return Err(error(TacticError::MalformedScript));
        };
        // Fast direct proof via canonical `Init.SimpLemmas.forall_congr`: avoids
        // re-typing the entire quantified body, `funext_step`, `close_proof_goal`
        // (full unification), and `selector_congruence` (`Eq.rec`) on every binder.
        if has_canonical_forall_congr(&self.txn.env)
            && let Some((level, domain, _, _)) = equality_target(&evidence.type_)
            && level.normalize() == Level::one()
            && matches!(domain.node(), ExprNode::Sort { level } if level.normalize().is_zero())
        {
            let closed = body
                .abstract_fvar(&local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            let next = Expr::forall_e(
                binder_name.clone(),
                binder_type.clone(),
                closed.clone(),
                *binder_info,
            );
            let pointwise = self.close_equality_binder(local, evidence.value, true)?;
            self.txn.lctx = frame.outer.clone();
            let domain_sort = self
                .known_type(binder_type)?
                .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
            let u = self.sort_level(&Typed {
                value: binder_type.clone(),
                type_: domain_sort,
            })?;
            let p = Expr::lam(
                binder_name.clone(),
                binder_type.clone(),
                original_body.clone(),
                *binder_info,
            );
            let q = Expr::lam(
                binder_name.clone(),
                binder_type.clone(),
                closed,
                *binder_info,
            );
            let value = [binder_type.clone(), p, q, pointwise].into_iter().fold(
                Expr::const_(Name::from_components(["forall_congr"]), vec![u]),
                Expr::app,
            );
            let prop = Expr::sort(Level::zero());
            return Ok((
                next.clone(),
                Typed {
                    value,
                    type_: equality::equation(Level::one(), prop, frame.binder.clone(), next),
                },
            ));
        }
        let family_frame = BinderFrame {
            parent: frame.parent,
            root: frame.root.clone(),
            binder: Expr::lam(
                binder_name.clone(),
                binder_type.clone(),
                original_body.clone(),
                *binder_info,
            ),
            local: Some(local.clone()),
            outer: frame.outer.clone(),
            inner: frame.inner.clone(),
        };
        let (next_family, equality) = self.simp_close_lambda(&family_frame, body, evidence)?;
        let ExprNode::Lam { body, .. } = next_family.node() else {
            unreachable!("lambda closing preserves its binder")
        };
        let next = Expr::forall_e(
            binder_name.clone(),
            binder_type.clone(),
            body.clone(),
            *binder_info,
        );
        let (_, family_type, _, _) =
            equality_target(&equality.type_).ok_or_else(|| error(TacticError::ExpectedEquality))?;
        let family = self.equality_local(family_type)?;
        let body = Expr::app(Expr::fvar(family.id.clone()), Expr::fvar(local.id.clone()));
        let selector = self.close_equality_binder(local, body, false)?;
        let selector = self.close_equality_binder(&family, selector, true)?;
        let prop = Expr::sort(Level::zero());
        let value = self
            .selector_congruence(&equality, &prop, &Level::one(), &selector)?
            .value;
        Ok((
            next.clone(),
            Typed {
                value,
                type_: equality::equation(Level::one(), prop, frame.binder.clone(), next),
            },
        ))
    }

    pub(super) fn simp_close_forall_domain(
        &mut self,
        frame: &BinderFrame,
        domain: Expr,
        evidence: Typed,
    ) -> Result<(Expr, Typed), NatDefinitionElabError> {
        let ExprNode::ForallE {
            binder_name,
            binder_type: old_domain,
            body,
            binder_info,
        } = frame.binder.node()
        else {
            return Err(error(TacticError::MalformedScript));
        };
        self.txn.lctx = frame.outer.clone();
        let prop = Expr::sort(Level::zero());
        if body.has_loose_bvars() {
            if !self.has_canonical_forall_prop_congr_dom() {
                return Err(error(TacticError::MalformedScript));
            }
            // Mirror `simpForall` (`Lean/Meta/Tactic/Simp/Main.lean:372-402`) using
            // `Init.SimpLemmas.forall_prop_congr_dom`:
            // `(∀ a : p₁, q a) = (∀ a : p₂, q (h.substr a))`.
            let a_local = self.equality_local(domain.clone())?;
            let id_prop = Expr::lam(
                Name::from_components(["x"]),
                prop.clone(),
                Expr::bvar(0).expect("bound variable"),
                BinderInfo::Default,
            );
            let mut h_substr_a =
                Expr::const_(Name::from_components(["Eq", "substr"]), vec![Level::one()]);
            for arg in [
                prop.clone(),
                id_prop,
                domain.clone(),
                old_domain.clone(),
                evidence.value.clone(),
                Expr::fvar(a_local.id.clone()),
            ] {
                h_substr_a = Expr::app(h_substr_a, arg);
            }
            let opened = self.substitute(body, &h_substr_a)?;
            let next_body = opened
                .abstract_fvar(&a_local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            let next = Expr::forall_e(binder_name.clone(), domain.clone(), next_body, *binder_info);
            let q = Expr::lam(
                binder_name.clone(),
                old_domain.clone(),
                body.clone(),
                *binder_info,
            );
            let mut value =
                Expr::const_(Name::from_components(["forall_prop_congr_dom"]), Vec::new());
            for arg in [old_domain.clone(), domain, evidence.value, q] {
                value = Expr::app(value, arg);
            }
            return Ok((
                next.clone(),
                Typed {
                    value,
                    type_: equality::equation(Level::one(), prop, frame.binder.clone(), next),
                },
            ));
        }
        let next = Expr::forall_e(binder_name.clone(), domain, body.clone(), *binder_info);
        let (_, domain_sort, _, _) =
            equality_target(&evidence.type_).ok_or_else(|| error(TacticError::ExpectedEquality))?;
        let domain_local = self.equality_local(domain_sort)?;
        let arrow = Expr::forall_e(
            binder_name.clone(),
            Expr::fvar(domain_local.id.clone()),
            body.clone(),
            *binder_info,
        );
        let selector = self.close_equality_binder(&domain_local, arrow, true)?;
        let value = self
            .selector_congruence(&evidence, &prop, &Level::one(), &selector)?
            .value;
        Ok((
            next.clone(),
            Typed {
                value,
                type_: equality::equation(Level::one(), prop, frame.binder.clone(), next),
            },
        ))
    }

    pub(super) fn simp_close_exists_domain(
        &mut self,
        frame: &BinderFrame,
        domain: Expr,
        evidence: Typed,
    ) -> Result<(Expr, Typed), NatDefinitionElabError> {
        let Some((old_domain, pred)) = exists_prop_app(&frame.binder) else {
            return Err(error(TacticError::MalformedScript));
        };
        let old_domain = old_domain.clone();
        let pred = pred.clone();
        self.txn.lctx = frame.outer.clone();
        if !self.has_canonical_exists_prop_congr_dom() {
            return Err(error(TacticError::MalformedScript));
        }
        // Mirror `exists_prop_congr_dom` (`Init/SimpLemmas.lean:126-128`):
        // `Exists (fun a : p₁ => q a) = Exists (fun a : p₂ => q (h.substr a))`.
        let prop = Expr::sort(Level::zero());
        let a_local = self.equality_local(domain.clone())?;
        let id_prop = Expr::lam(
            Name::from_components(["x"]),
            prop.clone(),
            Expr::bvar(0).expect("bound variable"),
            BinderInfo::Default,
        );
        let mut h_substr_a =
            Expr::const_(Name::from_components(["Eq", "substr"]), vec![Level::one()]);
        for arg in [
            prop.clone(),
            id_prop,
            domain.clone(),
            old_domain.clone(),
            evidence.value.clone(),
            Expr::fvar(a_local.id.clone()),
        ] {
            h_substr_a = Expr::app(h_substr_a, arg);
        }
        let mut pred_unwrapped = &pred;
        while let ExprNode::MData { expr, .. } = pred_unwrapped.node() {
            pred_unwrapped = expr;
        }
        let next_pred = if let ExprNode::Lam {
            binder_name,
            body,
            binder_info,
            ..
        } = pred_unwrapped.node()
        {
            let opened = self.substitute(body, &h_substr_a)?;
            let next_body = opened
                .abstract_fvar(&a_local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            Expr::lam(binder_name.clone(), domain.clone(), next_body, *binder_info)
        } else {
            let opened = Expr::app(pred.clone(), h_substr_a);
            let next_body = opened
                .abstract_fvar(&a_local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            Expr::lam(
                Name::from_components(["a"]),
                domain.clone(),
                next_body,
                BinderInfo::Default,
            )
        };
        let next = Expr::app(
            Expr::app(
                Expr::const_(Name::from_components(["Exists"]), vec![Level::zero()]),
                domain.clone(),
            ),
            next_pred,
        );
        let mut value = Expr::const_(Name::from_components(["exists_prop_congr_dom"]), Vec::new());
        for arg in [old_domain, domain, evidence.value, pred] {
            value = Expr::app(value, arg);
        }
        Ok((
            next.clone(),
            Typed {
                value,
                type_: equality::equation(Level::one(), prop, frame.binder.clone(), next),
            },
        ))
    }

    /// Whether `env` declares canonical `Init.SimpLemmas.exists_prop_congr_dom` and `Eq.substr`.
    pub(in crate::source::tactics::rewrite::simplify) fn has_canonical_exists_prop_congr_dom(
        &self,
    ) -> bool {
        let Some(info) = self
            .txn
            .env
            .find(&Name::from_components(["exists_prop_congr_dom"]))
        else {
            return false;
        };
        if !self
            .txn
            .env
            .contains(&Name::from_components(["Eq", "substr"]))
        {
            return false;
        }
        if matches!(info, ConstantInfo::Axiom(a) if a.is_unsafe)
            || matches!(info, ConstantInfo::Defn(d) if d.safety != fln_env::constants::DefinitionSafety::Safe)
        {
            return false;
        }
        let val = info.constant_val();
        if !val.level_params.is_empty() {
            return false;
        }
        let is_prop =
            |e: &Expr| matches!(e.node(), ExprNode::Sort { level } if level.normalize().is_zero());
        let is_bvar = |e: &Expr, expected: u32| matches!(e.node(), ExprNode::BVar { idx } if *idx == expected);
        let ExprNode::ForallE {
            binder_type: p1_ty,
            body: b1,
            ..
        } = val.type_.node()
        else {
            return false;
        };
        let ExprNode::ForallE {
            binder_type: p2_ty,
            body: b2,
            ..
        } = b1.node()
        else {
            return false;
        };
        let ExprNode::ForallE {
            binder_type: h_ty,
            body: b3,
            ..
        } = b2.node()
        else {
            return false;
        };
        let ExprNode::ForallE {
            binder_type: q_ty,
            body: concl,
            ..
        } = b3.node()
        else {
            return false;
        };
        if !is_prop(p1_ty) || !is_prop(p2_ty) {
            return false;
        }
        let Some((h_lvl, h_dom, h_lhs, h_rhs)) = equality_target(h_ty) else {
            return false;
        };
        if h_lvl.normalize() != Level::one()
            || !is_prop(&h_dom)
            || !is_bvar(&h_lhs, 1)
            || !is_bvar(&h_rhs, 0)
        {
            return false;
        }
        if !matches!(q_ty.node(), ExprNode::ForallE { binder_type, body, .. } if is_bvar(binder_type, 2) && is_prop(body))
        {
            return false;
        }
        let Some((c_lvl, c_dom, c_lhs, c_rhs)) = equality_target(concl) else {
            return false;
        };
        c_lvl.normalize() == Level::one()
            && is_prop(&c_dom)
            && exists_prop_app(&c_lhs).is_some_and(|(dom, _)| is_bvar(dom, 3))
            && exists_prop_app(&c_rhs).is_some_and(|(dom, _)| is_bvar(dom, 2))
    }

    /// Whether `env` declares canonical `Init.SimpLemmas.forall_prop_congr_dom` and `Eq.substr`.
    pub(in crate::source::tactics::rewrite::simplify) fn has_canonical_forall_prop_congr_dom(
        &self,
    ) -> bool {
        let Some(info) = self
            .txn
            .env
            .find(&Name::from_components(["forall_prop_congr_dom"]))
        else {
            return false;
        };
        if !self
            .txn
            .env
            .contains(&Name::from_components(["Eq", "substr"]))
        {
            return false;
        }
        if matches!(info, ConstantInfo::Axiom(a) if a.is_unsafe)
            || matches!(info, ConstantInfo::Defn(d) if d.safety != fln_env::constants::DefinitionSafety::Safe)
        {
            return false;
        }
        let val = info.constant_val();
        if !val.level_params.is_empty() {
            return false;
        }
        let is_prop =
            |e: &Expr| matches!(e.node(), ExprNode::Sort { level } if level.normalize().is_zero());
        let is_bvar = |e: &Expr, expected: u32| matches!(e.node(), ExprNode::BVar { idx } if *idx == expected);
        let ExprNode::ForallE {
            binder_type: p1_ty,
            body: b1,
            ..
        } = val.type_.node()
        else {
            return false;
        };
        let ExprNode::ForallE {
            binder_type: p2_ty,
            body: b2,
            ..
        } = b1.node()
        else {
            return false;
        };
        let ExprNode::ForallE {
            binder_type: h_ty,
            body: b3,
            ..
        } = b2.node()
        else {
            return false;
        };
        let ExprNode::ForallE {
            binder_type: q_ty,
            body: concl,
            ..
        } = b3.node()
        else {
            return false;
        };
        if !is_prop(p1_ty) || !is_prop(p2_ty) {
            return false;
        }
        let Some((h_lvl, h_dom, h_lhs, h_rhs)) = equality_target(h_ty) else {
            return false;
        };
        if h_lvl.normalize() != Level::one()
            || !is_prop(&h_dom)
            || !is_bvar(&h_lhs, 1)
            || !is_bvar(&h_rhs, 0)
        {
            return false;
        }
        if !matches!(q_ty.node(), ExprNode::ForallE { binder_type, body, .. } if is_bvar(binder_type, 2) && is_prop(body))
        {
            return false;
        }
        let Some((c_lvl, c_dom, c_lhs, c_rhs)) = equality_target(concl) else {
            return false;
        };
        c_lvl.normalize() == Level::one()
            && is_prop(&c_dom)
            && matches!(c_lhs.node(), ExprNode::ForallE { binder_type, .. } if is_bvar(binder_type, 3))
            && matches!(c_rhs.node(), ExprNode::ForallE { binder_type, .. } if is_bvar(binder_type, 2))
    }

    /// Whether `rules` rewrite `α → True` to `True`, as the pin's `implies_true`
    /// (`Init/SimpLemmas.lean:279`) does. Only such a rule takes the pin's simp from a
    /// quantified result to `True`: under binders a reflexive leaf becomes `True` by `eq_self`,
    /// which even `simp only` adds (`simpOnlyBuiltins`, `Lean/Elab/Tactic/Simp.lean:512`), and
    /// `∀ y, True` is then left unsolved. A rule counts when it is a global selected forward
    /// whose statement is `implies_true`'s; an applied instance (`implies_true Nat`) or a local
    /// is not recognized, so such a set leaves the quantified goal open. Only an environment
    /// without `eq_self` (the source seed) asks; elsewhere `implies_true` rewrites as a rule.
    pub(in crate::source::tactics::rewrite::simplify) fn simp_rules_close_implications(
        &mut self,
        rules: &[SimpRule<'_>],
    ) -> Result<bool, NatDefinitionElabError> {
        for rule in rules {
            let resolved;
            let name = match rule {
                SimpRule::Global(entry) if !entry.reverse => {
                    entry.proof.as_ref().unwrap_or(&entry.declaration)
                }
                SimpRule::Explicit(explicit) if !explicit.reverse => {
                    let Some(name) = self.simp_rule_global(explicit.syntax)? else {
                        continue;
                    };
                    resolved = name;
                    &resolved
                }
                _ => continue,
            };
            if self
                .txn
                .env
                .find(name)
                .is_some_and(|info| implies_true_statement(&info.constant_val().type_))
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The same restricted reflexivity policy used at the top-level goal,
    /// applied under a heap-managed telescope. No arbitrary local assumption
    /// or unselected definition is used to complete a quantified proposition.
    pub(in crate::source::tactics::rewrite::simplify) fn simp_quantified_reflexivity(
        &mut self,
        goal: &ProofGoal,
        mut target: Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let before = self.rewrite_trial();
        let result = (|| {
            self.txn.lctx = goal.lctx.clone();
            if !self.simp_known_proposition(&target)? {
                return Ok(None);
            }
            let mut locals = Vec::new();
            loop {
                self.tick()?;
                target = self.whnf_with_transparency(
                    &target,
                    UnificationTransparency::Abbreviations,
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
                let mut local = self.equality_local(binder_type.clone())?;
                local.binder_info = *binder_info;
                let body = self.substitute(body, &Expr::fvar(local.id.clone()))?;
                eliminate::add_local(&mut self.txn.lctx, &local);
                locals.push(local);
                target = body;
            }
            let mut value = if matches!(target.node(), ExprNode::Const { name, levels }
                if name == &Name::from_components(["True"]) && levels.is_empty())
            {
                self.constant(&Name::from_components(["True", "intro"]))?
                    .value
            } else {
                let leaf = ProofGoal {
                    id: goal.id.clone(),
                    target,
                    lctx: self.txn.lctx.clone(),
                    introduced: Vec::new(),
                    no_implicit_lambda: false,
                };
                let Some(value) = self.automatic_reflexivity_candidate(&leaf, false)? else {
                    return Ok(None);
                };
                value
            };
            for local in locals.iter().rev() {
                value = self.close_equality_binder(local, value, true)?;
            }
            self.txn.lctx = before.txn.lctx.clone();
            Ok(Some(value))
        })();
        if !matches!(result, Ok(Some(_))) {
            self.restore_simp_trial(before);
        }
        result
    }
}

/// `implies_true`'s statement, `∀ (α : Sort u), (α → True) = True` (`Init/SimpLemmas.lean:279`),
/// read from a declaration's type.
fn implies_true_statement(type_: &Expr) -> bool {
    let is_true = |expr: &Expr| {
        matches!(expr.node(), ExprNode::Const { name, levels }
            if levels.is_empty() && *name == Name::from_components(["True"]))
    };
    let ExprNode::ForallE {
        binder_type, body, ..
    } = type_.node()
    else {
        return false;
    };
    let Some((level, domain, left, right)) = equality_target(body) else {
        return false;
    };
    // A source declaration may state the domain as `Sort (imax u 0)`, the arrow's inferred sort.
    matches!(binder_type.node(), ExprNode::Sort { level } if matches!(level.view(), LevelView::Param(_)))
        && level.normalize() == Level::one()
        && matches!(domain.node(), ExprNode::Sort { level } if level.normalize().is_zero())
        && matches!(left.node(), ExprNode::ForallE { binder_type, body, .. }
            if matches!(binder_type.node(), ExprNode::BVar { idx: 0 }) && is_true(body))
        && is_true(&right)
}

/// Whether `env` declares canonical `Init.SimpLemmas.forall_congr`:
/// `∀ {α : Sort u} {p q : α → Prop} (h : ∀ a, p a = q a), (∀ a, p a) = (∀ a, q a)`.
fn has_canonical_forall_congr(env: &Environment) -> bool {
    let Some(info) = env.find(&Name::from_components(["forall_congr"])) else {
        return false;
    };
    if matches!(info, ConstantInfo::Axiom(a) if a.is_unsafe)
        || matches!(info, ConstantInfo::Defn(d) if d.safety != fln_env::constants::DefinitionSafety::Safe)
    {
        return false;
    }
    let val = info.constant_val();
    let [u_param] = val.level_params.as_slice() else {
        return false;
    };
    let is_bvar =
        |e: &Expr, expected: u32| matches!(e.node(), ExprNode::BVar { idx } if *idx == expected);
    let is_app_bvar = |e: &Expr, f_idx: u32, a_idx: u32| matches!(e.node(), ExprNode::App { f, a } if is_bvar(f, f_idx) && is_bvar(a, a_idx));
    let is_prop =
        |e: &Expr| matches!(e.node(), ExprNode::Sort { level } if level.normalize().is_zero());
    let ExprNode::ForallE {
        binder_type: alpha_ty,
        body: b1,
        ..
    } = val.type_.node()
    else {
        return false;
    };
    if !matches!(alpha_ty.node(), ExprNode::Sort { level } if matches!(level.view(), LevelView::Param(n) if n == u_param))
    {
        return false;
    }
    let ExprNode::ForallE {
        binder_type: p_ty,
        body: b2,
        ..
    } = b1.node()
    else {
        return false;
    };
    if !matches!(p_ty.node(), ExprNode::ForallE { binder_type, body, .. } if is_bvar(binder_type, 0) && is_prop(body))
    {
        return false;
    }
    let ExprNode::ForallE {
        binder_type: q_ty,
        body: b3,
        ..
    } = b2.node()
    else {
        return false;
    };
    if !matches!(q_ty.node(), ExprNode::ForallE { binder_type, body, .. } if is_bvar(binder_type, 1) && is_prop(body))
    {
        return false;
    }
    let ExprNode::ForallE {
        binder_type: h_ty,
        body: concl,
        ..
    } = b3.node()
    else {
        return false;
    };
    let ExprNode::ForallE {
        binder_type: ha_dom,
        body: ha_body,
        ..
    } = h_ty.node()
    else {
        return false;
    };
    if !is_bvar(ha_dom, 2) {
        return false;
    }
    let Some((h_lvl, h_dom, h_lhs, h_rhs)) = equality_target(ha_body) else {
        return false;
    };
    if h_lvl.normalize() != Level::one()
        || !is_prop(&h_dom)
        || !is_app_bvar(&h_lhs, 2, 0)
        || !is_app_bvar(&h_rhs, 1, 0)
    {
        return false;
    }
    let Some((c_lvl, c_dom, c_lhs, c_rhs)) = equality_target(concl) else {
        return false;
    };
    c_lvl.normalize() == Level::one()
        && is_prop(&c_dom)
        && matches!(c_lhs.node(), ExprNode::ForallE { binder_type, body, .. } if is_bvar(binder_type, 3) && is_app_bvar(body, 3, 0))
        && matches!(c_rhs.node(), ExprNode::ForallE { binder_type, body, .. } if is_bvar(binder_type, 3) && is_app_bvar(body, 2, 0))
}
