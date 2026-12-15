//! Preserve the pin's `@[macro_inline]` code generation contract.
//!
//! The pin's compiler unfolds every application of a `@[macro_inline]` definition
//! before it evaluates anything (`macroInline`, vendored
//! `src/Lean/Compiler/LCNF/ToDecl.lean:22`, applied at `:157` and again after
//! matcher inlining at `:161`), so an argument the body does not select is never
//! evaluated. [`Preparation::macro_inline`] does the same from the environment's
//! own tags (`fln_elab::macro_inline`), while the original proof context still
//! exists; the selected branches stay branches of the eliminator the body uses.
//!
//! A source-seed environment carries no compiler attributes, so its `ite`/`dite`
//! keep the earlier special case: unfold only a verified complete logical model;
//! the ordinary Decidable recursor supplies native lazy branches and its usual
//! checked-family representation guard.
use super::*;
use fln_env::constants::DefinitionSafety;

#[cfg(test)]
mod tests;

impl Preparation<'_> {
    fn canonical_decision_cases_on(&mut self) -> Result<bool, IngressError> {
        use fln_core::level::Level;
        let label = name("Decidable.casesOn");
        let Some(ConstantInfo::Defn(actual)) = self.environment.find(&label) else {
            return Ok(false);
        };
        let actual = actual.clone();
        let u = name("u");
        if actual.safety != DefinitionSafety::Safe
            || actual.base.level_params != [u.clone()]
            || actual.all != [label]
        {
            return Ok(false);
        }
        let b = |index| Expr::bvar(index).expect("fixed casesOn telescope");
        let c = |label| Expr::const_(name(label), vec![]);
        let apply = |head, args: Vec<Expr>| args.into_iter().fold(head, Expr::app);
        let pi =
            |domain, body| Expr::forall_e(Name::anonymous(), domain, body, BinderInfo::Default);
        let lambda = |domain, body| Expr::lam(Name::anonymous(), domain, body, BinderInfo::Default);
        let binders = [
            (Expr::sort(Level::zero()), BinderInfo::Implicit),
            (
                pi(
                    Expr::app(c("Decidable"), b(0)),
                    Expr::sort(Level::param(u.clone())),
                ),
                BinderInfo::Implicit,
            ),
            (Expr::app(c("Decidable"), b(1)), BinderInfo::Default),
            (
                pi(
                    Expr::app(c("Not"), b(2)),
                    Expr::app(b(2), apply(c("Decidable.isFalse"), vec![b(3), b(0)])),
                ),
                BinderInfo::Default,
            ),
            (
                pi(
                    b(3),
                    Expr::app(b(3), apply(c("Decidable.isTrue"), vec![b(4), b(0)])),
                ),
                BinderInfo::Default,
            ),
        ];
        let mut type_ = Expr::app(b(3), b(2));
        let mut value = apply(
            Expr::const_(name("Decidable.rec"), vec![Level::param(u)]),
            vec![
                b(4),
                b(3),
                lambda(Expr::app(c("Not"), b(4)), Expr::app(b(2), b(0))),
                lambda(b(4), Expr::app(b(1), b(0))),
                b(2),
            ],
        );
        for (domain, info) in binders.into_iter().rev() {
            self.tick()?;
            type_ = Expr::forall_e(Name::anonymous(), domain.clone(), type_, info);
            value = Expr::lam(Name::anonymous(), domain, value, info);
        }
        Ok(crate::olean_imports::expr_eqv(&actual.base.type_, &type_)
            && crate::olean_imports::expr_eqv(&actual.value, &value))
    }

    fn canonical_v436_dite_body(u: &Name) -> Expr {
        use fln_core::level::Level;
        let b = |index| Expr::bvar(index).expect("fixed v4.36 dite telescope");
        let c = |label| Expr::const_(name(label), vec![]);
        let apply = |head, args: Vec<Expr>| args.into_iter().fold(head, Expr::app);
        let motive = Expr::lam(
            Name::anonymous(),
            c("Bool"),
            Expr::forall_e(
                Name::anonymous(),
                apply(c("Bool.Reflects"), vec![b(0), b(4)]),
                b(6),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        );
        apply(
            Expr::const_(name("Bool.casesOn"), vec![Level::param(u.clone())]),
            vec![
                motive,
                apply(c("Decidable.decide"), vec![b(3), b(2)]),
                b(0),
                b(1),
                apply(c("Decidable.reflects_decide"), vec![b(3), b(2)]),
            ],
        )
    }

    fn canonical_v436_conditional_body(
        &mut self,
        dependent: bool,
        level_params: &[Name],
        actual_body: &Expr,
    ) -> Result<bool, IngressError> {
        use fln_core::level::Level;
        let [u] = level_params else {
            return Ok(false);
        };
        self.tick()?;
        // Verify Decidable.decide (Defn) and Decidable.reflects_decide (Thm) are canonical projections.
        let b0 = Expr::bvar(0).expect("proj self");
        let make_proj = |field_idx: u64| {
            Expr::lam(
                Name::anonymous(),
                Expr::sort(Level::zero()),
                Expr::lam(
                    Name::anonymous(),
                    Expr::app(Expr::const_(name("Decidable"), vec![]), b0.clone()),
                    Expr::proj(name("Decidable"), field_idx, b0.clone()),
                    BinderInfo::InstImplicit,
                ),
                BinderInfo::Default,
            )
        };
        let Some(ConstantInfo::Defn(decide_def)) = self.environment.find(&name("Decidable.decide"))
        else {
            return Ok(false);
        };
        if decide_def.safety != DefinitionSafety::Safe
            || !decide_def.base.level_params.is_empty()
            || decide_def.all != [name("Decidable.decide")]
            || !crate::olean_imports::expr_eqv(&decide_def.value, &make_proj(0))
        {
            return Ok(false);
        }
        let Some(ConstantInfo::Thm(reflects_thm)) =
            self.environment.find(&name("Decidable.reflects_decide"))
        else {
            return Ok(false);
        };
        if !reflects_thm.base.level_params.is_empty()
            || reflects_thm.all != [name("Decidable.reflects_decide")]
            || !crate::olean_imports::expr_eqv(&reflects_thm.value, &make_proj(1))
        {
            return Ok(false);
        }
        // Verify Bool.casesOn is present and safe.
        if !matches!(
            self.environment.find(&name("Bool.casesOn")),
            Some(ConstantInfo::Defn(def)) if def.safety == DefinitionSafety::Safe && def.base.level_params.len() == 1
        ) {
            return Ok(false);
        }
        if dependent {
            return Ok(crate::olean_imports::expr_eqv(
                actual_body,
                &Self::canonical_v436_dite_body(u),
            ));
        }
        let b = |index| Expr::bvar(index).expect("fixed v4.36 ite telescope");
        let c = |label| Expr::const_(name(label), vec![]);
        let apply = |head, args: Vec<Expr>| args.into_iter().fold(head, Expr::app);
        let expected_ite = apply(
            Expr::const_(name("dite"), vec![Level::param(u.clone())]),
            vec![
                b(4),
                b(3),
                b(2),
                Expr::lam(Name::anonymous(), b(3), b(2), BinderInfo::Default),
                Expr::lam(
                    Name::anonymous(),
                    Expr::app(c("Not"), b(3)),
                    b(1),
                    BinderInfo::Default,
                ),
            ],
        );
        if !crate::olean_imports::expr_eqv(actual_body, &expected_ite) {
            return Ok(false);
        }
        // `ite` delegates to `dite`; ensure `dite` itself is canonical and lazy.
        let Some(ConstantInfo::Defn(dite_def)) = self.environment.find(&name("dite")) else {
            return Ok(false);
        };
        let [dite_u] = dite_def.base.level_params.as_slice() else {
            return Ok(false);
        };
        if dite_def.safety != DefinitionSafety::Safe || dite_def.all != [name("dite")] {
            return Ok(false);
        }
        let mut dite_body = dite_def.value.clone();
        for _ in 0..5 {
            let ExprNode::Lam { body: next, .. } = dite_body.node() else {
                return Ok(false);
            };
            dite_body = next.clone();
        }
        Ok(crate::olean_imports::expr_eqv(
            &dite_body,
            &Self::canonical_v436_dite_body(dite_u),
        ))
    }

    /// Unfold an application of a `@[macro_inline]` definition, as the pin's `macroInline`:
    /// `instantiateValueLevelParams` and then `Expr.beta` over the unevaluated argument
    /// expressions. A partial application leaves the remaining lambdas, and extra arguments
    /// are applied to the body. A bare constant is the pin's case with no argument.
    pub(super) fn macro_inline(
        &mut self,
        head: &Expr,
        arguments: &[Expr],
    ) -> Result<Option<Expr>, IngressError> {
        let ExprNode::Const {
            name: callee,
            levels,
        } = head.node()
        else {
            return Ok(None);
        };
        if self.macro_inline.is_none() {
            // Bound the metadata work before decoding. A failed read never
            // populates the cache, and is never read as "nothing is tagged".
            if let Some(state) = self
                .environment
                .extension(&fln_elab::macro_inline::journal_name())
            {
                for entry in state.entries() {
                    let observed = self
                        .visited
                        .saturating_add(1)
                        .saturating_add(entry.payload.len());
                    if observed > self.limits.max_nodes {
                        return Err(IngressError::ResourceLimit {
                            resource: IngressResource::Nodes,
                            limit: self.limits.max_nodes,
                            observed,
                        });
                    }
                    self.visited = observed;
                }
            }
            let names =
                fln_elab::macro_inline::read(self.environment).map_err(|error| match error {
                    fln_elab::macro_inline::MacroInlineError::Limit => {
                        IngressError::MetadataResourceExhausted {
                            kind: "native macro_inline journal capacity",
                        }
                    }
                    _ => unsupported("malformed native macro_inline journal"),
                })?;
            self.macro_inline = Some(names);
        }
        // Simplify the constant before inspecting its inline tag. Expanding
        // the old body here would erase the call that the rule replaces.
        let effective = self.csimp_target(callee)?.unwrap_or_else(|| callee.clone());
        if !self
            .macro_inline
            .as_ref()
            .is_some_and(|names| names.contains(&effective))
        {
            return Ok(None);
        }
        // The journal read admitted only a non-mutual definition under this name.
        let Some(ConstantInfo::Defn(definition)) = self.environment.find(&effective).cloned()
        else {
            return Err(unsupported("macro_inline definition"));
        };
        if definition.base.level_params.len() != levels.len() {
            return Err(unsupported("macro_inline universe arity"));
        }
        self.tick()?;
        let mut body =
            self.universe_instance(&definition.value, &definition.base.level_params, levels)?;
        let mut cursor = 0usize;
        let mut applied = Vec::new();
        while cursor < arguments.len() {
            applied.clear();
            while cursor < arguments.len() {
                self.tick()?;
                // `Expr.beta` looks through metadata while arguments remain.
                while let ExprNode::MData { expr, .. } = body.node() {
                    self.tick()?;
                    body = expr.clone();
                }
                let ExprNode::Lam { body: next, .. } = body.node() else {
                    break;
                };
                reserve(&mut applied, self.limits.max_application_args)?;
                applied.push(arguments[cursor].clone());
                body = next.clone();
                cursor += 1;
            }
            if applied.is_empty() {
                break;
            }
            body = self.substitutions(&body, &applied)?;
        }
        for argument in &arguments[cursor..] {
            self.tick()?;
            body = Expr::app(body, argument.clone());
        }
        Ok(Some(body))
    }

    pub(super) fn lazy_conditional(
        &mut self,
        head: &Expr,
        arguments: &[Expr],
    ) -> Result<Option<Expr>, IngressError> {
        let ExprNode::Const {
            name: callee,
            levels,
        } = head.node()
        else {
            return Ok(None);
        };
        let dependent = if callee == &name("ite") {
            false
        } else if callee == &name("dite") {
            true
        } else {
            return Ok(None);
        };
        if levels.len() != 1 || arguments.len() < 5 {
            return Ok(None);
        }
        let Some(ConstantInfo::Defn(actual)) = self.environment.find(callee).cloned() else {
            return Ok(None);
        };
        let index = usize::from(dependent);
        if !self.conditional_contracts[index] {
            let Some(Declaration::Defn(expected)) = fln_elab::seed::source_seed_declarations_iter()
                .find(|declaration| {
                    matches!(declaration, Declaration::Defn(definition)
                        if definition.base.name == *callee)
                })
            else {
                return Err(unsupported("conditional logical model"));
            };
            self.tick()?;
            if actual.safety != DefinitionSafety::Safe
                || actual.base.level_params != expected.base.level_params
                || actual.all != expected.all
                || !crate::olean_imports::expr_eqv(&actual.base.type_, &expected.base.type_)
            {
                return Ok(None);
            }
            let mut actual_body = actual.value.clone();
            let mut expected_body = expected.value;
            for _ in 0..5 {
                self.tick()?;
                let (
                    ExprNode::Lam {
                        binder_type: actual_type,
                        body: actual_next,
                        binder_info: actual_info,
                        ..
                    },
                    ExprNode::Lam {
                        binder_type: expected_type,
                        body: expected_next,
                        binder_info: expected_info,
                        ..
                    },
                ) = (actual_body.node(), expected_body.node())
                else {
                    return Ok(None);
                };
                if actual_info != expected_info
                    || !crate::olean_imports::expr_eqv(actual_type, expected_type)
                {
                    return Ok(None);
                }
                actual_body = actual_next.clone();
                expected_body = expected_next.clone();
            }
            // The Prelude writes casesOn; the seed writes its recursor.
            // Compare each complete shape without beta, delta or zeta
            // reduction: a strict unused computation is not this contract.
            if !crate::olean_imports::expr_eqv(&actual_body, &expected_body) {
                let (recursor, parts) = self.spine(&expected_body)?;
                let ExprNode::Const {
                    levels: recursor_levels,
                    ..
                } = recursor.node()
                else {
                    return Err(unsupported("conditional recursor model"));
                };
                if parts.len() != 5 {
                    return Err(unsupported("conditional recursor model"));
                }
                let expected_cases_on = [0, 1, 4, 2, 3].into_iter().fold(
                    Expr::const_(name("Decidable.casesOn"), recursor_levels.clone()),
                    |head, index| Expr::app(head, parts[index].clone()),
                );
                let matched_v432 = crate::olean_imports::expr_eqv(&actual_body, &expected_cases_on)
                    && self.canonical_decision_cases_on()?;
                let matched_v436 = !matched_v432
                    && self.canonical_v436_decidable_family()
                    && self.canonical_v436_conditional_body(
                        dependent,
                        &actual.base.level_params,
                        &actual_body,
                    )?;
                if !matched_v432 && !matched_v436 {
                    return Ok(None);
                }
            }
            self.conditional_contracts[index] = true;
        }
        let mut body = self.universe_instance(&actual.value, &actual.base.level_params, levels)?;
        for _ in 0..5 {
            self.tick()?;
            let ExprNode::Lam { body: next, .. } = body.node() else {
                return Err(unsupported("conditional lambda telescope"));
            };
            body = next.clone();
        }
        body = self.substitutions(&body, &arguments[..5])?;
        for argument in &arguments[5..] {
            self.tick()?;
            body = Expr::app(body, argument.clone());
        }
        Ok(Some(body))
    }

    /// A `casesOn` auxiliary or a match auxiliary is inlined at its call site, as the pin's
    /// compiler does (`toLCNF` turns `casesOn` into `cases` and inlines matchers), so each
    /// alternative stays a branch of the underlying recursor, evaluated only when selected.
    /// Called as an ordinary function, every alternative was evaluated before one was chosen:
    /// `Option.get!`'s matcher passes `h_2 Unit.unit`, so its panic printed on every call
    /// (fln-panic-contract-seed-regression-q8iy). Inlining is delta reduction of a checked,
    /// safe, non-recursive definition. Seed `Decidable.casesOn` keeps its 2-constructor
    /// decision path; under Lean v4.36+ (`class Decidable | intro`), `Decidable.falseTrueCases`
    /// and 1-constructor `Decidable.casesOn` inline lazily to `Decidable.rec` and `Bool.rec`.
    pub(super) fn lazy_eliminator(
        &mut self,
        head: &Expr,
        arguments: &[Expr],
    ) -> Result<Option<Expr>, IngressError> {
        let ExprNode::Const {
            name: callee,
            levels,
        } = head.node()
        else {
            return Ok(None);
        };
        let fln_core::name::LeafView::Str(leaf) = callee.leaf_view() else {
            return Ok(None);
        };
        let v436_decidable = (callee == &name("Decidable.casesOn")
            || callee == &name("Decidable.falseTrueCases"))
            && self.canonical_v436_decidable_family();
        let cases_on = leaf == "casesOn";
        let matcher = leaf
            .strip_prefix("match_")
            .is_some_and(|index| !index.is_empty() && index.bytes().all(|b| b.is_ascii_digit()));
        if (!cases_on && !matcher && !v436_decidable)
            || (callee == &name("Decidable.casesOn") && !v436_decidable)
        {
            return Ok(None);
        }
        if v436_decidable
            && (self.has_implementation(callee)? || self.has_extern_attribute(callee)?)
        {
            return Ok(None);
        }
        let Some(ConstantInfo::Defn(definition)) = self.environment.find(callee).cloned() else {
            return Ok(None);
        };
        if definition.safety != DefinitionSafety::Safe
            || definition.base.level_params.len() != levels.len()
        {
            return Ok(None);
        }
        self.tick()?;
        let eligible = if cases_on {
            fln_elab::aux_recursors::AuxRecursors::read(self.environment)
                .map_err(|_| unsupported("auxiliary recursor journal"))?
                .contains(callee)
        } else {
            fln_elab::reducibility::table(self.environment)
                .map_err(|_| unsupported("matcher reducibility"))?
                .get(callee)
                .is_some_and(fln_elab::reducibility::Reducibility::unfolds_at_instances)
        };
        if !eligible {
            return Ok(None);
        }
        let mut body =
            self.universe_instance(&definition.value, &definition.base.level_params, levels)?;
        let mut cursor = 0usize;
        let mut applied = Vec::new();
        while cursor < arguments.len() {
            applied.clear();
            while cursor < arguments.len() {
                self.tick()?;
                let ExprNode::Lam { body: next, .. } = body.node() else {
                    break;
                };
                reserve(&mut applied, self.limits.max_application_args)?;
                applied.push(arguments[cursor].clone());
                body = next.clone();
                cursor += 1;
            }
            if applied.is_empty() {
                break;
            }
            body = self.substitutions(&body, &applied)?;
        }
        for argument in &arguments[cursor..] {
            self.tick()?;
            body = Expr::app(body, argument.clone());
        }
        Ok(Some(body))
    }
}
