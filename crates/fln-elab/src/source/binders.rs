//! Dependent lambda/Pi binders elaborated left-to-right on the term worklist.
//! Every written domain remains in the final term. Expected types constrain
//! inference, but never replace annotations or grant declaration admission.
use super::*;
use fln_syntax::source::SourceInfo;

/// Strict implicit brackets are independently either one Unicode atom or
/// a parser group containing two braces (Lean/Parser/Term/Basic.lean).
pub(super) fn expect_delimiter(
    syntax: &Syntax,
    value: &str,
    expected: &'static str,
) -> Result<(), NatDefinitionElabError> {
    if matches!(syntax, Syntax::Node { .. }) && matches!(value, "⦃" | "⦄") {
        let brace = if value == "⦃" { "{" } else { "}" };
        let pair = expect_node(syntax, &Name::from_components(["group"]), 2, expected)?;
        expect_atom(&pair[0], brace, expected)?;
        expect_atom(&pair[1], brace, expected)?;
    } else {
        expect_atom(syntax, value, expected)?;
    }
    Ok(())
}

#[derive(Clone)]
pub(super) struct Binder<'a> {
    names: Vec<Name>,
    annotation: Option<&'a Syntax>,
    style: BinderInfo,
}

#[derive(Clone)]
pub(super) struct Telescope<'a> {
    binders: Vec<Binder<'a>>,
    cursor: usize,
    locals: Vec<LocalDecl>,
    levels: Vec<Level>,
    saved: LocalContext,
    expected: Option<Expr>,
    expected_body: Option<Expr>,
    lambda: bool,
    /// A local recursive header resolves written annotations with its temporary
    /// self in scope. Inferred domains must not retain that discarded binder.
    signature_self: Option<FVarId>,
    pub(super) body: &'a Syntax,
}

impl Telescope<'_> {
    pub(super) fn parameters(&self) -> &[LocalDecl] {
        &self.locals
    }

    pub(super) fn set_signature_self(&mut self, marker: Option<&FVarId>) {
        self.signature_self = marker.cloned();
    }
}

fn invalid() -> NatDefinitionElabError {
    failure(SourceInferenceError::Scope)
}

/// The pin's `blockImplicitLambda` (vendored `Lean/Elab/Term/TermElabM.lean:1647-1694`), on a
/// term whose parentheses and internal pattern-matrix wrappers are dropped: `@f`, `@f a…`,
/// `fun` with an implicit or instance-implicit binder, a hole, a `by` block,
/// `no_implicit_lambda% e` and a type ascription are elaborated without the implicit lambda.
fn blocks_implicit_lambda_leaf(syntax: &Syntax) -> bool {
    let Syntax::Node { kind, args, .. } = syntax else {
        return false;
    };
    let term = |name: &str| kind == &parser_kind(&["Term", name]);
    if [
        "explicit",
        "hole",
        "syntheticHole",
        "byTactic",
        "byTactic'",
        "noImplicitLambda",
        "typeAscription",
    ]
    .into_iter()
    .any(term)
    {
        return true;
    }
    if term("app") {
        return args.first().and_then(Syntax::kind) == Some(&parser_kind(&["Term", "explicit"]));
    }
    if term("fun")
        && let Some(Syntax::Node {
            kind: basic,
            args: parts,
            ..
        }) = args.get(1)
        && basic == &parser_kind(&["Term", "basicFun"])
        && let Some(Syntax::Node { args: binders, .. }) = parts.first()
    {
        return binders.iter().any(|binder| {
            binder.kind() == Some(&parser_kind(&["Term", "implicitBinder"]))
                || binder.kind() == Some(&parser_kind(&["Term", "instBinder"]))
        });
    }
    false
}

fn binder_name(syntax: &Syntax) -> Result<Name, NatDefinitionElabError> {
    match syntax {
        Syntax::Ident { val, .. } if !val.is_anonymous() && val.parent().is_anonymous() => {
            Ok(val.clone())
        }
        // A binder a notation's template introduces carries the expansion's macro scopes: atomic
        // once they are erased, and kept scoped, so only the template's own references (which
        // carry the same scopes) name it.
        Syntax::Ident { val, .. }
            if val.has_macro_scopes() && {
                let erased = val.erase_macro_scopes();
                !erased.is_anonymous() && erased.parent().is_anonymous()
            } =>
        {
            Ok(val.clone())
        }
        Syntax::Node { kind, args, .. } if kind == &parser_kind(&["Term", "hole"]) => {
            let [hole] = args.as_slice() else {
                return Err(invalid());
            };
            expect_atom(hole, "_", "anonymous binder")?;
            Ok(Name::anonymous())
        }
        _ => Err(invalid()),
    }
}

fn simple(syntax: &Syntax) -> bool {
    matches!(syntax, Syntax::Ident { .. }) || syntax.kind() == Some(&parser_kind(&["Term", "hole"]))
}

fn names(syntax: &[Syntax]) -> Result<Vec<Name>, NatDefinitionElabError> {
    if syntax.is_empty() {
        return Err(invalid());
    }
    syntax.iter().map(binder_name).collect()
}

impl Context {
    /// The leading lambda under parentheses and explicit-term wrappers. Keep
    /// `@` attached to this telescope: it suppresses its implicit prefix, not
    /// implicit lambdas in its domains or body.
    pub(super) fn lambda_syntax<'a>(
        &mut self,
        mut syntax: &'a Syntax,
    ) -> Result<Option<(&'a Syntax, bool)>, NatDefinitionElabError> {
        let mut explicit = false;
        loop {
            self.tick()?;
            if let Some(inner) = parenthesized_inner(syntax)? {
                syntax = inner;
                continue;
            }
            if syntax.kind() == Some(&parser_kind(&["Term", "explicit"])) {
                let parts = expect_node(
                    syntax,
                    &parser_kind(&["Term", "explicit"]),
                    2,
                    "explicit lambda",
                )?;
                expect_atom(&parts[0], "@", "explicit lambda prefix")?;
                syntax = &parts[1];
                explicit = true;
                continue;
            }
            return Ok((syntax.kind() == Some(&parser_kind(&["Term", "fun"])))
                .then_some((syntax, explicit)));
        }
    }

    fn term_binder<'a>(
        &mut self,
        syntax: &'a Syntax,
        lambda: bool,
    ) -> Result<Binder<'a>, NatDefinitionElabError> {
        self.tick()?;
        if simple(syntax) {
            return Ok(Binder {
                names: vec![binder_name(syntax)?],
                annotation: None,
                style: BinderInfo::Default,
            });
        }
        let Syntax::Node { kind, args, .. } = syntax else {
            return Err(invalid());
        };
        if lambda
            && (kind == &parser_kind(&["Term", "typeAscription"])
                || kind == &parser_kind(&["Term", "paren"]))
        {
            let typed = kind == &parser_kind(&["Term", "typeAscription"]);
            let parts = expect_node(
                syntax,
                kind,
                if typed { 5 } else { 3 },
                "lambda binder group",
            )?;
            // Validate the same hygienic parentheses as ordinary source terms.
            let _ = parenthesized_inner(&Syntax::node(
                parser_kind(&["Term", "paren"]),
                vec![
                    parts[0].clone(),
                    parts[1].clone(),
                    parts[parts.len() - 1].clone(),
                ],
            ))?;
            let mut ids = Vec::new();
            if parts[1].kind() == Some(&parser_kind(&["Term", "app"])) {
                let app = expect_node(
                    &parts[1],
                    &parser_kind(&["Term", "app"]),
                    2,
                    "lambda binder names",
                )?;
                ids.push(binder_name(&app[0])?);
                ids.extend(names(expect_null_args(&app[1], "lambda binder names")?)?);
            } else {
                ids.push(binder_name(&parts[1])?);
            }
            let annotation = if typed {
                expect_atom(&parts[2], ":", "lambda binder type")?;
                let [domain] = expect_null_args(&parts[3], "lambda binder annotation")? else {
                    return Err(invalid());
                };
                Some(domain)
            } else {
                // An untyped parenthesized global name is a pattern upstream,
                // not a binder. Do not silently turn a constructor into a local.
                for id in &ids {
                    if !id.is_anonymous()
                        && !matches!(self.resolve_global_source_candidates(id)?, Ok(None))
                    {
                        return Err(invalid());
                    }
                }
                None
            };
            return Ok(Binder {
                names: ids,
                annotation,
                style: BinderInfo::Default,
            });
        }
        if kind == &parser_kind(&["Term", "instBinder"]) {
            let [open, name, domain, close] = args.as_slice() else {
                return Err(invalid());
            };
            expect_atom(open, "[", "instance binder opener")?;
            expect_atom(close, "]", "instance binder closer")?;
            let name = match expect_null_args(name, "instance binder name")? {
                [] => Name::anonymous(),
                [name, colon] => {
                    expect_atom(colon, ":", "instance binder colon")?;
                    binder_name(name)?
                }
                _ => return Err(invalid()),
            };
            return Ok(Binder {
                names: vec![name],
                annotation: Some(domain),
                style: BinderInfo::InstImplicit,
            });
        }
        let (style, open, close, arity) = if kind == &parser_kind(&["Term", "implicitBinder"]) {
            (BinderInfo::Implicit, "{", "}", 4)
        } else if kind == &parser_kind(&["Term", "strictImplicitBinder"]) {
            (BinderInfo::StrictImplicit, "⦃", "⦄", 4)
        } else if kind == &parser_kind(&["Term", "explicitBinder"]) {
            (BinderInfo::Default, "(", ")", 5)
        } else {
            return Err(invalid());
        };
        let parts = expect_node(syntax, kind, arity, "term binder")?;
        expect_delimiter(&parts[0], open, "term binder opener")?;
        expect_delimiter(&parts[arity - 1], close, "term binder closer")?;
        if arity == 5 {
            expect_empty_null(&parts[3], "unsupported binder default")?;
        }
        let ids = names(expect_null_args(&parts[1], "term binder names")?)?;
        let annotation = match expect_null_args(&parts[2], "term binder type")? {
            [] => None,
            [colon, domain] => {
                expect_atom(colon, ":", "term binder colon")?;
                Some(domain)
            }
            _ => return Err(invalid()),
        };
        Ok(Binder {
            names: ids,
            annotation,
            style,
        })
    }

    pub(super) fn start_telescope<'a>(
        &mut self,
        syntax: &'a Syntax,
        expected: Option<Expr>,
        lambda: bool,
    ) -> Result<Telescope<'a>, NatDefinitionElabError> {
        let (syntax, explicit) = if lambda {
            // expandMacroImpl? tries expandFun in its own scope, even
            // when a simple lambda falls through to the term elaborator.
            self.header_scope()?;
            self.lambda_syntax(syntax)?.ok_or_else(invalid)?
        } else {
            (syntax, false)
        };
        let dependent = syntax.kind() == Some(&parser_kind(&["Term", "depArrow"]));
        let (raw, annotation, body) = if dependent {
            let parts = expect_node(
                syntax,
                &parser_kind(&["Term", "depArrow"]),
                3,
                "dependent arrow",
            )?;
            if !matches!(&parts[1], Syntax::Atom { val, .. } if val == "->" || val == "→") {
                return Err(invalid());
            }
            (std::slice::from_ref(&parts[0]), None, &parts[2])
        } else if lambda {
            let parts = expect_node(syntax, &parser_kind(&["Term", "fun"]), 2, "lambda")?;
            if !matches!(&parts[0], Syntax::Atom { val, .. } if val == "fun" || val == "λ") {
                return Err(invalid());
            }
            let parts = expect_node(
                &parts[1],
                &parser_kind(&["Term", "basicFun"]),
                4,
                "lambda body",
            )?;
            if !matches!(&parts[2], Syntax::Atom { val, .. } if val == "=>" || val == "↦") {
                return Err(invalid());
            }
            (
                expect_null_args(&parts[0], "lambda binders")?,
                optional_type_syntax(&parts[1])?,
                &parts[3],
            )
        } else {
            let parts = expect_node(
                syntax,
                &parser_kind(&["Term", "forall"]),
                5,
                "universal quantifier",
            )?;
            if !matches!(&parts[0], Syntax::Atom { val, .. } if val == "forall" || val == "∀") {
                return Err(invalid());
            }
            expect_atom(&parts[3], ",", "quantifier separator")?;
            (
                expect_null_args(&parts[1], "quantifier binders")?,
                optional_type_syntax(&parts[2])?,
                &parts[4],
            )
        };
        if raw.is_empty() {
            return Err(invalid());
        }
        let shared = annotation;
        let mut binders = Vec::new();
        // A trailing ascription annotates each bare binder, not the body, and
        // cannot be combined with bracketed binders (the Reference macro rule).
        if let Some(annotation) = shared {
            if !raw.iter().all(simple) {
                return Err(invalid());
            }
            binders.push(Binder {
                names: names(raw)?,
                annotation: Some(annotation),
                style: BinderInfo::Default,
            });
        } else {
            for binder in raw {
                binders.push(self.term_binder(binder, lambda)?);
            }
        }
        // A grouped annotation is elaborated separately for each name, in the
        // context extended by the preceding names, just like separate binders.
        // Reusing one elaborated domain would incorrectly ignore shadowing.
        let mut individual = Vec::new();
        for binder in binders {
            for name in binder.names {
                self.tick()?;
                individual.push(Binder {
                    names: vec![name],
                    annotation: binder.annotation,
                    style: binder.style,
                });
            }
        }
        let mut state = Telescope {
            binders: individual,
            cursor: 0,
            locals: Vec::new(),
            levels: Vec::new(),
            saved: self.txn.lctx.clone(),
            expected_body: if lambda { expected.clone() } else { None },
            expected,
            lambda,
            signature_self: None,
            body,
        };
        if !explicit {
            self.open_implicit_lambda_prefix(&mut state)?;
        }
        Ok(state)
    }

    /// Expected implicit lambdas precede a written ordinary lambda. Explicit
    /// `{}`/`[]` binders suppress this feature; a leading strict implicit alone
    /// does not trigger it. Once triggered, preserve every non-explicit binder.
    /// Synthetic locals cannot capture source names (the Reference uses fresh
    /// macro scopes here); their domains still enter both checked telescopes.
    fn open_implicit_lambda_prefix(
        &mut self,
        state: &mut Telescope<'_>,
    ) -> Result<(), NatDefinitionElabError> {
        if !state.lambda
            || state.binders.iter().any(|binder| {
                matches!(
                    binder.style,
                    BinderInfo::Implicit | BinderInfo::InstImplicit
                )
            })
        {
            return Ok(());
        }
        let Some(expected) = &state.expected_body else {
            return Ok(());
        };
        let mut expected = self.whnf(expected)?;
        if !matches!(
            expected.node(),
            ExprNode::ForallE {
                binder_info: BinderInfo::Implicit | BinderInfo::InstImplicit,
                ..
            }
        ) {
            return Ok(());
        }
        loop {
            self.tick()?;
            let ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } = expected.node()
            else {
                break;
            };
            if *binder_info == BinderInfo::Default {
                break;
            }
            let type_ = self.known_type(binder_type)?.ok_or_else(invalid)?;
            let level = self.sort_level(&Typed {
                value: binder_type.clone(),
                type_,
            })?;
            if *binder_info == BinderInfo::InstImplicit {
                self.validate_instance_binder(binder_type)?;
            }
            let id = FVarId(self.fresh_name()?);
            let stem = if *binder_info == BinderInfo::InstImplicit && binder_name.is_anonymous() {
                Name::from_components(["inst"])
            } else {
                binder_name.clone()
            };
            let name = self.fresh_inaccessible(&stem)?;
            self.txn
                .lctx
                .add_param(id.clone(), name, binder_type.clone(), *binder_info);
            self.declared_binder_names
                .insert(id.clone(), binder_name.clone());
            state.locals.push(
                self.txn
                    .lctx
                    .find(&id)
                    .expect("inserted implicit binder")
                    .clone(),
            );
            state.levels.push(level);
            let body = self.substitute(body, &Expr::fvar(id))?;
            expected = self.whnf(&body)?;
        }
        state.expected_body = Some(expected);
        Ok(())
    }

    /// The pin's implicit lambda (`useImplicitLambda`, `elabImplicitLambda`, vendored
    /// `Lean/Elab/Term/TermElabM.lean:1704-1793`): a term whose expected type starts with an
    /// implicit or instance-implicit binder is elaborated inside `fun {a…} =>`, one binder for
    /// each leading non-explicit binder of that type, against the type that remains. The
    /// telescope returned has no written binders and the term itself as its body; closing it
    /// abstracts the binders and checks the result against `expected`. Nothing is returned
    /// when the feature does not apply.
    fn blocks_implicit_lambda(&mut self, syntax: &Syntax) -> Result<bool, NatDefinitionElabError> {
        let mut stack = vec![syntax];
        while let Some(mut current) = stack.pop() {
            loop {
                self.tick()?;
                if let Some(next) = parenthesized_inner(current)? {
                    current = next;
                    continue;
                }
                if let Syntax::Node { kind, args, .. } = current {
                    if (kind == &parser_kind(&["Term", "matrixScope"])
                        || kind == &parser_kind(&["Term", "matrixBranch"]))
                        && let [_, body] = args.as_slice()
                    {
                        current = body;
                        continue;
                    }
                    if (kind == &parser_kind(&["Term", "matrixAlias"])
                        || kind == &parser_kind(&["Term", "matrixAliasWithEquality"])
                        || kind == &parser_kind(&["Term", "matrixTypeHint"])
                        || kind == &parser_kind(&["Term", "matrixTypeCheck"]))
                        && let [_, _, body] = args.as_slice()
                    {
                        current = body;
                        continue;
                    }
                    if kind == &parser_kind(&["Term", "matrixNamedEq"])
                        && let [_, _, _, body] = args.as_slice()
                    {
                        current = body;
                        continue;
                    }
                    if kind == &parser_kind(&["Term", "matchMatrix"])
                        && let [
                            _,
                            _,
                            _,
                            _,
                            _,
                            Syntax::Node {
                                kind: alts_kind,
                                args: alts_args,
                                ..
                            },
                        ] = args.as_slice()
                        && alts_kind == &parser_kind(&["Term", "matchAlts"])
                        && let [Syntax::Node { args: rows, .. }] = alts_args.as_slice()
                        && !rows.is_empty()
                    {
                        for row in rows {
                            let Syntax::Node {
                                kind: row_kind,
                                args: row_args,
                                ..
                            } = row
                            else {
                                return Ok(false);
                            };
                            if row_kind != &parser_kind(&["Term", "matchAlt"])
                                || row_args.len() != 4
                            {
                                return Ok(false);
                            }
                            stack.push(&row_args[3]);
                        }
                        break;
                    }
                }
                if !blocks_implicit_lambda_leaf(current) {
                    return Ok(false);
                }
                break;
            }
        }
        Ok(true)
    }

    pub(super) fn start_implicit_lambda<'a>(
        &mut self,
        syntax: &'a Syntax,
        expected: &Expr,
    ) -> Result<Option<Telescope<'a>>, NatDefinitionElabError> {
        let mut inner = syntax;
        while let Some(next) = parenthesized_inner(inner)? {
            self.tick()?;
            inner = next;
        }
        if self.blocks_implicit_lambda(inner)? || self.implicit_lambda_blocked(expected)? {
            return Ok(None);
        }
        let reduced = self.whnf(expected)?;
        if !matches!(
            reduced.node(),
            ExprNode::ForallE {
                binder_info: BinderInfo::Implicit | BinderInfo::InstImplicit,
                ..
            }
        ) {
            return Ok(None);
        }
        // A local whose type is still a hole: the pin postpones the term and, once it cannot
        // postpone any more, elaborates it without the feature. Here it never gets the feature.
        if let Syntax::Ident { val, .. } = inner
            && let Some(local) = self.txn.lctx.find_by_user_name(val)
        {
            let type_ = local.type_.clone();
            let mut head = self.instantiate(&type_)?;
            while let ExprNode::App { f, .. } = head.node() {
                head = f.clone();
            }
            if matches!(head.node(), ExprNode::MVar { .. }) {
                return Ok(None);
            }
        }
        let mut state = Telescope {
            binders: Vec::new(),
            cursor: 0,
            locals: Vec::new(),
            levels: Vec::new(),
            saved: self.txn.lctx.clone(),
            expected: Some(expected.clone()),
            expected_body: Some(reduced),
            lambda: true,
            signature_self: None,
            body: syntax,
        };
        self.open_implicit_lambda_prefix(&mut state)?;
        Ok(Some(state))
    }

    /// Whether `type_` is the expected type of a `no_implicit_lambda%` term being elaborated,
    /// which at the pin carries the `noImplicitLambda` annotation (`hasNoImplicitLambdaAnnotation`).
    pub(super) fn implicit_lambda_blocked(
        &mut self,
        type_: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        if self.no_implicit_lambda_types.is_empty() {
            return Ok(false);
        }
        let type_ = self.instantiate(type_)?;
        Ok(self.no_implicit_lambda_types.contains(&type_))
    }

    /// Returns the next annotation to elaborate, or None once all binders are
    /// open. Unannotated domains use an expected Pi domain or a typed hole.
    pub(super) fn next_telescope_domain<'a>(
        &mut self,
        state: &mut Telescope<'a>,
    ) -> Result<Option<&'a Syntax>, NatDefinitionElabError> {
        while state.cursor < state.binders.len() {
            if let Some(header) = &mut self.header_hygiene {
                // toBinderViews invents identifiers before elabFunBinderViews
                // elaborates each domain. An omitted domain is a synthetic
                // hole at the pin, even when we infer it directly from a Pi.
                let group = &mut state.binders[state.cursor];
                for name in &mut group.names {
                    if name.is_anonymous() {
                        header.anonymous_binder(name, state.lambda, group.style)?;
                    }
                    if group.annotation.is_none() {
                        header.fresh()?;
                    }
                }
            }
            if let Some(annotation) = state.binders[state.cursor].annotation {
                return Ok(Some(annotation));
            }
            self.open_telescope_group(state, None)?;
        }
        Ok(None)
    }

    pub(super) fn open_telescope_group(
        &mut self,
        state: &mut Telescope<'_>,
        domain: Option<Typed>,
    ) -> Result<(), NatDefinitionElabError> {
        let group = &state.binders[state.cursor];
        let annotated = domain
            .map(|term| {
                let level = self.sort_level(&term)?;
                Ok((term.value, level))
            })
            .transpose()?;
        for name in &group.names {
            self.tick()?;
            let expected = state
                .expected_body
                .as_ref()
                .map(|ty| self.whnf(ty))
                .transpose()?;
            let (declared_name, hint, codomain) = match expected.as_ref().map(Expr::node) {
                Some(ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    ..
                }) => (
                    Some(binder_name.clone()),
                    // A written lambda receives the expected domain after the
                    // pin's `FunBinders.propagateExpectedType` annotation cleanup.
                    Some(operators::cleanup_annotations(binder_type.clone())),
                    Some(body.clone()),
                ),
                _ => (None, None, None),
            };
            let (domain, level) = if let Some((domain, level)) = &annotated {
                if let Some(hint) = &hint {
                    self.constrain_type(domain, hint)?;
                }
                (domain.clone(), level.clone())
            } else {
                let level = self.level()?;
                let domain = if let Some(hint) = hint {
                    hint
                } else if let Some(marker) = &state.signature_self {
                    // Written annotations above still see the local self, so
                    // shadowing and invalid recursive domains are checked as
                    // written. Only this fresh inference hole uses the scope
                    // that survives the temporary header. Match the omitted
                    // result telescope's exclusion of private predefinitions.
                    let saved = self.txn.lctx.clone();
                    let mut inference = LocalContext::new();
                    for local in saved.decls() {
                        self.tick()?;
                        if &local.id != marker && !self.is_private_self(&local.id) {
                            tactics::eliminate::add_local(&mut inference, local);
                        }
                    }
                    self.txn.lctx = inference;
                    let domain = self.hole(Expr::sort(level.clone()));
                    self.txn.lctx = saved;
                    domain?
                } else {
                    self.hole(Expr::sort(level.clone()))?
                };
                // Its actual sort may be determined by later binders/body.
                let ty = self.known_type(&domain)?.ok_or_else(invalid)?;
                self.constrain_type(&ty, &Expr::sort(level.clone()))?;
                (domain, level)
            };
            if group.style == BinderInfo::InstImplicit {
                self.validate_instance_binder(&domain)?;
            }
            let id = FVarId(self.fresh_name()?);
            let name = if name.is_anonymous() {
                if group.style == BinderInfo::InstImplicit {
                    self.fresh_inaccessible(&Name::from_components(["inst"]))?
                } else {
                    self.fresh_inaccessible(&Name::from_components(["x"]))?
                }
            } else {
                name.clone()
            };
            self.txn
                .lctx
                .add_param(id.clone(), name, domain, group.style);
            if state.lambda
                && let Some(declared_name) = declared_name
            {
                self.declared_binder_names.insert(id.clone(), declared_name);
            }
            state.locals.push(
                self.txn
                    .lctx
                    .find(&id)
                    .expect("new telescope binder")
                    .clone(),
            );
            state.levels.push(level);
            state.expected_body = codomain
                .map(|body| self.substitute(&body, &Expr::fvar(id)))
                .transpose()?;
        }
        state.cursor += 1;
        Ok(())
    }

    pub(super) fn telescope_body_expected(
        &mut self,
        state: &Telescope<'_>,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        if state.lambda {
            self.remember_trace_body_binders(&state.locals);
            if state.expected_body.is_none()
                && self.predefinition.is_some()
                && let Some(expected) = &state.expected
            {
                let mut remaining = expected.clone();
                let mut flexible = false;
                for local in &state.locals {
                    self.tick()?;
                    let reduced = self.whnf(&remaining)?;
                    if let ExprNode::ForallE { body, .. } = reduced.node() {
                        remaining = self.substitute(body, &Expr::fvar(local.id.clone()))?;
                        continue;
                    }
                    let mut head = &reduced;
                    while let ExprNode::App { f, .. } = head.node() {
                        self.tick()?;
                        head = f;
                    }
                    flexible = matches!(head.node(), ExprNode::MVar { .. });
                    if !flexible {
                        // A rigid non-function expected type is checked when
                        // the complete lambda closes. Its body must still run:
                        // a failed tactic candidate can have macro effects.
                        return Ok(None);
                    }
                    break;
                }
                if !flexible {
                    // A later domain may have constrained the original header
                    // after an earlier unknown Pi lost ordinary propagation.
                    return Ok(Some(remaining));
                }
                // The pin synthesizes tactic blocks after the enclosing
                // lambda constrains the predefinition's header. Our worklist
                // executes them immediately, so establish that same Pi shape
                // after the real domains have elaborated, before its body.
                // The original expected type is retained: constraints learned
                // in a domain must govern later tactic alternatives as well.
                let locals = self.txn.lctx.clone();
                let mut outer = LocalContext::new();
                for local in locals.decls() {
                    self.tick()?;
                    if state.signature_self.as_ref() != Some(&local.id)
                        && !self.is_private_self(&local.id)
                    {
                        tactics::eliminate::add_local(&mut outer, local);
                    }
                }
                self.txn.lctx = outer;
                let omitted = self.omitted_result_type(&state.locals);
                self.txn.lctx = locals;
                let omitted = omitted?;
                self.constrain(&omitted.body, &omitted.reference)?;
                let mut type_ = omitted.reference.clone();
                for local in state.locals.iter().rev() {
                    self.tick()?;
                    type_ = Expr::forall_e(
                        local.user_name.clone(),
                        self.instantiate(&local.type_)?,
                        type_.abstract_fvar(&local.id, 0).map_err(|_| invalid())?,
                        local.binder_info,
                    );
                }
                self.constrain_type(&type_, expected)?;
                return Ok(Some(omitted.body));
            }
            Ok(state.expected_body.clone())
        } else {
            Ok(Some(self.type_expected()?))
        }
    }

    /// A local recursive signature is checked with its own abstract self in
    /// scope. Once its lambda domains have been checked, the candidate's real
    /// self binder replaces that temporary one. Saved lambda scopes must not
    /// restore the discarded identity when the source lambdas are closed.
    pub(super) fn forget_telescope_local(
        &mut self,
        state: &mut Telescope<'_>,
        removed: &FVarId,
    ) -> Result<(), NatDefinitionElabError> {
        let mut saved = LocalContext::new();
        for local in state.saved.decls() {
            self.tick()?;
            if &local.id != removed {
                tactics::eliminate::add_local(&mut saved, local);
            }
        }
        state.saved = saved;
        Ok(())
    }

    pub(super) fn finish_telescope(
        &mut self,
        mut state: Telescope<'_>,
        mut body: Typed,
    ) -> Result<Typed, NatDefinitionElabError> {
        for index in 0..state.locals.len() {
            self.tick()?;
            let domain = self.instantiate(&state.locals[index].type_)?;
            if index > 0 && domain.has_expr_mvar() {
                let mut domain_typed = Typed {
                    value: domain,
                    type_: Expr::sort(state.levels[index].clone()),
                };
                self.capture_bound_metavars(
                    &state.locals[..index],
                    &state.saved,
                    &mut domain_typed,
                )?;
                state.locals[index].type_ = domain_typed.value;
            } else {
                state.locals[index].type_ = domain;
            }
        }
        // In Lean 4, a bare identifier or field projection used as a lambda body
        // without an expected type (e.g. `fun _ => none` in `guard_false`) still
        // enters `elabAppArgs` and consumes its leading implicit/instance arguments.
        if state.lambda && state.expected.is_none() {
            let mut body_syntax = state.body;
            while let Some(inner) = parenthesized_inner(body_syntax)? {
                self.tick()?;
                body_syntax = inner;
            }
            let bare_application = matches!(body_syntax, Syntax::Ident { .. })
                || body_syntax.kind() == Some(&parser_kind(&["Term", "explicitUniv"]))
                || body_syntax.kind() == Some(&parser_kind(&["Term", "dotIdent"]))
                || body_syntax.kind() == Some(&parser_kind(&["Term", "proj"]));
            if bare_application {
                body = self.insert_implicits(body, ImplicitInsertion::ApplicationEnd)?;
            }
        }
        body.value = self.instantiate(&body.value)?;
        body.type_ = self.instantiate(&body.type_)?;
        // Flush pending equations and ready instances while the binder locals
        // are still in scope so already-determined metavariables inside the
        // body (e.g. `?m`, `?β` in `fun x => x.bindM f`) are solved directly
        // instead of being hoisted by `capture_bound_metavars` into higher-order
        // metavariables applied to the binder.
        if !self.equations.is_empty() && (body.value.has_expr_mvar() || body.type_.has_expr_mvar())
        {
            self.flush(false)?;
            self.resolve_instances(false)?;
            self.flush(false)?;
            body.value = self.instantiate(&body.value)?;
            body.type_ = self.instantiate(&body.type_)?;
        }
        self.capture_bound_metavars(&state.locals, &state.saved, &mut body)?;
        if self.capture_bound_coercions(&state.locals, &state.saved, &body)? {
            body.value = self.instantiate(&body.value)?;
            body.type_ = self.instantiate(&body.type_)?;
        }
        let mut universe = if state.lambda {
            None
        } else {
            Some(self.sort_level(&body)?)
        };
        for (local, level) in state.locals.iter().zip(&state.levels).rev() {
            self.tick()?;
            let domain = self.instantiate(&local.type_)?;
            body.value = body
                .value
                .abstract_fvar(&local.id, 0)
                .map_err(|_| invalid())?;
            if state.lambda {
                body.type_ = body
                    .type_
                    .abstract_fvar(&local.id, 0)
                    .map_err(|_| invalid())?;
                body.value = Expr::lam(
                    local.user_name.clone(),
                    domain.clone(),
                    body.value,
                    local.binder_info,
                );
                body.type_ = Expr::forall_e(
                    local.user_name.clone(),
                    domain,
                    body.type_,
                    local.binder_info,
                );
            } else {
                body.value = Expr::forall_e(
                    local.user_name.clone(),
                    domain,
                    body.value,
                    local.binder_info,
                );
                universe = Some(
                    Level::try_smart_imax(
                        level.clone(),
                        universe.take().expect("Pi body universe"),
                    )
                    .map_err(|_| invalid())?,
                );
            }
        }
        if let Some(level) = universe {
            // As `inferForallType` leaves it (`src/Lean/Meta/InferType.lean:185`).
            body.type_ = Expr::sort(level.normalize());
        }
        self.txn.lctx = state.saved;
        self.finish_term(body, state.expected.as_ref())
    }
}

/// The pin's `∃` notation (`«term∃_,_»`, `Init/NotationExtra.lean`): a macro over
/// `explicitBinders` whose expansion, `expandExplicitBinders ``Exists`, is one
/// `Exists fun x : T => …` per bound name, innermost last.
fn exists_kind() -> Name {
    Name::str(Name::anonymous(), "term∃_,_")
}

/// `Σ xs, b` and `Σ' xs, b` (`Init/NotationExtra.lean`): the same macro over `Sigma` and
/// `PSigma`, `expandExplicitBinders ``Sigma` and `expandExplicitBinders ``PSigma`. Each node kind with
/// its keyword and the head its expansion applies, resolved where the notation is defined.
/// `(x y : A) × b` and `(x y : A) ×' b` are the same expansion from one bracketed group
/// (`macro:35 xs:bracketedExplicitBinders " × " b:term:35`, `expandBracketedBinders`), keyed by
/// their operator.
fn binder_notation(kind: &Name) -> Option<(&'static str, Name)> {
    if kind == &exists_kind() {
        Some(("∃", Name::from_components(["Exists"])))
    } else if kind == &Name::str(Name::anonymous(), "termExists_,_") {
        Some(("exists", Name::from_components(["Exists"])))
    } else if kind == &Name::str(Name::anonymous(), "termΣ_,_") {
        Some(("Σ", Name::from_components(["_root_", "Sigma"])))
    } else if kind == &Name::str(Name::anonymous(), "termΣ'_,_") {
        Some(("Σ'", Name::from_components(["_root_", "PSigma"])))
    } else if kind == &Name::str(Name::anonymous(), "term_×__1") {
        Some(("×", Name::from_components(["_root_", "Sigma"])))
    } else if kind == &Name::str(Name::anonymous(), "term_×'__1") {
        Some(("×'", Name::from_components(["_root_", "PSigma"])))
    } else {
        None
    }
}

/// Whether a node is an `∃`, `Σ`, `Σ'`, `×` or `×'` binder notation the expansion pass must
/// rewrite.
pub(super) fn is_exists(syntax: &Syntax) -> bool {
    syntax.kind().and_then(binder_notation).is_some()
}

/// A node's parts, taken out of it (`Syntax` drops iteratively, so it cannot be
/// destructured by move). Anything else is handed back unchanged.
fn node_parts(mut syntax: Syntax) -> Result<(Name, Vec<Syntax>), Syntax> {
    if let Syntax::Node { kind, args, .. } = &mut syntax {
        return Ok((kind.clone(), std::mem::take(args)));
    }
    Err(syntax)
}

fn take_null(syntax: Syntax) -> Result<Vec<Syntax>, NatDefinitionElabError> {
    match node_parts(syntax) {
        Ok((kind, args)) if kind == Name::from_components(["null"]) => Ok(args),
        _ => Err(invalid()),
    }
}

/// `(colon, domain)` of an optional `: T`, or nothing.
fn take_domain(syntax: Syntax) -> Result<Option<Syntax>, NatDefinitionElabError> {
    let mut parts = take_null(syntax)?;
    match parts.len() {
        0 => Ok(None),
        2 => {
            expect_atom(&parts[0], ":", "existential binder colon")?;
            Ok(parts.pop())
        }
        _ => Err(invalid()),
    }
}

impl Context {
    /// Rewrite one rebuilt `∃ binders, body` node into the pin's expansion. Every
    /// other node is returned unchanged. Only explicit binders exist in this
    /// notation, as at the pin: `∃ {x}, p` and `∃ [C], p` are refused, and so is a
    /// pattern position (`∃` is a term, never a pattern).
    pub(super) fn expand_exists_node(
        &mut self,
        syntax: Syntax,
        pattern: bool,
    ) -> Result<Syntax, NatDefinitionElabError> {
        let Some((word, head)) = syntax.kind().and_then(binder_notation) else {
            return Ok(syntax);
        };
        if pattern {
            return Err(invalid());
        }
        // ASCII `exists`, `Σ` and `Σ'` need their declaring module (`Init.NotationExtra`),
        // as its `ParserDescr` constant witnesses. The `exists` tactic token alone does
        // not provide the term notation (`prelude` + `import Init.Core`).
        if word != "∃"
            && !self
                .txn
                .env
                .contains(syntax.kind().expect("a binder notation node"))
        {
            return Err(invalid());
        }
        let Ok((_, parts)) = node_parts(syntax) else {
            return Err(invalid());
        };
        let lean = |name: &str| Name::from_components(["Lean", name]);
        let (binders, body) = if matches!(word, "×" | "×'") {
            // One bracketed group before the operator: the same shape as one group of `Σ`'s.
            let Ok([group, operator, body]) = <[Syntax; 3]>::try_from(parts) else {
                return Err(invalid());
            };
            expect_atom(&operator, word, "dependent pair operator")?;
            let groups = Syntax::node(Name::from_components(["null"]), vec![group]);
            (Syntax::node(lean("explicitBinders"), vec![groups]), body)
        } else {
            let Ok([keyword, binders, separator, body]) = <[Syntax; 4]>::try_from(parts) else {
                return Err(invalid());
            };
            expect_atom(&keyword, word, "existential keyword")?;
            expect_atom(&separator, ",", "existential separator")?;
            (binders, body)
        };
        let binder_ident = |syntax: Syntax| -> Result<Syntax, NatDefinitionElabError> {
            match node_parts(syntax) {
                Ok((kind, args)) if kind == lean("binderIdent") => {
                    let Ok([name]) = <[Syntax; 1]>::try_from(args) else {
                        return Err(invalid());
                    };
                    if !simple(&name) {
                        return Err(invalid());
                    }
                    Ok(name)
                }
                _ => Err(invalid()),
            }
        };
        let inner = match node_parts(binders) {
            Ok((kind, args)) if kind == lean("explicitBinders") => {
                let Ok([inner]) = <[Syntax; 1]>::try_from(args) else {
                    return Err(invalid());
                };
                inner
            }
            _ => return Err(invalid()),
        };
        let mut bound: Vec<(Syntax, Option<Syntax>)> = Vec::new();
        match node_parts(inner) {
            // `unbracketedExplicitBinders`: names with one optional shared type.
            Ok((kind, args)) if kind == lean("unbracketedExplicitBinders") => {
                let Ok([names, domain]) = <[Syntax; 2]>::try_from(args) else {
                    return Err(invalid());
                };
                let domain = take_domain(domain)?;
                for name in take_null(names)? {
                    self.tick()?;
                    bound.push((binder_ident(name)?, domain.clone()));
                }
            }
            // One `bracketedExplicitBinders` per `(names : type)` group.
            Ok((kind, groups)) if kind == Name::from_components(["null"]) => {
                for group in groups {
                    self.tick()?;
                    let Ok((kind, parts)) = node_parts(group) else {
                        return Err(invalid());
                    };
                    if kind != lean("bracketedExplicitBinders") {
                        return Err(invalid());
                    }
                    let Ok([open, names, colon, domain, close]) = <[Syntax; 5]>::try_from(parts)
                    else {
                        return Err(invalid());
                    };
                    expect_atom(&open, "(", "existential binder opener")?;
                    expect_atom(&colon, ":", "existential binder colon")?;
                    expect_atom(&close, ")", "existential binder closer")?;
                    for name in take_null(names)? {
                        bound.push((binder_ident(name)?, Some(domain.clone())));
                    }
                }
            }
            _ => return Err(invalid()),
        }
        if bound.is_empty() {
            return Err(invalid());
        }
        let mut result = body;
        for (name, domain) in bound.into_iter().rev() {
            self.tick()?;
            let annotation = match domain {
                Some(domain) => Syntax::node(
                    Name::from_components(["null"]),
                    vec![Syntax::node(
                        parser_kind(&["Term", "typeSpec"]),
                        vec![Syntax::atom(SourceInfo::None, ":"), domain],
                    )],
                ),
                None => Syntax::node(Name::from_components(["null"]), Vec::new()),
            };
            let lambda = Syntax::node(
                parser_kind(&["Term", "fun"]),
                vec![
                    Syntax::atom(SourceInfo::None, "fun"),
                    Syntax::node(
                        parser_kind(&["Term", "basicFun"]),
                        vec![
                            Syntax::node(Name::from_components(["null"]), vec![name]),
                            annotation,
                            Syntax::atom(SourceInfo::None, "=>"),
                            result,
                        ],
                    ),
                ],
            );
            result = Syntax::node(
                parser_kind(&["Term", "app"]),
                vec![
                    Syntax::Ident {
                        info: SourceInfo::None,
                        raw_val: fln_syntax::source::ByteSpan::default().into(),
                        val: head.clone(),
                        preresolved: Vec::new(),
                    },
                    Syntax::node(Name::from_components(["null"]), vec![lambda]),
                ],
            );
        }
        Ok(result)
    }
}

/// The binder-predicate quantifiers `∀ x ∈ s, p` and `∃ x < n, p` (`Init/BinderPredicates.lean`).
pub(super) fn is_binder_predicate(syntax: &Syntax) -> bool {
    syntax.kind().is_some_and(|kind| {
        kind == &Name::from_components(["Lean", "term∀__,_"])
            || kind == &Name::from_components(["Lean", "term∃__,_"])
    })
}

fn infix(kind: &str, left: Syntax, operator: &str, right: Syntax) -> Syntax {
    Syntax::node(
        Name::str(Name::anonymous(), kind),
        vec![left, Syntax::atom(SourceInfo::None, operator), right],
    )
}

impl Context {
    /// The pin's `macro_rules` for binder predicates: `∀ x pred, p` is `∀ x,
    /// satisfies_binder_pred% x pred → p` and `∃ x pred, p` is `∃ x, … ∧ p`, where
    /// `satisfies_binder_pred% x (∈ s)` is `x ∈ s` (each operator alike). `∃ x, q` is then
    /// `Exists fun x => q`, as the `∃` expansion builds it. A `_` binder is the pin's fresh
    /// `x`, here a numeric name no source identifier spells. Any other node is unchanged.
    pub(super) fn expand_binder_predicate_node(
        &mut self,
        syntax: Syntax,
        pattern: bool,
    ) -> Result<Syntax, NatDefinitionElabError> {
        if !is_binder_predicate(&syntax) {
            return Ok(syntax);
        }
        if pattern {
            return Err(invalid());
        }
        let exists = syntax.kind() == Some(&Name::from_components(["Lean", "term∃__,_"]));
        let Ok((_, parts)) = node_parts(syntax) else {
            return Err(invalid());
        };
        let Ok([keyword, binder, predicate, separator, body]) = <[Syntax; 5]>::try_from(parts)
        else {
            return Err(invalid());
        };
        expect_atom(
            &keyword,
            if exists { "∃" } else { "∀" },
            "binder predicate keyword",
        )?;
        expect_atom(&separator, ",", "binder predicate separator")?;
        let name = match node_parts(binder) {
            Ok((kind, args)) if kind == Name::from_components(["Lean", "binderIdent"]) => {
                let Ok([name]) = <[Syntax; 1]>::try_from(args) else {
                    return Err(invalid());
                };
                match name {
                    Syntax::Ident { .. } => name,
                    _ if name.kind() == Some(&parser_kind(&["Term", "hole"])) => {
                        let serial = self.next;
                        self.fresh_name()?;
                        Syntax::Ident {
                            info: SourceInfo::None,
                            raw_val: fln_syntax::source::ByteSpan::default().into(),
                            val: Name::num(Name::anonymous(), serial),
                            preresolved: Vec::new(),
                        }
                    }
                    _ => return Err(invalid()),
                }
            }
            _ => return Err(invalid()),
        };
        let Ok((kind, args)) = node_parts(predicate) else {
            return Err(invalid());
        };
        let Ok([operator, bound]) = <[Syntax; 2]>::try_from(args) else {
            return Err(invalid());
        };
        let Syntax::Atom { val: spelling, .. } = &operator else {
            return Err(invalid());
        };
        if !matches!(
            spelling.as_str(),
            "∈" | "∉" | "⊆" | "⊂" | "⊇" | "⊃" | "<" | "≤" | ">" | "≥" | "≠"
        ) || kind != Name::from_components(["Lean", format!("binderPred{spelling}_").as_str()])
        {
            return Err(invalid());
        }
        let condition = infix(&format!("term_{spelling}_"), name.clone(), spelling, bound);
        let null = |args: Vec<Syntax>| Syntax::node(Name::from_components(["null"]), args);
        if exists {
            let body = infix("term_∧_", condition, "∧", body);
            let lambda = Syntax::node(
                parser_kind(&["Term", "fun"]),
                vec![
                    Syntax::atom(SourceInfo::None, "fun"),
                    Syntax::node(
                        parser_kind(&["Term", "basicFun"]),
                        vec![
                            null(vec![name]),
                            null(Vec::new()),
                            Syntax::atom(SourceInfo::None, "=>"),
                            body,
                        ],
                    ),
                ],
            );
            return Ok(Syntax::node(
                parser_kind(&["Term", "app"]),
                vec![
                    Syntax::Ident {
                        info: SourceInfo::None,
                        raw_val: fln_syntax::source::ByteSpan::default().into(),
                        val: Name::from_components(["Exists"]),
                        preresolved: Vec::new(),
                    },
                    null(vec![lambda]),
                ],
            ));
        }
        let body = Syntax::node(
            parser_kind(&["Term", "arrow"]),
            vec![condition, Syntax::atom(SourceInfo::None, "→"), body],
        );
        Ok(Syntax::node(
            parser_kind(&["Term", "forall"]),
            vec![
                Syntax::atom(SourceInfo::None, "∀"),
                null(vec![name]),
                null(Vec::new()),
                Syntax::atom(SourceInfo::None, ","),
                body,
            ],
        ))
    }
}

impl Context {
    /// A Nat offset pattern, `p + k` with a numeral `k` (the pin's `Nat` literal
    /// offsets in `Lean.Meta.Match`): in a pattern position it is `Nat.succ` applied
    /// `k` times to `p`, which is the constructor pattern the pin's match compiler
    /// reduces it to. A `+` anywhere else, or with a non-numeral right side, is left
    /// to the ordinary term elaborator.
    pub(super) fn expand_offset_pattern(
        &mut self,
        syntax: Syntax,
        pattern: bool,
    ) -> Result<Syntax, NatDefinitionElabError> {
        if !pattern || syntax.kind() != Some(&Name::str(Name::anonymous(), "term_+_")) {
            return Ok(syntax);
        }
        let offset = match &syntax {
            Syntax::Node { args, .. } => match args.as_slice() {
                [_, _, Syntax::Node { kind, args, .. }]
                    if kind == &Name::str(Name::anonymous(), "num") =>
                {
                    match args.as_slice() {
                        [Syntax::Atom { val, .. }] => val.parse::<u32>().ok(),
                        _ => None,
                    }
                }
                _ => None,
            },
            _ => None,
        };
        // A large literal offset would unfold into that many constructor patterns.
        const MAX_OFFSET: u32 = 4096;
        let Some(offset) = offset.filter(|offset| *offset <= MAX_OFFSET) else {
            return Ok(syntax);
        };
        let Ok((_, parts)) = node_parts(syntax) else {
            return Err(invalid());
        };
        let Ok([mut result, plus, _]) = <[Syntax; 3]>::try_from(parts) else {
            return Err(invalid());
        };
        expect_atom(&plus, "+", "offset pattern")?;
        for _ in 0..offset {
            self.tick()?;
            result = Syntax::node(parser_kind(&["Term", "flnOffsetSucc"]), vec![result]);
        }
        Ok(result)
    }
}
