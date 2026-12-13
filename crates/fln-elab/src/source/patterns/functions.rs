//! Lambda patterns preserve the complete source telescope before destructuring.
use super::*;

fn simple_binder(syntax: &Syntax) -> bool {
    matches!(syntax, Syntax::Ident { .. }) || syntax.kind() == Some(&parser_kind(&["Term", "hole"]))
}

/// The pin's `getFunBinderIds?`: an identifier/hole or an application made
/// entirely of identifiers/holes may be a grouped telescope. Borrow its head
/// and arguments, so the pre-scan need not allocate a list of binder names.
fn binder_names(syntax: &Syntax) -> Option<(&Syntax, &[Syntax])> {
    if simple_binder(syntax) {
        return Some((syntax, &[]));
    }
    let [head, arguments] = expect_node(
        syntax,
        &parser_kind(&["Term", "app"]),
        2,
        "lambda binder names",
    )
    .ok()?
    else {
        return None;
    };
    let arguments = expect_null_args(arguments, "lambda binder names").ok()?;
    (simple_binder(head) && arguments.iter().all(simple_binder)).then_some((head, arguments))
}

impl Context {
    /// `expandFunBinders` distinguishes `(x y)` from `(Ctor field)` by global
    /// name resolution. A bare identifier is always a binder; its parenthesized
    /// spelling is a pattern if any name in the group resolves globally.
    fn fun_pattern_binder(&mut self, binder: &Syntax) -> Result<bool, NatDefinitionElabError> {
        self.tick()?;
        if simple_binder(binder) {
            return Ok(false);
        }
        if let Some(kind) = binder.kind()
            && [
                "explicitBinder",
                "implicitBinder",
                "strictImplicitBinder",
                "instBinder",
            ]
            .into_iter()
            .any(|name| kind == &parser_kind(&["Term", name]))
        {
            return Ok(false);
        }
        if binder.kind() == Some(&parser_kind(&["Term", "typeAscription"])) {
            let parts = expect_node(
                binder,
                &parser_kind(&["Term", "typeAscription"]),
                5,
                "lambda binder annotation",
            )?;
            // An explicit type disambiguates `(Ctor x : T)` as names, exactly
            // as at the pin. Do not move pattern annotations into the lambda
            // telescope: they belong to the later match's dependent scope.
            return Ok(binder_names(&parts[1]).is_none());
        }
        if let Some(inner) = parenthesized_inner(binder)?
            && let Some((head, arguments)) = binder_names(inner)
        {
            for name in std::iter::once(head).chain(arguments) {
                self.tick()?;
                if let Syntax::Ident { val, .. } = name
                    && !matches!(self.resolve_global_source_candidates(val)?, Ok(None))
                {
                    return Ok(true);
                }
            }
            return Ok(false);
        }
        // Constructor applications, relative constructors, records, tuples,
        // named patterns and literals use the same checked match compiler as
        // written matches. Unknown forms are refused there, never discarded.
        Ok(true)
    }

    pub(super) fn fun_patterns(&mut self, syntax: &Syntax) -> Result<bool, NatDefinitionElabError> {
        let Syntax::Node { kind, args, .. } = syntax else {
            return Ok(false);
        };
        if kind != &parser_kind(&["Term", "fun"]) {
            return Ok(false);
        }
        let Some(Syntax::Node {
            kind, args: basic, ..
        }) = args.get(1)
        else {
            return Ok(false);
        };
        if kind != &parser_kind(&["Term", "basicFun"]) {
            return Ok(false);
        }
        let Some(Syntax::Node { args: binders, .. }) = basic.first() else {
            return Ok(false);
        };
        for binder in binders {
            if self.fun_pattern_binder(binder)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// `expandFunBinders` in the pin's `Lean/Elab/Binders.lean` retains ordinary
    /// binders and replaces each pattern by a fresh explicit parameter. Its
    /// matches surround the body, after *all* lambda parameters are in scope.
    /// In particular a pattern variable must not scope over a later parameter
    /// annotation, and implicit/instance parameters must not become explicit
    /// columns in a pattern function. Source annotations are never discarded.
    pub(super) fn expand_fun_patterns(
        &mut self,
        mut syntax: Syntax,
        original: &Syntax,
        pattern: bool,
    ) -> Result<Syntax, NatDefinitionElabError> {
        let original_binders = match original {
            Syntax::Node { kind, args, .. }
                if kind == &parser_kind(&["Term", "fun"]) && args.len() == 2 =>
            {
                match &args[1] {
                    Syntax::Node {
                        kind, args: basic, ..
                    } if kind == &parser_kind(&["Term", "basicFun"]) && basic.len() == 4 => {
                        match &basic[0] {
                            Syntax::Node { args, .. } => Some(args.as_slice()),
                            _ => None,
                        }
                    }
                    _ => None,
                }
            }
            _ => None,
        };
        if pattern {
            return Ok(syntax);
        }
        let check_source = if original_binders.is_some() {
            original
        } else {
            &syntax
        };
        if !self.fun_patterns(check_source)? {
            return Ok(syntax);
        }
        let Syntax::Node { args, .. } = &mut syntax else {
            unreachable!("checked lambda");
        };
        if args.len() != 2 {
            return Err(invalid());
        }
        let basic = match &mut args[1] {
            Syntax::Node { args, .. } if args.len() == 4 => args,
            _ => return Err(invalid()),
        };
        // `fun x y : T => body` annotates every simple binder, not the
        // result. The pin does not apply that rule to pattern/group binders.
        // Leave it to the ordinary telescope's existing refusal, never erase T.
        if !expect_null_args(&basic[1], "lambda binder annotation")?.is_empty() {
            return Ok(syntax);
        }
        let Syntax::Node { args: binders, .. } = &mut basic[0] else {
            return Err(invalid());
        };
        let mut cases = Vec::new();
        for (index, binder) in binders.iter_mut().enumerate() {
            self.tick()?;
            let probe = original_binders
                .and_then(|orig| orig.get(index))
                .unwrap_or(&*binder);
            if self.fun_pattern_binder(probe)? {
                let major = self.matrix_name()?;
                let case = std::mem::replace(binder, identifier(major.clone()));
                cases.push((major, case));
            }
        }
        let mut body = std::mem::replace(&mut basic[3], null(vec![]));
        // Nested matches follow binder order. Separate patterns therefore have
        // separate scopes, just as at the pin; a later pattern may shadow a
        // variable from an earlier one, but duplicates inside one still refuse.
        for (major, case) in cases.into_iter().rev() {
            self.tick()?;
            let matched = Syntax::node(
                parser_kind(&["Term", "match"]),
                vec![
                    atom("match"),
                    null(vec![]),
                    null(vec![]),
                    null(vec![Syntax::node(
                        parser_kind(&["Term", "matchDiscr"]),
                        vec![null(vec![]), identifier(major)],
                    )]),
                    atom("with"),
                    Syntax::node(
                        parser_kind(&["Term", "matchAlts"]),
                        vec![null(vec![Syntax::node(
                            parser_kind(&["Term", "matchAlt"]),
                            vec![atom("|"), null(vec![null(vec![case])]), atom("=>"), body],
                        )])],
                    ),
                ],
            );
            // The inside-out walk has already visited the lambda's children.
            // Lower just this generated match, retaining its coverage scope,
            // rather than recursively walking the growing body again.
            body = self.lower_do_pattern_match(matched)?;
        }
        basic[3] = body;
        Ok(syntax)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn context() -> Context {
        Context::new(
            &Environment::new(),
            Budget::for_stack_bytes(2 * 1024 * 1024),
        )
    }

    fn input() -> Syntax {
        let case = Syntax::node(
            parser_kind(&["Term", "anonymousCtor"]),
            vec![
                atom("⟨"),
                null(vec![identifier(Name::from_components(["x"]))]),
                atom("⟩"),
            ],
        );
        Syntax::node(
            parser_kind(&["Term", "fun"]),
            vec![
                atom("fun"),
                Syntax::node(
                    parser_kind(&["Term", "basicFun"]),
                    vec![
                        null(vec![case]),
                        null(vec![]),
                        atom("=>"),
                        identifier(Name::from_components(["x"])),
                    ],
                ),
            ],
        )
    }

    #[test]
    fn expansion_work_stops_are_typed_and_fresh_requests_recover() {
        for heartbeats in [1, 2, 3, 8] {
            let mut cx = context();
            cx.txn.budget.max_heartbeats = heartbeats;
            let sample = input();
            assert!(matches!(
                cx.expand_fun_patterns(sample.clone(), &sample, false),
                Err(NatDefinitionElabError::Inference(
                    SourceInferenceError::ResourceLimit
                ))
            ));
        }
        let mut unlimited = context();
        unlimited.txn.budget.max_heartbeats = 0;
        let sample = input();
        assert!(
            unlimited
                .expand_fun_patterns(sample.clone(), &sample, false)
                .is_ok()
        );
        assert_eq!(
            context()
                .expand_fun_patterns(sample.clone(), &sample, false)
                .unwrap(),
            context()
                .expand_fun_patterns(sample.clone(), &sample, false)
                .unwrap()
        );
    }

    #[test]
    fn shared_type_annotations_and_pattern_context_are_not_erased() {
        let mut annotated = input();
        let Syntax::Node { args, .. } = &mut annotated else {
            unreachable!()
        };
        let Syntax::Node { args: basic, .. } = &mut args[1] else {
            unreachable!()
        };
        basic[1] = null(vec![Syntax::node(
            parser_kind(&["Term", "typeSpec"]),
            vec![atom(":"), identifier(Name::from_components(["Nat"]))],
        )]);
        assert_eq!(
            context()
                .expand_fun_patterns(annotated.clone(), &annotated, false)
                .unwrap(),
            annotated
        );
        let sample = input();
        assert_eq!(
            context()
                .expand_fun_patterns(sample.clone(), &sample, true)
                .unwrap(),
            sample
        );
    }
}
