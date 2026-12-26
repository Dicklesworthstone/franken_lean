//! Immutable single-collection iteration through the ordinary ForIn dictionary.
//!
//! The pattern-planning walk calls this inside out: nested doFor elements
//! without nonlocal returns have become doExpr elements. Return-carrying loops
//! are retained for the enclosing do worklist; a genuine nested do owns its return
//! scope. No recursive expansion, collection-specific primitive or runtime loop
//! is introduced. Instance search and final declaration admission remain unchanged.
use super::*;

fn root(components: &[&str]) -> Syntax {
    ident(Name::from_components(
        std::iter::once("_root_").chain(components.iter().copied()),
    ))
}
fn application(function: Syntax, arguments: Vec<Syntax>) -> Syntax {
    Syntax::node(
        parser_kind(&["Term", "app"]),
        vec![function, null(arguments)],
    )
}

// A private named-argument marker reaches the ordinary application worklist.
// It carries no guessed source expression and cannot be spelled by the parser.
fn monad_argument() -> Syntax {
    Syntax::node(
        parser_kind(&["Term", "namedArgument"]),
        vec![
            atom("("),
            ident(Name::from_components(["m"])),
            atom(":="),
            Syntax::node(parser_kind(&["Term", "nativeDoForMonad"]), vec![]),
            atom(")"),
        ],
    )
}

fn term(kind: &str, args: Vec<Syntax>) -> Syntax {
    Syntax::node(parser_kind(&["Term", kind]), args)
}

fn is(syntax: &Syntax, kind: &str) -> bool {
    (syntax.kind()).is_some_and(|found| crate::is_parser_kind(found, &["Term", kind]))
}

/// Whether `syntax` is a `for` that the pin's macro still rewrites: one over several collections, or
/// one that binds a pattern (`expandDoFor`, vendored `Lean/Elab/BuiltinDo/For.lean:24-86`).
pub(in crate::source) fn is_compound_loop(syntax: &Syntax) -> bool {
    let Syntax::Node { args, .. } = syntax else {
        return false;
    };
    let Some(Syntax::Node {
        args: declarations, ..
    }) = args.get(1)
    else {
        return false;
    };
    (is(syntax, "doFor") || is(syntax, "termFor"))
        && (declarations.len() > 1
            || matches!(declarations.first(), Some(Syntax::Node { args, .. })
                if args.get(1).is_some_and(|binder| !is_plain_binder(binder))))
}

/// A binder that `split_for_loop` reads: a name, `_`, or a name with its type.
fn is_plain_binder(binder: &Syntax) -> bool {
    let name = ascribed_binder(binder.clone()).0;
    matches!(name, Syntax::Ident { .. }) || is(&name, "hole")
}

/// The statements a compound `for` becomes, until `splice` puts them in their sequence.
const STATEMENTS: &str = "nativeDoStatements";

/// `for p in xs, q in ys do s` as the pin's macro writes it:
///
/// ```text
/// let mut t := @Std.toStream _ _ _ ys
/// for x in xs do
///   match @Std.Stream.next? _ _ _ t with
///   | none => break
///   | some (q, t') => t := t'; do match x with | p => s
/// ```
///
/// A name or `_` in the place of `p` binds the element itself, with no `match`.
pub(super) fn expand_compound(
    context: &mut Context,
    syntax: Syntax,
) -> Result<Syntax, NatDefinitionElabError> {
    let block = is(&syntax, "termFor");
    let mut parts = node(syntax, if block { "termFor" } else { "doFor" }, 6)?;
    let mut body = parts.pop().expect("loop body");
    let mut declarations = Vec::new();
    for (index, declaration) in children(std::mem::replace(&mut parts[1], Syntax::Missing))?
        .into_iter()
        .enumerate()
    {
        context.tick()?;
        if index % 2 == 0 {
            declarations.push(node(declaration, "doForDecl", 4)?);
        } else {
            expect_atom(&declaration, ",", "loop declaration separator")?;
        }
    }
    let matching = |subject: Syntax, rows: Vec<(Syntax, Syntax)>| {
        let rows = rows
            .into_iter()
            .map(|(pattern, sequence)| {
                let patterns = null(vec![null(vec![pattern])]);
                term("matchAlt", vec![atom("|"), patterns, atom("=>"), sequence])
            })
            .collect();
        term(
            "doMatch",
            vec![
                atom("match"),
                null(vec![]),
                null(vec![]),
                null(vec![]),
                null(vec![term("matchDiscr", vec![null(vec![]), subject])]),
                atom("with"),
                term("matchAlts", vec![null(rows)]),
            ],
        )
    };
    let sequence = |elements: Vec<Syntax>| {
        let items = elements
            .into_iter()
            .map(|element| term("doSeqItem", vec![element, null(vec![])]))
            .collect();
        term("doSeqIndent", vec![null(items)])
    };
    // `@f _ _ _ e`: explicit, as in the pin, so that no coercion is tried at the class's outputs.
    let explicit = |components: &[&str], argument: Syntax| {
        let hole = || term("hole", vec![atom("_")]);
        application(
            term("explicit", vec![atom("@"), root(components)]),
            vec![hole(), hole(), hole(), argument],
        )
    };
    let mut rest = declarations.into_iter();
    let mut first = rest.next().ok_or_else(invalid)?;
    if !is_plain_binder(&first[1]) {
        let element = context.do_control_name()?;
        let pattern = std::mem::replace(&mut first[1], element.clone());
        body = sequence(vec![matching(element, vec![(pattern, body)])]);
    }
    let mut statements = Vec::new();
    for mut declaration in rest {
        context.tick()?;
        // The pin: "The proof annotation here has not been implemented yet."
        expect_empty_null(&declaration[0], "membership proof of a later collection")?;
        expect_atom(&declaration[2], "in", "loop membership keyword")?;
        let collection = declaration.pop().expect("validated collection");
        let pattern = declaration.swap_remove(1);
        let stream = context.do_scoped_name("__s")?;
        let next = context.do_scoped_name("s'")?;
        statements.push(term(
            "doLet",
            vec![
                atom("let"),
                null(vec![atom("mut")]),
                term("letConfig", vec![null(vec![])]),
                term(
                    "letDecl",
                    vec![term(
                        "letIdDecl",
                        vec![
                            term("letId", vec![stream.clone()]),
                            null(vec![]),
                            null(vec![]),
                            atom(":="),
                            explicit(&["Std", "ToStream", "toStream"], collection),
                        ],
                    )],
                ),
            ],
        ));
        let advance = term(
            "doReassign",
            vec![term(
                "letIdDeclNoBinders",
                vec![
                    term("letId", vec![stream.clone()]),
                    null(vec![]),
                    null(vec![]),
                    atom(":="),
                    next.clone(),
                ],
            )],
        );
        let pair = application(root(&["Prod", "mk"]), vec![pattern, next]);
        body = sequence(vec![matching(
            explicit(&["Std", "Stream", "next?"], stream),
            vec![
                (
                    root(&["Option", "none"]),
                    sequence(vec![term("doBreak", vec![atom("break")])]),
                ),
                (
                    application(root(&["Option", "some"]), vec![pair]),
                    sequence(vec![advance, term("doNested", vec![atom("do"), body])]),
                ),
            ],
        )]);
    }
    parts[1] = null(vec![term("doForDecl", first)]);
    parts.push(body);
    statements.push(term("doFor", parts));
    Ok(if block {
        term("do", vec![atom("do"), sequence(statements)])
    } else {
        term(STATEMENTS, statements)
    })
}

/// `args` with every expanded `for` in place: its statements among a sequence's items, and a nested
/// `do` anywhere else.
pub(super) fn splice(args: Vec<Syntax>) -> Vec<Syntax> {
    let item = |element: Syntax| term("doSeqItem", vec![element, null(vec![])]);
    let mut spliced = Vec::with_capacity(args.len());
    for mut argument in args {
        let Syntax::Node { kind, args, .. } = &mut argument else {
            spliced.push(argument);
            continue;
        };
        let marker = parser_kind(&["Term", STATEMENTS]);
        if kind == &marker {
            let items = null(std::mem::take(args).into_iter().map(item).collect());
            let block = vec![atom("do"), term("doSeqIndent", vec![items])];
            spliced.push(term("doNested", block));
        } else if kind == &parser_kind(&["Term", "doSeqItem"])
            && let Some(Syntax::Node { kind, args, .. }) = args.first_mut()
            && kind == &marker
        {
            spliced.extend(std::mem::take(args).into_iter().map(item));
        } else {
            spliced.push(argument);
        }
    }
    spliced
}

pub(super) struct LoopHeader {
    name: Syntax,
    /// The element binder's type, `(x : T)`, as the callback lambda's annotation; empty when the
    /// binder is a bare name.
    annotation: Syntax,
    witness: Option<Syntax>,
    collection: Syntax,
    pub(super) repeat_fallback: Option<Syntax>,
}

impl Context {
    /// Preserve the expected monad before alias reduction (notably Id/State)
    /// can erase its application head. Return a typed named argument so the
    /// ordinary application worklist checks and supplies it; this does not infer
    /// injectivity of a higher-kinded metavariable application.
    pub(in crate::source) fn do_for_monad_argument(
        &mut self,
        function: &Typed,
        name: &Name,
        syntax: &Syntax,
        expected: Option<&Expr>,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        if syntax.kind() == Some(&parser_kind(&["Term", "nativeDoContinuationType"])) {
            return self
                .do_exception_type_argument(function, name, syntax)
                .map(Some);
        }
        if syntax.kind() == Some(&parser_kind(&["Term", "nativeDoLoopResultType"]))
            || syntax.kind() == Some(&parser_kind(&["Term", "nativeDoStateLoopResultType"]))
        {
            return self
                .do_loop_result_argument(function, name, syntax)
                .map(Some);
        }
        let marker = parser_kind(&["Term", "nativeDoForMonad"]);
        if syntax.kind() != Some(&marker) {
            return Ok(None);
        }
        expect_node(syntax, &marker, 0, "internal loop monad hint")?;
        if name != &Name::from_components(["m"])
            || !matches!(function.value.node(), ExprNode::Const { name, .. }
                if name == &Name::from_components(["ForIn", "forIn"])
                    || name == &Name::from_components(["ForIn'", "forIn'"]))
        {
            return Err(invalid());
        }
        let type_ = self.whnf(&function.type_)?;
        let ExprNode::ForallE {
            binder_name,
            binder_type,
            ..
        } = type_.node()
        else {
            return Err(failure(SourceInferenceError::ExpectedFunction));
        };
        if binder_name != name {
            return Err(invalid());
        }
        let monad = match expected {
            Some(type_) => self.do_monad(type_)?,
            None => None,
        };
        let (value, type_) = match monad {
            Some(monad) => {
                let actual = self
                    .known_type(&monad)?
                    .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
                (monad, actual)
            }
            None => (self.hole(binder_type.clone())?, binder_type.clone()),
        };
        Ok(Some(Typed { value, type_ }))
    }

    pub(super) fn split_for_loop(
        &mut self,
        syntax: Syntax,
    ) -> Result<(LoopHeader, Syntax), NatDefinitionElabError> {
        let mut parts = node(syntax, "doFor", 6)?;
        let sequence = parts.pop().expect("validated loop sequence");
        expect_atom(&parts[0], "for", "loop keyword")?;
        expect_empty_null(&parts[2], "unsupported loop invariant")?;
        expect_empty_null(&parts[3], "unsupported loop decreasing")?;
        expect_atom(&parts[4], "do", "loop body keyword")?;
        let mut declarations = children(parts.remove(1))?;
        if declarations.len() != 1 {
            return Err(invalid());
        }
        let mut declaration = node(
            declarations.pop().expect("single loop declaration"),
            "doForDecl",
            4,
        )?;
        let witness = match expect_null_args(&declaration[0], "optional membership witness")? {
            [] => None,
            [name, colon]
                if matches!(name, Syntax::Ident { val, .. }
                    if { let plain = val.erase_macro_scopes();
                        !plain.is_anonymous() && plain.parent().is_anonymous() }) =>
            {
                expect_atom(colon, ":", "membership witness separator")?;
                Some(name.clone())
            }
            _ => return Err(invalid()),
        };
        expect_atom(&declaration[2], "in", "loop membership keyword")?;
        let (collection, repeat_fallback) =
            repeat::split_collection(declaration.pop().expect("validated collection"))?;
        let name = declaration.remove(1);
        // `for (x : T) in xs`: the binder with the element type it fixes. The pin reads a loop
        // binder as a term pattern (`doFor`), and an ascription pattern matches its variable.
        let (name, annotation) = ascribed_binder(name);
        let name = if name.kind() == Some(&parser_kind(&["Term", "hole"])) {
            let parts = node(name, "hole", 1)?;
            expect_atom(&parts[0], "_", "ignored loop element")?;
            // A wildcard is a binder, not a metavariable to solve. Give it an
            // unspellable identity so it cannot shadow any surrounding local.
            self.do_control_name()?
        } else {
            if !matches!(&name, Syntax::Ident { val, .. }
                if { let plain = val.erase_macro_scopes();
                    !plain.is_anonymous() && plain.parent().is_anonymous() })
            {
                return Err(invalid());
            }
            name
        };
        Ok((
            LoopHeader {
                name,
                annotation,
                witness,
                collection,
                repeat_fallback,
            },
            sequence,
        ))
    }

    pub(super) fn expand_for_loop(
        &mut self,
        syntax: Syntax,
    ) -> Result<Syntax, NatDefinitionElabError> {
        let (mut header, sequence) = self.split_for_loop(syntax)?;
        let fallback = header.repeat_fallback.take();
        let accumulator = self.do_control_name()?;
        let yield_step = application(root(&["ForInStep", "yield"]), vec![accumulator.clone()]);
        // Only return-free loops use this lightweight PUnit accumulator.
        // Nonlocal returns use the enclosing do's result-carrying worklist.
        let body = self.expand_do_sequence(sequence, Some(call(false, vec![yield_step])))?;
        let action = self.finish_for_loop(header, accumulator, root(&["PUnit", "unit"]), body)?;
        let action = match fallback {
            Some(fallback) => Syntax::node(
                parser_kind(&["Term", "nativeDoRepeatResult"]),
                vec![
                    action,
                    lambda(self.do_control_name()?, unit_annotation(), fallback)?,
                ],
            ),
            None => action,
        };
        Ok(Syntax::node(parser_kind(&["Term", "doExpr"]), vec![action]))
    }

    pub(super) fn finish_for_loop(
        &mut self,
        header: LoopHeader,
        accumulator: Syntax,
        initial: Syntax,
        body: Syntax,
    ) -> Result<Syntax, NatDefinitionElabError> {
        let LoopHeader {
            name,
            annotation,
            witness,
            collection,
            repeat_fallback: _,
        } = header;
        let callback = lambda(accumulator, null(vec![]), body)?;
        let (operation, callback) = if let Some(witness) = witness {
            // The admitted operation supplies the dependent proof domain. Do
            // not guess a Membership instance, duplicate the collection, or
            // manufacture evidence. Ordinary lambda checking opens a, h, b.
            (
                ["ForIn'", "forIn'"],
                lambda(witness, null(vec![]), callback)?,
            )
        } else {
            (["ForIn", "forIn"], callback)
        };
        let callback = lambda(name, annotation, callback)?;
        // The pin's elabForIn/elabForIn' checks the collection without a
        // callback-derived expected type and selects the iteration dictionary
        // before elaborating that callback (Lean/Elab/Extra.lean).
        let collection = Syntax::node(
            parser_kind(&["Term", "nativeDoForCollection"]),
            vec![collection],
        );
        let action = application(
            root(&operation),
            vec![monad_argument(), collection, initial, callback],
        );
        Ok(action)
    }
}

/// A loop binder `(x : T)`: `x` with the lambda annotation `: T`. Any other binder is returned as
/// it is, with no annotation.
fn ascribed_binder(binder: Syntax) -> (Syntax, Syntax) {
    if binder.kind() == Some(&parser_kind(&["Term", "typeAscription"]))
        && let Syntax::Node { args, .. } = &binder
        && let [
            _,
            value @ Syntax::Ident { .. },
            colon,
            Syntax::Node { args: types, .. },
            _,
        ] = args.as_slice()
        && matches!(colon, Syntax::Atom { val, .. } if val == ":")
        && let [type_] = types.as_slice()
    {
        let specification = Syntax::node(
            parser_kind(&["Term", "typeSpec"]),
            vec![atom(":"), type_.clone()],
        );
        return (value.clone(), null(vec![specification]));
    }
    (binder, null(vec![]))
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
    fn term(kind: &str, args: Vec<Syntax>) -> Syntax {
        Syntax::node(parser_kind(&["Term", kind]), args)
    }
    fn named(s: &str) -> Syntax {
        ident(Name::from_components([s]))
    }
    fn sequence(elements: Vec<Syntax>, bracketed: bool) -> Syntax {
        let items = null(
            elements
                .into_iter()
                .map(|element| term("doSeqItem", vec![element, null(vec![])]))
                .collect(),
        );
        if bracketed {
            term("doSeqBracketed", vec![atom("{"), items, atom("}")])
        } else {
            term("doSeqIndent", vec![items])
        }
    }
    fn loop_element(body: Syntax) -> Syntax {
        term(
            "doFor",
            vec![
                atom("for"),
                null(vec![term(
                    "doForDecl",
                    vec![null(vec![]), named("x"), atom("in"), named("collection")],
                )]),
                null(vec![]),
                null(vec![]),
                atom("do"),
                body,
            ],
        )
    }
    fn count_name(syntax: &Syntax, name: &Name) -> usize {
        let mut count = 0;
        let mut pending = vec![syntax];
        while let Some(syntax) = pending.pop() {
            match syntax {
                Syntax::Ident { val, .. } if val == name => count += 1,
                Syntax::Node { args, .. } => pending.extend(args),
                _ => {}
            }
        }
        count
    }
    fn expanded(sequence: Syntax) -> Result<Syntax, NatDefinitionElabError> {
        let syntax = term("do", vec![atom("do"), sequence]);
        // A whole block keeps its `nativeDoBlock` marker (`expand_do_node`); these tests read
        // the expansion inside it.
        match &context().lower_pattern_matrices(&syntax)?.into_owned() {
            Syntax::Node { kind, args, .. }
                if *kind == parser_kind(&["Term", "nativeDoBlock"]) && args.len() == 1 =>
            {
                Ok(args[0].clone())
            }
            other => panic!("a do block keeps its marker: {other:?}"),
        }
    }

    /// `for d₁, d₂, … do continue`, each declaration a witness, a binder and a collection's name.
    fn loop_over(declarations: &[(Option<&str>, Syntax, &str)]) -> Syntax {
        let mut rows = Vec::new();
        for (witness, binder, collection) in declarations {
            if !rows.is_empty() {
                rows.push(atom(","));
            }
            let witness = witness.map_or(vec![], |name| vec![named(name), atom(":")]);
            rows.push(term(
                "doForDecl",
                vec![null(witness), binder.clone(), atom("in"), named(collection)],
            ));
        }
        let body = sequence(vec![term("doContinue", vec![atom("continue")])], false);
        term(
            "doFor",
            vec![
                atom("for"),
                null(rows),
                null(vec![]),
                null(vec![]),
                atom("do"),
                body,
            ],
        )
    }
    fn count_kind(syntax: &Syntax, kind: &str) -> usize {
        let mut count = 0;
        let mut pending = vec![syntax];
        while let Some(syntax) = pending.pop() {
            count += usize::from(is(syntax, kind));
            if let Syntax::Node { args, .. } = syntax {
                pending.extend(args);
            }
        }
        count
    }

    #[test]
    fn each_later_collection_is_a_stream_declared_before_the_loop_over_the_first() {
        for later in 0..3 {
            let mut declarations = vec![(Some("h"), named("x"), "xs")];
            declarations.extend((0..later).map(|_| (None, named("y"), "ys")));
            let input = loop_over(&declarations);
            assert_eq!(is_compound_loop(&input), later > 0);
            let block = term("do", vec![atom("do"), sequence(vec![input], false)]);
            let output = context().expand_loop_macros(&block).unwrap();
            let Syntax::Node { args, .. } = &output else {
                panic!("a block")
            };
            // The streams share the block with the loop: no `do` of its own around them.
            let Syntax::Node { args, .. } = &args[1] else {
                panic!("a sequence")
            };
            let items = expect_null_args(&args[0], "items").unwrap();
            assert_eq!(items.len(), later + 1);
            assert_eq!(count_kind(&output, "doFor"), 1);
            assert_eq!(count_kind(&output, "doLet"), later);
            assert_eq!(count_kind(&output, "doReassign"), later);
            assert_eq!(count_kind(&output, "doBreak"), later);
            assert_eq!(count_name(&output, &Name::from_components(["ys"])), later);
            assert_eq!(count_name(&output, &Name::from_components(["h"])), 1);
        }
    }

    #[test]
    fn a_pattern_is_matched_in_the_body_and_a_later_witness_is_refused() {
        let pattern = || {
            term(
                "anonymousCtor",
                vec![atom("⟨"), null(vec![named("a")]), atom("⟩")],
            )
        };
        let output = context()
            .expand_loop_macros(&loop_over(&[(None, pattern(), "xs")]))
            .unwrap();
        assert!(is(&output, "doNested"), "{output:?}");
        assert_eq!(count_kind(&output, "doMatch"), 1);
        assert_eq!(count_kind(&output, "doLet"), 0);
        // The pin: "The proof annotation here has not been implemented yet."
        let witness = loop_over(&[(None, named("x"), "xs"), (Some("h"), named("y"), "ys")]);
        assert!(context().expand_loop_macros(&witness).is_err());
        let mut limited = context();
        limited.txn.budget.max_heartbeats = 1;
        assert!(limited.expand_loop_macros(&witness).is_err());
    }

    #[test]
    fn monad_hint_is_restricted_to_the_canonical_operation_and_parameter() {
        let mut context = context();
        let marker = term("nativeDoForMonad", vec![]);
        for (function_name, argument_name) in [
            (
                Name::from_components(["unrelated"]),
                Name::from_components(["m"]),
            ),
            (
                Name::from_components(["ForIn", "forIn"]),
                Name::from_components(["wrong"]),
            ),
        ] {
            let function = Typed {
                value: Expr::const_(function_name, vec![]),
                type_: Expr::sort(Level::one()),
            };
            assert!(
                context
                    .do_for_monad_argument(&function, &argument_name, &marker, None)
                    .is_err()
            );
        }
    }

    #[test]
    fn ordinary_named_arguments_keep_their_original_inference_path() {
        let mut context = context();
        let function = Typed {
            value: Expr::const_(Name::from_components(["ForIn", "forIn"]), vec![]),
            type_: Expr::sort(Level::one()),
        };
        assert!(
            context
                .do_for_monad_argument(
                    &function,
                    &Name::from_components(["m"]),
                    &term("hole", vec![atom("_")]),
                    None,
                )
                .unwrap()
                .is_none()
        );
        assert_eq!(context.next, 0);
    }

    #[test]
    fn loop_keeps_collection_once_and_body_inside_a_hygienic_callback() {
        for bracketed in [false, true] {
            let body = sequence(vec![term("doExpr", vec![named("action")])], bracketed);
            let actual = context().expand_for_loop(loop_element(body)).unwrap();
            let accumulator = ident(Name::num(Name::anonymous(), 0));
            let ignored = ident(Name::num(Name::anonymous(), 1));
            let yielded = call(
                false,
                vec![application(
                    root(&["ForInStep", "yield"]),
                    vec![accumulator.clone()],
                )],
            );
            let body = call(
                true,
                vec![
                    named("action"),
                    lambda(ignored, unit_annotation(), yielded).unwrap(),
                ],
            );
            let expected = term(
                "doExpr",
                vec![application(
                    root(&["ForIn", "forIn"]),
                    vec![
                        monad_argument(),
                        term("nativeDoForCollection", vec![named("collection")]),
                        root(&["PUnit", "unit"]),
                        lambda(
                            named("x"),
                            null(vec![]),
                            lambda(accumulator, null(vec![]), body).unwrap(),
                        )
                        .unwrap(),
                    ],
                )],
            );
            assert_eq!(actual, expected);
            for name in ["collection", "action"] {
                assert_eq!(count_name(&actual, &Name::from_components([name])), 1);
            }
        }
    }

    #[test]
    fn nested_loops_and_outer_continuations_use_the_existing_heap_walk() {
        let inner = loop_element(sequence(vec![term("doExpr", vec![named("action")])], false));
        let outer = loop_element(sequence(vec![inner], true));
        let result = expanded(sequence(
            vec![
                outer,
                term("doReturn", vec![atom("return"), null(vec![named("x")])]),
            ],
            false,
        ))
        .unwrap();
        let Syntax::Node { kind, args, .. } = &result else {
            panic!("a nonterminal loop must bind its result");
        };
        assert_eq!(kind, &parser_kind(&["Term", "nativeDoBind"]));
        assert_eq!(
            count_name(
                &args[0],
                &Name::from_components(["_root_", "ForIn", "forIn"])
            ),
            2
        );
        // The continuation contains neither iteration nor a loop's x binder.
        // Its reference resolves in the outer source context, never the callback.
        assert_eq!(count_name(&args[1], &Name::from_components(["x"])), 1);
        assert_eq!(
            count_name(&args[1], &Name::from_components(["collection"])),
            0
        );
        assert_eq!(count_name(&result, &Name::num(Name::anonymous(), 0)), 2);
        assert_eq!(count_name(&result, &Name::num(Name::anonymous(), 2)), 2);
    }

    #[test]
    fn loop_returns_are_nonlocal_but_nested_do_returns_have_their_own_scope() {
        let returning = term("doReturn", vec![atom("return"), null(vec![named("value")])]);
        let direct = loop_element(sequence(vec![returning.clone()], false));
        assert!(expanded(sequence(vec![direct.clone()], false)).is_ok());
        let nested_loop = loop_element(sequence(vec![direct], true));
        assert!(expanded(sequence(vec![nested_loop], true)).is_ok());
        let nested_do = term("do", vec![atom("do"), sequence(vec![returning], true)]);
        let valid = loop_element(sequence(vec![term("doExpr", vec![nested_do])], false));
        assert!(expanded(sequence(vec![valid], false)).is_ok());
    }

    #[test]
    fn malformed_loops_and_pattern_loops_fail_closed() {
        let good = loop_element(sequence(vec![term("doExpr", vec![named("action")])], false));
        assert!(context().expand_do_node(good.clone(), true).is_err());
        for slot in 0..4 {
            let mut bad = good.clone();
            let Syntax::Node { args, .. } = &mut bad else {
                unreachable!()
            };
            args[slot] = Syntax::Missing;
            assert!(context().expand_for_loop(bad).is_err());
        }
        // Collection typing belongs to elaboration, not syntax expansion.
        for slot in 0..3 {
            let mut bad = good.clone();
            let Syntax::Node { args, .. } = &mut bad else {
                unreachable!()
            };
            let Syntax::Node { args, .. } = &mut args[1] else {
                unreachable!()
            };
            let Syntax::Node { args, .. } = &mut args[0] else {
                unreachable!()
            };
            args[slot] = named("not_the_required_syntax");
            if slot == 1 {
                args[slot] = atom("(");
            }
            assert!(context().expand_for_loop(bad).is_err());
        }
        let empty = loop_element(sequence(vec![], false));
        assert!(context().expand_for_loop(empty).is_err());
    }

    #[test]
    fn loop_expansion_obeys_the_request_budget_and_a_fresh_request_recovers() {
        let input = term(
            "do",
            vec![
                atom("do"),
                sequence(
                    vec![loop_element(sequence(
                        vec![term("doExpr", vec![named("action")])],
                        false,
                    ))],
                    false,
                ),
            ],
        );
        let mut exhausted = context();
        exhausted.txn.budget.max_heartbeats = 1;
        assert!(matches!(
            exhausted.lower_pattern_matrices(&input),
            Err(NatDefinitionElabError::Inference(
                SourceInferenceError::ResourceLimit
            ))
        ));
        assert!(context().lower_pattern_matrices(&input).is_ok());
    }
}

#[cfg(test)]
mod membership_tests;
