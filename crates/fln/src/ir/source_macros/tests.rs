use super::*;
use crate::imported_ir::{IrExecutionLimits, VerifiedPartition};
use crate::imported_macros::{self, MacroContext, MacroLimits, MacroResult, MacroState};
use fln_core::outcome::Outcome;
use fln_parse::extensions::NotationRule;
use fln_syntax::source::{BytePos, ByteSpan, SourceInfo, SourceText};
use std::collections::BTreeSet;
use std::sync::Arc;

fn span(start: usize, end: usize) -> ByteSpan {
    ByteSpan::new(BytePos(start), BytePos(end)).unwrap()
}

fn capture() -> Name {
    fln_syntax::hygiene::add_macro_scope(&name("Lean.Elab.Command.elabMacro"), &name("x"), 1)
        .unwrap()
}

fn variable() -> Syntax {
    Syntax::Ident {
        info: SourceInfo::None,
        raw_val: RawIdentifier::default(),
        val: capture(),
        preresolved: Vec::new(),
    }
}

fn definition(rhs: Syntax) -> SourceMacroDefinition {
    SourceMacroDefinition {
        module: name("SourceMacros"),
        key_module: name("SourceMacros"),
        declaration: name("SourceMacros.twiceMacro"),
        key: name("SourceMacros.twice"),
        scope: None,
        uses_scalar_coercions: false,
        uses_raw_coercions: false,
        rule: Arc::new(NotationRule {
            variables: vec![(vec![1], capture())],
            rhs,
            throws_unsupported: false,
            prechecked: false,
            pattern: None,
            source: Some(Arc::from("quoted β backing".as_bytes())),
            starts_registration: true,
            fallbacks: Vec::new(),
        }),
    }
}

fn guarded_definition() -> SourceMacroDefinition {
    patterned_definition(
        "syntax (name := choose) \"choose! \" term \" : \" term : term",
        "macro_rules | `(choose! $x:num : $y:ident) => `(11) | `(choose! $x:ident : $y:num) => `(22) | `(choose! $x : $y) => `($y)",
    )
}

fn patterned_definition(parser: &str, registration: &str) -> SourceMacroDefinition {
    use fln_parse::extensions::{FileGrammar, with_grammar};
    let mut grammar = FileGrammar::new(false, &[], Some(name("SourceMacros")))
        .unwrap()
        .own_syntax_only();
    for text in [parser, registration] {
        let command = with_grammar(&grammar.grammar(), || {
            fln_parse::parse_source_command(text.as_bytes())
        })
        .unwrap();
        grammar
            .declare_with_macro_builtins(command.syntax(), &|symbol| {
                use fln_parse::extensions::MacroBuiltin;
                if *symbol == name("Lean.Syntax.isMissing") {
                    Some(MacroBuiltin::SyntaxIsMissing)
                } else {
                    (*symbol == name("Lean.withRef")).then_some(MacroBuiltin::WithRef)
                }
            })
            .unwrap();
    }
    let (key, rule) = grammar.rules().next().unwrap();
    let mut rule = rule.clone();
    let source: Arc<[u8]> = Arc::from(registration.as_bytes());
    rule.source = Some(Arc::clone(&source));
    for case in &mut rule.fallbacks {
        case.source = Some(Arc::clone(&source));
    }
    SourceMacroDefinition {
        module: name("SourceMacros"),
        key_module: name("SourceMacros"),
        declaration: name("SourceMacros.chooseMacro"),
        key: key.clone(),
        scope: None,
        uses_scalar_coercions: false,
        uses_raw_coercions: true,
        rule: Arc::new(rule),
    }
}

fn invocation() -> (Syntax, SourceText, MacroContext, MacroState) {
    let source = SourceText::from_utf8(b"twice! x").unwrap();
    let input = Syntax::Node {
        info: SourceInfo::Synthetic {
            pos: BytePos(0),
            end_pos: BytePos(8),
            canonical: true,
        },
        kind: name("SourceMacros.twice"),
        args: vec![
            Syntax::atom(
                SourceInfo::Synthetic {
                    pos: BytePos(0),
                    end_pos: BytePos(6),
                    canonical: true,
                },
                "twice!",
            ),
            Syntax::Ident {
                info: SourceInfo::Original {
                    leading: span(6, 7),
                    pos: BytePos(7),
                    trailing: span(8, 8),
                    end_pos: BytePos(8),
                },
                raw_val: span(7, 8).into(),
                val: name("caller"),
                preresolved: vec![Preresolved::Decl {
                    name: name("Caller.x"),
                    fields: Vec::new(),
                }],
            },
        ],
    };
    let context = MacroContext {
        quotation_context: name("Consumer"),
        current_macro_scope: 41,
        current_recursion_depth: 2,
        max_recursion_depth: 128,
    };
    let state = MacroState {
        macro_scope: 103,
        trace_messages: vec![(name("trace.kept"), "β\0🙂".into())],
        expanded_macro_declarations: vec![name("Previous.macro")],
    };
    (input, source, context, state)
}

fn prepared(definition: &SourceMacroDefinition) -> imported_macros::CompiledMacro {
    let compiled = compile(definition, Limits::default()).unwrap();
    assert!(compiled.work > 0);
    assert!(compiled.bytes > 0);
    assert!(compiled.module.initializers.is_empty());
    imported_macros::compile(
        &[compiled.module],
        &definition.declaration,
        &VerifiedPartition::user_fixture(),
        &BTreeSet::from([definition.declaration.clone()]),
        IrExecutionLimits::default(),
    )
    .unwrap()
}

#[test]
fn missing_syntax_chooses_one_quotation_in_the_template_and_vm() {
    let definition = patterned_definition(
        r#"syntax (name := twice) "twice! " term : term"#,
        "macro_rules | `(twice! $x) => if x.raw.isMissing then `(0) else `($x)",
    );
    let compiled = prepared(&definition);
    // getArg supplies .missing for an absent child. A recovery node
    // containing .missing is still a node and must pass through intact.
    for (arity, replacement) in [
        (0, None),
        (1, None),
        (2, Some(Syntax::Missing)),
        (
            2,
            Some(Syntax::node(name("recovery"), vec![Syntax::Missing])),
        ),
        (2, None),
    ] {
        let (mut input, source, context, state) = invocation();
        let Syntax::Node { kind, args, .. } = &mut input else {
            unreachable!()
        };
        *kind = definition.key.clone();
        if let Some(value) = replacement {
            args[1] = value;
        }
        args.truncate(arity);
        let original = args.get(1).cloned().unwrap_or(Syntax::Missing);
        let template = definition
            .rule
            .expand_root(
                &input,
                &context.quotation_context,
                context.current_macro_scope,
                SourceInfo::Synthetic {
                    pos: BytePos(0),
                    end_pos: BytePos(8),
                    canonical: false,
                },
            )
            .unwrap()
            .unwrap();
        let report = compiled.execute(
            &input,
            &source,
            &context,
            &state,
            MacroLimits::default(),
            None,
        );
        let Outcome::Complete(Ok(MacroResult::Expanded {
            syntax,
            state: actual,
        })) = report.outcome
        else {
            panic!("{report:?}");
        };
        assert_eq!(actual, state);
        assert_eq!(syntax, template);
        if original == Syntax::Missing {
            assert_eq!(syntax.kind(), Some(&name("num")));
            assert!(matches!(&syntax, Syntax::Node { args, .. }
                if matches!(args.as_slice(), [Syntax::Atom { val, .. }] if val == "0")));
        } else {
            assert_eq!(syntax, original);
        }
        assert!(
            report
                .native_functions
                .iter()
                .any(|row| row == "mirror:Lean.Syntax.isMissing")
        );
    }
}

#[test]
fn quoted_tokens_keep_literal_spelling_and_use_the_captured_canonical_span() {
    let definition = patterned_definition(
        r#"syntax (name := twice) "twice! " term : term"#,
        "macro_rules | `(twice!%$tk $x) => `(fun _%$tk => $x)",
    );
    let compiled = prepared(&definition);
    let caller = SourceInfo::Synthetic {
        pos: BytePos(0),
        end_pos: BytePos(8),
        canonical: false,
    };
    for expected in [
        SourceInfo::Synthetic {
            pos: BytePos(0),
            end_pos: BytePos(6),
            canonical: true,
        },
        SourceInfo::Synthetic {
            pos: BytePos(0),
            end_pos: BytePos(6),
            canonical: false,
        },
        SourceInfo::None,
    ] {
        let (mut input, source, context, state) = invocation();
        let Syntax::Node { kind, args, .. } = &mut input else {
            unreachable!()
        };
        *kind = definition.key.clone();
        // The quotation matcher knows the enclosing syntax kind. This
        // capture is unconditional and supplies only the output location.
        args[0] = Syntax::atom(expected, "different");
        let template = definition
            .rule
            .expand_root(
                &input,
                &context.quotation_context,
                context.current_macro_scope,
                caller,
            )
            .unwrap()
            .unwrap();
        let report = compiled.execute(
            &input,
            &source,
            &context,
            &state,
            MacroLimits::default(),
            None,
        );
        let Outcome::Complete(Ok(MacroResult::Expanded {
            syntax,
            state: actual,
        })) = report.outcome
        else {
            panic!("{report:?}");
        };
        assert_eq!(actual, state);
        assert_eq!(syntax, template);
        assert_eq!(syntax.info(), caller);
        let mut pending = vec![&syntax];
        let mut holes = Vec::new();
        while let Some(node) = pending.pop() {
            match node {
                Syntax::Node { args, .. } => pending.extend(args),
                Syntax::Atom { info, val } if val == "_" => holes.push(*info),
                _ => {}
            }
        }
        assert_eq!(holes, [expected]);
    }
}

#[test]
fn token_reference_selects_the_span_without_a_typed_coercion() {
    let mut definition = patterned_definition(
        r#"syntax (name := twice) "twice! " term : term"#,
        "macro_rules | `(twice!%$tk $x) => Lean.withRef tk `(Nat.succ $x)",
    );
    // Isolate the reference operand's requirement from the raw result
    // conversion that an actual macro_rules registration also requests.
    definition.uses_raw_coercions = false;
    let compiled = prepared(&definition);
    let (mut input, source, context, state) = invocation();
    let Syntax::Node { kind, args, .. } = &mut input else {
        unreachable!()
    };
    *kind = definition.key.clone();
    let operand = args[1].clone();
    let caller = SourceInfo::Synthetic {
        pos: BytePos(0),
        end_pos: BytePos(8),
        canonical: false,
    };
    let template = definition
        .rule
        .expand_root(
            &input,
            &context.quotation_context,
            context.current_macro_scope,
            caller,
        )
        .unwrap()
        .unwrap();
    let report = compiled.execute(
        &input,
        &source,
        &context,
        &state,
        MacroLimits::default(),
        None,
    );
    let Outcome::Complete(Ok(MacroResult::Expanded {
        syntax,
        state: actual,
    })) = report.outcome
    else {
        panic!("{report:?}");
    };
    assert_eq!(actual, state);
    assert_eq!(syntax, template);
    assert_eq!(
        syntax.info(),
        SourceInfo::Synthetic {
            pos: BytePos(0),
            end_pos: BytePos(6),
            canonical: false,
        }
    );
    let Syntax::Node { args, .. } = &syntax else {
        panic!("expected an application")
    };
    assert!(matches!(&args[1], Syntax::Node { args, .. } if args == &[operand]));

    let mut typed = patterned_definition(
        r#"syntax (name := twice) "twice! " term : term"#,
        "macro_rules | `(twice! $x) => Lean.withRef x `(Nat.succ $x)",
    );
    typed.uses_raw_coercions = false;
    assert!(compile(&typed, Limits::default()).is_err());
}

#[test]
fn scoped_quotation_ir_matches_template_positions_and_restores_the_call_site() {
    let definition = patterned_definition(
        r#"syntax (name := twice) "twice! " term : term"#,
        "macro_rules | `(twice! $x) => do\n  let q ← Lean.withRef x `(Nat.succ $x)\n  `(Nat.succ $q)",
    );
    let compiled = prepared(&definition);
    let caller = SourceInfo::Synthetic {
        pos: BytePos(0),
        end_pos: BytePos(8),
        canonical: false,
    };
    let argument = SourceInfo::Synthetic {
        pos: BytePos(7),
        end_pos: BytePos(8),
        canonical: false,
    };
    for (positioned, expected) in [(true, argument), (false, caller)] {
        let (mut input, source, context, state) = invocation();
        let Syntax::Node { kind, args, .. } = &mut input else {
            unreachable!()
        };
        *kind = definition.key.clone();
        if !positioned {
            let Syntax::Ident { info, .. } = &mut args[1] else {
                unreachable!()
            };
            *info = SourceInfo::None;
        }
        let original = args[1].clone();
        let template = definition
            .rule
            .expand_root(
                &input,
                &context.quotation_context,
                context.current_macro_scope,
                caller,
            )
            .unwrap()
            .unwrap();
        let report = compiled.execute(
            &input,
            &source,
            &context,
            &state,
            MacroLimits::default(),
            None,
        );
        let Outcome::Complete(Ok(MacroResult::Expanded {
            syntax,
            state: actual,
        })) = report.outcome
        else {
            panic!("{report:?}");
        };
        assert_eq!(syntax, template);
        assert_eq!(actual, state);
        assert!(
            report
                .native_functions
                .iter()
                .any(|row| row == "mirror:Lean.replaceRef")
        );
        let app = |tree: &Syntax| {
            let Syntax::Node { args, .. } = tree else {
                panic!("expected application")
            };
            let Syntax::Node {
                args: arguments, ..
            } = &args[1]
            else {
                panic!("expected arguments")
            };
            (args[0].info(), arguments[0].clone())
        };
        assert_eq!(syntax.info(), caller);
        let (outer, nested) = app(&syntax);
        assert_eq!(outer, caller);
        assert_eq!(nested.info(), expected);
        let (inner, captured) = app(&nested);
        assert_eq!(inner, expected);
        assert_eq!(captured, original);
    }
}

#[test]
fn quoted_source_macro_ir_preserves_captures_hygiene_reference_and_complete_state() {
    let literal = Syntax::Ident {
        info: SourceInfo::None,
        raw_val: span(7, 9).into(),
        val: name("β"),
        preresolved: vec![
            Preresolved::Decl {
                name: name("Definition.β"),
                fields: vec!["field".into()],
            },
            Preresolved::Namespace {
                ns: name("Definition"),
            },
        ],
    };
    let definition = definition(Syntax::node(
        name("pair"),
        vec![
            literal,
            variable(),
            Syntax::atom(SourceInfo::None, "λ\0🙂"),
            variable(),
        ],
    ));
    let compiled = prepared(&definition);
    let (input, source, context, state) = invocation();
    let expected = definition
        .rule
        .expand_root(
            &input,
            &context.quotation_context,
            context.current_macro_scope,
            SourceInfo::Synthetic {
                pos: BytePos(0),
                end_pos: BytePos(8),
                canonical: false,
            },
        )
        .unwrap()
        .unwrap();
    let report = compiled.execute(
        &input,
        &source,
        &context,
        &state,
        MacroLimits::default(),
        None,
    );
    let Outcome::Complete(Ok(MacroResult::Expanded {
        syntax,
        state: actual_state,
    })) = report.outcome
    else {
        panic!("{report:?}")
    };
    assert_eq!(syntax, expected);
    assert_eq!(actual_state, state);
    assert!(
        report
            .native_functions
            .iter()
            .any(|row| row == "mirror:Lean.addMacroScope")
    );
    assert!(
        report
            .native_functions
            .iter()
            .any(|row| row == "mirror:Lean.SourceInfo.fromRef")
    );
    assert!(
        report
            .native_functions
            .iter()
            .any(|row| row == "extern:Array.push")
    );
    let Syntax::Node { args, .. } = &syntax else {
        panic!("quoted node")
    };
    let Syntax::Ident { raw_val, val, .. } = &args[0] else {
        panic!("quoted identifier")
    };
    assert_eq!(raw_val.owned_backing(), Some("quoted β backing"));
    assert_eq!(raw_val.text(&source), Some("β"));
    assert!(val.has_macro_scopes());
    let Syntax::Node { args: original, .. } = &input else {
        panic!("input node")
    };
    assert_eq!(args[1], original[1]);
    assert_eq!(args[3], original[1]);
}

#[test]
fn quoted_source_macro_ir_uses_kind_only_and_returns_missing_for_an_absent_capture() {
    let definition = definition(variable());
    let compiled = prepared(&definition);
    let (input, source, context, state) = invocation();
    let short = Syntax::node(definition.key.clone(), Vec::new());
    let report = compiled.execute(
        &short,
        &source,
        &context,
        &state,
        MacroLimits::default(),
        None,
    );
    assert!(
        matches!(&report.outcome,
        Outcome::Complete(Ok(MacroResult::Expanded { syntax: Syntax::Missing, state: actual })) if actual == &state),
        "{report:?}"
    );
    for wrong in [
        Syntax::Missing,
        Syntax::node(name("Other.kind"), vec![input]),
    ] {
        let report = compiled.execute(
            &wrong,
            &source,
            &context,
            &state,
            MacroLimits::default(),
            None,
        );
        assert!(
            matches!(&report.outcome,
            Outcome::Complete(Ok(MacroResult::Unsupported { state: actual })) if actual == &state),
            "{report:?}"
        );
    }
}

#[test]
fn guarded_source_macro_ir_selects_clauses_and_matched_throw_exits_the_registration() {
    let definition = guarded_definition();
    let compiled = prepared(&definition);
    let (original, source, context, state) = invocation();
    let Syntax::Node { args, .. } = &original else {
        panic!("input node")
    };
    let identifier = args[1].clone();
    let numeral = Syntax::node(name("num"), vec![Syntax::atom(SourceInfo::None, "7")]);
    let invoke = |left: Syntax, right: Syntax| {
        Syntax::node(
            definition.key.clone(),
            vec![
                Syntax::atom(SourceInfo::None, "a keyword the pin ignores"),
                left,
                Syntax::atom(SourceInfo::None, "also ignored"),
                right,
            ],
        )
    };
    for (input, expected) in [
        (invoke(numeral.clone(), identifier.clone()), Some("11")),
        (invoke(identifier.clone(), numeral.clone()), Some("22")),
        (
            invoke(Syntax::atom(SourceInfo::None, "num"), identifier.clone()),
            Some("11"),
        ),
        (invoke(numeral.clone(), numeral.clone()), Some("7")),
        (Syntax::node(definition.key.clone(), Vec::new()), None),
    ] {
        let report = compiled.execute(
            &input,
            &source,
            &context,
            &state,
            MacroLimits::default(),
            None,
        );
        let Outcome::Complete(Ok(MacroResult::Expanded {
            syntax,
            state: actual,
        })) = report.outcome
        else {
            panic!("{input:?}: {report:?}")
        };
        assert_eq!(actual, state);
        match expected {
            None => assert_eq!(syntax, Syntax::Missing),
            Some(expected) => assert!(
                matches!(syntax,
                Syntax::Node { ref kind, ref args, .. } if *kind == name("num")
                    && matches!(args.as_slice(), [Syntax::Atom { val, .. }] if val == expected)),
                "{expected}: {syntax:?}"
            ),
        }
    }
    let mut extra = invoke(numeral.clone(), identifier.clone());
    if let Syntax::Node { args, .. } = &mut extra {
        args.push(Syntax::Missing);
    }
    let report = compiled.execute(
        &extra,
        &source,
        &context,
        &state,
        MacroLimits::default(),
        None,
    );
    assert!(
        matches!(&report.outcome, Outcome::Complete(Ok(MacroResult::Expanded { syntax: Syntax::Node { kind, args, .. }, .. }))
        if *kind == name("num") && matches!(args.as_slice(), [Syntax::Atom { val, .. }] if val == "11")),
        "{report:?}"
    );

    let mut throwing = definition.clone();
    let rule = Arc::make_mut(&mut throwing.rule);
    rule.throws_unsupported = true;
    rule.rhs = Syntax::Missing;
    let compiled = prepared(&throwing);
    let report = compiled.execute(
        &invoke(numeral.clone(), identifier.clone()),
        &source,
        &context,
        &state,
        MacroLimits::default(),
        None,
    );
    assert!(
        matches!(&report.outcome,
        Outcome::Complete(Ok(MacroResult::Unsupported { state: actual })) if actual == &state),
        "{report:?}"
    );
    let report = compiled.execute(
        &invoke(identifier, numeral),
        &source,
        &context,
        &state,
        MacroLimits::default(),
        None,
    );
    assert!(
        matches!(&report.outcome,
        Outcome::Complete(Ok(MacroResult::Expanded { state: actual, .. })) if actual == &state),
        "{report:?}"
    );
    let report = compiled.execute(
        &Syntax::node(name("wrongRoot"), Vec::new()),
        &source,
        &context,
        &state,
        MacroLimits::default(),
        None,
    );
    assert!(
        matches!(
            &report.outcome,
            Outcome::Complete(Ok(MacroResult::Unsupported { .. }))
        ),
        "{report:?}"
    );
}

#[test]
fn quoted_source_macro_ir_preserves_owned_identifier_backing_and_throwing_results() {
    let literal = Syntax::Ident {
        info: SourceInfo::None,
        raw_val: RawIdentifier::owned(Arc::from("other λ source"), span(6, 8)).unwrap(),
        val: name("λ"),
        preresolved: Vec::new(),
    };
    let mut definition = definition(literal);
    let compiled = prepared(&definition);
    let (input, source, context, state) = invocation();
    let report = compiled.execute(
        &input,
        &source,
        &context,
        &state,
        MacroLimits::default(),
        None,
    );
    let Outcome::Complete(Ok(MacroResult::Expanded { syntax, .. })) = report.outcome else {
        panic!("{report:?}")
    };
    let Syntax::Ident { raw_val, .. } = &syntax else {
        panic!("identifier")
    };
    assert_eq!(raw_val.owned_backing(), Some("other λ source"));
    assert_eq!(raw_val.text(&source), Some("λ"));

    let rule = Arc::make_mut(&mut definition.rule);
    rule.rhs = Syntax::Missing;
    rule.throws_unsupported = true;
    let compiled = prepared(&definition);
    let report = compiled.execute(
        &input,
        &source,
        &context,
        &state,
        MacroLimits::default(),
        None,
    );
    assert!(
        matches!(&report.outcome,
        Outcome::Complete(Ok(MacroResult::Unsupported { state: actual })) if actual == &state),
        "{report:?}"
    );
}

#[test]
fn nested_source_macro_ir_matches_literals_identifiers_and_preserves_deep_captures() {
    let definition = patterned_definition(
        "syntax (name := nested) \"nested! \" term : term",
        "macro_rules | `(nested! ((3))) => `(11) | `(nested! ($x:num)) => `($x) | `(nested! (Nat.zero)) => `(22) | `(nested! $_x) => `(33)",
    );
    let compiled = prepared(&definition);
    let (_, _, context, state) = invocation();
    // A real parenthesis includes hygienicLParen and hygieneInfo nodes. Use
    // the parser's actual frame, then mutate payloads below; replacing its
    // whole left frame with an atom would test a different syntax shape.
    let source = SourceText::from_utf8(b"#check (0)").unwrap();
    let parsed = fln_parse::parse_source_command(b"#check (0)").unwrap();
    let mut pending = vec![parsed.syntax()];
    let frame = loop {
        let syntax = pending
            .pop()
            .expect("the parsed command contains a parenthesis");
        if let Syntax::Node { kind, args, .. } = syntax {
            if *kind == name("Lean.Parser.Term.paren") {
                break syntax.clone();
            }
            pending.extend(args.iter());
        }
    };
    let numeral =
        |value: &str| Syntax::node(name("num"), vec![Syntax::atom(SourceInfo::None, value)]);
    let paren = |value| {
        let mut result = frame.clone();
        let Syntax::Node { args, .. } = &mut result else {
            unreachable!()
        };
        args[1] = value;
        result
    };
    let mut identifier = variable();
    let Syntax::Ident {
        val, preresolved, ..
    } = &mut identifier
    else {
        unreachable!()
    };
    *val = fln_syntax::hygiene::add_macro_scope(&name("Caller"), &name("Nat.zero"), 19).unwrap();
    preresolved.push(Preresolved::Decl {
        name: name("Other.zero"),
        fields: Vec::new(),
    });
    let literal_with_extra = Syntax::node(
        name("num"),
        vec![Syntax::atom(SourceInfo::None, "3"), Syntax::Missing],
    );
    let mut malformed_paren = paren(numeral("7"));
    let Syntax::Node { args, .. } = &mut malformed_paren else {
        unreachable!()
    };
    let Syntax::Node { args: left, .. } = &mut args[0] else {
        unreachable!()
    };
    left[0] = Syntax::atom(SourceInfo::None, "ignored keyword");
    left.push(Syntax::Missing);
    args.push(Syntax::Missing);
    for (argument, expected) in [
        (paren(paren(numeral("3"))), "11"),
        (paren(paren(literal_with_extra)), "11"),
        (paren(paren(numeral("03"))), "33"),
        (paren(numeral("3")), "3"),
        (paren(numeral("03")), "03"),
        (paren(identifier), "22"),
        (paren(paren(Syntax::atom(SourceInfo::None, "num"))), "33"),
        (malformed_paren, "7"),
        (Syntax::Missing, "33"),
    ] {
        let input = Syntax::node(definition.key.clone(), vec![Syntax::Missing, argument]);
        let report = compiled.execute(
            &input,
            &source,
            &context,
            &state,
            MacroLimits::default(),
            None,
        );
        let Outcome::Complete(Ok(MacroResult::Expanded {
            syntax,
            state: actual,
        })) = &report.outcome
        else {
            panic!("{report:?}")
        };
        assert_eq!(actual, &state);
        assert!(
            matches!(syntax, Syntax::Node { kind, args, .. } if *kind == name("num")
            && matches!(args.first(), Some(Syntax::Atom { val, .. }) if val == expected)),
            "{expected}: {report:?}"
        );
    }

    let definition = patterned_definition(
        "syntax (name := nested) \"nested! \" term : term",
        "macro_rules | `(nested! (($x))) => `($x)",
    );
    let compiled = prepared(&definition);
    let mut short = paren(Syntax::Missing);
    let Syntax::Node { args, .. } = &mut short else {
        unreachable!()
    };
    args.truncate(1);
    let input = Syntax::node(definition.key.clone(), vec![Syntax::Missing, paren(short)]);
    let report = compiled.execute(
        &input,
        &source,
        &context,
        &state,
        MacroLimits::default(),
        None,
    );
    assert!(
        matches!(&report.outcome,
        Outcome::Complete(Ok(MacroResult::Expanded { syntax: Syntax::Missing, state: actual })) if actual == &state),
        "{report:?}"
    );
}

#[test]
fn nested_source_macro_ir_checks_null_arity_and_literal_spelling_before_fallback() {
    let definition = patterned_definition(
        "syntax (name := branch) \"branch!\" (\"with \" term)? : term",
        "macro_rules | `(branch! with \"β\") => `(11) | `(branch! with $x) => `($x) | `(branch!) => `(22)",
    );
    let compiled = prepared(&definition);
    let (_, source, context, state) = invocation();
    let literal =
        |value: &str| Syntax::node(name("str"), vec![Syntax::atom(SourceInfo::None, value)]);
    for (payload, expected) in [
        (
            Syntax::node(
                name("null"),
                vec![Syntax::atom(SourceInfo::None, "with"), literal("\"β\"")],
            ),
            Some("11"),
        ),
        // Keywords under the same null shape are ignored by the pin as well.
        (
            Syntax::node(
                name("null"),
                vec![
                    Syntax::atom(SourceInfo::None, "ignored keyword"),
                    literal("\"β\""),
                ],
            ),
            Some("11"),
        ),
        (
            Syntax::node(
                name("null"),
                vec![Syntax::atom(SourceInfo::None, "with"), literal("\"other\"")],
            ),
            Some("\"other\""),
        ),
        (Syntax::node(name("null"), Vec::new()), Some("22")),
        (Syntax::atom(SourceInfo::None, "null"), Some("22")),
        (Syntax::node(name("null"), vec![Syntax::Missing]), None),
        (
            Syntax::node(
                name("null"),
                vec![Syntax::Missing, Syntax::Missing, Syntax::Missing],
            ),
            None,
        ),
    ] {
        let input = Syntax::node(definition.key.clone(), vec![Syntax::Missing, payload]);
        let report = compiled.execute(
            &input,
            &source,
            &context,
            &state,
            MacroLimits::default(),
            None,
        );
        match (&report.outcome, expected) {
            (
                Outcome::Complete(Ok(MacroResult::Expanded {
                    syntax,
                    state: actual,
                })),
                Some(expected),
            ) => {
                assert_eq!(actual, &state);
                assert!(
                    matches!(syntax, Syntax::Node { args, .. }
                    if matches!(args.first(), Some(Syntax::Atom { val, .. }) if val == expected)),
                    "{report:?}"
                );
            }
            (Outcome::Complete(Ok(MacroResult::Unsupported { state: actual })), None) => {
                assert_eq!(actual, &state)
            }
            _ => panic!("{expected:?}: {report:?}"),
        }
    }
}

#[test]
fn optional_splices_select_singleton_nulls_and_share_the_remainder() {
    let definition = patterned_definition(
        "syntax (name := optionalProbe) \"probe![\" (num)? \"]\" : term",
        "macro_rules | `(probe![$(x)?]) => `(Nat.add probe![$(x)?] probe![$(x)?])",
    );
    let compiled = prepared(&definition);
    let (_, source, context, state) = invocation();
    let value = Syntax::node(name("num"), vec![Syntax::atom(SourceInfo::None, "7")]);
    for (payload, expected) in [
        (
            Syntax::node(name("null"), vec![value.clone()]),
            vec![value.clone()],
        ),
        (Syntax::node(name("null"), vec![]), vec![]),
        (
            Syntax::node(name("null"), vec![value.clone(), value.clone()]),
            vec![],
        ),
        (Syntax::node(name("other"), vec![value]), vec![]),
        (Syntax::Missing, vec![]),
    ] {
        let input = Syntax::node(
            definition.key.clone(),
            vec![
                Syntax::atom(SourceInfo::None, "probe!["),
                payload,
                Syntax::atom(SourceInfo::None, "]"),
            ],
        );
        let report = compiled.execute(
            &input,
            &source,
            &context,
            &state,
            MacroLimits::default(),
            None,
        );
        let Outcome::Complete(Ok(MacroResult::Expanded {
            syntax,
            state: actual,
        })) = &report.outcome
        else {
            panic!("{report:?}")
        };
        assert_eq!(actual, &state);
        let mut queue = vec![syntax];
        let mut seen = 0;
        while let Some(node) = queue.pop() {
            if let Syntax::Node { kind, args, .. } = node {
                if *kind == definition.key {
                    assert!(matches!(&args[1], Syntax::Node { kind, args, .. }
                        if *kind == name("null") && *args == expected));
                    seen += 1;
                }
                queue.extend(args);
            }
        }
        assert_eq!(seen, 2);
    }
}

#[test]
fn whole_sequence_macro_ir_forwards_get_args_without_null_or_element_guards() {
    for (parser, registration) in [
        (
            "syntax (name := repeated) \"repeated![\" num* \"]\" : term",
            "macro_rules | `(repeated![$xs:num*]) => `(repeated![$xs:num*])",
        ),
        (
            "syntax (name := repeated) \"repeated![\" num,* \"]\" : term",
            "macro_rules | `(repeated![$xs:num,*]) => `(repeated![$xs:num,*])",
        ),
    ] {
        let definition = patterned_definition(parser, registration);
        let compiled = prepared(&definition);
        let (original, source, context, state) = invocation();
        let Syntax::Node { args, .. } = &original else {
            unreachable!()
        };
        let caller = args[1].clone();
        let numeral = Syntax::node(name("num"), vec![Syntax::atom(SourceInfo::None, "7")]);
        let odd_separator = Syntax::atom(
            SourceInfo::Synthetic {
                pos: BytePos(1),
                end_pos: BytePos(2),
                canonical: true,
            },
            "not-a-comma",
        );
        let payloads = [
            Syntax::node(name("null"), Vec::new()),
            Syntax::node(name("null"), vec![numeral.clone()]),
            Syntax::node(
                name("null"),
                vec![caller.clone(), odd_separator.clone(), numeral.clone()],
            ),
            Syntax::node(
                name("Other.carrier"),
                vec![caller.clone(), odd_separator, numeral],
            ),
            Syntax::Missing,
            Syntax::atom(SourceInfo::None, "null"),
            caller,
        ];
        for payload in payloads {
            let input = Syntax::node(
                definition.key.clone(),
                vec![
                    Syntax::atom(SourceInfo::None, "repeated!["),
                    payload.clone(),
                    Syntax::atom(SourceInfo::None, "]"),
                ],
            );
            let report = compiled.execute(
                &input,
                &source,
                &context,
                &state,
                MacroLimits::default(),
                None,
            );
            let Outcome::Complete(Ok(MacroResult::Expanded {
                syntax,
                state: actual,
            })) = &report.outcome
            else {
                panic!("{payload:?}: {report:?}")
            };
            assert_eq!(actual, &state);
            let Syntax::Node { args, .. } = syntax else {
                panic!("a quoted outer node")
            };
            let Syntax::Node {
                info,
                kind,
                args: forwarded,
            } = &args[1]
            else {
                panic!("a new null node")
            };
            assert_eq!(kind, &name("null"));
            assert_eq!(info, &SourceInfo::None);
            let expected: &[Syntax] = match &payload {
                Syntax::Node { args, .. } => args,
                _ => &[],
            };
            assert_eq!(forwarded, expected, "{payload:?}");
            assert!(
                report
                    .native_functions
                    .iter()
                    .any(|row| row == "mirror:Lean.Syntax.getArgs")
            );
        }

        let short = Syntax::node(definition.key.clone(), Vec::new());
        let report = compiled.execute(
            &short,
            &source,
            &context,
            &state,
            MacroLimits::default(),
            None,
        );
        let Outcome::Complete(Ok(MacroResult::Expanded {
            syntax,
            state: actual,
        })) = report.outcome
        else {
            panic!("{report:?}")
        };
        assert_eq!(actual, state);
        let Syntax::Node { args, .. } = &syntax else {
            panic!("a quoted outer node")
        };
        assert!(
            matches!(&args[1], Syntax::Node { kind, args, .. } if *kind == name("null") && args.is_empty())
        );

        let mut exhausted = MacroLimits::default();
        exhausted.vm.max_steps = 0;
        let report = compiled.execute(&short, &source, &context, &state, exhausted, None);
        assert!(
            matches!(report.outcome, Outcome::Inconclusive(_)),
            "{report:?}"
        );
    }
}

#[test]
fn fixed_tail_sequence_macro_ir_preserves_raw_prefixes_and_quoted_source_info() {
    for (parser, registration, separator) in [
        (
            "syntax (name := repeated) \"repeated![\" num* \"]\" : term",
            "macro_rules | `(repeated![$xs:num*]) => `(repeated![$xs:num* 9])",
            None,
        ),
        (
            "syntax (name := repeated) \"repeated![\" num,* \"]\" : term",
            "macro_rules | `(repeated![$xs:num,*]) => `(repeated![$xs:num,*, 9])",
            Some(","),
        ),
        (
            "syntax (name := repeated) \"repeated![\" sepBy(num, \";\") \"]\" : term",
            "macro_rules | `(repeated![$xs:num;*]) => `(repeated![$xs:num;*; 9])",
            Some(";"),
        ),
    ] {
        let definition = patterned_definition(parser, registration);
        let compiled = prepared(&definition);
        let (original, source, context, state) = invocation();
        let Syntax::Node { info, args, .. } = &original else {
            unreachable!()
        };
        let caller = args[1].clone();
        let caller_separator = Syntax::atom(
            SourceInfo::Synthetic {
                pos: BytePos(1),
                end_pos: BytePos(2),
                canonical: true,
            },
            separator.unwrap_or(","),
        );
        let malformed = vec![
            caller.clone(),
            Syntax::atom(SourceInfo::None, "not-a-separator"),
            Syntax::Missing,
        ];
        let payloads = [
            Syntax::node(name("null"), Vec::new()),
            Syntax::node(name("null"), vec![caller.clone()]),
            Syntax::node(name("null"), malformed.clone()),
            Syntax::node(name("null"), vec![caller.clone(), caller_separator]),
            Syntax::node(name("Other.carrier"), malformed),
            Syntax::Missing,
            Syntax::atom(SourceInfo::None, "null"),
            caller,
        ];
        let quotation_info = SourceInfo::Synthetic {
            pos: BytePos(0),
            end_pos: BytePos(8),
            canonical: false,
        };
        let mut tail = Vec::new();
        if let Some(separator) = separator {
            tail.push(Syntax::atom(quotation_info, separator));
        }
        tail.push(Syntax::Node {
            info: quotation_info,
            kind: name("num"),
            args: vec![Syntax::atom(quotation_info, "9")],
        });

        for payload in payloads.iter().map(Some).chain([None]) {
            let input = Syntax::Node {
                info: *info,
                kind: definition.key.clone(),
                args: payload.map_or_else(Vec::new, |payload| {
                    vec![
                        Syntax::atom(SourceInfo::None, "unchecked header"),
                        payload.clone(),
                    ]
                }),
            };
            let mut expected = match payload {
                Some(Syntax::Node { args, .. }) => args.clone(),
                _ => Vec::new(),
            };
            expected.extend(tail.iter().cloned());
            let report = compiled.execute(
                &input,
                &source,
                &context,
                &state,
                MacroLimits::default(),
                None,
            );
            let Outcome::Complete(Ok(MacroResult::Expanded {
                syntax,
                state: actual,
            })) = &report.outcome
            else {
                panic!("fixed tail on {payload:?}: {report:?}")
            };
            assert_eq!(actual, &state);
            let Syntax::Node { args, .. } = syntax else {
                panic!("quoted outer node")
            };
            assert_eq!(
                args[1],
                Syntax::Node {
                    info: quotation_info,
                    kind: name("null"),
                    args: expected,
                },
                "{payload:?}"
            );
            assert_eq!(
                *syntax,
                definition
                    .rule
                    .expand_root(
                        &input,
                        &context.quotation_context,
                        context.current_macro_scope,
                        quotation_info,
                    )
                    .unwrap()
                    .unwrap(),
                "local and compiled quotation agree, including caller hygiene"
            );
        }
        let short = Syntax::node(definition.key.clone(), Vec::new());
        let mut exhausted = MacroLimits::default();
        exhausted.vm.max_steps = 0;
        let report = compiled.execute(&short, &source, &context, &state, exhausted, None);
        assert!(matches!(report.outcome, Outcome::Inconclusive(_)));
    }
}

#[test]
fn fixed_tail_sequence_macro_ir_does_not_mutate_a_shared_capture() {
    let definition = patterned_definition(
        "syntax (name := repeated) \"repeated![\" term:max* \"]\" : term",
        "macro_rules | `(repeated![$xs*]) => `(Prod.mk (repeated![$xs* 9]) (repeated![$xs*]))",
    );
    let compiled = prepared(&definition);
    let (original, source, context, state) = invocation();
    let Syntax::Node { args, .. } = &original else {
        unreachable!()
    };
    let captured = vec![args[1].clone(), Syntax::Missing];
    let input = Syntax::node(
        definition.key.clone(),
        vec![
            Syntax::Missing,
            Syntax::node(name("Other.carrier"), captured.clone()),
        ],
    );
    let report = compiled.execute(
        &input,
        &source,
        &context,
        &state,
        MacroLimits::default(),
        None,
    );
    let Outcome::Complete(Ok(MacroResult::Expanded { syntax, .. })) = report.outcome else {
        panic!("{report:?}")
    };
    let mut pending = vec![&syntax];
    let mut arrays = Vec::new();
    while let Some(syntax) = pending.pop() {
        if let Syntax::Node { kind, args, .. } = syntax {
            if *kind == definition.key {
                let Syntax::Node { args, .. } = &args[1] else {
                    panic!("a fresh null carrier")
                };
                arrays.push(args.clone());
            } else {
                pending.extend(args.iter().rev());
            }
        }
    }
    assert_eq!(arrays.len(), 2);
    assert_eq!(&arrays[0][..captured.len()], captured.as_slice());
    assert_eq!(arrays[0].len(), captured.len() + 1);
    assert_eq!(
        arrays[1], captured,
        "appending must retain the shared input array"
    );
}

#[test]
fn quoted_source_macro_ir_refuses_unproved_forms_and_bounds_compilation() {
    let base = definition(variable());
    for mutation in 0..7 {
        let mut changed = base.clone();
        let rule = Arc::make_mut(&mut changed.rule);
        match mutation {
            0 => rule.pattern = Some(Syntax::Missing),
            1 => rule.starts_registration = false,
            2 => rule.variables[0].0.push(0),
            3 => rule.variables.push(rule.variables[0].clone()),
            4 => rule.rhs = Syntax::node(name("many.antiquot_suffix_splice"), Vec::new()),
            5 => rule.source = None,
            6 => {
                rule.rhs = Syntax::Ident {
                    info: SourceInfo::None,
                    raw_val: span(0, 100).into(),
                    val: name("bad"),
                    preresolved: Vec::new(),
                }
            }
            _ => unreachable!(),
        }
        assert!(
            matches!(
                compile(&changed, Limits::default()),
                Err(EngineExecutionError::NotImplemented { .. })
            ),
            "mutation {mutation}"
        );
    }
    for limits in [
        Limits {
            max_nodes: 0,
            ..Limits::default()
        },
        Limits {
            max_bytes: 0,
            ..Limits::default()
        },
        Limits {
            max_depth: 0,
            ..Limits::default()
        },
    ] {
        assert!(matches!(
            compile(&base, limits),
            Err(EngineExecutionError::SourceScopeLimit { .. })
        ));
    }
    let compiled = compile(&base, Limits::default()).unwrap();
    assert_eq!(
        compile(
            &base,
            Limits {
                max_nodes: compiled.work,
                ..Limits::default()
            },
        )
        .unwrap()
        .work,
        compiled.work,
        "helper indexing and both validation passes share the exact work budget",
    );
    assert!(matches!(
        compile(
            &base,
            Limits {
                max_nodes: compiled.work - 1,
                ..Limits::default()
            },
        ),
        Err(EngineExecutionError::SourceScopeLimit { .. }),
    ));
    prepared(&base);
}

#[test]
fn source_macro_ir_refuses_the_pins_literal_then_typed_capture_inference_boundary() {
    let parser = "syntax (name := probe) \"probe! \" term : term";
    for registration in [
        "macro_rules | `(probe! 3) => `(11) | `(probe! $_x:num) => `(22) | `(probe! $_x) => `(33)",
        "macro_rules | `(probe! ((3))) => `(11) | `(probe! (($_x:num))) => `(22) | `(probe! $_x) => `(33)",
        "macro_rules | `(probe! 3) => `(11) | `(probe! $_x:ident) => `(22) | `(probe! $_x) => `(33)",
    ] {
        let definition = patterned_definition(parser, registration);
        assert!(
            matches!(
                compile(&definition, Limits::default()),
                Err(EngineExecutionError::NotImplemented {
                    feature: "an exported macro combining literal and typed capture clauses before a later fallback"
                })
            ),
            "{registration}"
        );
    }
    for registration in [
        "macro_rules | `(probe! 3) => `(11) | `(probe! $_x:num) => `(22)",
        "macro_rules | `(probe! $_x:num) => `(22) | `(probe! 3) => `(11) | `(probe! $_x) => `(33)",
        "macro_rules | `(probe! ((3))) => `(11) | `(probe! ($_x:num)) => `(22) | `(probe! $_x) => `(33)",
    ] {
        prepared(&patterned_definition(parser, registration));
    }
}

#[test]
fn quoted_source_macro_ir_vm_exhaustion_has_no_successor_and_clean_retry_works() {
    let definition = definition(Syntax::node(name("pair"), vec![variable(), variable()]));
    let compiled = prepared(&definition);
    let (input, source, context, state) = invocation();
    let mut limits = MacroLimits::default();
    limits.vm.max_steps = 1;
    let stopped = compiled.execute(&input, &source, &context, &state, limits, None);
    assert!(
        matches!(stopped.outcome, Outcome::Inconclusive(_)),
        "{stopped:?}"
    );
    let retry = compiled.execute(
        &input,
        &source,
        &context,
        &state,
        MacroLimits::default(),
        None,
    );
    assert!(
        matches!(&retry.outcome,
        Outcome::Complete(Ok(MacroResult::Expanded { state: actual, .. })) if actual == &state),
        "{retry:?}"
    );
}
