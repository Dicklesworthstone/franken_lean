//! Pure MacroM construction compiles to the existing exported template program.
#![forbid(unsafe_code)]

use fln_core::name::Name;
use fln_parse::extensions::{FileGrammar, MacroBuiltin, with_grammar};
use fln_parse::parse_source_command;
use fln_syntax::tree::Syntax;

fn name(text: &str) -> Name {
    Name::from_components(text.split('.'))
}

fn grammar() -> FileGrammar {
    FileGrammar::new(false, &[], Some(name("Construct")))
        .unwrap()
        .own_syntax_only()
}

fn builtin(name_: &Name) -> Option<MacroBuiltin> {
    if ["pure", "Pure.pure", "_root_.Pure.pure"]
        .into_iter()
        .any(|candidate| *name_ == name(candidate))
    {
        Some(MacroBuiltin::Pure)
    } else if [
        "Lean.Macro.throwUnsupported",
        "Macro.throwUnsupported",
        "_root_.Lean.Macro.throwUnsupported",
        "throwUnsupported",
    ]
    .into_iter()
    .any(|candidate| *name_ == name(candidate))
    {
        Some(MacroBuiltin::ThrowUnsupported)
    } else {
        None
    }
}

fn declare(file: &mut FileGrammar, source: &str) -> Result<(), &'static str> {
    let parsed = with_grammar(&file.grammar(), || parse_source_command(source.as_bytes()))
        .unwrap_or_else(|error| panic!("{source}: {error:?}"));
    file.declare_with_macro_builtins(parsed.syntax(), &builtin)
        .map(|_| ())
}

fn expanded(file: &mut FileGrammar, source: &str) -> Syntax {
    let parsed = with_grammar(&file.grammar(), || parse_source_command(source.as_bytes()))
        .unwrap_or_else(|error| panic!("{source}: {error:?}"));
    let expanded = file.expand(parsed.syntax()).unwrap();
    let mut pending = vec![&expanded];
    while let Some(syntax) = pending.pop() {
        if let Syntax::Node { kind, args, .. } = syntax {
            assert!(
                !file.rules().any(|(registered, _)| registered == kind),
                "registered macro stayed unexpanded: {source}: {expanded:?}"
            );
            pending.extend(args);
        }
    }
    expanded
}

fn identifiers(syntax: &Syntax) -> Vec<Name> {
    let mut pending = vec![syntax];
    let mut found = Vec::new();
    while let Some(syntax) = pending.pop() {
        match syntax {
            Syntax::Ident { val, .. } => found.push(val.clone()),
            Syntax::Node { args, .. } => pending.extend(args.iter().rev()),
            _ => {}
        }
    }
    found
}

#[test]
fn direct_quoted_guards_follow_get_kind_and_missing_root_arguments() {
    use fln_syntax::source::SourceInfo;

    let mut file = grammar();
    declare(
        &mut file,
        r#"syntax (name := guardedRoot) "guardedRoot! " term : term"#,
    )
    .unwrap();
    declare(
        &mut file,
        "macro_rules | `(guardedRoot! $x:num) => `(11) | `(guardedRoot! $x:term) => `(22)",
    )
    .unwrap();
    let rule = file
        .rules()
        .find_map(|(kind, rule)| (kind == &name("guardedRoot")).then_some(rule))
        .unwrap();
    let atom = |text: &str| Syntax::atom(SourceInfo::None, text);
    // Pin: getArg supplies Missing for absent children, keyword atoms impose
    // no test, extra arguments are ignored, and atom "num" has kind `num`.
    for (args, expected) in [
        (vec![], "22"),
        (vec![Syntax::Missing], "22"),
        (vec![Syntax::Missing, atom("num"), Syntax::Missing], "11"),
        (
            vec![atom("wrong keyword"), Syntax::node(name("num"), vec![])],
            "11",
        ),
        (
            vec![atom("wrong keyword"), Syntax::node(name("ident"), vec![])],
            "22",
        ),
    ] {
        assert_eq!(
            rule.expand_root(
                &Syntax::node(name("guardedRoot"), args),
                &name("Probe"),
                1,
                SourceInfo::None,
            ),
            Ok(Some(Syntax::node(name("num"), vec![atom(expected)])))
        );
    }
    assert_eq!(
        rule.expand_root(&atom("guardedRoot"), &name("Probe"), 1, SourceInfo::None),
        Ok(Some(Syntax::node(name("num"), vec![atom("22")])))
    );
    assert_eq!(
        rule.expand_root(
            &Syntax::node(name("differentRoot"), vec![atom("keyword"), atom("num")]),
            &name("Probe"),
            1,
            SourceInfo::None,
        ),
        Ok(None)
    );
}

#[test]
fn a_direct_quoted_capture_returns_missing_without_an_operand() {
    use fln_syntax::source::SourceInfo;

    let mut file = grammar();
    declare(
        &mut file,
        r#"syntax (name := missingCapture) "missingCapture! " term : term"#,
    )
    .unwrap();
    declare(&mut file, "macro_rules | `(missingCapture! $x) => return x").unwrap();
    let rule = file
        .rules()
        .find_map(|(kind, rule)| (kind == &name("missingCapture")).then_some(rule))
        .unwrap();
    for input in [
        Syntax::node(name("missingCapture"), vec![]),
        Syntax::atom(SourceInfo::None, "missingCapture"),
    ] {
        assert_eq!(
            rule.expand_root(&input, &name("Probe"), 1, SourceInfo::None),
            Ok(Some(Syntax::Missing))
        );
    }
    let supplied = Syntax::atom(SourceInfo::None, "caller capture");
    assert_eq!(
        rule.expand_root(
            &Syntax::node(
                name("missingCapture"),
                vec![Syntax::Missing, supplied.clone(), Syntax::Missing],
            ),
            &name("Probe"),
            1,
            SourceInfo::None,
        ),
        Ok(Some(supplied))
    );
}

#[test]
fn nested_quoted_patterns_use_kind_guards_and_get_arg_at_every_depth() {
    use fln_syntax::source::SourceInfo;

    let mut file = grammar();
    for source in [
        r#"syntax (name := innerCapture) "innerCapture! " term : term"#,
        r#"syntax (name := nestedCapture) "nestedCapture! " term : term"#,
        "macro_rules | `(nestedCapture! innerCapture! $x) => return x | `(nestedCapture! $x) => `(99)",
    ] {
        declare(&mut file, source).unwrap();
    }
    let rule = file
        .rules()
        .find_map(|(kind, rule)| (kind == &name("nestedCapture")).then_some(rule))
        .unwrap();
    let atom = |text: &str| Syntax::atom(SourceInfo::None, text);
    let supplied = atom("original captured syntax");
    for inner in [
        Syntax::node(name("innerCapture"), vec![]),
        Syntax::node(name("innerCapture"), vec![Syntax::Missing]),
        atom("innerCapture"),
    ] {
        assert_eq!(
            rule.expand_root(
                &Syntax::node(name("nestedCapture"), vec![Syntax::Missing, inner]),
                &name("Probe"),
                1,
                SourceInfo::None,
            ),
            Ok(Some(Syntax::Missing)),
            "nested getArg returns Missing even when the matching kind belongs to an atom"
        );
    }
    assert_eq!(
        rule.expand_root(
            &Syntax::node(
                name("nestedCapture"),
                vec![
                    Syntax::Missing,
                    Syntax::node(
                        name("innerCapture"),
                        vec![Syntax::Missing, supplied.clone(), atom("ignored inner")],
                    ),
                    atom("ignored outer"),
                ],
            ),
            &name("Probe"),
            1,
            SourceInfo::None,
        ),
        Ok(Some(supplied))
    );
    for inner in [
        Syntax::Missing,
        Syntax::node(name("differentInner"), vec![]),
    ] {
        assert_eq!(
            rule.expand_root(
                &Syntax::node(name("nestedCapture"), vec![Syntax::Missing, inner]),
                &name("Probe"),
                1,
                SourceInfo::None,
            ),
            Ok(Some(Syntax::node(name("num"), vec![atom("99")])))
        );
    }
}

#[test]
fn quoted_literal_guards_compare_only_the_first_atom_of_a_real_node() {
    use fln_syntax::source::SourceInfo;

    let mut file = grammar();
    for source in [
        r#"syntax (name := literalGuard) "literalGuard! " term : term"#,
        r#"macro_rules | `(literalGuard! 7) => `(11) | `(literalGuard! "seven") => `(22) | `(literalGuard! $x) => `(33)"#,
    ] {
        declare(&mut file, source).unwrap();
    }
    let rule = file
        .rules()
        .find_map(|(kind, rule)| (kind == &name("literalGuard")).then_some(rule))
        .unwrap();
    let atom = |text: &str| Syntax::atom(SourceInfo::None, text);
    for (operand, expected) in [
        (
            Syntax::node(name("num"), vec![atom("7"), Syntax::Missing]),
            "11",
        ),
        (
            Syntax::node(name("str"), vec![atom("\"seven\""), Syntax::Missing]),
            "22",
        ),
        (Syntax::node(name("num"), vec![atom("07")]), "33"),
        (Syntax::node(name("num"), vec![]), "33"),
        (Syntax::node(name("num"), vec![Syntax::Missing]), "33"),
        (atom("num"), "33"),
        (Syntax::Missing, "33"),
    ] {
        assert_eq!(
            rule.expand_root(
                &Syntax::node(name("literalGuard"), vec![Syntax::Missing, operand]),
                &name("Probe"),
                1,
                SourceInfo::None,
            ),
            Ok(Some(Syntax::node(name("num"), vec![atom(expected)])))
        );
    }
}

#[test]
fn nested_fixed_sequences_keep_exact_arity_and_identifier_guards() {
    use fln_syntax::source::{BytePos, ByteSpan, SourceInfo};

    let mut file = grammar();
    for source in [
        r#"syntax (name := fixedSequence) "fixedSequence! " "[" term,* "]" : term"#,
        "macro_rules | `(fixedSequence! [marker, $x]) => return x | `(fixedSequence! [$xs,*]) => `(99)",
    ] {
        declare(&mut file, source).unwrap();
    }
    let rule = file
        .rules()
        .find_map(|(kind, rule)| (kind == &name("fixedSequence")).then_some(rule))
        .unwrap();
    let atom = |text: &str| Syntax::atom(SourceInfo::None, text);
    let marker = Syntax::Ident {
        info: SourceInfo::None,
        raw_val: ByteSpan::new(BytePos(0), BytePos(0)).unwrap().into(),
        val: fln_syntax::hygiene::add_macro_scope(&name("Probe"), &name("marker"), 9).unwrap(),
        preresolved: Vec::new(),
    };
    let supplied = atom("captured syntax");
    for (items, expected) in [
        (vec![marker.clone(), atom(","), supplied.clone()], supplied),
        (
            vec![marker.clone()],
            Syntax::node(name("num"), vec![atom("99")]),
        ),
        (
            vec![
                marker.clone(),
                atom(","),
                Syntax::Missing,
                atom(","),
                marker,
            ],
            Syntax::node(name("num"), vec![atom("99")]),
        ),
        (
            vec![atom("marker"), atom(","), Syntax::Missing],
            Syntax::node(name("num"), vec![atom("99")]),
        ),
    ] {
        assert_eq!(
            rule.expand_root(
                &Syntax::node(
                    name("fixedSequence"),
                    vec![
                        Syntax::Missing,
                        Syntax::Missing,
                        Syntax::node(name("null"), items),
                        Syntax::Missing
                    ],
                ),
                &name("Probe"),
                1,
                SourceInfo::None,
            ),
            Ok(Some(expected))
        );
    }
}

#[test]
fn whole_repetition_forwarding_reads_get_args_and_preserves_caller_syntax() {
    use fln_syntax::source::{BytePos, ByteSpan, SourceInfo};

    let captured_info = SourceInfo::Synthetic {
        pos: BytePos(3),
        end_pos: BytePos(8),
        canonical: true,
    };
    let reference = SourceInfo::Synthetic {
        pos: BytePos(20),
        end_pos: BytePos(40),
        canonical: false,
    };
    let caller = Syntax::Ident {
        info: captured_info,
        raw_val: ByteSpan::new(BytePos(3), BytePos(8)).unwrap().into(),
        val: fln_syntax::hygiene::add_macro_scope(&name("Caller"), &name("saved"), 37).unwrap(),
        preresolved: Vec::new(),
    };
    let raw = vec![
        caller.clone(),
        Syntax::atom(captured_info, ";"),
        Syntax::Missing,
        Syntax::atom(captured_info, ","),
    ];
    // Pin: whole many and sepBy captures bind getArgs unconditionally, even
    // with a concrete element annotation or an unusual syntax carrier.
    for (slot, suffix) in [("term,*", ",*"), ("term:max*", "*")] {
        let mut file = grammar();
        declare(
            &mut file,
            &format!(r#"syntax (name := wholeSequence) "wholeSequence!" "[" {slot} "]" : term"#),
        )
        .unwrap();
        declare(
            &mut file,
            &format!(
                r#"syntax (name := forwardedSequence) "forwardedSequence!" "[" {slot} "]" : term"#
            ),
        )
        .unwrap();
        declare(
            &mut file,
            &format!(
                "macro_rules | `(wholeSequence![$xs:num{suffix}]) => `(forwardedSequence![$xs:num{suffix}])"
            ),
        )
        .unwrap();
        let rule = file
            .rules()
            .find_map(|(kind, rule)| (kind == &name("wholeSequence")).then_some(rule))
            .unwrap();
        let carriers = [
            (Syntax::node(name("null"), raw.clone()), raw.clone()),
            (Syntax::node(name("unrelated"), raw.clone()), raw.clone()),
            (Syntax::node(name("null"), vec![]), vec![]),
            (Syntax::Missing, vec![]),
            (Syntax::atom(captured_info, "null"), vec![]),
            (caller.clone(), vec![]),
        ];
        let inputs = carriers
            .into_iter()
            .map(|(carrier, expected)| {
                (
                    Syntax::node(
                        name("wholeSequence"),
                        vec![Syntax::Missing, Syntax::Missing, carrier, Syntax::Missing],
                    ),
                    expected,
                )
            })
            .chain([
                (Syntax::node(name("wholeSequence"), vec![]), vec![]),
                (Syntax::atom(captured_info, "wholeSequence"), vec![]),
            ]);
        for (input, expected) in inputs {
            let actual = rule
                .expand_root(&input, &name("Probe"), 91, reference)
                .unwrap()
                .unwrap();
            let Syntax::Node { kind, args, .. } = &actual else {
                panic!("forwarding lost its quotation root")
            };
            assert_eq!(kind, &name("forwardedSequence"));
            assert_eq!(
                args[2],
                Syntax::Node {
                    info: reference,
                    kind: name("null"),
                    args: expected,
                },
                "{slot}: {input:?}"
            );
        }
        assert_eq!(
            rule.expand_root(
                &Syntax::node(name("differentRoot"), vec![]),
                &name("Probe"),
                91,
                reference,
            ),
            Ok(None)
        );
    }
}

#[test]
fn direct_repetition_arguments_retain_the_generated_pattern_and_declared_kind() {
    for (argument, target, suffix, family, kind) in [
        (
            "term:max*",
            "term:max*",
            "*",
            "many",
            "term.pseudo.antiquot",
        ),
        (
            "term:max+",
            "term:max*",
            "*",
            "many",
            "term.pseudo.antiquot",
        ),
        (
            "many(term:max)",
            "term:max*",
            "*",
            "many",
            "term.pseudo.antiquot",
        ),
        (
            "many1(term:max)",
            "term:max*",
            "*",
            "many",
            "term.pseudo.antiquot",
        ),
        (
            "withPosition(term:max*)",
            "term:max*",
            "*",
            "many",
            "term.pseudo.antiquot",
        ),
        (
            "(ppSpace term:max)*",
            "term:max*",
            "*",
            "many",
            "term.pseudo.antiquot",
        ),
        (
            "many((ppSpace term:max))",
            "term:max*",
            "*",
            "many",
            "term.pseudo.antiquot",
        ),
        ("term,*", "term,*", ",*", "sepBy", "term.pseudo.antiquot"),
        ("term,+", "term,*", ",*", "sepBy", "term.pseudo.antiquot"),
        ("term,*,?", "term,*", ",*", "sepBy", "term.pseudo.antiquot"),
        (
            "sepBy(term:max, \";\")",
            "sepBy(term:max, \";\")",
            ";*",
            "sepBy",
            "term.pseudo.antiquot",
        ),
        (
            "sepBy1(term:max, \";\")",
            "sepBy(term:max, \";\")",
            ";*",
            "sepBy",
            "term.pseudo.antiquot",
        ),
        ("ident*", "ident*", "*", "many", "ident.antiquot"),
        ("num*", "num*", "*", "many", "num.antiquot"),
        ("str*", "str*", "*", "many", "str.antiquot"),
        ("Single*", "Single*", "*", "many", "Single.antiquot"),
    ] {
        let mut file = grammar();
        declare(&mut file, "syntax Single := ident").unwrap();
        declare(
            &mut file,
            &format!(r#"syntax (name := directTarget) "directTarget![" {target} "]" : term"#),
        )
        .unwrap();
        declare(
            &mut file,
            &format!(
                r#"macro (name := directPattern) "directPattern![" xs:{argument} "]" : term => `(directTarget![$xs{suffix}])"#
            ),
        )
        .unwrap();
        let rule = file.rules().next().unwrap().1;
        assert_eq!(rule.variables.len(), 1, "{argument}");
        assert_eq!(rule.variables[0].0, [1], "{argument}");
        assert_eq!(rule.variables[0].1.erase_macro_scopes(), name("xs"));
        let Syntax::Node {
            kind: root, args, ..
        } = rule.pattern.as_ref().unwrap()
        else {
            panic!("direct argument pattern lost its root: {argument}")
        };
        assert_eq!(root, &name("directPattern"));
        assert_eq!(args.len(), 3);
        // The pin's otherwise-unused token binders are unconditional, even
        // when a caller supplies the wrong keyword or no argument at all.
        for index in [0, 2] {
            assert_eq!(args[index], Syntax::node(name("patternIgnore"), vec![]));
        }
        let Syntax::Node {
            kind: null, args, ..
        } = &args[1]
        else {
            panic!("array capture lost its null framing: {argument}")
        };
        assert_eq!(null, &name("null"));
        let [
            Syntax::Node {
                kind: marker, args, ..
            },
        ] = args.as_slice()
        else {
            panic!("array capture lost its sole suffix marker: {argument}")
        };
        assert_eq!(marker, &name(&format!("{family}.antiquot_suffix_splice")));
        let [
            Syntax::Node {
                kind: actual, args, ..
            },
            Syntax::Atom { val, .. },
        ] = args.as_slice()
        else {
            panic!("array capture lost its typed argument: {argument}")
        };
        assert_eq!(actual, &name(kind), "{argument}");
        assert_eq!(val, suffix);
        assert_eq!(args[1], Syntax::node(name("null"), vec![]));
        assert_eq!(args[3], Syntax::node(name("null"), vec![]));
        let journal = file.export_native().unwrap();
        let mut replay = grammar();
        replay.import_native(&journal).unwrap();
        assert_eq!(replay.rules().next().unwrap().1, rule);
        assert!(replay.export_native().unwrap().is_empty());
    }
}

#[test]
fn direct_repetition_uses_get_args_without_header_arity_or_nonempty_guards() {
    use fln_syntax::source::{BytePos, ByteSpan, SourceInfo};

    let captured_info = SourceInfo::Synthetic {
        pos: BytePos(3),
        end_pos: BytePos(8),
        canonical: true,
    };
    let reference = SourceInfo::Synthetic {
        pos: BytePos(20),
        end_pos: BytePos(40),
        canonical: false,
    };
    let caller = Syntax::Ident {
        info: captured_info,
        raw_val: ByteSpan::new(BytePos(3), BytePos(8)).unwrap().into(),
        val: fln_syntax::hygiene::add_macro_scope(&name("Caller"), &name("saved"), 37).unwrap(),
        preresolved: vec![fln_syntax::tree::Preresolved::Decl {
            name: name("Caller.saved"),
            fields: vec!["field".to_owned()],
        }],
    };
    let raw = vec![
        caller.clone(),
        Syntax::atom(captured_info, ";"),
        Syntax::Missing,
        Syntax::atom(captured_info, ","),
    ];
    for (argument, target, suffix) in [
        ("term:max*", "term:max*", "*"),
        ("many1(term:max)", "term:max*", "*"),
        ("withPosition(term:max+)", "term:max*", "*"),
        ("term,*", "term,*", ",*"),
        ("sepBy1(term, \",\")", "term,*", ",*"),
        ("num,*", "num,*", ",*"),
    ] {
        let mut file = grammar();
        for source in [
            format!(r#"syntax (name := directTarget) "directTarget![" {target} "]" : term"#),
            format!(
                r#"macro (name := directRaw) "directRaw![" xs:{argument} "]" : term => `(directTarget![$xs{suffix}])"#
            ),
        ] {
            declare(&mut file, &source).unwrap();
        }
        let mut replay = grammar();
        replay
            .import_native(&file.export_native().unwrap())
            .unwrap();
        for file in [&file, &replay] {
            let rule = file.rules().next().unwrap().1;
            for (input, expected) in [
                (Syntax::node(name("null"), raw.clone()), raw.clone()),
                (
                    Syntax::node(name("arbitraryCarrier"), raw.clone()),
                    raw.clone(),
                ),
                (Syntax::node(name("null"), vec![]), vec![]),
                (Syntax::Missing, vec![]),
                (Syntax::atom(captured_info, "null"), vec![]),
                (caller.clone(), vec![]),
            ]
            .into_iter()
            .map(|(carrier, expected)| {
                (
                    Syntax::node(
                        name("directRaw"),
                        vec![
                            Syntax::atom(captured_info, "wrong keyword"),
                            carrier,
                            Syntax::Missing,
                            Syntax::Missing,
                        ],
                    ),
                    expected,
                )
            })
            .chain([
                (Syntax::node(name("directRaw"), vec![]), vec![]),
                (Syntax::atom(captured_info, "directRaw"), vec![]),
            ]) {
                let output = rule
                    .expand_root(&input, &name("Probe"), 91, reference)
                    .unwrap()
                    .unwrap();
                let Syntax::Node { kind, args, .. } = &output else {
                    panic!("direct repeated quotation lost its root")
                };
                assert_eq!(kind, &name("directTarget"));
                assert_eq!(
                    args[1],
                    Syntax::Node {
                        info: reference,
                        kind: name("null"),
                        args: expected,
                    },
                    "{argument}: {input:?}"
                );
            }
            assert_eq!(
                rule.expand_root(
                    &Syntax::node(name("differentRoot"), vec![]),
                    &name("Probe"),
                    91,
                    reference,
                ),
                Ok(None)
            );
        }
    }
}

#[test]
fn direct_repetition_metadata_rejects_tampered_journals_atomically() {
    let mut file = grammar();
    for source in [
        r#"syntax (name := directTarget) "directTarget![" term:max* "]" : term"#,
        r#"macro (name := directRaw) "directRaw![" xs:term:max* "]" : term => `(directTarget![$xs*])"#,
    ] {
        declare(&mut file, source).unwrap();
    }
    let journal = file.export_native().unwrap();
    for change_path in [false, true] {
        let mut malformed = journal.clone();
        let rule = std::sync::Arc::make_mut(malformed.rules.values_mut().next().unwrap());
        if change_path {
            rule.variables[0].0.push(0);
        } else {
            let Syntax::Node { args, .. } = rule.pattern.as_mut().unwrap() else {
                panic!("expected generated pattern")
            };
            let Syntax::Node { args, .. } = &mut args[1] else {
                panic!("expected sequence")
            };
            let Syntax::Node { kind, args, .. } = &mut args[0] else {
                panic!("expected suffix marker")
            };
            *kind = name("sepBy.antiquot_suffix_splice");
            args[1] = Syntax::atom(fln_syntax::source::SourceInfo::None, ",*");
        }
        let mut consumer = grammar();
        let before = consumer.export_native().unwrap();
        assert!(consumer.import_native(&malformed).is_err());
        assert_eq!(consumer.export_native().unwrap(), before);
        consumer.import_native(&journal).unwrap();
    }
}

#[test]
fn direct_multi_item_and_wrapped_repetitions_do_not_gain_array_types() {
    for argument in ["many(ppSpace term:max)", "(term:max*)", "group(term:max*)"] {
        let mut file = grammar();
        declare(
            &mut file,
            r#"syntax (name := directTarget) "directTarget![" term:max* "]" : term"#,
        )
        .unwrap();
        let before = file.export_native().unwrap();
        assert!(declare(&mut file, &format!(
            r#"macro (name := invalidArray) "invalidArray![" xs:{argument} "]" : term => `(directTarget![$xs*])"#
        )).is_err(), "{argument}");
        assert_eq!(file.export_native().unwrap(), before, "{argument}");
    }
}

#[test]
fn a_single_mapped_repetition_rebuilds_separators_instead_of_forwarding_them() {
    use fln_syntax::source::{BytePos, SourceInfo};

    let mut file = grammar();
    for source in [
        r#"syntax (name := mapSequence) "mapSequence!" "[" term,* "]" : term"#,
        r#"syntax (name := mappedSequence) "mappedSequence!" "[" term,* "]" : term"#,
        "macro_rules | `(mapSequence![$xs,*]) => `(mappedSequence![$[$xs],*])",
    ] {
        declare(&mut file, source).unwrap();
    }
    let mut replay = grammar();
    replay
        .import_native(&file.export_native().unwrap())
        .unwrap();
    let reference = SourceInfo::Synthetic {
        pos: BytePos(20),
        end_pos: BytePos(40),
        canonical: false,
    };
    let captured = Syntax::atom(SourceInfo::None, "captured");
    let old_separator = Syntax::atom(SourceInfo::None, ";");
    for file in [&file, &replay] {
        let rule = file
            .rules()
            .find_map(|(kind, rule)| (kind == &name("mapSequence")).then_some(rule))
            .unwrap();
        for (raw, expected) in [
            (vec![], vec![]),
            (
                vec![captured.clone(), old_separator.clone()],
                vec![captured.clone()],
            ),
            (
                vec![captured.clone(), old_separator.clone(), Syntax::Missing],
                vec![
                    captured.clone(),
                    Syntax::atom(reference, ","),
                    Syntax::Missing,
                ],
            ),
        ] {
            for carrier in ["null", "differentCarrier"] {
                let input = Syntax::node(
                    name("mapSequence"),
                    vec![
                        Syntax::Missing,
                        Syntax::Missing,
                        Syntax::node(name(carrier), raw.clone()),
                        Syntax::Missing,
                    ],
                );
                let expanded = rule
                    .expand_root(&input, &name("Probe"), 1, reference)
                    .unwrap()
                    .unwrap();
                let Syntax::Node { args, .. } = &expanded else {
                    panic!("mapped quotation lost its root")
                };
                assert_eq!(
                    args[2],
                    Syntax::Node {
                        info: reference,
                        kind: name("null"),
                        args: expected.clone(),
                    },
                    "{input:?}"
                );
            }
        }
    }
}

#[test]
fn source_parsed_mapped_bodies_expand_and_replay_with_caller_hygiene() {
    let mut producer = grammar();
    for source in [
        r#"syntax (name := mappedBody) "mappedBody!" "[" term,* "]" : term"#,
        r#"syntax (name := mappedResult) "mappedResult!" "[" term,* "]" : term"#,
        "macro_rules | `(mappedBody![$xs,*]) => `(mappedResult![$[Nat.succ $xs],*])",
    ] {
        declare(&mut producer, source).unwrap();
    }
    let mut consumer = grammar();
    consumer
        .import_native(&producer.export_native().unwrap())
        .unwrap();
    for file in [&mut producer, &mut consumer] {
        let result = expanded(file, "def answer := mappedBody![first, second]");
        let names = identifiers(&result);
        assert!(names.contains(&name("first")) && names.contains(&name("second")));
        assert_eq!(
            names
                .iter()
                .filter(|value| value.erase_macro_scopes() == name("Nat.succ"))
                .count(),
            2
        );
        assert!(
            !names.contains(&name("Nat.succ")),
            "quoted names receive fresh hygiene"
        );
    }
}

#[test]
fn empty_quoted_sequences_follow_matches_null_for_the_null_atom() {
    use fln_syntax::source::SourceInfo;

    let mut file = grammar();
    declare(
        &mut file,
        r#"syntax (name := emptySequence) "emptySequence!" "[" term,* "]" : term"#,
    )
    .unwrap();
    declare(&mut file, "macro_rules | `(emptySequence![]) => `(11)").unwrap();
    let rule = file
        .rules()
        .find_map(|(kind, rule)| (kind == &name("emptySequence")).then_some(rule))
        .unwrap();
    let atom = |text: &str| Syntax::atom(SourceInfo::None, text);
    for (sequence, matches) in [
        (Syntax::node(name("null"), vec![]), true),
        (atom("null"), true),
        (Syntax::Missing, false),
        (Syntax::node(name("null"), vec![Syntax::Missing]), false),
    ] {
        assert_eq!(
            rule.expand_root(
                &Syntax::node(
                    name("emptySequence"),
                    vec![Syntax::Missing, Syntax::Missing, sequence, Syntax::Missing],
                ),
                &name("Probe"),
                1,
                SourceInfo::None,
            ),
            Ok(matches.then(|| Syntax::node(name("num"), vec![atom("11")]))),
        );
    }
}

#[test]
fn grammar_snapshot_keeps_rules_and_hygiene_independent_of_cached_views() {
    let mut file = grammar();
    declare(&mut file, "syntax \"snapshot! \" term : term").unwrap();
    declare(&mut file, "macro_rules | `(snapshot! $x) => `(older)").unwrap();
    let active = file.grammar();
    let parsed = with_grammar(&active, || {
        parse_source_command(b"def answer := snapshot! supplied")
    })
    .unwrap();
    let snapshot = file.clone();
    let before = snapshot.export_native().unwrap();
    declare(&mut file, "macro_rules | `(snapshot! $x) => `(newer)").unwrap();
    file.reserve_macro_scopes_through(40).unwrap();
    assert_eq!(snapshot.export_native().unwrap(), before);
    let restored = with_grammar(&snapshot.grammar(), || {
        fln_parse::extensions::expand_active(parsed.syntax())
    })
    .unwrap()
    .unwrap();
    let names = identifiers(&restored);
    let older = names
        .iter()
        .find(|value| value.erase_macro_scopes() == name("older"))
        .expect("the snapshot retains the previous registration");
    assert_eq!(
        fln_syntax::hygiene::extract_macro_scopes(older)
            .unwrap()
            .scopes,
        vec![1],
        "a rebuilt cached expander uses the snapshot's own counter"
    );
    let current = expanded(&mut file, "def answer := snapshot! supplied");
    let names = identifiers(&current);
    let newer = names
        .iter()
        .find(|value| value.erase_macro_scopes() == name("newer"))
        .expect("the original grammar retains its new registration");
    assert_eq!(
        fln_syntax::hygiene::extract_macro_scopes(newer)
            .unwrap()
            .scopes,
        vec![41],
        "expanding the snapshot does not consume the original's next scope"
    );
    // Restoring the saved file resumes after its own completed expansion.
    file = snapshot;
    let restored = expanded(&mut file, "def answer := snapshot! supplied");
    let older = identifiers(&restored)
        .into_iter()
        .find(|value| value.erase_macro_scopes() == name("older"))
        .unwrap();
    assert_eq!(
        fln_syntax::hygiene::extract_macro_scopes(&older)
            .unwrap()
            .scopes,
        vec![2]
    );
}

#[test]
fn returning_captures_preserves_their_names_without_fresh_hygiene() {
    for body in [
        "return x",
        "pure x",
        "Pure.pure x",
        "do return x",
        "do pure x",
        "do { let y := x; let z := y; return z }",
        "let y := x; return y",
        "do { let y ← (do { return x }); return y }",
    ] {
        let mut file = grammar();
        declare(
            &mut file,
            &format!("macro \"pass! \" x:term : term => {body}"),
        )
        .unwrap();
        let tree = expanded(&mut file, "def answer := pass! supplied");
        assert!(
            identifiers(&tree).contains(&name("supplied")),
            "{body}: {tree:?}"
        );
    }
}

#[test]
fn monadic_quotation_binds_compose_and_aliases_keep_lexical_scope() {
    let mut file = grammar();
    declare(
        &mut file,
        r#"macro "compose! " x:term : term => do {
            let saved := x;
            let q ← `(Nat.add $x 1);
            let x ← (do { let saved := q; return saved });
            let action := `(Nat.add $x $saved);
            action
        }"#,
    )
    .unwrap();
    let tree = expanded(&mut file, "def answer := compose! supplied");
    let names = identifiers(&tree);
    assert_eq!(names.iter().filter(|n| **n == name("supplied")).count(), 2);
    let additions: Vec<_> = names
        .iter()
        .filter(|n| n.erase_macro_scopes() == name("Nat.add"))
        .collect();
    assert_eq!(additions.len(), 2, "{tree:?}");
    assert_eq!(
        additions[0], additions[1],
        "quotations share the invocation scope"
    );
    assert_ne!(*additions[0], name("Nat.add"));
}

#[test]
fn pure_construction_replays_across_module_boundaries_and_rule_fallbacks() {
    let mut producer = grammar();
    declare(&mut producer, "syntax \"choose! \" term : term").unwrap();
    declare(
        &mut producer,
        "macro_rules | `(choose! $x) => do { let result := x; return result }",
    )
    .unwrap();
    declare(
        &mut producer,
        "macro_rules | `(choose! 0) => do { let result ← `(42); return result }",
    )
    .unwrap();
    let exported = producer.export_native().unwrap();
    let mut consumer = grammar();
    consumer.import_native(&exported).unwrap();
    let tree = expanded(&mut consumer, "def result := choose! supplied");
    assert!(identifiers(&tree).contains(&name("supplied")));
    let tree = expanded(&mut consumer, "def result := choose! 0");
    assert!(format!("{tree:?}").contains("42"));
    assert!(consumer.export_native().unwrap().is_empty());
}

#[test]
fn throwing_a_matched_clause_skips_its_registration_and_uses_an_older_macro() {
    let mut file = grammar();
    declare(&mut file, "syntax \"choose! \" term : term").unwrap();
    declare(&mut file, "macro_rules | `(choose! $x) => `(older)").unwrap();
    declare(
        &mut file,
        "macro_rules | `(choose! 0) => Macro.throwUnsupported | `(choose! $x) => `(newer)",
    )
    .unwrap();
    let tree = expanded(&mut file, "def answer := choose! 0");
    let names = identifiers(&tree);
    let older = names
        .iter()
        .find(|value| value.erase_macro_scopes() == name("older"))
        .expect("throwing exits the newer registration, including its wildcard clause");
    assert_eq!(
        fln_syntax::hygiene::extract_macro_scopes(older)
            .unwrap()
            .scopes,
        [2],
        "the throwing invocation and the older invocation use separate scopes"
    );
    assert!(
        !names
            .iter()
            .any(|value| value.erase_macro_scopes() == name("newer"))
    );
    let tree = expanded(&mut file, "def answer := choose! 1");
    assert!(
        identifiers(&tree)
            .iter()
            .any(|value| value.erase_macro_scopes() == name("newer"))
    );
    // An unrestricted final term includes the equality. Only a bounded call
    // presents the literal zero to the throwing clause; the surrounding
    // equality must survive that fallback rather than become its operand.
    for (source, expected, keeps_original) in [
        ("def answer := choose! 0 = original", "newer", false),
        ("def answer := (choose! 0) = original", "older", true),
        ("def answer := (choose! 1) = original", "newer", true),
    ] {
        let tree = expanded(&mut file, source);
        let names: Vec<_> = identifiers(&tree)
            .iter()
            .map(Name::erase_macro_scopes)
            .collect();
        assert!(names.contains(&name(expected)), "{source}: {tree:?}");
        assert_eq!(
            names.contains(&name("original")),
            keeps_original,
            "{source}: {tree:?}"
        );
    }
}

#[test]
fn throwing_actions_and_immutable_aliases_survive_native_module_replay() {
    for body in [
        "Macro.throwUnsupported",
        "do Lean.Macro.throwUnsupported",
        "let action := Macro.throwUnsupported; action",
        "do { let action := Macro.throwUnsupported; action }",
        "do { let saved ← `(ignored); Macro.throwUnsupported; return saved }",
        "do { (do Macro.throwUnsupported); return x }",
    ] {
        let mut producer = grammar();
        declare(&mut producer, "syntax \"pass! \" term : term").unwrap();
        declare(&mut producer, "macro_rules | `(pass! $x) => return x").unwrap();
        declare(
            &mut producer,
            &format!("macro_rules | `(pass! $x) => {body}"),
        )
        .unwrap();
        let exported = producer.export_native().unwrap();
        let head = exported.rules.values().next().unwrap();
        assert!(head.throws_unsupported, "{body}");
        assert_eq!(head.rhs, Syntax::Missing, "{body}");
        let mut consumer = grammar();
        consumer.import_native(&exported).unwrap();
        let tree = expanded(&mut consumer, "def answer := pass! supplied");
        assert!(
            identifiers(&tree).contains(&name("supplied")),
            "{body}: {tree:?}"
        );
        assert!(consumer.export_native().unwrap().is_empty());

        let mut malformed = exported.clone();
        std::sync::Arc::make_mut(malformed.rules.values_mut().next().unwrap()).rhs =
            Syntax::atom(fln_syntax::source::SourceInfo::None, "unchecked");
        let mut retry = grammar();
        assert!(retry.import_native(&malformed).is_err());
        assert!(retry.declared().is_empty());
        assert!(retry.rules().next().is_none());
        retry.import_native(&exported).unwrap();
    }
}

#[test]
fn direct_argument_match_keeps_the_inner_capture_across_export() {
    let mut file = grammar();
    let source = r#"macro "unpack! " x:term : term =>
  match x with
  | `(($y)) => `($y)
  | _ => Macro.throwUnsupported"#;
    declare(&mut file, source).unwrap();
    let parsed = with_grammar(&file.grammar(), || parse_source_command(source.as_bytes())).unwrap();
    file.macro_command_requirements(parsed.syntax(), &builtin)
        .unwrap();
    let exported = file.export_native().unwrap();
    let mut consumer = grammar();
    consumer.import_native(&exported).unwrap();
    for grammar in [&mut file, &mut consumer] {
        let result = expanded(grammar, "def answer := unpack! (supplied)");
        assert!(identifiers(&result).contains(&name("supplied")));
        let input = with_grammar(&grammar.grammar(), || {
            parse_source_command(b"def answer := unpack! bare")
        })
        .unwrap();
        assert_eq!(
            grammar.expand(input.syntax()),
            Err("no matching quoted macro rule")
        );
    }
}

#[test]
fn direct_argument_match_needs_a_real_unsupported_fallback_and_one_bound_subject() {
    let source = r#"macro "branch! " x:term : term =>
  match x with
  | `(($y)) => `($y)
  | _ => Macro.throwUnsupported"#;
    for (input, resolved) in [
        (source.to_owned(), false),
        (source.replace("match x", "match foreign"), true),
        (source.replace("Macro.throwUnsupported", "`(0)"), true),
        (source.replace("| _ =>", "| `(0) =>"), true),
        (source.replace("=> `($y)", "=> `($unknown)"), true),
    ] {
        let mut file = grammar();
        let parsed =
            with_grammar(&file.grammar(), || parse_source_command(input.as_bytes())).unwrap();
        let resolve = |name: &Name| if resolved { builtin(name) } else { None };
        assert!(
            file.macro_command_requirements(parsed.syntax(), &resolve)
                .is_err(),
            "{input}"
        );
        let _ = file.declare_with_macro_builtins(parsed.syntax(), &resolve);
        assert!(file.rules().next().is_none(), "{input}");
    }
}

#[test]
fn all_throwing_macros_preserve_only_real_builtin_fallbacks() {
    let mut file = grammar();
    declare(
        &mut file,
        "macro \"blocked! \" x:term : term => Macro.throwUnsupported",
    )
    .unwrap();
    let parsed = with_grammar(&file.grammar(), || {
        parse_source_command(b"def answer := blocked! supplied")
    })
    .unwrap();
    assert_eq!(
        file.expand(parsed.syntax()),
        Err("no matching quoted macro rule")
    );

    let mut file = grammar();
    declare(
        &mut file,
        "macro_rules | `(num| 7) => Macro.throwUnsupported",
    )
    .unwrap();
    let parsed =
        with_grammar(&file.grammar(), || parse_source_command(b"def answer := 7")).unwrap();
    assert_eq!(file.expand(parsed.syntax()).unwrap(), *parsed.syntax());
}

#[test]
fn catch_all_throwing_atomic_rules_do_not_rewrite_generated_macro_declarations() {
    for category in ["num", "str", "ident"] {
        let mut file = grammar();
        declare(
            &mut file,
            &format!("macro_rules | `($x:{category}) => Macro.throwUnsupported"),
        )
        .unwrap();
        declare(&mut file, "macro \"pass! \" x:term : term => return x").unwrap();
        let tree = file
            .expand(
                with_grammar(&file.grammar(), || {
                    parse_source_command(b"def answer := pass! supplied")
                })
                .unwrap()
                .syntax(),
            )
            .unwrap();
        assert!(identifiers(&tree).contains(&name("supplied")));
    }
    let mut file = grammar();
    declare(&mut file, "macro_rules | `(num| 0) => `(1)").unwrap();
    declare(
        &mut file,
        "macro_rules | `($x:num) => Macro.throwUnsupported",
    )
    .unwrap();
    assert_eq!(
        declare(&mut file, "macro \"blocked! \" x:term : term => return x"),
        Err("syntax declarations under active atomic macro rules"),
        "a throwing registration cannot hide a real rewriting fallback"
    );
}

#[test]
fn local_throwing_registrations_expire_and_do_not_become_exports() {
    let mut file = grammar();
    declare(&mut file, "syntax \"pass! \" term : term").unwrap();
    declare(&mut file, "macro_rules | `(pass! $x) => return x").unwrap();
    let exported = file.export_native().unwrap();
    file.apply(
        &fln_parse::command_scope::parse(b"section")
            .unwrap()
            .unwrap(),
    );
    declare(
        &mut file,
        "local macro_rules | `(pass! $x) => Macro.throwUnsupported",
    )
    .unwrap();
    assert_eq!(file.rules().next().unwrap().1.cases().count(), 2);
    assert_eq!(file.export_native().unwrap(), exported);
    let tree = expanded(&mut file, "def inside := pass! supplied");
    assert!(identifiers(&tree).contains(&name("supplied")));
    file.apply(&fln_parse::command_scope::parse(b"end").unwrap().unwrap());
    assert_eq!(file.rules().next().unwrap().1.cases().count(), 1);
    assert_eq!(file.export_native().unwrap(), exported);
}

#[test]
fn throwing_primitives_require_resolved_identity_and_respect_lexical_shadowing() {
    let mut file = grammar();
    let parsed = with_grammar(&file.grammar(), || {
        parse_source_command(b"macro \"blocked! \" : term => Macro.throwUnsupported")
    })
    .unwrap();
    file.declare_with_macro_builtins(parsed.syntax(), &|_| None)
        .unwrap();
    assert!(
        file.rules().next().is_none(),
        "a shadowing global is not the builtin"
    );
    for body in [
        "do { let throwUnsupported := x; throwUnsupported }",
        "do { let action := Macro.throwUnsupported; let action := x; action }",
        "do { Macro.throwUnsupported; return `(x) }",
    ] {
        let mut file = grammar();
        assert!(
            declare(
                &mut file,
                &format!("macro \"bad! \" x:term : term => {body}")
            )
            .is_err(),
            "{body}"
        );
        assert!(file.rules().next().is_none());
        assert!(file.declared().is_empty());
    }
    let mut file = grammar();
    let parsed = with_grammar(&file.grammar(), || {
        parse_source_command(b"macro \"alias!\" : term => resolvedAlias")
    })
    .unwrap();
    file.declare_with_macro_builtins(parsed.syntax(), &|candidate| {
        (*candidate == name("resolvedAlias")).then_some(MacroBuiltin::ThrowUnsupported)
    })
    .unwrap();
    assert!(file.rules().next().unwrap().1.throws_unsupported);
}

#[test]
fn monadic_and_capture_types_refuse_before_publishing_a_rule() {
    for declaration in [
        r#"macro "bad! " x:term : term => return `(Nat.add $x 1)"#,
        r#"macro "bad! " x:term : term => pure `(Nat.add $x 1)"#,
        r#"macro "bad! " x:term : term => do { let y ← x; return y }"#,
        r#"macro "bad! " x:term : term => do { let y := `(Nat.add $x 1); return y }"#,
        r#"macro "bad! " x:term : tactic => return x"#,
        r#"macro "bad! " xs:term,* : term => return xs"#,
        r#"macro "bad! " x:(term)? : term => return x"#,
        r#"macro "bad! " x:term : term => do { let y := `(Nat.add $x 1); `($y) }"#,
        r#"macro "bad! " x:term : term => do { let y ← `(Nat.add $x 1); `($y:ident) }"#,
    ] {
        let mut file = grammar();
        assert!(declare(&mut file, declaration).is_err(), "{declaration}");
        assert!(file.rules().next().is_none(), "{declaration}");
        assert!(file.declared().is_empty(), "{declaration}");
    }
}

#[test]
fn unsupported_effects_and_shadowed_pure_do_not_become_templates() {
    for body in [
        "do { let mut y := x; return y }",
        "do { let pure := x; pure x }",
        "do { let y ← unknownAction; return x }",
        "do { let y ← (do { let privateValue := x; return privateValue }); return privateValue }",
    ] {
        let mut file = grammar();
        declare(
            &mut file,
            &format!("macro \"blocked! \" x:term : term => {body}"),
        )
        .unwrap();
        assert!(file.rules().next().is_none(), "{body}");
    }
    let mut file = grammar();
    let parsed = with_grammar(&file.grammar(), || {
        parse_source_command(b"macro \"blocked! \" x:term : term => pure x")
    })
    .unwrap();
    file.declare_with_macro_builtins(parsed.syntax(), &|_| None)
        .unwrap();
    assert!(file.rules().next().is_none());
}

#[test]
fn captured_literal_kinds_can_return_as_terms_but_sequence_aliases_remain_sequences() {
    for category in ["ident", "num", "str"] {
        let mut file = grammar();
        declare(
            &mut file,
            &format!("macro \"literal! \" x:{category} : term => return x"),
        )
        .unwrap();
        let operand = match category {
            "ident" => "supplied",
            "num" => "42",
            _ => "\"hello\"",
        };
        expanded(&mut file, &format!("def answer := literal! {operand}"));
    }
    let mut file = grammar();
    declare(
        &mut file,
        r#"macro "list![" xs:term,* "]" : term => do {
            let ys := xs;
            `([$ys,*])
        }"#,
    )
    .unwrap();
    let tree = expanded(&mut file, "def answer := list![a, b]");
    let names = identifiers(&tree);
    assert!(names.contains(&name("a")) && names.contains(&name("b")));
}

#[test]
fn duplicating_construction_is_bounded_and_a_refusal_leaves_the_grammar_reusable() {
    let mut body = String::from("do { let a0 ← `(Nat.add $x $x); ");
    for index in 1..16 {
        body.push_str(&format!(
            "let a{index} ← `(Nat.add $a{} $a{}); ",
            index - 1,
            index - 1
        ));
    }
    body.push_str("return a15 }");
    let mut file = grammar();
    let refused = declare(
        &mut file,
        &format!("macro \"grow! \" x:term : term => {body}"),
    )
    .unwrap_err();
    assert!(refused.contains("budget"), "{refused}");
    assert!(file.rules().next().is_none());
    assert!(file.declared().is_empty());
    declare(
        &mut file,
        r#"macro "retry! " x:term : term => do { let y := x; return y }"#,
    )
    .unwrap();
    let tree = expanded(&mut file, "def answer := retry! supplied");
    assert!(identifiers(&tree).contains(&name("supplied")));

    // An oversized replacement must also leave an existing macro_rules chain
    // intact, rather than silently publishing an unsupported-rule barrier.
    declare(&mut file, r#"syntax "growRule! " term : term"#).unwrap();
    declare(&mut file, "macro_rules | `(growRule! $x) => return x").unwrap();
    let before = file.export_native().unwrap();
    let refused = declare(
        &mut file,
        &format!("macro_rules | `(growRule! $x) => {body}"),
    )
    .unwrap_err();
    assert!(refused.contains("budget"), "{refused}");
    assert_eq!(file.export_native().unwrap(), before);
    let tree = expanded(&mut file, "def stillUsable := growRule! supplied");
    assert!(identifiers(&tree).contains(&name("supplied")));
}
