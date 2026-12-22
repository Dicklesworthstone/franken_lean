use super::*;
use fln_parse::extensions::{FileGrammar, with_grammar};

fn rule(parser: &str, registration: &str) -> (Name, NotationRule) {
    let mut grammar = FileGrammar::new(false, &[], Some(name("ScalarRules")))
        .unwrap()
        .own_syntax_only();
    for source in [parser, registration] {
        let parsed = with_grammar(&grammar.grammar(), || {
            fln_parse::parse_source_command(source.as_bytes())
        })
        .unwrap_or_else(|error| panic!("{source}: {error:?}"));
        grammar
            .declare(parsed.syntax())
            .unwrap_or_else(|error| panic!("{source}: {error}"));
    }
    let mut result = grammar
        .rules()
        .next()
        .map(|(key, rule)| (key.clone(), rule.clone()))
        .expect("the supported source registration retains its program");
    let source: Arc<[u8]> = Arc::from(registration.as_bytes());
    result.1.source = Some(Arc::clone(&source));
    for case in &mut result.1.fallbacks {
        case.source = Some(Arc::clone(&source));
    }
    result
}

#[test]
fn scalar_rule_export_keeps_unannotated_and_pseudo_captures_unconditional() {
    for registration in [
        "macro_rules | `(probe! $x) => `(Nat.succ $x)",
        "macro_rules | `(probe! $x:term) => `(Nat.succ $x)",
        "macro_rules | `(probe! $_) => `(7)",
    ] {
        let (key, original) = rule(
            "syntax (name := probe) \"probe! \" term : term",
            registration,
        );
        let normalized = scalar_registration(&key, original.cases()).unwrap();
        assert!(normalized.pattern.is_none());
        assert_eq!(normalized.variables, original.variables);
        assert_eq!(normalized.rhs, original.rhs);
    }
    let (key, original) = rule(
        "syntax (name := make) \"make! \" ident \" := \" term : command",
        "macro_rules | `(command| make! $n := $x) => `(abbrev $n:ident : Nat := $x)",
    );
    let normalized = scalar_registration(&key, original.cases()).unwrap();
    assert_eq!(normalized.variables[0].0, vec![1]);
    assert_eq!(normalized.variables[1].0, vec![3]);
}

#[test]
fn scalar_rule_export_retains_concrete_guards_and_one_complete_registration() {
    let (key, mut original) = rule(
        "syntax (name := probe) \"probe! \" term : term",
        "macro_rules | `(probe! $x:num) => `(11) | `(probe! $x:ident) => `(22) | `(probe! $x:term) => `(33)",
    );
    let mut older = original.fallbacks[1].clone();
    older.starts_registration = true;
    original.fallbacks.push(older);
    let normalized = scalar_registration(&key, original.cases()).unwrap();
    assert_eq!(normalized.cases().count(), 3);
    assert!(normalized.pattern.is_some());
    assert!(normalized.fallbacks[0].pattern.is_some());
    assert!(normalized.fallbacks[1].pattern.is_none());
    assert!(
        normalized
            .fallbacks
            .iter()
            .all(|case| !case.starts_registration)
    );
    let definition = SourceMacroDefinition {
        module: name("ScalarRules"),
        key_module: name("ScalarRules"),
        declaration: name("ScalarRules.macroOwner"),
        key,
        scope: None,
        uses_scalar_coercions: false,
        uses_raw_coercions: true,
        rule: normalized,
    };
    let (program, used) = scalar_program(&definition, Limits::default()).unwrap();
    assert_eq!(
        program,
        vec![
            vec![ScalarGuard::CaptureKind {
                path: vec![1],
                kind: name("num")
            }],
            vec![ScalarGuard::CaptureKind {
                path: vec![1],
                kind: name("ident")
            }],
            vec![],
        ]
    );
    assert!(used.work > 0 && used.bytes > 0);
    assert!(
        scalar_program(
            &definition,
            Limits {
                max_nodes: used.work - 1,
                ..Limits::default()
            }
        )
        .is_err()
    );
    let mut invalid = definition.clone();
    Arc::make_mut(&mut invalid.rule).fallbacks[0].starts_registration = true;
    assert!(validate_shape(&invalid, Limits::default()).is_err());
    let mut invalid = definition;
    Arc::make_mut(&mut invalid.rule).fallbacks[1].source = None;
    assert!(validate_shape(&invalid, Limits::default()).is_err());
}

#[test]
fn whole_sequence_export_keeps_type_metadata_without_runtime_shape_guards() {
    for (parser, registration) in [
        (
            "syntax (name := repeated) \"repeated![\" (num)? \"]\" : term",
            "macro_rules | `(repeated![$(xs)?]) => `(repeated![$(xs)?])",
        ),
        (
            "syntax (name := repeated) \"repeated![\" term:max* \"]\" : term",
            "macro_rules | `(repeated![$xs*]) => `(Nat.add $xs*)",
        ),
        (
            "syntax (name := repeated) \"repeated![\" term,* \"]\" : term",
            "macro_rules | `(repeated![$xs,*]) => `([$xs,*])",
        ),
    ] {
        let (key, original) = rule(parser, registration);
        let normalized = scalar_registration(&key, original.cases()).unwrap();
        assert_eq!(normalized.pattern, original.pattern);
        assert_eq!(normalized.variables, original.variables);
        let definition = SourceMacroDefinition {
            module: name("ScalarRules"),
            key_module: name("ScalarRules"),
            declaration: name("ScalarRules.repeatedMacro"),
            key,
            scope: None,
            uses_scalar_coercions: false,
            uses_raw_coercions: true,
            rule: normalized,
        };
        let (program, used) = scalar_program(&definition, Limits::default()).unwrap();
        assert_eq!(program, vec![vec![]], "suffix capture is unconditional");
        for limits in [
            Limits {
                max_nodes: used.work - 1,
                ..Limits::default()
            },
            Limits {
                max_bytes: used.bytes - 1,
                ..Limits::default()
            },
            Limits {
                max_depth: 2,
                ..Limits::default()
            },
        ] {
            assert!(matches!(
                validate_shape(&definition, limits),
                Err(EngineExecutionError::SourceScopeLimit { .. })
            ));
        }
        let mut missing_pattern = definition;
        Arc::make_mut(&mut missing_pattern.rule).pattern = None;
        assert!(matches!(
            validate_shape(&missing_pattern, Limits::default()),
            Err(EngineExecutionError::NotImplemented { .. })
        ));
    }
}

#[test]
fn fixed_tail_sequence_export_checks_children_without_changing_capture_types() {
    for (parser, registration) in [
        (
            "syntax (name := repeated) \"repeated![\" num* \"]\" : term",
            "macro_rules | `(repeated![$xs:num*]) => `(repeated![$xs:num* 9])",
        ),
        (
            "syntax (name := repeated) \"repeated![\" num,* \"]\" : term",
            "macro_rules | `(repeated![$xs:num,*]) => `(repeated![$xs:num,*, 9])",
        ),
        (
            "syntax (name := repeated) \"repeated![\" sepBy(num, \";\") \"]\" : term",
            "macro_rules | `(repeated![$xs:num;*]) => `(repeated![$xs:num;*; 9])",
        ),
    ] {
        let (key, original) = rule(parser, registration);
        let normalized = scalar_registration(&key, original.cases()).unwrap();
        let definition = SourceMacroDefinition {
            module: name("ScalarRules"),
            key_module: name("ScalarRules"),
            declaration: name("ScalarRules.fixedTailMacro"),
            key,
            scope: None,
            uses_scalar_coercions: false,
            uses_raw_coercions: true,
            rule: normalized,
        };
        let (guards, used) = scalar_program(&definition, Limits::default()).unwrap();
        assert_eq!(guards, vec![vec![]]);
        for limits in [
            Limits {
                max_nodes: used.work - 1,
                ..Limits::default()
            },
            Limits {
                max_bytes: used.bytes - 1,
                ..Limits::default()
            },
        ] {
            assert!(matches!(
                validate_shape(&definition, limits),
                Err(EngineExecutionError::SourceScopeLimit { .. })
            ));
        }

        // A tail still passes the ordinary quotation validator. It cannot
        // smuggle a second raw-array splice, an untyped sequence as a scalar,
        // or malformed syntax behind the validated leading marker.
        for mutation in 0..3 {
            let mut changed = definition.clone();
            let rule = Arc::make_mut(&mut changed.rule);
            let variable = rule.variables[0].1.clone();
            let Syntax::Node { args, .. } = &mut rule.rhs else {
                panic!("quoted repeated node")
            };
            let Syntax::Node { args, .. } = &mut args[1] else {
                panic!("quoted repetition slot")
            };
            let bad = match mutation {
                0 => args[0].clone(),
                1 => Syntax::Ident {
                    info: fln_syntax::source::SourceInfo::None,
                    raw_val: Default::default(),
                    val: variable,
                    preresolved: Vec::new(),
                },
                2 => Syntax::Missing,
                _ => unreachable!(),
            };
            args.push(bad);
            assert!(
                matches!(
                    validate_shape(&changed, Limits::default()),
                    Err(EngineExecutionError::NotImplemented { .. })
                ),
                "tail mutation {mutation}: {registration}"
            );
        }
    }
}

#[test]
fn whole_sequence_export_refuses_changed_families_kinds_and_unproved_splices() {
    let (key, original) = rule(
        "syntax (name := repeated) \"repeated![\" term,* \"]\" : term",
        "macro_rules | `(repeated![$xs,*]) => `([$xs,*])",
    );
    let normalized = scalar_registration(&key, original.cases()).unwrap();
    let base = SourceMacroDefinition {
        module: name("ScalarRules"),
        key_module: name("ScalarRules"),
        declaration: name("ScalarRules.repeatedMacro"),
        key,
        scope: None,
        uses_scalar_coercions: false,
        uses_raw_coercions: true,
        rule: normalized,
    };
    validate_shape(&base, Limits::default()).unwrap();
    for mutation in 0..7 {
        let mut changed = base.clone();
        let rule = Arc::make_mut(&mut changed.rule);
        if mutation == 0 {
            rule.rhs = Syntax::Ident {
                info: fln_syntax::source::SourceInfo::None,
                raw_val: Default::default(),
                val: rule.variables[0].1.clone(),
                preresolved: Vec::new(),
            };
        } else if mutation == 1 {
            rule.variables[0].0[0] += 1;
        } else {
            let mut pending = vec![&mut rule.rhs];
            let (kind, args) = loop {
                let syntax = pending.pop().expect("the quote contains a suffix splice");
                if let Syntax::Node { kind, args, .. } = syntax {
                    if kind.leaf_view() == LeafView::Str("antiquot_suffix_splice") {
                        break (kind, args);
                    }
                    pending.extend(args);
                }
            };
            match mutation {
                2 => {
                    *kind = name("many.antiquot_suffix_splice");
                    args[1] = Syntax::atom(fln_syntax::source::SourceInfo::None, "*");
                }
                3 => args[1] = Syntax::atom(fln_syntax::source::SourceInfo::None, ";*"),
                4 => {
                    let Syntax::Node { kind, .. } = &mut args[0] else {
                        unreachable!()
                    };
                    *kind = name("ident.antiquot");
                }
                5 => args.push(Syntax::Missing),
                6 => {
                    *kind = name("optional.antiquot_suffix_splice");
                    args[1] = Syntax::atom(fln_syntax::source::SourceInfo::None, "?");
                }
                _ => unreachable!(),
            }
        }
        assert!(
            matches!(
                validate_shape(&changed, Limits::default()),
                Err(EngineExecutionError::NotImplemented { .. })
            ),
            "mutation {mutation}"
        );
    }

    for registration in [
        "macro_rules | `(repeated![$xs,*]) => `([0, $xs,*])",
        "macro_rules | `(repeated![$xs,*, 9]) => `([$xs,*])",
        "macro_rules | `(repeated![$xs,*]) => `([$[$xs],*])",
        "macro_rules | `(repeated![$xs,*]) => `([$[Nat.succ $xs],*])",
    ] {
        let (_, rule) = rule(
            "syntax (name := repeated) \"repeated![\" term,* \"]\" : term",
            registration,
        );
        let changed = SourceMacroDefinition {
            rule: Arc::new(rule),
            ..base.clone()
        };
        assert!(
            matches!(
                validate_shape(&changed, Limits::default()),
                Err(EngineExecutionError::NotImplemented { .. })
            ),
            "{registration}"
        );
    }
}

#[test]
fn scalar_rule_export_retains_nested_literal_identifier_and_null_patterns() {
    for (registration, expected) in [
        (
            "macro_rules | `(probe! 3) => `(7)",
            vec![ScalarGuard::Literal {
                path: vec![1],
                kind: name("num"),
                value: "3".into(),
            }],
        ),
        (
            "macro_rules | `(probe! Nat.zero) => `(7)",
            vec![ScalarGuard::Ident {
                path: vec![1],
                value: name("Nat.zero"),
            }],
        ),
        (
            "macro_rules | `(probe! ($x)) => `(Nat.succ $x)",
            vec![
                ScalarGuard::Kind {
                    path: vec![1],
                    kind: name("Lean.Parser.Term.paren"),
                },
                ScalarGuard::Kind {
                    path: vec![1, 0],
                    kind: name("Lean.Parser.Term.hygienicLParen"),
                },
                ScalarGuard::Kind {
                    path: vec![1, 0, 1],
                    kind: name("hygieneInfo"),
                },
                ScalarGuard::Ident {
                    path: vec![1, 0, 1, 0],
                    value: Name::anonymous(),
                },
            ],
        ),
    ] {
        let (key, original) = rule(
            "syntax (name := probe) \"probe! \" term : term",
            registration,
        );
        let normalized = scalar_registration(&key, original.cases()).unwrap();
        assert_eq!(normalized.pattern, original.pattern, "{registration}");
        assert_eq!(normalized.variables, original.variables, "{registration}");
        let program = scalar_guards(
            &key,
            &normalized,
            &mut Usage { work: 0, bytes: 0 },
            Limits::default(),
        )
        .unwrap();
        assert_eq!(program, expected, "{registration}");
    }
    let (key, original) = rule(
        "syntax (name := branch) \"branch! \" (\"left\" <|> \"right\") term : term",
        "macro_rules | `(branch! left $x) => `(Nat.succ $x)",
    );
    let normalized = scalar_registration(&key, original.cases()).unwrap();
    assert!(matches!(
        scalar_guards(&key, &normalized, &mut Usage { work: 0, bytes: 0 }, Limits::default())
            .unwrap().as_slice(),
        [ScalarGuard::Kind { path, kind }] if path == &[1] && *kind == name("token.left")
    ));
    let (key, original) = rule(
        "syntax (name := optionalProbe) \"optional!\" (\"with \" term)? : term",
        "macro_rules | `(optional! with $x) => `(Nat.succ $x)",
    );
    let normalized = scalar_registration(&key, original.cases()).unwrap();
    assert_eq!(normalized.variables[0].0, vec![1, 1]);
    assert!(matches!(
        scalar_guards(&key, &normalized, &mut Usage { work: 0, bytes: 0 }, Limits::default())
            .unwrap().as_slice(),
        [ScalarGuard::Null { path, arity: 2 }] if path == &[1]
    ));
}

#[test]
fn indented_tactic_splice_exports_a_separated_array() {
    let (key, original) = rule(
        "syntax (name := probe) \"probe! \" term : term",
        "macro_rules | `(probe! (by $tacs*)) => `(by $tacs*)",
    );
    let normalized = scalar_registration(&key, original.cases()).unwrap();
    let program = pattern_program(
        &key,
        &normalized,
        &mut Usage { work: 0, bytes: 0 },
        Limits::default(),
    )
    .unwrap();
    let [(_, variable)] = normalized.variables.as_slice() else {
        panic!("expected the single tactic sequence capture");
    };
    assert_eq!(
        program.sequences[variable].family,
        sequences::SequenceFamily::Separated(String::new())
    );
}

#[test]
fn scalar_rule_export_does_not_erase_unsupported_pattern_structure() {
    for registration in [
        "macro_rules | `(probe! [$xs,*]) => `([$xs,*])",
        "macro_rules | `(probe! $x) => `(7) | `(probe! [$ys,*]) => `([$ys,*])",
    ] {
        let (key, original) = rule(
            "syntax (name := probe) \"probe! \" term : term",
            registration,
        );
        // A whole separated sequence is supported, including inside a
        // guarded list pattern in a fallback. It must never become a scalar.
        let normalized = scalar_registration(&key, original.cases()).unwrap();
        assert_eq!(normalized.fallbacks.len(), original.fallbacks.len());
        let case = normalized.cases().last().unwrap();
        let source = original.cases().last().unwrap();
        assert_eq!(case.pattern, source.pattern);
        assert_eq!(case.variables, source.variables);
        let [(path, variable)] = case.variables.as_slice() else {
            panic!("one sequence capture in {registration}");
        };
        assert_eq!(path, &[1, 1]);
        let program = pattern_program(
            &key,
            case,
            &mut Usage { work: 0, bytes: 0 },
            Limits::default(),
        )
        .unwrap();
        assert!(matches!(
            program.guards.as_slice(),
            [ScalarGuard::Kind { path, kind }] if path == &[1] && *kind == name("term[_]")
        ));
        assert_eq!(
            program.sequences[variable].family,
            sequences::SequenceFamily::Separated(",".into())
        );

        // A fixed suffix after the pattern splice would require slice
        // matching. Refuse the entire registration, even in a later clause.
        let mut malformed = original;
        let clause = if malformed.fallbacks.is_empty() {
            &mut malformed
        } else {
            malformed.fallbacks.last_mut().unwrap()
        };
        let mut slot = clause.pattern.as_mut().unwrap();
        for &index in path {
            let Syntax::Node { args, .. } = slot else {
                panic!("the list capture has a structural path");
            };
            slot = &mut args[index];
        }
        let Syntax::Node { args, .. } = slot else {
            panic!("a whole sequence occupies a null node");
        };
        args.push(Syntax::atom(fln_syntax::source::SourceInfo::None, ","));
        args.push(Syntax::node(
            name("num"),
            vec![Syntax::atom(fln_syntax::source::SourceInfo::None, "7")],
        ));
        assert!(matches!(
            scalar_registration(&key, malformed.cases()),
            Err(EngineExecutionError::NotImplemented {
                feature: "an exported macro_rules pattern with repetition or escaped antiquotation",
            })
        ));
    }
    let (key, mut original) = rule(
        "syntax (name := binder) \"binder! \" term : term",
        "macro_rules | `(binder! $x) => `(7)",
    );
    let Syntax::Node { args, .. } = original.pattern.as_mut().unwrap() else {
        panic!("quoted scalar pattern")
    };
    let mut identifier = args[1].clone();
    let mut hole = identifier.clone();
    let Syntax::Node { kind, .. } = &mut identifier else {
        panic!("named scalar capture")
    };
    *kind = name("ident.antiquot");
    let Syntax::Node { kind, .. } = &mut hole else {
        panic!("named scalar capture")
    };
    *kind = name("Lean.Parser.Term.hole.antiquot");
    args[1] = Syntax::node(name("choice"), vec![identifier, hole]);
    assert!(matches!(
        scalar_registration(&key, original.cases()),
        Err(EngineExecutionError::NotImplemented {
            feature: "an exported macro_rules capture with multiple syntax kinds",
        })
    ));
}

#[test]
fn guarded_pattern_metadata_is_bounded_without_changing_annotation_semantics() {
    use fln_syntax::source::SourceInfo;
    let (key, original) = rule(
        "syntax (name := probe) \"probe! \" term : term",
        "macro_rules | `(probe! $x:num) => `(11)",
    );
    let mut baseline = Usage { work: 0, bytes: 0 };
    let guards = scalar_guards(&key, &original, &mut baseline, Limits::default()).unwrap();
    for padding in [
        vec![Syntax::atom(SourceInfo::None, "ignored".repeat(256))],
        vec![Syntax::Missing; 256],
    ] {
        let mut changed = original.clone();
        let Syntax::Node { args, .. } = changed.pattern.as_mut().unwrap() else {
            panic!("pattern")
        };
        let Syntax::Node { args, .. } = &mut args[1] else {
            panic!("capture")
        };
        args[3] = Syntax::node(name("antiquotName"), padding);
        let mut used = Usage { work: 0, bytes: 0 };
        assert_eq!(
            scalar_guards(&key, &changed, &mut used, Limits::default()).unwrap(),
            guards
        );
        let limited = if used.bytes > baseline.bytes {
            Limits {
                max_bytes: baseline.bytes,
                ..Limits::default()
            }
        } else {
            Limits {
                max_nodes: baseline.work,
                ..Limits::default()
            }
        };
        assert!(matches!(
            scalar_guards(&key, &changed, &mut Usage { work: 0, bytes: 0 }, limited),
            Err(EngineExecutionError::SourceScopeLimit { .. })
        ));
    }
    let mut deep = original;
    let Syntax::Node { args, .. } = deep.pattern.as_mut().unwrap() else {
        panic!("pattern")
    };
    let Syntax::Node { args, .. } = &mut args[1] else {
        panic!("capture")
    };
    let mut metadata = Syntax::Missing;
    for _ in 0..Limits::default().max_depth {
        metadata = Syntax::node(name("ignored"), vec![metadata]);
    }
    args[3] = Syntax::node(name("antiquotName"), vec![metadata]);
    assert!(matches!(
        scalar_guards(
            &key,
            &deep,
            &mut Usage { work: 0, bytes: 0 },
            Limits::default()
        ),
        Err(EngineExecutionError::SourceScopeLimit { .. })
    ));
}

#[test]
fn checked_scoped_macro_program_replays_and_expands_all_clauses() {
    use crate::source_check::grammar::{Resolution, SourceGrammar};
    use crate::{Budget, EngineAdmissionLimits, KVMap};
    use fln_elab::source::scope::SourceScope;
    use fln_syntax::source::SourceInfo;
    const STACK: usize = 128 << 20;
    std::thread::Builder::new().stack_size(STACK).spawn(|| {
        let Some(base) = super::coercions::kinds_tests::notation_fixture() else { return; };
        let mut engine = base.clone();
        let module = name("ReplayModule");
        let imports = [name("Init.Notation")];
        let mut library = SourceGrammar::for_engine_with_header(&engine, Some(&module), true, true, &imports).unwrap();
        let control = |text: &str| fln_parse::command_scope::parse(text.as_bytes()).unwrap().unwrap();
        library.observe(&control("namespace Replay"));
        let scope = SourceScope {
            source_module: Some(module.clone()), private_module: Some(module),
            namespace: name("Replay"), public_declarations: true,
            ..SourceScope::default()
        };
        for command in [
            "syntax (name := replayed) \"replayed! \" term : term",
            "scoped macro_rules | `(replayed! $_x:num) => `(11) | `(replayed! $_x:term) => `(22)",
        ] {
            assert!(library.declare_checked(&engine, command.as_bytes(),
                |symbol| Resolution::Global(symbol.clone()),
                |symbol| engine.environment().contains(symbol)).unwrap());
            engine = library.admit_parser(&engine, &KVMap::new(),
                EngineAdmissionLimits::new(Budget::for_stack_bytes(STACK)), &scope)
                .unwrap().into_complete().unwrap().unwrap().engine;
        }
        library.observe(&control("end Replay"));
        let recorded = library.record(engine.environment()).unwrap();
        let [producer] = library.own_macros.as_slice() else {
            panic!("one checked macro with two clauses")
        };
        let height = producer_height(&recorded, producer).unwrap();
        validate_imported(producer, height, &recorded, Limits::default()).unwrap();
        let mut changed = producer.clone();
        assert_eq!(changed.rule.fallbacks.len(), 1);
        Arc::make_mut(&mut changed.rule).fallbacks.clear();
        for (candidate, hint) in [(producer, height + 1), (&changed, height)] {
            assert!(matches!(
                validate_imported(candidate, hint, &recorded, Limits::default()),
                Err(EngineExecutionError::NotImplemented {
                    feature: "a source macro journal differs from its checked producer"
                })
            ));
        }
        let mut loaded = SourceGrammar::for_environment_with_header(&recorded,
            Some(&name("Consumer")), true, true, &imports).unwrap();
        let key = name("Replay.replayed");
        assert!(!loaded.file.active_template_rules().contains_key(&key));
        loaded.observe(&control("open scoped Replay"));
        let active = loaded.file.active_template_rules();
        let replayed = active.get(&key).expect("scope activates the imported checked registration");
        let numeral = Syntax::node(name("num"), vec![Syntax::atom(SourceInfo::None, "7")]);
        let identifier = Syntax::Ident { info: SourceInfo::None, raw_val: Default::default(),
            val: name("Nat.zero"), preresolved: Vec::new() };
        for (argument, expected) in [(numeral, "11"), (identifier, "22")] {
            let input = Syntax::node(key.clone(), vec![Syntax::atom(SourceInfo::None, "replayed!"), argument]);
            let result = replayed.expand_root(&input, &name("Consumer"), 1, SourceInfo::None).unwrap().unwrap();
            assert!(matches!(&result, Syntax::Node { kind, args, .. } if *kind == name("num")
                && matches!(args.as_slice(), [Syntax::Atom { val, .. }] if val == expected)), "{result:?}");
        }
    }).unwrap().join().unwrap();
}
