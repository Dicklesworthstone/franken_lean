//! Real source syntax declarations use the pin-extracted builtin combinators.
#![forbid(unsafe_code)]

use fln_core::name::Name;
use fln_parse::command_scope::ScopeCommand;
use fln_parse::extensions::{FileGrammar, ImportedSyntaxEntry, ImportedSyntaxModule, with_grammar};
use fln_parse::{DefinitionParseError, parse_definition, parse_source_command};
use fln_syntax::tree::Syntax;

const EXECUTABLE_FIXTURE: &str = include_str!("fixtures/native_generated_aliases.lean");

fn name(text: &str) -> Name {
    Name::from_components(text.split('.'))
}

fn declare(file: &mut FileGrammar, source: &str) {
    let parsed = with_grammar(&file.grammar(), || parse_source_command(source.as_bytes()))
        .unwrap_or_else(|error| panic!("{source}: {error}"));
    file.declare(parsed.syntax())
        .unwrap_or_else(|error| panic!("{source}: {error}"));
}

fn grammar(declarations: &[&str]) -> FileGrammar {
    let mut file = FileGrammar::new(false, &[], Some(name("GeneratedAliases")))
        .unwrap()
        .own_syntax_only();
    for declaration in declarations {
        declare(&mut file, declaration);
    }
    file
}

fn parse(file: &FileGrammar, source: &str) -> Result<Syntax, DefinitionParseError> {
    with_grammar(&file.grammar(), || parse_source_command(source.as_bytes()))
        .map(|command| command.syntax().clone())
}

fn nodes<'a>(syntax: &'a Syntax, expected: &str) -> Vec<&'a Syntax> {
    let expected = name(expected);
    let mut found = Vec::new();
    let mut pending = vec![syntax];
    while let Some(syntax) = pending.pop() {
        if let Syntax::Node { kind, args, .. } = syntax {
            if *kind == expected {
                found.push(syntax);
            }
            pending.extend(args.iter().rev());
        }
    }
    found
}

#[test]
fn bracketed_binder_alias_composes_with_live_term_macros_and_keeps_source_spans() {
    let file = grammar(&[
        "syntax \"bindfun \" bracketedBinder \" => \" term : term",
        "macro_rules | `(bindfun ($n:ident : $ty:term) => $body) => `(fun ($n : $ty) => $body)",
    ]);
    let source = "/- lead -/\r\ndef composed : Nat := (bindfun (n /- type -/ : Nat) => n) 42\r\n";
    let parsed = with_grammar(&file.grammar(), || parse_definition(source.as_bytes())).unwrap();
    assert_eq!(parsed.reconstruct_original(), source.as_bytes());
    assert_eq!(
        parsed.reconstruct_normalized().unwrap(),
        source.replace("\r\n", "\n").as_bytes()
    );
    assert_eq!(
        nodes(parsed.syntax(), "Lean.Parser.Term.explicitBinder").len(),
        1
    );
    let expanded = with_grammar(&file.grammar(), || parsed.expanded()).unwrap();
    assert_eq!(nodes(expanded.syntax(), "Lean.Parser.Term.fun").len(), 1);
}

#[test]
fn declaration_signature_and_do_sequence_aliases_produce_canonical_syntax() {
    let file = grammar(&[
        "syntax (name := sigProbe) \"sigProbe \" ident optDeclSig \" complete\" : command",
        "syntax (name := sequenceProbe) \"sequenceProbe \" doSeq \" finish\" : term",
    ]);
    let signature = parse(&file, "sigProbe generated (x : Nat) : Nat complete").unwrap();
    assert_eq!(nodes(&signature, "Lean.Parser.Command.optDeclSig").len(), 1);
    assert_eq!(
        nodes(&signature, "Lean.Parser.Term.explicitBinder").len(),
        1
    );
    let sequence = parse(&file, "def q := sequenceProbe\n  pure 23\nfinish").unwrap();
    assert_eq!(nodes(&sequence, "Lean.Parser.Term.doSeqIndent").len(), 1);
    assert!(parse(&file, "def q := sequenceProbe\n  pure 23\n pure 42\nfinish").is_err());
}

#[test]
fn generated_builtin_operands_use_current_scoped_user_syntax_and_priority() {
    let mut file =
        grammar(&["syntax (name := signature) \"signature \" declSig \" done\" : command"]);
    file.apply(&ScopeCommand::Namespace(name("ScopedType")));
    declare(
        &mut file,
        "scoped syntax (name := lower) (priority := 900) \"⊙\" : term",
    );
    declare(
        &mut file,
        "scoped syntax (name := higher) (priority := 1100) \"⊙\" : term",
    );
    let active = parse(&file, "signature : ⊙ done").unwrap();
    assert_eq!(nodes(&active, "ScopedType.higher").len(), 1);
    assert!(nodes(&active, "ScopedType.lower").is_empty());
    file.apply(&ScopeCommand::End(Some(name("ScopedType"))));
    assert!(parse(&file, "signature : ⊙ done").is_err());
    file.apply(&ScopeCommand::OpenScoped(vec![name("ScopedType")]));
    let reopened = parse(&file, "signature : ⊙ done").unwrap();
    assert_eq!(nodes(&reopened, "ScopedType.higher").len(), 1);
}

#[test]
fn consuming_errors_refuse_but_declared_alternatives_and_atomic_can_backtrack() {
    let file = grammar(&[
        "syntax (name := binder) \"bound \" optional(bracketedBinder) \" done\" : command",
    ]);
    assert!(parse(&file, "bound done").is_ok());
    assert!(parse(&file, "bound (x : Nat) done").is_ok());
    assert!(parse(&file, "bound (x :) done").is_err());
    assert!(parse(&file, "bound (x : Nat done").is_err());

    let file = grammar(&[
        "syntax (name := binder) \"bound \" optional(bracketedBinder) \" done\" : command",
        "syntax (name := fallback) \"bound \" \"(\" ident \":\" \")\" \" done\" : command",
    ]);
    let accepted = parse(&file, "bound (x :) done").unwrap();
    assert_eq!(accepted.kind(), Some(&name("fallback")));

    let atomic = grammar(&[
        "syntax (name := atomicBinder) \"trial \" orelse(atomic(bracketedBinder), (\"(\" ident \":\" \")\")) \" done\" : command",
    ]);
    assert!(parse(&atomic, "trial (x :) done").is_ok());
    let committed = grammar(&[
        "syntax (name := committedBinder) \"trial \" orelse(bracketedBinder, (\"(\" ident \":\" \")\")) \" done\" : command",
    ]);
    assert!(parse(&committed, "trial (x :) done").is_err());
}

const ARTIFACT_COMBINATORS: &[&str] = &[
    "syntax (name := Library.atomicChoice) \"atomic!\" (atomic(\"a\" \"b\") <|> (\"a\" \"c\")) \"done!\" : term",
    "syntax (name := Library.committedChoice) \"commit!\" ((\"a\" \"b\") <|> (\"a\" \"c\")) \"done!\" : term",
    "syntax (name := Library.atomicOptional) \"maybe!\" optional(atomic(\"a\" \"b\")) \"a\" \"c\" \"done!\" : term",
    "syntax (name := Library.committedOptional) \"must!\" optional(\"a\" \"b\") \"a\" \"c\" \"done!\" : term",
    "syntax (name := Library.atomicMany) \"repeat!\" many(atomic(\"a\" \"b\")) \"a\" \"c\" \"done!\" : term",
    "syntax (name := Library.committedMany) \"repeatMust!\" many(\"a\" \"b\") \"a\" \"c\" \"done!\" : term",
    "syntax (name := Library.indented) \"indent!\" withPosition(\"start\" colGt ident) \"done!\" : term",
    "syntax (name := Library.unrestricted) \"loose!\" withoutPosition(term) \"done!\" : term",
    "syntax (name := Library.nested) \"nest!\" withPosition(\"start\" withoutPosition(\"(\" term \")\") colGt ident) \"done!\" : term",
    "syntax (name := Library.peek) \"peek!\" lookahead(\"go\") \"go\" ident \"done!\" : term",
    "syntax (name := Library.spacing) \"spacing!\" ws ident linebreak ident \"done!\" : term",
    "syntax (name := Library.ignored) \"ignore!\" patternIgnore(\"go\") ident \"done!\" : term",
];

const ARTIFACT_COMBINATOR_CASES: &[(&str, bool)] = &[
    ("def x := atomic! a c done!", true),
    ("def x := atomic! a b done!", true),
    ("def x := commit! a c done!", false),
    ("def x := commit! a b done!", true),
    ("def x := maybe! a c done!", true),
    ("def x := maybe! a b a c done!", true),
    ("def x := must! a c done!", false),
    ("def x := must! a b a c done!", true),
    ("def x := repeat! a b a b a c done!", true),
    ("def x := repeatMust! a b a b a c done!", false),
    ("def x := indent! start value done!", true),
    (
        "def x := indent! start\n                  value done!",
        true,
    ),
    (
        "def x := indent! start\n                 value done!",
        false,
    ),
    ("def x := loose! f\nx done!", true),
    (
        "def x := nest! start (f\nx)\n                value done!",
        true,
    ),
    (
        "def x := nest! start (f\nx)\n              value done!",
        false,
    ),
    ("def x := peek! go value done!", true),
    ("def x := peek! stop value done!", false),
    ("def x := spacing! value\nnext done!", true),
    ("def x := spacing! value next done!", false),
    ("def x := ignore! go value done!", true),
];

/// The descriptor boundary consumes a source parser's actual data product.
/// This fixture does not stand in for `.olean` decoding or kernel admission.
fn combinator_artifact() -> ImportedSyntaxModule {
    let declarations = grammar(ARTIFACT_COMBINATORS)
        .export_native()
        .unwrap()
        .declarations;
    let mut entries: Vec<_> = [
        "atomic!",
        "commit!",
        "maybe!",
        "must!",
        "repeat!",
        "repeatMust!",
        "indent!",
        "loose!",
        "nest!",
        "peek!",
        "spacing!",
        "ignore!",
        "a",
        "b",
        "c",
        "start",
        "go",
        "done!",
        "(",
        ")",
    ]
    .into_iter()
    .map(|token| ImportedSyntaxEntry::Token {
        scope: None,
        token: token.to_owned(),
    })
    .collect();
    entries.extend(declarations.into_iter().map(ImportedSyntaxEntry::Parser));
    ImportedSyntaxModule { entries }
}

#[test]
fn imported_combinators_preserve_backtracking_layout_and_lookahead() {
    let mut imported = grammar(&[]);
    imported.import_artifact(&combinator_artifact()).unwrap();
    let local = grammar(ARTIFACT_COMBINATORS);
    for &(source, accepts) in ARTIFACT_COMBINATOR_CASES {
        for source in [source.to_owned(), source.replace('\n', "\r\n")] {
            for file in [&local, &imported] {
                let result =
                    with_grammar(&file.grammar(), || parse_source_command(source.as_bytes()));
                assert_eq!(result.is_ok(), accepts, "{source}: {result:?}");
                if let Ok(parsed) = result {
                    assert_eq!(parsed.reconstruct_original(), source.as_bytes());
                }
            }
        }
    }
    let ignored = parse(&imported, "def x := ignore! go value done!").unwrap();
    assert_eq!(nodes(&ignored, "patternIgnore").len(), 1);
    let peek = parse(&imported, "def x := peek! go value done!").unwrap();
    let Syntax::Node { args, .. } = nodes(&peek, "Library.peek")[0] else {
        unreachable!()
    };
    assert_eq!(
        args.len(),
        4,
        "lookahead must not push its operand's syntax"
    );
    assert!(imported.export_native().unwrap().is_empty());
}

#[test]
fn artifact_zero_width_repetitions_refuse_atomically_and_resource_stops_recover() {
    for body in ["many(lookahead(\"go\"))", "many1(withPosition(colGt))"] {
        let source = format!("syntax (name := Bad.loop) \"bad!\" {body} \"done!\" : term");
        let mut entries = combinator_artifact().entries;
        entries.push(ImportedSyntaxEntry::Token {
            scope: None,
            token: "bad!".into(),
        });
        entries.extend(
            grammar(&[&source])
                .export_native()
                .unwrap()
                .declarations
                .into_iter()
                .map(ImportedSyntaxEntry::Parser),
        );
        let mut file = grammar(&[]);
        assert_eq!(
            file.import_artifact(&ImportedSyntaxModule { entries }),
            Err("artifact parser repeats a nullable production")
        );
        assert!(!file.grammar().table().contains("bad!"));
        assert!(!file.grammar().table().contains("atomic!"));
        assert!(file.export_native().unwrap().is_empty());
        // `bad!`, `atomic!`, and `done!` are valid Lean identifiers, so Lean
        // parses them as ordinary term applications when the rejected module
        // did not install any syntax rules.
        let bad_parsed = parse(&file, "def x := bad! done!").unwrap();
        assert!(nodes(&bad_parsed, "Bad.loop").is_empty());
        let atomic_parsed = parse(&file, "def x := atomic! a b done!").unwrap();
        assert!(nodes(&atomic_parsed, "Library.atomic").is_empty());
        assert!(parse(&file, "def x := 42").is_ok());
    }
    let mut file = grammar(&[]);
    file.import_artifact(&combinator_artifact()).unwrap();
    let depth = fln_parse::builtin_interpreter::DEFAULT_MAX_DEPTH + 2;
    let source = format!(
        "def x := loose! {}42{} done!",
        "(".repeat(depth),
        ")".repeat(depth)
    );
    assert!(matches!(
        parse(&file, &source),
        Err(DefinitionParseError::GeneratedParser {
            error: fln_parse::builtin_interpreter::ParserFailure::Resource(
                fln_parse::builtin_interpreter::ParserResourceLimit::Depth
            ),
            ..
        })
    ));
    assert!(parse(&file, "def x := loose! 42 done!").is_ok());
}

#[test]
fn leading_lookahead_keeps_its_operand_head_for_overlap_admission() {
    let source = grammar(&[
        "declare_syntax_cat ahead",
        "syntax (name := Library.longer) lookahead(\"a\" \"b\" \"z\") \"c\" : ahead",
        "syntax (name := Library.shorter) \"a\" : ahead",
    ])
    .export_native()
    .unwrap();
    let mut entries: Vec<_> = source
        .categories
        .into_iter()
        .map(|(category, behavior)| ImportedSyntaxEntry::Category {
            scope: None,
            category,
            declaration: name("Library.ahead"),
            behavior,
        })
        .collect();
    entries.extend(
        ["a", "b", "z", "c"]
            .into_iter()
            .map(|token| ImportedSyntaxEntry::Token {
                scope: None,
                token: token.into(),
            }),
    );
    entries.extend(
        source
            .declarations
            .into_iter()
            .filter(|declaration| declaration.category.as_ref() == Some(&name("ahead")))
            .map(ImportedSyntaxEntry::Parser),
    );
    let mut file = grammar(&[]);
    assert_eq!(
        file.import_artifact(&ImportedSyntaxModule { entries }),
        Err("overlapping artifact parser productions")
    );
    assert!(
        parse(&file, "def a := 42").is_ok(),
        "a refused module must not reserve its tokens"
    );
}

#[test]
fn imported_combinator_trees_match_the_pinned_reference() {
    let Some(reference) = std::env::var_os("FLN_REFERENCE_LEAN") else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "the imported combinator oracle requires FLN_REFERENCE_LEAN"
        );
        eprintln!("SKIP imported combinator oracle: pinned Reference not configured");
        return;
    };
    let pin = include_str!("../../../SUITE.lock")
        .lines()
        .find(|line| line.starts_with("reference leanprover/lean4 "))
        .unwrap()
        .split_whitespace()
        .find_map(|field| field.strip_prefix("commit="))
        .unwrap();
    let identity = std::process::Command::new(&reference)
        .arg("--githash")
        .output()
        .unwrap();
    assert!(identity.status.success(), "{identity:?}");
    assert_eq!(String::from_utf8(identity.stdout).unwrap().trim(), pin);

    let directory = std::env::temp_dir().join(format!(
        "fln-imported-combinator-trees-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir(&directory).unwrap();
    let declarations = ARTIFACT_COMBINATORS.join("\n");
    let queries = ARTIFACT_COMBINATOR_CASES
        .iter()
        .map(|(source, _)| format!("{source:?}"))
        .collect::<Vec<_>>()
        .join(",\n    ");
    let producer = format!(
        r#"import Lean
open Lean Elab Command
{declarations}
private partial def shape : Syntax → String
  | .missing => "M"
  | .node _ kind args => "N:" ++ kind.toString ++ "(" ++ String.intercalate "," (args.toList.map shape) ++ ")"
  | .atom _ value => "A:" ++ reprStr value
  | .ident _ _ value _ => "I:" ++ value.toString
run_cmd do
  for source in #[{queries}] do
    match Parser.runParserCategory (← getEnv) `command source with
    | .ok stx => liftIO <| IO.println (shape stx)
    | .error _ => liftIO <| IO.println "REFUSED"
"#
    );
    let path = directory.join("ImportedCombinatorTrees.lean");
    std::fs::write(&path, producer).unwrap();
    let mut command = std::process::Command::new(reference);
    command.arg("-j1").arg(&path);
    if let Some(library) = std::env::var_os("FLN_REFERENCE_LIB") {
        command.env("LEAN_PATH", library);
    }
    let output = command.output().unwrap();
    std::fs::write(directory.join("oracle.stdout"), &output.stdout).unwrap();
    std::fs::write(directory.join("oracle.stderr"), &output.stderr).unwrap();
    assert!(output.status.success(), "{directory:?}: {output:?}");
    assert!(output.stderr.is_empty(), "{directory:?}: {output:?}");
    let expected = String::from_utf8(output.stdout).unwrap();
    let expected: Vec<_> = expected.lines().collect();
    assert_eq!(
        expected.len(),
        ARTIFACT_COMBINATOR_CASES.len(),
        "{directory:?}"
    );

    fn shape(syntax: &Syntax) -> String {
        match syntax {
            Syntax::Missing => "M".into(),
            Syntax::Node { kind, args, .. } => format!(
                "N:{}({})",
                kind.to_display_string(),
                args.iter().map(shape).collect::<Vec<_>>().join(",")
            ),
            Syntax::Atom { val, .. } => format!("A:{val:?}"),
            Syntax::Ident { val, .. } => format!("I:{}", val.to_display_string()),
        }
    }
    let mut file = grammar(&[]);
    file.import_artifact(&combinator_artifact()).unwrap();
    for ((source, accepts), oracle_shape) in ARTIFACT_COMBINATOR_CASES.iter().zip(expected) {
        assert_eq!(oracle_shape != "REFUSED", *accepts, "{source}");
        let actual = parse(&file, source).map_or_else(|_| "REFUSED".into(), |tree| shape(&tree));
        assert_eq!(
            actual, oracle_shape,
            "{source}; oracle retained at {directory:?}"
        );
    }
}

#[test]
fn generated_table_does_not_grant_qualified_parser_declaration_visibility() {
    for prelude in [false, true] {
        let mut file = FileGrammar::new(prelude, &[], Some(name("NoVisibility")))
            .unwrap()
            .own_syntax_only();
        let parsed = with_grammar(&file.grammar(), || {
            parse_source_command(b"syntax \"hidden \" Lean.Parser.Term.bracketedBinder : command")
        })
        .unwrap();
        assert!(file.declare(parsed.syntax()).is_err());
    }
}

#[test]
fn builtin_aliases_can_enter_user_categories_and_keep_recovered_errors() {
    let file = grammar(&[
        "declare_syntax_cat carrier",
        "syntax (name := tinyCarrier) \"Tiny\" : carrier",
        "syntax (name := carrierType) \"carry[\" carrier \"]\" : term",
        "syntax (name := signature) \"signature \" declSig \" done\" : command",
    ]);
    let syntax = parse(&file, "signature : carry[Tiny] done").unwrap();
    assert_eq!(nodes(&syntax, "tinyCarrier").len(), 1);
    assert_eq!(nodes(&syntax, "carrierType").len(), 1);

    let file = grammar(&[
        "syntax (name := recovery) \"recovering \" recover((\"bad \" \"value\"), \"restored\") : term",
        "syntax (name := signature) \"signature \" declSig \" done\" : command",
    ]);
    assert!(parse(&file, "signature : recovering bad value done").is_ok());
    assert!(matches!(
        parse(&file, "signature : recovering bad restored done"),
        Err(DefinitionParseError::GeneratedParser {
            error: fln_parse::builtin_interpreter::ParserFailure::Recovered { .. },
            ..
        })
    ));
}

#[test]
fn deep_generated_operand_reports_a_typed_resource_stop() {
    let depth = fln_parse::builtin_interpreter::DEFAULT_MAX_DEPTH + 2;
    let file = grammar(&["syntax (name := signature) \"signature \" declSig \" done\" : command"]);
    let source = format!(
        "signature : {}Nat{} done",
        "(".repeat(depth),
        ")".repeat(depth)
    );
    assert!(matches!(
        parse(&file, &source),
        Err(DefinitionParseError::GeneratedParser {
            error: fln_parse::builtin_interpreter::ParserFailure::Resource(
                fln_parse::builtin_interpreter::ParserResourceLimit::Depth
            ),
            ..
        })
    ));
    assert!(
        parse(&file, "signature : Nat done").is_ok(),
        "resource failure leaked into a later command"
    );

    let file = grammar(&[
        "syntax \"boundedLambda \" bracketedBinder \" => \" term : term",
        "macro_rules | `(boundedLambda ($n:ident : $ty:term) => $body) => `(fun ($n : $ty) => $body)",
    ]);
    let source = format!(
        "def bounded : Nat := (boundedLambda (x : {}Nat{}) => x) 42",
        "(".repeat(depth),
        ")".repeat(depth)
    );
    assert!(matches!(
        parse(&file, &source),
        Err(DefinitionParseError::GeneratedParser {
            error: fln_parse::builtin_interpreter::ParserFailure::Resource(
                fln_parse::builtin_interpreter::ParserResourceLimit::Depth
            ),
            ..
        })
    ));
    assert!(
        parse(
            &file,
            "def bounded : Nat := (boundedLambda (x : Nat) => x) 42"
        )
        .is_ok()
    );
}

#[test]
fn quotations_without_an_active_file_grammar_produce_the_pinned_tree() {
    // Verified against Lean 4 v4.32.0: `` `(do $body) `` produces `Term.doSeq.pseudo.antiquot`.
    let source = b"def quoted := `(do $body)";
    let parsed = parse_definition(source).unwrap();
    assert_eq!(parsed.reconstruct_original(), source);
    assert_eq!(
        nodes(parsed.syntax(), "Lean.Parser.Term.doSeq.pseudo.antiquot").len(),
        1
    );
}

#[test]
fn executable_fixture_registers_every_macro_and_expands_generated_declarations() {
    let mut file = grammar(&[]);
    // Fixture command boundaries are explicit. Keep continuation lines (the
    // macro rule and the doSeq body/delimiter) with their enclosing command.
    let mut starts = vec![0];
    for (newline, _) in EXECUTABLE_FIXTURE.match_indices('\n') {
        let at = newline + 1;
        let rest = &EXECUTABLE_FIXTURE[at..];
        if [
            "syntax ",
            "macro_rules",
            "def ",
            "theorem ",
            "#eval ",
            "sigProbe ",
        ]
        .iter()
        .any(|prefix| rest.starts_with(prefix))
        {
            starts.push(at);
        }
    }
    starts.push(EXECUTABLE_FIXTURE.len());
    let mut declarations = 0;
    for bounds in starts.windows(2) {
        let source = EXECUTABLE_FIXTURE[bounds[0]..bounds[1]].trim();
        let active = file.grammar();
        let parsed = with_grammar(&active, || parse_source_command(source.as_bytes()))
            .unwrap_or_else(|error| panic!("{source}: {error}"));
        if file
            .declare(parsed.syntax())
            .unwrap_or_else(|error| panic!("{source}: {error}"))
            .is_some()
        {
            continue;
        }
        let expanded = with_grammar(&active, || {
            fln_parse::extensions::expand_active(parsed.syntax())
        })
        .unwrap_or_else(|error| panic!("{source}: {error}"));
        let syntax = expanded.as_ref().unwrap_or(parsed.syntax());
        if source.starts_with("def ") || source.starts_with("sigProbe ") {
            assert_eq!(
                syntax.kind(),
                Some(&name("Lean.Parser.Command.declaration"))
            );
            assert!(
                nodes(syntax, "termBindfun_=>_").is_empty(),
                "unexpanded binder macro: {source}"
            );
            assert!(
                nodes(syntax, "sequenceProbe").is_empty(),
                "unexpanded doSeq macro: {source}"
            );
            if source.starts_with("def fromSequence") {
                assert_eq!(
                    nodes(syntax, "Lean.Parser.Term.doSeqIndent").len(),
                    1,
                    "a whole sequence capture must not become a doExpr containing another sequence"
                );
            }
            declarations += 1;
        }
    }
    assert_eq!(declarations, 3);
}

#[test]
fn nested_tactic_terms_keep_the_native_parenthesis_hygiene_nodes() {
    let parsed = parse_definition(
        b"theorem nested (P : Prop) (witness : P) : P := by exact (by exact witness)",
    )
    .unwrap();
    assert_eq!(
        nodes(parsed.syntax(), "Lean.Parser.Term.hygienicLParen").len(),
        1
    );
    assert_eq!(nodes(parsed.syntax(), "hygieneInfo").len(), 1);
    assert_eq!(nodes(parsed.syntax(), "Lean.Parser.Term.byTactic").len(), 2);
}
