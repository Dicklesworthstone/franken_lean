//! Syntax extensions in the production parser (`fln_parse::extensions`; bead
//! `franken_lean-z8j.1.10`, stages 3 and 4).
//!
//! Pin-free: the census is read as checked in, and every expectation below is a census row or a
//! pin tree kind captured from it. What the pin's own files do with these declarations is
//! measured by frontier A (`tests/pin_syntax_frontier.rs`), which also checks every declaration
//! the translator registers for an Init or Std file against that module's census row.

#![forbid(unsafe_code)]

use fln_core::name::Name;
use fln_parse::command_scope::{self, ScopeCommand};
use fln_parse::extensions::{
    Descr, ExtensionCensus, FileGrammar, GrammarDeclarationError, extension_census, rendered_name,
    with_grammar,
};
use fln_parse::parse_source_command;
use fln_parse::reference_tokens::GRAMMAR_CENSUS;
use fln_syntax::tree::Syntax;

fn name(text: &str) -> Name {
    rendered_name(text).expect("a rendered name")
}

fn kinds(syntax: &Syntax) -> Vec<Name> {
    let mut out = Vec::new();
    let mut pending = vec![syntax];
    while let Some(syntax) = pending.pop() {
        if let Syntax::Node { kind, args, .. } = syntax {
            out.push(kind.clone());
            pending.extend(args.iter().rev());
        }
    }
    out
}

/// A file's grammar after these scope and syntax commands, each parsed as the frontier parses it.
fn grammar_after(imports: &[&str], commands: &[&str]) -> FileGrammar {
    let imports: Vec<Name> = imports.iter().map(|module| name(module)).collect();
    let mut grammar =
        FileGrammar::new(false, &imports, Some(name("Test.Extensions"))).expect("census modules");
    for command in commands {
        let current = grammar.grammar();
        match with_grammar(&current, || command_scope::parse(command.as_bytes())) {
            Ok(Some(scope)) => grammar.apply(&scope),
            Ok(None) => {
                let parsed = with_grammar(&current, || parse_source_command(command.as_bytes()))
                    .unwrap_or_else(|error| panic!("{command}: {error:?}"));
                grammar
                    .declare(parsed.syntax())
                    .unwrap_or_else(|reason| panic!("{command}: {reason}"));
            }
            Err(error) => panic!("{command}: {error:?}"),
        }
    }
    grammar
}

#[test]
fn leading_syntax_can_end_in_a_later_argument_precedence_term() {
    let grammar = grammar_after(
        &[],
        &[
            "macro \"addParts \" x:term:max y:term:max : term => `(Nat.add $x $y)",
            "macro \"addWith \" x:term:max \" and \" y:term:max : term => `(Nat.add $x $y)",
            "syntax (name := bounded3) \"triple \" term:max term:max term:arg : term",
        ],
    );
    for source in [
        "def v := addParts 4 5",
        "def v := addParts (Nat.succ 4) (Nat.succ 5)",
        "def v := addWith 4 and 5 + 6",
        "def v := triple 1 (Nat.succ 2) 3",
        "def v := (addParts 4 5, addParts 6 7)",
    ] {
        let parsed = with_grammar(&grammar.grammar(), || {
            parse_source_command(source.as_bytes())
        })
        .unwrap_or_else(|error| panic!("{source}: {error:?}"));
        assert_eq!(parsed.reconstruct_original(), source.as_bytes());
    }
    for source in [
        "def v := addParts 4",
        "def v := addWith 4 5",
        "def v := triple 1 2",
    ] {
        assert!(
            with_grammar(&grammar.grammar(), || parse_source_command(
                source.as_bytes()
            ))
            .is_err(),
            "{source}"
        );
    }
}

#[test]
fn complete_extension_readings_select_the_unique_highest_priority() {
    for (category, source) in [
        ("tactic", "example : True := by select! 42"),
        ("command", "select! 42"),
        ("attr", "@[select! 42] def value := 0"),
    ] {
        let declarations = [
            ("firstLow", "low"),
            ("secondLow", "low"),
            ("preferred", "high"),
        ]
        .map(|(label, priority)| {
            format!(
                "syntax (name := {label}) (priority := {priority}) \"select!\" num : {category}"
            )
        });
        // Earlier lower-priority ties cannot hide a later winner, and later
        // losing readings cannot make an existing winner ambiguous.
        for order in [
            [0, 1, 2],
            [0, 2, 1],
            [1, 0, 2],
            [1, 2, 0],
            [2, 0, 1],
            [2, 1, 0],
        ] {
            let ordered = order.map(|index| declarations[index].as_str());
            let grammar = grammar_after(&[], &ordered);
            let parsed = with_grammar(&grammar.grammar(), || {
                parse_source_command(source.as_bytes())
            })
            .unwrap_or_else(|error| panic!("{category}: {order:?}: {error:?}"));
            let actual = kinds(parsed.syntax());
            assert!(actual.contains(&name("preferred")), "{actual:?}");
            assert!(!actual.contains(&name("firstLow")), "{actual:?}");
            assert!(!actual.contains(&name("secondLow")), "{actual:?}");
            assert!(!actual.contains(&name("choice")), "{actual:?}");
            assert_eq!(parsed.reconstruct_original(), source.as_bytes());
        }
    }
}

#[test]
fn complete_extension_readings_refuse_tied_highest_priorities() {
    for (category, source) in [
        ("tactic", "example : True := by unresolved! 42"),
        ("command", "unresolved! 42"),
        ("attr", "@[unresolved! 42] def value := 0"),
    ] {
        let declarations = [
            ("firstHigh", "high"),
            ("secondHigh", "high"),
            ("fallback", "low"),
        ]
        .map(|(label, priority)| {
            format!(
                "syntax (name := {label}) (priority := {priority}) \"unresolved!\" num : {category}"
            )
        });
        for order in [
            [0, 1, 2],
            [0, 2, 1],
            [1, 0, 2],
            [1, 2, 0],
            [2, 0, 1],
            [2, 1, 0],
        ] {
            let ordered = order.map(|index| declarations[index].as_str());
            let grammar = grammar_after(&[], &ordered);
            let parsed = with_grammar(&grammar.grammar(), || {
                parse_source_command(source.as_bytes())
            })
            .unwrap_or_else(|e| panic!("{category}: {order:?}: {e:?}"));
            let found = kinds(parsed.syntax());
            assert!(
                found.contains(&name("choice")),
                "{category}: {order:?}: tied winners must produce a choice node: {found:?}"
            );
            assert!(
                found.contains(&name("firstHigh")) && found.contains(&name("secondHigh")),
                "{category}: {order:?}: choice must preserve both tied winners: {found:?}"
            );
            assert!(
                !found.contains(&name("fallback")),
                "{category}: {order:?}: lower-priority fallback must not enter choice: {found:?}"
            );
        }
    }
}

#[test]
fn the_census_descriptions_parse_and_count() {
    let census = extension_census();
    assert_eq!(
        census.decls().len(),
        985,
        "every Init/Std syntax declaration has its description"
    );
    let wf = census
        .decls()
        .iter()
        .find(|decl| decl.decl == name("Std.DTreeMap.Internal.Impl.tacticWf_trivial"))
        .expect("the census row");
    assert_eq!(wf.scope, Some(name("Std.DTreeMap.Internal.Impl")));
    assert_eq!(
        wf.descr,
        Descr::parse(
            r#"(node "Std.DTreeMap.Internal.Impl.tacticWf_trivial" 1024 (nonReservedSymbol "wf_trivial" false))"#
        )
        .expect("a description")
    );
}

#[test]
fn malformed_descriptions_and_censuses_are_refused() {
    for text in [
        "",
        "(symbol)",
        r#"(symbol "a""#,
        r#"(symbol "a") extra"#,
        r#"(frobnicate "a")"#,
        r#"(cat "term" x)"#,
        r#"(nonReservedSymbol "a" maybe)"#,
    ] {
        assert!(Descr::parse(text).is_err(), "{text:?} must be refused");
    }
    // A description row dropped without its count is refused, never a smaller table.
    let first = GRAMMAR_CENSUS
        .lines()
        .find(|line| line.starts_with("syntax-descr\t"))
        .expect("a description row");
    let truncated = GRAMMAR_CENSUS.replacen(&format!("{first}\n"), "", 1);
    assert!(ExtensionCensus::parse(&truncated).is_err());
}

#[test]
fn scoped_notation_is_active_exactly_where_its_namespace_is() {
    let imports = ["Std.Data.DHashMap.Basic"];
    let outside = grammar_after(&imports, &[]);
    assert!(
        !outside.grammar().table().contains("~m"),
        "scoped: not active by import alone"
    );
    let inside = grammar_after(&imports, &["namespace Std.DHashMap"]);
    assert!(
        inside.grammar().table().contains("~m"),
        "namespace activates it"
    );
    let closed = grammar_after(&imports, &["namespace Std.DHashMap", "end Std.DHashMap"]);
    assert!(
        !closed.grammar().table().contains("~m"),
        "`end` restores the activation"
    );
    let opened = grammar_after(&imports, &["open Std.DHashMap"]);
    assert!(
        opened.grammar().table().contains("~m"),
        "`open` activates it"
    );
    let relative = grammar_after(&imports, &["namespace Std", "open DHashMap"]);
    assert!(
        relative.grammar().table().contains("~m"),
        "`open` resolves against the current namespace"
    );
    let sectioned = grammar_after(&imports, &["section", "open Std.DHashMap", "end"]);
    assert!(
        !sectioned.grammar().table().contains("~m"),
        "a section's `open` ends with it"
    );
    // `open … in` for the one command.
    let base = grammar_after(&imports, &[]);
    assert!(
        base.grammar_opening(&[name("Std.DHashMap")])
            .table()
            .contains("~m")
    );
    // Not imported: never active.
    let elsewhere = grammar_after(&["Init.Data.List.Basic"], &["namespace Std.DHashMap"]);
    assert!(!elsewhere.grammar().table().contains("~m"));
}

#[test]
fn an_imported_scoped_infix_parses_as_its_declared_kind() {
    let source = "theorem t (m₁ m₂ : Nat) (h : m₁ ~m m₂) : True := trivial";
    // Production, with no grammar entered, refuses the notation it does not have.
    assert!(parse_source_command(source.as_bytes()).is_err());
    let grammar = grammar_after(&["Std.Data.DHashMap.Basic"], &["namespace Std.DHashMap"]);
    let parsed = with_grammar(&grammar.grammar(), || {
        parse_source_command(source.as_bytes())
    })
    .expect("the active notation parses");
    assert!(
        kinds(parsed.syntax()).contains(&name("Std.DHashMap.«term_~m_»")),
        "{:?}",
        kinds(parsed.syntax())
    );
}

#[test]
fn an_imported_global_infix_parses_and_a_scoped_one_needs_its_namespace() {
    // `List.«term_<+_»` is `scoped infixl:50 " <+ "` (Init/Data/List/Basic.lean).
    let source = "theorem t (l₁ l₂ : List Nat) (h : l₁ <+ l₂) : True := trivial";
    let closed = grammar_after(&["Init.Data.List.Basic"], &[]);
    assert!(
        with_grammar(&closed.grammar(), || parse_source_command(
            source.as_bytes()
        ))
        .is_err()
    );
    let open = grammar_after(&["Init.Data.List.Basic"], &["open List"]);
    let parsed = with_grammar(&open.grammar(), || parse_source_command(source.as_bytes()))
        .expect("parses under `open List`");
    assert!(kinds(parsed.syntax()).contains(&name("List.«term_<+_»")));
}

#[test]
fn a_file_declared_tactic_matches_its_census_row_and_parses() {
    // The declaration `Std/Data/DTreeMap/Internal/Lemmas.lean` makes, in its namespace.
    let grammar = grammar_after(
        &["Init"],
        &[
            "namespace Std.DTreeMap.Internal.Impl",
            "scoped syntax \"simp_to_model\" (\" [\" (ident,*) \"]\")? (\"using\" term)? : tactic",
            "scoped syntax \"wf_trivial\" : tactic",
        ],
    );
    let census = extension_census();
    for declared in grammar.declared() {
        let row = census
            .decls()
            .iter()
            .find(|decl| decl.decl == declared.decl)
            .unwrap_or_else(|| panic!("no census row named {}", declared.decl.to_display_string()));
        assert_eq!(row.descr, declared.descr);
        assert_eq!(row.scope, declared.scope);
        assert_eq!(row.priority, declared.priority);
        assert_eq!(row.category, declared.category);
    }
    assert_eq!(grammar.declared().len(), 2);
    let source = "theorem t : True := by\n  simp_to_model [insert, isEmpty] using List.isEmpty_insertEntry\n";
    let parsed = with_grammar(&grammar.grammar(), || {
        parse_source_command(source.as_bytes())
    })
    .expect("the declared tactic parses");
    assert!(kinds(parsed.syntax()).contains(&name(
        "Std.DTreeMap.Internal.Impl.«tacticSimp_to_model[_]Using_»"
    )));
    // Outside its namespace the scoped tactic is gone.
    let mut closed = grammar_after(&["Init"], &[]);
    closed.apply(&ScopeCommand::Namespace(name("Other")));
    assert!(
        with_grammar(&closed.grammar(), || parse_source_command(
            source.as_bytes()
        ))
        .is_err()
    );
}

#[test]
fn infix_notation_names_and_precedences_follow_the_pin() {
    // `infixl:50 " ~ " => Perm` in namespace `List` is the census row `List.«term_~_»`, so
    // with `Init` imported the name is taken and a declaration there gets the next fresh one,
    // as `elabSyntax`'s loop gives it; in a namespace where it is free it is the base name.
    let taken = grammar_after(&["Init"], &["namespace List", "infixl:50 \" ~ \" => Perm"]);
    assert_eq!(taken.declared()[0].decl, name("List.«term_~__1»"));
    let grammar = grammar_after(
        &["Init"],
        &[
            "namespace Test",
            "infixl:50 \" ~ \" => Perm",
            "infixr:67 \" ::: \" => foo",
            "infixl:50 \" ~ \" => Perm",
        ],
    );
    let declared: Vec<_> = grammar.declared().iter().collect();
    assert_eq!(declared[0].decl, name("Test.«term_~_»"));
    assert_eq!(
        declared[0].descr,
        Descr::parse(
            r#"(trailingNode "Test.«term_~_»" 50 50 (binary "andthen" (symbol " ~ ") (cat "term" 51)))"#
        )
        .expect("a description")
    );
    assert_eq!(
        declared[1].descr,
        Descr::parse(
            r#"(trailingNode "Test.«term_:::_»" 67 68 (binary "andthen" (symbol " ::: ") (cat "term" 67)))"#
        )
        .expect("a description")
    );
    assert_eq!(declared[2].decl, name("Test.«term_~__1»"));
}

#[test]
fn anonymous_syntax_names_check_exact_public_and_private_environment_names() {
    let mut grammar = grammar_after(&[], &["namespace Host"]);
    let taken = [
        name("Host.termGeneratedMarker"),
        name("_private.Test.Extensions.0.Host.termGeneratedMarker_1"),
        name("Unrelated.termGeneratedMarker_2"),
    ];
    for suffix in [2, 3] {
        let parsed = with_grammar(&grammar.grammar(), || {
            parse_source_command(b"syntax \"generatedMarker\" : term")
        })
        .unwrap();
        let declaration = grammar
            .try_declare_with_macro_builtins(parsed.syntax(), &|_| None, &|candidate| {
                taken.contains(candidate)
            })
            .unwrap()
            .unwrap();
        let expected = name(&format!("Host.termGeneratedMarker_{suffix}"));
        assert_eq!(declaration.decl, expected);
        assert!(matches!(declaration.descr, Descr::Node { ref kind, .. } if *kind == expected));
    }
    // The callback is a constant-existence query, not name resolution. A
    // reservation in Host cannot rename the same spelling in another namespace.
    grammar.apply(&ScopeCommand::End(Some(name("Host"))));
    grammar.apply(&ScopeCommand::Namespace(name("Independent")));
    let parsed = with_grammar(&grammar.grammar(), || {
        parse_source_command(b"syntax \"generatedMarker\" : term")
    })
    .unwrap();
    let declaration = grammar
        .try_declare_with_macro_builtins(parsed.syntax(), &|_| None, &|candidate| {
            taken.contains(candidate)
        })
        .unwrap()
        .unwrap();
    assert_eq!(declaration.decl, name("Independent.termGeneratedMarker"));
}

#[test]
fn exhausting_anonymous_syntax_names_is_bounded_and_publishes_no_parser() {
    let mut grammar = grammar_after(&[], &[]);
    let before = grammar.grammar();
    let parsed = parse_source_command(b"syntax \"boundedGeneratedMarker\" : term").unwrap();
    let attempts = std::cell::Cell::new(0);
    let error = grammar
        .try_declare_with_macro_builtins(parsed.syntax(), &|_| None, &|_| {
            attempts.set(attempts.get() + 1);
            true
        })
        .unwrap_err();
    let GrammarDeclarationError::NameSearchLimit { limit } = error else {
        panic!("name exhaustion must be a typed resource result: {error:?}");
    };
    assert_eq!(attempts.get(), limit);
    assert!(grammar.declared().is_empty());
    assert!(std::sync::Arc::ptr_eq(&before, &grammar.grammar()));
    let declaration = grammar
        .try_declare_with_macro_builtins(parsed.syntax(), &|_| None, &|_| false)
        .unwrap()
        .unwrap();
    assert_eq!(declaration.decl, name("termBoundedGeneratedMarker"));
}

#[test]
fn two_active_infix_notations_are_the_pins_choice_most_recent_first() {
    // `namespace Std.DTreeMap.Raw` activates `Std.DTreeMap`, then `Std.DTreeMap.Raw`: both `~m`
    // read the input, and the pin's tree (captured with `scripts/extract/dump_command_syntax.lean`
    // on 2026-10-09) is `(choice (Std.DTreeMap.Raw.«term_~m_» …) (Std.DTreeMap.«term_~m_» …))`.
    let grammar = grammar_after(
        &["Std.Data.DTreeMap.Raw.Basic"],
        &["namespace Std.DTreeMap.Raw"],
    );
    let source = "theorem t (t₁ t₂ : Nat) (h : t₁ ~m t₂) : True := trivial";
    let parsed = with_grammar(&grammar.grammar(), || {
        parse_source_command(source.as_bytes())
    })
    .expect("parses");
    let found = kinds(parsed.syntax());
    let choice = found
        .iter()
        .position(|kind| *kind == name("choice"))
        .expect("a choice node");
    assert_eq!(
        found[choice + 1..choice + 3],
        [
            name("Std.DTreeMap.Raw.«term_~m_»"),
            name("Std.DTreeMap.«term_~m_»")
        ]
    );
}

/// Native regressions for longestMatchFn's successful alternatives. The
/// descriptor order follows addLeadingParser/TokenMap.insert in the pin.
#[test]
fn tied_leading_notations_preserve_all_readings_and_application_precedence() {
    let grammar = grammar_after(
        &[],
        &[
            "syntax:max (name := firstReading) \"pick!\" : term",
            "syntax:max (name := secondReading) \"pick!\" : term",
        ],
    );
    for source in [
        "def v := pick!",
        "def v := pick! 7",
        "def v := Nat.succ pick!",
    ] {
        let parsed = with_grammar(&grammar.grammar(), || {
            parse_source_command(source.as_bytes())
        })
        .unwrap_or_else(|error| panic!("{source}: {error:?}"));
        assert_eq!(parsed.reconstruct_original(), source.as_bytes());
        let found = kinds(parsed.syntax());
        let choice = found
            .iter()
            .position(|kind| *kind == name("choice"))
            .expect("both leading readings survive");
        assert_eq!(
            found[choice + 1..choice + 3],
            [name("secondReading"), name("firstReading")]
        );
    }
    let low = grammar_after(
        &[],
        &[
            "syntax:1022 (name := firstLow) \"low!\" : term",
            "syntax:1022 (name := secondLow) \"low!\" : term",
            "syntax:max (name := needsMax) \"take!\" term:max : term",
        ],
    );
    for source in [
        "def v := low! 7",
        "def v := Nat.succ low!",
        "def v := take! low!",
    ] {
        assert!(
            with_grammar(&low.grammar(), || parse_source_command(source.as_bytes())).is_err(),
            "a choice must retain its alternatives' minimum precedence: {source}"
        );
    }
    assert!(
        with_grammar(&low.grammar(), || parse_source_command(
            b"def v := take! (low!)"
        ))
        .is_ok()
    );
}

#[test]
fn leading_choices_use_priority_only_after_longest_match() {
    let grammar = grammar_after(
        &[],
        &[
            "syntax:max (name := lower) \"rank!\" : term",
            "syntax:max (name := higher) (priority := high) \"rank!\" : term",
            "syntax:max (name := longer) \"rank!\" \"now\" : term",
        ],
    );
    for (source, expected) in [
        ("def v := rank!", "higher"),
        ("def v := rank! now", "longer"),
    ] {
        let parsed = with_grammar(&grammar.grammar(), || {
            parse_source_command(source.as_bytes())
        })
        .unwrap_or_else(|error| panic!("{source}: {error:?}"));
        let found = kinds(parsed.syntax());
        assert!(found.contains(&name(expected)), "{source}: {found:?}");
        assert!(!found.contains(&name("choice")), "{source}: {found:?}");
        assert!(!found.contains(&name("lower")), "{source}: {found:?}");
    }
}

#[test]
fn equal_precedence_prefixes_build_a_choice_around_the_same_operand() {
    let grammar = grammar_after(
        &[],
        &[
            "notation:75 (name := firstPrefix) \"▹▹\" x:75 => Nat.succ x",
            "notation:75 (name := secondPrefix) \"▹▹\" x:75 => Nat.zero x",
        ],
    );
    let parsed = with_grammar(&grammar.grammar(), || {
        parse_source_command("def v := ▹▹4 + 1".as_bytes())
    })
    .expect("equal-binding-power prefix alternatives");
    let found = kinds(parsed.syntax());
    let choice = found
        .iter()
        .position(|kind| *kind == name("choice"))
        .expect("a prefix choice");
    assert_eq!(found[choice + 1], name("secondPrefix"));
    let first = found
        .iter()
        .position(|kind| *kind == name("firstPrefix"))
        .expect("the other prefix reading");
    assert!(first > choice + 1);
}

#[test]
fn lower_priority_infix_readings_never_enter_a_choice() {
    let grammar = grammar_after(
        &[],
        &[
            "infixl:65 (name := higherInfix) (priority := high) \" +++ \" => Nat.add",
            "infixl:65 (name := lowerInfix) \" +++ \" => Nat.mul",
        ],
    );
    let parsed = with_grammar(&grammar.grammar(), || {
        parse_source_command(b"def v := 1 +++ 2")
    })
    .expect("the higher-priority infix");
    let found = kinds(parsed.syntax());
    assert!(found.contains(&name("higherInfix")), "{found:?}");
    assert!(!found.contains(&name("lowerInfix")), "{found:?}");
    assert!(!found.contains(&name("choice")), "{found:?}");
}

#[test]
fn an_atom_like_notation_is_an_operand_an_application_head_and_a_pattern() {
    // `notation "-[" n "+1]" => negSucc n`, scoped in `Int` (Init/Data/Int/Basic.lean).
    let int = grammar_after(&["Init.Data.Int.Basic"], &["open Int"]);
    for source in [
        "def f : Int → Nat\n  | -[n+1] => n\n  | _ => 0\n",
        "theorem g (n : Nat) : f -[n+1] = n := rfl\n",
    ] {
        let parsed = with_grammar(&int.grammar(), || parse_source_command(source.as_bytes()))
            .unwrap_or_else(|error| panic!("{source}: {error:?}"));
        assert!(
            kinds(parsed.syntax()).contains(&name("Int.«term-[_+1]»")),
            "{source}"
        );
    }
    // `syntax "wp⟦" term (":" term)? "⟧" : term` at `max`: an application's head (`wp⟦x⟧ Q`).
    let wp = grammar_after(&["Std.Do.WP.Basic"], &["open Std.Do"]);
    let source = "theorem t (x : Nat) : wp⟦x⟧ Q = Q := rfl";
    let parsed =
        with_grammar(&wp.grammar(), || parse_source_command(source.as_bytes())).expect("parses");
    let found = kinds(parsed.syntax());
    assert!(found.contains(&name("Lean.Parser.Term.app")));
    assert!(found.contains(&name("Std.Do.«termWp⟦_:_⟧»")));
    // Without the namespace the notation is not there.
    let closed = grammar_after(&["Std.Do.WP.Basic"], &[]);
    assert!(
        with_grammar(&closed.grammar(), || parse_source_command(
            source.as_bytes()
        ))
        .is_err()
    );
}

#[test]
fn a_declared_category_takes_its_syntax_and_its_quotation_token() {
    let grammar = grammar_after(
        &["Init"],
        &[
            "declare_syntax_cat widget (behavior := both)",
            "syntax \"knob\" ident : widget",
        ],
    );
    assert!(grammar.grammar().table().contains("`(widget|"));
    let [declared] = grammar.declared() else {
        panic!("one declaration");
    };
    assert_eq!(declared.category, Some(name("widget")));
    // `both`: the first atom is non-reserved, so `knob` does not become a keyword.
    assert_eq!(
        declared.descr,
        Descr::parse(
            r#"(node "widgetKnob_" 1022 (binary "andthen" (nonReservedSymbol "knob" false) (const "ident")))"#
        )
        .expect("a description")
    );
    assert!(!grammar.grammar().table().contains("knob"));
}

#[test]
fn a_leading_command_the_partition_does_not_recognise_stays_its_own() {
    // `Init/Data/List/Lemmas.lean`: `grind_annotated "…"` right after the header, then
    // `public section`, which is a command of its own at the pin.
    let body = "grind_annotated \"2025-01-24\"\n\npublic section\n";
    let parts = command_scope::partition(body.as_bytes()).expect("partitions");
    let starts: Vec<usize> = parts.iter().map(|(start, _)| start.0).collect();
    assert_eq!(starts, vec![0, body.find("public").expect("section")]);
    // Leading trivia stays with the first command.
    let commented = "-- note\ndef x := 1\n";
    let parts = command_scope::partition(commented.as_bytes()).expect("partitions");
    assert_eq!(parts.len(), 1);
}

#[test]
fn rendered_names_read_numeric_components_and_escapes() {
    let private = name("_private.Std.Time.0.termInt32");
    assert_eq!(
        private,
        Name::num(Name::from_components(["_private", "Std", "Time"]), 0)
            .append_core(&Name::from_components(["termInt32"]))
    );
    // An escaped component that reads as digits is a string.
    assert_eq!(name("«0»"), Name::from_components(["0"]));
    assert_eq!(
        name("A.«term_~m_»"),
        Name::from_components(["A", "term_~m_"])
    );
    assert!(rendered_name("A..B").is_none());
    assert!(rendered_name("«open").is_none());
}

#[test]
fn interpolated_strings_are_chunks_around_terms() {
    // `syntax "s!" interpolatedStr(term) : term` (`termS!_`); the tree is the pin's
    // `(termS!_ "s!" (interpolatedStrKind (interpolatedStrLitKind "\"a{") x
    // (interpolatedStrLitKind "}b{") (term_+_ …) (interpolatedStrLitKind "}\"")))`.
    let grammar = grammar_after(&["Init"], &[]);
    let parse = |source: &str| {
        with_grammar(&grammar.grammar(), || {
            parse_source_command(source.as_bytes())
        })
        .unwrap_or_else(|error| panic!("{source}: {error:?}"))
    };
    let parsed = parse("def f (x : Nat) : String := s!\"a{x}b{x + 1}\"");
    let found = kinds(parsed.syntax());
    let chunks = found
        .iter()
        .filter(|kind| **kind == name("interpolatedStrLitKind"))
        .count();
    assert_eq!(chunks, 3);
    assert!(found.contains(&name("termS!_")));
    assert!(found.contains(&name("term_+_")));
    // A string inside a hole, holding a `}`, is the hole's own token.
    let nested = parse("def k (x : String) : String := s!\"q{x ++ \"}\"}r\"");
    assert!(kinds(nested.syntax()).contains(&name("term_++_")));
    // No hole: one chunk.
    let plain = parse("def g : String := s!\"plain\"");
    assert_eq!(
        kinds(plain.syntax())
            .iter()
            .filter(|kind| **kind == name("interpolatedStrLitKind"))
            .count(),
        1
    );
    // Under default implicit-Init, `s!` parses cleanly; under `prelude` (without Init) it refuses.
    let implicit = parse_source_command("def g : String := s!\"a{1}\"".as_bytes())
        .expect("implicit Init parses s!");
    assert!(kinds(implicit.syntax()).contains(&name("termS!_")));
    let prelude = FileGrammar::new(true, &[], None).expect("prelude");
    assert!(
        with_grammar(&prelude.grammar(), || parse_source_command(
            "def g : String := s!\"a{1}\"".as_bytes()
        ))
        .is_err()
    );
}

#[test]
fn imported_interpolation_expands_on_the_production_grammar_with_hygienic_class_calls() {
    let grammar = FileGrammar::new(false, &[], Some(name("Test.Interpolation")))
        .expect("Init")
        .own_syntax_only();
    let source = "def f (x : Nat) : String := s!\"a{x}b{x + 1}\"";
    let parsed = with_grammar(&grammar.grammar(), || {
        parse_source_command(source.as_bytes())?.expanded()
    })
    .expect("the imported interpolation parses and expands");
    let found = kinds(parsed.syntax());
    assert!(!found.contains(&name("termS!_")));
    assert!(!found.contains(&name("interpolatedStrLitKind")));
    assert_eq!(found.iter().filter(|k| **k == name("term_++_")).count(), 3);
    let mut terms = vec![parsed.syntax()];
    let mut conversions = 0;
    let mut string_types = 0;
    while let Some(term) = terms.pop() {
        match term {
            Syntax::Node { args, .. } => terms.extend(args),
            Syntax::Ident {
                val, preresolved, ..
            } => {
                for entry in preresolved {
                    if let fln_syntax::tree::Preresolved::Decl {
                        name: declaration,
                        fields,
                    } = entry
                    {
                        if *declaration == name("ToString.toString") {
                            conversions += 1;
                            assert_ne!(val, declaration, "the call carries a macro scope");
                            assert_eq!(
                                val.erase_macro_scopes(),
                                name("_root_.ToString.toString"),
                                "the declaration is fixed even inside a shadowing namespace"
                            );
                            assert!(fields.is_empty());
                        }
                        if *declaration == name("String") {
                            string_types += 1;
                            assert_ne!(val, declaration);
                            assert_eq!(val.erase_macro_scopes(), name("_root_.String"));
                        }
                    }
                }
            }
            _ => {}
        }
    }
    assert_eq!(conversions, 4, "literals and holes both use ToString");
    assert_eq!(
        string_types, 1,
        "the expansion has the pin's String ascription"
    );
}

#[test]
fn interpolation_empty_chunks_escapes_and_nested_holes_keep_the_pins_expansion() {
    let grammar = FileGrammar::new(false, &[], Some(name("Test.Interpolation")))
        .expect("Init")
        .own_syntax_only();
    for (source, literals, appends) in [
        (r#"def f := s!"""#, vec![""], 0),
        (r#"def f (x : Nat) := s!"{x}""#, vec![], 0),
        (
            r#"def f (x : Nat) := s!"\{\\{x}\u2665""#,
            vec!["{\\", "♥"],
            2,
        ),
        (
            r#"def f (x : Nat) := s!"a{s!"b{x}"}c""#,
            vec!["a", "b", "c"],
            3,
        ),
    ] {
        let parsed = with_grammar(&grammar.grammar(), || {
            parse_source_command(source.as_bytes())?.expanded()
        })
        .unwrap_or_else(|error| panic!("{source}: {error:?}"));
        let found = kinds(parsed.syntax());
        assert!(!found.contains(&name("termS!_")), "{source}");
        assert_eq!(
            found.iter().filter(|k| **k == name("term_++_")).count(),
            appends,
            "{source}"
        );
        let mut terms = vec![parsed.syntax()];
        let mut found_literals = Vec::new();
        while let Some(term) = terms.pop() {
            if let Syntax::Node { kind, args, .. } = term {
                if *kind == name("str") {
                    let [Syntax::Atom { val, .. }] = args.as_slice() else {
                        panic!("a string literal")
                    };
                    found_literals.push(fln_syntax::literal::decode_string(val).unwrap());
                } else {
                    terms.extend(args.iter().rev());
                }
            }
        }
        assert_eq!(found_literals, literals, "{source}");
    }
}

#[test]
fn interpolation_command_partition_uses_the_active_grammar_and_keeps_plain_escape_refusals() {
    let grammar = FileGrammar::new(false, &[], Some(name("Test.Interpolation")))
        .expect("Init")
        .own_syntax_only();
    let source = r#"def before := 1
#eval s!"\{\\{(7 : Nat)}\u2665"
#eval s!"outer {s!"inner {true}"}"
def after := 2
"#;
    assert!(command_scope::partition(source.as_bytes()).is_err());
    with_grammar(&grammar.grammar(), || {
        let commands = command_scope::partition(source.as_bytes())
            .expect("the active interpolation grammar also owns command boundaries");
        assert_eq!(commands.len(), 4);
        for (at, command) in commands {
            assert_eq!(command, &source.as_bytes()[at.0..at.0 + command.len()]);
            parse_source_command(command)
                .and_then(|parsed| parsed.expanded())
                .expect("each preserved command parses and expands");
        }
        for invalid in [r#"def bad := "\{""#, r#"def bad := "\q""#] {
            let mixed = format!("{source}{invalid}\n");
            assert!(command_scope::partition(mixed.as_bytes()).is_err());
        }
    });
}

#[test]
fn interpolation_requires_its_import_and_refuses_malformed_holes_or_escapes() {
    let absent = FileGrammar::new(
        true,
        &[name("Init.Prelude")],
        Some(name("Test.Interpolation")),
    )
    .expect("Prelude")
    .own_syntax_only();
    assert!(!absent.grammar().table().contains("s!"));
    // Without its declaration `s!` is an identifier, not this macro. Name resolution will
    // refuse the unknown function; parsing alone does not establish an accepted program.
    if let Ok(parsed) = with_grammar(&absent.grammar(), || {
        parse_source_command(br#"def f := s!"value""#)?.expanded()
    }) {
        assert!(!kinds(parsed.syntax()).contains(&name("termS!_")));
        assert!(!kinds(parsed.syntax()).contains(&name("interpolatedStrKind")));
    }
    let present = FileGrammar::new(
        true,
        &[name("Init.Data.ToString.Macro")],
        Some(name("Test.Interpolation")),
    )
    .expect("the macro module")
    .own_syntax_only();
    assert!(
        with_grammar(&present.grammar(), || {
            parse_source_command(br#"def f := s!"value""#)?.expanded()
        })
        .is_ok()
    );
    for source in [
        r#"def f := s!"{}""#,
        r#"def f := s!"{1""#,
        r#"def f := s!"\q""#,
    ] {
        assert!(
            with_grammar(&present.grammar(), || {
                parse_source_command(source.as_bytes())?.expanded()
            })
            .is_err(),
            "{source}"
        );
    }
}

#[test]
fn unsupported_interpolation_overrides_never_fall_back_to_the_native_macro() {
    for command in [
        r#"macro_rules | `(s!"value") => `("replacement")"#,
        r#"macro_rules | `(s!"value") => `("first") | `(s!"other") => `("second")"#,
        r#"macro_rules (kind := «termS!_») | _stx => `("replacement")"#,
    ] {
        let mut grammar = FileGrammar::new(false, &[], Some(name("Test.Interpolation")))
            .expect("Init")
            .own_syntax_only();
        let usage = with_grammar(&grammar.grammar(), || {
            parse_source_command(br#"def f := s!"value""#)
        })
        .expect("the original interpolation is available");
        let declaration = with_grammar(&grammar.grammar(), || {
            parse_source_command(command.as_bytes())
        })
        .unwrap_or_else(|error| panic!("{command}: {error:?}"));
        grammar.declare(declaration.syntax()).unwrap();
        assert!(
            grammar.export_native().is_err(),
            "an imported override cannot be discarded when exporting: {command}"
        );
        let unexpanded = grammar.expand(usage.syntax()).unwrap();
        assert!(
            kinds(&unexpanded).contains(&name("termS!_")),
            "an unsupported override was silently ignored: {command}"
        );
        // Rebuilding the cached grammar must carry the same disabled expansion.
        if let Ok(parsed) = with_grammar(&grammar.grammar(), || {
            parse_source_command(br#"def f := s!"value""#)?.expanded()
        }) {
            assert!(kinds(parsed.syntax()).contains(&name("termS!_")));
        }
    }
}

#[test]
fn explicit_macro_kinds_resolve_the_nearest_registered_syntax_namespace() {
    for (commands, interpolation_kept) in [
        (vec!["namespace Review"], false),
        (
            vec![
                "namespace Review",
                r#"syntax (name := «termS!_») "ownLiteral" : term"#,
            ],
            true,
        ),
    ] {
        let mut grammar = grammar_after(&[], &commands).own_syntax_only();
        let usage = with_grammar(&grammar.grammar(), || {
            parse_source_command(br#"def f := s!"value""#)
        })
        .expect("the imported interpolation is available");
        let declaration = with_grammar(&grammar.grammar(), || {
            parse_source_command(
                r#"macro_rules (kind := «termS!_») | _stx => `("replacement")"#.as_bytes(),
            )
        })
        .expect("an explicit syntax kind with an identifier pattern");
        grammar.declare(declaration.syntax()).unwrap();
        assert_eq!(grammar.export_native().is_ok(), interpolation_kept);
        let expanded = grammar.expand(usage.syntax()).unwrap();
        assert_eq!(
            kinds(&expanded).contains(&name("termS!_")),
            !interpolation_kept,
            "the explicit kind must resolve before invalidating the imported macro"
        );
    }
}

#[test]
fn empty_and_abbreviated_braces_are_the_pins_choice_with_init_notation() {
    let grammar = grammar_after(&["Init"], &[]);
    let parse = |source: &str| {
        with_grammar(&grammar.grammar(), || {
            parse_source_command(source.as_bytes())
        })
        .unwrap_or_else(|error| panic!("{source}: {error:?}"))
    };
    for (source, notation) in [
        ("def e : Nat := f {}", "term{}"),
        ("def e : Nat := f {a, b}", "term{_}"),
    ] {
        let found = kinds(parse(source).syntax());
        let choice = found
            .iter()
            .position(|kind| *kind == name("choice"))
            .unwrap_or_else(|| panic!("{source}: no choice"));
        assert_eq!(
            found[choice + 1],
            Name::from_components([notation]),
            "{source}"
        );
        assert!(found[choice + 1..].contains(&name("Lean.Parser.Term.structInst")));
    }
    // A field with a value or a source is only a structure instance.
    for source in [
        "def e : Nat := f {a := 1}",
        "def e : Nat := f {s with a := 1}",
    ] {
        assert!(
            !kinds(parse(source).syntax()).contains(&name("choice")),
            "{source}"
        );
    }
    // A file that enters only its own syntax reads `{…}` as the pin does too: a name or a numeral
    // can also be a field, any other element leaves one reading.
    let ordinary = grammar_after(&["Init"], &[]).own_syntax_only();
    for (source, ambiguous) in [
        ("def e : Nat := f {a, b}", true),
        ("def e : Nat := f {1, b}", true),
        ("def e : Nat := f {a + 1}", false),
        ("def e : Nat := f {{1}, {a}}", true),
    ] {
        let parsed = with_grammar(&ordinary.grammar(), || {
            parse_source_command(source.as_bytes())
        })
        .unwrap_or_else(|error| panic!("{source}: {error:?}"));
        let found = kinds(parsed.syntax());
        assert!(
            found.contains(&Name::from_components(["term{_}"])),
            "{source}"
        );
        assert_eq!(found.contains(&name("choice")), ambiguous, "{source}");
    }
    // Under implicit Init, `{}` builds the same `choice` node; under `prelude` or
    // `own_syntax_only` there is no second reading.
    let implicit = parse_source_command("def e : Nat := f {}".as_bytes()).expect("parses");
    assert!(kinds(implicit.syntax()).contains(&name("choice")));
    let prelude = FileGrammar::new(true, &[], None).expect("prelude");
    let no_init = with_grammar(&prelude.grammar(), || {
        parse_source_command("def e : Nat := f {}".as_bytes())
    })
    .expect("parses");
    assert!(!kinds(no_init.syntax()).contains(&name("choice")));
}

/// An attribute the census declares by `syntax … : attr` is read by that declaration where the
/// file imports it (`@[bv_normalize]` under `Std.Tactic.BVDecide.Syntax`), and as `Attr.simple`
/// where it does not: `Init.Prelude`'s `@[simp]` comes before `Init.Tactics` declares `simp`.
/// Without a grammar, and under one that enters only the file's own syntax, the hand reader's
/// trees stand.
#[test]
fn a_census_attribute_is_read_by_its_declaration_only_where_imported() {
    let parse = |grammar: &FileGrammar, source: &str| {
        with_grammar(&grammar.grammar(), || {
            parse_source_command(source.as_bytes())
        })
        .unwrap_or_else(|error| panic!("{source}: {error:?}"))
    };
    let wp = grammar_after(&["Std.WP.Tactic"], &[]);
    let found = kinds(parse(&wp, "@[spec] theorem t : True := trivial").syntax());
    assert!(found.contains(&name("Lean.Parser.Attr.spec")), "{found:?}");
    let simp = "@[simp] theorem t : True := trivial";
    let prelude = FileGrammar::new(true, &[], Some(name("Test.Extensions"))).expect("prelude");
    let found = kinds(parse(&prelude, simp).syntax());
    assert!(
        found.contains(&name("Lean.Parser.Attr.simple")),
        "{found:?}"
    );
    assert!(!found.contains(&name("Lean.Parser.Attr.simp")), "{found:?}");
    let init = grammar_after(&["Init"], &[]);
    assert!(kinds(parse(&init, simp).syntax()).contains(&name("Lean.Parser.Attr.simp")));
    let own = FileGrammar::new(true, &[], Some(name("Test.Extensions")))
        .expect("prelude")
        .own_syntax_only();
    assert!(kinds(parse(&own, simp).syntax()).contains(&name("Lean.Parser.Attr.simple")));
    let plain = parse_source_command(simp.as_bytes()).expect("parses");
    assert!(kinds(plain.syntax()).contains(&name("Lean.Parser.Attr.simp")));
}

/// The production paths enter only the file's own syntax (`FileGrammar::own_syntax_only`): Init's
/// collection notations are not entered, so `{}` stays the structure instance their elaborator
/// reads, while the file's own notation parses, its token lexing over Init's table.
#[test]
fn own_syntax_only_enters_the_files_declarations_and_not_the_imports() {
    let mut grammar = FileGrammar::new(false, &[], Some(name("Test.Extensions")))
        .expect("Init")
        .own_syntax_only();
    let declaration = "notation \"⟪\" n \"⟫\" => Nat.add n n";
    let parsed = with_grammar(&grammar.grammar(), || {
        parse_source_command(declaration.as_bytes())
    })
    .expect("the declaration parses");
    let declared = grammar
        .declare(parsed.syntax())
        .expect("translates")
        .expect("declares");
    let parse = |source: &str| {
        with_grammar(&grammar.grammar(), || {
            parse_source_command(source.as_bytes())
        })
        .unwrap_or_else(|error| panic!("{source}: {error:?}"))
    };
    // `{}` is read through `Init`'s notation, which stays out. A set literal is the exception: with
    // any syntax of its own a file still reads `{a, b}` both ways, as at the pin.
    for (source, ambiguous) in [
        ("def e : Nat := f {}", false),
        ("def e : Nat := f {a, b}", true),
    ] {
        let found = kinds(parse(source).syntax());
        assert_eq!(found.contains(&name("choice")), ambiguous, "{source}");
        assert!(
            found.contains(&name("Lean.Parser.Term.structInst")),
            "{source}"
        );
    }
    assert!(kinds(parse("def e : Nat := ⟪1⟫").syntax()).contains(&declared.decl));
}

/// The `lean` door's partition (`partition_source_module`) leaves a token the file declares later
/// to the command that holds it, as `command_scope::partition` does: that command's parse decides,
/// with the grammar in effect there. Nothing is declared in the import header, so an unknown
/// token there still refuses the source.
#[test]
fn a_module_partition_leaves_an_undeclared_token_to_its_command() {
    let source = "notation \"⟪\" n \"⟫\" => n\n#eval ⟪21⟫\n";
    let partitioned = fln_parse::partition_source_module(source.as_bytes()).expect("partitions");
    assert_eq!(partitioned.commands.len(), 2);
    assert!(partitioned.commands[1].1.starts_with(b"#eval"));
    assert!(fln_parse::partition_source_module(b"import Init \xe2\x9f\xaa\ndef x := 1\n").is_err());
    // An unterminated string runs past its command: still the whole source's refusal.
    assert!(fln_parse::partition_source_module(b"def x := 1\ndef s := \"open\n").is_err());
}

#[test]
fn a_prefix_notation_starts_an_operand_and_the_same_symbol_is_infix_after_one() {
    // `Std.Do.«term⊢ₛ_»` is `node 25 (andthen (symbol "⊢ₛ ") (cat term 25))`, and
    // `Std.Do.«term_⊢ₛ_»` the infix on the same symbol (Std/Do/SPred/Notation.lean).
    let grammar = grammar_after(&["Std.Do.SPred.Notation"], &["open Std.Do"]);
    let source = "theorem t (P Q : Prop) : (⊢ₛ P → Q) ↔ (P ⊢ₛ Q) := rfl";
    let parsed = with_grammar(&grammar.grammar(), || {
        parse_source_command(source.as_bytes())
    })
    .expect("parses");
    let found = kinds(parsed.syntax());
    assert!(found.contains(&name("Std.Do.«term⊢ₛ_»")));
    assert!(found.contains(&name("Std.Do.«term_⊢ₛ_»")));
    // The prefix's operand is read at 25: the arrow (`infixr:25`) is inside it.
    let prefix = found
        .iter()
        .position(|kind| *kind == name("Std.Do.«term⊢ₛ_»"))
        .expect("the prefix node");
    assert_eq!(found[prefix + 1], name("Lean.Parser.Term.arrow"));
}

/// `prefix:max "√" => f` is `notation:max "√" arg:max` (`expandMixfix`): its operand is one
/// argument, and the node, at `max`, heads an application (`√x y` is `(√x) y` at the pin).
#[test]
fn a_max_prefix_notation_takes_one_argument() {
    let grammar = grammar_after(&["Init"], &["prefix:max \"√\" => Nat.succ"]);
    let parse = |source: &str| {
        with_grammar(&grammar.grammar(), || {
            parse_source_command(source.as_bytes())
        })
        .unwrap_or_else(|error| panic!("{source}: {error:?}"))
    };
    let prefix = grammar.declared()[0].decl.clone();
    let found = kinds(parse("def e (f : Nat → Nat) (x : Nat) : Nat := f (√x)").syntax());
    assert!(found.contains(&prefix), "{found:?}");
    // A literal is one argument too.
    assert!(kinds(parse("def e : Nat := √2").syntax()).contains(&prefix));
    let found = kinds(parse("def e (x : Nat) : Nat := √(x + 1)").syntax());
    let at = found
        .iter()
        .position(|kind| *kind == prefix)
        .expect("the prefix node");
    assert_eq!(found[at + 1], name("Lean.Parser.Term.paren"));
    // `√g x`: the application's head is the prefix node over `g` alone.
    let found = kinds(parse("def e (g : Nat → Nat) (x : Nat) : Nat := √g x").syntax());
    let app = found
        .iter()
        .position(|kind| *kind == name("Lean.Parser.Term.app"))
        .expect("an application");
    assert_eq!(found[app + 1], prefix, "{found:?}");
}

/// The identifiers of a tree, in source order.
fn idents(syntax: &Syntax) -> Vec<Name> {
    let mut out = Vec::new();
    let mut pending = vec![syntax];
    while let Some(syntax) = pending.pop() {
        match syntax {
            Syntax::Ident { val, .. } => out.push(val.clone()),
            Syntax::Node { args, .. } => pending.extend(args.iter().rev()),
            _ => {}
        }
    }
    out
}

#[test]
fn a_declared_notation_expands_hygienically() {
    let mut grammar = grammar_after(
        &["Init"],
        &[
            "infixl:65 \" +++ \" => myAppend",
            "notation \"twice\" x => (fun y => y + y) x",
        ],
    );
    let parse = |grammar: &FileGrammar, source: &str| {
        with_grammar(&grammar.grammar(), || {
            parse_source_command(source.as_bytes())
        })
        .unwrap_or_else(|error| panic!("{source}: {error:?}"))
    };
    // `expandMixfix`: `a +++ b` is `myAppend a b`, the template's `myAppend` macro-scoped so
    // that a use-site local `myAppend` cannot capture it; the operands are the use's own.
    let parsed = parse(&grammar, "def r (a b : Nat) : Nat := a +++ b");
    let expanded = grammar.expand(parsed.syntax()).expect("expands");
    let found = idents(&expanded);
    let head = found
        .iter()
        .find(|name| name.erase_macro_scopes() == name_of("myAppend"))
        .expect("the template's function");
    assert!(head.has_macro_scopes(), "{head:?}");
    assert!(kinds(&expanded).contains(&name("Lean.Parser.Term.app")));
    assert!(!kinds(&expanded).contains(&name("«term_+++_»")));
    assert!(found.contains(&name_of("a")) && found.contains(&name_of("b")));
    // `elabNotation`'s `macro_rules`: `x` is the child, the template's own binder `y` and its
    // uses share one fresh scope, distinct from the next expansion's.
    let parsed = parse(&grammar, "def s (n : Nat) : Nat := twice n + twice n");
    let expanded = grammar.expand(parsed.syntax()).expect("expands");
    let scoped: Vec<Name> = idents(&expanded)
        .into_iter()
        .filter(|name| name.erase_macro_scopes() == name_of("y"))
        .collect();
    assert_eq!(
        scoped.len(),
        6,
        "a binder and two uses per expansion: {scoped:?}"
    );
    assert!(scoped.iter().all(Name::has_macro_scopes));
    assert_eq!(scoped[0], scoped[2]);
    assert_ne!(scoped[0], scoped[3], "each expansion takes a fresh scope");
    assert!(idents(&expanded).contains(&name_of("n")));
}

fn name_of(text: &str) -> Name {
    Name::from_components([text])
}

fn apply_runtime_command(file: &mut FileGrammar, source: &str) {
    let grammar = file.grammar();
    if let Some(control) =
        with_grammar(&grammar, || command_scope::parse(source.as_bytes())).unwrap()
    {
        file.apply(&control);
    } else {
        let command = with_grammar(&grammar, || parse_source_command(source.as_bytes())).unwrap();
        file.declare(command.syntax()).unwrap();
    }
}

#[test]
fn runtime_macro_snapshot_retains_source_and_activation_order_without_parser_rows() {
    let mut file = grammar_after(&[], &[]).own_syntax_only();
    let plus = name_of("term_+_");
    let namespace = name("ImportedScope");
    file.bind_runtime_macros([plus.clone()], [namespace.clone()], []);
    apply_runtime_command(
        &mut file,
        "macro_rules | `(1 + $rhs) => `(11) | `(2 + $rhs) => `(22)",
    );
    let before = file.active_template_snapshot().unwrap();
    assert_eq!(before.orders[&plus].len(), 2);
    assert_eq!(before.orders[&plus][0], before.orders[&plus][1]);
    assert!(!before.orders[&plus][0].imported);
    assert!(before.activations.is_empty());
    assert!(file.export_native().unwrap().rules.contains_key(&plus));
    assert!(
        file.export_native_for_replay()
            .unwrap_err()
            .contains("requires shared import registration order")
    );
    apply_runtime_command(&mut file, "section");
    apply_runtime_command(&mut file, "open scoped ImportedScope");
    let active = file.active_template_snapshot().unwrap();
    assert!(active.activations[&namespace] > active.orders[&plus][0].precedence);
    apply_runtime_command(&mut file, "macro_rules | `(3 + $rhs) => `(33)");
    let newer = file.active_template_snapshot().unwrap();
    assert!(newer.orders[&plus][0].precedence > newer.activations[&namespace]);
    assert_eq!(&newer.orders[&plus][1..], before.orders[&plus]);
    apply_runtime_command(&mut file, "open scoped ImportedScope");
    let repeated = file.active_template_snapshot().unwrap();
    assert_eq!(repeated.activations, newer.activations);
    assert_eq!(repeated.orders, newer.orders);
    apply_runtime_command(&mut file, "end");
    let restored = file.active_template_snapshot().unwrap();
    assert!(restored.activations.is_empty());
    assert_eq!(restored.orders, newer.orders);
    assert_eq!(before.orders[&plus].len(), 2);
    apply_runtime_command(&mut file, "namespace ImportedScope");
    apply_runtime_command(&mut file, "scoped macro_rules | `(1 + $rhs) => `(44)");
    let scoped = file.active_template_snapshot().unwrap();
    assert_eq!(scoped.orders[&plus].len(), 4);
    assert!(scoped.orders[&plus][0].precedence > scoped.activations[&namespace]);
    apply_runtime_command(&mut file, "end ImportedScope");
    assert_eq!(
        file.active_template_snapshot().unwrap().orders,
        newer.orders
    );
    apply_runtime_command(&mut file, "open scoped ImportedScope");
    let reactivated = file.active_template_snapshot().unwrap();
    assert_eq!(
        reactivated.orders[&plus][0].precedence,
        reactivated.activations[&namespace]
    );
    assert_eq!(&reactivated.orders[&plus][1..], newer.orders[&plus]);
}

#[test]
fn initially_active_runtime_macro_scopes_keep_their_existing_order() {
    let mut file = grammar_after(&[], &[]).own_syntax_only();
    let plus = name_of("term_+_");
    let namespaces = [name("ZScope"), name("AScope")];
    file.bind_runtime_macros([plus.clone()], namespaces.clone(), namespaces.clone());
    let initial = file.active_template_snapshot().unwrap();
    assert_eq!(
        initial.activations[&namespaces[0]],
        initial.activations[&namespaces[1]]
    );
    apply_runtime_command(&mut file, "macro_rules | `(7 + 11) => `(23)");
    let registered = file.active_template_snapshot().unwrap();
    assert!(registered.orders[&plus][0].precedence > initial.activations[&namespaces[0]]);
    apply_runtime_command(&mut file, "open scoped ZScope AScope");
    let repeated = file.active_template_snapshot().unwrap();
    assert_eq!(repeated.activations, initial.activations);
    assert_eq!(repeated.orders, registered.orders);
}

#[test]
fn unsupported_runtime_macro_bodies_preserve_the_previous_snapshot() {
    for source in [
        "macro (name := picked) \"unsupported! \" x:term:max : term => do pure x",
        "macro \"runtimeGap! \" x:term : term => do pure x",
    ] {
        let mut file = grammar_after(&[], &[]).own_syntax_only();
        file.bind_runtime_macros([name("picked"), name_of("termRuntimeGap!_")], [], []);
        let before = file.grammar();
        let snapshot = file.active_template_snapshot().unwrap();
        let command = with_grammar(&before, || parse_source_command(source.as_bytes())).unwrap();
        let error = file.declare(command.syntax()).unwrap_err();
        assert!(error.contains("unsupported macro declaration"), "{error}");
        assert!(file.declared().is_empty());
        let after = file.active_template_snapshot().unwrap();
        assert_eq!(after.rules, snapshot.rules);
        assert_eq!(after.orders, snapshot.orders);
        assert_eq!(after.activations, snapshot.activations);
        assert!(std::sync::Arc::ptr_eq(&file.grammar(), &before));
    }
}

#[test]
fn local_runtime_macro_overrides_do_not_enter_persistent_exports() {
    let mut file = grammar_after(&[], &[]).own_syntax_only();
    let plus = name_of("term_+_");
    file.bind_runtime_macros([plus.clone()], [], []);
    apply_runtime_command(&mut file, "section");
    apply_runtime_command(&mut file, "local macro_rules | `(7 + 11) => `(23)");
    assert!(
        file.active_template_snapshot()
            .unwrap()
            .rules
            .contains_key(&plus)
    );
    assert!(file.export_native_for_replay().unwrap().is_empty());
    apply_runtime_command(&mut file, "end");
    assert!(
        !file
            .active_template_snapshot()
            .unwrap()
            .rules
            .contains_key(&plus)
    );
    assert!(file.export_native_for_replay().unwrap().is_empty());

    // A source-owned parser does not provide the missing ordering relative to
    // an independently imported macro that uses that same dispatch kind.
    file.bind_runtime_macros([name("runtimeDeclared")], [], []);
    apply_runtime_command(
        &mut file,
        "syntax (name := runtimeDeclared) \"runtimeValue\" : term",
    );
    apply_runtime_command(&mut file, "macro_rules | `(runtimeValue) => `(31)");
    assert_eq!(file.export_native().unwrap().declarations.len(), 1);
    assert!(
        file.export_native_for_replay()
            .unwrap_err()
            .contains("requires shared import registration order")
    );
}

/// Bead `fln-imported-scoped-syntax-not-activated-lr35`: under `own_syntax_only()`,
/// census-known imported `scoped syntax` and tokens activate on `open` / `open scoped` /
/// `namespace`, expand natively where supported, and parse cleanly as their census node
/// (never trailing input) where expansion is not implemented.
#[test]
fn own_syntax_only_activates_imported_scoped_syntax_and_expands_supported_rules() {
    let mut spred = FileGrammar::new_with_census_imports(
        false,
        &[name("Std.Do.SPred.Notation")],
        Some(name("Test.Scoped")),
    )
    .own_syntax_only();
    // Before `open Std.Do`, scoped tokens `⌜` and `⊢ₛ` are absent.
    assert!(!spred.grammar().table().contains("⌜"));
    assert!(!spred.grammar().table().contains("⊢ₛ"));
    let open = fln_parse::command_scope::parse(b"open Std.Do")
        .unwrap()
        .unwrap();
    spred.apply(&open);
    assert!(spred.grammar().table().contains("⌜"));
    assert!(spred.grammar().table().contains("⊢ₛ"));

    let expanded_pure = with_grammar(&spred.grammar(), || {
        parse_source_command(b"def p := \xe2\x8c\x9cTrue\xe2\x8c\x9d")?.expanded()
    })
    .expect("⌜True⌝ parses and expands");
    assert!(!kinds(expanded_pure.syntax()).contains(&name("Std.Do.«term⌜_⌝»")));

    let expanded_entails = with_grammar(&spred.grammar(), || {
        parse_source_command(b"def e (P Q : Prop) := P \xe2\x8a\xa2\xe2\x82\x9b Q")?.expanded()
    })
    .expect("P ⊢ₛ Q parses and expands");
    assert!(!kinds(expanded_entails.syntax()).contains(&name("Std.Do.«term_⊢ₛ_»")));

    // Unexpanded imported scoped syntax (`Std.Do.PostCond` `⊢ₚ`) parses into its
    // census node cleanly (not trailing input), leaving elaboration to report exit 5.
    let mut postcond = FileGrammar::new_with_census_imports(
        false,
        &[name("Std.Do.PostCond")],
        Some(name("Test.PostCond")),
    )
    .own_syntax_only();
    postcond.apply(&open);
    let parsed_post = with_grammar(&postcond.grammar(), || {
        parse_source_command(b"def e (P Q : Prop) := P \xe2\x8a\xa2\xe2\x82\x9a Q")?.expanded()
    })
    .expect("P ⊢ₚ Q parses cleanly as census node");
    assert!(kinds(parsed_post.syntax()).contains(&name("Std.Do.«term_⊢ₚ_»")));
}
