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
    grammar
        .rules()
        .next()
        .map(|(key, rule)| (key.clone(), rule.clone()))
        .expect("the supported source registration retains its program")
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
        let normalized = scalar_registration(&key, &original).unwrap();
        assert!(normalized.pattern.is_none());
        assert_eq!(normalized.variables, original.variables);
        assert_eq!(normalized.rhs, original.rhs);
    }
    let (key, original) = rule(
        "syntax (name := make) \"make! \" ident \" := \" term : command",
        "macro_rules | `(command| make! $n := $x) => `(abbrev $n:ident : Nat := $x)",
    );
    let normalized = scalar_registration(&key, &original).unwrap();
    assert_eq!(normalized.variables[0].0, vec![1]);
    assert_eq!(normalized.variables[1].0, vec![3]);
}

#[test]
fn scalar_rule_export_does_not_erase_pattern_guards_or_clause_boundaries() {
    for registration in [
        "macro_rules | `(probe! $x:num) => `(Nat.succ $x)",
        "macro_rules | `(probe! $x:ident) => `(Nat.succ $x)",
        "macro_rules | `(probe! 3) => `(7)",
        "macro_rules | `(probe! ($x)) => `(Nat.succ $x)",
        "macro_rules | `(probe! $x) => `(Nat.succ $x) | `(probe! $y) => `(Nat.add $y $y)",
    ] {
        let (key, original) = rule(
            "syntax (name := probe) \"probe! \" term : term",
            registration,
        );
        assert!(
            scalar_registration(&key, &original).is_err(),
            "{registration}"
        );
    }
    let (key, original) = rule(
        "syntax (name := branch) \"branch! \" (\"left\" <|> \"right\") term : term",
        "macro_rules | `(branch! left $x) => `(Nat.succ $x)",
    );
    assert!(scalar_registration(&key, &original).is_err());
    let (key, original) = rule(
        "syntax (name := binder) \"binder! \" binderIdent : term",
        "macro_rules | `(binder! $x) => `(7)",
    );
    assert!(scalar_registration(&key, &original).is_err());
}
