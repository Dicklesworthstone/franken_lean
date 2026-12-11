//! Only conversions actually erased by scalar normalization require a contract.
#![forbid(unsafe_code)]

use fln_core::name::Name;
use fln_parse::extensions::{FileGrammar, MacroBuiltin, scalar_macro_coercions, with_grammar};
use fln_parse::parse_source_command;

fn name(value: &str) -> Name {
    Name::from_components(value.split('.'))
}

fn pairs(source: &str) -> Vec<(Name, Name)> {
    let grammar = FileGrammar::new(false, &[], Some(name("Coercions"))).unwrap();
    let parsed = with_grammar(&grammar.grammar(), || {
        parse_source_command(source.as_bytes())
    })
    .unwrap_or_else(|error| panic!("{source}: {error:?}"));
    scalar_macro_coercions(parsed.syntax(), &|label| {
        ["pure", "returning"]
            .into_iter()
            .any(|candidate| *label == name(candidate))
            .then_some(MacroBuiltin::Pure)
    })
    .unwrap_or_else(|error| panic!("{source}: {error}"))
}

#[test]
fn scalar_coercions_follow_typed_aliases_and_resolved_pure() {
    for source in [
        "macro \"capture! \" x:ident : term => pure x",
        "macro \"capture! \" x:ident : term => returning x",
        "macro \"capture! \" x:ident : term => do let y := x; return y",
        "macro \"capture! \" x:ident : term => do let y ← pure x; pure y",
        "macro \"capture! \" x:ident : term => `(Nat.add $x $x)",
    ] {
        assert_eq!(
            pairs(source),
            vec![(name("ident"), name("term"))],
            "{source}"
        );
    }
    assert_eq!(
        pairs("macro \"number! \" x:num : term => pure x"),
        vec![(name("num"), name("term"))],
    );
}

#[test]
fn scalar_coercions_distinguish_implicit_and_explicit_declaration_names() {
    assert_eq!(
        pairs("macro \"make! \" n:ident \" := \" x:term : command => `(def $n : Nat := $x)"),
        vec![(name("ident"), name("Lean.Parser.Command.declId"))],
    );
    for source in [
        "macro \"make! \" n:ident \" := \" x:term : command => `(def $n:ident : Nat := $x)",
        "macro \"unused! \" n:ident : term => `(7)",
        "macro \"identity! \" x:term : term => pure x",
    ] {
        assert!(pairs(source).is_empty(), "{source}");
    }
}
