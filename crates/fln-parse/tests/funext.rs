//! The pin's funext macro has a root syntax kind and term introductions.
#![forbid(unsafe_code)]
use fln_core::name::Name;
use fln_parse::parse_definition;
use fln_syntax::tree::Syntax;

#[test]
fn funext_keeps_root_kind_names_holes_and_original_unicode_source() {
    for tail in ["funext", "funext x", "funext _ x", "funext «λ» y"] {
        let source =
            format!("-- 🦀\r\ntheorem t (f : Nat -> Nat) : f = f := by\r\n  {tail}\r\n  rfl");
        let parsed = parse_definition(source.as_bytes()).unwrap();
        let mut pending = vec![parsed.syntax()];
        let mut found = false;
        while let Some(syntax) = pending.pop() {
            if let Syntax::Node { kind, args, .. } = syntax {
                if kind == &Name::from_components(["tacticFunext___"]) {
                    assert_eq!(args.len(), 2);
                    assert!(matches!(&args[0], Syntax::Atom { val, .. } if val == "funext"));
                    assert!(
                        matches!(&args[1], Syntax::Node { kind, .. } if kind == &Name::from_components(["null"]))
                    );
                    found = true;
                }
                pending.extend(args);
            }
        }
        assert!(found, "{source}");
    }
    assert!(parse_definition(b"def funext (n : Nat) := n").is_ok());
}

#[test]
fn malformed_funext_arguments_do_not_disappear() {
    for tail in ["funext x, y", "funext := x"] {
        let source = format!("theorem t (f : Nat -> Nat) : f = f := by {tail}");
        assert!(parse_definition(source.as_bytes()).is_err(), "{source}");
    }
    // `Init/NotationExtra.lean:279` defines `syntax "funext" (ppSpace colGt term:max)* : tactic`,
    // so Lean v4.32.0 parses literal/list `term:max` patterns and checks them at elaboration.
    for tail in ["funext 2", "funext [x]"] {
        let source = format!("theorem t (f : Nat -> Nat) : f = f := by {tail}");
        let parsed = parse_definition(source.as_bytes()).unwrap();
        assert_eq!(parsed.reconstruct_original(), source.as_bytes());
    }
}

#[test]
fn typed_and_tuple_funext_introductions_preserve_exact_original_bytes() {
    for tactic in ["intro", "funext"] {
        for patterns in [
            "(x : Nat)",
            "(x :)",
            "(_ : Nat) y",
            "(a, b) (c, d)",
            "⟨a, ⟨b, c⟩⟩",
            "(a, (b, c))",
        ] {
            let source = format!(
                "-- 🦀\r\ntheorem t : True := by\r\n  {tactic} {patterns}\r\n  constructor\r\n"
            );
            let parsed =
                parse_definition(source.as_bytes()).unwrap_or_else(|e| panic!("{source}\n{e:?}"));
            assert_eq!(parsed.reconstruct_original(), source.as_bytes());
        }
    }
    for source in [
        "theorem t : True := by funext (x : := Nat)",
        "theorem t : True := by funext (a,, b)",
        "theorem t : True := by funext (a, b",
        "theorem t : True := by intros (a, b)",
    ] {
        assert!(parse_definition(source.as_bytes()).is_err(), "{source}");
    }
}
