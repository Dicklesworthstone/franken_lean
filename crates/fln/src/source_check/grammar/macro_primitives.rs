//! Optional primitive failures are observed only by a body which requests it.
use super::*;

#[test]
fn preflight_keeps_distinct_quoted_rules_without_authorizing_publication() {
    let module = Name::from_components(["Init", "Notation"]);
    let imports = [Name::from_components(["Init", "Coe"])];
    let mut grammar = SourceGrammar::for_header(Some(&module), true, true, &imports);
    for command in [
        r#"macro "max" : prec => `(prec| 1024)"#,
        r#"macro "arg" : prec => `(prec| 1023)"#,
    ] {
        assert!(grammar.preflight_declaration(command.as_bytes()).unwrap());
        assert!(grammar.export_native().unwrap().rules.is_empty());
    }
    assert_eq!(grammar.preflight_macros.len(), 2);
    assert_ne!(
        grammar.preflight_macros[0].key,
        grammar.preflight_macros[1].key
    );
    assert!(grammar.own_macros.is_empty());
    let engine = Engine::builder().build_empty();
    assert!(matches!(
        grammar.validate_macros(engine.environment(), None),
        Err(EngineExecutionError::UnexpectedPublication { .. })
    ));
}

#[test]
fn unused_primitive_errors_are_deferred_and_requested_errors_restore_registrations() {
    let mut grammar = SourceGrammar::implicit_init();
    grammar.has_macro_throw_unsupported = Err(EngineExecutionError::SourceScopeLimit {
        resource: "test macro primitive conversion",
        limit: 0,
    });
    for command in [
        "syntax \"checkedFallback! \" term : term",
        "macro_rules | `(checkedFallback! $x) => `($x)",
    ] {
        assert!(
            grammar
                .declare(command.as_bytes(), |_| Resolution::Unchecked, |_| false)
                .unwrap()
        );
    }
    let before = grammar.file.export_native().unwrap();
    let error = grammar
        .declare(
            b"macro_rules | `(checkedFallback! $x) => Lean.Macro.throwUnsupported",
            |name| Resolution::Global(name.clone()),
            |_| false,
        )
        .unwrap_err();
    assert!(matches!(
        error,
        EngineExecutionError::SourceScopeLimit {
            resource: "test macro primitive conversion",
            limit: 0,
        }
    ));
    assert_eq!(grammar.file.export_native().unwrap(), before);
    assert!(
        grammar
            .declare(
                b"macro \"stillAvailable! \" x:term : term => return x",
                |_| Resolution::Unchecked,
                |_| false,
            )
            .unwrap()
    );
}

#[test]
fn checked_macro_registration_revalidates_a_cached_primitive_capability() {
    let engine = Engine::builder().build_empty();
    let mut grammar = SourceGrammar::implicit_init();
    for command in [
        "local syntax \"checkedRefresh! \" term : term",
        "local macro_rules | `(checkedRefresh! $x) => `($x)",
    ] {
        grammar
            .declare(command.as_bytes(), |_| Resolution::Unchecked, |_| false)
            .unwrap();
    }
    let before = grammar.file.active_template_snapshot().unwrap();
    // Model an earlier successful check. The admitted entry must consult the
    // current engine instead of carrying this cached success across commands.
    grammar.has_macro_throw_unsupported = Ok(true);
    assert!(
        grammar
            .declare_checked(
                &engine,
                b"local macro_rules | `(checkedRefresh! $x) => Lean.Macro.throwUnsupported",
                |name| Resolution::Global(name.clone()),
                |_| false,
            )
            .is_err()
    );
    assert!(matches!(grammar.has_macro_throw_unsupported, Ok(false)));
    let after = grammar.file.active_template_snapshot().unwrap();
    assert_eq!(after.rules, before.rules);
    assert_eq!(after.orders, before.orders);
    assert_eq!(after.activations, before.activations);
    assert_eq!(after.initially_active, before.initially_active);
    // Absence of the optional primitive does not prohibit ordinary data or
    // quoted rules through the same admitted entry point.
    assert!(
        grammar
            .declare_checked(
                &engine,
                b"local macro_rules | `(checkedRefresh! $x) => return x",
                |name| Resolution::Global(name.clone()),
                |_| false,
            )
            .unwrap()
    );
}
