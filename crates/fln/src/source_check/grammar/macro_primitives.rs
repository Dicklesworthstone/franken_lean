//! Optional primitive failures are observed only by a body which requests it.
use super::*;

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
