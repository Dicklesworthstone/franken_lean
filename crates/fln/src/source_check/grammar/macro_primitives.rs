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
