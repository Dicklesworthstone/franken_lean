use super::*;
use crate::source_check::grammar::{Resolution, SourceGrammar};
use crate::{Engine, EngineAdmissionLimits, KVMap, SourceCheckLimits};

const STACK: usize = 128 << 20;

fn admission() -> EngineAdmissionLimits {
    EngineAdmissionLimits::new(Budget::for_stack_bytes(STACK))
}

fn with_fixture(test: impl FnOnce(&Engine) + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            if let Some(engine) = super::super::coercions::kinds_tests::notation_fixture() {
                test(engine);
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

fn checked(engine: &Engine, source: &str) -> Engine {
    engine
        .check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(admission()),
        )
        .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
        .into_complete()
        .unwrap()
        .engine
}

/// Exercise the production SourceGrammar hook after checked instance updates.
/// The logical parser and macro remain a single transactional admission batch.
fn admit_macro(
    engine: &Engine,
) -> Result<Outcome<Option<crate::DeclarationBatchAdmission>>, EngineExecutionError> {
    let module = name("SelectionGuard");
    let mut grammar = SourceGrammar::for_engine_with_header(
        engine,
        Some(&module),
        true,
        true,
        &[name("Init.Notation")],
    )?;
    assert!(grammar.declare_checked(
        engine,
        b"macro (name := selectionProbe) \"selectionProbe!\" : term => `(7)",
        |name| Resolution::Global(name.clone()),
        |name| engine.environment().contains(name),
    )?);
    let scope = SourceScope {
        source_module: Some(module.clone()),
        private_module: Some(module),
        public_declarations: true,
        ..SourceScope::default()
    };
    grammar.admit_parser(engine, &KVMap::new(), admission(), &scope)
}

#[test]
fn source_macro_selection_accepts_pinned_and_unrelated_instance_choices() {
    with_fixture(|engine| {
        assert!(matches!(
            admit_macro(engine).unwrap(),
            Outcome::Complete(Some(_))
        ));
        let unrelated = checked(
            engine,
            r#"
instance (priority := 2000) unrelatedPure : Pure Option where
  pure := fun {α} value => Option.some value
"#,
        );
        assert!(matches!(
            admit_macro(&unrelated).unwrap(),
            Outcome::Complete(Some(_))
        ));
    });
}

#[test]
fn source_macro_selection_refuses_checked_pure_and_bind_overrides_at_admission() {
    with_fixture(|engine| {
        for source in [
            r#"
instance (priority := 2000) changedPure : Pure Lean.MacroM where
  pure := fun {α} _ => Lean.Macro.throwUnsupported
"#,
            r#"
instance (priority := 2000) changedBind : Bind Lean.MacroM where
  bind := fun {α β} _ _ => Lean.Macro.throwUnsupported
"#,
        ] {
            let changed = checked(engine, source);
            let before = changed.logical_root(&KVMap::new());
            assert!(matches!(
                admit_macro(&changed),
                Err(EngineExecutionError::NotImplemented { .. })
            ));
            assert_eq!(changed.logical_root(&KVMap::new()), before);
            assert!(!changed.environment().contains(&name("selectionProbe")));
        }
        assert!(matches!(
            admit_macro(engine).unwrap(),
            Outcome::Complete(Some(_))
        ));
    });
}
