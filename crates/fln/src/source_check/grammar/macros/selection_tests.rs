use super::*;
use crate::source_check::grammar::{Resolution, SourceGrammar};
use crate::source_check::modules::imported::SourceOleanImportLimits;
use crate::{
    Engine, EngineAdmissionLimits, KVMap, OleanCheckLimits, OleanModuleInput, SourceCheckLimits,
};
use std::sync::OnceLock;

const STACK: usize = 128 << 20;

fn admission() -> EngineAdmissionLimits {
    EngineAdmissionLimits::new(Budget::for_stack_bytes(STACK))
}

fn fixture() -> &'static Engine {
    static FIXTURE: OnceLock<Engine> = OnceLock::new();
    FIXTURE.get_or_init(|| {
        let module = name("Init.Prelude");
        Engine::builder()
            .build_empty()
            .import_olean_modules_for_source(
                &[OleanModuleInput {
                    name: &module,
                    artifact: include_bytes!(concat!(
                        env!("CARGO_MANIFEST_DIR"),
                        "/../fln-conformance/fixtures/tag_attributes/prelude.olean"
                    )),
                    server_artifact: Some(include_bytes!(concat!(
                        env!("CARGO_MANIFEST_DIR"),
                        "/../fln-conformance/fixtures/tag_attributes/prelude.olean.server"
                    ))),
                    private_artifact: Some(include_bytes!(concat!(
                        env!("CARGO_MANIFEST_DIR"),
                        "/../fln-conformance/fixtures/tag_attributes/prelude.olean.private"
                    ))),
                }],
                std::slice::from_ref(&module),
                &KVMap::new(),
                SourceOleanImportLimits::new(OleanCheckLimits::new(
                    32 << 20,
                    Budget::for_stack_bytes(STACK),
                )),
            )
            .unwrap()
            .into_complete()
            .unwrap()
            .engine
    })
}

fn with_fixture(test: impl FnOnce(&Engine) + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || test(fixture()))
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
        &[name("Init.Prelude")],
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
