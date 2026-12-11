//! Exercise scoped selection against the actual checked Prelude and Init.Coe.
//! Test-local scalar instances use the imported TSyntax structure. These tests
//! grant no artifact receipt: its complete model remains independently checked.

use super::*;
use crate::source_check::modules::imported::SourceOleanImportLimits;
use crate::{
    Engine, EngineAdmissionLimits, KVMap, OleanCheckLimits, OleanModuleInput, SourceCheckLimits,
};
use std::path::PathBuf;
use std::sync::OnceLock;

const STACK: usize = 128 << 20;

fn budget() -> Budget {
    Budget::for_stack_bytes(STACK)
}

fn checked(engine: &Engine, source: &str) -> Engine {
    engine
        .check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(EngineAdmissionLimits::new(budget())),
        )
        .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
        .into_complete()
        .unwrap()
        .engine
}

fn fixture() -> Option<&'static Engine> {
    static FIXTURE: OnceLock<Option<Engine>> = OnceLock::new();
    FIXTURE
        .get_or_init(|| {
            let Some(library) = std::env::var_os("FLN_REFERENCE_LIB").map(PathBuf::from) else {
                assert!(
                    std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
                    "exact pinned coercion module required"
                );
                return None;
            };
            let prelude = name("Init.Prelude");
            let coe = name("Init.Coe");
            let exported = std::fs::read(library.join("Init/Coe.olean")).unwrap();
            let server = std::fs::read(library.join("Init/Coe.olean.server")).unwrap();
            let private = std::fs::read(library.join("Init/Coe.olean.private")).unwrap();
            let imported = Engine::builder()
                .build_empty()
                .import_olean_modules_for_source(
                    &[
                        OleanModuleInput {
                            name: &prelude,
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
                        },
                        OleanModuleInput {
                            name: &coe,
                            artifact: &exported,
                            server_artifact: Some(&server),
                            private_artifact: Some(&private),
                        },
                    ],
                    std::slice::from_ref(&coe),
                    &KVMap::new(),
                    SourceOleanImportLimits::new(OleanCheckLimits::new(32 << 20, budget())),
                )
                .unwrap()
                .into_complete()
                .unwrap()
                .engine;
            Some(checked(
                &imported,
                r#"
abbrev ScalarIdent := Lean.TSyntax (List.cons `ident List.nil)
abbrev ScalarTerm := Lean.TSyntax (List.cons `term List.nil)
instance scalarIdentity : Coe ScalarIdent ScalarTerm where
  coe x := Lean.TSyntax.mk x.raw
"#,
            ))
        })
        .as_ref()
}

fn run(test: impl FnOnce(&Engine) + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            if let Some(engine) = fixture() {
                test(engine);
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

fn identity(engine: &Engine) -> Result<Outcome<()>, EngineExecutionError> {
    validate(
        engine.environment(),
        &SourceScope::default(),
        budget(),
        &[(name("ident"), name("term"))],
    )
}

#[test]
fn source_macro_scalar_coercions_preserve_pure_conversion_and_unrelated_instances() {
    run(|engine| {
        assert!(matches!(identity(engine).unwrap(), Outcome::Complete(())));
        let unrelated = checked(
            engine,
            r#"
instance (priority := 2000) unrelatedScalar : Coe Nat Nat where
  coe x := Nat.succ x
"#,
        );
        assert!(matches!(
            identity(&unrelated).unwrap(),
            Outcome::Complete(())
        ));
        assert!(matches!(
            validate(&Environment::new(), &SourceScope::default(), budget(), &[]).unwrap(),
            Outcome::Complete(())
        ));
    });
}

#[test]
fn source_macro_scalar_coercions_refuse_actual_coe_tc_dep_and_t_overrides() {
    run(|engine| {
        for source in [
            "instance (priority := 2000) changedScalar : Coe ScalarIdent ScalarTerm where\n  coe _ := Lean.TSyntax.mk Lean.Syntax.missing",
            "instance (priority := 2000) changedScalar : CoeTC ScalarIdent ScalarTerm where\n  coe _ := Lean.TSyntax.mk Lean.Syntax.missing",
            "instance (priority := 2000) changedScalar (x : ScalarIdent) : CoeDep ScalarIdent x ScalarTerm where\n  coe := Lean.TSyntax.mk Lean.Syntax.missing",
            "instance (priority := 2000) changedScalar (x : ScalarIdent) : CoeT ScalarIdent x ScalarTerm where\n  coe := Lean.TSyntax.mk Lean.Syntax.missing",
        ] {
            let changed = checked(engine, source);
            let before = changed.logical_root(&KVMap::new());
            assert!(
                matches!(
                    identity(&changed),
                    Err(EngineExecutionError::NotImplemented { .. })
                ),
                "{source}"
            );
            assert_eq!(changed.logical_root(&KVMap::new()), before);
        }
        assert!(matches!(identity(engine).unwrap(), Outcome::Complete(())));
    });
}

#[test]
fn source_macro_scalar_coercions_refuse_unrepresented_declaration_origin() {
    assert!(matches!(
        validate(
            &Environment::new(),
            &SourceScope::default(),
            budget(),
            &[(name("ident"), name("Lean.Parser.Command.declId"))]
        ),
        Err(EngineExecutionError::NotImplemented {
            feature: "an implicit declaration-name coercion in an exported scalar macro"
        }),
    ));
}
