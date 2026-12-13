//! Syntax-kind coercions are selected from the checked source environment.
//! The exact pin rejects quoted macros under Prelude alone, and an instance
//! specialized to one quoted Name can differ from the generic conversion.

use super::*;
use crate::source_check::modules::imported::SourceOleanImportLimits;
use crate::{
    Engine, EngineAdmissionLimits, KVMap, OleanCheckLimits, OleanModuleInput, SourceCheckLimits,
};
use fln_olean::region::OleanView;
use std::path::PathBuf;
use std::sync::OnceLock;

const STACK: usize = 128 << 20;

fn budget() -> Budget {
    Budget::for_stack_bytes(STACK)
}

fn prelude_fixture() -> &'static Engine {
    static FIXTURE: OnceLock<Engine> = OnceLock::new();
    FIXTURE.get_or_init(|| {
        let prelude = name("Init.Prelude");
        Engine::builder()
            .build_empty()
            .import_olean_modules_for_source(
                &[OleanModuleInput {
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
                }],
                std::slice::from_ref(&prelude),
                &KVMap::new(),
                SourceOleanImportLimits::new(OleanCheckLimits::new(32 << 20, budget())),
            )
            .unwrap()
            .into_complete()
            .unwrap()
            .engine
    })
}

pub(in crate::source_check::grammar::macros) fn notation_fixture() -> Option<&'static Engine> {
    static FIXTURE: OnceLock<Option<Engine>> = OnceLock::new();
    FIXTURE
        .get_or_init(|| {
            let Some(library) = std::env::var_os("FLN_REFERENCE_LIB").map(PathBuf::from) else {
                assert!(
                    std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
                    "exact pinned Notation module required"
                );
                return None;
            };
            let root = name("Init.Notation");
            let mut pending = vec![root.clone()];
            let mut seen = BTreeSet::new();
            let mut modules = Vec::new();
            while let Some(module) = pending.pop() {
                if !seen.insert(module.clone()) {
                    continue;
                }
                assert!(seen.len() < 256, "bounded pinned Notation import closure");
                let path = library.join(module.to_display_string().replace('.', "/"));
                let exported = std::fs::read(path.with_extension("olean")).unwrap();
                let server = std::fs::read(path.with_extension("olean.server")).unwrap();
                let private = std::fs::read(path.with_extension("olean.private")).unwrap();
                for bytes in [&exported, &server, &private] {
                    fln_olean::pin::check_pinned_header(bytes).unwrap();
                }
                for view in [
                    OleanView::parse(&exported).unwrap(),
                    OleanView::parse_with_dependencies(&server, &[&exported]).unwrap(),
                    OleanView::parse_with_dependencies(&private, &[&exported, &server]).unwrap(),
                ] {
                    pending.extend(
                        view.module_data(crate::OleanWalkBudget::default())
                            .unwrap()
                            .imports
                            .into_iter()
                            .map(|import| import.module),
                    );
                }
                modules.push((module, [exported, server, private]));
            }
            let inputs: Vec<_> = modules
                .iter()
                .map(|(name, [exported, server, private])| OleanModuleInput {
                    name,
                    artifact: exported,
                    server_artifact: Some(server),
                    private_artifact: Some(private),
                })
                .collect();
            Some(
                Engine::builder()
                    .build_empty()
                    .import_olean_modules_for_source(
                        &inputs,
                        std::slice::from_ref(&root),
                        &KVMap::new(),
                        SourceOleanImportLimits::new(OleanCheckLimits::new(64 << 20, budget())),
                    )
                    .unwrap()
                    .into_complete()
                    .unwrap()
                    .engine,
            )
        })
        .as_ref()
}

fn with_notation(test: impl FnOnce(&Engine) + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            if let Some(engine) = notation_fixture() {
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
            SourceCheckLimits::new(EngineAdmissionLimits::new(budget())),
        )
        .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
        .into_complete()
        .unwrap()
        .engine
}

fn validate(engine: &Engine, literals: &[Name]) -> Result<Outcome<()>, EngineExecutionError> {
    validate_kinds(
        engine.environment(),
        &SourceScope::default(),
        budget(),
        literals,
    )
}

#[test]
fn source_macro_kind_coercions_refuse_missing_prelude_selection() {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            let prelude = prelude_fixture();
            assert!(
                !prelude
                    .environment()
                    .contains(&name("Lean.instCoeSyntaxNodeKindSyntaxNodeKinds"))
            );
            let before = prelude.logical_root(&KVMap::new());
            assert!(matches!(
                validate(prelude, &[name("term")]),
                Err(EngineExecutionError::NotImplemented {
                    feature: "an exported macro without the required syntax coercion"
                })
            ));
            assert!(matches!(
                validate(prelude, &[]).unwrap(),
                Outcome::Complete(())
            ));
            assert_eq!(prelude.logical_root(&KVMap::new()), before);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn source_macro_kind_coercions_preserve_structural_names_and_unrelated_choices() {
    with_notation(|engine| {
        let literals = [
            name("term"),
            name("command"),
            Name::str(name("User"), "with.dot\"and\\slash"),
            Name::num(name("User"), 7),
        ];
        assert!(matches!(
            validate(engine, &literals).unwrap(),
            Outcome::Complete(())
        ));
        let unrelated = checked(
            engine,
            "instance (priority := 2000) unusedKind : CoeDep Lean.SyntaxNodeKind `unused Lean.SyntaxNodeKinds where\n  coe := List.nil",
        );
        assert!(matches!(
            validate(&unrelated, &literals).unwrap(),
            Outcome::Complete(())
        ));
        assert!(matches!(
            validate_kinds(&Environment::new(), &SourceScope::default(), budget(), &[]).unwrap(),
            Outcome::Complete(())
        ));
    });
}

#[test]
fn source_macro_kind_coercions_refuse_generic_and_exact_literal_overrides() {
    with_notation(|engine| {
        for source in [
            "instance (priority := 2000) changedKind : Coe Lean.Name Lean.SyntaxNodeKinds where\n  coe _ := List.nil",
            "instance (priority := 2000) changedKind : CoeTC Lean.Name Lean.SyntaxNodeKinds where\n  coe _ := List.nil",
            "instance (priority := 2000) changedKind (x : Lean.Name) : CoeT Lean.Name x Lean.SyntaxNodeKinds where\n  coe := List.nil",
            "instance (priority := 2000) changedKind : CoeDep Lean.SyntaxNodeKind `term Lean.SyntaxNodeKinds where\n  coe := List.nil",
        ] {
            let changed = checked(engine, source);
            let before = changed.logical_root(&KVMap::new());
            assert!(
                matches!(
                    validate(&changed, &[name("term")]),
                    Err(EngineExecutionError::NotImplemented { .. })
                ),
                "{source}"
            );
            assert_eq!(changed.logical_root(&KVMap::new()), before);
        }
        let specialized = checked(
            engine,
            "instance (priority := 2000) termOnly : CoeDep Lean.SyntaxNodeKind `term Lean.SyntaxNodeKinds where\n  coe := List.nil",
        );
        // A command quotation does not coerce its term/identifier capture kinds.
        assert!(matches!(
            validate(&specialized, &[name("command")]).unwrap(),
            Outcome::Complete(())
        ));
        assert!(matches!(
            validate(engine, &[name("term")]).unwrap(),
            Outcome::Complete(())
        ));
    });
}

#[test]
fn source_macro_kind_coercions_preserve_resource_nonanswers() {
    with_notation(|engine| {
        assert!(matches!(
            validate_kinds(
                engine.environment(),
                &SourceScope::default(),
                budget().narrowed(0, budget().depth),
                &[name("term")],
            )
            .unwrap(),
            Outcome::Inconclusive(_)
        ));
    });
}
