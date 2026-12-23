//! The Lake export consumes checked module deltas, never a seeded snapshot.
#![forbid(unsafe_code)]

use fln::source_check::modules::imported::SourceOleanImportLimits;
use fln::source_check::modules::{
    SourceModuleBuild, SourceModuleBuildError, SourceModuleCheckError, SourceModuleCheckLimits,
};
use fln::{
    Budget, Engine, EngineAdmissionLimits, KVMap, Name, OleanCheckLimits, OleanModuleInput,
    OleanWriteBudget, Outcome, SourceCheckLimits, SourceModuleInput,
};

#[path = "source_module_artifacts/classes.rs"]
mod classes;
#[path = "source_module_artifacts/irrelevant.rs"]
mod irrelevant;
#[path = "source_module_artifacts/recursive_data.rs"]
mod recursive_data;

fn name(value: &str) -> Name {
    Name::from_components(value.split('.'))
}

fn limits() -> SourceModuleCheckLimits {
    SourceModuleCheckLimits::new(SourceCheckLimits::new(EngineAdmissionLimits::new(
        Budget::for_stack_bytes(2 * 1024 * 1024),
    )))
}

fn build(
    engine: &Engine,
    files: &[(&str, &str)],
    write_budget: OleanWriteBudget,
) -> Result<Outcome<SourceModuleBuild>, SourceModuleBuildError> {
    let names: Vec<_> = files.iter().map(|(value, _)| name(value)).collect();
    let modules: Vec<_> = files
        .iter()
        .zip(&names)
        .map(|((_, source), name)| SourceModuleInput {
            name,
            source: source.as_bytes(),
        })
        .collect();
    engine.compile_source_modules(
        &modules,
        &name("Main"),
        &KVMap::new(),
        limits(),
        write_budget,
    )
}

// These import tests need exactly one logical declaration in each module.
// A bare prelude has no lcAny/lcErased for executable polymorphism.
const LIB: &str = "prelude\nnoncomputable def identity.{u} {A : Sort u} (x : A) : A := x";
// The same declaration for importers that are `module` files themselves.
const MODULE_LIB: &str = "module\nprelude\n@[expose] public noncomputable def identity.{u} {A : Sort u} (x : A) : A := x";
const MAIN: &str = "prelude\nimport Lib\nimport Lib\nnoncomputable def use.{u} {A : Sort u} (x : A) : A := identity x";

#[test]
fn executable_identity_requires_compiler_markers_at_the_artifact_boundary() {
    let initial = Engine::builder().build_empty();
    let definition = "def identity.{u} {A : Sort u} (x : A) : A := x";
    for (markers, missing) in [("", "lcAny"), ("axiom lcAny : Type\n", "lcErased")] {
        let source = format!("prelude\n{markers}{definition}");
        let error = build(&initial, &[("Main", &source)], OleanWriteBudget::default()).unwrap_err();
        assert_eq!(error.disposition(), ("compilation", false, 1));
        assert!(
            error
                .to_string()
                .contains(&format!("Unknown constant `{missing}`")),
            "{error}"
        );
    }
    let source = format!("prelude\naxiom lcAny : Type\naxiom lcErased : Type\n{definition}");
    let result = build(&initial, &[("Main", &source)], OleanWriteBudget::default())
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(result.artifacts[0].report.constants, 3);
}

#[test]
fn arity_reduction_preserves_a_dummy_for_an_erased_function() {
    let initial = Engine::builder().build_empty();
    let prefix =
        "prelude\ninductive Claim : Prop where | proof\ninductive Token where | left | right\n";
    let compile = |markers: &str, body: &str| {
        let source = format!("{prefix}{markers}{body}");
        build(&initial, &[("Main", &source)], OleanWriteBudget::default())
    };
    for body in [
        "def erased (_ : Claim) : Token := Token.left",
        "def erased (_ : Type) : Token := Token.left",
        "def erased (_ _ : Claim) : Token := Token.left",
        "def erased (_ : Token) (_ : Claim) : Token := Token.left",
    ] {
        for (markers, missing) in [
            ("", "lcVoid"),
            (
                "unsafe axiom lcAny : Type\nunsafe axiom lcErased : Type\n",
                "lcVoid",
            ),
            ("unsafe axiom lcVoid : Type\n", "lcErased"),
        ] {
            let error = compile(markers, body).unwrap_err();
            assert_eq!(error.disposition(), ("compilation", false, 1));
            assert!(
                error
                    .to_string()
                    .contains(&format!("Unknown constant `{missing}`")),
                "{error}"
            );
        }
        compile(
            "unsafe axiom lcVoid : Type\nunsafe axiom lcErased : Type\n",
            body,
        )
        .unwrap()
        .into_complete()
        .unwrap();
    }
    // The wrapper of a discarded polymorphic argument still carries its
    // abstract domain after the reduced entry gets its dummy.
    let poly = "def drop (A : Type) (_ : A) : Token := Token.left";
    for (markers, missing) in [
        ("", "lcVoid"),
        ("unsafe axiom lcVoid : Type\n", "lcErased"),
        (
            "unsafe axiom lcVoid : Type\nunsafe axiom lcErased : Type\n",
            "lcAny",
        ),
    ] {
        let error = compile(markers, poly).unwrap_err();
        assert_eq!(error.disposition(), ("compilation", false, 1));
        assert!(
            error
                .to_string()
                .contains(&format!("Unknown constant `{missing}`")),
            "{error}"
        );
    }
    compile(
        "unsafe axiom lcVoid : Type\nunsafe axiom lcErased : Type\nunsafe axiom lcAny : Type\n",
        poly,
    )
    .unwrap()
    .into_complete()
    .unwrap();
    compile("", "def fixed : Token := Token.left")
        .unwrap()
        .into_complete()
        .unwrap();
    compile(
        "unsafe axiom lcErased : Type\n",
        "def keep (_ : Claim) (x : Token) : Token := x",
    )
    .unwrap()
    .into_complete()
    .unwrap();
}

#[test]
fn arity_reduction_distinguishes_closed_bodies_from_used_parameters() {
    let initial = Engine::builder().build_empty();
    let compile = |markers: &str, body: &str| {
        let source = format!(
            "prelude\ninductive Token where | left | right\n{markers}\n\
             def keep (x : Token) : Token := x\n{body}"
        );
        build(&initial, &[("Main", &source)], OleanWriteBudget::default())
    };
    for body in [
        "def drop (_ : Token) : Token := Token.left",
        "def dropBoth (_ _ : Token) : Token := Token.left",
        "def closed (_ : Token) : Token → Token := fun _ => Token.left",
        "opaque op (_ : Token) : Token := Token.left",
    ] {
        let error = compile(
            "unsafe axiom lcAny : Type\nunsafe axiom lcErased : Type",
            body,
        )
        .unwrap_err();
        assert_eq!(error.disposition(), ("compilation", false, 1));
        assert!(
            error.to_string().contains("Unknown constant `lcVoid`"),
            "{error}"
        );
        compile("unsafe axiom lcVoid : Type", body)
            .unwrap()
            .into_complete()
            .unwrap();
    }
    for body in [
        "def keepLast (_ x : Token) : Token := x",
        "def keepFirst (x : Token) : Token → Token := fun _ => x",
        "def asFun (_ : Token) : Token → Token := keep",
        "@[extern \"forward\"] opaque external (_ : Token) : Token := Token.left",
    ] {
        compile("", body).unwrap().into_complete().unwrap();
    }
}

#[test]
fn artifacts_are_separate_importable_deltas_rechecked_by_both_engines() {
    let initial = Engine::builder().build_empty();
    let result = build(
        &initial,
        &[("Main", MAIN), ("Lib", LIB)],
        OleanWriteBudget::default(),
    )
    .unwrap()
    .into_complete()
    .unwrap();
    assert_eq!(result.artifacts.len(), 2);
    assert_eq!(result.artifacts[0].name, name("Lib"));
    assert_eq!(result.artifacts[1].name, name("Main"));
    assert!(initial.environment().is_empty());
    assert_eq!(result.artifacts[0].report.constants, 1);
    assert_eq!(result.artifacts[1].report.constants, 1);
    let imports = fln::decode_olean_artifact(
        &result.artifacts[1].bytes,
        fln::OleanDecodeLimits::new(1024 * 1024),
    )
    .unwrap()
    .module
    .imports;
    assert_eq!(
        imports
            .iter()
            .map(|row| row.module.clone())
            .collect::<Vec<_>>(),
        [name("Lib"), name("Lib")]
    );
    assert!(
        imports
            .iter()
            .all(|row| row.is_exported && !row.import_all && !row.is_meta)
    );
    let inputs: Vec<_> = result
        .artifacts
        .iter()
        .map(|artifact| OleanModuleInput {
            name: &artifact.name,
            artifact: &artifact.bytes,
            server_artifact: None,
            private_artifact: None,
        })
        .collect();
    let loaded = initial
        .check_olean_modules(
            &inputs,
            &KVMap::new(),
            OleanCheckLimits::new(1024 * 1024, limits().source.admission.kernel),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(loaded.engine.environment().len(), 2);
    assert!(loaded.engine.environment().contains(&name("identity")));
    assert!(loaded.engine.environment().contains(&name("use")));
    for declaration in [name("identity"), name("use")] {
        assert_eq!(
            fln_elab::reducibility::known_status(loaded.engine.environment(), &declaration)
                .unwrap(),
            None,
        );
        assert_eq!(
            fln::Environment::decl_content_digest(
                loaded.engine.environment().find(&declaration).unwrap()
            ),
            fln::Environment::decl_content_digest(
                result
                    .checked
                    .checked
                    .engine
                    .environment()
                    .find(&declaration)
                    .unwrap()
            ),
        );
    }
    // The council path above rechecks declarations. Source import additionally
    // restores elaboration metadata, including absent-attribute reducibility
    // defaults, before its full environment root can match source checking.
    let imported = initial
        .import_olean_modules_for_source(
            &inputs,
            &[name("Main")],
            &KVMap::new(),
            SourceOleanImportLimits::new(OleanCheckLimits::new(
                1024 * 1024,
                limits().source.admission.kernel,
            )),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    for declaration in [name("identity"), name("use")] {
        assert_eq!(
            fln_elab::reducibility::known_status(imported.engine.environment(), &declaration)
                .unwrap(),
            Some(fln_elab::reducibility::Reducibility::Semireducible),
        );
    }
    assert_eq!(
        imported.engine.logical_root(&KVMap::new()),
        result.checked.checked.result_logical_root,
    );
}

#[test]
fn library_export_has_no_ambient_seed_or_implicit_init_fallback() {
    let seeded = Engine::with_source_seed(limits().source.admission)
        .unwrap()
        .into_complete()
        .unwrap();
    assert!(matches!(
        build(&seeded, &[("Main", LIB)], OleanWriteBudget::default()),
        Err(SourceModuleBuildError::UnboundBase)
    ));
    let initial = Engine::builder().build_empty();
    assert!(
        matches!(build(&initial, &[("Main", "def identity.{u} {A : Sort u} (x : A) : A := x")], OleanWriteBudget::default()),
        Err(SourceModuleBuildError::Check(SourceModuleCheckError::MissingModule { module, .. })) if module == name("Init"))
    );
}

#[test]
fn implicit_init_is_a_real_dependency_and_preserves_both_pinned_import_rows() {
    let initial = Engine::builder().build_empty();
    let result = build(
        &initial,
        &[
            (
                "Main",
                "noncomputable def use.{u} {A : Sort u} (x : A) : A := identity x",
            ),
            ("Init", LIB),
        ],
        OleanWriteBudget::default(),
    )
    .unwrap()
    .into_complete()
    .unwrap();
    assert_eq!(result.checked.module_order, [name("Init"), name("Main")]);
    let imports = fln::decode_olean_artifact(
        &result.artifacts[1].bytes,
        fln::OleanDecodeLimits::new(1024 * 1024),
    )
    .unwrap()
    .module
    .imports;
    assert_eq!(imports.len(), 2);
    assert_eq!(imports[0].module, name("Init"));
    assert_eq!(imports[1].module, name("Init"));
    assert!(!imports[0].is_meta);
    assert!(imports[1].is_meta);
}

#[test]
fn explicit_import_phases_survive_export_and_fresh_checked_import() {
    let initial = Engine::builder().build_empty();
    for (header, implicit_init) in [("module\nprelude\n", false), ("module\n", true)] {
        let main = format!(
            "{header}public import Lib\npublic meta import Lib\n\
             meta import all Lib\nimport Lib\nmeta import Lib\n\
             public noncomputable def use.{{u}} {{A : Sort u}} (x : A) : A := identity x"
        );
        let mut files = vec![("Main", main.as_str()), ("Lib", MODULE_LIB)];
        if implicit_init {
            files.push(("Init", "module\nprelude\n"));
        }
        let built = build(&initial, &files, OleanWriteBudget::default())
            .unwrap()
            .into_complete()
            .unwrap();
        let artifact = built
            .artifacts
            .iter()
            .find(|row| row.name == name("Main"))
            .unwrap();
        let imports =
            fln::decode_olean_artifact(&artifact.bytes, fln::OleanDecodeLimits::new(1024 * 1024))
                .unwrap()
                .module
                .imports;
        let rows: Vec<_> = imports
            .iter()
            .map(|row| {
                (
                    row.module.clone(),
                    row.import_all,
                    row.is_exported,
                    row.is_meta,
                )
            })
            .collect();
        let mut expected = Vec::new();
        if implicit_init {
            expected.extend([
                (name("Init"), false, true, false),
                (name("Init"), false, true, true),
            ]);
        }
        expected.extend([
            (name("Lib"), false, true, false),
            (name("Lib"), false, true, true),
            (name("Lib"), true, false, true),
            (name("Lib"), false, false, false),
            (name("Lib"), false, false, true),
        ]);
        assert_eq!(rows, expected);

        let inputs: Vec<_> = built
            .artifacts
            .iter()
            .map(|artifact| OleanModuleInput {
                name: &artifact.name,
                artifact: &artifact.bytes,
                server_artifact: artifact
                    .companions
                    .as_ref()
                    .map(|parts| parts.server.as_slice()),
                private_artifact: artifact
                    .companions
                    .as_ref()
                    .map(|parts| parts.private.as_slice()),
            })
            .collect();
        let loaded = initial
            .check_olean_modules(
                &inputs,
                &KVMap::new(),
                OleanCheckLimits::new(1024 * 1024, limits().source.admission.kernel),
            )
            .unwrap()
            .into_complete()
            .unwrap();
        assert!(loaded.engine.environment().contains(&name("identity")));
        assert!(loaded.engine.environment().contains(&name("use")));
    }
}

#[test]
fn changing_an_import_phase_invalidates_cached_artifacts() {
    use fln::source_check::modules::{SourceModuleCacheLimits, SourceModuleSession};

    let mut session = SourceModuleSession::new(
        Engine::builder().build_empty(),
        KVMap::new(),
        limits(),
        SourceModuleCacheLimits::default(),
    );
    let names = [name("Main"), name("Wrapper"), name("Lib")];
    let mut inputs = [
        SourceModuleInput {
            name: &names[0],
            source: b"module\nprelude\npublic import Wrapper\n\
                      public noncomputable def use.{u} {A : Sort u} (x : A) : A := identity x",
        },
        SourceModuleInput {
            name: &names[1],
            source: b"module\nprelude\npublic import Lib",
        },
        SourceModuleInput {
            name: &names[2],
            source: MODULE_LIB.as_bytes(),
        },
    ];
    let cold = session
        .compile(&inputs, &names[0], OleanWriteBudget::default())
        .unwrap()
        .into_complete()
        .unwrap();
    let warm = session
        .compile(&inputs, &names[0], OleanWriteBudget::default())
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!((cold.elaborated_modules, warm.reused_modules), (3, 3));
    inputs[1].source = b"module\nprelude\npublic meta import Lib";
    let changed = session
        .compile(&inputs, &names[0], OleanWriteBudget::default())
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!((changed.elaborated_modules, changed.reused_modules), (2, 1));
    for (build, is_meta) in [(&cold, false), (&changed, true)] {
        let wrapper = build
            .artifacts
            .iter()
            .find(|row| row.name == names[1])
            .unwrap();
        let decoded =
            fln::decode_olean_artifact(&wrapper.bytes, fln::OleanDecodeLimits::new(1024 * 1024))
                .unwrap();
        assert_eq!(decoded.module.imports.len(), 1);
        assert_eq!(decoded.module.imports[0].is_meta, is_meta);
    }
    // The data environment is unchanged while the persisted phase contract is
    // different. A cache keyed only by logical declarations would miss this.
    assert_eq!(
        changed.checked.checked.result_logical_root,
        cold.checked.checked.result_logical_root,
    );
}

#[test]
fn late_rejection_and_aggregate_writer_exhaustion_return_no_products() {
    let initial = Engine::builder().build_empty();
    let bad = "prelude\nimport Lib\ndef broken : Type := absent";
    assert!(
        matches!(build(&initial, &[("Main", bad), ("Lib", LIB)], OleanWriteBudget::default()),
        Err(SourceModuleBuildError::Check(SourceModuleCheckError::Source { module, .. })) if module == name("Main"))
    );
    let complete = build(
        &initial,
        &[("Main", MAIN), ("Lib", LIB)],
        OleanWriteBudget::default(),
    )
    .unwrap()
    .into_complete()
    .unwrap();
    let first_bytes = complete.artifacts[0].report.file_bytes;
    let budget = OleanWriteBudget {
        max_bytes: first_bytes,
        ..OleanWriteBudget::default()
    };
    let error = build(&initial, &[("Main", MAIN), ("Lib", LIB)], budget).unwrap_err();
    assert_eq!(error.disposition(), ("resource", false, 3));
    assert!(
        matches!(error, SourceModuleBuildError::Encode { module, .. } if module == name("Main"))
    );
    assert!(initial.environment().is_empty());
}

#[test]
fn native_extension_effects_are_not_silently_lost_in_serialization() {
    let initial = Engine::builder().build_empty();
    let error = build(
        &initial,
        &[(
            "Main",
            "prelude\naxiom lcAny : Type\naxiom lcErased : Type\nclass Container (A : Type) where\n  value : A\ninstance wrapped (A : Type) (a : A) : Container A := Container.mk a",
        )],
        OleanWriteBudget::default(),
    )
    .unwrap_err();
    assert!(
        matches!(
            error,
            SourceModuleBuildError::Check(SourceModuleCheckError::Extension { .. })
        ),
        "{error:?}"
    );
}

#[test]
fn external_imports_must_be_declared_and_the_imported_base_must_remain_exact() {
    let initial = Engine::builder().build_empty();
    let lib = build(&initial, &[("Main", LIB)], OleanWriteBudget::default())
        .unwrap()
        .into_complete()
        .unwrap()
        .artifacts
        .pop()
        .unwrap();
    let lib_name = name("Lib");
    let imported = initial
        .check_olean_modules(
            &[OleanModuleInput {
                name: &lib_name,
                artifact: &lib.bytes,
                server_artifact: None,
                private_artifact: None,
            }],
            &KVMap::new(),
            OleanCheckLimits::new(1024 * 1024, limits().source.admission.kernel),
        )
        .unwrap()
        .into_complete()
        .unwrap()
        .engine;
    let legal = build(&imported, &[("Main", MAIN)], OleanWriteBudget::default())
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(legal.artifacts[0].report.constants, 1);
    let undeclared = "prelude\ndef use.{u} {A : Sort u} (x : A) : A := identity x";
    assert!(
        matches!(build(&imported, &[("Main", undeclared)], OleanWriteBudget::default()),
        Err(SourceModuleBuildError::Check(SourceModuleCheckError::AmbientImport { import, .. })) if import == lib_name)
    );
    let changed = imported
        .check_source_files(
            &[b"def ambient.{u} {A : Sort u} (x : A) : A := x"],
            &KVMap::new(),
            limits().source,
        )
        .unwrap()
        .into_complete()
        .unwrap()
        .engine;
    assert!(matches!(
        build(&changed, &[("Main", MAIN)], OleanWriteBudget::default()),
        Err(SourceModuleBuildError::UnboundBase)
    ));
}

#[test]
fn external_dependency_edges_and_local_imports_preserve_transitive_visibility() {
    let initial = Engine::builder().build_empty();
    let built = build(
        &initial,
        &[("Main", MAIN), ("Lib", LIB)],
        OleanWriteBudget::default(),
    )
    .unwrap()
    .into_complete()
    .unwrap();
    let api = name("Api");
    let lib = name("Lib");
    let inputs = [
        OleanModuleInput {
            name: &lib,
            artifact: &built.artifacts[0].bytes,
            server_artifact: None,
            private_artifact: None,
        },
        OleanModuleInput {
            name: &api,
            artifact: &built.artifacts[1].bytes,
            server_artifact: None,
            private_artifact: None,
        },
    ];
    let imported = initial
        .check_olean_modules(
            &inputs,
            &KVMap::new(),
            OleanCheckLimits::new(1024 * 1024, limits().source.admission.kernel),
        )
        .unwrap()
        .into_complete()
        .unwrap()
        .engine;
    let result = build(
        &imported,
        &[
            (
                "Main",
                "prelude\nimport Local\nnoncomputable def final.{u} {A : Sort u} (x : A) : A := middle x",
            ),
            (
                "Local",
                "prelude\nimport Api\nnoncomputable def middle.{u} {A : Sort u} (x : A) : A := use x",
            ),
        ],
        OleanWriteBudget::default(),
    )
    .unwrap()
    .into_complete()
    .unwrap();
    assert_eq!(result.artifacts.len(), 2);
    assert!(
        result
            .artifacts
            .iter()
            .all(|artifact| artifact.report.constants == 1)
    );
    let local_imports = fln::olean_module_imports(
        &result.artifacts[0].bytes,
        fln::OleanDecodeLimits::new(1024 * 1024),
    )
    .unwrap();
    let main_imports = fln::olean_module_imports(
        &result.artifacts[1].bytes,
        fln::OleanDecodeLimits::new(1024 * 1024),
    )
    .unwrap();
    assert_eq!(local_imports, [api]);
    assert_eq!(main_imports, [name("Local")]);
}

#[test]
fn replacing_imported_module_identities_cannot_authorize_a_new_artifact_graph() {
    let initial = Engine::builder().build_empty();
    let built = build(
        &initial,
        &[("Main", MAIN), ("Lib", LIB)],
        OleanWriteBudget::default(),
    )
    .unwrap()
    .into_complete()
    .unwrap();
    let lib = name("Lib");
    let main = name("Main");
    let imported = initial
        .check_olean_modules(
            &[
                OleanModuleInput {
                    name: &lib,
                    artifact: &built.artifacts[0].bytes,
                    server_artifact: None,
                    private_artifact: None,
                },
                OleanModuleInput {
                    name: &main,
                    artifact: &built.artifacts[1].bytes,
                    server_artifact: None,
                    private_artifact: None,
                },
            ],
            &KVMap::new(),
            OleanCheckLimits::new(1024 * 1024, limits().source.admission.kernel),
        )
        .unwrap()
        .into_complete()
        .unwrap()
        .engine;
    // Replacing Main while retaining the imported Main's declarations would
    // otherwise emit a graph whose names no longer identify those constants.
    assert!(
        matches!(build(&imported, &[("Main", "prelude\nimport Lib")], OleanWriteBudget::default()),
        Err(SourceModuleBuildError::Check(SourceModuleCheckError::DuplicateModule(module))) if module == main)
    );
    let empty = build(
        &initial,
        &[("Main", "prelude")],
        OleanWriteBudget::default(),
    )
    .unwrap()
    .into_complete()
    .unwrap()
    .artifacts
    .pop()
    .unwrap();
    let rebound = imported
        .check_olean_modules(
            &[OleanModuleInput {
                name: &lib,
                artifact: &empty.bytes,
                server_artifact: None,
                private_artifact: None,
            }],
            &KVMap::new(),
            OleanCheckLimits::new(1024 * 1024, limits().source.admission.kernel),
        )
        .unwrap()
        .into_complete()
        .unwrap()
        .engine;
    // The constants are unchanged, but Lib was just rebound to an empty
    // artifact. Exact-environment equality alone must not authenticate it.
    assert!(matches!(
        build(&rebound, &[("Main", MAIN)], OleanWriteBudget::default()),
        Err(SourceModuleBuildError::UnboundBase)
    ));
}
