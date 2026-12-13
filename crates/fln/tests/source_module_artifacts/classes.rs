//! Source class declarations survive compiled library boundaries and cache reuse.
#![forbid(unsafe_code)]
use super::*;
use fln::source_check::modules::imported::{SourceOleanImport, SourceOleanImportLimits};
use fln::source_check::modules::{SourceModuleCacheLimits, SourceModuleSession};
use fln_olean::source_extensions::{self, ClassEntry, DecodeLimits};

#[path = "aliases.rs"]
mod aliases;
#[path = "coe_decl.rs"]
mod coe_decl;
#[path = "custom_eliminators.rs"]
mod custom_eliminators;
#[path = "defaults.rs"]
mod defaults;
#[path = "executable.rs"]
mod executable;
#[path = "instance_aliases.rs"]
mod instance_aliases;
#[path = "instance_borrowed.rs"]
mod instance_borrowed;
#[path = "instance_numerals.rs"]
mod instance_numerals;
#[path = "instances.rs"]
mod instances;
#[path = "macro_inline.rs"]
mod macro_inline;
#[path = "match_patterns.rs"]
mod match_patterns;
#[path = "never_extract.rs"]
mod never_extract;
#[path = "projection_metadata.rs"]
mod projection_metadata;
#[path = "reducibility.rs"]
mod reducibility;
#[path = "simp.rs"]
mod simp;
#[path = "structures.rs"]
mod structures;
#[path = "symm.rs"]
mod symm;
#[path = "tagged_return.rs"]
mod tagged_return;

const CLASS: &str = "prelude\nclass Mapper (A : Type) where\n  apply : A -> A";

// Keep compiler markers in their owning module. The native importer checks
// this small closure from scratch. The oracle supplies its own full Prelude
// and consumes the same physical library modules.
const COMPILER_PRELUDE: (&str, &str) = (
    "Init.Prelude",
    "module\nprelude\npublic axiom lcAny : Type\npublic axiom lcErased : Type\n",
);

fn library_only(mut built: SourceModuleBuild) -> SourceModuleBuild {
    assert_eq!(built.artifacts[0].name, name("Init.Prelude"));
    built.artifacts.remove(0);
    built
}

fn compiled(files: &[(&str, &str)]) -> SourceModuleBuild {
    build(
        &Engine::builder().build_empty(),
        files,
        OleanWriteBudget::default(),
    )
    .unwrap_or_else(|error| panic!("{files:?}: {error:?}"))
    .into_complete()
    .unwrap()
}

fn imported(built: &SourceModuleBuild) -> SourceOleanImport {
    let modules: Vec<_> = built
        .artifacts
        .iter()
        .map(|a| OleanModuleInput {
            name: &a.name,
            artifact: &a.bytes,
            server_artifact: a.companions.as_ref().map(|parts| parts.server.as_slice()),
            private_artifact: a.companions.as_ref().map(|parts| parts.private.as_slice()),
        })
        .collect();
    Engine::builder()
        .build_empty()
        .import_olean_modules_for_source(
            &modules,
            &[name("Main")],
            &KVMap::new(),
            SourceOleanImportLimits::new(OleanCheckLimits::new(
                4 * 1024 * 1024,
                limits().source.admission.kernel,
            )),
        )
        .unwrap()
        .into_complete()
        .unwrap()
}

fn metadata(bytes: &[u8]) -> source_extensions::SourceExtensions {
    let view = fln_olean::region::OleanView::parse(bytes).unwrap();
    let blocks = view
        .extension_payloads(fln::OleanWalkBudget::default(), 4 * 1024 * 1024)
        .unwrap();
    source_extensions::decode(&blocks, DecodeLimits::default()).unwrap()
}

#[test]
fn pin_compiles_identical_clients_of_native_higher_kinded_classes() {
    use std::process::Command;

    const LIBRARY: &str = r#"prelude
class Feed (m : Type → Type) where
  feed : {α β : Type} → m α → (α → m β) → m β
class Wrap (m : Type → Type) where
  wrap : {α : Type} → α → m α
class Chain (m : Type → Type) extends Feed m, Wrap m where
"#;
    const CLIENT: &str = r#"prelude
import Init.Prelude
import Main

@[instance_reducible] def combine {m : Type → Type} (f : Feed m) (w : Wrap m) : Chain m :=
  @Chain.mk m f w
def run {m : Type → Type} [Chain m] {α : Type} (x : m α) : m α :=
  Feed.feed x Wrap.wrap
"#;
    let built = compiled(&[("Main", LIBRARY)]);
    assert_eq!(imported(&built).modules[0].classes, 3);
    let Some(lean) =
        std::env::var_os("FLN_REFERENCE_LEAN").or_else(|| std::env::var_os("FLN_REFERENCE_BIN"))
    else {
        assert_ne!(std::env::var("FLN_REQUIRE_REFERENCE").as_deref(), Ok("1"));
        eprintln!("SKIP: downstream class compilation requires pinned Lean");
        return;
    };
    let pin = Command::new(&lean).arg("--githash").output().unwrap();
    assert!(pin.status.success());
    assert_eq!(
        String::from_utf8(pin.stdout).unwrap().trim(),
        fln::OLEAN_PIN_COMMIT
    );
    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let root = std::env::temp_dir().join(format!("fln-classes-{}-{stamp}", std::process::id()));
    std::fs::create_dir(&root).unwrap();
    let compile = |provider: &str, module: &str, source: &str| {
        let dir = root.join(provider);
        let input = format!("{module}.lean");
        let output = format!("{module}.olean");
        std::fs::write(dir.join(&input), source).unwrap();
        let run = Command::new(&lean)
            .current_dir(&dir)
            .env("LEAN_PATH", &dir)
            .args(["-o", &output, &input])
            .output()
            .unwrap();
        assert!(run.status.success(), "{provider} {module} {run:?}");
        std::fs::read(dir.join(output)).unwrap()
    };
    std::fs::create_dir(root.join("reference")).unwrap();
    std::fs::create_dir(root.join("native")).unwrap();
    compile("reference", "Main", LIBRARY);
    std::fs::write(root.join("native/Main.olean"), &built.artifacts[0].bytes).unwrap();
    let reference = compile("reference", "Client", CLIENT);
    let native = compile("native", "Client", CLIENT);
    assert!(!reference.is_empty());
    assert!(
        native == reference,
        "downstream class consumer differs from pin"
    );
}

#[test]
fn source_classes_enable_downstream_instances_after_dual_checked_import() {
    let built = compiled(&[("Main", CLASS)]);
    let receipt = imported(&built);
    assert_eq!(receipt.modules[0].classes, 1);
    let registry =
        fln_elab::instances::InstanceRegistry::read(receipt.engine.environment()).unwrap();
    assert!(registry.is_class(&name("Mapper")));
    receipt
        .engine
        .check_source_files(
            &[br#"
instance mapperId (A : Type) : Mapper A := { apply := fun x => x }
def use (A : Type) (x : A) : A := Mapper.apply x
"#],
            &KVMap::new(),
            limits().source,
        )
        .unwrap()
        .into_complete()
        .unwrap();
}

#[test]
fn class_inductive_dictionaries_survive_artifacts_cache_and_checked_import() {
    const SOURCE: &str = "prelude\nclass inductive Selection where | first | second\ninstance selection : Selection := Selection.second\ndef chosen [value : Selection] : Selection := value";
    let mut session = SourceModuleSession::new(
        Engine::builder().build_empty(),
        KVMap::new(),
        limits(),
        SourceModuleCacheLimits::default(),
    );
    let module = name("Main");
    let inputs = [SourceModuleInput {
        name: &module,
        source: SOURCE.as_bytes(),
    }];
    let cold = session
        .compile(&inputs, &module, OleanWriteBudget::default())
        .unwrap()
        .into_complete()
        .unwrap();
    let warm = session
        .compile(&inputs, &module, OleanWriteBudget::default())
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!((warm.reused_modules, warm.elaborated_modules), (1, 0));
    assert_eq!(cold.artifacts[0].bytes, warm.artifacts[0].bytes);
    let rows = metadata(&warm.artifacts[0].bytes);
    assert_eq!(
        rows.classes,
        [ClassEntry {
            name: name("Selection"),
            out_params: vec![],
            out_level_params: vec![],
        }]
    );
    assert_eq!(rows.instances.len(), 1);
    assert_eq!(rows.instances[0].declaration, name("selection"));
    let receipt = imported(&warm);
    assert_eq!(receipt.modules[0].classes, 1);
    receipt
        .engine
        .check_source_files(
            &[b"def importedChoice : Selection := chosen\ndef passSelection [s : Selection] : Selection := s"],
            &KVMap::new(),
            limits().source,
        )
        .unwrap()
        .into_complete()
        .unwrap();
}

#[test]
fn class_inductive_output_parameters_and_universes_survive_serialization() {
    let built = compiled(&[(
        "Main",
        r#"prelude
def outParam.{u} (A : Sort u) : Sort u := A
class inductive Convert.{u,v} (A : Type u) (B : outParam (Type v)) where
  | mk (convert : A -> B) : Convert A B
"#,
    )]);
    assert_eq!(
        metadata(&built.artifacts[0].bytes).classes,
        [ClassEntry {
            name: name("Convert"),
            out_params: vec![1],
            out_level_params: vec![1],
        }]
    );
    let receipt = imported(&built);
    let registry =
        fln_elab::instances::InstanceRegistry::read(receipt.engine.environment()).unwrap();
    let parameters = registry
        .imported_class_parameters(&name("Convert"))
        .unwrap();
    assert_eq!(parameters.out_params, [1]);
    assert_eq!(parameters.out_level_params, [1]);
    receipt
        .engine
        .check_source_files(
            &[b"instance convertIdentity (A : Type) : Convert A A := Convert.mk (fun x => x)\ndef useConvert (A : Type) [c : Convert A A] : Convert A A := c\ndef inferConvert (A : Type) : Convert A A := useConvert A"],
            &KVMap::new(),
            limits().source,
        )
        .unwrap()
        .into_complete()
        .unwrap();
}

#[test]
fn public_class_inductives_export_only_their_visible_class_metadata() {
    let built = compiled(&[(
        "Main",
        "module\nprelude\nnamespace API\nclass inductive Hidden where | mk\npublic class inductive Visible where | mk\nend API",
    )]);
    assert_eq!(
        metadata(&built.artifacts[0].bytes).classes,
        [ClassEntry {
            name: name("API.Visible"),
            out_params: vec![],
            out_level_params: vec![],
        }]
    );
    let registry =
        fln_elab::instances::InstanceRegistry::read(built.checked.checked.engine.environment())
            .unwrap();
    let hidden = Name::num(name("_private.Main"), 0).append_core(&name("API.Hidden"));
    assert!(registry.is_class(&hidden));
    assert!(registry.is_class(&name("API.Visible")));
    assert!(!registry.is_class(&name("API.Hidden")));
    let receipt = imported(&built);
    receipt
        .engine
        .check_source_files(
            &[b"def useVisible [v : API.Visible] : API.Visible := v"],
            &KVMap::new(),
            limits().source,
        )
        .unwrap()
        .into_complete()
        .unwrap();
    assert!(
        receipt
            .engine
            .check_source_files(
                &[b"def exposeHidden : API.Hidden := API.Hidden.mk"],
                &KVMap::new(),
                limits().source,
            )
            .is_err()
    );
}

#[test]
fn structures_and_explicit_reducibility_survive_a_compiled_module_boundary() {
    use fln_elab::reducibility::{Reducibility, ReducibilityTable};
    let built = compiled(&[(
        "Main",
        "prelude\naxiom lcAny : Type\naxiom lcErased : Type\nstructure Holder (A : Type) where\n  value : A\ndef hidden (A : Type) (x : A) : A := x\nattribute [irreducible] hidden",
    )]);
    let before = ReducibilityTable::read(built.checked.checked.engine.environment()).unwrap();
    let receipt = imported(&built);
    let after = ReducibilityTable::read(receipt.engine.environment()).unwrap();
    assert_eq!(before.get(&name("hidden")), Some(Reducibility::Irreducible));
    assert_eq!(before, after);
    let rows = metadata(&built.artifacts[0].bytes).reducibility;
    assert!(!rows.is_empty());
    assert!(
        rows.windows(2)
            .all(|pair| { pair[0].declaration.quick_cmp(&pair[1].declaration).is_lt() })
    );
    receipt
        .engine
        .check_source_files(
            &[b"def useHolder (A : Type) (x : A) : A := Holder.value (Holder.mk x)"],
            &KVMap::new(),
            limits().source,
        )
        .unwrap()
        .into_complete()
        .unwrap();
}

#[test]
fn imported_reducibility_overrides_survive_a_compiled_diamond_in_import_order() {
    use fln_elab::reducibility::{Reducibility, ReducibilityTable};
    use source_extensions::ReducibilityStatus;
    const BASE: &str = "prelude\ndef alias (A : Type) : Type := A\nattribute [irreducible] alias";
    const LEFT: &str = "prelude\nimport Base\nset_option allowUnsafeReducibility true\nattribute [reducible] alias";
    const RIGHT: &str = "prelude\nimport Base\nset_option allowUnsafeReducibility true\nattribute [semireducible] alias\nattribute [irreducible] alias";
    for (imports, expected, accepts) in [
        (
            "import Left\nimport Right",
            Reducibility::Irreducible,
            false,
        ),
        ("import Right\nimport Left", Reducibility::Reducible, true),
    ] {
        let main = format!("prelude\n{imports}");
        let built = compiled(&[
            ("Main", &main),
            ("Left", LEFT),
            ("Right", RIGHT),
            ("Base", BASE),
        ]);
        for artifact in &built.artifacts {
            let decoded = metadata(&artifact.bytes);
            if artifact.name == name("Base") {
                assert_eq!(decoded.reducibility.len(), 1);
                assert!(decoded.reducibility_extra.is_empty());
            } else {
                assert!(decoded.reducibility.is_empty());
            }
            if artifact.name == name("Right") {
                assert_eq!(
                    decoded
                        .reducibility_extra
                        .iter()
                        .map(|row| row.status)
                        .collect::<Vec<_>>(),
                    [
                        ReducibilityStatus::Semireducible,
                        ReducibilityStatus::Irreducible
                    ]
                );
            }
            if artifact.name == name("Main") {
                assert!(decoded.reducibility_extra.is_empty());
            }
            assert!(decoded.uninterpreted.is_empty());
        }
        let receipt = imported(&built);
        assert_eq!(
            receipt
                .modules
                .iter()
                .map(|m| m.reducibility_extra)
                .sum::<usize>(),
            3
        );
        let before = ReducibilityTable::read(built.checked.checked.engine.environment()).unwrap();
        let after = ReducibilityTable::read(receipt.engine.environment()).unwrap();
        assert_eq!(before, after);
        assert_eq!(after.status(&name("alias")), expected);
        let checked = receipt.engine.check_source_files(
            &[b"def useAlias (A : Type) (x : A) : alias A := x"],
            &KVMap::new(),
            limits().source,
        );
        if accepts {
            checked.unwrap().into_complete().unwrap();
        } else {
            assert!(
                checked.is_err(),
                "an imported irreducible override must block unfolding"
            );
        }
        aliases::reference_import(
            &built,
            "prelude\nimport Init\nimport Main\nexample (A : Type) (x : A) : alias A := x",
            accepts,
        );
    }
}

#[test]
fn extra_reducibility_requires_its_own_import_closure_and_refusal_publishes_no_prefix() {
    use fln::source_check::modules::imported::SourceOleanImportError;
    use fln_elab::reducibility::{Reducibility, ReducibilityTable};
    use fln_olean::write::source::{SourceMetadata, encode_module_with_source_metadata};

    let built = compiled(&[
        ("Main", "prelude\nimport Base"),
        (
            "Base",
            "prelude\ndef alias (A : Type) : Type := A\nattribute [irreducible] alias",
        ),
    ]);
    let base = built
        .artifacts
        .iter()
        .find(|artifact| artifact.name == name("Base"))
        .unwrap();
    let override_name = name("Override");
    let metadata = SourceMetadata {
        reducibility_extra: vec![source_extensions::ReducibilityExtraEntry {
            scope: None,
            declaration: name("alias"),
            status: source_extensions::ReducibilityStatus::Reducible,
        }],
        ..SourceMetadata::default()
    };
    let encode = |imports: &[fln::OleanModuleImport]| {
        encode_module_with_source_metadata(
            fln::OleanModuleWriteInput {
                is_module: false,
                imports,
                constants: &[],
                extra_const_names: &[],
            },
            &metadata,
            fln::OleanWriteHeader {
                version: fln_olean::format::OLEAN_ACCEPTED_VERSIONS[0],
                flags: 1,
                lean_version: fln_olean::format::PIN_TAG.strip_prefix('v').unwrap(),
                githash: fln_olean::format::PIN_COMMIT,
                base_addr: 2 * fln_olean::format::REGION_ALIGN as u64,
            },
            OleanWriteBudget::default(),
        )
        .unwrap()
        .bytes
    };
    let valid = encode(&[fln::OleanModuleImport {
        module: base.name.clone(),
        import_all: false,
        is_exported: true,
        is_meta: false,
    }]);
    // Only the import edge changes. Base remains an independently admitted
    // root, so merely finding the declaration in the combined world is unsafe.
    let unrelated = encode(&[]);
    let initial = Engine::builder().build_empty();
    let root = initial.logical_root(&KVMap::new());
    let journal = fln_elab::reducibility::journal_digest(initial.environment());
    let activate = |artifact: &[u8]| {
        initial.import_olean_modules_for_source(
            &[
                OleanModuleInput {
                    name: &base.name,
                    artifact: &base.bytes,
                    server_artifact: None,
                    private_artifact: None,
                },
                OleanModuleInput {
                    name: &override_name,
                    artifact,
                    server_artifact: None,
                    private_artifact: None,
                },
            ],
            &[base.name.clone(), override_name.clone()],
            &KVMap::new(),
            SourceOleanImportLimits::new(OleanCheckLimits::new(
                4 * 1024 * 1024,
                limits().source.admission.kernel,
            )),
        )
    };
    let accepted = activate(&valid).unwrap().into_complete().unwrap();
    assert_eq!(
        ReducibilityTable::read(accepted.engine.environment())
            .unwrap()
            .status(&name("alias")),
        Reducibility::Reducible,
    );
    accepted
        .engine
        .check_source_files(
            &[b"def useAlias (A : Type) (x : A) : alias A := x"],
            &KVMap::new(),
            limits().source,
        )
        .unwrap()
        .into_complete()
        .unwrap();
    match activate(&unrelated).unwrap_err() {
        SourceOleanImportError::Metadata {
            module,
            declaration,
            reason,
        } => {
            assert_eq!(module, override_name);
            assert_eq!(declaration, name("alias"));
            assert_eq!(
                reason,
                "a reducibility override is outside this module's checked import closure"
            );
        }
        other => panic!("unexpected import refusal: {other:?}"),
    }
    assert!(initial.environment().is_empty());
    assert_eq!(initial.logical_root(&KVMap::new()), root);
    assert_eq!(
        fln_elab::reducibility::journal_digest(initial.environment()),
        journal
    );
    let recovered = activate(&valid).unwrap().into_complete().unwrap();
    assert_eq!(
        recovered.engine.logical_root(&KVMap::new()),
        accepted.engine.logical_root(&KVMap::new()),
    );
}

#[test]
fn imported_reducibility_artifacts_are_identical_after_cache_reuse() {
    let mut session = SourceModuleSession::new(
        Engine::builder().build_empty(),
        KVMap::new(),
        limits(),
        SourceModuleCacheLimits::default(),
    );
    let names = [name("Base"), name("Main")];
    let inputs = [
        SourceModuleInput {
            name: &names[0],
            source: b"prelude\ndef alias (A : Type) : Type := A\nattribute [irreducible] alias",
        },
        SourceModuleInput {
            name: &names[1],
            source: b"prelude\nimport Base\nset_option allowUnsafeReducibility true\nattribute [reducible] alias\nnoncomputable def useAlias (A : Type) (x : A) : alias A := x",
        },
    ];
    let cold = session
        .compile(&inputs, &names[1], OleanWriteBudget::default())
        .unwrap()
        .into_complete()
        .unwrap();
    let warm = session
        .compile(&inputs, &names[1], OleanWriteBudget::default())
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!((warm.reused_modules, warm.elaborated_modules), (2, 0));
    for (cold, warm) in cold.artifacts.iter().zip(&warm.artifacts) {
        assert_eq!(cold.bytes, warm.bytes);
    }
    let receipt = imported(&warm);
    assert_eq!(
        receipt
            .modules
            .iter()
            .map(|m| m.reducibility_extra)
            .sum::<usize>(),
        1
    );
    receipt
        .engine
        .check_source_files(
            &[b"def useAgain (A : Type) (x : A) : alias A := x"],
            &KVMap::new(),
            limits().source,
        )
        .unwrap()
        .into_complete()
        .unwrap();
}

#[test]
fn only_owned_class_rows_are_exported_across_a_diamond() {
    let built = compiled(&[
        (
            "Main",
            "prelude\nimport Left\nimport Right\nclass Outer (A : Type) where\n  apply : A -> A",
        ),
        ("Left", "prelude\nimport Base"),
        ("Right", "prelude\nimport Base"),
        ("Base", CLASS),
    ]);
    let counts: Vec<_> = built
        .artifacts
        .iter()
        .map(|a| (a.name.clone(), metadata(&a.bytes).classes.len()))
        .collect();
    assert_eq!(
        counts,
        [
            (name("Base"), 1),
            (name("Left"), 0),
            (name("Right"), 0),
            (name("Main"), 1)
        ]
    );
    let receipt = imported(&built);
    assert_eq!(receipt.modules.iter().map(|m| m.classes).sum::<usize>(), 2);
    for artifact in &built.artifacts {
        let rows = metadata(&artifact.bytes).reducibility;
        if matches!(artifact.name.to_display_string().as_str(), "Left" | "Right") {
            assert!(
                rows.is_empty(),
                "imports do not re-export another module's statuses"
            );
        }
    }
}

#[test]
fn output_parameters_and_output_only_universes_keep_the_pinned_metadata() {
    let built = compiled(&[(
        "Main",
        r#"prelude
axiom lcAny : Type
axiom lcErased : Type
def outParam.{u} (A : Sort u) : Sort u := A
class Convert.{u,v} (A : Type u) (B : outParam (Type v)) where
  convert : A -> B
class Carrier.{w} : Type (w + 1) where
  type : Type w
"#,
    )]);
    let rows = metadata(&built.artifacts[0].bytes).classes;
    assert_eq!(
        rows,
        [
            ClassEntry {
                name: name("Convert"),
                out_params: vec![1],
                out_level_params: vec![1]
            },
            ClassEntry {
                name: name("Carrier"),
                out_params: vec![],
                out_level_params: vec![0]
            },
        ]
    );
    let receipt = imported(&built);
    let registry =
        fln_elab::instances::InstanceRegistry::read(receipt.engine.environment()).unwrap();
    let params = registry
        .imported_class_parameters(&name("Convert"))
        .unwrap();
    assert_eq!(params.out_params, [1]);
    assert_eq!(params.out_level_params, [1]);
}

#[test]
fn warm_class_artifacts_remain_byte_identical_and_writer_failures_preserve_cache() {
    let mut session = SourceModuleSession::new(
        Engine::builder().build_empty(),
        KVMap::new(),
        limits(),
        SourceModuleCacheLimits::default(),
    );
    let module = name("Main");
    let inputs = [SourceModuleInput {
        name: &module,
        source: CLASS.as_bytes(),
    }];
    let cold = session
        .compile(&inputs, &module, OleanWriteBudget::default())
        .unwrap()
        .into_complete()
        .unwrap();
    let bytes = cold.artifacts[0].bytes.clone();
    let report = &cold.artifacts[0].report;
    let exact = OleanWriteBudget {
        max_bytes: report.file_bytes,
        max_objects: report.runtime_objects,
    };
    let warm = session
        .compile(&inputs, &module, exact)
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!((warm.reused_modules, warm.elaborated_modules), (1, 0));
    assert_eq!(warm.artifacts[0].bytes, bytes);
    for budget in [
        OleanWriteBudget {
            max_bytes: exact.max_bytes - 1,
            ..exact
        },
        OleanWriteBudget {
            max_objects: exact.max_objects - 1,
            ..exact
        },
    ] {
        let error = session.compile(&inputs, &module, budget).unwrap_err();
        assert_eq!(error.disposition(), ("resource", false, 3));
    }
    let recovered = session
        .compile(&inputs, &module, exact)
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(recovered.reused_modules, 1);
    assert_eq!(recovered.artifacts[0].bytes, bytes);
    imported(&recovered);
}

#[test]
fn polymorphic_instances_survive_compilation_and_dual_checked_import() {
    let initial = Engine::builder().build_empty();
    let root = initial.logical_root(&KVMap::new());
    let source = format!(
        "{CLASS}\naxiom lcAny : Type\naxiom lcErased : Type\ninstance mapperId (A : Type) : Mapper A := Mapper.mk (fun x => x)"
    );
    let built = build(&initial, &[("Main", &source)], OleanWriteBudget::default())
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(initial.logical_root(&KVMap::new()), root);
    let rows = metadata(&built.artifacts[0].bytes).instances;
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].declaration, name("mapperId"));
    assert_eq!(
        rows[0].keys,
        [
            source_extensions::DiscrTreeKey::Const(name("Mapper"), 1),
            source_extensions::DiscrTreeKey::Star
        ]
    );
    let receipt = imported(&built);
    assert_eq!(receipt.modules[0].instances, 1);
    receipt.engine.check_source_files(
        &[b"def useMapper (A : Type) (x : A) : A := Mapper.apply x\ndef mapperIdentity (A : Type) (P : A -> Prop) (x : A) (h : P x) : P (Mapper.apply x) := h"],
        &KVMap::new(), limits().source,
    ).unwrap().into_complete().unwrap();
}

#[test]
fn class_metadata_collection_is_bounded_and_does_not_modify_the_source_environment() {
    let built = compiled(&[("Main", CLASS)]);
    let env = built.checked.checked.engine.environment();
    let root = built.checked.checked.engine.logical_root(&KVMap::new());
    assert!(matches!(
        fln_elab::instances::export::classes(&fln::Environment::new(), env, 0),
        Err(fln_elab::instances::InstanceRegistryError::Limit)
    ));
    let (rows, work) = fln_elab::instances::export::classes(&fln::Environment::new(), env, 1000)
        .unwrap()
        .unwrap();
    assert_eq!(rows.len(), 1);
    assert!(work > 0);
    assert!(fln_elab::instances::export::classes(&fln::Environment::new(), env, work - 1).is_err());
    assert_eq!(
        built.checked.checked.engine.logical_root(&KVMap::new()),
        root
    );
}
