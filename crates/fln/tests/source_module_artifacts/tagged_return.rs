//! Extern result tags retain their owner and visibility across artifact replay.
#![forbid(unsafe_code)]
use super::*;
use fln_elab::externs::tagged_return;
use std::collections::BTreeSet;

#[test]
fn tagged_return_metadata_survives_diamond_cache_and_persisted_readmission() {
    use fln::source_check::modules::persisted::{
        PersistedModules, SourceModuleKey, SourceModuleStore,
    };
    use fln::source_check::modules::reuse::CheckerIdentity;
    use std::cell::RefCell;
    use std::collections::BTreeMap;

    #[derive(Default)]
    struct Records(RefCell<BTreeMap<SourceModuleKey, Vec<u8>>>);
    impl SourceModuleStore for Records {
        fn load(&self, key: SourceModuleKey) -> Result<Option<Vec<u8>>, String> {
            Ok(self.0.borrow().get(&key).cloned())
        }
        fn save(&self, key: SourceModuleKey, bytes: &[u8]) -> Result<(), String> {
            self.0.borrow_mut().insert(key, bytes.to_vec());
            Ok(())
        }
    }

    // The pin retains arbitrary tag metadata and checks its ABI constraints
    // only when compiling a body. These axioms exercise metadata independently
    // of native extern code generation.
    let modules = [name("Lib"), name("Left"), name("Right"), name("Main")];
    let sources = [
        "prelude\nnamespace ABI\naxiom Value : Type\n@[tagged_return] axiom foreign : Value -> Value\nattribute [tagged_return] foreign\nend ABI",
        "prelude\nimport Lib\naxiom left : ABI.Value",
        "prelude\nimport Lib\naxiom right : ABI.Value",
        "prelude\nimport Left\nimport Right\naxiom use : ABI.Value",
    ];
    let inputs: Vec<_> = modules
        .iter()
        .zip(sources)
        .map(|(name, source)| SourceModuleInput {
            name,
            source: source.as_bytes(),
        })
        .collect();
    let initial = Engine::builder().build_empty();
    let root = initial.logical_root(&KVMap::new());
    let records = Records::default();
    let new_session = || {
        SourceModuleSession::new(
            initial.clone(),
            KVMap::new(),
            limits(),
            SourceModuleCacheLimits::default(),
        )
    };
    let compile = |session: &mut SourceModuleSession| {
        session
            .compile_with_records(
                &inputs,
                &modules[3],
                OleanWriteBudget::default(),
                Some(PersistedModules {
                    checker: CheckerIdentity::of_executable(b"checked-tagged-return-replay"),
                    store: &records,
                }),
                None,
            )
            .unwrap()
            .into_complete()
            .unwrap()
    };
    let mut session = new_session();
    let cold = compile(&mut session);
    assert_eq!((cold.elaborated_modules, cold.persisted_modules), (4, 0));
    let warm = compile(&mut session);
    assert_eq!((warm.reused_modules, warm.elaborated_modules), (4, 0));
    let restored = compile(&mut new_session());
    assert_eq!(
        (restored.persisted_modules, restored.elaborated_modules),
        (4, 0)
    );
    let expected = BTreeSet::from([name("ABI.foreign")]);
    for result in [&cold, &warm, &restored] {
        let env = result.checked.checked.engine.environment();
        assert_eq!(tagged_return::read(env).unwrap(), expected);
        assert!(tagged_return::read_compilations(env).unwrap().is_empty());
        assert_eq!(
            result.checked.checked.result_logical_root,
            cold.checked.checked.result_logical_root
        );
        for (original, actual) in cold.artifacts.iter().zip(&result.artifacts) {
            assert_eq!(actual.name, original.name);
            assert_eq!(actual.bytes, original.bytes);
            let decoded = metadata(&actual.bytes);
            if actual.name == modules[0] {
                assert_eq!(decoded.tagged_returns, [name("ABI.foreign")]);
            } else {
                assert!(
                    decoded.tagged_returns.is_empty(),
                    "importers cannot export inherited tags"
                );
            }
        }
    }
    let receipt = imported(&restored);
    assert_eq!(
        receipt
            .modules
            .iter()
            .map(|module| module.tagged_returns)
            .sum::<usize>(),
        1
    );
    assert_eq!(
        tagged_return::read(receipt.engine.environment()).unwrap(),
        expected
    );
    assert!(
        tagged_return::read_compilations(receipt.engine.environment())
            .unwrap()
            .is_empty()
    );
    assert_eq!(initial.logical_root(&KVMap::new()), root);
    assert!(initial.environment().is_empty());
}

#[test]
fn public_tagged_return_exports_do_not_reveal_private_tags() {
    let built = compiled(&[
        (
            "Lib",
            "module\nprelude\n@[tagged_return] public axiom visible : Type\n@[tagged_return] private axiom secret : Type",
        ),
        (
            "Main",
            "module\nprelude\npublic import Lib\npublic axiom use : visible",
        ),
    ]);
    let library = built
        .artifacts
        .iter()
        .find(|artifact| artifact.name == name("Lib"))
        .unwrap();
    assert!(library.companions.is_some());
    assert_eq!(metadata(&library.bytes).tagged_returns, [name("visible")]);
    let receipt = imported(&built);
    let private = Name::num(name("_private.Lib"), 0).append_core(&name("secret"));
    assert_eq!(
        tagged_return::read(receipt.engine.environment()).unwrap(),
        BTreeSet::from([name("visible"), private.clone()]),
    );
    let use_name = name("Use");
    let checked = receipt
        .check_source_modules(
            &[SourceModuleInput {
                name: &use_name,
                source: b"module\nprelude\npublic import Main\npublic axiom consumer : visible",
            }],
            &use_name,
            &KVMap::new(),
            limits(),
            None,
        )
        .unwrap()
        .into_complete()
        .unwrap();
    assert!(!checked.checked.engine.environment().contains(&private));
    assert_eq!(
        tagged_return::read(checked.checked.engine.environment()).unwrap(),
        BTreeSet::from([name("visible")]),
    );
}

#[test]
fn foreign_tagged_return_rows_require_an_admitted_owning_declaration() {
    use fln::source_check::modules::imported::SourceOleanImportError;
    use fln_olean::write::source::{SourceMetadata, encode_module_with_source_metadata};

    let built = compiled(&[
        ("Lib", "prelude\naxiom dependency : Type"),
        ("Main", "prelude\nimport Lib\naxiom localTag : Type"),
    ]);
    let library = built
        .artifacts
        .iter()
        .find(|artifact| artifact.name == name("Lib"))
        .unwrap();
    let constants = [built
        .checked
        .checked
        .engine
        .environment()
        .find(&name("localTag"))
        .unwrap()
        .clone()];
    let imports = [fln::OleanModuleImport {
        module: library.name.clone(),
        import_all: false,
        is_exported: true,
        is_meta: false,
    }];
    let encode = |declaration: &str| {
        encode_module_with_source_metadata(
            fln::OleanModuleWriteInput {
                is_module: false,
                imports: &imports,
                constants: &constants,
                extra_const_names: &[],
            },
            &SourceMetadata {
                tagged_returns: vec![name(declaration)],
                ..SourceMetadata::default()
            },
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
    let initial = Engine::builder().build_empty();
    let root = initial.logical_root(&KVMap::new());
    let main = name("Main");
    let activate = |artifact: &[u8], budget: SourceOleanImportLimits| {
        initial.import_olean_modules_for_source(
            &[
                OleanModuleInput {
                    name: &library.name,
                    artifact: &library.bytes,
                    server_artifact: None,
                    private_artifact: None,
                },
                OleanModuleInput {
                    name: &main,
                    artifact,
                    server_artifact: None,
                    private_artifact: None,
                },
            ],
            std::slice::from_ref(&main),
            &KVMap::new(),
            budget,
        )
    };
    let budget = || {
        SourceOleanImportLimits::new(OleanCheckLimits::new(
            4 << 20,
            limits().source.admission.kernel,
        ))
    };
    let valid = encode("localTag");
    let accepted = activate(&valid, budget()).unwrap().into_complete().unwrap();
    assert_eq!(
        tagged_return::read(accepted.engine.environment()).unwrap(),
        BTreeSet::from([name("localTag")]),
    );
    assert!(
        tagged_return::read_compilations(accepted.engine.environment())
            .unwrap()
            .is_empty()
    );
    for declaration in ["dependency", "missing"] {
        let error = activate(&encode(declaration), budget())
            .err()
            .unwrap_or_else(|| panic!("accepted foreign tagged_return owner: {declaration}"));
        assert!(
            matches!(error, SourceOleanImportError::Metadata { declaration: actual, .. } if actual == name(declaration))
        );
        assert_eq!(initial.logical_root(&KVMap::new()), root);
    }
    let mut exhausted = budget();
    exhausted.metadata.max_entries = 0;
    assert!(matches!(
        activate(&valid, exhausted),
        Err(SourceOleanImportError::Limit(_))
    ));
    let recovered = activate(&valid, budget()).unwrap().into_complete().unwrap();
    assert_eq!(
        recovered.engine.logical_root(&KVMap::new()),
        accepted.engine.logical_root(&KVMap::new())
    );
    assert_eq!(initial.logical_root(&KVMap::new()), root);
}
