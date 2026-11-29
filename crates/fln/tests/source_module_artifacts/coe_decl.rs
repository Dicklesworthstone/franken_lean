//! Coercion expansion tags retain their checked owner across library boundaries.
#![forbid(unsafe_code)]
use super::*;
use std::collections::BTreeSet;

const LIBRARY: &str = r#"prelude
namespace Tagged
@[coe_decl] axiom carrier : Type
@[coe_decl] inductive Choice where | first | second
@[coe_decl] abbrev wrap (x : Choice) : Choice := x
@[coe_decl] theorem identity (P : Prop) (h : P) : P := h
@[coe] def printed (x : Choice) : Choice := x
attribute [coe_decl] Choice.first wrap
end Tagged
"#;

fn expected() -> BTreeSet<Name> {
    [
        "Tagged.carrier",
        "Tagged.Choice",
        "Tagged.wrap",
        "Tagged.identity",
        "Tagged.Choice.first",
    ]
    .into_iter()
    .map(name)
    .collect()
}

#[test]
fn owned_coe_decl_tags_survive_diamond_cache_and_persisted_readmission() {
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

    let initial = Engine::builder().build_empty();
    let root = initial.logical_root(&KVMap::new());
    let modules = [name("Lib"), name("Left"), name("Right"), name("Main")];
    let sources = [
        LIBRARY,
        "prelude\nimport Lib\ndef left : Tagged.Choice := Tagged.wrap Tagged.Choice.first",
        "prelude\nimport Lib\ndef right : Tagged.Choice := Tagged.Choice.second",
        "prelude\nimport Left\nimport Right\ndef use : Tagged.Choice := left",
    ];
    let inputs: Vec<_> = modules
        .iter()
        .zip(sources)
        .map(|(name, source)| SourceModuleInput {
            name,
            source: source.as_bytes(),
        })
        .collect();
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
                    checker: CheckerIdentity::of_executable(b"checked-coe-decl-replay"),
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
    for result in [&cold, &warm, &restored] {
        let env = result.checked.checked.engine.environment();
        assert_eq!(fln_elab::coe_decl::read(env).unwrap(), expected());
        assert!(!fln_elab::coe_decl::has_tag(env, &name("Tagged.wrap._lambda.child")).unwrap());
        assert!(!fln_elab::coe_decl::has_tag(env, &name("Tagged.printed")).unwrap());
        assert_eq!(
            result.checked.checked.result_logical_root,
            cold.checked.checked.result_logical_root
        );
        for (original, actual) in cold.artifacts.iter().zip(&result.artifacts) {
            assert_eq!(actual.name, original.name);
            assert_eq!(actual.bytes, original.bytes);
            let decoded = metadata(&actual.bytes);
            if actual.name == modules[0] {
                assert_eq!(
                    decoded.coe_decls.into_iter().collect::<BTreeSet<_>>(),
                    expected()
                );
                assert_eq!(decoded.coercions.len(), 1);
                assert_eq!(decoded.coercions[0].declaration, name("Tagged.printed"));
            } else {
                assert!(
                    decoded.coe_decls.is_empty(),
                    "an importer cannot export another module's tags"
                );
                assert!(decoded.coercions.is_empty());
            }
        }
    }
    let receipt = imported(&restored);
    assert_eq!(
        receipt
            .modules
            .iter()
            .map(|module| module.coe_decls)
            .sum::<usize>(),
        5
    );
    assert_eq!(
        fln_elab::coe_decl::read(receipt.engine.environment()).unwrap(),
        expected()
    );
    assert_eq!(initial.logical_root(&KVMap::new()), root);
    assert!(initial.environment().is_empty());

    // The optional pinned oracle reads our artifact; no source for Lib is present.
    aliases::reference_import(
        &restored,
        r#"prelude
import Lean
import Main
run_cmd do
  let env ← Lean.getEnv
  for n in [`Tagged.carrier, `Tagged.Choice, `Tagged.wrap, `Tagged.identity, `Tagged.Choice.first] do
    unless Lean.Meta.isCoeDecl env n do
      throwError "missing coe_decl tag for {n}"
  for n in [`Tagged.printed, `Tagged.wrap._lambda.child] do
    if Lean.Meta.isCoeDecl env n then
      throwError "unexpected coe_decl tag for {n}"
"#,
        true,
    );
}

#[test]
fn foreign_coe_decl_rows_require_an_admitted_owning_declaration() {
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
                coe_decls: vec![name(declaration)],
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
    assert!(fln_elab::coe_decl::has_tag(accepted.engine.environment(), &name("localTag")).unwrap());
    assert_eq!(
        accepted
            .modules
            .iter()
            .map(|module| module.coe_decls)
            .sum::<usize>(),
        1
    );
    for declaration in ["dependency", "missing"] {
        let error = activate(&encode(declaration), budget())
            .err()
            .unwrap_or_else(|| panic!("accepted foreign coe_decl owner: {declaration}"));
        assert!(
            matches!(error, SourceOleanImportError::Metadata { declaration: actual, .. } if actual == name(declaration)),
            "{declaration}"
        );
        assert_eq!(initial.logical_root(&KVMap::new()), root);
        assert!(initial.environment().is_empty());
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

#[test]
fn public_coe_decl_exports_do_not_reveal_private_tags() {
    let built = compiled(&[
        (
            "Lib",
            "module\nprelude\n@[coe_decl] public axiom visible : Type\n@[coe_decl] private axiom secret : Type",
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
    assert_eq!(metadata(&library.bytes).coe_decls, [name("visible")]);
    let receipt = imported(&built);
    let private = Name::num(name("_private.Lib"), 0).append_core(&name("secret"));
    assert_eq!(
        fln_elab::coe_decl::read(receipt.engine.environment()).unwrap(),
        BTreeSet::from([name("visible"), private.clone()])
    );
    assert!(receipt.engine.environment().contains(&private));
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
    assert!(
        checked
            .checked
            .engine
            .environment()
            .contains(&name("visible"))
    );
    assert_eq!(
        fln_elab::coe_decl::read(checked.checked.engine.environment()).unwrap(),
        BTreeSet::from([name("visible")])
    );
}
