//! Public proof tactics retain checked auxiliary bodies in the selected world
//! and publish only the pin's permitted interfaces.
#![forbid(unsafe_code)]

use fln::source_check::modules::{
    SourceModuleCacheLimits, SourceModuleCheck, SourceModuleCheckError, SourceModuleCheckLimits,
    SourceModuleSession, imported::SourceOleanImportLimits,
};
use fln::{
    Budget, ConstantInfo, Engine, EngineAdmissionLimits, KVMap, Name, OleanCheckLimits,
    OleanDecodeLimits, OleanModuleInput, OleanWalkBudget, OleanWriteBudget, Outcome,
    SourceCheckLimits, SourceModuleInput, olean_module_imports,
};
use std::collections::BTreeSet;
use std::path::PathBuf;

fn n(text: &str) -> Name {
    Name::from_components(text.split('.'))
}

fn private(module: &str, declaration: &str) -> Name {
    Name::num(n(&format!("_private.{module}")), 0).append_core(&n(declaration))
}

fn limits() -> SourceModuleCheckLimits {
    SourceModuleCheckLimits::new(SourceCheckLimits::new(EngineAdmissionLimits::new(
        Budget::for_stack_bytes(2 * 1024 * 1024),
    )))
}

fn check(files: &[(&str, &str)]) -> Result<Outcome<SourceModuleCheck>, SourceModuleCheckError> {
    let names: Vec<_> = files.iter().map(|(name, _)| n(name)).collect();
    let inputs: Vec<_> = files
        .iter()
        .zip(&names)
        .map(|((_, source), name)| SourceModuleInput {
            name,
            source: source.as_bytes(),
        })
        .collect();
    Engine::builder().build_empty().check_source_modules(
        &inputs,
        &names[0],
        &KVMap::new(),
        limits(),
    )
}

fn checked(files: &[(&str, &str)]) -> SourceModuleCheck {
    check(files)
        .unwrap_or_else(|error| panic!("{files:?}: {error:?}"))
        .into_complete()
        .unwrap()
}

fn auxiliaries(engine: &Engine, owner: &Name) -> Vec<Name> {
    engine
        .environment()
        .constants()
        .filter(|(name, _)| {
            name.parent() == *owner
                && matches!(name.leaf_view(), fln_core::name::LeafView::Str(part)
                    if part.starts_with("_proof_"))
        })
        .map(|(name, _)| name.clone())
        .collect()
}

const BASE: &str = "module\nprelude\n@[expose] public section\ninductive Truth : Prop where\n| make\nstructure Box : Type where\n  proof : Truth\nclass Law : Prop where\n  proof : Truth\nclass Pick : Type where\n  proof : Truth";
const HEADER: &str = "module\nprelude\npublic import Base\n";
// Exercise the public-only mode as well as the v4.36 default, which
// elaborates Prop-valued tactics privately and exports a proof interface.
const PUBLIC_PROOFS: &str = "set_option backward.proofsInPublic true\n";

#[test]
fn public_declarations_without_auxiliaries_keep_their_identity_predecessor() {
    let api = format!(
        "{HEADER}public theorem ordinary : Truth := Truth.make\n\
         public noncomputable def hidden : Box := Box.mk Truth.make\n\
         @[expose] public noncomputable def exposed : Box := Box.mk Truth.make\n\
         public instance ordinaryLaw : Law := Law.mk Truth.make\n\
         public noncomputable instance ordinaryPick : Pick := Pick.mk Truth.make\n"
    );
    let local = checked(&[("Api", &api), ("Base", BASE)]);
    let imported = checked(&[
        ("Main", "module\nprelude\npublic import Api"),
        ("Api", &api),
        ("Base", BASE),
    ]);
    for name in ["ordinary", "hidden", "ordinaryLaw"] {
        assert!(
            matches!(
                imported.checked.engine.environment().find(&n(name)),
                Some(ConstantInfo::Axiom(_))
            ),
            "{name}"
        );
    }
    for name in ["exposed", "ordinaryPick"] {
        assert!(
            matches!(
                imported.checked.engine.environment().find(&n(name)),
                Some(ConstantInfo::Defn(_))
            ),
            "{name}"
        );
    }
    for name in [
        "ordinary",
        "hidden",
        "exposed",
        "ordinaryLaw",
        "ordinaryPick",
    ] {
        assert!(auxiliaries(&local.checked.engine, &n(name)).is_empty());
        assert!(auxiliaries(&local.checked.engine, &private("Api", name)).is_empty());
    }
}

#[test]
fn hidden_public_theorems_keep_auxiliary_proofs_out_of_importers() {
    let api = format!(
        "{HEADER}private theorem secret : Truth := Truth.make\n\
         public theorem proof : Truth := by as_aux_lemma => exact secret\n"
    );
    let local = checked(&[("Api", &api), ("Base", BASE)]);
    let names = auxiliaries(&local.checked.engine, &private("Api", "proof"));
    assert_eq!(names, [private("Api", "proof._proof_1_1")]);
    for name in &names {
        assert!(matches!(
            local.checked.engine.environment().find(name),
            Some(ConstantInfo::Thm(_))
        ));
    }
    assert!(auxiliaries(&local.checked.engine, &n("proof")).is_empty());

    let imported = checked(&[
        (
            "Main",
            "module\nprelude\npublic import Api\npublic theorem useProof : Truth := proof",
        ),
        ("Api", &api),
        ("Base", BASE),
    ]);
    let environment = imported.checked.engine.environment();
    assert!(matches!(
        environment.find(&n("proof")),
        Some(ConstantInfo::Axiom(_))
    ));
    assert!(matches!(
        environment.find(&n("useProof")),
        Some(ConstantInfo::Thm(_))
    ));
    assert!(!environment.contains(&private("Api", "secret")));
    for name in names {
        assert!(!environment.contains(&name), "{name:?}");
    }
}

#[test]
fn hidden_definitions_and_both_kinds_of_instances_admit_auxiliary_predecessors() {
    let api = format!(
        "{HEADER}private theorem secret : Truth := Truth.make\n\
         public noncomputable def hidden : Box := Box.mk (by as_aux_lemma => exact secret)\n\
         @[no_expose] public noncomputable instance chosen : Pick := Pick.mk (by as_aux_lemma => exact secret)\n\
         public instance lawful : Law := by as_aux_lemma => exact Law.mk secret\n"
    );
    let local = checked(&[("Api", &api), ("Base", BASE)]);
    for owner in ["hidden", "chosen", "lawful"] {
        let names = auxiliaries(&local.checked.engine, &private("Api", owner));
        assert_eq!(names.len(), 1, "{owner}");
        assert!(matches!(
            local.checked.engine.environment().find(&names[0]),
            Some(ConstantInfo::Thm(_))
        ));
    }
    let imported = checked(&[
        (
            "Main",
            "module\nprelude\npublic import Api\npublic theorem fromDefinition : Truth := hidden.proof\npublic theorem fromInstance : Truth := Pick.proof\npublic theorem fromProofInstance : Truth := Law.proof",
        ),
        ("Api", &api),
        ("Base", BASE),
    ]);
    for owner in ["hidden", "chosen", "lawful"] {
        assert!(
            matches!(
                imported.checked.engine.environment().find(&n(owner)),
                Some(ConstantInfo::Axiom(_))
            ),
            "{owner}"
        );
        assert!(auxiliaries(&imported.checked.engine, &private("Api", owner)).is_empty());
    }
}

#[test]
fn exposed_data_and_proof_instances_export_auxiliary_signatures_without_bodies() {
    let api = format!(
        "{HEADER}{PUBLIC_PROOFS}@[expose] public noncomputable def exposed : Box := Box.mk (by as_aux_lemma => exact Truth.make)\n\
         @[expose] public instance exposedLaw : Law := by as_aux_lemma => exact Law.mk Truth.make\n\
         public noncomputable instance exposedPick : Pick := Pick.mk (by as_aux_lemma => exact Truth.make)\n"
    );
    let local = checked(&[("Api", &api), ("Base", BASE)]);
    let imported = checked(&[
        (
            "Main",
            "module\nprelude\npublic import Api\npublic theorem useExposed : Truth := exposed.proof",
        ),
        ("Api", &api),
        ("Base", BASE),
    ]);
    for owner in ["exposed", "exposedLaw", "exposedPick"] {
        let names = auxiliaries(&local.checked.engine, &n(owner));
        assert_eq!(names.len(), 1, "{owner}");
        let Some(ConstantInfo::Thm(theorem)) = local.checked.engine.environment().find(&names[0])
        else {
            panic!("the defining world must retain {owner}'s checked auxiliary proof");
        };
        let Some(ConstantInfo::Axiom(interface)) =
            imported.checked.engine.environment().find(&names[0])
        else {
            panic!("the exported world must receive only {owner}'s auxiliary signature");
        };
        assert_eq!(interface.base, theorem.base);
        assert!(!interface.is_unsafe);
        assert!(auxiliaries(&local.checked.engine, &private("Api", owner)).is_empty());
    }
    assert!(matches!(
        imported.checked.engine.environment().find(&n("exposed")),
        Some(ConstantInfo::Defn(_))
    ));
    assert!(matches!(
        imported
            .checked
            .engine
            .environment()
            .find(&n("exposedPick")),
        Some(ConstantInfo::Defn(_))
    ));
    assert!(matches!(
        imported.checked.engine.environment().find(&n("exposedLaw")),
        Some(ConstantInfo::Axiom(_))
    ));
}

#[test]
fn multiple_auxiliaries_leave_instance_and_simp_metadata_on_the_owner() {
    let base = Engine::with_source_seed(limits().source.admission)
        .unwrap()
        .into_complete()
        .unwrap();
    let names = [n("Main"), n("Api")];
    let api = "module\nprelude\npublic inductive OtherTruth : Prop where\n| make\npublic class Bundle : Prop where\n  left : True\n  right : OtherTruth\n@[simp] public instance bundled : Bundle := by\n  constructor\n  as_aux_lemma => exact True.intro\n  as_aux_lemma => exact OtherTruth.make";
    let local = base
        .check_source_modules(
            &[SourceModuleInput {
                name: &names[1],
                source: api.as_bytes(),
            }],
            &names[1],
            &KVMap::new(),
            limits(),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    let helpers = auxiliaries(&local.checked.engine, &private("Api", "bundled"));
    assert_eq!(helpers.len(), 2);
    let main = "module\nprelude\npublic import Api\npublic theorem byInstance : Bundle := by infer_instance\npublic theorem bySimp : Bundle := by simp";
    let imported = base
        .check_source_modules(
            &[
                SourceModuleInput {
                    name: &names[0],
                    source: main.as_bytes(),
                },
                SourceModuleInput {
                    name: &names[1],
                    source: api.as_bytes(),
                },
            ],
            &names[0],
            &KVMap::new(),
            limits(),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    for engine in [&local.checked.engine, &imported.checked.engine] {
        let registry = fln_elab::instances::InstanceRegistry::read(engine.environment()).unwrap();
        let [instance] = registry.candidates(&n("Bundle")) else {
            panic!("only the completed owner may become the class instance");
        };
        assert_eq!(instance.declaration, n("bundled"));
        let simp = fln_elab::source::scope::simp::read(engine.environment()).unwrap();
        assert_eq!(
            simp.iter()
                .filter(|entry| entry.declaration == n("bundled"))
                .count(),
            1
        );
        assert!(
            simp.iter()
                .all(|entry| !helpers.contains(&entry.declaration))
        );
    }
}

#[test]
fn anonymous_public_simp_instances_keep_namespaced_owner_metadata_after_auxiliaries() {
    let base = Engine::with_source_seed(limits().source.admission)
        .unwrap()
        .into_complete()
        .unwrap();
    let names = [n("Main"), n("Api")];
    let api = "module\nprelude\npublic inductive OtherTruth : Prop where\n| make\npublic class Bundle : Prop where\n  left : True\n  right : OtherTruth\nnamespace Rules\n@[simp] public instance : Bundle := by\n  constructor\n  as_aux_lemma => exact True.intro\n  as_aux_lemma => exact OtherTruth.make\nend Rules";
    let local = base
        .check_source_modules(
            &[SourceModuleInput {
                name: &names[1],
                source: api.as_bytes(),
            }],
            &names[1],
            &KVMap::new(),
            limits(),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    let registry =
        fln_elab::instances::InstanceRegistry::read(local.checked.engine.environment()).unwrap();
    let [instance] = registry.candidates(&n("Bundle")) else {
        panic!("the anonymous command must register exactly its checked owner");
    };
    let owner = instance.declaration.clone();
    assert_eq!(owner.parent(), n("Rules"));
    assert!(matches!(
        local.checked.engine.environment().find(&owner),
        Some(ConstantInfo::Thm(_))
    ));
    let private_owner = Name::num(n("_private.Api"), 0).append_core(&owner);
    let helpers = auxiliaries(&local.checked.engine, &private_owner);
    assert_eq!(helpers.len(), 2);
    for helper in &helpers {
        assert!(matches!(
            local.checked.engine.environment().find(helper),
            Some(ConstantInfo::Thm(_))
        ));
    }
    assert!(auxiliaries(&local.checked.engine, &owner).is_empty());

    let main = "module\nprelude\npublic import Api\npublic theorem byInstance : Bundle := by infer_instance\npublic theorem bySimp : Bundle := by simp";
    let imported = base
        .check_source_modules(
            &[
                SourceModuleInput {
                    name: &names[0],
                    source: main.as_bytes(),
                },
                SourceModuleInput {
                    name: &names[1],
                    source: api.as_bytes(),
                },
            ],
            &names[0],
            &KVMap::new(),
            limits(),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    assert!(matches!(
        imported.checked.engine.environment().find(&owner),
        Some(ConstantInfo::Axiom(_))
    ));
    for helper in &helpers {
        assert!(!imported.checked.engine.environment().contains(helper));
    }
    assert!(auxiliaries(&imported.checked.engine, &owner).is_empty());
    for engine in [&local.checked.engine, &imported.checked.engine] {
        let registry = fln_elab::instances::InstanceRegistry::read(engine.environment()).unwrap();
        let [instance] = registry.candidates(&n("Bundle")) else {
            panic!("auxiliary predecessors must not replace the anonymous instance owner");
        };
        assert_eq!(instance.declaration, owner);
        let simp = fln_elab::source::scope::simp::read(engine.environment()).unwrap();
        assert_eq!(
            simp.iter()
                .filter(|entry| entry.declaration == owner)
                .count(),
            1
        );
        assert!(
            simp.iter()
                .all(|entry| !helpers.contains(&entry.declaration))
        );
    }
}

#[test]
fn default_exposure_names_proofs_after_nested_tactics_and_separates_batch_goals() {
    let api = format!(
        "{HEADER}public inductive More : Prop where\n| make\n\
         public structure Both : Type where\n  first : Truth\n  second : More\n\
         private theorem secret : Truth := Truth.make\n\
         private theorem other : More := More.make\n\
         @[expose] public noncomputable def pair : Both := Both.mk ?_ ?_\n\
         where finally\n  · exact secret\n  · exact other\n\
         @[expose] public noncomputable def exposed : Box := Box.mk (by as_aux_lemma => exact secret)"
    );
    let local = checked(&[("Api", &api), ("Base", BASE)]);
    let imported = checked(&[
        (
            "Main",
            "module\nprelude\npublic import Api\npublic theorem one : Truth := pair.first\n\
             public theorem two : More := pair.second\npublic theorem three : Truth := exposed.proof",
        ),
        ("Api", &api),
        ("Base", BASE),
    ]);
    let private_env = local.checked.engine.environment();
    let public_env = imported.checked.engine.environment();
    for helper in ["secret", "other", "exposed._proof_1"] {
        let key = private("Api", helper);
        assert!(matches!(private_env.find(&key), Some(ConstantInfo::Thm(_))));
        assert!(!public_env.contains(&key));
    }
    for helper in ["pair._proof_1", "pair._proof_2", "exposed._proof_2"] {
        assert!(
            matches!(
                (private_env.find(&n(helper)), public_env.find(&n(helper))),
                (Some(ConstantInfo::Thm(body)), Some(ConstantInfo::Axiom(header)))
                    if body.base == header.base && !header.is_unsafe
            ),
            "{helper}"
        );
    }
}

#[test]
fn exposed_auxiliaries_cannot_borrow_private_bodies_or_header_dependencies() {
    for body in [
        "@[expose] public noncomputable def bad : Box := Box.mk (by as_aux_lemma => exact secret)",
        "@[expose] public instance bad : Law := by as_aux_lemma => exact Law.mk secret",
        "public noncomputable instance bad : Pick := Pick.mk (by as_aux_lemma => exact secret)",
        "public theorem bad (h : Hidden Truth) : Truth := by as_aux_lemma => exact h",
        "public theorem bad (P : Prop) (h : P) : Truth := by as_aux_lemma => exact h",
    ] {
        let api = format!(
            "{HEADER}{PUBLIC_PROOFS}private theorem secret : Truth := Truth.make\n\
             private noncomputable def Hidden (P : Prop) : Prop := P\n{body}\n"
        );
        assert!(
            matches!(
                check(&[("Api", &api), ("Base", BASE)]),
                Err(SourceModuleCheckError::Source { .. })
            ),
            "{body}"
        );
    }
}

#[test]
fn auxiliary_name_freshness_checks_the_private_predecessor_of_an_exposed_body() {
    let api = format!(
        "{HEADER}{PUBLIC_PROOFS}namespace exposed\nprivate theorem _proof_1 : Truth := Truth.make\nend exposed\n\
         @[expose] public noncomputable def exposed : Box := Box.mk (by as_aux_lemma => exact Truth.make)\n"
    );
    let checked = checked(&[("Api", &api), ("Base", BASE)]);
    assert!(
        checked
            .checked
            .engine
            .environment()
            .contains(&private("Api", "exposed._proof_1"))
    );
    assert_eq!(
        auxiliaries(&checked.checked.engine, &n("exposed")),
        [n("exposed._proof_2")]
    );
}

#[test]
fn a_failed_owner_rolls_back_its_auxiliaries_and_cached_public_interfaces() {
    let mut session = SourceModuleSession::new(
        Engine::builder().build_empty(),
        KVMap::new(),
        limits(),
        SourceModuleCacheLimits::default(),
    );
    let names = [n("Main"), n("Api")];
    let main = "module\nprelude\npublic import Api\npublic theorem consumer (P : Prop) (h : P) : P := api P h";
    let valid = "module\nprelude\npublic theorem api (P : Prop) (h : P) : P := by\n  have saved : P := by as_aux_lemma => exact h\n  exact saved";
    let inputs = [
        SourceModuleInput {
            name: &names[0],
            source: main.as_bytes(),
        },
        SourceModuleInput {
            name: &names[1],
            source: valid.as_bytes(),
        },
    ];
    let cold = session
        .check(&inputs, &names[0])
        .unwrap()
        .into_complete()
        .unwrap();
    let retained = session.retained_modules();
    for bad in [
        valid.replace("exact saved", "exact missing"),
        valid.replace("exact saved", "exact (fun (Q : Prop) (hq : Q) => hq)"),
    ] {
        let changed = [
            inputs[0],
            SourceModuleInput {
                name: &names[1],
                source: bad.as_bytes(),
            },
        ];
        assert!(matches!(
            session.check(&changed, &names[0]),
            Err(SourceModuleCheckError::Source { .. })
        ));
        assert_eq!(session.retained_modules(), retained);
        let recovered = session
            .check(&inputs, &names[0])
            .unwrap()
            .into_complete()
            .unwrap();
        assert_eq!(recovered.reused_modules, 2);
        assert_eq!(
            recovered.checked.checked.result_logical_root,
            cold.checked.checked.result_logical_root
        );
    }
}

#[test]
fn module_artifacts_retain_checked_auxiliaries_only_in_private_companions() {
    let initial = Engine::builder().build_empty();
    let module = n("Api");
    let source = "module\nprelude\npublic inductive Truth : Prop where\n| make\npublic theorem proof : Truth := by as_aux_lemma => exact Truth.make";
    let built = initial
        .compile_source_modules(
            &[SourceModuleInput {
                name: &module,
                source: source.as_bytes(),
            }],
            &module,
            &KVMap::new(),
            limits(),
            OleanWriteBudget::default(),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    let [artifact] = built.artifacts.as_slice() else {
        panic!("one source module must produce one artifact");
    };
    let public = fln_olean::region::OleanView::parse(&artifact.bytes)
        .unwrap()
        .module_data(OleanWalkBudget::default())
        .unwrap();
    assert!(public.const_names.contains(&n("proof").to_display_string()));
    let auxiliary = private("Api", "proof._proof_1_1");
    assert!(!public.const_names.contains(&auxiliary.to_display_string()));
    let parts = artifact.companions.as_ref().unwrap();
    let imported = initial
        .import_olean_modules_for_source(
            &[OleanModuleInput {
                name: &module,
                artifact: &artifact.bytes,
                server_artifact: Some(&parts.server),
                private_artifact: Some(&parts.private),
            }],
            std::slice::from_ref(&module),
            &KVMap::new(),
            SourceOleanImportLimits::new(OleanCheckLimits::new(
                4 * 1024 * 1024,
                limits().source.admission.kernel,
            )),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    assert!(matches!(
        imported.engine.environment().find(&auxiliary),
        Some(ConstantInfo::Thm(_))
    ));
    assert!(initial.environment().is_empty());
}

#[test]
fn public_partial_entry_points_do_not_drop_auxiliary_effects() {
    let plain = "module\nprelude\npublic partial def identity (P : Prop) (h : P) : P := h";
    let completed = checked(&[("Api", plain)]);
    assert!(matches!(
        completed.checked.engine.environment().find(&n("identity")),
        Some(ConstantInfo::Defn(_))
    ));
    let unsupported = "module\nprelude\npublic partial def identity (P : Prop) (h : P) : P := by as_aux_lemma => exact h";
    let error = check(&[("Api", unsupported)]).unwrap_err();
    let SourceModuleCheckError::Source { error, .. } = error else {
        panic!("an effectless partial entry must report the tactic capability boundary");
    };
    assert_eq!(error.disposition(), ("capability", false, 5));
}

#[test]
fn exhausted_public_proof_checking_never_publishes_a_proof_interface() {
    let base = Engine::builder().build_empty();
    let options = KVMap::new();
    let root = base.logical_root(&options);
    let module = n("Api");
    let mut starved = limits();
    starved.source.admission.kernel.steps = 0;
    let result = base.check_source_modules(
        &[SourceModuleInput {
            name: &module,
            source: b"module\nprelude\npublic theorem proof (P : Prop) (h : P) : P := by as_aux_lemma => exact h",
        }],
        &module,
        &options,
        starved,
    );
    assert!(matches!(result, Ok(Outcome::Inconclusive(_))), "{result:?}");
    assert_eq!(base.logical_root(&options), root);
    assert!(base.environment().is_empty());
}

fn pinned_lib() -> Option<PathBuf> {
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .or_else(|| {
            std::env::var_os("HOME").map(|home| {
                PathBuf::from(home).join(".elan/toolchains/leanprover--lean4---v4.36.0/lib/lean")
            })
        })
        .filter(|lib| lib.is_dir());
    assert!(
        lib.is_some() || std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "FLN_REQUIRE_REFERENCE is set but the pinned Reference lib/lean is absent"
    );
    lib
}

/// Lean realizes equation theorems in each module that uses them. At v4.36
/// the GetLit and TakeDrop copies agree exactly. ControlImpl and Monadic
/// export different proofs of the same statement. Public projection must
/// keep a single checked copy in both cases (`subsumesInfo`).
#[test]
fn a_public_import_keeps_one_copy_of_a_theorem_two_imported_modules_realize() {
    const STACK: usize = 256 * 1024 * 1024;
    let Some(lib) = pinned_lib() else {
        return;
    };
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let roots = [
                n("Init.Data.List.TakeDrop"),
                n("Init.Data.List.ControlImpl"),
                n("Init.Data.List.Monadic"),
            ];
            let mut pending = roots.to_vec();
            let mut seen = BTreeSet::new();
            let mut names = Vec::new();
            let mut parts = Vec::new();
            while let Some(module) = pending.pop() {
                if !seen.insert(module.clone()) {
                    continue;
                }
                let base = module
                    .to_display_string()
                    .split('.')
                    .fold(lib.clone(), |path, part| path.join(part))
                    .with_extension("olean");
                let exported = std::fs::read(&base).expect("pinned exported artifact");
                pending.extend(
                    olean_module_imports(&exported, OleanDecodeLimits::new(exported.len()))
                        .expect("pinned module imports"),
                );
                parts.push([
                    exported,
                    std::fs::read(base.with_extension("olean.server")).expect("server artifact"),
                    std::fs::read(base.with_extension("olean.private")).expect("private artifact"),
                ]);
                names.push(module);
            }
            let inputs: Vec<_> = names
                .iter()
                .zip(&parts)
                .map(|(name, [exported, server, private])| OleanModuleInput {
                    name,
                    artifact: exported,
                    server_artifact: Some(server),
                    private_artifact: Some(private),
                })
                .collect();
            let admission = EngineAdmissionLimits::new(Budget::for_stack_bytes(STACK));
            let imported = Engine::builder()
                .build_empty()
                .import_olean_modules_for_source(
                    &inputs,
                    &roots,
                    &KVMap::new(),
                    SourceOleanImportLimits::new(OleanCheckLimits::new(
                        256 * 1024 * 1024,
                        admission.kernel,
                    )),
                )
                .expect("the pinned TakeDrop closure passes both checker seats")
                .into_complete()
                .expect("the TakeDrop import finishes");
            let exported = |module: &str, theorem: &str| {
                imported
                    .checked
                    .modules
                    .iter()
                    .find(|checked| checked.name == n(module))
                    .and_then(|checked| {
                        checked
                            .decoded
                            .constants
                            .iter()
                            .find(|constant| *constant.name() == n(theorem))
                            .cloned()
                    })
                    .unwrap_or_else(|| panic!("{module} carries {theorem}"))
            };
            let drop_zero = exported("Init.Data.Array.GetLit", "List.drop.eq_1");
            assert_eq!(
                drop_zero,
                exported("Init.Data.List.TakeDrop", "List.drop.eq_1")
            );
            let repeated = "List.flatMapM.loop.eq_def";
            let (first, later) = (
                exported("Init.Data.List.ControlImpl", repeated),
                exported("Init.Data.List.Monadic", repeated),
            );
            assert_ne!(first, later, "the two copies differ");
            assert_eq!(
                first.constant_val().type_,
                later.constant_val().type_,
                "with one statement"
            );
            let client = n("Client");
            let source = "module\nprelude\npublic import Init.Data.List.TakeDrop\n\
                public import Init.Data.List.ControlImpl\npublic import Init.Data.List.Monadic\n\
                public theorem dropZero (xs : List Nat) : List.drop 0 xs = xs := List.drop.eq_1 xs";
            let mut session = SourceModuleSession::from_imports(
                imported,
                KVMap::new(),
                SourceModuleCheckLimits::new(SourceCheckLimits::new(admission)),
                SourceModuleCacheLimits::default(),
            );
            let checked = session
                .check(
                    &[SourceModuleInput {
                        name: &client,
                        source: source.as_bytes(),
                    }],
                    &client,
                )
                .unwrap_or_else(|error| panic!("{error:?}"))
                .into_complete()
                .expect("the public world over TakeDrop checks the client");
            let environment = checked.checked.checked.engine.environment();
            assert!(matches!(
                environment.find(&n("dropZero")),
                Some(ConstantInfo::Thm(_))
            ));
            // One copy, with the statement both modules export.
            assert_eq!(environment.find(&n("List.drop.eq_1")), Some(&drop_zero));
            assert!(matches!(
                environment.find(&n(repeated)),
                Some(kept @ ConstantInfo::Thm(_))
                    if kept.constant_val().type_ == first.constant_val().type_
            ));
        })
        .unwrap()
        .join()
        .unwrap();
}
