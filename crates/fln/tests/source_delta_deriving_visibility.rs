//! Definition aliases retain checked dictionary bodies across module boundaries.
#![forbid(unsafe_code)]

use fln::source_check::modules::{SourceModuleCheck, SourceModuleCheckLimits};
use fln::{
    Budget, ConstantInfo, Engine, EngineAdmissionLimits, EngineExecutionLimits, KVMap, Name,
    SourceCheckLimits, SourceModuleInput, VmExit,
};
use fln_elab::instances::InstanceRegistry;
use fln_elab::reducibility::{Reducibility, ReducibilityTable};

const STACK: usize = 8 * 1024 * 1024;

fn name(text: &str) -> Name {
    Name::from_components(text.split('.'))
}

fn private(module: &str, declaration: &str) -> Name {
    Name::num(name(&format!("_private.{module}")), 0).append_core(&name(declaration))
}

fn limits() -> SourceModuleCheckLimits {
    SourceModuleCheckLimits::new(SourceCheckLimits::new(EngineAdmissionLimits::new(
        Budget::for_stack_bytes(STACK),
    )))
}

fn engine() -> Engine {
    Engine::with_source_seed(limits().source.admission)
        .unwrap()
        .into_complete()
        .unwrap()
}

fn with_stack(run: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(run)
        .unwrap()
        .join()
        .unwrap();
}

fn checked(base: &Engine, files: &[(&str, &str)]) -> SourceModuleCheck {
    let names: Vec<_> = files.iter().map(|(label, _)| name(label)).collect();
    let inputs: Vec<_> = files
        .iter()
        .zip(&names)
        .map(|((_, source), name)| SourceModuleInput {
            name,
            source: source.as_bytes(),
        })
        .collect();
    base.check_source_modules(&inputs, &names[0], &KVMap::new(), limits())
        .unwrap_or_else(|error| panic!("{files:?}\n{error:?}"))
        .into_complete()
        .expect("both source worlds and every exported interface pass ordinary admission")
}

#[test]
fn delta_dictionary_exposure_follows_the_alias_for_suffix_and_standalone_deriving() {
    with_stack(|| {
        let base = engine();
        for (alias, declarations, exposed) in [
            (
                "Hidden",
                "public def Hidden := Nat deriving Inhabited",
                false,
            ),
            (
                "Exposed",
                "@[expose] public def Exposed := Nat deriving Inhabited",
                true,
            ),
            (
                "LaterHidden",
                "public def LaterHidden := Nat\n@[expose] public section\nderiving instance Inhabited for LaterHidden\nend",
                false,
            ),
            (
                "LaterExposed",
                "@[expose] public def LaterExposed := Nat\npublic section\nderiving instance Inhabited for LaterExposed\nend",
                true,
            ),
        ] {
            let api = format!("module\nprelude\n{declarations}\n");
            let local = checked(&base, &[("Api", &api)]);
            let dictionary_name = name(&format!("instInhabited{alias}"));
            let Some(ConstantInfo::Defn(dictionary)) =
                local.checked.engine.environment().find(&dictionary_name)
            else {
                panic!("the full world must retain the actual derived dictionary");
            };
            assert!(
                !local
                    .checked
                    .engine
                    .environment()
                    .contains(&Name::str(dictionary_name.clone(), "default")),
                "delta deriving does not generate an inductive default helper"
            );
            let client = format!(
                "module\nprelude\npublic import Api\npublic def selected : {alias} := default\n"
            );
            let imported = checked(&base, &[("Main", &client), ("Api", &api)]);
            let public = imported.checked.engine.environment();
            if exposed {
                assert_eq!(
                    public.find(&dictionary_name),
                    Some(&ConstantInfo::Defn(dictionary.clone()))
                );
                assert!(matches!(
                    public.find(&name(alias)),
                    Some(ConstantInfo::Defn(_))
                ));
            } else {
                let Some(ConstantInfo::Axiom(interface)) = public.find(&dictionary_name) else {
                    panic!("a modern import receives the hidden dictionary's checked signature");
                };
                assert_eq!(interface.base, dictionary.base);
                assert!(!interface.is_unsafe);
                assert!(matches!(
                    public.find(&name(alias)),
                    Some(ConstantInfo::Axiom(_))
                ));
            }
            assert_eq!(
                ReducibilityTable::effective(public)
                    .unwrap()
                    .status(&dictionary_name),
                Reducibility::InstanceReducible
            );
            assert_eq!(
                InstanceRegistry::read(public)
                    .unwrap()
                    .candidates(&name("Inhabited"))
                    .iter()
                    .filter(|row| row.declaration == dictionary_name)
                    .count(),
                1
            );
            let legacy = checked(&base, &[("Legacy", "prelude\nimport Api\n"), ("Api", &api)]);
            assert_eq!(
                legacy.checked.engine.environment().find(&dictionary_name),
                Some(&ConstantInfo::Defn(dictionary.clone()))
            );
        }
    });
}

#[test]
fn prop_valued_delta_instances_retain_theorems_and_publish_checked_interfaces() {
    with_stack(|| {
        let base = engine();
        let api = r#"
module
prelude
public class Witness (A : Type) : Prop where
  proof : True
public instance natWitness : Witness Nat where
  proof := True.intro
public def Hidden := Nat deriving Witness
@[expose] public def Exposed := Nat deriving Witness
"#;
        let local = checked(&base, &[("Api", api)]);
        let imported = checked(
            &base,
            &[
                (
                    "Main",
                    "module\nprelude\npublic import Api\npublic theorem hiddenWitness : Witness Hidden := inferInstance\npublic theorem exposedWitness : Witness Exposed := inferInstance\n",
                ),
                ("Api", api),
            ],
        );
        let public = imported.checked.engine.environment();
        for label in ["instWitnessHidden", "instWitnessExposed"] {
            let label = name(label);
            let Some(ConstantInfo::Thm(theorem)) = local.checked.engine.environment().find(&label)
            else {
                panic!("a Prop-valued derived dictionary must retain its theorem kind");
            };
            let Some(ConstantInfo::Axiom(interface)) = public.find(&label) else {
                panic!("the derived proof body must remain private even for an exposed alias");
            };
            assert_eq!(interface.base, theorem.base);
            assert!(!interface.is_unsafe);
            assert_eq!(
                ReducibilityTable::effective(public).unwrap().status(&label),
                Reducibility::Semireducible
            );
        }
    });
}

#[test]
fn public_and_hidden_aliases_resolve_underlying_instances_in_their_own_world() {
    with_stack(|| {
        let base = engine();
        let api = r#"
module
prelude
public class Mark (A : Type) where
  value : Nat
public instance publicNat : Mark Nat where
  value := 7
private instance secretNat : Mark Nat where
  value := 99
public def Hidden := Nat deriving Mark
@[expose] public def Exposed := Nat deriving Mark
theorem hiddenSelected : Mark.value (A := Hidden) = 99 := by rfl
theorem exposedSelected : Mark.value (A := Exposed) = 7 := by rfl
"#;
        checked(&base, &[("Api", api)]);
        let imported = checked(
            &base,
            &[
                (
                    "Main",
                    "module\nprelude\npublic import Api\npublic def hiddenDictionary : Mark Hidden := inferInstance\npublic def exposedDictionary : Mark Exposed := inferInstance\n",
                ),
                ("Api", api),
            ],
        );
        let public = imported.checked.engine.environment();
        assert!(!public.contains(&private("Api", "secretNat")));
        assert!(matches!(
            public.find(&name("instMarkHidden")),
            Some(ConstantInfo::Axiom(_))
        ));
        assert!(matches!(
            public.find(&name("instMarkExposed")),
            Some(ConstantInfo::Defn(_))
        ));

        // Legacy imports intentionally receive the complete checked module.
        // Compile the actual retained dictionaries, including the private
        // underlying instance, and replay their serialized executable result.
        let legacy = checked(&base, &[("Legacy", "prelude\nimport Api\n"), ("Api", api)]);
        let executed = legacy
            .checked
            .engine
            .execute_source_definitions(
                &[b"#eval Mark.value (A := Hidden)\n#eval Mark.value (A := Exposed)\n"],
                &KVMap::new(),
                EngineExecutionLimits::new(limits().source.admission.kernel),
            )
            .unwrap()
            .into_complete()
            .expect("imported checked private dictionaries compile and execute");
        assert_eq!(executed.executions.len(), 2);
        for (execution, expected) in executed.executions.iter().zip(["99", "7"]) {
            let VmExit::Returned(value) = &execution.exit else {
                panic!("the imported derived dictionary must return normally");
            };
            assert_eq!(fln::nat_decimal(&value.value).as_deref(), Some(expected));
            let replay = fln::execute_flbc_artifact(
                &execution.flbc_artifact,
                &KVMap::new(),
                Default::default(),
            )
            .unwrap()
            .into_complete()
            .expect("compiled imported dictionaries survive canonical bytecode replay");
            let VmExit::Returned(value) = replay else {
                panic!("the replayed derived dictionary must return normally");
            };
            assert_eq!(fln::nat_decimal(&value.value).as_deref(), Some(expected));
        }
    });
}

#[test]
fn definition_suffixes_and_standalone_commands_keep_their_distinct_namespaces() {
    with_stack(|| {
        let base = engine();
        let api = "module\nprelude\npublic def MyLib.MyNat := Nat deriving Inhabited\npublic section\nderiving instance Inhabited for MyLib.MyNat\nend\n";
        let local = checked(&base, &[("Api", api)]);
        let imported = checked(
            &base,
            &[
                ("Main", "module\nprelude\npublic import Api\n"),
                ("Api", api),
            ],
        );
        for label in ["MyLib.instInhabitedMyNat", "instInhabitedMyNat"] {
            assert!(matches!(
                local.checked.engine.environment().find(&name(label)),
                Some(ConstantInfo::Defn(_))
            ));
            assert!(matches!(
                imported.checked.engine.environment().find(&name(label)),
                Some(ConstantInfo::Axiom(_))
            ));
        }
    });
}

#[test]
fn noncomputable_delta_dictionaries_keep_their_tag_in_both_module_worlds() {
    with_stack(|| {
        let base = engine();
        let api = "module\nprelude\nnoncomputable section\npublic def Alias := Nat deriving Inhabited\nend\n";
        let local = checked(&base, &[("Api", api)]);
        let imported = checked(
            &base,
            &[
                ("Main", "module\nprelude\npublic import Api\n"),
                ("Api", api),
            ],
        );
        let label = name("instInhabitedAlias");
        for environment in [
            local.checked.engine.environment(),
            imported.checked.engine.environment(),
        ] {
            assert!(
                fln_elab::noncomputable::read(environment)
                    .unwrap()
                    .contains(&label)
            );
        }
        assert!(matches!(
            local.checked.engine.environment().find(&label),
            Some(ConstantInfo::Defn(_))
        ));
        assert!(matches!(
            imported.checked.engine.environment().find(&label),
            Some(ConstantInfo::Axiom(_))
        ));
    });
}
