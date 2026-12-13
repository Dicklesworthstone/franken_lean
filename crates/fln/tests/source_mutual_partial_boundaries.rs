//! Mutual partial groups preserve every checked interface and companion at module boundaries.
#![forbid(unsafe_code)]
use fln::source_check::modules::{
    SourceModuleBuildError, SourceModuleCheckError, SourceModuleCheckLimits,
    imported::SourceOleanImportLimits,
};
use fln::{
    Budget, Engine, EngineAdmissionLimits, EngineExecutionLimits, KVMap, Name, OleanCheckLimits,
    OleanModuleInput, OleanWriteBudget, SourceCheckLimits, SourceModuleInput,
};
use fln_env::constants::{ConstantInfo, DefinitionSafety};
fn n(text: &str) -> Name {
    Name::from_components(text.split('.'))
}
fn budget() -> Budget {
    Budget::for_stack_bytes(2 * 1024 * 1024)
}
fn limits() -> SourceModuleCheckLimits {
    SourceModuleCheckLimits::new(SourceCheckLimits::new(EngineAdmissionLimits::new(budget())))
}
// Under `prelude` the pin needs the compiler markers for Inhabited and
// the products, unit and equalities for generated matchers. As in early
// bootstrap, declare the data types before enabling equality elimination.
const COMPILER: &str = r#"unsafe axiom lcAny : Type
unsafe axiom lcErased : Type
universe v w
structure PProd (α : Sort v) (β : Sort w) where
  fst : α
  snd : β
set_option bootstrap.inductiveCheckResultingUniverse false in
inductive PUnit : Sort v where | unit
abbrev Unit : Type := PUnit
abbrev Unit.unit : Unit := PUnit.unit
"#;
const DATA: &str = r#"universe u
class Inhabited (α : Sort u) where
  default : α
def default {α : Sort u} [inst : Inhabited α] : α := Inhabited.default
inductive Flag where | stop | again
"#;
const EQUALITY: &str = r#"inductive Eq {α : Sort v} : α → α → Prop where | refl (a : α) : Eq a a
inductive HEq : {α : Sort v} → α → {β : Sort v} → β → Prop where
  | refl (a : α) : HEq a a
"#;
fn executable(body: &str) -> String {
    format!("prelude\n{COMPILER}{DATA}{EQUALITY}{body}")
}
const LIB: &str = r#"mutual
  partial def left (x : Flag) : Flag := match x with
    | Flag.stop => Flag.again
    | Flag.again => right Flag.stop
  partial def right (x : Flag) : Flag := match x with
    | Flag.stop => Flag.stop
    | Flag.again => left Flag.stop
end
mutual
  partial def keep {α : Type} (x : α) (flag : Flag) : α := match flag with
    | Flag.stop => x
    | Flag.again => relay x Flag.stop
  partial def relay {α : Type} (x : α) (flag : Flag) : α := match flag with
    | Flag.stop => x
    | Flag.again => keep x Flag.stop
end
"#;
const MAIN: &str = "prelude\nimport Lib\ndef after : Flag := left Flag.stop\ndef retained {α : Type} (x : α) : α := keep x Flag.again";
#[test]
fn mutual_companions_survive_export_reimport_and_execute_nonwitness_results() {
    let base = Engine::builder().build_empty();
    let source = executable(LIB);
    let lib = n("Lib");
    let main = n("Main");
    let build = base
        .compile_source_modules(
            &[
                SourceModuleInput {
                    name: &main,
                    source: MAIN.as_bytes(),
                },
                SourceModuleInput {
                    name: &lib,
                    source: source.as_bytes(),
                },
            ],
            &main,
            &KVMap::new(),
            limits(),
            OleanWriteBudget::default(),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(build.artifacts.len(), 2);
    let inputs: Vec<_> = build
        .artifacts
        .iter()
        .map(|a| OleanModuleInput {
            name: &a.name,
            artifact: &a.bytes,
            server_artifact: None,
            private_artifact: None,
        })
        .collect();
    let imported = base
        .import_olean_modules_for_source(
            &inputs,
            &[main],
            &KVMap::new(),
            SourceOleanImportLimits::new(OleanCheckLimits::new(4 * 1024 * 1024, budget())),
        )
        .unwrap()
        .into_complete()
        .unwrap()
        .engine;
    let original = build.checked.checked.engine.environment();
    assert_eq!(imported.environment().len(), original.len());
    for (name, value) in original.constants() {
        assert_eq!(
            imported.environment().find(name),
            Some(value),
            "{}",
            name.to_display_string()
        );
    }
    for text in ["left", "right", "keep", "relay"] {
        assert!(
            matches!(imported.environment().find(&n(text)), Some(ConstantInfo::Opaque(value)) if !value.is_unsafe && value.all.len()==2)
        );
        assert!(
            matches!(imported.environment().find(&n(&format!("{text}._unsafe_rec"))), Some(ConstantInfo::Defn(value)) if value.safety==DefinitionSafety::Partial && value.all.len()==2)
        );
    }
    let execution = imported
        .execute_source_definitions(
            &[b"#eval retained after"],
            &KVMap::new(),
            EngineExecutionLimits::new(budget()),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    let [value] = execution.executions.as_slice() else {
        panic!("one execution")
    };
    let fln::VmExit::Returned(returned) = &value.exit else {
        panic!("{value:?}")
    };
    assert_eq!(
        fln::vm_value_kind(&returned.value),
        fln_vm::interpreter::ValueKind::Ctor(1)
    );
    assert!(base.environment().is_empty());
}
#[test]
fn failed_safe_consumer_cannot_export_mutual_implementation_access() {
    let base = Engine::builder().build_empty();
    let source = executable(LIB);
    let lib = n("Lib");
    let main = n("Main");
    let bad = b"prelude\nimport Lib\ndef leak : Flag := left._unsafe_rec Flag.stop";
    let result = base.compile_source_modules(
        &[
            SourceModuleInput {
                name: &main,
                source: bad,
            },
            SourceModuleInput {
                name: &lib,
                source: source.as_bytes(),
            },
        ],
        &main,
        &KVMap::new(),
        limits(),
        OleanWriteBudget::default(),
    );
    let error = result.expect_err("safe consumer reached a private implementation");
    assert!(
        matches!(&error, SourceModuleBuildError::Check(SourceModuleCheckError::Source { module, .. }) if *module == main),
        "{error:?}"
    );
    assert!(error.to_string().contains("left._unsafe_rec"), "{error:?}");
    assert!(base.environment().is_empty());
}
#[test]
fn cancellation_at_group_and_module_publication_boundaries_returns_no_prefix() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    struct Stop {
        calls: AtomicUsize,
        at: usize,
    }
    impl fln::CancellationProbe for Stop {
        fn is_cancelled(&self) -> bool {
            self.calls.fetch_add(1, Ordering::Relaxed) + 1 >= self.at
        }
    }
    let base = Engine::builder().build_empty();
    let source = executable(LIB);
    let lib = n("Lib");
    let main = n("Main");
    let inputs = [
        SourceModuleInput {
            name: &main,
            source: MAIN.as_bytes(),
        },
        SourceModuleInput {
            name: &lib,
            source: source.as_bytes(),
        },
    ];
    let count = Stop {
        calls: AtomicUsize::new(0),
        at: usize::MAX,
    };
    base.check_source_modules_with_cancel(&inputs, &main, &KVMap::new(), limits(), Some(&count))
        .unwrap()
        .into_complete()
        .unwrap();
    let total = count.calls.load(Ordering::Relaxed);
    assert!(total > 4);
    for at in [1, total / 4, total / 2, 3 * total / 4, total] {
        let stop = Stop {
            calls: AtomicUsize::new(0),
            at,
        };
        assert!(matches!(
            base.check_source_modules_with_cancel(
                &inputs,
                &main,
                &KVMap::new(),
                limits(),
                Some(&stop)
            ),
            Ok(fln::Outcome::Inconclusive(_))
        ));
        assert!(base.environment().is_empty());
    }
    base.check_source_modules(&inputs, &main, &KVMap::new(), limits())
        .unwrap()
        .into_complete()
        .unwrap();
}

const LOCAL: &str = r#"partial def walk (answer flag : Flag) : Flag :=
  match flag with
  | Flag.stop => Flag.again
  | Flag.again =>
    let rec loop (cursor : Flag) : Flag :=
      match cursor with
      | Flag.stop => walk answer Flag.stop
      | Flag.again => loop Flag.stop
    loop flag
partial def localOnly (answer flag : Flag) : Flag :=
  let rec loop (cursor : Flag) : Flag :=
    match cursor with
    | Flag.stop => match answer with
      | Flag.stop => Flag.again
      | Flag.again => Flag.stop
    | Flag.again => loop Flag.stop
  loop flag
"#;
#[test]
fn bare_preludes_fail_before_compiling_the_partial_groups() {
    let base = Engine::builder().build_empty();
    for (name, body) in [("Lib", LIB), ("LocalClosures", LOCAL)] {
        let module = n(name);
        let source = format!("prelude\n{DATA}{body}");
        let error = base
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
            .expect_err("polymorphic data needs compiler markers");
        assert_eq!(error.disposition(), ("compilation", false, 1));
        assert!(
            matches!(
                &error,
                SourceModuleBuildError::Check(SourceModuleCheckError::Source {
                    module: failed,
                    error: fln::SourceCheckError::Command { error: cause, .. },
                }) if *failed == module && matches!(
                    cause.as_ref(),
                    fln::EngineExecutionError::MissingCompilerConstant { name } if *name == n("lcAny")
                )
            ),
            "{error:?}"
        );
        assert!(
            error.to_string().contains("Unknown constant `lcAny`"),
            "{error:?}"
        );
        assert!(base.environment().is_empty());
    }
}
#[test]
fn local_partial_closures_preserve_complete_groups_across_olean_import() {
    let source = executable(LOCAL);
    let base = Engine::builder().build_empty();
    let lib = n("LocalClosures");
    let build = base
        .compile_source_modules(
            &[SourceModuleInput {
                name: &lib,
                source: source.as_bytes(),
            }],
            &lib,
            &KVMap::new(),
            limits(),
            OleanWriteBudget::default(),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    let [artifact] = build.artifacts.as_slice() else {
        panic!("one complete module artifact")
    };
    let imported = base
        .import_olean_modules_for_source(
            &[OleanModuleInput {
                name: &lib,
                artifact: &artifact.bytes,
                server_artifact: None,
                private_artifact: None,
            }],
            std::slice::from_ref(&lib),
            &KVMap::new(),
            SourceOleanImportLimits::new(OleanCheckLimits::new(4 * 1024 * 1024, budget())),
        )
        .unwrap()
        .into_complete()
        .unwrap()
        .engine;
    let original = build.checked.checked.engine.environment();
    assert_eq!(original.len(), imported.environment().len());
    for (name, value) in original.constants() {
        assert_eq!(imported.environment().find(name), Some(value), "{name:?}");
    }
    for name in [n("walk"), n("walk.loop")] {
        let Some(ConstantInfo::Opaque(logical)) = imported.environment().find(&name) else {
            panic!("the owner/helper cycle needs an opaque logical interface: {name:?}")
        };
        assert!(!logical.is_unsafe);
        assert_eq!(logical.all.len(), 2);
        assert!(logical.all.contains(&n("walk")));
        assert!(logical.all.contains(&n("walk.loop")));
        let Some(ConstantInfo::Defn(executable)) =
            imported.environment().find(&Name::str(name, "_unsafe_rec"))
        else {
            panic!("the complete checked companion group must survive import")
        };
        assert_eq!(executable.safety, DefinitionSafety::Partial);
        assert_eq!(
            executable.all,
            logical
                .all
                .iter()
                .map(|name| Name::str(name.clone(), "_unsafe_rec"))
                .collect::<Vec<_>>()
        );
    }
    assert!(matches!(
        imported.environment().find(&n("localOnly")),
        Some(ConstantInfo::Defn(value)) if value.safety == DefinitionSafety::Safe
    ));
    assert!(matches!(
        imported.environment().find(&n("localOnly.loop")),
        Some(ConstantInfo::Opaque(value)) if !value.is_unsafe && value.all == [n("localOnly.loop")]
    ));
    assert!(!imported.environment().contains(&n("localOnly._unsafe_rec")));

    // These results differ from the closure's captured-parameter inhabitants.
    // The repeated localOnly calls must also keep independent captured values.
    let execution = imported
        .execute_source_definitions(
            &[b"#eval walk Flag.stop Flag.again\n#eval localOnly Flag.stop Flag.again\n#eval localOnly Flag.again Flag.again"],
            &KVMap::new(),
            EngineExecutionLimits::new(budget()),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    let values: Vec<_> = execution
        .executions
        .iter()
        .map(|execution| {
            let fln::VmExit::Returned(value) = &execution.exit else {
                panic!("the imported executable companion must return: {execution:?}")
            };
            fln::vm_value_kind(&value.value)
        })
        .collect();
    assert_eq!(
        values,
        [
            fln_vm::interpreter::ValueKind::Ctor(1),
            fln_vm::interpreter::ValueKind::Ctor(1),
            fln_vm::interpreter::ValueKind::Ctor(0),
        ]
    );
    assert!(base.environment().is_empty());
}
