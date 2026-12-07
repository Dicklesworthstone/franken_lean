//! Supplied class applications select delta-deriving slots without replacing
//! fixed inputs, and retain ordinary admission, execution and module visibility.
#![forbid(unsafe_code)]

use fln::source_check::modules::{SourceModuleCheck, SourceModuleCheckLimits};
use fln::{
    Budget, ConstantInfo, Engine, EngineAdmissionLimits, EngineExecutionLimits, KVMap, Name,
    SourceCheckLimits, SourceModuleInput, VmExit,
};
use fln_core::expr::{Expr, ExprNode};
use fln_elab::instances::InstanceRegistry;

const STACK: usize = 8 * 1024 * 1024;

fn name(text: &str) -> Name {
    Name::from_components(text.split('.'))
}

fn limits() -> EngineAdmissionLimits {
    EngineAdmissionLimits::new(Budget::for_stack_bytes(STACK))
}

fn engine() -> Engine {
    Engine::with_source_seed(limits())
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

fn checked(base: &Engine, source: &str) -> Engine {
    base.check_source_files(
        &[source.as_bytes()],
        &KVMap::new(),
        SourceCheckLimits::new(limits()),
    )
    .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
    .into_complete()
    .expect("supplied-class dictionaries must pass both checkers")
    .engine
}

fn assert_class_arguments(base: &Engine, dictionary: &str, class: &str, arguments: &[&str]) {
    let Some(ConstantInfo::Defn(instance)) = base.environment().find(&name(dictionary)) else {
        panic!("missing derived dictionary {dictionary}");
    };
    for term in [&instance.base.type_, &instance.value] {
        assert!(!term.has_fvar());
        assert!(!term.has_expr_mvar());
        assert!(!term.has_level_mvar());
        assert!(!term.has_loose_bvars());
    }
    let mut head = &instance.base.type_;
    let mut actual = Vec::new();
    while let ExprNode::App { f, a } = head.node() {
        actual.push(a.clone());
        head = f;
    }
    actual.reverse();
    assert!(matches!(head.node(), ExprNode::Const { name: found, .. } if found == &name(class)));
    let expected: Vec<_> = arguments
        .iter()
        .map(|argument| Expr::const_(name(argument), Vec::new()))
        .collect();
    assert_eq!(actual, expected, "stored class arguments of {dictionary}");
}

fn execute_and_replay(base: &Engine, source: &str, expected: &[&str]) {
    let result = base
        .execute_source_definitions(
            &[source.as_bytes()],
            &KVMap::new(),
            EngineExecutionLimits::new(limits().kernel),
        )
        .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
        .into_complete()
        .expect("checked applied-class dictionaries execute natively");
    assert_eq!(result.executions.len(), expected.len());
    for (execution, expected) in result.executions.iter().zip(expected) {
        let VmExit::Returned(value) = &execution.exit else {
            panic!("the derived dictionary must return normally");
        };
        assert_eq!(fln::nat_decimal(&value.value).as_deref(), Some(*expected));
        let replay =
            fln::execute_flbc_artifact(&execution.flbc_artifact, &KVMap::new(), Default::default())
                .unwrap()
                .into_complete()
                .expect("the derived dictionary must survive bytecode serialization");
        let VmExit::Returned(value) = replay else {
            panic!("the derived dictionary must replay normally");
        };
        assert_eq!(fln::nat_decimal(&value.value).as_deref(), Some(*expected));
    }
}

const APPLICATIONS: &str = r#"
namespace Prefix
def Alias := Nat deriving HAdd Nat
def result : Nat := @HAdd.hAdd Nat Alias Nat instHAddNatAlias (7 : Nat) (8 : Nat)
theorem selected : result = 15 := rfl
end Prefix

namespace Hole
def Alias := Nat
deriving instance (HAdd _ (Nat)) for Alias
def result : Nat := @HAdd.hAdd Alias Nat Nat instHAddAliasNat (9 : Nat) (10 : Nat)
theorem selected : result = 19 := rfl
end Hole

namespace Explicit
def Alias := Nat
deriving instance HAdd Nat _ Alias for Alias
def result : Nat := @HAdd.hAdd Nat Alias Alias instHAddNatAlias (11 : Nat) (12 : Nat)
theorem selected : result = 23 := rfl
end Explicit

namespace Nested
def Family (A : Type) := A
class Pick (A B : Type) where
  value : Nat
instance : Pick (Family Nat) Nat := ⟨43⟩
def Alias := Nat deriving (Pick (Family Nat))
def result : Nat := @Pick.value (Family Nat) Alias (inferInstance : Pick (Family Nat) Alias)
theorem selected : result = 43 := rfl
end Nested
"#;

#[test]
fn supplied_arguments_control_slots_and_output_types_and_execute() {
    with_stack(|| {
        let result = checked(&engine(), APPLICATIONS);
        assert_class_arguments(
            &result,
            "Prefix.instHAddNatAlias",
            "HAdd",
            &["Nat", "Prefix.Alias", "Nat"],
        );
        assert_class_arguments(
            &result,
            "Hole.instHAddAliasNat",
            "HAdd",
            &["Hole.Alias", "Nat", "Nat"],
        );
        assert_class_arguments(
            &result,
            "Explicit.instHAddNatAlias",
            "HAdd",
            &["Nat", "Explicit.Alias", "Explicit.Alias"],
        );
        execute_and_replay(
            &result,
            "#eval Prefix.result\n#eval Hole.result\n#eval Explicit.result\n#eval Nested.result\n",
            &["15", "19", "23", "43"],
        );
    });
}

#[test]
fn supplied_numerals_produce_only_the_requested_instances() {
    with_stack(|| {
        let result = checked(
            &engine(),
            r#"
def Alias := Nat deriving OfNat _ 1
deriving instance (OfNat _ 2) for Alias
def one : Nat := @OfNat.ofNat Alias 1 (inferInstance : OfNat Alias 1)
def two : Nat := @OfNat.ofNat Alias 2 (inferInstance : OfNat Alias 2)
theorem selectedOne : one = 1 := rfl
theorem selectedTwo : two = 2 := rfl
"#,
        );
        execute_and_replay(&result, "#eval one\n#eval two\n", &["1", "2"]);
        assert!(
            result
                .check_source_files(
                    &[b"def missing : OfNat Alias 3 := inferInstance\n"],
                    &KVMap::new(),
                    SourceCheckLimits::new(limits()),
                )
                .is_err(),
            "fixed numeral arguments must not become a generic OfNat instance"
        );
        assert!(!result.environment().contains(&name("missing")));
    });
}

#[test]
fn invalid_or_fully_supplied_handlers_do_not_publish_a_successful_prefix() {
    with_stack(|| {
        let base = checked(&engine(), "def Alias := Nat\n");
        for source in [
            "deriving instance HAdd _ Nat, HAdd Nat Nat Nat for Alias\n",
            "deriving instance HAdd _ Nat, Nat Nat for Alias\n",
            "def Broken := Nat deriving OfNat _ 1, HAdd Nat Nat Nat\n",
            "inductive Family where | mk\nderiving instance SizeOf Nat for Family\n",
        ] {
            assert!(
                base.check_source_files(
                    &[source.as_bytes()],
                    &KVMap::new(),
                    SourceCheckLimits::new(limits()),
                )
                .is_err(),
                "unsupported application must refuse transactionally: {source}"
            );
            for declaration in ["instHAddAliasNat", "Broken", "Family"] {
                assert!(!base.environment().contains(&name(declaration)));
            }
        }
        let retried = checked(&base, "deriving instance HAdd _ Nat for Alias\n");
        assert!(retried.environment().contains(&name("instHAddAliasNat")));
        assert!(!retried.environment().contains(&name("instHAddAliasNat_1")));
    });
}

#[test]
fn written_parameters_and_reopened_body_parameters_keep_their_scopes() {
    with_stack(|| {
        let result = checked(
            &engine(),
            r#"
def Number := Nat
class Pick (A B : Type) where
  value : Nat
instance : Pick Number Nat := ⟨61⟩
def Alias (Number : Type) := Nat deriving Pick _root_.Number
theorem globalArgument (A : Type) :
  @Pick.value Number (Alias A) (inferInstance : Pick Number (Alias A)) = 61 := rfl
def result : Nat := @Pick.value Number (Alias Bool) (inferInstance : Pick Number (Alias Bool))
def Later (Number : Type) := Nat
deriving instance Pick Number for Later
theorem standaloneArgument (A : Type) :
  @Pick.value Number (Later A) (inferInstance : Pick Number (Later A)) = 61 := rfl
def laterResult : Nat := @Pick.value Number (Later Bool) (inferInstance : Pick Number (Later Bool))

namespace Signature
class Pick (A B : Type) where
  value : Nat
instance (A : Type) : Pick A Nat := ⟨67⟩
def Alias (SignatureParameter : Type) := Nat deriving Pick SignatureParameter
theorem writtenArgument (A : Type) :
  @Pick.value A (Alias A) (inferInstance : Pick A (Alias A)) = 67 := rfl
def result : Nat := @Pick.value Bool (Alias Bool) (inferInstance : Pick Bool (Alias Bool))
end Signature
"#,
        );
        execute_and_replay(
            &result,
            "#eval result\n#eval laterResult\n#eval Signature.result\n",
            &["61", "61", "67"],
        );
        assert!(
            result
                .check_source_files(
                    &[b"def Bad (HiddenParameter : Type) := Nat\nderiving instance Pick HiddenParameter for Bad\n"],
                    &KVMap::new(),
                    SourceCheckLimits::new(limits()),
                )
                .is_err(),
            "a standalone command cannot use the alias's reopened parameter names"
        );
        assert!(!result.environment().contains(&name("Bad")));
    });
}

fn checked_modules(base: &Engine, files: &[(&str, &str)]) -> SourceModuleCheck {
    let names: Vec<_> = files.iter().map(|(label, _)| name(label)).collect();
    let inputs: Vec<_> = files
        .iter()
        .zip(&names)
        .map(|((_, source), name)| SourceModuleInput {
            name,
            source: source.as_bytes(),
        })
        .collect();
    base.check_source_modules(
        &inputs,
        &names[0],
        &KVMap::new(),
        SourceModuleCheckLimits::new(SourceCheckLimits::new(limits())),
    )
    .unwrap_or_else(|error| panic!("{files:?}\n{error:?}"))
    .into_complete()
    .expect("applied-class dictionaries retain checked public and private worlds")
}

#[test]
fn applied_dictionaries_follow_alias_exposure_and_replay_after_import() {
    with_stack(|| {
        let base = engine();
        let api = r#"
module
prelude
public def Hidden := Nat deriving HAdd Nat
@[expose] public def Exposed := Nat
public section
deriving instance HAdd Nat _ Exposed for Exposed
end
"#;
        let local = checked_modules(&base, &[("Api", api)]);
        let imported = checked_modules(
            &base,
            &[
                (
                    "Main",
                    "module\nprelude\npublic import Api\npublic def addHidden (value : Hidden) : Nat := @HAdd.hAdd Nat Hidden Nat (inferInstance : HAdd Nat Hidden Nat) 3 value\npublic def addExposed (value : Exposed) : Exposed := @HAdd.hAdd Nat Exposed Exposed (inferInstance : HAdd Nat Exposed Exposed) 5 value\n",
                ),
                ("Api", api),
            ],
        );
        let public = imported.checked.engine.environment();
        for (label, exposed) in [("instHAddNatHidden", false), ("instHAddNatExposed", true)] {
            let dictionary_name = name(label);
            let Some(ConstantInfo::Defn(dictionary)) =
                local.checked.engine.environment().find(&dictionary_name)
            else {
                panic!("full module retains checked applied dictionary {label}");
            };
            if exposed {
                assert_eq!(
                    public.find(&dictionary_name),
                    Some(&ConstantInfo::Defn(dictionary.clone()))
                );
            } else {
                let Some(ConstantInfo::Axiom(interface)) = public.find(&dictionary_name) else {
                    panic!("hidden applied dictionary exports its checked interface");
                };
                assert_eq!(interface.base, dictionary.base);
                assert!(!interface.is_unsafe);
            }
            assert_eq!(
                InstanceRegistry::read(public)
                    .unwrap()
                    .candidates(&name("HAdd"))
                    .iter()
                    .filter(|row| row.declaration == dictionary_name)
                    .count(),
                1
            );
        }
        let legacy = checked_modules(&base, &[("Legacy", "prelude\nimport Api\n"), ("Api", api)]);
        let executable = checked(
            &legacy.checked.engine,
            "def hiddenSum : Nat := @HAdd.hAdd Nat Hidden Nat instHAddNatHidden (3 : Nat) (4 : Nat)\ndef exposedSum : Nat := @HAdd.hAdd Nat Exposed Exposed instHAddNatExposed (5 : Nat) (6 : Nat)\n",
        );
        execute_and_replay(
            &executable,
            "#eval hiddenSum\n#eval exposedSum\n",
            &["7", "11"],
        );
    });
}

#[test]
fn standalone_supplied_classes_refuse_section_capture_without_global_fallback() {
    with_stack(|| {
        let refuse = |base: &Engine, source: &str| {
            let options = KVMap::new();
            let original = base.logical_root(&options);
            let error = base
                .check_source_files(
                    &[source.as_bytes()],
                    &options,
                    SourceCheckLimits::new(limits()),
                )
                .expect_err("unsupported section capture must not choose a global substitute");
            let error = format!("{error:?}");
            assert!(error.contains("section"), "{source}\n{error}");
            assert_eq!(base.logical_root(&options), original);
        };
        let generic = checked(
            &engine(),
            "class Pick (A B : Type) where\n  value : Nat\ninstance (A : Type) : Pick A Nat := ⟨73⟩\ndef Alias := Nat\n",
        );
        refuse(
            &generic,
            "section\nvariable (A : Type)\nderiving instance Pick A for Alias\nend\n",
        );
        refuse(
            &generic,
            "section\nvariable (Pick : Type → Type)\nderiving instance Pick _ for Alias\nend\n",
        );

        let global = checked(
            &engine(),
            "def Number := Nat\nclass Pick (A B : Type) where\n  value : Nat\ninstance : Pick Number Nat := ⟨74⟩\ndef Alias := Nat\n",
        );
        refuse(
            &global,
            "section\nvariable (Number : Type)\nderiving instance Pick Number for Alias\nend\n",
        );
        let qualified = checked(
            &global,
            "section\nvariable (Number : Type)\nderiving instance Pick _root_.Number for Alias\nend\n",
        );
        execute_and_replay(
            &qualified,
            "#eval @Pick.value Number Alias (inferInstance : Pick Number Alias)\n",
            &["74"],
        );

        let provider = checked(
            &engine(),
            "class Token where\n  value : Nat\ninstance : Token := ⟨75⟩\nclass Pick (A B : Type) where\n  value : Nat\ninstance [Token] : Pick Bool Nat := ⟨Token.value⟩\ndef Alias := Nat\n",
        );
        refuse(
            &provider,
            "section\nvariable [Token]\nderiving instance Pick Bool for Alias\nend\n",
        );
        refuse(
            &provider,
            "set_option checkBinderAnnotations false\nsection\nvariable [unused : Nat]\nderiving instance Pick Bool for Alias\nend\n",
        );
    });
}
