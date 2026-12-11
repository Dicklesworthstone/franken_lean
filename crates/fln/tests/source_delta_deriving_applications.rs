//! Supplied class applications select delta-deriving slots without replacing
//! fixed inputs, and retain ordinary admission, execution and module visibility.
#![forbid(unsafe_code)]

use fln::source_check::modules::{SourceModuleCheck, SourceModuleCheckLimits};
use fln::{
    Budget, ConstantInfo, Engine, EngineAdmissionLimits, EngineExecutionLimits, KVMap, Name,
    SourceCheckLimits, SourceModuleInput, VmExit,
};
use fln_core::expr::{BinderInfo, Expr, ExprNode};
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

const CLOSURES: &str = r#"
namespace SectionCarrier
class Pick (A B : Type) where
  value : Nat
instance (A : Type) : Pick A Nat := ⟨73⟩
def Alias := Nat
section
variable (A : Type) (unused : Nat)
deriving instance Pick A for Alias
end
theorem selected (A : Type) : @Pick.value A Alias (inferInstance : Pick A Alias) = 73 := rfl
def result : Nat := @Pick.value Bool Alias (inferInstance : Pick Bool Alias)
end SectionCarrier

namespace SectionDictionary
class Token where
  value : Nat
instance : Token := ⟨75⟩
class Pick (A B : Type) where
  value : Nat
instance [Token] : Pick Bool Nat := ⟨Token.value⟩
def Alias := Nat
section
variable [Token] (unused : Nat)
deriving instance Pick Bool for Alias
end
theorem selected [Token] : @Pick.value Bool Alias (inferInstance : Pick Bool Alias) = Token.value := rfl
def result : Nat := @Pick.value Bool Alias (@instPickBoolAliasOfToken ⟨83⟩)
end SectionDictionary

namespace ForallDictionary
class Token where
  value : Nat
class Unused where
  value : Nat
class Pick (A B : Type) where
  value : Nat
instance [Token] : Pick Bool Nat := ⟨Token.value⟩
def Alias := Nat
deriving instance (∀ [Token] [Unused] (unused : Nat), Pick Bool _) for Alias
theorem selected [Token] : @Pick.value Bool Alias (inferInstance : Pick Bool Alias) = Token.value := rfl
def result : Nat := @Pick.value Bool Alias (@instPickBoolAliasOfToken ⟨89⟩)
end ForallDictionary

namespace DependentSection
class Indexed (A : Type) (value : A) (B : Type) where
  number : Nat
instance (A : Type) (value : A) : Indexed A value Nat := ⟨97⟩
def Alias := Nat
section
variable (A : Type) (value : A) (unused : Nat)
deriving instance Indexed A value for Alias
end
theorem selected (A : Type) (value : A) :
    @Indexed.number A value Alias (inferInstance : Indexed A value Alias) = 97 := rfl
def result : Nat := @Indexed.number Nat 5 Alias (inferInstance : Indexed Nat 5 Alias)
end DependentSection

namespace DependentForall
class Indexed (A : Type) (value : A) (B : Type) where
  number : Nat
instance (A : Type) (value : A) : Indexed A value Nat := ⟨99⟩
def Alias := Nat
deriving instance (∀ {A : Type} (value : A) (unused : Nat), Indexed A value _) for Alias
theorem selected (A : Type) (value : A) :
    @Indexed.number A value Alias (inferInstance : Indexed A value Alias) = 99 := rfl
def result : Nat := @Indexed.number Nat 5 Alias (inferInstance : Indexed Nat 5 Alias)
end DependentForall

namespace ClosureUniverses
universe u v
class Pick (A : Type u) (B : Type v) where
  value : Nat
instance (A : Type u) : Pick A Nat := ⟨101⟩
def Alias (B : Type v) := Nat
section
variable (A : Type u)
deriving instance Pick A for Alias
end
theorem selected (A : Type u) (B : Type v) :
    @Pick.value A (Alias B) (inferInstance : Pick A (Alias B)) = 101 := rfl
def result : Nat := @Pick.value Type (Alias Bool) (inferInstance : Pick Type (Alias Bool))
def reverse : Nat := @Pick.value Nat (Alias Type) (inferInstance : Pick Nat (Alias Type))
end ClosureUniverses

namespace ProviderDependency
class Token (A : outParam Type) where
  value : Nat
class Pick (B : Type) where
  value : Nat
instance (A : Type) [Token A] : Pick Nat := ⟨Token.value (A := A)⟩
def Alias := Nat
section
variable (A : Type) [Token A]
deriving instance Pick for Alias
end
def result : Nat := @Pick.value Alias (@instPickAliasOfToken Bool ⟨103⟩)
end ProviderDependency

namespace SuffixHypothesis
class Token where
  value : Nat
class Pick (A : Type) where
  value : Nat
instance [Token] : Pick Nat := ⟨Token.value⟩
def Alias := Nat deriving (∀ [Token], Pick _)
def result : Nat := @Pick.value Alias (@instPickAliasOfToken ⟨107⟩)
end SuffixHypothesis

namespace QualifiedSection
def Number := Nat
class Pick (A B : Type) where
  value : Nat
instance : Pick Number Nat := ⟨109⟩
def Alias := Nat
section
variable (Number : Type)
deriving instance Pick _root_.QualifiedSection.Number for Alias
end
def result : Nat := @Pick.value Number Alias (inferInstance : Pick Number Alias)
end QualifiedSection

namespace LocalHeadExpression
class Pick (A B : Type) where
  value : Nat
instance (A : Type) : Pick A Nat := ⟨113⟩
def Alias := Nat
section
variable (A : Type)
deriving instance (let family := Pick A; family _) for Alias
end
def result : Nat := @Pick.value Bool Alias (inferInstance : Pick Bool Alias)
end LocalHeadExpression

namespace ExplicitUniverses
universe u v
class Pick (A : Type u) (B : Type v) where
  value : Nat
instance (A : Type u) : Pick A Nat := ⟨117⟩
def Alias (B : Type u) := Nat
section
variable (A : Type v)
deriving instance Pick A for Alias
end
def result : Nat := @Pick.value Type (Alias Bool) (instPickAlias.{1, 0} Type Bool)
theorem selected : result = 117 := rfl
end ExplicitUniverses
"#;

#[test]
fn section_and_forall_closures_capture_only_inferable_dependencies() {
    with_stack(|| {
        let result = checked(&engine(), CLOSURES);
        let plain = BinderInfo::Default;
        let implicit = BinderInfo::Implicit;
        let instance = BinderInfo::InstImplicit;
        for (dictionary, expected) in [
            ("SectionCarrier.instPickAlias", vec![plain]),
            ("SectionDictionary.instPickBoolAliasOfToken", vec![instance]),
            ("ForallDictionary.instPickBoolAliasOfToken", vec![instance]),
            ("DependentSection.instIndexedAlias", vec![plain, plain]),
            ("DependentForall.instIndexedAlias", vec![implicit, plain]),
            ("ClosureUniverses.instPickAlias", vec![plain, plain]),
            (
                "ProviderDependency.instPickAliasOfToken",
                vec![plain, instance],
            ),
            ("SuffixHypothesis.instPickAliasOfToken", vec![instance]),
            ("QualifiedSection.instPickNumberAlias", vec![]),
            ("LocalHeadExpression.instPickAlias", vec![plain]),
            ("ExplicitUniverses.instPickAlias", vec![plain, plain]),
        ] {
            let Some(ConstantInfo::Defn(declaration)) =
                result.environment().find(&name(dictionary))
            else {
                panic!("missing checked closure {dictionary}");
            };
            for term in [&declaration.base.type_, &declaration.value] {
                assert!(!term.has_fvar(), "{dictionary}");
                assert!(!term.has_expr_mvar(), "{dictionary}");
                assert!(!term.has_level_mvar(), "{dictionary}");
                assert!(!term.has_loose_bvars(), "{dictionary}");
            }
            let mut actual = Vec::new();
            let mut type_ = &declaration.base.type_;
            while let ExprNode::ForallE {
                binder_info, body, ..
            } = type_.node()
            {
                actual.push(*binder_info);
                type_ = body;
            }
            assert_eq!(actual, expected, "exact retained binders of {dictionary}");
            if dictionary == "ClosureUniverses.instPickAlias"
                || dictionary == "ExplicitUniverses.instPickAlias"
            {
                assert_eq!(
                    declaration.base.level_params,
                    vec![name("u_1"), name("u_2")]
                );
            }
        }
        execute_and_replay(
            &result,
            "#eval SectionCarrier.result\n#eval SectionDictionary.result\n#eval ForallDictionary.result\n#eval DependentSection.result\n#eval DependentForall.result\n#eval ClosureUniverses.result\n#eval ClosureUniverses.reverse\n#eval ProviderDependency.result\n#eval SuffixHypothesis.result\n#eval QualifiedSection.result\n#eval LocalHeadExpression.result\n#eval ExplicitUniverses.result\n",
            &[
                "73", "83", "89", "97", "99", "101", "101", "103", "107", "109", "113", "117",
            ],
        );
    });
}

#[test]
fn closure_failures_preserve_scope_and_roll_back_the_complete_group() {
    with_stack(|| {
        let refuse = |base: &Engine, source: &str, expected: &str| {
            let options = KVMap::new();
            let original = base.logical_root(&options);
            let error = base
                .check_source_files(
                    &[source.as_bytes()],
                    &options,
                    SourceCheckLimits::new(limits()),
                )
                .expect_err("invalid closure must fail before any publication");
            let error = format!("{error:?}");
            assert!(error.contains(expected), "{source}\n{error}");
            assert_eq!(base.logical_root(&options), original);
        };
        let generic = checked(
            &engine(),
            "class Pick (A B : Type) where\n  value : Nat\ninstance (A : Type) : Pick A Nat := ⟨73⟩\ndef Alias := Nat\n",
        );
        refuse(
            &generic,
            "section\nvariable (Pick : Type → Type)\nderiving instance Pick _ for Alias\nend\n",
            "registered class application",
        );

        let global = checked(
            &engine(),
            "def Number := Nat\nclass Pick (A B : Type) where\n  value : Nat\ninstance : Pick Number Nat := ⟨74⟩\ndef Alias := Nat\n",
        );
        refuse(
            &global,
            "section\nvariable (Number : Type)\nderiving instance Pick Number for Alias\nend\n",
            "InstanceSynthesisRequired",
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
            "section\nvariable (provider : Token)\nderiving instance Pick Bool for Alias\nend\n",
            "UninferableParameter",
        );
        let unused = checked(
            &provider,
            "set_option checkBinderAnnotations false\nsection\nvariable [unused : Nat]\nderiving instance Pick Bool for Alias\nend\n",
        );
        assert_class_arguments(&unused, "instPickBoolAlias", "Pick", &["Bool", "Alias"]);

        let no_global = checked(
            &engine(),
            "class Token where\n  value : Nat\nclass Pick (A B : Type) where\n  value : Nat\ninstance [Token] : Pick Bool Nat := ⟨Token.value⟩\ndef Alias := Nat\n",
        );
        refuse(
            &no_global,
            "section\nvariable [Token]\ndef Bad := Nat deriving Pick Bool\nend\n",
            "InstanceSynthesisRequired",
        );
        refuse(
            &no_global,
            "deriving instance (∀ [Token], Pick Bool _), Pick Bool Nat for Alias\n",
            "UnsupportedHandler",
        );
        assert!(
            !no_global
                .environment()
                .contains(&name("instPickBoolAliasOfToken"))
        );
        let retried = checked(
            &no_global,
            "deriving instance (∀ [Token], Pick Bool _) for Alias\n",
        );
        assert!(
            retried
                .environment()
                .contains(&name("instPickBoolAliasOfToken"))
        );
        assert!(
            !retried
                .environment()
                .contains(&name("instPickBoolAliasOfToken_1"))
        );
    });
}
