//! Bare multiparameter delta deriving follows the pinned mkInst search order.
//! Ordinary input holes become universally quantified parameters, output holes
//! remain inferable, and dependent instance diamonds are checked at the alias.
#![forbid(unsafe_code)]

use fln::{
    Budget, Engine, EngineAdmissionLimits, EngineExecutionLimits, KVMap, Name, SourceCheckLimits,
    VmExit,
};
use fln_core::expr::{BinderInfo, ExprNode};
use fln_env::constants::ConstantInfo;

fn n(text: &str) -> Name {
    Name::from_components(text.split('.'))
}

fn limits() -> EngineAdmissionLimits {
    EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024))
}

fn engine() -> Engine {
    Engine::with_source_seed(limits())
        .unwrap()
        .into_complete()
        .unwrap()
}

fn checked(base: &Engine, source: &str) -> Engine {
    base.check_source_files(
        &[source.as_bytes()],
        &KVMap::new(),
        SourceCheckLimits::new(limits()),
    )
    .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
    .into_complete()
    .expect("the complete deriving command must pass both checkers")
    .engine
}

const SLOT_ORDER: &str = r#"
namespace Both
class Pair (A B : Type) where
  value : Nat
instance (B : Type) : Pair Nat B := ⟨11⟩
instance (A : Type) : Pair A Nat := ⟨22⟩
def Alias := Nat deriving Pair
theorem first (B : Type) : @Pair.value Alias B (instPairAlias B) = 11 := rfl
end Both

namespace Right
class Pair (A B : Type) where
  value : Nat
instance (A : Type) : Pair A Nat := ⟨22⟩
def Alias := Nat deriving Pair
theorem second (A : Type) : @Pair.value A Alias (instPairAlias A) = 22 := rfl
end Right

namespace Dependent
class C (A : Sort u) (a : A) where
  value : Nat
instance : C Type Prop := ⟨31⟩
def Alias := Prop deriving C
theorem dependent : @C.value Type Alias instCTypeAlias = 31 := rfl
end Dependent
"#;

#[test]
fn slots_follow_declaration_order_and_failed_trials_restore_dependencies() {
    let result = checked(&engine(), SLOT_ORDER);
    for name in ["Both.instPairAlias", "Right.instPairAlias"] {
        let Some(ConstantInfo::Defn(instance)) = result.environment().find(&n(name)) else {
            panic!("missing derived generic dictionary {name}");
        };
        assert!(matches!(
            instance.base.type_.node(),
            ExprNode::ForallE {
                binder_info: BinderInfo::Default,
                ..
            }
        ));
        for term in [&instance.base.type_, &instance.value] {
            assert!(!term.has_fvar());
            assert!(!term.has_expr_mvar());
            assert!(!term.has_level_mvar());
            assert!(!term.has_loose_bvars());
        }
    }
}

#[test]
fn output_parameters_semi_outputs_and_implicit_mixins_are_distinct() {
    checked(
        &engine(),
        r#"
class Output (A : outParam Type) (B : Type) where
  value : Nat
instance : Output Bool Nat := ⟨41⟩
def Alias := Nat deriving Output
theorem output :
  @Output.value Bool Alias (inferInstance : Output Bool Alias) = 41 := rfl

class Semi (A : semiOutParam Type) where
  value : Nat
instance : Semi Nat := ⟨51⟩
def SemiAlias := Nat deriving Semi
theorem semi : @Semi.value SemiAlias instSemiSemiAlias = 51 := rfl

def FamilyBase (_n : Nat) : Type := Nat
class Mixin {A : Type} [Inhabited A] (F : A → Type) where
  value : Nat
instance : Mixin FamilyBase := ⟨52⟩
def Family := FamilyBase deriving Mixin
theorem mixin :
  @Mixin.value Nat (inferInstance : Inhabited Nat) Family (inferInstance : Mixin Family) = 52 := rfl

class Choice (A : outParam Type) (B : Type) where
  value : Nat
instance : Choice Bool Nat := ⟨84⟩
class Needs (A : Type) [Choice A Nat] (B : Type) where
  value : Nat
instance : Needs Bool Nat := ⟨85⟩
def NeedsAlias := Nat deriving Needs
theorem inferredInput :
  @Needs.value Bool (inferInstance : Choice Bool Nat) NeedsAlias (inferInstance : Needs Bool NeedsAlias) = 85 := rfl
"#,
    );
}

const GENERALIZED: &str = r#"
class Indexed (number : Nat) (A : Type) where
  value : Nat
instance (number : Nat) : Indexed number Nat := ⟨number⟩
def Alias := Nat deriving Indexed, OfNat, HAdd
theorem indexed (number : Nat) :
  @Indexed.value number Alias (instIndexedAlias number) = number := rfl
theorem numeral (number : Nat) :
  @OfNat.ofNat Alias number (instOfNatAlias number) = number := rfl
theorem heterogeneous :
  @HAdd.hAdd Alias Nat Nat instHAddAliasNat (4 : Nat) 5 = 9 := rfl
"#;

#[test]
fn residual_parameters_are_closed_and_their_dictionaries_execute_and_replay() {
    let base = checked(&engine(), GENERALIZED);
    let result = base.execute_source_definitions(
        &[b"#eval @Indexed.value 28 Alias (instIndexedAlias 28)\n#eval @OfNat.ofNat Alias 37 (instOfNatAlias 37)\n#eval @HAdd.hAdd Alias Nat Nat instHAddAliasNat (4 : Nat) 5\n"],
        &KVMap::new(),
        EngineExecutionLimits::new(limits().kernel),
    )
    .unwrap()
    .into_complete()
    .unwrap();
    assert_eq!(result.executions.len(), 3);
    for (execution, expected) in result.executions.iter().zip(["28", "37", "9"]) {
        let VmExit::Returned(value) = &execution.exit else {
            panic!("generalized derived dictionary must execute");
        };
        assert_eq!(
            fln_vm::interpreter::nat_decimal(&value.value).as_deref(),
            Some(expected)
        );
        let replay =
            fln::execute_flbc_artifact(&execution.flbc_artifact, &KVMap::new(), Default::default())
                .unwrap()
                .into_complete()
                .unwrap();
        let VmExit::Returned(value) = replay else {
            panic!("generalized derived dictionary bytecode must replay");
        };
        assert_eq!(
            fln_vm::interpreter::nat_decimal(&value.value).as_deref(),
            Some(expected)
        );
    }
}

#[test]
fn generic_inputs_keep_universes_and_respect_concrete_candidate_priority() {
    let result = checked(
        &engine(),
        r#"
universe u
class Pair (A : Type) (B : Type u) where
  value : Nat
instance generic (B : Type u) : Pair Nat B := ⟨71⟩
def Alias := Nat deriving Pair
theorem genericValue (B : Type u) :
  @Pair.value Alias B (instPairAlias B) = 71 := rfl

namespace DefaultChoice
class Pair (A B : Type) where
  value : Nat
instance generic (B : Type) : Pair Nat B := ⟨71⟩
@[default_instance] instance chosen : Pair Nat Nat := ⟨73⟩
def Alias := Nat deriving Pair
theorem defaultValue :
  @Pair.value Alias Nat (inferInstance : Pair Alias Nat) = 73 := rfl
end DefaultChoice

namespace GenericHigh
class Pair (A B : Type) where
  value : Nat
instance (priority := 2000) generic (B : Type) : Pair Nat B := ⟨74⟩
@[default_instance] instance chosen : Pair Nat Nat := ⟨73⟩
def Alias := Nat deriving Pair
theorem genericValue (B : Type) :
  @Pair.value Alias B (inferInstance : Pair Alias B) = 74 := rfl
end GenericHigh

namespace GenericDefault
class Pair (A B : Type) where
  value : Nat
@[default_instance] instance generic (B : Type) : Pair Nat B := ⟨86⟩
instance concrete : Pair Nat Nat := ⟨73⟩
def Alias := Nat deriving Pair
theorem genericValue (B : Type) :
  @Pair.value Alias B (inferInstance : Pair Alias B) = 86 := rfl
end GenericDefault

namespace GenericSemi
class C (A : semiOutParam Type) (x : A) (B : Type) where
  value : Nat
instance (A : Type) (x : A) : C A x Bool := ⟨83⟩
def Alias := Bool deriving C
theorem genericValue (A : Type) (x : A) :
  @C.value A x Alias (inferInstance : C A x Alias) = 83 := rfl
end GenericSemi

class Twin (A B : Type) where
  value : Nat
instance : Twin Nat Nat := ⟨72⟩
abbrev Duplicate (A : Type) := Twin A A
def Repeated := Nat deriving Duplicate
theorem duplicate :
  @Twin.value Repeated Repeated (inferInstance : Twin Repeated Repeated) = 72 := rfl
"#,
    );
    let Some(ConstantInfo::Defn(instance)) = result.environment().find(&n("instPairAlias")) else {
        panic!("polymorphic generic derived instance");
    };
    assert_eq!(instance.base.level_params.len(), 1);
    assert!(!instance.base.type_.has_level_mvar());
}

const DIAMOND_BASE: &str = r#"
class Parent (A : Type) where
  tag : Nat
instance parentNat : Parent Nat := ⟨61⟩
class Child (A : Type) [Parent A] where
  value : Nat
instance childNat : Child Nat := ⟨62⟩
def Good := Nat
instance parentGood : Parent Good := ⟨61⟩
def Bad := Nat
instance parentBad : Parent Bad := ⟨63⟩
def Missing := Nat
"#;

#[test]
fn dependent_target_dictionaries_must_agree_and_failure_publishes_nothing() {
    let base = checked(&engine(), DIAMOND_BASE);
    checked(
        &base,
        r#"
deriving instance Child for Good, Missing
theorem compatible :
  @Child.value Good parentGood instChildGood = 62 := rfl
theorem unavailableTarget :
  @Child.value Missing parentNat instChildMissing = 62 := rfl
"#,
    );
    let error = base
        .check_source_files(
            &[b"deriving instance Child for Bad\n"],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        )
        .expect_err("different target dictionaries must be refused");
    assert!(format!("{error}").contains("instance diamond"), "{error}");
    assert!(!base.environment().contains(&n("instChildBad")));
    checked(&base, "deriving instance Child for Good\n");

    let scoped = checked(
        &base,
        "namespace Override\nscoped instance : Parent Good := ⟨63⟩\nend Override\n",
    );
    let error = scoped
        .check_source_files(
            &[b"open scoped Override\nderiving instance Child for Good\n"],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        )
        .expect_err("active scoped target dictionaries participate in the diamond check");
    assert!(format!("{error}").contains("instance diamond"), "{error}");
    assert!(!scoped.environment().contains(&n("instChildGood")));
}

#[test]
fn concrete_unknown_inputs_and_missing_mixins_are_not_guessed_or_abstracted() {
    for source in [
        "class Pair (A B : Type) where\n  value : Nat\ninstance : Pair Nat Nat := ⟨1⟩\ndef Alias := Nat deriving Pair\n",
        "class Pair (A B : Type) where\n  value : Nat\ninstance (B : Type) : Pair Nat B := ⟨1⟩\ninstance : Pair Nat Nat := ⟨2⟩\ndef Alias := Nat deriving Pair\n",
        "class Indexed (A : semiOutParam Type) (x : A) (B : Type) where\n  value : Nat\ninstance (x : Nat) : Indexed Nat x Bool := ⟨x⟩\ndef Alias := Bool deriving Indexed\n",
        "class Parent (A : Type) where\n  value : Nat\nclass Child (A : Type) [Parent A] where\n  value : Nat\ninstance (A : Type) [Parent A] : Child A := ⟨1⟩\ndef Alias := Nat deriving Child\n",
    ] {
        let base = engine();
        assert!(
            base.check_source_files(
                &[source.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(limits())
            )
            .is_err(),
            "must refuse: {source}"
        );
        assert!(!base.environment().contains(&n("Alias")));
    }
}
