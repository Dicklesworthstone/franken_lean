//! Definition deriving follows the unary-class cases of the pinned
//! Lean/Elab/Deriving/Basic.lean and tests/elab/derivingDelta.lean.
//! Every generated dictionary is admitted by both ordinary checkers.
#![forbid(unsafe_code)]

use fln::{
    Budget, Engine, EngineAdmissionLimits, EngineExecutionLimits, KVMap, Name, SourceCheckLimits,
    VmExit,
};
use fln_core::expr::{BinderInfo, ExprNode};
use fln_env::constants::{ConstantInfo, DefinitionSafety};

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
    .expect("the whole deriving command must pass both checkers")
    .engine
}

#[test]
fn suffix_and_standalone_instances_preserve_aliases_and_compute() {
    use fln::{DefinitionFrontendError, EngineExecutionError, SourceCheckError};
    use fln_elab::NatDefinitionElabError;
    use fln_elab::source::{SourceInferenceError, TacticError};

    let base = engine();
    let prefix = r#"
class SizeOf (A : Sort u) where
  sizeOf : A → Nat
instance : SizeOf Nat where
  sizeOf n := n
def Count := Nat deriving Inhabited, BEq, DecidableEq, SizeOf
def OtherCount := Count
deriving instance Inhabited, BEq, DecidableEq, SizeOf for OtherCount
theorem defaultCount : (default : Count) = (0 : Nat) := rfl
theorem defaultOtherCount : (default : OtherCount) = (0 : Nat) := rfl
theorem sameCount : @BEq.beq Count instBEqCount (4 : Nat) (4 : Nat) = true := rfl
"#;
    let suffix = r#"theorem sizeOfCount : @SizeOf.sizeOf Count instSizeOfCount (4 : Nat) = 4 := rfl
theorem sizeOfOtherCount : @SizeOf.sizeOf OtherCount instSizeOfOtherCount (5 : Nat) = 5 := rfl
"#;
    let refused = |source: &str, expected_command| {
        let before = base.logical_root(&KVMap::new());
        let error = base
            .check_source_files(
                &[source.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(limits()),
            )
            .unwrap_err();
        assert_eq!(base.logical_root(&KVMap::new()), before);
        let SourceCheckError::Command { command, error, .. } = error else {
            panic!("expected a command refusal: {error:?}");
        };
        assert_eq!(command, expected_command, "{error:?}");
        let EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
            NatDefinitionElabError::Inference(reason),
        )) = *error
        else {
            panic!("expected an inference failure: {error:?}");
        };
        reason
    };
    // Lean 4.36 accepts these Nat values by conversion, but instance search
    // cannot unfold the two ordinary definitions to match their types.
    let original = format!(
        "{prefix}theorem differentOtherCount : Not (@Eq OtherCount (4 : Nat) (5 : Nat)) := by decide\n{suffix}"
    );
    assert!(matches!(
        refused(&original, 8),
        SourceInferenceError::InstanceSynthesisRequired(Some(_))
    ));

    // Keep the operands at the derived type during search. Computation then
    // uses the derived dictionary and must still distinguish true from false.
    let typed = |rhs: &str| {
        format!(
            "{prefix}def fourOther : OtherCount := (4 : Nat)
def fiveOther : OtherCount := (5 : Nat)
theorem differentOtherCount : Not (@Eq OtherCount fourOther {rhs}) := by decide
{suffix}"
        )
    };
    let result = checked(&base, &typed("fiveOther"));
    assert!(result.environment().contains(&n("differentOtherCount")));
    {
        use fln_core::expr::Expr;
        use fln_core::level::Level;
        use fln_elab::source::inspect::{Choice, audit_instance_goal};
        let c = |s| Expr::const_(n(s), vec![]);
        let equality = [c("OtherCount"), c("fourOther"), c("fiveOther")]
            .into_iter()
            .fold(Expr::const_(n("Eq"), vec![Level::one()]), Expr::app);
        let goal = Expr::app(c("Decidable"), equality);
        let audit = audit_instance_goal(result.environment(), &goal, limits().kernel)
            .unwrap()
            .unwrap();
        assert_eq!(
            audit.choice,
            Choice::Instance(n("instDecidableEqOtherCount"))
        );
    }
    assert!(matches!(
        refused(&typed("fourOther"), 10),
        SourceInferenceError::Tactic(TacticError::DecideFalse { .. })
    ));
    for alias in ["Count", "OtherCount"] {
        for class in ["Inhabited", "BEq", "DecidableEq", "SizeOf"] {
            let name = n(&format!("inst{class}{alias}"));
            let Some(ConstantInfo::Defn(instance)) = result.environment().find(&name) else {
                panic!("missing derived dictionary {name:?}");
            };
            assert_eq!(instance.safety, DefinitionSafety::Safe);
            assert!(!instance.value.has_fvar());
            assert!(!instance.value.has_expr_mvar());
            assert!(!instance.value.has_level_mvar());
            let ExprNode::App { a, .. } = instance.base.type_.node() else {
                panic!("expected a unary class application");
            };
            assert!(matches!(a.node(), ExprNode::Const { name, .. } if name == &n(alias)));
            assert!(!base.environment().contains(&name));
        }
    }
}

#[test]
fn ordinary_and_inherited_classes_use_the_underlying_dictionary() {
    checked(
        &engine(),
        r#"
class Mark (A : Type) where
  value : Nat
instance base : Mark Nat := ⟨7⟩
def Unmarked := Nat
def Chain := Unmarked deriving Mark
theorem unfolded : @Mark.value Chain instMarkChain = 7 := rfl

def Alias := Nat
instance competing : Mark Alias := ⟨99⟩
def First := Alias deriving Mark
theorem intermediate : @Mark.value First instMarkFirst = 99 := rfl
deriving instance Mark for Alias
theorem underlying : @Mark.value Alias instMarkAlias = 7 := rfl

abbrev ShortMark := Mark
def ShortAlias := Nat deriving ShortMark
theorem shortValue : @Mark.value ShortAlias instShortMarkShortAlias = 7 := rfl

class Tagged (A : Type) extends Mark A where
  tag : Nat
instance taggedNat : Tagged Nat := { value := 12, tag := 31 }
def TaggedAlias := Nat deriving Tagged
theorem tagValue : @Tagged.tag TaggedAlias instTaggedTaggedAlias = 31 := rfl
theorem inheritedValue :
  @Mark.value TaggedAlias (@Tagged.toMark TaggedAlias instTaggedTaggedAlias) = 12 := rfl
"#,
    );
}

#[test]
fn lambda_parameters_and_local_instance_parameters_are_closed() {
    let result = checked(
        &engine(),
        r#"
universe u
def Identity (A : Type u) [Inhabited A] := A deriving Inhabited
theorem defaultIdentity : (default : Identity Nat) = (0 : Nat) := rfl

class FamilyTag (F : Type → Type) where
  value : Nat
instance : FamilyTag List := ⟨17⟩
def Collection : Type → Type := List deriving FamilyTag
theorem familyValue : @FamilyTag.value Collection instFamilyTagCollection = 17 := rfl

class Ticket (number : Nat) where
  serial : Nat
instance : Ticket 7 := ⟨42⟩
def Seven := 7 deriving Ticket
theorem ticketValue : @Ticket.serial Seven instTicketSeven = 42 := rfl
"#,
    );
    let Some(ConstantInfo::Defn(instance)) = result.environment().find(&n("instInhabitedIdentity"))
    else {
        panic!("parameterized derived dictionary");
    };
    assert_eq!(instance.base.level_params, vec![n("u_1")]);
    let ExprNode::ForallE {
        binder_info, body, ..
    } = instance.base.type_.node()
    else {
        panic!("explicit definition parameter");
    };
    assert_eq!(*binder_info, BinderInfo::Default);
    assert!(matches!(
        body.node(),
        ExprNode::ForallE {
            binder_info: BinderInfo::InstImplicit,
            ..
        }
    ));
    assert!(!instance.value.has_fvar());
    assert!(!instance.value.has_loose_bvars());
}

#[test]
fn namespace_and_proposition_instances_follow_definition_deriving_rules() {
    let result = checked(
        &engine(),
        r#"
def MyLib.MyNat := Nat deriving Inhabited
deriving instance BEq for MyLib.MyNat
theorem qualifiedDefault : (default : MyLib.MyNat) = (0 : Nat) := rfl

class Good (A : Type) : Prop where
  witness : True
instance : Good Nat := ⟨True.intro⟩
def GoodAlias := Nat deriving Good
theorem goodWitness : True := @Good.witness GoodAlias instGoodGoodAlias

def Reflexive (x y : Nat) : Prop := x = y deriving Decidable
theorem sameReflexive : Reflexive 2 2 := by decide
"#,
    );
    assert!(
        result
            .environment()
            .contains(&n("MyLib.instInhabitedMyNat"))
    );
    assert!(result.environment().contains(&n("instBEqMyNat")));
    assert!(matches!(
        result.environment().find(&n("instGoodGoodAlias")),
        Some(ConstantInfo::Thm(_))
    ));
}

#[test]
fn invalid_or_unsupported_delta_requests_are_refused_without_publication() {
    let base = engine();
    let cases = [
        "def Bad := Bool deriving Decidable\n",
        "def Alias := Nat\nderiving instance Nat for Alias\n",
        "def EmptyFin (n : Nat) := Fin n deriving Inhabited\n",
        "inductive I where | mk\ndef D := Unit\nderiving instance Inhabited for I, D\n",
        "opaque Hidden := Nat\nderiving instance Inhabited for Hidden\n",
        "class Out (A : outParam Type) where\n  value : Nat\ninstance : Out Nat := ⟨1⟩\ndef Alias := Nat deriving Out\n",
        "class Hidden {A : Type} where\n  value : Nat\ninstance : Hidden (A := Nat) := ⟨1⟩\ndef Alias := Nat deriving Hidden\n",
        "class Binary (A B : Type) where\n  value : Nat\ninstance : Binary Nat Nat := ⟨1⟩\ndef Alias := Nat deriving Binary\n",
    ];
    for source in cases {
        let result = base.check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        );
        assert!(result.is_err(), "must refuse this request: {source}");
        assert!(!base.environment().contains(&n("Alias")));
    }
}

#[test]
fn executable_source_and_replayed_bytecode_use_derived_dictionaries() {
    let result = engine()
        .execute_source_definitions(
            &[br#"
def Count := Nat deriving Inhabited, BEq
def Counter := Count deriving Inhabited
deriving instance BEq for Counter
#eval (default : Counter)
#eval (fun (x y : Counter) => if x == y then 17 else 23) (9 : Nat) (9 : Nat)
"#],
            &KVMap::new(),
            EngineExecutionLimits::new(limits().kernel),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(result.executions.len(), 2);
    for (execution, expected) in result.executions.iter().zip(["0", "17"]) {
        let VmExit::Returned(value) = &execution.exit else {
            panic!("a derived dictionary must execute");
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
            panic!("serialized derived dictionary must execute");
        };
        assert_eq!(
            fln_vm::interpreter::nat_decimal(&value.value).as_deref(),
            Some(expected)
        );
    }
}

#[test]
fn delta_dictionary_computability_is_retained() {
    let base = checked(
        &engine(),
        "class Token (A : Type) where\n  value : Nat\nnoncomputable instance tokenNat : Token Nat := ⟨13⟩\n",
    );
    assert!(
        base.check_source_files(
            &[b"def Alias := Nat deriving Token\n"],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        )
        .is_err()
    );
    let result = checked(
        &base,
        "noncomputable section\ndef Alias := Nat deriving Token\nend\n",
    );
    let tagged = fln_elab::noncomputable::read(result.environment()).unwrap();
    assert!(tagged.contains(&n("instTokenAlias")));
}
