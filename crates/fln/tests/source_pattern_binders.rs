//! Mixed lambda telescopes and destructuring cross the ordinary admission seats.
#![forbid(unsafe_code)]
use fln::{Budget, Engine, EngineAdmissionLimits, KVMap, SourceCheckLimits};
use fln_core::{
    expr::{BinderInfo, ExprNode},
    name::Name,
};

fn limits() -> EngineAdmissionLimits {
    EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024))
}
fn engine() -> Engine {
    Engine::with_source_seed(limits())
        .unwrap()
        .into_complete()
        .unwrap()
}
fn check(source: &str) -> Engine {
    engine()
        .check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        )
        .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
        .into_complete()
        .expect("both admission seats must complete")
        .engine
}
fn reject(source: &str) {
    let base = engine();
    let before = base.logical_root(&KVMap::new());
    let error = match base.check_source_files(
        &[source.as_bytes()],
        &KVMap::new(),
        SourceCheckLimits::new(limits()),
    ) {
        Err(error) => error,
        Ok(_) => panic!("expected source rejection:\n{source}"),
    };
    assert_eq!(error.disposition().2, 1, "{source}\n{error:?}");
    assert_eq!(base.logical_root(&KVMap::new()), before);
}
const PAIR: &str = "structure Pair where\n  first : Nat\n  second : Nat\n";

#[test]
fn explicit_groups_can_precede_follow_and_separate_pattern_binders() {
    check(&format!(
        "{PAIR}
      def combine : Nat -> Pair -> Nat -> Pair -> Nat :=
        fun (n : Nat) ⟨a, b⟩ (k : Nat) ⟨c, d⟩ => n + a + b + k + c + d
      theorem result : combine 1 ⟨2, 3⟩ 4 ⟨5, 6⟩ = 21 := rfl
      def grouped : Nat -> Nat -> Pair -> Nat := fun (n m : Nat) ⟨a, b⟩ => n + m + a + b
      theorem groupResult : grouped 1 2 ⟨3, 4⟩ = 10 := rfl"
    ));
}

#[test]
fn implicit_and_strict_lambda_parameters_keep_their_binder_styles() {
    for (binder, style) in [
        ("{A : Type}", BinderInfo::Implicit),
        ("⦃A : Type⦄", BinderInfo::StrictImplicit),
    ] {
        let result = check(&format!(
            "structure Box (A : Type) where\n  value : A\n
          def unpack : {binder} -> Nat -> Box A -> A := fun {binder} (_ : Nat) ⟨x⟩ => x
          theorem result : unpack 0 ⟨17⟩ = (17 : Nat) := rfl"
        ));
        let declaration = result
            .environment()
            .find(&Name::from_components(["unpack"]))
            .unwrap();
        let fln_env::constants::ConstantInfo::Defn(definition) = declaration else {
            panic!("unpack is a checked definition");
        };
        assert!(
            matches!(definition.value.node(), ExprNode::Lam { binder_info, .. } if *binder_info == style)
        );
    }
}

#[test]
fn pattern_lambdas_retain_instance_binders_and_expected_implicit_prefixes() {
    check(&format!(
        "{PAIR}
      class Item (A : Type) where\n  value : A
      instance itemNat : Item Nat := {{ value := 13 }}
      def select : {{A : Type}} -> [Item A] -> Pair -> A := fun {{A}} [Item A] ⟨_, _⟩ => Item.value
      theorem result : select ⟨2, 3⟩ = (13 : Nat) := rfl
      def keep : {{A : Type}} -> A -> Pair -> A := fun (x : _) ⟨_, _⟩ => x
      theorem insertedPrefix : keep 9 ⟨2, 3⟩ = (9 : Nat) := rfl"
    ));
}

#[test]
fn tuple_patterns_preserve_higher_order_expected_types() {
    check(
        "structure Prod (A B : Type) where\n  fst : A\n  snd : B\n\
 def apply (f : Nat -> Nat × Nat -> Nat) : Nat := f 1 (2, 3)
      def total : Nat := apply (fun (n : Nat) (a, b) => n + a + b)
      theorem result : total = 6 := rfl",
    );
}

#[test]
fn constructor_lambda_patterns_use_the_checked_match_pipeline() {
    check(&format!(
        "{PAIR}
      def sum : Pair -> Nat := fun (Pair.mk a b) => a + b
      theorem sumResult : sum ⟨2, 3⟩ = 5 := rfl
      def relative : Pair -> Nat := fun (.mk a b) => a + b
      theorem relativeResult : relative ⟨4, 5⟩ = 9 := rfl
      def labels : Pair -> Nat := fun (Pair.mk (second := b) (first := a)) => a + b
      theorem labelResult : labels ⟨8, 9⟩ = 17 := rfl
      def record : Pair -> Nat := fun {{ first := a, second := b }} => a + b
      theorem recordResult : record ⟨10, 11⟩ = 21 := rfl
      open Pair in
      def opened : Pair -> Nat := fun (mk a b) => a + b
      theorem openedResult : opened ⟨12, 13⟩ = 25 := rfl
      inductive Marker where | only
      def marker : Marker -> Nat := fun (Marker.only) => 7
      theorem markerResult : marker Marker.only = 7 := rfl
      def apply {{A B : Type}} (f : A -> B) (value : A) : B := f value
      def later : Nat := apply (fun (Pair.mk a b) => a + b) (Pair.mk 6 7)
      theorem laterResult : later = 13 := rfl"
    ));
}

#[test]
fn dependent_constructor_lambda_patterns_keep_their_field_types() {
    check(
        "structure Package where\n  carrier : Type\n  value : carrier\n
      def unpack : (package : Package) -> package.carrier :=
        fun (Package.mk A value) => value
      theorem unpackResult : unpack ⟨Nat, 17⟩ = 17 := rfl
      structure Witness (p : Nat -> Prop) where\n  val : Nat\n  property : p val\n
      def evidence (p : Nat -> Prop) : (w : Witness p) -> p w.val :=
        fun (Witness.mk value proof) => proof",
    );
}

#[test]
fn anonymous_and_relative_lambda_patterns_wait_for_later_arguments() {
    check(&format!(
        "{PAIR}
      def apply {{A B : Type}} (f : A -> B) (value : A) : B := f value
      def anonymous : Nat := apply (fun ⟨a, b⟩ => a + b) (Pair.mk 6 7)
      theorem anonymousResult : anonymous = 13 := rfl
      def relative : Nat := apply (fun (.mk a b) => a + b) (Pair.mk 8 9)
      theorem relativeResult : relative = 17 := rfl
      def applyWith {{A B : Type}} (f : Nat -> A -> B) (value : A) : B := f 3 value
      def nested : Nat := applyWith (fun (n : Nat) ⟨a, b⟩ => n + a + b) (Pair.mk 4 5)
      theorem nestedResult : nested = 12 := rfl
      def partiallyApplied := apply (fun (Pair.mk a b) => a + b)
      theorem partialResult : partiallyApplied (Pair.mk 10 11) = 21 := rfl"
    ));
}

#[test]
fn delayed_subtype_patterns_preserve_dependent_evidence_under_map() {
    // ReaderT's MonadAttach maps this dependent destructuring function before
    // its later argument supplies the Subtype domain (Init/Control/Reader.lean).
    check(
        r#"structure Subtype {A : Type} (p : A -> Prop) where
  val : A
  property : p val
inductive SomeWitness {A : Type} (p : A -> Prop) : Prop where
  | intro (w : A) (proof : p w) : SomeWitness p
class Mapper (m : Type -> Type) where
  map {A B : Type} : (A -> B) -> m A -> m B
structure Cell (A : Type) where
  value : A
instance : Mapper Cell where
  map f x := ⟨f x.value⟩
def readerAttach (m : Type -> Type) [Mapper m] (p : Nat -> Nat -> Prop)
    (r : Nat) (x : m (Subtype (p r))) :
    m (Subtype (fun a => SomeWitness (fun s => p s a))) :=
  Mapper.map (fun ⟨a, h⟩ => ⟨a, r, h⟩) x
def supplied : Cell (Subtype (fun n : Nat => n = 7)) := ⟨⟨7, rfl⟩⟩
def attached := readerAttach Cell (fun (_ : Nat) (a : Nat) => a = 7) 11 supplied
theorem attachedValue : attached.value.val = 7 := rfl
"#,
    );
}

#[test]
fn delayed_pattern_arguments_cannot_discard_errors_or_unresolved_domains() {
    let prefix = format!(
        "{PAIR}
      structure Witness (p : Nat -> Prop) where\n  val : Nat\n  property : p val
      def apply {{A B : Type}} (f : A -> B) (value : A) : B := f value\n"
    );
    for fragment in [
        "def bad : Nat := apply (fun ⟨a, b⟩ => missing) (Pair.mk 1 2)",
        "def bad : Nat := apply (fun ⟨a, a⟩ => a) (Pair.mk 1 2)",
        "def bad : Nat := apply (fun ⟨a, b⟩ => let unused := (1 : String); a) (Pair.mk 1 2)",
        "def bad (p : Nat -> Prop) (x : Witness p) : Witness p := apply (fun ⟨a, h⟩ => ⟨a, 7⟩) x",
        "def bad : Nat := apply (fun (.some a) => a) (Option.some 7)",
        "def bad : Nat := apply (fun ⟨a, b⟩ => a) 7",
        "def bad := apply (fun ⟨a, b⟩ => a)",
    ] {
        reject(&format!("{prefix}{fragment}"));
    }
}

#[test]
fn grouped_lambda_names_consult_globals_without_capturing_outer_locals() {
    check(
        "def shadow (x : Nat) : Nat -> Nat := fun (x) => x
      theorem shadowResult : shadow 99 7 = 7 := rfl
      def grouped (n : Nat) : Nat -> Nat -> Nat := fun (n m) => n + m
      theorem groupedResult : grouped 99 8 9 = 17 := rfl
      def typed : Nat -> Nat := fun (Nat : Nat) => Nat
      theorem typedResult : typed 10 = 10 := rfl",
    );
}

#[test]
fn later_pattern_bindings_shadow_earlier_patterns_but_not_the_telescope() {
    check(&format!(
        "{PAIR}
      def sameName : Pair -> Nat -> Pair -> Nat := fun ⟨x, _⟩ (n : Nat) ⟨x, _⟩ => x + n
      theorem result : sameName ⟨1, 2⟩ 3 ⟨4, 5⟩ = 7 := rfl
      def outerType (A : Type) (value : A) : Pair -> A -> A := fun ⟨A, _⟩ (x : A) => x
      theorem scope : outerType Nat 1 ⟨2, 3⟩ 7 = 7 := rfl"
    ));
}

#[test]
fn pattern_bodies_preserve_lexical_captures_and_nested_shadowing() {
    check(&format!(
        "{PAIR}
      def capture (bias : Nat) : Pair -> Nat := fun ⟨x, y⟩ =>
        let held := bias + x
        let replace := fun (x : Nat) => held + x + y
        replace 7
      theorem captureResult : capture 20 ⟨2, 3⟩ = 32 := rfl
      def afterTelescope : Pair -> Nat -> Nat := fun ⟨x, _⟩ (x : Nat) => x
      theorem telescopeResult : afterTelescope ⟨9, 1⟩ 30 = 9 := rfl
      def apply {{A B : Type}} (f : A -> B) (value : A) : B := f value
      def delayed (bias x : Nat) : Nat :=
        apply (fun ⟨x, y⟩ => bias + x + y) (Pair.mk 3 4)
      theorem delayedResult : delayed 10 99 = 17 := rfl"
    ));
}

#[test]
fn mixed_patterns_cannot_erase_bad_domains_bodies_or_coverage() {
    for fragment in [
        "def bad : Bool -> Pair -> Nat := fun (n : Nat) ⟨a, b⟩ => a",
        "def bad : Nat -> Pair -> Nat := fun (n : 7) ⟨a, b⟩ => a",
        "def bad : Nat -> Pair -> Nat := fun (n : Nat) ⟨a, b⟩ => let unused := (1 : String); a",
        "def bad : Nat -> Pair -> Nat := fun (n : Nat) ⟨a, a⟩ => a",
        "def bad : Nat -> Pair -> Nat := fun (n : Nat) ⟨a, b⟩ => missing",
        "def bad : Nat -> Pair -> Nat := fun (n : Nat) ⟨a, b⟩ : Nat => a",
        "def bad : Nat -> Option Nat -> Nat := fun (n : Nat) (Option.some x) => x",
        "def bad : Pair -> Nat := fun ⟨a, b⟩ => _",
        "def bad : Nat -> Nat := fun (Pair.mk a b) => a",
        "def bad : Pair -> Nat := fun (Pair.mk a a) => a",
        "def bad : Pair -> Nat := fun (Pair.mk a b) => missing",
        "def bad : Option Nat -> Nat := fun (Option.some n) => n",
        // The bounded seed does not run Prelude's `export Bool (false true)`.
        "def bad : Bool -> Nat := fun (Bool.true) => 0",
        "def bad : Pair -> Nat := fun (Unknown.mk a b) => a",
        "def bad : Pair -> Nat := fun { first := x, missing := y } => x",
    ] {
        reject(&format!("{PAIR}{fragment}"));
    }
    reject(
        "structure Package where\n  carrier : Type\n  value : carrier\n
      def bad := fun ⟨A, x⟩ (y : A) => y",
    );
}

#[test]
fn mixed_pattern_functions_execute_through_the_source_command_api() {
    use fln::{EngineExecutionLimits, SourceCommandOutput, VmExit};
    let source = format!(
        "{PAIR}
      def total : Nat -> Pair -> Nat := fun (n : Nat) ⟨a, b⟩ => n + a + b
      #eval total 1 ⟨2, 3⟩
      #eval total 4 ⟨5, 6⟩
      def ctorTotal : Pair -> Nat := fun (Pair.mk a b) => a + b
      #eval ctorTotal ⟨20, 22⟩"
    );
    let result = engine()
        .execute_source_commands_with_checks(
            source.as_bytes(),
            &KVMap::new(),
            EngineExecutionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024)),
        )
        .unwrap()
        .into_complete()
        .expect("checked VM result");
    assert_eq!(result.command_count, 6);
    assert_eq!(result.outputs.len(), 3);
    for (event, expected) in result.outputs.iter().zip(["6", "15", "42"]) {
        let SourceCommandOutput::Evaluation {
            execution_index, ..
        } = event
        else {
            panic!("expected evaluation");
        };
        let VmExit::Returned(value) = &result.batch.executions[*execution_index].exit else {
            panic!("expected a returned value");
        };
        assert_eq!(
            fln_vm::interpreter::nat_decimal(&value.value).as_deref(),
            Some(expected)
        );
    }
}
