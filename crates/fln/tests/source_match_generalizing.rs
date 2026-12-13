//! Explicit match generalization changes the branch context, not just syntax.
//! Positive and negative pairs were checked against the SUITE.lock executable;
//! the Prelude-shaped proofs are ordinary candidates checked by both kernels.
#![forbid(unsafe_code)]

use fln::{
    Budget, Engine, EngineAdmissionLimits, EngineExecutionLimits, KVMap, Name, SourceCheckLimits,
    VmExit,
};
use fln_env::constants::ConstantInfo;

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
    .expect("the match and every branch pass both checkers")
    .engine
}

fn rejected(base: &Engine, source: &str) {
    let root = base.logical_root(&KVMap::new());
    assert!(
        base.check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        )
        .is_err(),
        "{source}"
    );
    assert_eq!(base.logical_root(&KVMap::new()), root);
}

#[test]
fn false_does_not_refine_a_dependent_hypothesis_that_true_and_default_generalize() {
    // SourceSeed omits Bool.noConfusion. Establish the disjoint-constructor
    // fact by ordinary checked source before exercising the branch contexts.
    let base = checked(
        &engine(),
        "theorem falseNeTrue (h : false = true) : False := by contradiction",
    );
    for annotation in ["", "(generalizing := true)"] {
        checked(
            &base,
            &format!(
                r#"
def refineProof (b : Bool) (h : b = true) : Nat :=
  match {annotation} b with
  | true => 1
  | false => False.elim (falseNeTrue h)
"#
            ),
        );
    }
    rejected(
        &base,
        r#"
def invalidRefinement (b : Bool) (h : b = true) : Nat :=
  match (generalizing := false) b with
  | true => 1
  | false => False.elim (falseNeTrue h)
"#,
    );
}

#[test]
fn false_retains_captured_let_dependencies_that_true_and_default_cannot_replace() {
    let base = engine();
    checked(
        &base,
        r#"
def retainProof (b : Bool) (h : b = true) : Nat :=
  let consume : b = true -> Nat := fun _ => 0
  match (generalizing := false) b with
  | true => consume h
  | false => consume h
theorem retained : retainProof true rfl = 0 := by rfl
"#,
    );
    for annotation in ["", "(generalizing := true)"] {
        rejected(
            &base,
            &format!(
                r#"
def invalidCapture (b : Bool) (h : b = true) : Nat :=
  let consume : b = true -> Nat := fun _ => 0
  match {annotation} b with
  | true => consume h
  | false => consume h
"#
            ),
        );
    }
}

// Establish the prerequisites by ordinary checked source, because SourceSeed
// does not ship all of Prelude's decision lemmas. The three target proof bodies
// then retain the exact match/generalizing structure used by Init/Prelude.
const PRELUDE: &str = r#"
namespace MatchPrelude
theorem absurd {p q : Prop} (h : p) (hn : Not p) : q := False.elim (hn h)
theorem ne_true_of_eq_false {b : Bool} (h : b = false) : Not (b = true) := by
  intro ht
  subst h
  contradiction
theorem ne_false_of_eq_true {b : Bool} (h : b = true) : Not (b = false) := by
  intro hf
  subst h
  contradiction
theorem decide_eq_true {p : Prop} [inst : Decidable p] (h : p) : decide p = true :=
  match inst with
  | Decidable.isTrue _ => rfl
  | Decidable.isFalse hn => absurd h hn
theorem decide_eq_false {p : Prop} [inst : Decidable p] (hn : Not p) : decide p = false :=
  match inst with
  | Decidable.isTrue h => absurd h hn
  | Decidable.isFalse _ => rfl
theorem of_decide_eq_true {p : Prop} [inst : Decidable p] : decide p = true -> p := fun h =>
  match (generalizing := false) inst with
  | Decidable.isTrue h1 => h1
  | Decidable.isFalse h1 => absurd h (ne_true_of_eq_false (decide_eq_false h1))
theorem of_decide_eq_false {p : Prop} [inst : Decidable p] : decide p = false -> Not p := fun h =>
  match (generalizing := false) inst with
  | Decidable.isTrue h1 => absurd h (ne_false_of_eq_true (decide_eq_true h1))
  | Decidable.isFalse h1 => h1
theorem of_decide_eq_self_eq_true {A : Type} [inst : DecidableEq A] (a : A) :
    decide (a = a) = true :=
  match (generalizing := false) inst a a with
  | Decidable.isTrue _ => rfl
  | Decidable.isFalse h1 => absurd rfl h1
end MatchPrelude
"#;

#[test]
fn prelude_decision_evidence_proofs_keep_the_original_instance_and_computed_discriminant() {
    let result = checked(&engine(), PRELUDE);
    for name in [
        "of_decide_eq_true",
        "of_decide_eq_false",
        "of_decide_eq_self_eq_true",
    ] {
        let name = Name::from_components(["MatchPrelude", name]);
        let Some(ConstantInfo::Thm(theorem)) = result.environment().find(&name) else {
            panic!("missing checked theorem {name:?}");
        };
        assert!(!theorem.value.has_fvar());
        assert!(!theorem.value.has_expr_mvar());
        assert!(!theorem.value.has_level_mvar());
    }
    checked(
        &result,
        r#"
theorem recoveredTruth : True := MatchPrelude.of_decide_eq_true rfl
theorem recoveredNegation : Not False := MatchPrelude.of_decide_eq_false rfl
theorem checkedSelf (n : Nat) : decide (n = n) = true :=
  MatchPrelude.of_decide_eq_self_eq_true n
"#,
    );
    rejected(
        &result,
        "theorem impossible : False := MatchPrelude.of_decide_eq_true rfl",
    );
}

#[test]
fn computed_discriminants_instantiate_inferred_arguments_before_motive_abstraction() {
    let base = engine();
    checked(
        &base,
        r#"
theorem computedSelf {A : Type} [DecidableEq A] (a : A) :
    @decide (a = a) (decEq a a) = true :=
  match (generalizing := false) decEq a a with
  | Decidable.isTrue _ => rfl
  | Decidable.isFalse h => False.elim (h rfl)
"#,
    );
    rejected(
        &base,
        r#"
theorem invalidComputedSelf {A : Type} [DecidableEq A] (a : A) :
    @decide (a = a) (decEq a a) = false :=
  match (generalizing := false) decEq a a with
  | Decidable.isTrue _ => rfl
  | Decidable.isFalse h => False.elim (h rfl)
"#,
    );
}

#[test]
fn annotated_matches_execute_and_replay_their_selected_branches() {
    let result = engine()
        .execute_source_definitions(
            &[br#"
def select (b : Bool) : Nat :=
  match (generalizing := false) b with
  | true => 11
  | false => 19
def retainProof (b : Bool) (h : b = true) : Nat :=
  let consume : b = true -> Nat := fun _ => 7
  match (generalizing := false) b with
  | true => consume h
  | false => consume h
def pair (a b : Bool) : Nat :=
  match (generalizing := true) a, b with
  | true, true => 1
  | true, false => 2
  | false, true => 3
  | false, false => 4
#eval select true
#eval select false
#eval retainProof true rfl
#eval pair false true
"#],
            &KVMap::new(),
            EngineExecutionLimits::new(limits().kernel),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(result.executions.len(), 7);
    assert_eq!(result.source_evaluation_indices, [3, 4, 5, 6]);
    for (index, expected) in result
        .source_evaluation_indices
        .iter()
        .zip(["11", "19", "7", "3"])
    {
        let execution = &result.executions[*index];
        let VmExit::Returned(value) = &execution.exit else {
            panic!("normal result")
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
            panic!("normal replay")
        };
        assert_eq!(
            fln_vm::interpreter::nat_decimal(&value.value).as_deref(),
            Some(expected)
        );
    }
}

#[test]
fn v436_structure_decidable_match_pattern_proofs_keep_outer_instance_and_abstract_compound_discriminant()
 {
    let base = checked(
        &engine(),
        r#"
namespace StructureDecidable
abbrev Reflects (b : Bool) (p : Prop) : Prop :=
  match b with
  | Bool.false => Not p
  | Bool.true => p

class Dec (p : Prop) where
  intro ::
  val : Bool
  reflects (p) : Reflects val p

@[match_pattern] abbrev Dec.yes {p : Prop} (h : p) : Dec p := ⟨Bool.true, h⟩
@[match_pattern] abbrev Dec.no {p : Prop} (h : Not p) : Dec p := ⟨Bool.false, h⟩

export Dec (yes no val)

abbrev DecEq (α : Sort u) := (a b : α) -> Dec (Eq a b)

theorem absurd {p q : Prop} (h : p) (hn : Not p) : q := False.elim (hn h)
theorem ne_true_of_eq_false {b : Bool} (h : b = false) : Not (b = true) := by
  intro ht
  subst h
  contradiction
theorem ne_false_of_eq_true {b : Bool} (h : b = true) : Not (b = false) := by
  intro hf
  subst h
  contradiction

theorem val_eq_true : [inst : Dec p] -> p -> Eq (val p) true
  | yes _, _ => rfl
  | no h1, h2 => absurd h2 h1

theorem val_eq_false : [Dec p] -> Not p -> Eq (val p) false
  | yes h1, h2 => absurd h1 h2
  | no _, _ => rfl

theorem of_val_eq_true [inst : Dec p] : Eq (val p) true -> p := fun h =>
  match (generalizing := false) inst with
  | yes h1 => h1
  | no h1 => absurd h (ne_true_of_eq_false (val_eq_false h1))

theorem of_val_eq_false [inst : Dec p] : Eq (val p) false -> Not p := fun h =>
  match (generalizing := false) inst with
  | yes h1 => absurd h (ne_false_of_eq_true (val_eq_true h1))
  | no h1 => h1

theorem of_val_eq_self_eq_true [inst : DecEq α] (a : α) : Eq (val (Eq a a)) true :=
  match (generalizing := false) inst a a with
  | yes _ => rfl
  | no h1 => absurd rfl h1
end StructureDecidable
"#,
    );
    for name in [
        "of_val_eq_true",
        "of_val_eq_false",
        "of_val_eq_self_eq_true",
    ] {
        let name = Name::from_components(["StructureDecidable", name]);
        let Some(ConstantInfo::Thm(theorem)) = base.environment().find(&name) else {
            panic!("missing checked theorem {name:?}");
        };
        assert!(!theorem.value.has_fvar());
        assert!(!theorem.value.has_expr_mvar());
        assert!(!theorem.value.has_level_mvar());
    }
    // Under `generalizing := false`, an outer `let` consuming `h : Eq (val p) true`
    // remains usable in every branch because `h` keeps its ungeneralized type,
    // whereas `generalizing := false` refuses to refine `h` to `Eq false true`.
    checked(
        &base,
        r#"
open StructureDecidable in
def keepOuterValHyp [inst : Dec p] (h : Eq (val p) true) : Nat :=
  let consume : Eq (val p) true -> Nat := fun _ => 0
  match (generalizing := false) inst with
  | yes _ => consume h
  | no _ => consume h
"#,
    );
    rejected(
        &base,
        r#"
open StructureDecidable in
theorem badRefineValHyp [inst : Dec p] (h : Eq (val p) true) : False :=
  match (generalizing := false) inst with
  | yes _ => False.elim (ne_true_of_eq_false rfl rfl)
  | no _ => ne_true_of_eq_false rfl h
"#,
    );
    // And an impossible proof via `of_val_eq_true` is still rejected.
    rejected(
        &base,
        r#"
open StructureDecidable in
def falseDec : Dec False := no (fun h => h)
theorem impossible : False := @of_val_eq_true False falseDec rfl
"#,
    );
}

#[test]
fn pattern_matrix_generalizing_false_preserves_outer_locals_and_refines_internal_columns() {
    let base = checked(
        &engine(),
        r#"
theorem falseNeTrue (h : false = true) : False := by contradiction

inductive Tag : Bool -> Type
| t : Tag true
| f : Tag false

structure Box (b : Bool) where
  tag : Bool
  proof : tag = b
"#,
    );
    checked(
        &base,
        r#"
def pairNonGen (a b : Bool) : Nat :=
  match (generalizing := false) a, b with
  | true, true => 1
  | _, _ => 2

def depMultiKeep (b : Bool) (x : Tag b) (k : b = true) : Nat :=
  let consume : b = true -> Nat := fun _ => 0
  match (generalizing := false) b, x with
  | true, Tag.t => consume k
  | false, Tag.f => consume k

def depMultiPatternRefines (b : Bool) (x : Tag b) : Nat :=
  match (generalizing := false) b, x with
  | true, y => let check : Tag true := y; 1
  | false, y => let check : Tag false := y; 2

def depBoxKeepAndRefine (b : Bool) (x : Box b) (k : x.tag = true) : Nat :=
  let consume : x.tag = true -> Nat := fun _ => 0
  match (generalizing := false) x with
  | ⟨true, h⟩ => let check : true = b := h; consume k
  | ⟨false, h⟩ => let check : false = b := h; consume k

def depBoxTargetRefines (b : Bool) (x : Box b) : Or (x.tag = true) (x.tag = false) :=
  match (generalizing := false) x with
  | ⟨true, _⟩ => Or.inl rfl
  | ⟨false, _⟩ => Or.inr rfl

-- Outer matrix columns belong to the outer match, so an inner `(generalizing := false)`
-- must not generalize a sibling column bound by the enclosing match.
def nestedOuterMatrixUntouched (b : Bool) (x : Box b) : Nat :=
  match x with
  | ⟨t, p⟩ =>
    let keep : t = b -> Nat := fun _ => 0
    match (generalizing := false) t with
    | true => keep p
    | false => keep p

-- Wildcard class fields remain local instances (unlike internal matrix column lets).
class HasVal (a : Nat) where
  v : Nat
structure WrapVal (a : Nat) where
  inst : HasVal a
def wildcardClassField (w : WrapVal 1) : Nat :=
  match (generalizing := false) w with
  | ⟨_⟩ => @HasVal.v 1 _
"#,
    );
    // Negative controls: outer `k` is NOT generalized under `generalizing := false`,
    // whereas `generalizing := true` DOES generalize it.
    rejected(
        &base,
        r#"
def badDepMulti (b : Bool) (x : Tag b) (k : b = true) : Nat :=
  match (generalizing := false) b, x with
  | true, Tag.t => 1
  | false, Tag.f => False.elim (falseNeTrue k)
"#,
    );
    rejected(
        &base,
        r#"
def badDepBox (b : Bool) (x : Box b) (k : x.tag = true) : Nat :=
  match (generalizing := false) x with
  | ⟨true, _⟩ => 1
  | ⟨false, _⟩ => False.elim (falseNeTrue k)
"#,
    );
    checked(
        &base,
        r#"
def okDepBoxGenTrue (b : Bool) (x : Box b) (k : x.tag = true) : Nat :=
  match (generalizing := true) x with
  | ⟨true, _⟩ => 1
  | ⟨false, _⟩ => False.elim (falseNeTrue k)
"#,
    );
    rejected(
        &base,
        r#"
def badNestedInnerMustNotRefineOuterColumn (b : Bool) (x : Box b) : Nat :=
  match x with
  | ⟨t, p⟩ =>
    match (generalizing := false) t with
    | true => 1
    | false =>
      let check : false = b := p
      2
"#,
    );
}

#[test]
fn compound_discriminant_pattern_matrix_abstracts_motive_for_both_generalizing_modes() {
    let base = checked(
        &engine(),
        r#"
structure Wrap (p : Prop) where
  b : Bool
  h : match b with | true => p | false => Not p

def getB {p : Prop} (w : Wrap p) : Bool := w.b
"#,
    );
    for annotation in ["", "(generalizing := true)", "(generalizing := false)"] {
        checked(
            &base,
            &format!(
                r#"
theorem compoundMatrix (f : Nat -> Wrap (0 = 0)) : getB (f 0) = true :=
  match {annotation} f 0 with
  | ⟨true, _⟩ => rfl
  | ⟨false, hn⟩ => False.elim (hn rfl)
"#
            ),
        );
    }
    // Pin rejects when abstracting a compound discriminant produces an ill-typed motive
    // because an ungeneralized outer hypothesis `h` still mentions `g 0`.
    for annotation in ["(generalizing := false)", "(generalizing := true)"] {
        rejected(
            &base,
            &format!(
                r#"
structure W where
  b : Bool
def useW (w : W) (_h : w.b = true) : Nat := 0
theorem badMotive (g : Nat -> W) (h : (g 0).b = true) : useW (g 0) h = 0 :=
  match {annotation} g 0 with
  | ⟨true⟩ => rfl
  | ⟨false⟩ => rfl
"#
            ),
        );
    }
}

#[test]
fn equation_and_indexed_matches_respect_generalizing_false() {
    let base = checked(
        &engine(),
        r#"
theorem falseNeTrue (h : false = true) : False := by contradiction

inductive Tag : Bool -> Type
| t : Tag true
| f : Tag false
"#,
    );
    checked(
        &base,
        r#"
def eqAnnKeepOuter (b : Bool) (k : b = true) : Nat :=
  let consume : b = true -> Nat := fun _ => 0
  match (generalizing := false) h : b with
  | true => let check : b = true := h; consume k
  | false => let check : b = false := h; consume k

def indexedKeepOuter (b : Bool) (x : Tag b) (k : b = true) : Nat :=
  let consume : b = true -> Nat := fun _ => 0
  match (generalizing := false) x with
  | Tag.t => consume k
  | Tag.f => consume k

theorem indexedRefinesTarget (b : Bool) (x : Tag b) : Or (b = true) (b = false) :=
  match (generalizing := false) x with
  | Tag.t => Or.inl rfl
  | Tag.f => Or.inr rfl

def eqMatchKeepOuter (a b : Nat) (h : a = b) (k : b = 0) : Nat :=
  let consume : b = 0 -> Nat := fun _ => 0
  match (generalizing := false) h with
  | Eq.refl _ => consume k

theorem eqMatchRefinesTarget (a b : Nat) (h : a = b) : b = a :=
  match (generalizing := false) h with
  | Eq.refl _ => rfl

def constrainedIndexKeepOuter (x : Tag true) (k : x = Tag.t) : Nat :=
  let consume : x = Tag.t -> Nat := fun _ => 0
  match (generalizing := false) x with
  | Tag.t => consume k

theorem constrainedIndexRefinesTarget (x : Tag true) : x = Tag.t :=
  match (generalizing := false) x with
  | Tag.t => rfl

def indexedMultiKeepOuter (b : Bool) (x : Tag b) (y : Bool) (k : b = true) : Nat :=
  let consume : b = true -> Nat := fun _ => 0
  match (generalizing := false) x, y with
  | Tag.t, true => consume k
  | Tag.t, false => consume k
  | Tag.f, _ => consume k
"#,
    );
    for bad in [
        r#"
def badEqAnn (b : Bool) (k : b = true) : Nat :=
  match (generalizing := false) h : b with
  | true => 1
  | false => False.elim (falseNeTrue k)
"#,
        r#"
def badIndexed (b : Bool) (x : Tag b) (k : b = true) : Nat :=
  match (generalizing := false) x with
  | Tag.t => 1
  | Tag.f => False.elim (falseNeTrue k)
"#,
        r#"
theorem badEqMatch (a b : Nat) (h : a = b) (k : b = 0) : a = 0 :=
  match (generalizing := false) h with
  | Eq.refl _ => k
"#,
        r#"
def badIndexedMulti (b : Bool) (x : Tag b) (y : Bool) (k : b = true) : Nat :=
  match (generalizing := false) x, y with
  | Tag.t, true => 1
  | Tag.t, false => 2
  | Tag.f, _ => False.elim (falseNeTrue k)
"#,
    ] {
        rejected(&base, bad);
    }
}

#[test]
fn malformed_or_unsupported_annotations_are_never_discarded() {
    let base = engine();
    for source in [
        "def bad (b : Bool) : Nat := match (generalizing := 0) b with | true => 1 | false => 2",
        "def bad (b : Bool) : Nat := match (generalizing := false false) b with | true => 1 | false => 2",
        "def bad (n : Nat) : Nat := match (generalizing := false) n with | 0 => 0 | k + 1 => bad k",
    ] {
        rejected(&base, source);
    }
}
