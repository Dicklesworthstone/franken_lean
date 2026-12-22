//! Reduction controls must change both simplification and theorem matching.
//! These end-to-end source tests use the native seed and need no Reference installation.
#![forbid(unsafe_code)]

use fln::{Budget, Engine, EngineAdmissionLimits, KVMap, SourceCheckLimits};

fn checked(source: &str) {
    let limits = SourceCheckLimits::new(EngineAdmissionLimits::new(Budget::for_stack_bytes(
        2 * 1024 * 1024,
    )));
    let base = Engine::with_source_seed(limits.admission)
        .unwrap()
        .into_complete()
        .unwrap();
    let options = KVMap::new();
    let root = base.logical_root(&options);
    let result = base
        .check_source_files(&[source.as_bytes()], &options, limits)
        .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
        .into_complete()
        .expect("both native checkers finish");
    assert!(
        result.theorems > 0,
        "the fixture must admit an actual proof"
    );
    assert_eq!(base.logical_root(&options), root);
}

#[test]
fn beta_controls_normalization_matching_and_call_scope() {
    checked(
        r#"
theorem reductionControl (f : Nat → Nat) (x y : Nat) (h : f x = y) :
    f ((fun z => z) x) = y := by
  simp -beta -failIfUnchanged only [h]
  guard_target =ₛ f ((fun z => z) x) = y
  fail_if_success simp -beta only [h]
  simp only [h]
"#,
    );
}

#[test]
fn iota_controls_normalization_and_matching() {
    // Annotate the minor's domain: beta remains enabled and would otherwise
    // normalize the inferred `(fun _ => Nat) n` domain independently of iota.
    checked(
        r#"
theorem reductionControl (f : Nat → Nat) (x y : Nat) (h : f x = y) :
    f (Nat.rec (motive := fun _ => Nat) x (fun (_ : Nat) (r : Nat) => r) Nat.zero) = y := by
  simp -iota -failIfUnchanged only [h]
  guard_target =ₛ f (Nat.rec (motive := fun _ => Nat) x (fun (_ : Nat) (r : Nat) => r) Nat.zero) = y
  fail_if_success simp -iota only [h]
  simp only [h]
"#,
    );
}

#[test]
fn constructor_demands_unfold_reducible_aliases_in_simp_and_dsimp() {
    // Also accepted by the exact 4.32.0 oracle: the major uses reducible WHNF,
    // but the selected branch returns to simp's no-head-delta policy.
    checked(
        r#"
abbrev demandedFlag : Bool := Bool.true
abbrev keptValue (n : Nat) : Nat := n

theorem demandedSimp (f : Nat → Nat) (x y z : Nat) (h : f z = y) :
    f (Bool.rec (motive := fun _ => Nat) x z demandedFlag) = y := by
  simp only [h]

theorem demandedDsimp (f : Nat → Nat) (x y z : Nat) (h : f (keptValue z) = y) :
    f (Bool.rec (motive := fun _ => Nat) x (keptValue z) demandedFlag) = y := by
  dsimp only
  guard_target =ₛ f (keptValue z) = y
  exact h

theorem demandedIotaControl (f : Nat → Nat) (x y z : Nat) (h : f z = y) :
    f (Bool.rec (motive := fun _ => Nat) x z demandedFlag) = y := by
  fail_if_success dsimp -iota only
  dsimp only
  exact h
"#,
    );
}

#[test]
fn constructor_demands_preserve_ordinary_definitions_and_neutral_majors() {
    checked(
        r#"
def ordinaryFlag : Bool := Bool.true
abbrev flagIdentity (b : Bool) : Bool := b

theorem demandedOpacity (f : Nat → Nat) (x y z : Nat) (h : f z = y) :
    f (Bool.rec (motive := fun _ => Nat) x z ordinaryFlag) = y := by
  fail_if_success simp only [h]
  simp only [ordinaryFlag, h]

theorem demandedNeutral (f : Nat → Nat) (x y z : Nat) (b : Bool)
    (h : f (Bool.rec (motive := fun _ => Nat) x z (flagIdentity b)) = y) :
    f (Bool.rec (motive := fun _ => Nat) x z (flagIdentity b)) = y := by
  dsimp -failIfUnchanged only
  guard_target =ₛ f (Bool.rec (motive := fun _ => Nat) x z (flagIdentity b)) = y
  exact h
"#,
    );
}

#[test]
fn overloaded_numeral_majors_keep_class_projection_transparency() {
    // At the pin a bare `0` keeps its semireducible OfNat projection; unlike
    // Nat.zero it does not expose a constructor until that field is selected.
    checked(
        r#"
theorem ordinaryNumeralMajor (f : Nat → Nat) (x y : Nat) (h : f x = y) :
    f (Nat.rec (motive := fun _ => Nat) x (fun (_ : Nat) (r : Nat) => r) 0) = y := by
  fail_if_success simp only [h]
  simp -failIfUnchanged only
  guard_target =ₛ f (Nat.rec (motive := fun _ => Nat) x (fun (_ : Nat) (r : Nat) => r) 0) = y
  simp only [OfNat.ofNat, h]
"#,
    );
}

#[test]
fn selected_class_fields_reduce_instance_receivers_with_scoped_controls() {
    checked(
        r#"
class DemandPicker where
  pick : Nat → Nat

instance demandPicker : DemandPicker where
  pick := fun n => n

def hiddenPicker : DemandPicker := demandPicker
abbrev keptArgument (n : Nat) : Nat := n

theorem selectedClassProjection (f : Nat → Nat) (x y : Nat)
    (h : f (keptArgument x) = y) : f (DemandPicker.pick (keptArgument x)) = y := by
  dsimp -beta only [DemandPicker.pick]
  guard_target =ₛ f (keptArgument x) = y
  exact h

theorem hiddenClassReceiver (f : Nat → Nat) (x y : Nat) (h : f x = y) :
    f (@DemandPicker.pick hiddenPicker x) = y := by
  fail_if_success dsimp only [DemandPicker.pick]
  guard_target =ₛ f (@DemandPicker.pick hiddenPicker x) = y
  exact h

theorem classReceiverBetaControl (f : Nat → Nat) (x y : Nat) (h : f x = y) :
    f (@DemandPicker.pick ((fun d : DemandPicker => d) demandPicker) x) = y := by
  fail_if_success dsimp -beta only [DemandPicker.pick]
  dsimp only [DemandPicker.pick]
  exact h

theorem selectedClassSimpWithoutBeta (f : Nat → Nat) (x y : Nat)
    (h : f (keptArgument x) = y) : f (DemandPicker.pick (keptArgument x)) = y := by
  simp -beta only [DemandPicker.pick, h]
"#,
    );
}

#[test]
fn zeta_controls_matching_and_retains_used_have_bindings() {
    checked(
        r#"
theorem reductionControl (f : Nat → Nat) (x y : Nat) (h : f x = y) :
    f (have n := x; n) = y := by
  simp -zeta -failIfUnchanged only [h]
  guard_target =ₛ f (have n := x; n) = y
  fail_if_success simp -zeta only [h]
  simp only [h]
"#,
    );
}

#[test]
fn zeta_unused_can_remove_dead_haves_without_substituting_used_ones() {
    checked(
        r#"
theorem reductionControl (f : Nat → Nat) (x y : Nat) (h : f x = y) :
    (have unused := x; f x) = y := by
  simp -zeta -zetaUnused -failIfUnchanged only
  guard_target =ₛ (have unused := x; f x) = y
  fail_if_success simp -zeta -zetaUnused only
  simp -zeta only
  guard_target =ₛ f x = y
  exact h
"#,
    );
}

#[test]
fn unused_haves_beneath_lambdas_are_reduced_in_their_outer_scope() {
    checked(
        r#"
theorem reductionControl (f : Nat → Nat) :
    (fun x : Nat => have unused := x; f x) = (fun x => f x) := by
  simp -zeta -zetaUnused -failIfUnchanged only
  guard_target =ₛ (fun x : Nat => have unused := x; f x) = (fun x => f x)
  simp -zeta only
"#,
    );
}

#[test]
fn dsimp_simplifies_inside_retained_haves_and_restores_default_reduction() {
    checked(
        r#"
theorem reductionControl (f : Nat → Nat) (x y : Nat) (h : f x = y) :
    (have n : Nat := (fun z => z) x; f ((fun z => z) n)) = y := by
  dsimp -zeta only
  guard_target =ₛ (have n : Nat := x; f n) = y
  dsimp only
  guard_target =ₛ f x = y
  exact h
"#,
    );
}

#[test]
fn dsimp_simpa_and_conversion_share_beta_configuration() {
    for tactic in ["dsimp", "simp"] {
        checked(&format!(
            r#"
theorem reductionControl (f : Nat → Nat) (x y : Nat) (h : f x = y) :
    f ((fun z => z) x) = y := by
  {tactic} -beta -failIfUnchanged only
  guard_target =ₛ f ((fun z => z) x) = y
  fail_if_success {tactic} -beta only
  {tactic} only
  exact h
"#
        ));
    }
    // `simpa` simplifies both parts under the configuration, but compares the results outside it
    // (vendored `Lean/Elab/Tactic/Simpa.lean:119-121`): the pin closes the first goal with
    // `-beta`, and keeps the redex of the second from matching `hz`.
    checked(
        r#"
theorem reductionControl (f : Nat → Nat) (x y : Nat) (h : f x = y) :
    f ((fun z => z) x) = y := by
  conv => lhs; simp -beta only
  guard_target =ₛ f ((fun z => z) x) = y
  simpa -beta only using h
theorem simplifiedParts (f : Nat → Nat) (x y z : Nat) (hz : f x = z) (h : z = y) :
    f ((fun n => n) x) = y := by
  fail_if_success simpa -beta only [hz] using h
  simpa only [hz] using h
"#,
    );
}

#[test]
fn retained_haves_allow_body_rewriting_without_substitution() {
    checked(
        r#"
theorem reductionControl (f g : Nat → Nat) (a : Nat) (h : ∀ x, f x = g x) :
    (have x := a; f x) = (have x := a; g x) := by
  simp -zeta only [h]
"#,
    );
}

#[test]
fn selected_definition_unfolding_and_rule_elaboration_keep_their_own_scope() {
    checked(
        r#"
def configuredIdentity (n : Nat) : Nat := n
theorem explicitUnfolding (f : Nat → Nat) (x y : Nat) (h : f x = y) :
    f (configuredIdentity x) = y := by
  simp -beta only [configuredIdentity, h]
-- A local proof's statement keeps its redex without beta and is then no equation:
-- the pin reports "`simp` made no progress".
theorem ruleElaboration (f : Nat → Nat) (x y : Nat) (h : f x = y) : f x = y := by
  fail_if_success simp -beta only [(show (fun p : Prop => p) (f x = y) from h)]
  simp only [(show (fun p : Prop => p) (f x = y) from h)]
"#,
    );
}

#[test]
fn global_index_keys_and_local_proof_keys_follow_their_distinct_configurations() {
    checked(include_str!("source_simp_index_config.lean"));
}

#[test]
fn named_projection_receiver_cannot_bypass_disabled_beta() {
    checked(
        r#"
structure ReductionCell where
  value : Nat

theorem projectionControl (n m : Nat) (h : n = m) :
    ((fun c : ReductionCell => c) (ReductionCell.mk n)).value = m := by
  dsimp -beta -failIfUnchanged only
  guard_target =ₛ ((fun c : ReductionCell => c) (ReductionCell.mk n)).value = m
  fail_if_success dsimp -beta only
  dsimp only
  guard_target =ₛ n = m
  exact h
"#,
    );
}

#[test]
fn custom_dischargers_use_ordinary_reduction_while_matching_keeps_its_configuration() {
    checked(
        r#"
theorem dischargerReductionScope
    (P : Prop) (h : (fun p : Prop => p) P)
    (a b : Nat) (step : P → a = b) : a = b := by
  simp -beta (disch := assumption) only [step]

theorem dischargerMatchingScope
    (P : Prop) (h : (fun p : Prop => p) P)
    (f : Nat → Nat) (x y : Nat) (step : P → f x = y) :
    f ((fun z => z) x) = y := by
  fail_if_success simp -beta (disch := assumption) only [step]
  simp (disch := assumption) only [step]
"#,
    );
}
