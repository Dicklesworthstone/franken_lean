//! Unconditional pre rules retain checked evidence and run before their arguments.
#![forbid(unsafe_code)]

use fln::{Budget, Engine, EngineAdmissionLimits, KVMap, Name, Outcome, SourceCheckLimits};
use fln_elab::source::scope::simp;

fn limits() -> EngineAdmissionLimits {
    EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024))
}

fn engine() -> Engine {
    Engine::with_source_seed(limits())
        .unwrap()
        .into_complete()
        .unwrap()
}

fn checked(base: &Engine, source: &str) -> fln::SourceFileCheck {
    base.check_source_files(
        &[source.as_bytes()],
        &KVMap::new(),
        SourceCheckLimits::new(limits()),
    )
    .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
    .into_complete()
    .expect("both native checkers finish")
}

fn refused(base: &Engine, source: &str) {
    let before = base.logical_root(&KVMap::new());
    let result = base.check_source_files(
        &[source.as_bytes()],
        &KVMap::new(),
        SourceCheckLimits::new(limits()),
    );
    assert!(!matches!(result, Ok(Outcome::Complete(_))), "{source}");
    assert_eq!(base.logical_root(&KVMap::new()), before);
}

fn unsupported(base: &Engine, source: &str) {
    capability_limit(base, source, "unconditional linear-pattern profile");
}

fn capability_limit(base: &Engine, source: &str, detail: &str) {
    let before = base.logical_root(&KVMap::new());
    let error = base
        .check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        )
        .expect_err("general pre rewriting must remain a capability limit");
    assert_eq!(error.disposition().2, 5, "{source}\n{error:?}");
    assert!(error.to_string().contains(detail), "{error:?}");
    assert_eq!(base.logical_root(&KVMap::new()), before);
}

const LAWS: &str = "axiom keep : Nat → Nat → Nat\n\
    axiom slow : Nat → Nat\n\
    axiom keepLaw (a b : Nat) : keep a b = b\n\
    axiom expansion (n : Nat) : slow n = slow (slow n)\n\
    theorem erase (a b : Nat) : keep a b = b := keepLaw a b\n";

#[test]
fn explicit_pre_erasure_does_not_simplify_the_discarded_argument() {
    let base = checked(&engine(), LAWS).engine;
    for tactic in [
        "simp only [expansion, ↓ erase]",
        "simp only [↑ expansion, ↓ erase]",
        "simpa only [expansion, ↓ erase]",
        "conv => lhs; simp only [expansion, ↓ erase]",
    ] {
        checked(
            &base,
            &format!("theorem use (n : Nat) : keep (slow n) n = n := by\n  {tactic}"),
        );
    }
    refused(
        &base,
        "theorem postOnly (n : Nat) : keep (slow n) n = n := by simp only [expansion, ↑ erase]",
    );
    checked(
        &base,
        "theorem atHypothesis (n : Nat) (P : Nat → Prop) (proof : P (keep (slow n) n)) : P n := by simp only [expansion, ↓ erase] at proof; exact proof",
    );
    checked(
        &base,
        "theorem underBinder : (fun n : Nat => keep (slow n) n) = (fun n : Nat => n) := by simp only [expansion, ↓ erase]",
    );
}

#[test]
fn pre_rewrites_rebuild_results_before_visiting_discarded_arguments() {
    let base = checked(
        &engine(),
        "axiom wrap : Nat → Nat → Nat\n\
         axiom slow : Nat → Nat\n\
         axiom rebuild (a b : Nat) : wrap a b = Nat.succ b\n\
         axiom expansion (n : Nat) : slow n = slow (slow n)",
    )
    .engine;
    for tactic in [
        "simp only [expansion, ↓ rebuild]",
        "simpa only [expansion, ↓ rebuild]",
        "conv => lhs; simp only [expansion, ↓ rebuild]",
    ] {
        checked(
            &base,
            &format!("theorem use (n : Nat) : wrap (slow n) n = Nat.succ n := by\n  {tactic}"),
        );
    }
    // This cycles if the discarded argument is simplified before the rewrite.
    refused(
        &base,
        "theorem postOnly (n : Nat) : wrap (slow n) n = Nat.succ n := by simp only [expansion, ↑ rebuild]",
    );
    checked(
        &base,
        "theorem underBinder : (fun n : Nat => wrap (slow n) n) = (fun n : Nat => Nat.succ n) := by simp only [expansion, ↓ rebuild]",
    );
    checked(
        &base,
        "theorem atHypothesis (n : Nat) (P : Nat → Prop) (proof : P (wrap (slow n) n)) : P (Nat.succ n) := by simp only [expansion, ↓ rebuild] at proof; exact proof",
    );
    refused(
        &base,
        "theorem wrongResult (n : Nat) : wrap (slow n) n = n := by simp only [expansion, ↓ rebuild]",
    );
}

#[test]
fn pre_rewrites_revisit_new_heads_and_duplicate_matched_arguments() {
    let base = checked(
        &engine(),
        "axiom start : Nat → Nat\n\
         axiom twice : Nat → Nat\n\
         axiom finish : Nat → Nat → Nat\n\
         axiom next (n : Nat) : start n = twice n\n\
         axiom duplicate (n : Nat) : twice n = finish n n\n\
         axiom backwards (n : Nat) : finish n n = twice n",
    )
    .engine;
    for tactic in [
        "simp only [↓ next, ↓ duplicate]",
        "simp only [↓ next, ↓ ← backwards]",
    ] {
        checked(
            &base,
            &format!("theorem use (n : Nat) : start n = finish n n := by {tactic}"),
        );
    }
    for registration in [
        "attribute [simp ↓] next duplicate",
        "attribute [local simp ↓] next duplicate",
        "attribute [method_specs_simp ↓] next duplicate",
    ] {
        let tactic = if registration.contains("method_specs_simp") {
            "simp only [method_specs_simp]"
        } else {
            "simp"
        };
        checked(
            &base,
            &format!("{registration}\ntheorem use (n : Nat) : start n = finish n n := by {tactic}"),
        );
    }
    refused(
        &base,
        "section\nattribute [local simp ↓] next duplicate\nend\ntheorem escaped (n : Nat) : start n = finish n n := by simp",
    );
}

#[test]
fn pre_permutation_rules_keep_ordered_rewriting() {
    let base = checked(
        &engine(),
        "axiom combine : Nat → Nat → Nat\naxiom commute (a b : Nat) : combine a b = combine b a",
    )
    .engine;
    checked(
        &base,
        "theorem use (a b : Nat) : combine a b = combine b a := by simp only [↓ commute]",
    );
    refused(
        &base,
        "theorem wrong (a b : Nat) : combine a b = combine a a := by simp only [↓ commute]",
    );
}

#[test]
fn pre_rewrites_handle_constant_results_and_polymorphic_telescopes() {
    checked(
        &engine(),
        "axiom c : Nat\n\
         axiom ground : c = 7\n\
         axiom f : Nat → Nat\n\
         axiom toZero (n : Nat) : f n = 0\n\
         theorem constantResult (n : Nat) : f n = 0 := by simp only [↓ toZero]\n\
         theorem groundResult : c = 7 := by simp only [↓ ground]\n\
         axiom polyF {A : Type} : A → A\n\
         axiom polyG {A : Type} : A → A\n\
         axiom polyLaw {A : Type} (x : A) : polyF x = polyG x\n\
         theorem polymorphic (A : Type) (x : A) : polyF x = polyG x := by simp only [↓ polyLaw]",
    );
}

#[test]
fn pre_traversal_chooses_the_ancestor_before_a_higher_priority_descendant() {
    let source = format!(
        "{LAWS}\naxiom wrap : Nat → Nat\naxiom unwrap (n : Nat) : wrap n = n\nattribute [simp ↓ 1] erase\nattribute [simp ↓ 2000] unwrap\nattribute [simp] expansion\ntheorem use (n : Nat) : keep (wrap (slow n)) n = n := by simp"
    );
    checked(&engine(), &source);
}

#[test]
fn reversed_erasures_and_post_rule_premises_use_checked_pre_evidence() {
    let base = checked(&engine(), LAWS).engine;
    checked(
        &base,
        "axiom backwards (a b : Nat) : b = keep a b\ntheorem reverseUse (n : Nat) : keep (slow n) n = n := by simp only [expansion, ↓ ← backwards]",
    );
    checked(
        &base,
        "axiom k : Nat → Nat\naxiom conditionalLaw (n : Nat) : keep (slow n) n = n → k n = n\ntheorem premiseUse (n : Nat) : k n = n := by simp only [expansion, conditionalLaw, ↓ erase]",
    );
}

#[test]
fn pre_erasure_uses_matched_dictionaries_and_refuses_requested_rechecking() {
    let base = checked(
        &engine(),
        "class Choice where\n  marker : Nat\naxiom keepChoice [c : Choice] (n : Nat) : Nat\naxiom eraseChoice [c : Choice] (n : Nat) : @keepChoice c n = n\nabbrev other : Choice := { marker := 42 }",
    )
    .engine;
    checked(
        &base,
        "theorem use (n : Nat) : @keepChoice other n = n := by simp only [↓ eraseChoice]",
    );
    capability_limit(
        &base,
        "set_option tactic.skipAssignedInstances false in\ntheorem recheck (n : Nat) : @keepChoice other n = n := by simp only [↓ eraseChoice]",
        "assigned instance rechecking",
    );
}

#[test]
fn explicit_pre_proof_definitions_rewrite_while_data_definitions_unfold() {
    let base = checked(&engine(), LAWS).engine;
    checked(
        &base,
        "def evidence (a b : Nat) : keep a b = b := erase a b\ntheorem use (n : Nat) : keep (slow n) n = n := by simp only [expansion, ↓ evidence]",
    );
    checked(
        &base,
        "axiom project {A : Sort u} (a b : A) : A\naxiom projectLaw {A : Sort u} (a b : A) : project a b = b\ndef evidence {A : Sort u} (a b : A) : project a b = b := projectLaw a b\ntheorem use (n : Nat) : project (slow n) n = n := by simp only [expansion, ↓ evidence]",
    );
    checked(
        &base,
        "def dataIdentity (n : Nat) : Nat := n\ntheorem use (n : Nat) : dataIdentity n = n := by simp only [↓ dataIdentity]",
    );
}

#[test]
fn dsimp_pre_theorems_erase_an_argument_before_a_post_rule_can_expand_it() {
    checked(
        &engine(),
        "def discard (a b : Nat) : Nat := b\ndef slow (n : Nat) : Nat := n\ndef spin (n : Nat) : Nat := n\ntheorem discardRule (a b : Nat) : discard a b = b := rfl\ntheorem expansion (n : Nat) : slow n = slow (spin n) := rfl\nattribute [irreducible] discard slow spin\ntheorem use (n : Nat) : discard (slow n) n = n := by dsimp only [expansion, ↓ discardRule]",
    );
}

#[test]
fn dsimp_pre_theorems_rebuild_results_with_checked_reflexivity() {
    let base = checked(
        &engine(),
        "def rebuildDiscard (a b : Nat) : Nat := Nat.succ b\ndef slow (n : Nat) : Nat := n\ndef spin (n : Nat) : Nat := n\ntheorem discardRule (a b : Nat) : rebuildDiscard a b = Nat.succ b := rfl\ntheorem expansion (n : Nat) : slow n = slow (spin n) := rfl\nattribute [irreducible] rebuildDiscard slow spin",
    )
    .engine;
    checked(
        &base,
        "theorem use (n : Nat) : rebuildDiscard (slow n) n = Nat.succ n := by dsimp only [expansion, ↓ discardRule]",
    );
    refused(
        &base,
        "axiom forged (a b : Nat) : rebuildDiscard a b = b\ntheorem wrong (n : Nat) : rebuildDiscard (slow n) n = n := by dsimp only [↓ forged]",
    );
}

#[test]
fn declaration_local_and_named_registrations_retain_phase() {
    let base = checked(&engine(), LAWS).engine;
    checked(
        &base,
        "attribute [simp ↓] erase\nattribute [simp] expansion\ntheorem use (n : Nat) : keep (slow n) n = n := by simp",
    );
    checked(
        &base,
        "attribute [local simp ↓] erase\nattribute [local simp] expansion\ntheorem use (n : Nat) : keep (slow n) n = n := by simp",
    );
    checked(
        &base,
        "attribute [method_specs_simp ↓] erase\nattribute [method_specs_simp] expansion\ntheorem use (n : Nat) : keep (slow n) n = n := by simp only [method_specs_simp]",
    );
    refused(
        &base,
        "section\nattribute [local simp ↓] erase\nend\ntheorem use (n : Nat) : keep (slow n) n = n := by simp",
    );
}

#[test]
fn binder_name_hint_definition_registers_its_equation_before_children() {
    let base = engine();
    let result = checked(
        &base,
        "@[simp ↓, expose, implicit_reducible]\ndef binderNameHint {α : Sort u} {β : Sort v} {γ : Sort w} (v : α) (binder : β) (e : γ) : γ := e\ntheorem use (n : Nat) : binderNameHint n (fun x : Nat => x) n = n := by simp",
    );
    let equation = Name::from_components(["binderNameHint", "eq_1"]);
    let entries = simp::read(result.engine.environment()).unwrap();
    assert!(
        entries
            .iter()
            .any(|entry| entry.declaration == equation && !entry.post)
    );
    let exported =
        simp::export::registrations(base.environment(), result.engine.environment(), 1 << 20)
            .unwrap();
    assert!(exported.entries.iter().any(|entry| matches!(entry, simp::export::Kind::Theorem(theorem) if theorem.origin == equation && !theorem.post)));
}

#[test]
fn both_phases_survive_reregistration_and_origin_erasure_removes_both() {
    let base = checked(&engine(), LAWS).engine;
    let result = checked(
        &base,
        "attribute [simp ↓ 700] erase\nattribute [simp ↑ 900] erase",
    );
    let rows = simp::read(result.engine.environment()).unwrap();
    let selected: Vec<_> = rows
        .iter()
        .filter(|entry| entry.declaration == Name::from_components(["erase"]))
        .collect();
    assert_eq!(selected.len(), 2);
    assert!(
        selected
            .iter()
            .any(|entry| !entry.post && entry.priority == 700)
    );
    assert!(
        selected
            .iter()
            .any(|entry| entry.post && entry.priority == 900)
    );
    let erased = checked(&result.engine, "attribute [-simp] erase");
    assert!(simp::read(erased.engine.environment()).unwrap().is_empty());
    assert_eq!(simp::read(result.engine.environment()).unwrap(), rows);
}

#[test]
fn general_pre_patterns_and_omitted_premises_are_typed_limits() {
    let base = checked(&engine(), "axiom f : Nat → Nat\naxiom g : Nat → Nat\naxiom x : Nat\naxiom y : Nat\naxiom preF : f 0 = x\naxiom postG (n : Nat) : g n = 0\naxiom postF : f 0 = y\naxiom P : Prop\naxiom conditionalErase (n : Nat) : P → f n = n").engine;
    // The pin uses postF after simplifying g n. Retrying preF at the parent
    // would choose a different normal form, so this shape is not enabled.
    unsupported(
        &base,
        "theorem finiteInterleaving (n : Nat) : f (g n) = y := by simp only [↓ preF, postG, postF]",
    );
    // All telescope variables must occur in the pattern; a missing proof
    // binder would otherwise discharge a premise in a discarded argument.
    unsupported(
        &base,
        "theorem premise (n : Nat) : f n = n := by simp only [↓ conditionalErase]",
    );
    checked(
        &base,
        "attribute [simp ↓] preF\ntheorem unrelated (n : Nat) : g n = 0 := by simp [postG]",
    );
}

// The source seed has ite/dite but does not register the default conditional
// procedures until their proof lemmas exist. Build those lemmas through the
// ordinary source elaborator and both checkers, rather than forging metadata
// or giving a procedure an axiom with an unchecked statement.
const CONDITIONAL_LEMMAS: &str = r#"
theorem of_eq_true {p : Prop} (h : p = True) : p := by
  cases h
  exact True.intro
theorem of_eq_false {p : Prop} (h : p = False) : Not p := by
  cases h
  exact fun proof => proof
theorem ite_cond_eq_true.{u} {A : Sort u} {p : Prop} [decision : Decidable p]
    (yes no : A) (h : p = True) : (if p then yes else no) = yes := by
  cases decision with
  | isFalse hn => exact False.elim (hn (of_eq_true h))
  | isTrue hp => rfl
theorem ite_cond_eq_false.{u} {A : Sort u} {p : Prop} [decision : Decidable p]
    (yes no : A) (h : p = False) : (if p then yes else no) = no := by
  cases decision with
  | isFalse hn => rfl
  | isTrue hp => exact False.elim (of_eq_false h hp)
theorem dite_cond_eq_true.{u} {A : Sort u} {p : Prop} [decision : Decidable p]
    (yes : p → A) (no : Not p → A) (h : p = True) :
    (if proof : p then yes proof else no proof) = yes (of_eq_true h) := by
  cases decision with
  | isFalse hn => exact False.elim (hn (of_eq_true h))
  | isTrue hp => rfl
theorem dite_cond_eq_false.{u} {A : Sort u} {p : Prop} [decision : Decidable p]
    (yes : p → A) (no : Not p → A) (h : p = False) :
    (if proof : p then yes proof else no proof) = no (of_eq_false h) := by
  cases decision with
  | isFalse hn => rfl
  | isTrue hp => exact False.elim (of_eq_false h hp)
"#;

#[test]
fn an_outer_pre_erasure_skips_an_if_with_a_cycling_condition() {
    let base = checked(&engine(), CONDITIONAL_LEMMAS).engine;
    let base = checked(
        &base,
        r#"
axiom P : Prop
axiom Q : Prop
axiom decideP : Decidable P
attribute [instance] decideP
axiom pq : P = Q
axiom qp : Q = P
axiom keep : Nat → Nat → Nat
axiom erase (a b : Nat) : keep a b = b
"#,
    )
    .engine;
    refused(
        &base,
        "theorem cycleControl : P = P := by\n  conv => lhs; simp only [pq, qp]\n  rfl",
    );
    checked(
        &base,
        "theorem erasedCondition (n m : Nat) : keep (if P then n else m) n = n := by simp [pq, qp, ↓ erase]",
    );
}

#[test]
fn a_known_condition_discards_a_branch_with_pre_erasures_and_post_cycles() {
    let base = checked(&engine(), CONDITIONAL_LEMMAS).engine;
    let base = checked(
        &base,
        r#"
axiom slow : Nat → Nat
axiom fast : Nat → Nat
axiom expand (n : Nat) : slow n = fast n
axiom contract (n : Nat) : fast n = slow n
axiom P : Prop
axiom Q : Prop
axiom pq : P = Q
axiom qp : Q = P
axiom conditionalExpansion (n : Nat) : P → slow n = fast n
axiom keep : Nat → Nat → Nat
axiom erase (a b : Nat) : keep a b = b
"#,
    )
    .engine;
    refused(
        &base,
        "theorem cycleControl (n : Nat) : slow n = slow n := by\n  conv => lhs; simp only [expand, contract]\n  rfl",
    );
    checked(
        &base,
        r#"
theorem erasedBranch (p : Prop) [Decidable p] (known : p) (n : Nat) :
    (if p then n else keep (slow n) n) = n := by
  simp [known, ↓ erase, expand, contract]
theorem erasedDependentBranch (p : Prop) [Decidable p] (known : p) (n : Nat) :
    (if proof : p then n else keep (slow n) n) = n := by
  simp [known, ↓ erase, expand, contract]
"#,
    );
    unsupported(
        &base,
        "theorem omittedPremise (n : Nat) : slow n = fast n := by simp [↓ conditionalExpansion, pq, qp]",
    );
}

#[test]
fn an_unknown_condition_still_allows_pre_theorems_in_its_branches() {
    let base = checked(&engine(), CONDITIONAL_LEMMAS).engine;
    let base = checked(&base, LAWS).engine;
    checked(
        &base,
        r#"
theorem unknownCondition (p : Prop) [Decidable p] (n m : Nat) :
    (if p then keep (slow n) n else m) = (if p then n else m) := by
  simp [expansion, ↓ erase]
"#,
    );
}

#[test]
fn conditional_simprocs_reduce_ite_and_dite_selectively_and_honor_erasure() {
    let base = checked(&engine(), CONDITIONAL_LEMMAS).engine;
    checked(
        &base,
        r#"
theorem dite_only (a b : Nat) : (if _ : True then a else b) = a := by
  simp only [↓reduceDIte]
theorem ite_only (a b : Nat) : (if False then a else b) = b := by
  simp only [↓reduceIte]
theorem dite_with_hyp (p : Prop) [Decidable p] (h : p) (a b : Nat) :
    (if _ : p then a else b) = a := by
  simp only [h, ↓reduceDIte]
theorem ite_with_erased_dite (a b : Nat) : (if True then a else b) = a := by
  simp [-reduceDIte]
theorem dite_with_erased_ite (a b : Nat) : (if _ : True then a else b) = a := by
  simp [-reduceIte]
theorem local_shadow (reduceDIte : Nat → Nat) (a : Nat) (h : reduceDIte a = a) :
    reduceDIte a = a := by
  simp only [h]
"#,
    );
    for source in [
        "theorem bad (a b : Nat) : (if _ : True then a else b) = a := by simp only [↓reduceIte]",
        "theorem bad (a b : Nat) : (if True then a else b) = a := by simp only [↓reduceDIte]",
        "theorem bad (a b : Nat) : (if True then a else b) = a := by simp [-reduceIte]",
        "theorem bad (a b : Nat) : (if _ : True then a else b) = a := by simp [-reduceDIte]",
    ] {
        refused(&base, source);
    }
}
