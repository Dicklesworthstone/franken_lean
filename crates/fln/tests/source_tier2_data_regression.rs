//! End-to-end regression tests for `Init/Data` Tier-2 parity mechanisms (`fln-3btq`):
//! - custom & regular eliminator alias anonymization and reverted-discriminant shadowing (`case succ x =>`)
//! - dependent multi-column match alias preservation (`match n, P, H`)
//! - `simp` proper-subterm fixed-point freeze vs genuine root-cycle refusal
//! - `simp` `abstractMVars` on placeholder arguments (`simp [(succ_ne_self _).symm]`) and wildcard-first candidate order
//! - lifted `let rec` equation theorem rewriting (`rw [myTR]`)
//! - nested postponed `by` tactics inside resumed `by` blocks and open-lctx deferral
//! - direct `Nat` order proofs in `omega` + `coercions` alpha-equiv fast path + persistent `local_facts_cache`
//! - `apply` preserving secondary metavariable subgoals (`otherMVarIds`) and `rw`/`simpa` postponed `by` proofs.
#![forbid(unsafe_code)]
use fln::{Budget, Engine, EngineAdmissionLimits, KVMap, SourceCheckLimits};

fn budget() -> Budget {
    Budget::for_stack_bytes(2 * 1024 * 1024)
}

fn check_limits() -> SourceCheckLimits {
    SourceCheckLimits::new(EngineAdmissionLimits::new(budget()))
}

fn engine() -> Engine {
    Engine::with_source_seed(EngineAdmissionLimits::new(budget()))
        .unwrap()
        .into_complete()
        .unwrap()
}

fn check_ok(base: &Engine, source: &str) -> Engine {
    base.check_source_files(&[source.as_bytes()], &KVMap::new(), check_limits())
        .unwrap_or_else(|e| panic!("expected acceptance:\n{source}\nerror: {e:?}"))
        .into_complete()
        .unwrap()
        .engine
}

fn check_err(base: &Engine, source: &str) {
    let outcome = base.check_source_files(&[source.as_bytes()], &KVMap::new(), check_limits());
    assert!(
        outcome.is_err(),
        "expected refusal, but source succeeded:\n{source}"
    );
}

fn with_nat_order() -> Engine {
    check_ok(
        &engine(),
        r#"
abbrev Unit : Type := PUnit
abbrev Unit.unit : Unit := PUnit.unit

inductive Nat.le (n : Nat) : Nat → Prop
  | refl : Nat.le n n
  | step : {m : Nat} → Nat.le n m → Nat.le n (Nat.succ m)

@[reducible] def Nat.lt (n m : Nat) : Prop := Nat.le (Nat.succ n) m

theorem Nat.zero_le : (n : Nat) → Nat.le 0 n
  | 0 => Nat.le.refl
  | Nat.succ n => Nat.le.step (Nat.zero_le n)

theorem Nat.succ_le_succ {n m : Nat} : Nat.le n m → Nat.le (Nat.succ n) (Nat.succ m)
  | Nat.le.refl => Nat.le.refl
  | Nat.le.step h => Nat.le.step (Nat.succ_le_succ h)

theorem Nat.succ_pos (n : Nat) : Nat.lt 0 (Nat.succ n) :=
  Nat.succ_le_succ (Nat.zero_le n)

theorem Nat.le_of_succ_le {n : Nat} : ∀ {m : Nat}, Nat.le (Nat.succ n) m → Nat.le n m
  | _, Nat.le.refl => Nat.le.step Nat.le.refl
  | _, Nat.le.step h => Nat.le.step (Nat.le_of_succ_le h)

theorem Nat.le_of_succ_le_succ {n m : Nat} : Nat.le (Nat.succ n) (Nat.succ m) → Nat.le n m
  | Nat.le.refl => Nat.le.refl
  | Nat.le.step h => Nat.le_of_succ_le h

theorem Nat.not_succ_le_zero (n : Nat) (h : Nat.le (Nat.succ n) 0) : False := by
  cases h

theorem Nat.lt_irrefl : ∀ (n : Nat), ¬ Nat.le (Nat.succ n) n
  | 0, h => Nat.not_succ_le_zero 0 h
  | Nat.succ n, h => Nat.lt_irrefl n (Nat.le_of_succ_le_succ h)

theorem Nat.lt_succ_of_lt {a b : Nat} (h : Nat.lt a b) : Nat.lt a (Nat.succ b) :=
  Nat.le.step h

theorem Nat.lt_succ_self (n : Nat) : Nat.lt n (Nat.succ n) :=
  Nat.le.refl

@[cases_eliminator]
def Nat.casesAuxOn.{u} {motive : Nat → Sort u} (t : Nat)
    (zero : motive 0) (succ : (n : Nat) → motive (n + 1)) : motive t :=
  Nat.casesOn t zero succ
"#,
    )
}

#[test]
fn cases_after_offset_pattern_hides_eliminated_alias_and_reverted_discriminant() {
    let base = with_nat_order();
    // Exercises `@[cases_eliminator]` (`Nat.casesAuxOn`) when `case succ x =>`
    // reuses the pattern binder name `x` from `| x + 1, w =>`.
    check_ok(
        &base,
        r#"
theorem cases_rebind_x_custom :
    ∀ {x : Nat}, Nat.lt 0 x → (x + 1 = x + 1)
  | x + 1, w => by
    cases x
    case zero => rfl
    case succ x =>
      have check_type : (x + 2) = (x + 2) := rfl
      exact rfl

theorem cases_rebind_x_checks_goal_value :
    ∀ {x : Nat}, Nat.lt 0 x → ∀ (f : Nat → Nat), f x = f x
  | x + 1, w => by
    intro f
    cases x
    case zero => rfl
    case succ x =>
      have h : f (x + 2) = f (x + 2) := rfl
      exact h
"#,
    );
    // Negative control: after `cases x; case succ x =>`, `x` is the new `succ`
    // field (`orig = x + 2`), so `(x + 1)` must NOT equal the goal's `orig`.
    check_err(
        &base,
        r#"
theorem cases_rebind_x_rejects_old_alias :
    ∀ {x : Nat}, Nat.lt 0 x → ∀ (P : Nat → Prop), P x → P x
  | x + 1, w => by
    intro P hp
    cases x
    case zero => exact hp
    case succ x =>
      have bad : P (x + 1) := hp
      exact bad
"#,
    );
    // Negative control: `x` must not remain in scope in `case zero =>`.
    check_err(
        &base,
        r#"
theorem cases_zero_eliminates_x :
    ∀ {x : Nat}, Nat.lt 0 x → Nat
  | x + 1, w => by
    cases x
    case zero => exact x
    case succ y => exact y
"#,
    );
}

#[test]
fn dependent_multi_column_match_keeps_reverted_alias() {
    let base = with_nat_order();
    check_ok(
        &base,
        r#"
def depBall :
    ∀ (n : Nat) (P : (k : Nat) → Nat.le (Nat.succ k) n → Prop) [∀ k h, Decidable (P k h)],
      Decidable (∀ k h, P k h)
  | 0, _, _ => Decidable.isTrue (fun k h => False.elim (Nat.not_succ_le_zero k h))
  | n + 1, P, H =>
    match @depBall n (fun k hk => P k (Nat.le.step hk)) (fun k hk => H k (Nat.le.step hk)) with
    | Decidable.isFalse h =>
      Decidable.isFalse (fun hall => h (fun k hk => hall k (Nat.le.step hk)))
    | Decidable.isTrue h =>
      match H n Nat.le.refl with
      | Decidable.isFalse p =>
        Decidable.isFalse (fun hall => p (hall n Nat.le.refl))
      | Decidable.isTrue p =>
        Decidable.isTrue (fun k hk => by
          cases hk with
          | refl => exact p
          | step hk' => exact h k hk')
"#,
    );
    check_err(
        &base,
        r#"
def badDepBall :
    ∀ (n : Nat) (P : (k : Nat) → Nat.le (Nat.succ k) n → Prop) [∀ k h, Decidable (P k h)],
      Decidable (∀ k h, P k h)
  | 0, _, _ => Decidable.isTrue (fun k h => False.elim (Nat.not_succ_le_zero k h))
  | n + 1, P, H =>
    match H (n + 1) Nat.le.refl with
    | Decidable.isFalse p => Decidable.isFalse (fun _ => p (by contradiction))
    | Decidable.isTrue p => Decidable.isTrue (fun _ _ => p)
"#,
    );
}

#[test]
fn simp_proper_subterm_fixed_point_vs_genuine_root_cycle() {
    let base = engine();
    // Positive: a rule whose RHS re-exposes the same subterm head under a wrapper
    // settles via proper-subterm fixed-point freeze instead of aborting as a root cycle.
    check_ok(
        &base,
        r#"
opaque f : Nat → Nat
opaque g : Nat → Nat → Nat
axiom g_idem (a b : Nat) : g (f a) b = g (f a) b
axiom f_g (a b : Nat) : g (f a) b = g a b

theorem proper_subterm_settles (a b : Nat) : g (f (f a)) b = g a b := by
  simp only [f_g]
"#,
    );
    // Negative control: a genuine root cycle (`x = y`, `y = x`) must still be refused.
    check_err(
        &base,
        r#"
theorem genuine_root_cycle (x y : Nat) (h1 : x = y) (h2 : y = x) : x = 0 := by
  simp only [h1, h2]
"#,
    );
}

#[test]
fn simp_placeholder_rule_abstraction_and_lifted_let_rec_equations() {
    let base = with_nat_order();
    check_ok(
        &base,
        r#"
theorem Ne.symm {α : Sort u} {a b : α} (h : a ≠ b) : b ≠ a := fun h' => h (h' ▸ rfl)

theorem succ_ne_self_local (n : Nat) : Nat.succ n ≠ n := fun h => by cases h

theorem simp_abstracts_placeholder_mvar (n : Nat) : (n = Nat.succ n) ↔ False := by
  simp [(succ_ne_self_local _).symm]
  exact ⟨fun h => h, fun h => h⟩

def countdownTR (n : Nat) : Nat :=
  let rec loop : Nat → Nat
    | 0 => 0
    | i + 1 => loop i
  loop n

theorem countdownTR_unfold (n : Nat) : countdownTR n = countdownTR.loop n := by
  rw [countdownTR]
"#,
    );
    check_err(
        &base,
        r#"
theorem Ne.symm {α : Sort u} {a b : α} (h : a ≠ b) : b ≠ a := fun h' => h (h' ▸ rfl)

theorem succ_ne_self_local (n : Nat) : Nat.succ n ≠ n := fun h => by cases h

theorem simp_placeholder_rejects_false (n : Nat) : (n = n) ↔ False := by
  simp [(succ_ne_self_local _).symm]
  exact ⟨fun h => h, fun h => h⟩
"#,
    );
    check_err(
        &base,
        r#"
def countdownTR (n : Nat) : Nat :=
  let rec loop : Nat → Nat
    | 0 => 0
    | i + 1 => loop i
  loop n

theorem countdownTR_bad_unfold (n : Nat) : countdownTR n = countdownTR.loop 0 := by
  rw [countdownTR]
"#,
    );
}

#[test]
fn apply_secondary_mvars_and_nested_postponed_tactics() {
    let base = engine();
    check_ok(
        &base,
        r#"
theorem pair_intro_lemma {a b : Nat} (h1 : a = b) (h2 : b = b) : a = b := h1

theorem apply_exposes_other_mvars (x y : Nat) (h : x = y) : x = y := by
  apply pair_intro_lemma _ (Eq.refl _)
  exact h

def withProof {k : Nat} (p : (m : Nat) → m = k → Prop) (h : p k rfl) : Prop := p k rfl

theorem nested_postponed_tactic_defers_open_lctx (k : Nat) (q : (m : Nat) → m = k → Prop)
    (hq : q k rfl) : withProof (p := fun m hm => q m (by exact hm)) hq := by
  exact hq
"#,
    );
    check_err(
        &base,
        r#"
theorem pair_intro_lemma {a b : Nat} (h1 : a = b) (h2 : b = b) : a = b := h1

theorem apply_unclosed_other_mvar (x y : Nat) : x = y := by
  apply pair_intro_lemma _ (Eq.refl _)
"#,
    );
}

#[test]
fn omega_direct_nat_order_fast_path_accepts_valid_and_rejects_invalid() {
    let base = with_nat_order();
    check_ok(
        &base,
        r#"
theorem omega_nat_refl (a : Nat) : Nat.le a a := by omega
theorem omega_nat_zero_le (a : Nat) : Nat.le 0 a := by omega
theorem omega_nat_succ_pos (a : Nat) : Nat.lt 0 (a + 1) := by omega
theorem omega_nat_lt_succ_self (a : Nat) : Nat.lt a (a + 1) := by omega
theorem omega_nat_le_add_two (a : Nat) : Nat.le a (a + 2) := by omega
theorem omega_nat_lt_succ_of_lt (a b : Nat) (h : Nat.lt a b) : Nat.lt a (b + 1) := by omega
theorem omega_nat_le_of_lt (a b : Nat) (h : Nat.lt a b) : Nat.le a b := by omega
theorem omega_nat_le_of_lt_succ (a b : Nat) (h : Nat.lt a (b + 1)) : Nat.le a b := by omega
"#,
    );
    // Negative controls: invalid inequalities must never pass `omega`.
    check_err(
        &base,
        r#"
theorem omega_nat_bad_gt (a : Nat) : Nat.le (a + 1) a := by omega
"#,
    );
    check_err(
        &base,
        r#"
theorem omega_nat_bad_lt_of_le (a b : Nat) (h : Nat.le a b) : Nat.lt a b := by omega
"#,
    );
    check_err(
        &base,
        r#"
theorem omega_nat_bad_lt_of_lt_succ (a b : Nat) (h : Nat.lt a (b + 1)) : Nat.lt a b := by omega
"#,
    );
}

#[test]
fn simp_post_order_binder_descent_and_dependent_cast_under_binder() {
    let base = engine();
    // Exercises dependent `Kind::Cast` proof transport inside `simp_occurrence_equality`
    // beneath a binder (`∀ h : Tag a, p (unwrap a h) (unwrap_eq a h)`), matching the
    // `Option.isSome_pfilter_iff_get` pattern where `simp` rewrites `unwrap a h` to `a`
    // while casting the dependent proof argument `unwrap_eq a h` along `Eq.rec`.
    check_ok(
        &base,
        r#"
axiom funext {α : Sort u} {β : α → Sort v} {f g : (x : α) → β x} : (∀ x, f x = g x) → f = g

theorem forall_congr {α : Sort u} {p q : α → Prop} (h : ∀ a, p a = q a) : (∀ a, p a) = (∀ a, q a) :=
  propext ⟨fun hp a => h a ▸ hp a, fun hq a => h a ▸ hq a⟩

axiom Tag : Nat → Prop
axiom unwrap : (a : Nat) → Tag a → Nat
axiom unwrap_eq (a : Nat) (h : Tag a) : unwrap a h = a

theorem simp_dependent_cast_under_forall (a : Nat) (p : (x : Nat) → x = a → Prop) :
    (∀ h : Tag a, p (unwrap a h) (unwrap_eq a h)) ↔ (∀ _ : Tag a, p a rfl) := by
  simp only [unwrap_eq]
  exact ⟨fun h => h, fun h => h⟩
"#,
    );
    // Negative control: rewriting to an unrelated value must still be rejected.
    check_err(
        &base,
        r#"
axiom funext {α : Sort u} {β : α → Sort v} {f g : (x : α) → β x} : (∀ x, f x = g x) → f = g

theorem forall_congr {α : Sort u} {p q : α → Prop} (h : ∀ a, p a = q a) : (∀ a, p a) = (∀ a, q a) :=
  propext ⟨fun hp a => h a ▸ hp a, fun hq a => h a ▸ hq a⟩

axiom Tag : Nat → Prop
axiom unwrap : (a : Nat) → Tag a → Nat
axiom unwrap_eq (a : Nat) (h : Tag a) : unwrap a h = a

theorem simp_dependent_cast_rejects_wrong_rhs (a : Nat) (p : (x : Nat) → x = a → Prop) :
    (∀ h : Tag a, p (unwrap a h) (unwrap_eq a h)) ↔ (∀ _ : Tag a, False) := by
  simp only [unwrap_eq]
  exact ⟨fun h => h, fun h => h⟩
"#,
    );
}
