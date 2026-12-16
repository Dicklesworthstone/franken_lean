//! End-to-end offline regression tests for `Init/Data` Tier-3 parity mechanisms (`fln-x9wc`):
//! - `Eq.rec` transport (`▸`) equation theorem generation (`eq_1` / `rw` / `simp`) while keeping
//!   unrecorded `match h with | rfl => ...` safely refused
//! - lifted `let rec` structural equations (`_sunfold` companion + `admitted_local_structural_equations`)
//!   and `smart_unfolding` soundness check on non-recursor-headed bodies
//! - `change ... at h` and `change ... at *` location targeting (with trial rollback on non-matches)
//! - inline `@[local simp]` section scoping and `@[norm_cast]` attribute acceptance
//! - bounded nested `by` proof scripts inside `simp [...]` arguments
//! - `simp` binder/congruence fallback (`is_simp_template_nonmatch` + binder congruence descent)
//! - `rw` automatic reducible reflexivity under congruence heads (`dsimp_reduce_reducible`)
//! - reverse dependent `rw [← ...]` casts, `defer_delta_record_eta`, and `by_cases` `pos`/`neg` tags.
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

fn with_tier3_base() -> Engine {
    check_ok(
        &engine(),
        r#"
abbrev Unit : Type := PUnit
abbrev Unit.unit : Unit := PUnit.unit

inductive Box : Nat → Type where
  | mk : (n : Nat) → Box n

theorem dif_pos {α : Sort u} {c : Prop} [h : Decidable c] (hc : c) {t : c → α} {e : ¬ c → α} :
    dite c t e = t hc := by
  cases h with
  | isTrue _ => rfl
  | isFalse hnc => exact False.elim (hnc hc)

theorem dif_neg {α : Sort u} {c : Prop} [h : Decidable c] (hnc : ¬ c) {t : c → α} {e : ¬ c → α} :
    dite c t e = e hnc := by
  cases h with
  | isTrue hc => exact False.elim (hnc hc)
  | isFalse _ => rfl

theorem Eq.symm {α : Sort u} {a b : α} (h : a = b) : b = a :=
  h ▸ rfl
"#,
    )
}

#[test]
fn eq_rec_transport_equation_theorems_and_match_rfl_refusal() {
    let base = with_tier3_base();
    check_ok(
        &base,
        r#"
def transport {a b : Nat} (h : a = b) (p : Box a) : Box b := h ▸ p

theorem transport_rw {a b : Nat} (h : a = b) (p : Box a) : transport h p = h ▸ p := by
  rw [transport]

theorem transport_eq_1 {a b : Nat} (h : a = b) (p : Box a) : transport h p = h ▸ p :=
  transport.eq_1 h p

theorem transport_simp {a : Nat} (p : Box a) : transport (rfl : a = a) p = p := by
  simp [transport]

def splitTransport {m n : Nat} (p : Prop) [Decidable p]
    (h1 : m = n) (h2 : m = n) (b : Box m) : Box n :=
  if _hp : p then h1 ▸ b else h2 ▸ b

theorem splitTransport_pos {m n : Nat} (p : Prop) [Decidable p] (hp : p)
    (h1 : m = n) (h2 : m = n) (b : Box m) :
    splitTransport p h1 h2 b = h1 ▸ b := by
  rw [splitTransport, dif_pos hp]
"#,
    );

    // Negative control: `match h with | rfl => p` must NOT silently produce an
    // unsplit `eq_1`; Lean 4 splits it to `∀ {a} p, matchRfl rfl p = p`.
    check_err(
        &base,
        r#"
def matchRfl {a b : Nat} (h : a = b) (p : Box a) : Box b :=
  match h with
  | rfl => p

theorem bad_unsplit {a b : Nat} (h : a = b) (p : Box a) : matchRfl h p = h ▸ p :=
  matchRfl.eq_1 h p
"#,
    );
}

#[test]
fn let_rec_structural_equations_and_smart_unfolding_soundness() {
    let base = with_tier3_base();
    check_ok(
        &base,
        r#"
def countDown (n : Nat) : Nat :=
  go n 0
where
  go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => go k (acc + 1)

theorem countDown_zero : countDown 0 = 0 := by
  rw [countDown, countDown.go]

theorem countDown_go_succ (k acc : Nat) :
    countDown.go (k + 1) acc = countDown.go k (acc + 1) := by
  simp [countDown.go]

def branchGo (p : Prop) [Decidable p] (n : Nat) : Nat :=
  go n
where
  go (k : Nat) : Nat :=
    dite p (fun _ =>
      match k with
      | 0 => 0
      | m + 1 => go m) (fun _ => k)

theorem branchGo_go_false (p : Prop) [Decidable p] (hnp : ¬ p) (k : Nat) :
    branchGo.go p k = k := by
  rw [branchGo.go, dif_neg hnp]
"#,
    );

    // Negative control: `smart_unfolding` must not emit an unproved definitional
    // unfolding when a local structurally recursive helper is headed by `dite`
    // and its recursive major is a variable `k`.
    check_err(
        &base,
        r#"
def branchGo (p : Prop) [Decidable p] (n : Nat) : Nat :=
  go n
where
  go (k : Nat) : Nat :=
    dite p (fun _ =>
      match k with
      | 0 => 0
      | m + 1 => go m) (fun _ => k)

theorem bad_branchGo (p : Prop) [Decidable p] (k : Nat) : branchGo.go p k = k := rfl
"#,
    );
}

#[test]
fn change_at_hypothesis_and_wildcard_locations() {
    let base = with_tier3_base();
    check_ok(
        &base,
        r#"
theorem change_at_hyp (a b : Nat) (h : a + 0 = b) : a = b := by
  change a = b at h
  exact h

theorem change_at_star_with_unrelated_hyps (x a b : Nat) (h : a + 0 = b) : a + 0 = b := by
  change a = b at *
  exact h

theorem change_at_hyp_and_target (a b : Nat) (h : a + 0 = b) : a + 0 = b := by
  change a = b at h ⊢
  exact h
"#,
    );

    // Negative control: `change` at a hypothesis must reject non-defeq types.
    check_err(
        &base,
        r#"
theorem bad_change_hyp (a b : Nat) (h : a = b) : a = b := by
  change b = a at h
  exact h
"#,
    );

    // Negative control: `change ... at *` must fail if no location matches.
    check_err(
        &base,
        r#"
theorem bad_change_star (a b : Nat) (h : a = b) : a = b := by
  change 0 = 1 at *
  exact h
"#,
    );
}

#[test]
fn inline_local_simp_scoping_and_norm_cast_attribute() {
    let base = with_tier3_base();
    check_ok(
        &base,
        r#"
@[coe] def myTag (n : Nat) : Nat := n

@[norm_cast]
theorem myTag_eq (n : Nat) : myTag n = n := rfl

section
@[local simp]
theorem myTag_local (n : Nat) : myTag n = n := rfl

theorem inside_section (n : Nat) : myTag n = n := by
  simp
end

theorem outside_section_explicit (n : Nat) : myTag n = n := by
  simp [myTag_local]
"#,
    );

    // Negative control: `@[local simp]` must not leak outside its `section`.
    check_err(
        &base,
        r#"
def myTag (n : Nat) : Nat := n

section
@[local simp]
theorem myTag_local (n : Nat) : myTag n = n := rfl
end

theorem leaked_outside (n : Nat) : myTag n = n := by
  simp
"#,
    );
}

#[test]
fn simp_by_tactic_arg_and_binder_descent() {
    let base = with_tier3_base();
    check_ok(
        &base,
        r#"
def wrapF (n : Nat) : Nat := n + 0

theorem wrapF_eq (n : Nat) : wrapF n = n := rfl

theorem simp_with_by_arg (f : Nat → Nat) (a b : Nat) (h : a = b) : f a = f b := by
  simp [(by exact h : a = b)]

theorem simp_under_forall (P : Nat → Prop) (h : ∀ n, P n) : ∀ n, P (wrapF n) := by
  simp only [wrapF_eq]
  exact h
"#,
    );

    // Negative control: an unprovable `by` term inside `simp [...]` must fail.
    check_err(
        &base,
        r#"
theorem bad_simp_by_arg (a b : Nat) : a = b := by
  simp [(by rfl : a = b)]
"#,
    );
}

#[test]
fn rw_automatic_reducible_rfl_reverse_cast_and_record_eta_delta() {
    let base = with_tier3_base();
    check_ok(
        &base,
        r#"
structure Pair where
  fst : Nat
  snd : Nat

def mkDiag (n : Nat) : Pair := ⟨n, n⟩

def pairFst : Pair → Nat
  | ⟨a, _⟩ => a

theorem pairFst_mkDiag (n : Nat) : pairFst (mkDiag n) = n := by
  rw [mkDiag]
  rfl

def predNat (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => k

theorem rw_auto_reducible_rfl (f : Nat → Nat) (n m : Nat) (h : m = n + 1) :
    f (predNat m) = f n := by
  rw [h, predNat]

def depVal (Q : Nat → Prop) (n : Nat) (_ : Q n) : Nat := n

theorem reverse_dependent_simp (Q : Nat → Prop) (f : Nat → Nat)
    {a b : Nat} (h : a = b) (hq : Q b) :
    f (depVal Q b hq) = f (depVal Q a (h ▸ hq)) := by
  simp [← h]
"#,
    );

    // Negative control: `rw` automatic reducible reflexivity must never prove false equalities.
    check_err(
        &base,
        r#"
def predNat (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => k

theorem bad_rw_rfl (f : Nat → Nat) (n m : Nat) (h : m = n + 1) :
    f (predNat m) = f m := by
  rw [h, predNat]
"#,
    );
}

#[test]
fn simp_scoped_level_mvar_matching_and_rule_precedence() {
    let base = with_tier3_base();
    check_ok(
        &base,
        r#"
def wrapU {α : Type u} (a : α) : α := a

@[simp]
theorem wrapU_eq {α : Type u} (a : α) : wrapU a = a := rfl

def useWithProof {α : Type u} (a : α) (f : (x : α) → wrapU x = x → α) : α :=
  f a (by simp)

-- Positive control (`Option.pbind_join` shape): `simp` inside a binder whose
-- outer universe level is an open level metavariable assigns `?u_rule := ?u_outer`.
theorem open_level_mvar_simp {α : Type _} (a : α) :
    useWithProof a (fun x _ => x) = a := rfl

-- Positive control (`LawfulMonad.mk'.seq_assoc` shape): explicit theorems run
-- ahead of global `@[simp]` defaults (even under nested `∀` binders when a
-- global `@[simp]` requires an unavailable typeclass), while global `@[simp]`
-- defaults still run ahead of recursive definition equation theorems.
class ExtraLaw (f : Nat → Nat) : Prop where
  law : ∀ n, f (f n) = f n

@[simp]
theorem extra_law_simp (f : Nat → Nat) [ExtraLaw f] (n : Nat) : f (f n) = f n :=
  ExtraLaw.law n

@[simp]
theorem eq_self_local {α : Sort u} (a : α) : (a = a) ↔ True :=
  Iff.intro (fun _ => True.intro) (fun _ => rfl)

@[simp]
theorem and_self_local (p : Prop) : (p ∧ p) ↔ p :=
  Iff.intro (fun h => h.1) (fun h => And.intro h h)

@[simp]
theorem implies_true_local (α : Sort u) : (α → True) ↔ True :=
  Iff.intro (fun _ => True.intro) (fun _ _ => True.intro)

theorem explicit_beats_default_under_binders (f : Nat → Nat)
    (h : ∀ x, f x = x) : ∀ a b : Nat, f (f a) = a ∧ f (f b) = b := by
  simp [h]

def stepDown : Nat → Nat
  | 0 => 0
  | k + 1 => stepDown k

@[simp]
theorem stepDown_eq_zero (n : Nat) : stepDown n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

theorem defaults_beat_recursive_eqns (n : Nat) :
    stepDown (n + 1) = 0 := by
  simp [stepDown]
"#,
    );

    // Negative control (`Fin.Lemmas` `eq_iff_iff` shape): a Prop-specialized
    // `@[simp]` rule must NOT collapse an open outer `Sort ?u` metavariable to `Prop`.
    check_ok(
        &base,
        r#"
@[simp]
theorem eq_iff_prop (a b : Prop) : (a = b) ↔ (a ↔ b) :=
  Iff.intro (fun h => h ▸ Iff.intro (fun x => x) (fun x => x)) propext

theorem sort_mvar_not_collapsed {motive : Nat → Sort _} (a b : Nat)
    (h : motive a = motive b) : motive a = motive b := by
  simp [h]
"#,
    );
}
