//! End-to-end dual-kernel regression tests for `Init/Data` Tier-4 parity
//! (`fln-5j5m`: `Nat/Dvd`, `Nat/Log2`, `Int/Pow`, `Int/Lemmas`, `Int/Gcd`):
//! - `kabstract` through `@&` (`borrowed:1`) `MData` in `cases h : e` / `generalize`
//! - non-split equation theorems for explicit recursors + `split` skipping raw `Bool.rec`
//! - `@[norm_cast]` classification (`elim`/`move`/`squash` + `push_cast`), `norm_cast` tactic
//!   (target, `at h`, `at *`), and rejection of non-coercion `@[norm_cast]`
//! - postponed synthetic tactics (`‹_›`) inside `simp [...]` arguments
//! - `head_beta` on pattern fields / `apply` / `intro` + `subst` through `matrix_aliases`
//! - constrained `grind_pattern ... where ...` with interleaved parameters + coverage refusal
//! - foreign-ctor coercion patterns (`Nat.succ _`), `Nat.cast` written-form preservation on
//!   `(m : Nat)` / `Nat.cast m` (while leaving literal `Int.ofNat m` untouched), and `where` deferral
//! - well-founded recursion on `theorem` with `have := self ...` + `decreasing_by`
//! - `omega` on `Int.natAbs` / `Int.toNat`, built-in `Int` simprocs, and `.olean`-imported `norm_cast`.
#![forbid(unsafe_code)]
use fln::source_check::modules::imported::SourceOleanImportLimits;
use fln::{
    Budget, Engine, EngineAdmissionLimits, KVMap, Name, OleanCheckLimits, OleanDecodeLimits,
    OleanModuleInput, SourceCheckLimits, olean_module_imports,
};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

const STACK: usize = 64 * 1024 * 1024;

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

fn check_ok_with_stack(base: &Engine, source: &str) -> Engine {
    let limits = SourceCheckLimits::new(EngineAdmissionLimits::new(Budget::for_stack_bytes(STACK)));
    base.check_source_files(&[source.as_bytes()], &KVMap::new(), limits)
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

fn check_err_with_stack(base: &Engine, source: &str) {
    let limits = SourceCheckLimits::new(EngineAdmissionLimits::new(Budget::for_stack_bytes(STACK)));
    let outcome = base.check_source_files(&[source.as_bytes()], &KVMap::new(), limits);
    assert!(
        outcome.is_err(),
        "expected refusal, but source succeeded:\n{source}"
    );
}

fn pinned_lib() -> Option<PathBuf> {
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .or_else(|| {
            std::env::var_os("HOME").map(|home| {
                PathBuf::from(home).join(".elan/toolchains/leanprover--lean4---v4.36.0/lib/lean")
            })
        })
        .filter(|lib| lib.is_dir());
    assert!(
        lib.is_some() || std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "FLN_REQUIRE_REFERENCE is set but the pinned Reference lib/lean is absent"
    );
    lib
}

fn import_modules(lib: &Path, roots: &[&str]) -> Engine {
    let root_names: Vec<Name> = roots
        .iter()
        .map(|name| Name::from_components(name.split('.')))
        .collect();
    let mut pending = root_names.clone();
    let mut seen = BTreeSet::new();
    let mut names = Vec::new();
    let mut parts = Vec::new();
    while let Some(module) = pending.pop() {
        if !seen.insert(module.clone()) {
            continue;
        }
        let base = module
            .to_display_string()
            .split('.')
            .fold(lib.to_path_buf(), |path, part| path.join(part))
            .with_extension("olean");
        let exported = std::fs::read(&base).expect("pinned exported artifact");
        pending.extend(
            olean_module_imports(&exported, OleanDecodeLimits::new(exported.len()))
                .expect("pinned module imports"),
        );
        parts.push([
            exported,
            std::fs::read(base.with_extension("olean.server")).expect("pinned server artifact"),
            std::fs::read(base.with_extension("olean.private")).expect("pinned private artifact"),
        ]);
        names.push(module);
    }
    let inputs: Vec<_> = names
        .iter()
        .zip(&parts)
        .map(|(name, [exported, server, private])| OleanModuleInput {
            name,
            artifact: exported,
            server_artifact: Some(server),
            private_artifact: Some(private),
        })
        .collect();
    Engine::builder()
        .build_empty()
        .import_olean_modules_for_source(
            &inputs,
            &root_names,
            &KVMap::new(),
            SourceOleanImportLimits::new(OleanCheckLimits::new(
                256 * 1024 * 1024,
                Budget::for_stack_bytes(STACK),
            )),
        )
        .expect("pinned module import")
        .into_complete()
        .expect("pinned module import complete")
        .engine
}

#[test]
fn kabstract_through_borrowed_mdata_generalize_and_cases() {
    let base = engine();
    check_ok(
        &base,
        r#"
def isZero (n : @& Nat) : Bool :=
  match n with
  | 0 => true
  | _ + 1 => false

theorem cases_borrowed_eq (n : Nat) :
    (if isZero n = true then 1 else 2) = (if isZero n = true then 1 else 2) := by
  cases h : isZero n
  · rfl
  · rfl

theorem generalize_borrowed (n : Nat) :
    (match isZero n with | true => 1 | false => 0) =
    (match isZero n with | true => 1 | false => 0) := by
  generalize h : isZero n = b
  cases b <;> rfl
"#,
    );

    // Negative control: mismatched branch must still fail after generalizing across `@&`.
    check_err(
        &base,
        r#"
def isZero (n : @& Nat) : Bool :=
  match n with
  | 0 => true
  | _ + 1 => false

theorem bad_cases_borrowed (n : Nat) : isZero n = true := by
  cases h : isZero n
  · rfl
  · rfl
"#,
    );
}

#[test]
fn non_split_eq_1_and_split_skips_raw_bool_rec() {
    let base = check_ok(
        &engine(),
        r#"
def absurd {a : Prop} {b : Sort u} (h₁ : a) (h₂ : ¬a) : b :=
  False.elim (h₂ h₁)

theorem ne_true_of_eq_false {b : Bool} (h : b = false) : ¬ b = true := by
  cases h
  intro ht
  cases ht
"#,
    );
    check_ok(
        &base,
        r#"
def stepRec : Nat → Nat :=
  Nat.rec 0 (fun n ih => ih + n)

theorem stepRec_unfold (n : Nat) : stepRec n = Nat.rec 0 (fun k ih => ih + k) n := by
  rw [stepRec.eq_1]

theorem split_skips_raw_bool_rec (b : Bool) (n : Nat) :
    Bool.rec (motive := fun _ => Nat) (if n = 0 then 0 else 0) (if n = 0 then 0 else 0) b =
    Bool.rec (motive := fun _ => Nat) 0 0 b := by
  split
  · rfl
  · rfl
"#,
    );

    // Negative control: `split` must NOT treat a raw user-written `Bool.rec`
    // (without compiled-match annotation) as a splittable match.
    check_err(
        &base,
        r#"
theorem bad_split_raw_bool_rec (b : Bool) :
    Bool.rec (motive := fun _ => Nat) 0 0 b = 0 := by
  split
  · rfl
  · rfl
"#,
    );
}

#[test]
fn norm_cast_classification_and_tactic_locations() {
    let base = engine();
    check_ok(
        &base,
        r#"
inductive Boxed where
  | ofNat : Nat → Boxed

@[coe] def toBoxed (n : Nat) : Boxed := Boxed.ofNat n

def boxedAdd : Boxed → Boxed → Boxed
  | Boxed.ofNat a, Boxed.ofNat b => Boxed.ofNat (a + b)

def boxedLe : Boxed → Boxed → Prop
  | Boxed.ofNat a, Boxed.ofNat b => a ≤ b

@[norm_cast]
theorem toBoxed_inj {a b : Nat} : toBoxed a = toBoxed b ↔ a = b := by
  constructor
  · intro h
    cases h
    rfl
  · intro h
    cases h
    rfl

@[norm_cast]
theorem toBoxed_add (a b : Nat) : toBoxed (a + b) = boxedAdd (toBoxed a) (toBoxed b) := rfl

@[norm_cast]
theorem toBoxed_le {a b : Nat} : boxedLe (toBoxed a) (toBoxed b) ↔ a ≤ b :=
  Iff.intro (fun h => h) (fun h => h)

theorem norm_cast_target (a b c : Nat) (h : a + b = c) :
    boxedAdd (toBoxed a) (toBoxed b) = toBoxed c := by
  norm_cast

theorem norm_cast_at_hyp_closes (a b : Nat) (h : boxedLe (toBoxed a) (toBoxed b)) : a ≤ b := by
  norm_cast at h

theorem norm_cast_at_hyp_leaves_goal (a b : Nat) (h : boxedLe (toBoxed a) (toBoxed b)) :
    a ≤ b ∨ False := by
  norm_cast at h
  exact Or.inl h

theorem norm_cast_at_star (a b : Nat) (h : toBoxed a = toBoxed b) :
    toBoxed a = toBoxed b := by
  norm_cast at *

theorem push_cast_simp (a b : Nat) :
    toBoxed (a + b) = boxedAdd (toBoxed a) (toBoxed b) := by
  simp only [push_cast]
"#,
    );

    // Negative control 1: `@[norm_cast]` must reject a theorem whose head is not a coercion.
    check_err(
        &base,
        r#"
def notACoe (n : Nat) : Nat := n

@[norm_cast]
theorem bad_norm_cast (n : Nat) : notACoe n = n := rfl
"#,
    );

    // Negative control 2: `norm_cast` must fail to close a false arithmetic claim.
    check_err(
        &base,
        r#"
inductive Boxed where
  | ofNat : Nat → Boxed

@[coe] def toBoxed (n : Nat) : Boxed := Boxed.ofNat n

@[norm_cast]
theorem toBoxed_inj {a b : Nat} : toBoxed a = toBoxed b ↔ a = b := by
  constructor
  · intro h; cases h; rfl
  · intro h; cases h; rfl

theorem bad_norm_cast_goal (a b : Nat) : toBoxed a = toBoxed b := by
  norm_cast
"#,
    );
}

#[test]
fn simp_postponed_synthetic_tactic_assumption() {
    let base = check_ok(
        &engine(),
        r#"
theorem mt {a b : Prop} (h₁ : a → b) (h₂ : ¬b) : ¬a :=
  fun ha => h₂ (h₁ ha)

theorem eq_false_of_not {p : Prop} (h : ¬ p) : p = False :=
  propext (Iff.intro (fun hp => h hp) False.elim)
"#,
    );

    check_ok(
        &base,
        r#"
theorem simp_with_mt_assumption {p q : Prop} (hpq : p → q) (hnq : ¬q) : p = False := by
  simp only [eq_false_of_not (mt hpq ‹¬q›)]
"#,
    );

    // Negative control: missing assumption for `‹¬q›` inside `simp [...]` must fail.
    check_err(
        &base,
        r#"
theorem bad_simp_missing_assumption {p q : Prop} (hpq : p → q) : p = False := by
  simp only [eq_false_of_not (mt hpq ‹¬q›)]
"#,
    );
}

#[test]
fn head_beta_apply_intro_and_subst_matrix_alias() {
    let base = check_ok(
        &engine(),
        r#"
theorem add_zero_eq (n : Nat) : n + 0 = n := rfl
"#,
    );
    check_ok(
        &base,
        r#"
theorem apply_intro_head_beta {P : Nat → Nat → Prop}
    (elim : ∀ (motive : Nat → Nat → Prop), (∀ i j, motive i j) → ∀ a b, motive a b)
    (h : ∀ i j, P i j) (a b : Nat) : P a b := by
  apply elim (fun x y => P x y)
  intro i j
  exact h i j

theorem subst_through_matrix_alias {a b : Nat} (h : ∃ k, b = a + k) :
    ∃ k, a + k = b := by
  have ⟨k, hk⟩ := h
  subst hk
  exact ⟨k, rfl⟩

theorem let_destructure_rw {a b : Nat} (h : ∃ k, a + (k + 0) = b) :
    ∃ k, a + k = b := by
  let ⟨k, H⟩ := h
  rw [add_zero_eq] at H
  exact ⟨k, H⟩
"#,
    );

    // Negative control: `subst` on a non-equality local must fail cleanly.
    check_err(
        &base,
        r#"
theorem bad_subst_non_eq (n : Nat) : n = n := by
  subst n
  rfl
"#,
    );
}

#[test]
fn constrained_grind_pattern_interleaved_and_coverage_refusal() {
    let base = engine();
    check_ok(
        &base,
        r#"
def pairMix (a b c : Nat) : Nat := a + b + c

theorem pairMix_pos (a b c : Nat) (_h : a < b) : pairMix a b c = a + b + c := rfl

grind_pattern pairMix_pos => pairMix a b c where
  guard a < b
"#,
    );

    // Negative control: pattern failing to cover a bound theorem parameter must be rejected.
    check_err(
        &base,
        r#"
def onlyFirst (a : Nat) : Nat := a

theorem uncaught_param (a b : Nat) (_h : a < b) : onlyFirst a = a := rfl

grind_pattern uncaught_param => onlyFirst a where
  guard a < b
"#,
    );
}

#[test]
fn pinned_wf_theorem_omega_int_patterns_simprocs_and_imported_norm_cast() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let base = import_modules(&lib, &["Init.Omega", "Init.Data.Int.Pow"]);

    // 1. Well-founded recursive theorem with `have := self ...` + `decreasing_by`
    // 2. `omega` on `Int.natAbs` and `Int.toNat`
    // 3. Built-in `Int` simprocs (add/sub/mul/neg/pow/natAbs/toNat)
    // 4. `.olean`-imported `norm_cast` rules on `Int`
    // 5. Foreign-ctor coercion patterns (`Nat.succ _`), `Nat.cast` written-form preservation on
    //    `(m : Nat)` / `Nat.cast m` (while leaving literal `Int.ofNat m` untouched), and `where`.
    check_ok_with_stack(
        &base,
        r#"
theorem wf_self_have (n : Nat) : n = n := by
  cases n with
  | zero => rfl
  | succ k =>
    have ih := wf_self_have k
    exact congrArg Nat.succ ih
termination_by n
decreasing_by
  exact Nat.lt_succ_self k

theorem omega_natAbs_ofNat (n : Nat) : Int.natAbs (Int.ofNat n) = n := by omega
theorem omega_toNat_ofNat (n : Nat) : Int.toNat (Int.ofNat n) = n := by omega
theorem omega_toNat_le_natAbs (i : Int) : Int.toNat i ≤ Int.natAbs i := by omega
theorem omega_natAbs_neg (i : Int) : Int.natAbs (-i) = Int.natAbs i := by omega

theorem int_simprocs_eval :
    ((-3 : Int) + 5 = 2) ∧ ((7 : Int) - 10 = -3) ∧ ((-2 : Int) * 4 = -8) ∧
    (((-2 : Int) ^ 3) = -8) ∧ (Int.natAbs (-7 : Int) = 7) ∧ (Int.toNat (-4 : Int) = 0) := by
  simp

theorem imported_norm_cast_pow (a b : Nat) :
    ((a : Int) ^ b) = ((a ^ b : Nat) : Int) := by
  norm_cast

def foreignCtorOnInt : Int → Nat
  | Nat.succ n => n
  | _ => 0

theorem foreignCtorOnInt_succ (n : Nat) : foreignCtorOnInt (Int.ofNat (Nat.succ n)) = n := rfl

theorem cast_pattern_preserves_nat_cast : ∀ a b : Int, a + b = a + b
  | (m : Nat), (n : Nat) => aux m n
  | Nat.cast m, Int.negSucc n => by
    rw [← cast_self m n]
  | Int.negSucc _, _ => rfl
where
  aux (m n : Nat) : (m : Int) + (n : Int) = (m : Int) + (n : Int) := rfl
  cast_self (m n : Nat) : (m : Int) + Int.negSucc n = (m : Int) + Int.negSucc n := rfl

theorem explicit_ofNat_stays_ofNat : ∀ a : Int, a = a
  | Int.ofNat m => by
    have h : Int.ofNat m = Int.ofNat m := rfl
    exact h
  | Int.negSucc _ => rfl
"#,
    );

    // Negative control 1: WF theorem with failing decreasing obligation must be rejected.
    check_err_with_stack(
        &base,
        r#"
theorem bad_wf_theorem (n : Nat) : n = n := by
  have ih := bad_wf_theorem n
  exact ih
termination_by n
decreasing_by
  exact Nat.lt_succ_self n
"#,
    );

    // Negative control 2: `omega` must reject a false `Int.toNat` / `Int.natAbs` claim.
    check_err_with_stack(
        &base,
        r#"
theorem bad_toNat_eq_natAbs (i : Int) : Int.toNat i = Int.natAbs i := by
  omega
"#,
    );

    // Negative control 3: literally written `Int.ofNat m` must NOT be silently rewritten to
    // `Nat.cast m` in the goal (matching live Lean 4, where `rw` for `Nat.cast` misses `ofNat`).
    check_err_with_stack(
        &base,
        r#"
theorem cast_only_eq (m : Nat) : (m : Int) = Int.ofNat m := rfl

theorem bad_rw_cast_on_literal_ofNat : ∀ a : Int, a = a
  | Int.ofNat m => by
    rw [cast_only_eq m]
  | Int.negSucc _ => rfl
"#,
    );
}
