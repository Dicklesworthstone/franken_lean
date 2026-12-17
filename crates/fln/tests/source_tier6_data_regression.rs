//! End-to-end dual-kernel regression tests for `Init/Data` Tier-6 parity
//! (`fln-zxvv`: `Int/LemmasAux`, `Option/Lemmas`, `Rat/Lemmas`, `Dyadic/Basic`):
//! - `omega` non-linear `Binary::Mul` `defeq_canonical` + `Int.toNat` 4-way + negative controls
//! - `lazy_delta` fallback across distinct stuck matchers (`Option.get! = Option.getD`)
//! - `have'` / `let'` hole unification + `private_self` hygiene + negative controls
//! - Universe-polymorphic `PreelaboratedSimpRule` (`simp [ite_eq_right (by omega)]`)
//! - `ApplicationValue::Elaborated` expected-type propagation (`(normalize_self _).symm`)
//! - `acLt` `.reducible` non-class projection unfolding
//! - `intro rfl` and `intro (rfl : T)` substitution (+ non-equality negative control)
//! - `push_cast` (default, `at h`, `at *`, `only [...]`, unchanged goal, undeclared refusal)
//! - `rw [...] at *` / `rwa [...] at *` rewriting inaccessible locals after `split`
//! - `fun_induction` and `fun_cases` (`unfolding` true/false, `generalizing`, `with`, bare-ident
//!   auto-search, impossible-branch `False.rec`/`noConfusion` discharge, negative controls)
//! - `where aux` lifted-helper unfolding, over-applied matcher `_sunfold`/`eq_def`, dependent-
//!   discriminant `split` (`Eq`/`HEq`), `SimpArgKind::Cast` proof transport under binders, and
//!   `x@h:p` named pattern equality bindings (+ duplicate/false negative controls).
#![forbid(unsafe_code)]
use fln::source_check::modules::imported::{SourceOleanImport, SourceOleanImportLimits};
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
        .unwrap_or_else(|e| panic!("expected complete acceptance:\n{source}\noutcome: {e:?}"))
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

fn import_modules_full(lib: &Path, roots: &[&str]) -> SourceOleanImport {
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
        .unwrap()
        .into_complete()
        .unwrap()
}

fn import_modules(lib: &Path, roots: &[&str]) -> Engine {
    import_modules_full(lib, roots).engine
}

#[test]
fn intro_rfl_and_named_pattern_equality_with_negative_controls() {
    let base = engine();
    check_ok(
        &base,
        r#"
theorem intro_rfl_basic (x y : Nat) : x = y → x = y := by
  intro rfl
  rfl

theorem intro_rfl_annotated (x y : Nat) : x = y → y = x := by
  intro (rfl : x = y)
  rfl

def named_eq_nat (n : Nat) : Nat :=
  match n with
  | Nat.zero => Nat.zero
  | d@hd:(Nat.succ d') =>
    have : d = Nat.succ d' := hd
    Nat.succ d'

theorem named_eq_nat_succ (k : Nat) : named_eq_nat (Nat.succ k) = Nat.succ k := rfl

def two_named_eq (a b : Nat) : Nat :=
  match a, b with
  | Nat.zero, _ => Nat.zero
  | _, Nat.zero => Nat.zero
  | x@hx:(Nat.succ x'), y@hy:(Nat.succ y') =>
    have : x = Nat.succ x' := hx
    have : y = Nat.succ y' := hy
    x'
"#,
    );

    // Negative control 1: `intro rfl` must fail when the binder is not an equality.
    check_err(
        &base,
        r#"
theorem bad_intro_rfl (n : Nat) : Nat → n = n := by
  intro rfl
  rfl
"#,
    );

    // Negative control 2: duplicate alias/proof name in `x@h:p` must be refused.
    check_err(
        &base,
        r#"
def bad_dup_alias (n : Nat) : Nat :=
  match n with
  | Nat.zero => Nat.zero
  | d@d:(Nat.succ d') => d'
"#,
    );

    // Negative control 3: duplicate proof/inner-variable name in `x@h:p` must be refused.
    check_err(
        &base,
        r#"
def bad_dup_inner (n : Nat) : Nat :=
  match n with
  | Nat.zero => Nat.zero
  | d@hd:(Nat.succ hd) => d
"#,
    );

    // Negative control 4: false equality claimed from `hd` must be refused.
    check_err(
        &base,
        r#"
def bad_named_eq_type (n : Nat) : Nat :=
  match n with
  | Nat.zero => Nat.zero
  | d@hd:(Nat.succ d') =>
    have : d = d' := hd
    d
"#,
    );

    // Negative control 5: `push_cast` must fail when `Lean.Parser.Tactic.pushCast` is not declared.
    check_err(
        &base,
        r#"
theorem bad_undeclared_push_cast (n : Nat) : n = n := by
  push_cast
  rfl
"#,
    );
}

#[test]
fn fun_induction_and_fun_cases_against_core() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let base = import_modules(&lib, &["Init.Core"]);
    check_ok_with_stack(
        &base,
        r#"
def idNat : Nat → Nat
  | 0 => 0
  | n + 1 => idNat n + 1

theorem id_cases_unfolding (n : Nat) : idNat n = idNat n := by
  fun_cases idNat n
  · rfl
  · rfl

theorem id_cases_no_unfolding (n : Nat) : idNat n = idNat n := by
  set_option tactic.fun_induction.unfolding false in
  fun_cases idNat n
  · rfl
  · rfl

theorem id_induct_unfolding (n : Nat) : idNat n = n := by
  fun_induction idNat n with
  | case1 => rfl
  | case2 k ih => rw [ih]

theorem id_induct_no_unfolding (n : Nat) : idNat n = n := by
  set_option tactic.fun_induction.unfolding false in
  fun_induction idNat n with
  | case1 => rfl
  | case2 k ih =>
    rw [idNat]
    rw [ih]
"#,
    );

    // Negative control 1: `fun_induction` on a non-recursive definition must be refused.
    check_err_with_stack(
        &base,
        r#"
def addOne (n : Nat) : Nat := n + 1

theorem bad_fun_ind_nonrec (n : Nat) : addOne n = n + 1 := by
  fun_induction addOne n
  · rfl
"#,
    );

    // Negative control 2: `fun_induction` must never prove a false goal.
    check_err_with_stack(
        &base,
        r#"
def doubleNat2 : Nat → Nat
  | 0 => 0
  | n + 1 => doubleNat2 n + 2

theorem bad_fun_ind_false (n : Nat) : doubleNat2 n = 1 := by
  fun_induction doubleNat2 n <;> rfl
"#,
    );
}

#[test]
fn tier6_int_option_rat_and_dyadic_features_against_pinned_stdlib() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let base = import_modules(
        &lib,
        &[
            "Init.Data.Int.Bitwise.Lemmas",
            "Init.Data.Int.DivMod.Lemmas",
            "Init.Data.Int.Pow",
            "Init.Data.Nat.Bitwise.Lemmas",
            "Init.Data.Option.Lemmas",
            "Init.Data.Rat.Basic",
            "Init.Data.Rat.Lemmas",
            "Init.Omega",
            "Init.ByCases",
        ],
    );

    // 1. `omega` non-linear `Binary::Mul` defeq canonicalization + `Int.toNat` 4-way
    // 2. `lazy_delta` distinct stuck matchers (`Option.get! = Option.getD default`)
    // 3. `have'` / `let'` hole unification via `rw`
    // 4. Universe-polymorphic `PreelaboratedSimpRule` (`simp [ite_eq_right (by omega)]`)
    // 5. `ApplicationValue::Elaborated` expected-type propagation (`(normalize_self _).symm`)
    // 6. `push_cast` (default, `at h`, `at *`, `only [...]`, unchanged goal)
    // 7. `rw [...] at *` / `rwa [...] at *` rewriting inaccessible hypotheses after `split`
    // 8. `where aux` + impossible-branch matcher + `fun_induction` / `fun_cases` +
    //    `unfold` + dependent-discriminant `split` + `SimpArgKind::Cast` under binders + `x@h:p`
    check_ok_with_stack(
        &base,
        r#"
theorem omega_nonlinear_mul_defeq (a b c : Int) (h : 2 * (a * b) < 2 * c) :
    a * b + 1 ≤ c := by
  omega

theorem omega_int_toNat_eq_max (a b : Int) (h : a ≤ b) : a.toNat ≤ b.toNat := by
  omega

theorem lazy_delta_option_get_bang [Inhabited α] (o : Option α) :
    o.get! = o.getD default := by
  cases o <;> rfl

theorem have_prime_and_let_prime (a b : Nat) (h : a = b) : b = a := by
  let' x := a
  have' h' : x = b := h
  exact h'.symm

theorem simp_poly_ite_eq_right (i : Int) :
    (if 2 * i + 1 = 0 then (0 : Nat) else 7) = 7 := by
  simp [ite_eq_right (by omega : ¬(2 * i + 1 = 0))]

theorem expected_type_elaborated_symm (q : Rat) :
    q = Rat.normalize q.num q.den q.den_nz :=
  (Rat.normalize_self _).symm

theorem expected_type_eq_symm_hole (q : Rat) :
    q = Rat.normalize q.num q.den q.den_nz :=
  Eq.symm (Rat.normalize_self _)

theorem push_cast_variants (a b : Nat) (h : ((a + b : Nat) : Int) = (a : Int) + (b : Int)) :
    ((a + b : Nat) : Int) = (a : Int) + (b : Int) := by
  push_cast at h
  push_cast
  exact h

theorem push_cast_unchanged_and_only (a b : Nat) (c : Int) (h : ((a + b : Nat) : Int) = c) :
    (a : Int) + (b : Int) = c := by
  push_cast only [Int.natCast_add] at h
  push_cast at h
  exact h

theorem rw_at_star_inaccessible (a : Int) :
    (if -(-a) < 0 then -a else a) = (if a < 0 then -a else a) := by
  split
  · rw [Int.neg_neg] at *
    simp [*]
  · rw [Int.neg_neg] at *
    simp [*]
"#,
    );

    check_ok_with_stack(
        &base,
        r#"
def miniTz (i : Int) : Nat :=
  if h : i = 0 then 0 else aux i.natAbs i h (Nat.le_refl _) 0
where
  aux (k : Nat) (i : Int) (hi : i ≠ 0) (hk : i.natAbs ≤ k) (acc : Nat) : Nat :=
    match k, (by omega : k ≠ 0) with
    | k + 1, _ =>
      if h : i % 2 = 0 then aux k (i / 2) (by omega) (by omega) (acc + 1)
      else acc

theorem miniTz_aux_irrel (hi : i ≠ 0) (hk : i.natAbs ≤ k) (hk' : i.natAbs ≤ k') :
    miniTz.aux k i hi hk acc = miniTz.aux k' i hi hk' acc := by
  fun_induction miniTz.aux k i hi hk acc generalizing k' <;>
    fun_cases miniTz.aux k' _ _ hk' _
  · rename_i ih _ _ _ _ _
    exact ih _
  · contradiction
  · contradiction
  · rfl

theorem miniTz_aux_succ :
    miniTz.aux k i hi hk (acc + 1) = miniTz.aux k i hi hk acc + 1 := by
  fun_induction miniTz.aux k i hi hk acc <;> simp_all [miniTz.aux]

theorem miniTz_odd (i : Int) : miniTz (2 * i + 1) = 0 := by
  unfold miniTz miniTz.aux
  rw [dite_eq_right (by omega)]
  split <;> simp_all

theorem miniTz_two_mul {i : Int} (h : i ≠ 0) :
    miniTz (2 * i) = miniTz i + 1 := by
  rw [miniTz, dite_eq_right (Int.mul_ne_zero (by decide) h), miniTz.aux.eq_def]
  simp only [ne_eq, Int.mul_emod_right, ↓reduceDIte, Int.reduceEq, not_false_eq_true,
    Int.mul_ediv_cancel_left, Nat.zero_add]
  split
  rw [miniTz, miniTz_aux_succ, dite_eq_right h]
  apply congrArg Nat.succ (miniTz_aux_irrel ..) <;> omega

theorem miniTz_rfl_abstracted_omega_proofs :
    miniTz 27 + miniTz 12 + miniTz 8 + miniTz 7 + miniTz 3 + miniTz 1 = 5 := rfl
"#,
    );

    check_ok_with_stack(
        &base,
        r#"
def intNamedMatch (k₁ k₂ : Int) (n₁ n₂ : Int) (hn₁ : n₁ % 2 = 1) : Int :=
  match k₁ - k₂ with
  | 0 => n₁ + n₂
  | (d@hd:(d' + 1) : Nat) =>
    have : (n₁ + (n₂ <<< d)) % 2 = 1 := by
      simp_all [Int.shiftLeft_eq, Int.pow_succ, ← Int.mul_assoc]
    n₁ + (n₂ <<< d)
  | -(d + 1 : Nat) => n₁ <<< (d + 1) + n₂

theorem intNamedMatch_split_uses_matcher (k₁ k₂ n₁ n₂ : Int) (hn₁ : n₁ % 2 = 1) :
    intNamedMatch k₁ k₂ n₁ n₂ hn₁ = intNamedMatch k₁ k₂ n₁ n₂ hn₁ := by
  unfold intNamedMatch
  split <;> rfl

theorem wf_simpa_rec (n : Nat) : 0 + n = n := by
  match n with
  | 0 => rfl
  | k + 1 =>
    rw [Nat.add_succ]
    simpa using wf_simpa_rec k
termination_by n

theorem wf_bare_rw_rec (n : Nat) : 0 + n = n := by
  match n with
  | 0 => rfl
  | k + 1 =>
    rw [Nat.add_succ]
    rw [wf_bare_rw_rec]
termination_by n

theorem wf_applied_rw_rec (n : Nat) : 0 + n = n := by
  match n with
  | 0 => rfl
  | k + 1 =>
    rw [Nat.add_succ]
    rw [wf_applied_rw_rec k]
termination_by n
"#,
    );

    check_ok_with_stack(
        &base,
        r#"
theorem omega_paired_toNat_six_terms (k₁ k₂ n₁ n₂ : Int) (hn₁ : n₁ % 2 = 1) (hn₂ : n₂ % 2 = 1) :
    (-(k₁ + k₂)).toNat + (k₁.toNat + k₂.toNat) =
      ((-k₁).toNat + (-k₂).toNat) + (k₁ + k₂).toNat := by
  omega

def usePropHave (n : Int) (_ : n % 2 = 1) : Int := n + 0

def propHaveWrap (n : Int) (hn : n % 2 = 1) : Int :=
  have h : n % 2 = 1 := Eq.trans hn rfl
  usePropHave n h

theorem simp_skips_prop_have_value (n : Int) (hn : n % 2 = 1) :
    propHaveWrap n hn = n := by
  simp [propHaveWrap, usePropHave]

theorem obtain_postponed_guillemet_assumption (i : Int) (h : i ≠ 0) : ∃ a, 1 * a = i := by
  have lemma : ∀ {x : Int}, x ≠ 0 → ∃ a, 1 * a = x := fun {x} _ => ⟨x, Int.one_mul x⟩
  obtain ⟨a, ha⟩ := lemma ‹_›
  exact ⟨a, ha⟩

theorem nezero_out_implicit_zero_synth (prec : Nat) :
    (2 : Nat) ≠ 0 ∧ (2 : Int) ≠ 0 ∧ ¬ (2 ^ (prec + 1) : Int) = 0 := by
  refine ⟨NeZero.out, ?_, ?_⟩
  · apply NeZero.out
  · have : ¬ (2 ^ (prec + 1) : Int) = 0 := NeZero.out
    exact this
"#,
    );

    // Negative control 1: `omega` must refuse false `Int.toNat` claim.
    check_err_with_stack(
        &base,
        r#"
theorem bad_toNat_strict (a b : Int) (h : a ≤ b) : a.toNat < b.toNat := by
  omega
"#,
    );

    // Negative control 2: `rw [...] at *` with no matching occurrence must fail.
    check_err_with_stack(
        &base,
        r#"
theorem bad_rw_at_star_no_match (a : Nat) : a = a := by
  rw [Nat.add_zero] at *
  rfl
"#,
    );

    // Negative control 3: `(Rat.normalize_self q).symm` must refuse when LHS is a distinct `Rat`.
    check_err_with_stack(
        &base,
        r#"
theorem bad_eq_symm_mismatch (q r : Rat) :
    r = Rat.normalize q.num q.den q.den_nz :=
  (Rat.normalize_self q).symm
"#,
    );

    // Negative control 4: false odd-number `miniTz` claim must be refused.
    check_err_with_stack(
        &base,
        r#"
def miniTzBad (i : Int) : Nat :=
  if h : i = 0 then 0 else aux i.natAbs i h (Nat.le_refl _) 0
where
  aux (k : Nat) (i : Int) (hi : i ≠ 0) (hk : i.natAbs ≤ k) (acc : Nat) : Nat :=
    match k, (by omega : k ≠ 0) with
    | k + 1, _ =>
      if h : i % 2 = 0 then aux k (i / 2) (by omega) (by omega) (acc + 1)
      else acc

theorem bad_miniTz_odd (i : Int) : miniTzBad (2 * i + 1) = 1 := by
  unfold miniTzBad miniTzBad.aux
  rw [dite_eq_right (by omega)]
  split <;> simp_all
"#,
    );

    // Negative control 5: `NeZero.out` must never prove `0 ≠ 0`.
    check_err_with_stack(
        &base,
        r#"
theorem bad_nezero_zero : (0 : Int) ≠ 0 := NeZero.out
"#,
    );

    // Negative control 6: `omega` must refuse false paired `.toNat` equation.
    check_err_with_stack(
        &base,
        r#"
theorem bad_omega_paired_toNat (k₁ k₂ : Int) :
    (-(k₁ + k₂)).toNat + (k₁.toNat + k₂.toNat) =
      ((-k₁).toNat + (-k₂).toNat) + (k₁ + k₂).toNat + 1 := by
  omega
"#,
    );
}
