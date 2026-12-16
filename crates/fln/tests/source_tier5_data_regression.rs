//! End-to-end dual-kernel regression tests for `Init/Data` Tier-5 parity
//! (`fln-nkd5`: `Nat/Coprime`, `Int/Bitwise/Lemmas`, `Int/Order`, `Int/DivMod/Lemmas`):
//! - `@[reducible]` head preservation in match motives
//! - `scoped`/`local grind_pattern` with constraints and scope isolation
//! - `simp_all` defaulting `contextual: true` (+ `-contextual` negative control)
//! - `nofun`, bare `simpa` on `this` (+ negative control)
//! - `unfold` preserving `let` bindings for subsequent `dsimp only` (`Lean.Meta.unfold`)
//! - `simp_proper_subterm_fixed_point` landing on `e1` (+ genuine root cycle negative control)
//! - cross-call ground `SynthInstanceCache` respecting direct & prerequisite local shadowing
//! - `ite_congr` multi-step condition simplification, unchanged-condition `Decidable` reuse,
//!   and undecidable-target negative control
//! - negated coerced `Nat` successor patterns, `Int` literal `0` preservation, non-ident `Int`
//!   discriminants in plain modules AND `module` + `public section` (`tmod_two_eq`)
//! - multi-step `Nat` offset pattern folding (`| .ofNat 1 | .ofNat (k + 2)`) + `guard_hyp :ₛ`
//!   negative controls verifying `cases n` and user-variable `match n with | k + 1` do NOT fold
//! - `simp` `maxDischargeDepth = 2` (+ depth-3 negative control), `calc` first-hole annotation,
//!   `mod_cast` / `rw_mod_cast`, `omega` `¬(P → Q)` / `natAbs` / `HSub`, and imported matcher
//!   equation theorems (`Int.emod.eq_1`, `Int.fmod.eq_1`).
//! - Waves 19–27: symmetric `smartUnfolding`, stuck-matcher rigid-head postponement,
//!   `simp_all` incremental `PostRuleIndex` + `by_fvar` + `Prop`-head keying + cleared-local
//!   `Unit` eta + structure eta + proof-irrelevance safety, canonical `Decidable` fast-path
//!   (+ erased/local-override negative controls), direct `Int` `omega` proof constructors
//!   (+ off-by-one/consistent/too-tight negative controls), and full `add_one_tdiv_of_pos`
//!   under the default 1M heartbeat ceiling.
#![forbid(unsafe_code)]
use fln::source_check::modules::SourceModuleCheckLimits;
use fln::source_check::modules::imported::{SourceOleanImport, SourceOleanImportLimits};
use fln::{
    Budget, Engine, EngineAdmissionLimits, KVMap, Name, OleanCheckLimits, OleanDecodeLimits,
    OleanModuleInput, SourceCheckLimits, SourceModuleInput, olean_module_imports,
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
fn reducible_head_preserved_in_match_motive_and_nofun() {
    let base = engine();
    check_ok(
        &base,
        r#"
@[reducible] def MyCoprime (m n : Nat) : Prop := m = n

theorem coprime_match (m n : Nat) (h : MyCoprime m n) : MyCoprime m n := by
  match m, n, h with
  | 0, 0, h => exact h
  | Nat.succ a, Nat.succ b, h => exact h
  | 0, Nat.succ _, h => cases h
  | Nat.succ _, 0, h => cases h

def empty_by_nofun : False → Nat := by
  nofun
"#,
    );
}

#[test]
fn scoped_and_local_grind_pattern_respect_constraints_and_scope() {
    let base = engine();
    check_ok(
        &base,
        r#"
namespace GPScope
def tag (n : Nat) : Nat := n
theorem tag_self (n : Nat) (_h : n = n) : tag n = n := rfl
scoped grind_pattern tag_self => tag n where
  guard n = n
local grind_pattern tag_self => tag n where
  guard n = n
end GPScope
"#,
    );

    // Negative control: unbound theorem parameter in scoped grind_pattern must be refused.
    check_err(
        &base,
        r#"
namespace GPScopeBad
def tag (n : Nat) : Nat := n
theorem tag_extra (n m : Nat) (_h : n = m) : tag n = n := rfl
scoped grind_pattern tag_extra => tag n where
  guard n = m
end GPScopeBad
"#,
    );
}

#[test]
fn simp_all_contextual_default_bare_simpa_and_unfold_preserves_let() {
    let base = engine();
    check_ok(
        &base,
        r#"
@[simp] theorem my_true_and (a : Prop) : (True ∧ a) ↔ a :=
  ⟨fun h => h.2, fun h => ⟨True.intro, h⟩⟩

@[simp] theorem my_iff_self (a : Prop) : (a ↔ a) ↔ True :=
  ⟨fun _ => True.intro, fun _ => ⟨fun h => h, fun h => h⟩⟩

theorem simp_all_contextual_ok (p q : Prop) : (p → (p ∧ q)) ↔ (p → q) := by
  simp_all

theorem bare_simpa_this_ok (p : Prop) (hp : p) : p := by
  have : p := hp
  simpa

def myLet (n : Nat) : Nat :=
  let a := n + 1
  a + a

theorem unfold_preserves_let_ok (n : Nat) : myLet n = (n + 1) + (n + 1) := by
  unfold myLet
  dsimp only
"#,
    );

    // Negative control 1: `simp_all -contextual` disables contextual simplification.
    check_err(
        &base,
        r#"
@[simp] theorem my_true_and (a : Prop) : (True ∧ a) ↔ a :=
  ⟨fun h => h.2, fun h => ⟨True.intro, h⟩⟩

@[simp] theorem my_iff_self (a : Prop) : (a ↔ a) ↔ True :=
  ⟨fun _ => True.intro, fun _ => ⟨fun h => h, fun h => h⟩⟩

theorem simp_all_no_contextual_bad (p q : Prop) : (p → (p ∧ q)) ↔ (p → q) := by
  simp_all -contextual
"#,
    );

    // Negative control 2: bare `simpa` fails when neither `this` nor a matching assumption exists.
    check_err(
        &base,
        r#"
theorem bare_simpa_no_this_bad (p q : Prop) (hq : q) : p := by
  simpa
"#,
    );
}

#[test]
fn simp_proper_subterm_fixed_point_and_root_cycle_negative_control() {
    let base = engine();
    check_ok(
        &base,
        r#"
axiom f : Nat → Nat
axiom g : Nat → Nat
axiom fg : ∀ x, f (g x) = f x
axiom gf : ∀ x, g (f x) = g x

theorem subterm_converges (x : Nat) : f (g (f x)) = f x := by
  simp only [fg, gf]
"#,
    );

    // Negative control: genuine root 2-cycle must still be refused as a simplification cycle.
    check_err(
        &base,
        r#"
axiom P : Prop
axiom Q : Prop
axiom pq : P ↔ Q
axiom qp : Q ↔ P

theorem root_cycle_bad : P := by
  simp only [pq, qp]
"#,
    );
}

#[test]
fn synth_instance_cache_respects_direct_and_prerequisite_local_shadowing() {
    let base = engine();
    check_ok(
        &base,
        r#"
class MyBase (α : Type) where
  val : Nat

class MyWrap (α : Type) where
  out : Nat

instance : MyBase Nat where
  val := 1

instance [MyBase α] : MyWrap α where
  out := MyBase.val α

-- Repeated global synthesis exercises the cross-call cache.
theorem global_repeated :
    MyWrap.out Nat = 1 ∧ MyWrap.out Nat = 1 ∧ MyWrap.out Nat = 1 := by
  refine ⟨rfl, rfl, rfl⟩

-- Local shadowing of a prerequisite class (`MyBase Nat`) inside a declaration
-- must NEVER receive the stale cached global answer for `MyWrap Nat`.
theorem local_let_shadows_prereq :
    let : MyBase Nat := ⟨2⟩
    MyWrap.out Nat = 2 := by
  intro _
  rfl

theorem local_param_shadows_prereq [inst : MyBase Nat] (h : inst.val = 9) :
    MyWrap.out Nat = 9 := by
  exact h

-- Direct local shadowing of `MyWrap Nat` also overrides the cached global instance.
theorem local_direct_shadows :
    let : MyWrap Nat := ⟨7⟩
    MyWrap.out Nat = 7 := by
  intro _
  rfl
"#,
    );

    // Negative control: asserting the stale global value under a shadowing local prerequisite must fail.
    check_err(
        &base,
        r#"
class MyBase (α : Type) where
  val : Nat

class MyWrap (α : Type) where
  out : Nat

instance : MyBase Nat where
  val := 1

instance [MyBase α] : MyWrap α where
  out := MyBase.val α

theorem bad_stale_cache_after_global :
    MyWrap.out Nat = 1 ∧ (let : MyBase Nat := ⟨2⟩; MyWrap.out Nat = 1) := by
  constructor
  · rfl
  · intro _
    rfl
"#,
    );
}

#[test]
fn pinned_tier5_int_patterns_offsets_equations_and_module_public_section() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let imported = import_modules_full(
        &lib,
        &["Init.Data.Int.DivMod.Lemmas", "Init.Omega", "Init.Guard"],
    );
    let base = imported.engine.clone();

    // Positive controls:
    // 1. Negated coerced Nat successor pattern `-(n + 1 : Nat)`
    // 2. Non-ident `Int` discriminant `x.tmod 2` in plain module
    // 3. Multi-step `Nat` offset pattern folding (`| .ofNat 1 | .ofNat (k + 2)`)
    // 4. `cases n` and user-variable `match n, h with | k + 1, h` retain `k + 1 + 1 = 5` (no fold)
    // 5. Imported matcher equation theorems (`Int.emod.eq_1`, `Int.fmod.eq_1`)
    check_ok_with_stack(
        &base,
        r#"
open Int

theorem neg_succ_cast_pattern : ∀ a : Int, a = a
  | (n : Nat) => rfl
  | -(n + 1 : Nat) => rfl

theorem tmod_two_plain (x : Int) (h₁ : -2 < x.tmod 2) (h₂ : x.tmod 2 < 2) :
    x.tmod 2 = -1 ∨ x.tmod 2 = 0 ∨ x.tmod 2 = 1 := by
  match x.tmod 2, h₁, h₂ with
  | -1, _, _ => simp
  | 0, _, _ => simp
  | 1, _, _ => simp

theorem multi_step_offset_fold (b : Int) (h : 0 < b) : 0 < b := by
  match b, h with
  | .ofNat 1, h => omega
  | .ofNat (k + 2), h =>
    have : (Int.ofNat (k + 2)) = (k : Int) + 2 := by
      simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.cast_ofNat_Int]
    omega

theorem cases_preserves_unfolded_shape (n : Nat) (h : n + 1 = 5) : n + 1 = 5 := by
  cases n with
  | zero => exact h
  | succ k =>
    guard_hyp h :ₛ k + 1 + 1 = 5
    exact h

theorem user_match_preserves_unfolded_shape (n : Nat) (h : n + 1 = 5) : n + 1 = 5 := by
  match n with
  | 0 => exact h
  | k + 1 =>
    guard_hyp h :ₛ k + 1 + 1 = 5
    exact h

theorem imported_eq_thms (m n : Nat) (hm : m ≠ 0) :
    Int.emod (Int.ofNat m) (Int.ofNat n) = Int.ofNat (m % (Int.ofNat n).natAbs) ∧
    Int.fmod 0 (Int.ofNat n) = 0 ∧
    Int.fmod (Int.ofNat m) (Int.ofNat n) = Int.ofNat (m % n) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Int.emod.eq_1]
  · rw [Int.fmod.eq_1]
  · exact Int.fmod.eq_2 m n hm
"#,
    );

    // Positive control: `module` + `public section` with non-ident `Int` discriminant (`tmod_two_eq`).
    let public_module = Name::from_components(["Tier5PublicTmod"]);
    let public_source = r#"module
prelude
public import Init.Data.Int.DivMod.Lemmas
public section
theorem tmod_two_public (x : Int) (h₁ : -2 < x.tmod 2) (h₂ : x.tmod 2 < 2) :
    x.tmod 2 = -1 ∨ x.tmod 2 = 0 ∨ x.tmod 2 = 1 := by
  match x.tmod 2, h₁, h₂ with
  | -1, _, _ => simp
  | 0, _, _ => simp
  | 1, _, _ => simp
end
"#;
    let public_files = [SourceModuleInput {
        name: &public_module,
        source: public_source.as_bytes(),
    }];
    let public_limits = SourceModuleCheckLimits::new(SourceCheckLimits::new(
        EngineAdmissionLimits::new(Budget::for_stack_bytes(STACK)),
    ));
    let public_checked = imported
        .check_source_modules(
            &public_files,
            &public_module,
            &KVMap::new(),
            public_limits,
            None,
        )
        .unwrap_or_else(|e| panic!("expected acceptance:\n{public_source}\nerror: {e:?}"))
        .into_complete()
        .unwrap();
    assert!(
        public_checked
            .checked
            .engine
            .environment()
            .contains(&Name::from_components(["tmod_two_public"]))
    );

    // Negative control 1: `cases n` must NOT fold `k + 1 + 1` into `k + 2` syntactically.
    check_err_with_stack(
        &base,
        r#"
theorem bad_cases_folded (n : Nat) (h : n + 1 = 5) : n + 1 = 5 := by
  cases n with
  | zero => exact h
  | succ k =>
    guard_hyp h :ₛ k + 2 = 5
    exact h
"#,
    );

    // Negative control 2: user-variable `match n, h with | k + 1, h` must NOT fold `k + 1 + 1`.
    check_err_with_stack(
        &base,
        r#"
theorem bad_user_match_folded (n : Nat) (h : n + 1 = 5) : n + 1 = 5 := by
  match n with
  | 0 => exact h
  | k + 1 =>
    guard_hyp h :ₛ k + 2 = 5
    exact h
"#,
    );
}

#[test]
fn pinned_tier5_simp_discharge_ite_congr_calc_mod_cast_and_omega() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let base = import_modules(
        &lib,
        &[
            "Init.Data.Int.DivMod.Lemmas",
            "Init.Data.Int.Order",
            "Init.Omega",
        ],
    );

    // Positive controls:
    // 1. `simp` `maxDischargeDepth = 2` (`Int.mul_ediv_cancel_left` -> `Int.ne_of_gt` -> `0 < b`)
    // 2. `ite_congr` multi-step condition simplification + branch rewrite with unchanged condition
    // 3. `calc` first-hole annotation in `Int`
    // 4. `mod_cast` & `rw_mod_cast`
    // 5. `omega` `¬(P → Q)` antecedent origin + `natAbs` + `HSub`
    // 6. `have` `noImplicitLambda` across `split` + root-noop stripping
    check_ok_with_stack(
        &base,
        r#"
open Int

theorem simp_discharge_depth2_ok (a b : Int) (h : 0 < b) : (b * a) / b = a := by
  simp [*, Int.ne_of_gt]

theorem ite_congr_multi_step_ok (a b : Int) (h : ¬ b ∣ a + 1) :
    (if (0 < a + 1 ∧ b ∣ a + 1) ∨ (a < 0 ∧ b ∣ a) then (1 : Int) else 0) =
    (if a < 0 ∧ b ∣ a then 1 else 0) := by
  simp only [h, and_false, false_or]

theorem ite_congr_branch_only_ok (a : Int) (p : Prop) [Decidable p] :
    (if p then a + 0 else a) = a := by
  simp only [Int.add_zero]
  split <;> rfl

theorem calc_first_hole_int_ok (m : Int) : (m - 1) / 2 = (m - 1) / 2 := by
  calc (m - 1) / 2
    _ = (m - 1) / 2 := rfl

theorem mod_cast_ok (a b : Nat) (h : a ≤ b) : (a : Int) ≤ (b : Int) := by
  exact mod_cast h

theorem omega_neg_imp_ok (a b : Int) (h : ¬ (0 ≤ a → 0 ≤ b)) : 0 ≤ a ∧ b < 0 := by
  omega

theorem have_split_ge_iff_le_ok (a b : Int) :
    (if a ≥ b then a else b) ≥ b := by
  have : ∀ x y : Int, (x ≥ y) ↔ (y ≤ x) := fun _ _ => ge_iff_le
  split <;> omega
"#,
    );

    // Negative control 1: `simp` default `maxDischargeDepth = 2` must NOT discharge depth-3 chains.
    check_err_with_stack(
        &base,
        r#"
axiom P3 : Prop
axiom Q3 : Prop
axiom R3 : Prop
axiom S3 : Prop
axiom hp3 : P3
axiom pq3 : P3 → Q3
axiom qr3 : Q3 → R3
axiom rs3 : R3 → S3

theorem bad_discharge_depth3 : S3 := by
  simp only [hp3, pq3, qr3, rs3]
"#,
    );

    // Negative control 2: `ite_congr` must NOT rewrite condition when the new condition is undecidable.
    check_err_with_stack(
        &base,
        r#"
axiom PU : Prop
axiom QU : Prop
axiom decPU : Decidable PU
axiom hpqu : PU = QU

theorem bad_ite_undecidable : @ite Nat PU decPU 1 2 = 0 := by
  simp only [hpqu]
"#,
    );

    // Negative control 3: `omega` must reject a false `¬(P → Q)` conclusion.
    check_err_with_stack(
        &base,
        r#"
theorem bad_omega_neg_imp (a b : Int) (h : ¬ (0 ≤ a → 0 ≤ b)) : 0 < a := by
  omega
"#,
    );
}

#[test]
fn pinned_tier5_wave19_27_unify_simp_decidable_omega_and_tdiv() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let base = import_modules(&lib, &["Init.Data.Int.DivMod.Lemmas", "Init.Omega"]);

    // Positive controls (verified against live Lean v4.36.0):
    // 1. Symmetric `smartUnfolding` (`le_add_of_neg_le_sub_right`)
    // 2. Stuck-matcher rigid-head postponement (`sign_mul_natAbs`)
    // 3. `simp_all` `by_fvar` + `Prop`-head keying + proof-irrelevance + structure/Unit eta
    //    (including cleared `True` local hypothesis under `dsimp` rule classification)
    // 4. Canonical `Decidable` fast-path + local shadowing override
    // 5. Direct `Int` `omega` proof constructors (`Ne`, `¬(< / ≤)`, negated hyp flips,
    //    shifted bounds, pinned equality `a = -1`, 2-hypothesis `False` contradiction)
    // 6. Full untouched `add_one_tdiv_of_pos` proof under the default 1M heartbeat ceiling.
    check_ok_with_stack(
        &base,
        r#"
open Int

theorem w19_sym_smart_unfold (a b c : Int) (h : -a ≤ c - b) : b ≤ c + a := by
  exact Int.le_add_of_neg_le_sub_right h

theorem w20_sign_mul_natAbs : ∀ a : Int, a.sign * a.natAbs = a
  | 0 => rfl
  | (_ + 1 : Nat) => Int.one_mul _
  | -[_+1] => (Int.neg_eq_neg_one_mul _).symm

theorem w25_simp_all_fvar_and_prop (a b : Int) (hb : 0 < b) (ha : a = -1) :
    (0 < b) ∧ (a + 1 = 0) := by
  simp_all

theorem w25_simp_all_proof_irrel (p : Prop) (h1 h2 : p) (f : p → Nat) (_heq : h1 = h2) :
    f h1 = f h2 := by
  simp_all

theorem w25_simp_all_struct_eta (s t : Prod Nat Nat) (h : s = t) :
    (s.1, s.2) = t := by
  simp_all

theorem w25_simp_all_unit_eta (u : Unit) (f : Unit → Nat) (_h : u = Unit.unit) :
    f Unit.unit = f u := by
  simp_all

theorem w24_canonical_decidable_ok (a b : Int) (h : ¬ b ∣ a + 1) :
    (if (0 < b) ∧ (b ∣ a + 1) then (1 : Int) else 0) = 0 := by
  simp [h]

theorem w24_local_decidable_override (a : Int) [inst : Decidable (0 < a)] :
    @ite Nat (0 < a) inst 1 2 = @ite Nat (0 < a) (Int.decLt 0 a) 1 2 := by
  congr

theorem w27_omega_ne_of_gt (b : Int) (h : 0 < b) : b ≠ 0 := by
  omega

theorem w27_omega_not_le_and_not_lt (a b : Int) (h1 : b < a) :
    ¬ (a ≤ b) ∧ ¬ (a < b) := by
  constructor <;> omega

theorem w27_omega_neg_hyp_flip (a b : Int) (h1 : ¬ (b ≤ a)) (h2 : ¬ (b < a)) :
    a < b ∧ a ≤ b := by
  constructor <;> omega

theorem w27_omega_shifted_bound (a : Int) (h : 0 ≤ a) :
    0 < a + 1 ∧ 1 ≤ a + 1 := by
  constructor <;> omega

theorem w27_omega_pinned_eq (a : Int) (h1 : ¬ (0 ≤ a)) (h2 : 0 ≤ a + 1) :
    a = -1 := by
  omega

theorem w27_omega_two_hyp_contradiction (a : Int) (h1 : 0 ≤ a) (h2 : a + 1 ≤ 0) :
    False := by
  omega

theorem w27_add_one_tdiv_shape {a b : Int} (h : 0 < b) :
    (a + 1).tdiv b = a.tdiv b + if (0 < a + 1 ∧ b ∣ a + 1) ∨ (a < 0 ∧ b ∣ a) then 1 else 0 := by
  match b, h with
  | .ofNat 1, h => simp; omega
  | .ofNat (b + 2), h =>
    simp only [ofNat_eq_natCast]
    rw [tdiv_eq_ediv, add_ediv (by omega), tdiv_eq_ediv]
    simp only [Int.natCast_add, cast_ofNat_Int]
    have : 1 / (b + 2 : Int) = 0 := by rw [one_ediv]; omega
    rw [this]
    have one_mod : 1 % (b + 2 : Int) = 1 := emod_eq_of_lt (by omega) (by omega)
    rw [one_mod]
    have : ↑(b + 2 : Int).natAbs = (b + 2 : Int) := by omega
    rw [this]
    have : (b + 2 : Int).sign = 1 := sign_eq_one_of_pos (by omega)
    rw [this]
    have : (b + 2) ≤ a % (b + 2 : Int) + 1 ↔ (b + 2 : Int) ∣ a + 1 := le_emod_self_add_one_iff (by omega)
    simp only [this]
    simp only [Int.add_zero]
    split <;> rename_i h
    · simp only [h, or_true, ↓reduceIte, and_true]
      omega
    · simp only [h, or_false, and_false]
      by_cases h₂ : 0 ≤ a
      · simp only [Int.add_zero, h₂, true_or, ↓reduceIte, false_or]
        have : 0 ≤ a + 1 := by omega
        have : 0 < a + 1 := by omega
        have : ¬ a < 0 := by omega
        simp [*]
      · simp only [Int.add_zero, h₂, false_or]
        split
        · have : a = -1 := by omega
          simp_all
        · have : a < 0 := by omega
          simp only [true_and, this]
          split <;> simp
"#,
    );

    // Negative control 1: pinned `Int` equality off-by-one (`a = -2` is also consistent).
    check_err_with_stack(
        &base,
        r#"
theorem bad_pinned_eq (a : Int) (h1 : ¬ (0 ≤ a)) (h2 : 0 ≤ a + 2) : a = -1 := by
  omega
"#,
    );

    // Negative control 2: consistent 2-hypothesis `Int` bounds must not prove `False`.
    check_err_with_stack(
        &base,
        r#"
theorem bad_two_hyp_false (a : Int) (h1 : 0 ≤ a) (h2 : a + 1 ≤ 1) : False := by
  omega
"#,
    );

    // Negative control 3: shifted bound too tight (`a = 0` gives `1 < 1`, false).
    check_err_with_stack(
        &base,
        r#"
theorem bad_shifted_bound (a : Int) (h : 0 ≤ a) : 1 < a + 1 := by
  omega
"#,
    );

    // Negative control 4: erasing `Int.decidableDvd` must disable the canonical `Decidable` fast-path.
    check_err_with_stack(
        &base,
        r#"
attribute [-instance] Int.decidableDvd

theorem bad_erased_dvd : (2 : Int) ∣ 4 := by
  decide
"#,
    );

    // Negative control 5: local `[inst : Decidable (0 < a)]` must not be definitionally `rfl`-equal
    // to `Int.decLt 0 a`.
    check_err_with_stack(
        &base,
        r#"
theorem bad_local_decidable_rfl (a : Int) [inst : Decidable (0 < a)] :
    @ite Nat (0 < a) inst 1 2 = @ite Nat (0 < a) (Int.decLt 0 a) 1 2 :=
  rfl
"#,
    );
}
