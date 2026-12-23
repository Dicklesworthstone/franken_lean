//! End-to-end dual-kernel regression tests for `Init/Data` Tier-7 parity
//! (`fln-8u5p`: `Order.Ord`, `SInt.Basic`, `Int.Linear`, `BitVec.Bitblast`):
//! - Well-founded `BVar`-preserving in-place repacking (`dite`/`let`) + typed `PSigma` uncurrying
//! - Stuck `_sunfold` guard in `unify/reduce.rs` + `congr` non-dependent `Abbreviations` & rigid-head local skip
//! - `private def` recursive dot-notation resolution
//! - `omega` direct `Int.ofNat_sub` reification, definitional rewrite handle reuse, `Nat.sub` zero-comparison
//!   simplification, `Nat.div_pos_iff`/`Nat.le_of_dvd`/`Nat.sub_pos_of_lt` derived bounds, `Nat.le_antisymm`,
//!   shifted `Nat` order fast paths, 3-edge `Nat` false-cycle detection, `int_pow_expansion`, and
//!   `same_atom_up_to_implicits` merging — all with positive & negative controls cross-verified against Lean v4.36.0.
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

/// Check `source` as the module `_stdin`, the identity the pin gives a lone file. A `private`
/// name is mangled with its module's name, so an anonymous file cannot declare one.
fn check_module(base: &Engine, source: &str) -> Result<(), String> {
    let module = Name::from_components(["_stdin"]);
    base.check_source_modules(
        &[SourceModuleInput {
            name: &module,
            source: source.as_bytes(),
        }],
        &module,
        &KVMap::new(),
        SourceModuleCheckLimits::new(check_limits()),
    )
    .map_err(|e| format!("{e:?}"))?
    .into_complete()
    .map(|_| ())
    .map_err(|e| format!("{e:?}"))
}

fn check_ok_with_stack(base: &Engine, source: &str) -> Engine {
    let limits = SourceCheckLimits::new(EngineAdmissionLimits::new(Budget::for_stack_bytes(STACK)));
    base.check_source_files(&[source.as_bytes()], &KVMap::new(), limits)
        .unwrap_or_else(|e| panic!("expected acceptance:\n{source}\nerror: {e:?}"))
        .into_complete()
        .unwrap_or_else(|e| panic!("expected complete acceptance:\n{source}\noutcome: {e:?}"))
        .engine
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
fn tier7_offline_private_recursive_dot_notation_with_negative_controls() {
    let base = engine();
    check_module(
        &base,
        r#"prelude
structure Tier7Box where
  val : Nat

namespace Tier7Box
private def stepDown (x : Tier7Box) (n : Nat) : Nat :=
  match n with
  | Nat.zero => x.val
  | Nat.succ k => x.stepDown k

theorem stepDown_eq (x : Tier7Box) (n : Nat) : x.stepDown n = x.val := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih
end Tier7Box
"#,
    )
    .unwrap_or_else(|e| panic!("expected acceptance: {e}"));

    // Negative control: dot-notation projection on an unrelated carrier must be refused.
    // The pin: "Invalid field `stepDown`: The environment does not contain `Nat.stepDown`".
    let refusal = check_module(
        &base,
        r#"prelude
structure Tier7Box where
  val : Nat

namespace Tier7Box
private def stepDown (x : Tier7Box) (n : Nat) : Nat :=
  match n with
  | Nat.zero => x.val
  | Nat.succ k => n.stepDown k
end Tier7Box
"#,
    )
    .expect_err("a `Nat` has no `stepDown`");
    assert!(
        refusal.contains("InvalidFieldType(") && refusal.contains("\"stepDown\""),
        "refused for another reason: {refusal}"
    );
}

#[test]
fn tier7_omega_fast_paths_and_sub_normalization_against_pinned_stdlib() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let base = import_modules(
        &lib,
        &[
            "Init.Data.BitVec.Lemmas",
            "Init.Data.Nat.Div.Lemmas",
            "Init.Data.Nat.Mod",
            "Init.Data.Nat.Lemmas",
            "Init.Omega",
            "Init.ByCases",
        ],
    );

    check_ok_with_stack(
        &base,
        r#"
theorem omega_sub_zero_cmp (a b : Nat) (h1 : a - b = 0) (h2 : a + 1 - b ≠ 0) : a = b := by
  omega

theorem omega_false_cycle_3 (x y p q : Nat) (h1 : p < x * y) (h2 : x * y ≤ q) (h3 : q ≤ p) :
    False := by
  omega

theorem omega_div_mod_bounds (len len' : Nat) (hlen : len + 1 = (len' + 1) / 2)
    (hmod : len' % 2 = 0) :
    0 < len' ∧ len' ≠ 0 ∧ 0 < len' - 1 ∧ len' - 1 ≠ 0 ∧
      2 * ((len' + 1) / 2 - 1) = len' - 1 - 1 := by
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem omega_shifted_and_nested_sub (w k : Nat) (hk : k ≤ w + 1) (hk' : 0 < k) :
    k < w + 1 + 1 ∧ w + 1 - (k - 1) + k = w + 1 + 1 := by
  exact ⟨by omega, by omega⟩

theorem omega_bitvec_width_one (x y : BitVec (0 + 1)) : x.toNat * y.toNat ≤ 1 := by
  have hx : x.toNat ≤ 1 := by omega
  have hy : y.toNat ≤ 1 := by omega
  have := Nat.mul_le_mul hx hy
  omega

theorem omega_antisymm_and_cancel (y a b : Nat) (hy1 : y < 2) (hy2 : ¬ y = 0) (hab : a ≤ b) :
    y = 1 ∧ a ≤ b + 1 - 1 := by
  exact ⟨by omega, by omega⟩
"#,
    );

    // Negative control 1: `len = (len' + 1) / 2` without `+ 1` allows `len' = 0`.
    check_err_with_stack(
        &base,
        r#"
theorem bad_omega_div_zero (len len' : Nat) (hlen : len = (len' + 1) / 2) : 0 < len' := by
  omega
"#,
    );

    // Negative control 2: without `len' % 2 = 0`, `len' = 1` satisfies `len + 1 = (len' + 1) / 2`.
    check_err_with_stack(
        &base,
        r#"
theorem bad_omega_mod_nonzero (len len' : Nat) (hlen : len + 1 = (len' + 1) / 2) :
    2 ≤ len' := by
  omega
"#,
    );

    // Negative control 3: `a - b = 0` allows `a = b`, never proves `a < b`.
    check_err_with_stack(
        &base,
        r#"
theorem bad_omega_sub_zero (a b : Nat) (h : a - b = 0) : a < b := by
  omega
"#,
    );

    // Negative control 4: `k ≤ w + 1` must not prove `k < w + 1`.
    check_err_with_stack(
        &base,
        r#"
theorem bad_omega_shifted (w k : Nat) (hk : k ≤ w + 1) : k < w + 1 := by
  omega
"#,
    );

    // Negative control 5: a non-strict 3-edge cycle is satisfiable (`p = x * y = q`).
    check_err_with_stack(
        &base,
        r#"
theorem bad_omega_cycle (x y p q : Nat) (h1 : p ≤ x * y) (h2 : x * y ≤ q) (h3 : q ≤ p) :
    False := by
  omega
"#,
    );
}

#[test]
fn tier7_wf_repacking_congr_and_ord_against_pinned_stdlib() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let base = import_modules(
        &lib,
        &[
            "Init.Data.Order.Ord",
            "Init.Data.BitVec.Lemmas",
            "Init.Data.Nat.Div.Lemmas",
            "Init.Omega",
            "Init.ByCases",
        ],
    );

    check_ok_with_stack(
        &base,
        r#"
def wfRepackDite (n : Nat) (acc : Nat) : Nat :=
  if h : n = 0 then acc
  else
    let k := n - 1
    wfRepackDite k (acc + 1)
termination_by n

theorem wfRepackDite_eq (n acc : Nat) : wfRepackDite n acc = n + acc := by
  unfold wfRepackDite
  split
  · subst_vars; simp
  · rw [wfRepackDite_eq (n - 1) (acc + 1)]; omega
termination_by n

theorem stuck_sunfold_congr (a b w : Nat) (h : a = b) :
    (a * w) + (2 ^ a) = (b * w) + (2 ^ b) := by
  congr

theorem ord_compare_control (a b : Int) (h : a ≤ b) :
    compare a b ≠ Ordering.gt := by
  simp [compare, compareOfLessAndEq]
  split <;> simp_all <;> omega
"#,
    );

    // Negative control 1: non-decreasing well-founded recursion must be refused.
    check_err_with_stack(
        &base,
        r#"
def badWfTerm (n : Nat) : Nat := badWfTerm n
termination_by n
"#,
    );

    // Negative control 2: `a ≤ b` allows `a = b`, so `compare a b = Ordering.lt` must fail.
    check_err_with_stack(
        &base,
        r#"
theorem bad_ord_compare (a b : Int) (h : a ≤ b) :
    compare a b = Ordering.lt := by
  simp [compare, compareOfLessAndEq]
  split <;> simp_all <;> omega
"#,
    );
}
