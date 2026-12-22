//! Nat's compiled logical body is observable on open terms, even when closed
//! arithmetic can use the native literal evaluator. These exact source programs
//! were checked against pinned Reference 4.32.0 (8c9756b): all positive programs
//! accept, while the six negative proofs fail at definitional equality.
#![forbid(unsafe_code)]

use fln::source_check::modules::imported::{SourceOleanImport, SourceOleanImportLimits};
use fln::{
    Budget, ConstantInfo, Engine, EngineAdmissionLimits, KVMap, Name, OleanCheckLimits,
    OleanDecodeLimits, OleanModuleInput, SourceCheckLimits, olean_module_imports,
};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

const ADD_MODEL: &str = "def addModel (a b : Nat) : Nat := Nat.rec (motive := fun _ => Nat) a (fun _ ih => Nat.succ ih) b";

fn limits() -> SourceCheckLimits {
    SourceCheckLimits::new(EngineAdmissionLimits::new(Budget::for_stack_bytes(
        2 * 1024 * 1024,
    )))
}

fn engine() -> Engine {
    Engine::with_source_seed(limits().admission)
        .unwrap()
        .into_complete()
        .expect("source seed must pass both checkers")
}

fn checked(base: &Engine, source: &str) -> Engine {
    base.check_source_files(&[source.as_bytes()], &KVMap::new(), limits())
        .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
        .into_complete()
        .expect("both checkers must complete")
        .engine
}

fn refused_conversion(base: &Engine, source: &str) {
    let before = base.logical_root(&KVMap::new());
    let error = base
        .check_source_files(&[source.as_bytes()], &KVMap::new(), limits())
        .expect_err("the pin refuses this reflexivity proof");
    assert_eq!(
        error.disposition(),
        ("elaboration", false, 1),
        "a conversion refusal is required, not unsupported syntax or resource exhaustion: {source}\n{error:?}",
    );
    assert_eq!(base.logical_root(&KVMap::new()), before);
}

#[test]
fn closed_and_symbolic_addition_equations_follow_the_pin() {
    checked(
        &engine(),
        "theorem closed : Nat.add 17 25 = 42 := rfl\n\
         theorem nestedClosed : Nat.add (Nat.add 2 3) (Nat.add 4 5) = 14 := rfl\n\
         theorem zeroRight (n : Nat) : Nat.add n 0 = n := rfl\n\
         theorem literalSuccessor (n : Nat) : Nat.add n 2 = Nat.succ (Nat.succ n) := rfl\n\
         theorem symbolicSuccessor (a b : Nat) : Nat.add a (Nat.succ b) = Nat.succ (Nat.add a b) := rfl\n\
         theorem nestedOffset (n : Nat) : Nat.add (Nat.add n 2) 3 = Nat.add n 5 := rfl",
    );
}

#[test]
fn invalid_symbolic_offsets_refuse_without_publishing() {
    let base = engine();
    for source in [
        "theorem badOffset (n : Nat) : Nat.add n 2 = 1 := rfl",
        "theorem badOffsetReverse (n : Nat) : 1 = Nat.add n 2 := rfl",
        "theorem badDifference (n : Nat) : Nat.add n 2 = Nat.add n 3 := rfl",
        "theorem badBases (a b : Nat) : Nat.add a 3 = Nat.add b 3 := rfl",
    ] {
        refused_conversion(&base, source);
    }
    checked(&base, "theorem recovery : Nat.add 3 4 = 7 := rfl");
}

#[test]
fn tactic_reflexivity_keeps_nested_arithmetic_for_native_reduction() {
    let base = engine();
    for proof in ["rfl", "by rfl", "by exact rfl"] {
        checked(
            &base,
            &format!(
                "theorem nested : 3 + (7 + 11) = 21 := {proof}\n\
                 theorem larger : Nat.add 3 (Nat.add 70 110) = 183 := {proof}\n\
                 theorem compact : (1000000000000000000000000000000 + 7) + 11 = 1000000000000000000000000000018 := {proof}"
            ),
        );
        refused_conversion(
            &base,
            &format!("theorem wrong : 3 + (7 + 11) = 22 := {proof}"),
        );
    }
    checked(&base, "theorem recovery : 3 + (7 + 11) = 21 := by rfl");
}

#[test]
fn course_of_values_addition_is_not_replaced_by_a_direct_fold() {
    let base = engine();
    // Check the model declaration independently. A Nat.rec parser or motive
    // inference refusal cannot masquerade as the intended compatibility result.
    let model = checked(&base, ADD_MODEL);
    assert!(matches!(
        model
            .environment()
            .find(&Name::from_components(["addModel"])),
        Some(ConstantInfo::Defn(_)),
    ));
    checked(
        &model,
        "theorem modelClosed : addModel 17 25 = Nat.add 17 25 := rfl\n\
         theorem modelZero (n : Nat) : addModel n 0 = n := rfl",
    );
    // The pin's compiled Nat.add uses Nat.brecOn and a product-valued history.
    // With an unknown second argument it is not definitionally equal to this
    // mathematically equivalent direct Nat.rec implementation.
    for source in [
        "theorem badModel (a b : Nat) : addModel a b = Nat.add a b := rfl",
        "theorem badModelReverse (a b : Nat) : Nat.add a b = addModel a b := rfl",
    ] {
        refused_conversion(&model, source);
    }
}

/// fln-b65e's programs, exactly as filed: term-mode `rfl` computes closed
/// arithmetic, through class terms and through a definition's value, and still
/// refuses a false computation. Each was checked at the pinned lean v4.32.0 on
/// 2026-10-06: the three accept, and `2 + 2 = 5 := rfl` is refused while
/// elaborating.
#[test]
fn term_mode_rfl_computes_closed_arithmetic_and_definition_values_as_at_the_pin() {
    let base = engine();
    checked(&base, "theorem direct : Nat.add 2 2 = 4 := rfl");
    checked(&base, "theorem classTerm : 2 + 2 = 4 := rfl");
    checked(
        &base,
        "def f (n : Nat) : Nat := n + 1\ntheorem unfolded : f 3 = 4 := rfl",
    );
    refused_conversion(&base, "theorem wrong : 2 + 2 = 5 := rfl");
}

fn pinned_v436_lib() -> Option<PathBuf> {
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

fn import_pinned_modules(lib: &Path, roots: &[&str]) -> SourceOleanImport {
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
                Budget::for_stack_bytes(64 * 1024 * 1024),
            )),
        )
        .expect("pinned Init.Notation import must succeed")
        .into_complete()
        .expect("pinned Init.Notation import must complete")
}

/// Regression test for `fln-rc1218-bridge-program-gtxv.1` / `.2`:
/// `Nat.mul` compiles via `Nat.brecOn` with a function-valued motive
/// `fun _ => Nat → Nat`, so iota reduction of `Nat.mul n (Nat.succ m)` exposes
/// `App(Proj(PProd, 0, Nat.rec ... m), n)` against the smart-unfolding-folded
/// `Nat.mul n m`. `faces_recursive_result` must recognize recursive projections
/// applied to trailing arguments while still refusing false equations such as
/// `n * Nat.succ m = n * m := rfl` at elaboration (matching pinned Lean v4.36.0).
#[test]
fn brecon_function_motive_recursive_result_matches_nat_mul_succ_and_refuses_false() {
    let base = engine();
    // Offline standalone reproducer of a function-motive structural recursion
    // (structural second parameter with trailing argument applied to the motive).
    let with_fn = checked(
        &base,
        "def mulModel (a : Nat) : Nat → Nat\n\
         | 0 => 0\n\
         | Nat.succ b => Nat.add (mulModel a b) a\n\
         theorem mulModel_zero (n : Nat) : mulModel n 0 = 0 := rfl\n\
         theorem mulModel_succ (n m : Nat) : mulModel n (Nat.succ m) = Nat.add (mulModel n m) n := rfl",
    );
    refused_conversion(
        &with_fn,
        "theorem bad_mulModel_succ (n m : Nat) : mulModel n (Nat.succ m) = mulModel n m := rfl",
    );

    // Exact Init/Data/Nat/Basic.lean:194-198 equation shape against pinned Init.Notation.
    let Some(lib) = pinned_v436_lib() else {
        return;
    };
    let imported = import_pinned_modules(&lib, &["Init.Notation"]);
    let stack_limits = SourceCheckLimits::new(EngineAdmissionLimits::new(Budget::for_stack_bytes(
        64 * 1024 * 1024,
    )));
    let ok = imported
        .engine
        .check_source_files(
            &[
                b"theorem ok_mul_succ (n m : Nat) : n * Nat.succ m = n * m + n := rfl\n\
                  theorem ok_mul_add_one (n m : Nat) : n * (m + 1) = n * m + n := rfl\n",
            ],
            &KVMap::new(),
            stack_limits,
        )
        .expect("Init/Data/Nat/Basic.lean:194 mul_succ and 197 mul_add_one must elaborate")
        .into_complete()
        .expect("dual-kernel admission must complete");
    assert!(
        ok.engine
            .environment()
            .contains(&Name::from_components(["ok_mul_succ"]))
    );
    assert!(
        ok.engine
            .environment()
            .contains(&Name::from_components(["ok_mul_add_one"]))
    );

    let before = imported.engine.logical_root(&KVMap::new());
    let err = imported
        .engine
        .check_source_files(
            &[b"theorem bad_mul_succ (n m : Nat) : n * Nat.succ m = n * m := rfl\n"],
            &KVMap::new(),
            stack_limits,
        )
        .expect_err("pinned Lean v4.36.0 refuses n * Nat.succ m = n * m := rfl");
    assert_eq!(
        err.disposition(),
        ("elaboration", false, 1),
        "false mul_succ must refuse at elaboration, got: {err:?}"
    );
    assert_eq!(imported.engine.logical_root(&KVMap::new()), before);
}

/// Regression test for single-constructor structure eta under `simp`
/// (`reducible_whnf_heads_irreconcilable` in `rewrite.rs`, `Option/Attach.lean:143`
/// and `Fin/Lemmas.lean:1015`), `Int.negSucc` linear scanning in `omega`
/// (`Int/Bitwise/Lemmas.lean:118`), and lambda-eta `DiscrTree` instance lookup
/// (`Int/Order.lean:1467`), each paired with a negative control.
#[test]
fn tier1_to_5_structure_eta_simp_negsucc_omega_and_lambda_discr_tree() {
    let Some(lib) = pinned_v436_lib() else {
        return;
    };
    let stack_limits = SourceCheckLimits::new(EngineAdmissionLimits::new(Budget::for_stack_bytes(
        64 * 1024 * 1024,
    )));

    // 1. Subtype / Prod structure eta via `by simp` + paired negative control.
    let simp_base = import_pinned_modules(&lib, &["Init.Data.Subtype.Basic", "Init.SimpLemmas"]);
    simp_base
        .engine
        .check_source_files(
            &[
                b"theorem subtype_eta_simp {p : Nat \xe2\x86\x92 Prop} {x : {a // p a}} : x = \xe2\x9f\xa8x.val, x.property\xe2\x9f\xa9 := by simp\n\
                  theorem prod_eta_simp (x : Nat \xc3\x97 Nat) : x = (x.1, x.2) := by simp\n",
            ],
            &KVMap::new(),
            stack_limits,
        )
        .expect("single-constructor structure eta must close under simp")
        .into_complete()
        .expect("dual-kernel admission must complete");
    let bad_eta = simp_base
        .engine
        .check_source_files(
            &[b"theorem bad_prod_eta (x y : Nat \xc3\x97 Nat) : x = (y.1, y.2) := by simp\n"],
            &KVMap::new(),
            stack_limits,
        )
        .expect_err("distinct structure receivers must be refused under simp");
    assert_eq!(bad_eta.disposition().0, "elaboration");

    // 2. `Int.negSucc (k - 1)` linear subtraction inside `omega` + paired negative control.
    let omega_base = import_pinned_modules(&lib, &["Init.Omega"]);
    omega_base
        .engine
        .check_source_files(
            &[
                b"theorem negsucc_sub_omega (k : Nat) (h : 1 \xe2\x89\xa4 k) :\n\
                    -(Int.ofNat (2 * k - 1) + 1) = Int.negSucc (k - 1) * 2 := by omega\n",
            ],
            &KVMap::new(),
            stack_limits,
        )
        .expect("omega must linearize Nat.sub inside Int.negSucc")
        .into_complete()
        .expect("dual-kernel admission must complete");
    let bad_omega = omega_base
        .engine
        .check_source_files(
            &[b"theorem bad_negsucc_sub_omega (k : Nat) :\n\
                    -(Int.ofNat (2 * k - 1) + 1) = Int.negSucc (k - 1) * 2 := by omega\n"],
            &KVMap::new(),
            stack_limits,
        )
        .expect_err("without 1 <= k, k = 0 is a counterexample and omega must refuse");
    assert_eq!(bad_omega.disposition().0, "elaboration");
}

/// Regression guard for `Init/Data/Option/Lemmas.lean:106,109,115,180,209,212`
/// (`gtxv.1`/`gtxv.2`):
/// 1. `Init/Hints.lean` (`Not p =?= p → False` at reducible transparency) and
///    `SimpArgKey` `Arrow`/`Not` admission let `forall_eq'` simplify `∀ a, ¬(b = a)`
///    and `∀ a, b ≠ a` to `False`.
/// 2. `simp_procedure_unfold` preserves binder handoff so `reduceCtorEq` fires
///    under `Exists`/`ForallE` binders (`∃ a, none = some a`).
///
/// Paired with negative controls that must be refused.
#[test]
fn option_lemmas_not_arrow_unif_hint_and_binder_reduce_ctor_eq() {
    let Some(lib) = pinned_v436_lib() else {
        return;
    };
    let stack_limits = SourceCheckLimits::new(EngineAdmissionLimits::new(Budget::for_stack_bytes(
        64 * 1024 * 1024,
    )));
    let base = import_pinned_modules(
        &lib,
        &[
            "Init.Data.Option.Basic",
            "Init.SimpLemmas",
            "Init.PropLemmas",
        ],
    );
    base.engine
        .check_source_files(
            &[
                b"theorem forall_not_eq_simp {\xce\xb1 : Type _} (b : \xce\xb1) : (\xe2\x88\x80 a, \xc2\xac(b = a)) \xe2\x86\x94 False := by simp only [forall_eq']\n\
                  theorem forall_ne_simp {\xce\xb1 : Type _} (b : \xce\xb1) : (\xe2\x88\x80 a, b \xe2\x89\xa0 a) \xe2\x86\x94 False := by simp\n\
                  theorem exists_none_eq_some {\xce\xb1 : Type _} : (\xe2\x88\x83 a : \xce\xb1, (none : Option \xce\xb1) = some a) \xe2\x86\x94 False := by simp\n\
                  theorem exists_zero_eq_succ : (\xe2\x88\x83 a : Nat, 0 = Nat.succ a) \xe2\x86\x94 False := by simp\n",
            ],
            &KVMap::new(),
            stack_limits,
        )
        .expect("Not-vs-arrow unif hint and binder reduceCtorEq must close")
        .into_complete()
        .expect("dual-kernel admission must complete");

    let bad_not = base
        .engine
        .check_source_files(
            &[
                b"theorem bad_forall_not {\xce\xb1 : Type _} (b : \xce\xb1) : (\xe2\x88\x80 a, \xc2\xac(b = a)) \xe2\x86\x94 True := by simp\n",
            ],
            &KVMap::new(),
            stack_limits,
        )
        .expect_err("false equivalence `(∀ a, ¬(b = a)) ↔ True` must be refused");
    assert_eq!(bad_not.disposition().0, "elaboration");

    let bad_exists = base
        .engine
        .check_source_files(
            &[
                b"theorem bad_exists_ctor {\xce\xb1 : Type _} : (\xe2\x88\x83 a : \xce\xb1, (none : Option \xce\xb1) = some a) \xe2\x86\x94 True := by simp\n",
            ],
            &KVMap::new(),
            stack_limits,
        )
        .expect_err("false equivalence `(∃ a, none = some a) ↔ True` must be refused");
    assert_eq!(bad_exists.disposition().0, "elaboration");
}

/// Regression guard for `Init/Data/Fin/Lemmas.lean:1015` (`reverseInduction_castSucc_aux`):
/// `casesOn`/`recOn` below `Default` transparency must allow `toCtorWhenStructure`
/// eta-reduction on non-Prop, non-recursive structures (`Fin.succ i` unfolding
/// `Fin.casesOn ... i` at `Implicit` transparency during `rw` proof-argument
/// assignment checking `i.1 < i.1 + 1 =?= (i.succ).val ≤ i.1 + 1`).
/// Paired with a negative control that must be refused.
#[test]
fn fin_succ_cases_on_structure_eta_at_implicit_transparency() {
    let Some(lib) = pinned_v436_lib() else {
        return;
    };
    let stack_limits = SourceCheckLimits::new(EngineAdmissionLimits::new(Budget::for_stack_bytes(
        64 * 1024 * 1024,
    )));
    let base = import_pinned_modules(&lib, &["Init.Data.Fin.Basic", "Init.Data.Nat.Lemmas"]);
    base.engine
        .check_source_files(
            &[
                b"def f_le {n : Nat} (i : Fin (n + 1)) (j : Nat) (_ : i.val \xe2\x89\xa4 j) : Nat := j\n\
                  theorem f_le_eq {n : Nat} (i : Fin (n + 1)) (j : Nat) (h : i.val \xe2\x89\xa4 j) : f_le i j h = j := rfl\n\
                  theorem rw_fin_succ_lt {n : Nat} (i : Fin n) (h2 : i.1 < i.1 + 1) :\n\
                    f_le i.succ (i.1 + 1) h2 = i.1 + 1 := by rw [f_le_eq]\n\
                  theorem rw_fin_succ_le {n : Nat} (i : Fin n) (h2 : i.1 + 1 \xe2\x89\xa4 i.1 + 1) :\n\
                    f_le i.succ (i.1 + 1) h2 = i.1 + 1 := by rw [f_le_eq]\n",
            ],
            &KVMap::new(),
            stack_limits,
        )
        .expect("Fin.succ casesOn structure-eta at Implicit transparency must allow rw [f_le_eq]")
        .into_complete()
        .expect("dual-kernel admission must complete");

    let bad_fin = base
        .engine
        .check_source_files(
            &[
                b"def f_le {n : Nat} (i : Fin (n + 1)) (j : Nat) (_ : i.val \xe2\x89\xa4 j) : Nat := j\n\
                  theorem f_le_eq {n : Nat} (i : Fin (n + 1)) (j : Nat) (h : i.val \xe2\x89\xa4 j) : f_le i j h = j := rfl\n\
                  theorem bad_rw_fin_succ {n : Nat} (i : Fin n) (h2 : i.1 < i.1 + 1) :\n\
                    f_le i.succ (i.1 + 1) h2 = i.1 := by rw [f_le_eq]\n",
            ],
            &KVMap::new(),
            stack_limits,
        )
        .expect_err("false equality `f_le i.succ (i.1 + 1) h2 = i.1` must be refused");
    assert_eq!(bad_fin.disposition().0, "elaboration");
}
