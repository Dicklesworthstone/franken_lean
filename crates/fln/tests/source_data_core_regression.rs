//! Regression tests for core `Init.Data.*` elaboration, simplification,
//! `original_const_kinds`, dependent `Cast` proof transport, and `And`-splitting
//! parity against pinned Lean v4.36.0 (`fln-myh9`).
//!
//! Typed SKIP without the pinned Reference; `FLN_REQUIRE_REFERENCE=1` makes
//! absence fail.
#![forbid(unsafe_code)]

use fln::source_check::modules::SourceModuleCheckLimits;
use fln::source_check::modules::imported::{SourceOleanImport, SourceOleanImportLimits};
use fln::{
    Budget, Engine, EngineAdmissionLimits, Environment, KVMap, Name, OleanCheckLimits,
    OleanDecodeLimits, OleanModuleInput, Outcome, SourceCheckLimits, SourceModuleInput,
    olean_module_imports,
};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

const STACK: usize = 256 * 1024 * 1024;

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

fn import_closures(lib: &Path, modules: &[&str]) -> SourceOleanImport {
    let roots: Vec<Name> = modules
        .iter()
        .map(|module| Name::from_components(module.split('.')))
        .collect();
    let mut pending = roots.clone();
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
    match Engine::from_environment(Environment::new()).import_olean_modules_for_source(
        &inputs,
        &roots,
        &KVMap::new(),
        SourceOleanImportLimits::new(OleanCheckLimits::new(
            256 * 1024 * 1024,
            Budget::for_stack_bytes(STACK),
        )),
    ) {
        Ok(Outcome::Complete(imported)) => imported,
        other => panic!("the pinned {modules:?} closure passes the council: {other:?}"),
    }
}

const DATA_CORE_POSITIVE: &str = r#"
-- 1. original_const_kinds: imported theorem behind public Axiom header allowed in grind =
attribute [grind =] Prod.map_fst Prod.map_snd

-- 2. Erased / Subtype universe-approx control (no premature univ_approx in constrain_result_hint)
universe u
def mySubtypeMk {α : Sort u} (a : α) : Subtype (fun x : α => x = a) := ⟨a, rfl⟩
theorem mySubtypeMk_val {α : Sort u} (a : α) : (mySubtypeMk a).val = a := rfl

-- 3. Postponed Term.subst (▸) when expected has expr mvars
theorem subst_with_mvar {α : Type u} {a b : α} (h : a = b) (p : α → Type v) (x : p a) :
    Nonempty (p b) :=
  ⟨h ▸ x⟩

-- 4. preserve_first_order_record_eta + simp_all And-splitting (Init/Data/Prod.lean)
theorem prod_eq_of_beq [BEq α] [BEq β] [LawfulBEq α] [LawfulBEq β]
    {a b : α × β} (h : (a.1 == b.1 && a.2 == b.2) = true) : a = b := by
  cases a; cases b
  refine congr (congrArg _ (eq_of_beq ?_)) (eq_of_beq ?_) <;> simp_all

theorem simp_and_split_nested {P Q R : Prop} (h : (P ∧ Q) ∧ R) : Q ∧ P ∧ R := by
  simp [h]

theorem simp_and_split_forall (f g h : Nat → Nat) (H : ∀ n, f n = g n ∧ g n = h n) (x : Nat) :
    f x = h x := by
  simp [H]

theorem simp_and_split_rev {a b c d : Nat} (h : a = b ∧ c = d) : b + d = a + c := by
  simp [← h]

-- 5. Unexposed @[simp] definitions filtered + optParam cleanup in simp_application_argument_kinds
theorem unexposed_simp_true : True := by simp

theorem opt_toArray_foldl (o : Option β) (a : α) (f : α → β → α) :
    o.toArray.foldl f a = o.elim a (fun b => f a b) := by
  cases o <;> simp

theorem opt_toArray_foldr (o : Option β) (a : α) (f : β → α → α) :
    o.toArray.foldr f a = o.elim a (fun b => f b a) := by
  cases o <;> simp

-- 6. Dependent Kind::Cast Eq.rec transport in goal and hypothesis simp
theorem get_unattach_regression {p : α → Prop} {o : Option { x // p x }} {h} :
    o.unattach.get h = (o.get (by simpa using h)).1 := by
  cases o <;> simp

theorem dep_cast_hyp_regression {α : Type u} {a b : α} (o : Option α) (h : o.isSome = true)
    (ho : o = some a) (heq : o.get h = b) : a = b := by
  simp [ho] at heq
  exact heq

-- 7. `simp +contextual` non-dependent arrow antecedent rewriting + open-mvar `rfl` premise discharge
theorem simp_contextual_arrow_regression (p : Nat → Prop) (f : Nat → Nat)
    (h : ∀ n, p n → f n = 0) :
    ∀ n, p n → f n + 1 = 1 := by
  simp +contextual [h]

-- 8. `withProofIrrelTransparency` + `simpa ... using ⟨_, h'⟩` + `split` Cast-dependent `ite`
theorem option_attach_pfilter_regression {o : Option α} {p : (a : α) → o = some a → Bool} :
    (o.pfilter p).attach =
      o.attach.pbind fun x h => if h' : p x (by simp_all) then
        some ⟨x.1, by simpa [Option.pfilter_eq_some_iff] using ⟨_, h'⟩⟩ else none := by
  cases o with
  | none => simp
  | some a =>
    simp only [Option.attach_some, Option.pbind_some]
    rw [Option.attach_congr Option.pfilter_some]
    split
    · simp [*]
    · simp [*]

-- 9. `coeM` / `ForallE` instance goal with open level metavariables
theorem subtype_val_coe_option_regression {α : Type u} {p : α → Prop} (o : Option { a // p a }) :
    (o.map fun x => (x : α)) = o.unattach := by
  cases o <;> rfl
"#;

const REAL_AXIOM_GRIND_NEGATIVE: &str = r#"
axiom realAxiomEq : ∀ (n : Nat), n = n
attribute [grind =] realAxiomEq
"#;

const MODULE_PUBLIC_RFL_DEFEQ_POSITIVE: &str = r#"
module
prelude
public import Init.Data.Option.Lemmas
public section

@[expose] def localWrap (o : Option α) : Option { a // o = some a } :=
  match o with
  | none => none
  | some a => some ⟨a, rfl⟩

@[simp] theorem localWrap_none : localWrap (none : Option α) = none := rfl
@[simp] theorem localWrap_some {a : α} : localWrap (some a) = some ⟨a, rfl⟩ := rfl

theorem localWrap_pbind_none (g : α → Option β) :
    (localWrap (none : Option α)).pbind (fun x _ => g x.1) = none := by
  simp

theorem localWrap_pbind_some {a : α} (g : α → Option β) :
    (localWrap (some a)).pbind (fun x _ => g x.1) = g a := by
  simp only [localWrap_some, Option.pbind_some]
"#;

const MODULE_NON_RFL_DSIMP_NEGATIVE: &str = r#"
module
prelude
public import Init.Data.Option.Lemmas
public section

axiom opaqueFn : Nat → Nat
axiom fakeEq (n : Nat) : opaqueFn n = n

theorem must_not_dsimp (n : Nat) : opaqueFn n = n := by
  dsimp only [fakeEq]
  rfl
"#;

#[test]
fn core_init_data_regressions_and_negative_controls() {
    let Some(lib) = pinned_lib() else {
        eprintln!("SKIP: pinned Reference lib/lean absent (set FLN_REQUIRE_REFERENCE=1 to fail)");
        return;
    };
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let imported = import_closures(
                &lib,
                &[
                    "Init.NotationExtra",
                    "Init.Data.Option.Lemmas",
                    "Init.Data.Array.Lemmas",
                    "Init.Data.Option.Attach",
                ],
            );
            let limits =
                SourceCheckLimits::new(EngineAdmissionLimits::new(Budget::for_stack_bytes(STACK)));
            let positive = imported.engine.check_source_files(
                &[DATA_CORE_POSITIVE.as_bytes()],
                &KVMap::new(),
                limits,
            );
            assert!(
                matches!(positive, Ok(Outcome::Complete(_))),
                "core Init.Data regressions must pass dual-checker admission: {positive:?}"
            );
            let negative = imported.engine.check_source_files(
                &[REAL_AXIOM_GRIND_NEGATIVE.as_bytes()],
                &KVMap::new(),
                limits,
            );
            assert!(
                negative.is_err(),
                "genuine axiom must still be refused by attribute [grind =]: {negative:?}"
            );
            let module_name = Name::from_components(["ModuleDefEqTest"]);
            let module_limits = SourceModuleCheckLimits::new(limits);
            let module_rfl = imported.check_source_modules(
                &[SourceModuleInput {
                    name: &module_name,
                    source: MODULE_PUBLIC_RFL_DEFEQ_POSITIVE.as_bytes(),
                }],
                &module_name,
                &KVMap::new(),
                module_limits,
                None,
            );
            assert!(
                matches!(module_rfl, Ok(Outcome::Complete(_))),
                "module public `:= rfl` theorems must receive defeq tags for dsimp on Fixed args: {module_rfl:?}"
            );
            let module_non_rfl = imported.check_source_modules(
                &[SourceModuleInput {
                    name: &module_name,
                    source: MODULE_NON_RFL_DSIMP_NEGATIVE.as_bytes(),
                }],
                &module_name,
                &KVMap::new(),
                module_limits,
                None,
            );
            assert!(
                module_non_rfl.is_err(),
                "non-rfl axiom must never be accepted by dsimp: {module_non_rfl:?}"
            );
        })
        .expect("spawn the checking thread")
        .join()
        .expect("the checking thread completes");
}

#[test]
fn rewrite_with_reducible_wrapper_around_eq_rec_does_not_hit_step_limit() {
    let Some(lib) = pinned_lib() else {
        eprintln!("SKIP: pinned Reference lib/lean absent (set FLN_REQUIRE_REFERENCE=1 to fail)");
        return;
    };
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let imported = import_closures(&lib, &["Init.Tactics"]);
            let limits =
                SourceCheckLimits::new(EngineAdmissionLimits::new(Budget::for_stack_bytes(STACK)));
            let source = r#"
abbrev myIdP {P : Prop} (h : P) : P := h

axiom myAtt.{u} {α : Type u} (o : Option α) : Option { a // o = some a }
axiom myAttW.{u} {α : Type u} (o : Option α) (p : α → Prop) (f : ∀ a, o = some a → p a) : Option { a // p a }
axiom F2.{u, v} {α : Type u} {β : Type v} (f : α → β) (o : Option α) : Option β

axiom rule_imp.{u} {α : Type u} {o : Option α} {p : α → Prop}
    (f : ∀ a, o = some a → p a) :
    F2 (fun x => ⟨x.val, f x.val x.property⟩) (myAtt o) = myAttW o p f

theorem t3_annot.{u} {α : Type u} {o₁ o₂ : Option α} (h : o₂ = o₁)
    (r : Option { x // o₁ = some x }) :
    F2 (fun x : { x // o₂ = some x } => ⟨x.val, myIdP (Eq.rec (motive := fun y _ => y = some x.val) x.property h)⟩)
       (myAtt o₂) = r := by
  rw [rule_imp]
"#;
            let result =
                imported
                    .engine
                    .check_source_files(&[source.as_bytes()], &KVMap::new(), limits);
            let err = result.expect_err("non-matching rewrite must fail semantically, not hit step limit");
            let msg = err.to_string();
            assert!(
                msg.contains("rewrite found no matching occurrence"),
                "expected semantic no-match refusal, got: {msg}"
            );
        })
        .expect("spawn the checking thread")
        .join()
        .expect("the checking thread completes");
}
