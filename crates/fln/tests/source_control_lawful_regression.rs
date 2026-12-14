//! Regression tests for `Init.Control.Lawful.*` elaboration and simplification
//! parity against pinned Lean v4.36.0 (`fln-wgkb`).
//!
//! Typed SKIP without the pinned Reference; `FLN_REQUIRE_REFERENCE=1` makes
//! absence fail.
#![forbid(unsafe_code)]

use fln::source_check::modules::imported::SourceOleanImportLimits;
use fln::{
    Budget, Engine, EngineAdmissionLimits, Environment, KVMap, Name, OleanCheckLimits,
    OleanDecodeLimits, OleanModuleInput, Outcome, SourceCheckLimits, olean_module_imports,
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

fn import_closures(lib: &Path, modules: &[&str]) -> Engine {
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
        Ok(Outcome::Complete(imported)) => imported.engine,
        other => panic!("the pinned {modules:?} closure passes the council: {other:?}"),
    }
}

/// Exact `ReaderT` section (`LawfulFunctor` + `LawfulApplicative` + `LawfulMonad`)
/// from `Init/Control/Lawful/Instances.lean`.
const READER_T_LAWFUL: &str = r#"
open Function
namespace ReaderT
@[ext] theorem ext {x y : ReaderT ρ m α} (h : ∀ ctx, x.run ctx = y.run ctx) : x = y := by
  simp [run] at h
  exact funext h
@[simp] theorem run_pure [Monad m] (a : α) (ctx : ρ) : (pure a : ReaderT ρ m α).run ctx = pure a := rfl
@[simp] theorem run_bind [Monad m] (x : ReaderT ρ m α) (f : α → ReaderT ρ m β) (ctx : ρ)
    : (x >>= f).run ctx = x.run ctx >>= λ a => (f a).run ctx := rfl
@[simp] theorem run_mapConst [Monad m] (a : α) (x : ReaderT ρ m β) (ctx : ρ)
    : (Functor.mapConst a x).run ctx = Functor.mapConst a (x.run ctx) := rfl
@[simp] theorem run_map [Monad m] (f : α → β) (x : ReaderT ρ m α) (ctx : ρ)
    : (f <$> x).run ctx = f <$> x.run ctx := rfl
@[simp] theorem run_seq {α β : Type u} [Monad m] (f : ReaderT ρ m (α → β)) (x : ReaderT ρ m α) (ctx : ρ)
    : (f <*> x).run ctx = (f.run ctx <*> x.run ctx) := rfl
@[simp] theorem run_seqRight [Monad m] (x : ReaderT ρ m α) (y : ReaderT ρ m β) (ctx : ρ)
    : (x *> y).run ctx = (x.run ctx *> y.run ctx) := rfl
@[simp] theorem run_seqLeft [Monad m] (x : ReaderT ρ m α) (y : ReaderT ρ m β) (ctx : ρ)
    : (x <* y).run ctx = (x.run ctx <* y.run ctx) := rfl

instance [Monad m] [LawfulFunctor m] : LawfulFunctor (ReaderT ρ m) where
  id_map    := by intros; apply ext; simp
  map_const := by intros; apply funext; intro a; apply funext; intro b; apply ext; intros; simp [map_const]
  comp_map  := by intros; apply ext; intros; simp [comp_map]

instance [Monad m] [LawfulApplicative m] : LawfulApplicative (ReaderT ρ m) where
  seqLeft_eq  := by intros; apply ext; intros; simp [seqLeft_eq]
  seqRight_eq := by intros; apply ext; intros; simp [seqRight_eq]
  pure_seq    := by intros; apply ext; intros; simp [pure_seq]
  map_pure    := by intros; apply ext; intros; simp [map_pure]
  seq_pure    := by intros; apply ext; intros; simp [seq_pure]
  seq_assoc   := by intros; apply ext; intros; simp [seq_assoc]

instance [Monad m] [LawfulMonad m] : LawfulMonad (ReaderT ρ m) where
  bind_pure_comp := by intros; apply ext; intros; simp [LawfulMonad.bind_pure_comp]
  bind_map       := by intros; apply ext; intros; simp [bind_map]
  pure_bind      := by intros; apply ext; intros; simp
  bind_assoc     := by intros; apply ext; intros; simp

@[simp] theorem run_restoreM [Monad m] (x : stM m (ReaderT ρ m) α) (ctx : ρ) :
    ReaderT.run (restoreM x) ctx = pure x := rfl

@[simp] theorem run_liftWith [Monad m] (f : ({β : Type u} → ReaderT ρ m β → m (stM m (ReaderT ρ m) β)) → m α) (ctx : ρ) :
    ReaderT.run (liftWith f) ctx = (f fun x => x.run ctx) := rfl

@[simp] theorem run_controlAt [Monad m] [LawfulMonad m] (f : ({β : Type u} → ReaderT ρ m β → m (stM m (ReaderT ρ m) β)) → m (stM m (ReaderT ρ m) α)) (ctx : ρ) :
    ReaderT.run (controlAt m f) ctx = f fun x => x.run ctx := by
  simp [controlAt]
end ReaderT
"#;

const LAWFUL_REGRESSION_SNIPPETS: &str = r#"
-- Fix L: cdot inside tuple syntax
def pairWith (s : β) : α → α × β := (·, s)
theorem pairWith_eq (a : α) (s : β) : pairWith s a = (a, s) := rfl

-- Fix M + M2: packedInstanceOf? + non-InstImplicit class binders in synthPending
instance : LawfulMonad Option := LawfulMonad.mk'
  (id_map := fun x => by cases x <;> rfl)
  (pure_bind := fun _ _ => by rfl)
  (bind_assoc := fun a _ _ => by cases a <;> rfl)
  (bind_pure_comp := fun _ x => by cases x <;> rfl)
instance : LawfulApplicative Option := inferInstance
instance : LawfulFunctor Option := inferInstance

-- Fix N: non-dependent matcher discriminant & branch congruence in simp
def elimOpt (o : Option Nat) (a : Nat) : Nat :=
  match o with
  | none => a
  | some n => n
theorem elimOpt_none (o : Option Nat) (a b : Nat) (h : o = none) (hab : a = b) :
    elimOpt o a = b := by
  simp [elimOpt, h, hab]

-- Fix Q: backward.whnf.reducibleClassField reduces `stM` at reducible transparency
set_option linter.checkUnivs false in
theorem stM_prod_eta [Monad m] (x : stM m (StateT σ m) α) :
    (pure (x.1, x.2) : m (α × σ)) = pure x := by
  simp

-- Fix I1/O1: controlAt untyped ExceptT.run must stay well within unification budget
def controlAt_untyped_run [Monad m]
    (f : ({β : Type u} → ExceptT ε m β → m (stM m (ExceptT ε m) β)) → m (stM m (ExceptT ε m) α)) :=
  ExceptT.run (controlAt m f)

-- Fix S: post-order reach priority (inner global simp rule beats outer explicit rule)
def postF (x : Nat) : Nat := x + 1
def postG (x : Nat) : Nat := x
theorem post_outer_bad (x : Nat) : postF (postG x) = x + 1 := rfl
@[simp] theorem post_inner_good (x : Nat) : postG x = x := rfl
theorem post_outer_good (x : Nat) : postF x = 1 + x := Nat.add_comm x 1
theorem post_order_inner_first (x : Nat) : postF (postG x) = 1 + x := by
  simp [post_outer_bad, post_outer_good]
"#;

#[test]
fn reader_t_lawful_instances_elaborate_within_default_budget() {
    let Some(lib) = pinned_lib() else {
        eprintln!("SKIP: pinned Reference lib/lean absent (set FLN_REQUIRE_REFERENCE=1 to fail)");
        return;
    };
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let engine = import_closures(
                &lib,
                &[
                    "Init.Control.Lawful.Basic",
                    "Init.Control.Except",
                    "Init.Control.Option",
                    "Init.Control.Reader",
                    "Init.Control.State",
                    "Init.Data.Nat.Basic",
                    "Init.Ext",
                ],
            );
            let limits =
                SourceCheckLimits::new(EngineAdmissionLimits::new(Budget::for_stack_bytes(STACK)));
            for (label, source) in [
                ("ReaderT lawful instances", READER_T_LAWFUL),
                (
                    "Lawful control regression snippets",
                    LAWFUL_REGRESSION_SNIPPETS,
                ),
            ] {
                let checked =
                    engine.check_source_files(&[source.as_bytes()], &KVMap::new(), limits);
                assert!(
                    matches!(checked, Ok(Outcome::Complete(_))),
                    "{label} must be admitted within default budget: {checked:?}"
                );
            }
        })
        .expect("spawn the checking thread")
        .join()
        .expect("the checking thread completes");
}
