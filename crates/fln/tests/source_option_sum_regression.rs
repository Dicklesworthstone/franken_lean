//! Regression tests for `Init.Data.Option.*` and `Init.Data.Sum.*` parity
//! against pinned Lean v4.36.0 (`fln-9rxa`).
//!
//! Typed SKIP without the pinned Reference; `FLN_REQUIRE_REFERENCE=1` makes
//! absence fail.
#![forbid(unsafe_code)]

use fln::source_check::modules::imported::{SourceOleanImport, SourceOleanImportLimits};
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

const OPTION_SUM_POSITIVE: &str = r#"
universe u v

-- 1. Deriving BEq, ReflBEq, LawfulBEq on Option-like and Sum-like inductives
inductive MyOpt (α : Type u) where
  | empty : MyOpt α
  | val : α → MyOpt α
  deriving BEq, ReflBEq, LawfulBEq

inductive MySum (α : Type u) (β : Type v) where
  | left : α → MySum α β
  | right : β → MySum α β
  deriving BEq, ReflBEq, LawfulBEq

theorem myOpt_eq {α} [BEq α] [LawfulBEq α] {a b : MyOpt α} (h : (a == b) = true) : a = b :=
  eq_of_beq h

theorem mySum_eq {α β} [BEq α] [BEq β] [LawfulBEq α] [LawfulBEq β]
    {a b : MySum α β} (h : (a == b) = true) : a = b :=
  eq_of_beq h

-- 2. `cases ... with | @ctor ... =>` explicit binder modifier
inductive MyRel (r : α → α → Prop) : Sum α α → Prop where
  | mk {a1 a2 : α} (h : r a1 a2) : MyRel r (Sum.inl a1)

theorem cases_at_modifier {r : α → α → Prop} {x : Sum α α} (h : MyRel r x) : ∃ a b, r a b := by
  cases h with
  | @mk a1 a2 h' => exact ⟨a1, a2, h'⟩

-- 3. `elimMVarDeps` lambda-lifting + proof irrelevance with level mvars + postponed local blockers
theorem check_pbind_congr {o : Option α} {f g : (a : α) → o = some a → Option β}
    (h : ∀ a ha, f a ha = g a ha) : o.pbind f = o.pbind g := by
  cases o <;> simp [h]

theorem check_get_pbind {o : Option α} {f : (a : α) → o = some a → Option β} {h} :
    (o.pbind f).get h =
      (f (o.get (Option.isSome_of_isSome_pbind h)) (by simp)).get
        (Option.isSome_get_of_isSome_pbind h) := by
  cases o <;> simp

theorem check_pelim_eq_elim {o : Option α} {b : β} {f : α → β} :
    o.pelim b (fun a _ => f a) = o.elim b f := by
  cases o <;> rfl

-- 4. `simpa using!` semireducible unfolding + postponed nested `by ...` tactics (`Option.get_ite`)
theorem check_get_ite {p : Prop} [Decidable p] {a b : Option α} {h} :
    (if p then a else b).get h =
      if hp : p then a.get (by simpa [hp] using h) else b.get (by simpa [hp] using h) := by
  split <;> simp

theorem check_get_ite_using_bang {p : Prop} {_ : Decidable p} {b : β} (h) :
    (if p then some b else none).get h = b := by
  simpa [-Option.get_ite, -dite_eq_ite] using! Option.get_dite (p := p) (fun _ => b) (by simpa using h)

-- 5. `@[congr]` rewriting in `simp` and `split` + `ite_cond_congr`
theorem check_pfilter_guard {a : α} {p : α → Bool}
    {q : (a' : α) → Option.guard p a = some a' → Bool} :
    (Option.guard p a).pfilter q = if ∃ (h : p a), q a (by simp [h]) then some a else none := by
  simp only [Option.guard]
  split <;> simp_all

-- 6. `grind_pattern` registration with `LT.lt` / `LE.le` compound support arguments
theorem local_not_lt_none [LT α] {a : Option α} : ¬ a < none := by
  cases a <;> simp [LT.lt, Option.lt]

theorem local_some_le_some [LE α] {a b : α} : some a ≤ some b ↔ a ≤ b := by
  simp [LE.le, Option.le]

grind_pattern local_not_lt_none => a < none
grind_pattern local_some_le_some => some a ≤ some b

-- 7. Source `match` + `induction` + `rename_i` ordering (`SomeLtNone.wellFounded_lt`)
def MySomeLtNone (r : α → α → Prop) : Option α → Option α → Prop
  | some a, some b => r a b
  | some _, none => True
  | none, _ => False

theorem check_someLtNone_wf {α} {r : α → α → Prop} (h : WellFounded r) :
    WellFounded (MySomeLtNone r) := by
  refine ⟨?_⟩
  intro x
  constructor
  intro x' hlt
  match x' with
  | none => contradiction
  | some x' =>
    clear hlt
    induction h.apply x'
    rename_i ih
    refine Acc.intro _ (fun x'' hlt' => ?_)
    match x'' with
    | none => contradiction
    | some x'' => exact ih x'' hlt'

-- 8. `max_eq_some_iff` and `get_merge` within default heartbeat budget via `no_match` simp cache
theorem check_max_eq_some_iff [Max α] {o o' : Option α} {a : α} :
    max o o' = some a ↔ (o = some a ∧ o' = none) ∨ (o = none ∧ o' = some a) ∨
      (∃ b c, o = some b ∧ o' = some c ∧ max b c = a) := by
  cases o <;> cases o' <;> simp

-- 9. `simpa` on `True` goal with arbitrary `using` term and explicit unfolding
def wrapProp (P : Prop) : Prop := P

theorem check_simpa_true_using (P : Prop) (p : P) : True := by
  simpa only [] using p

theorem check_simpa_explicit_unfold (P : Prop) (h : wrapProp P) : P := by
  simpa only [wrapProp] using h

-- 10. `funext_iff` with FVar codomain (`Sum.elim_eq_iff`) after `follow_assigned_head`
theorem check_sum_elim_eq_iff {u u' : α → γ} {v v' : β → γ} :
    Sum.elim u v = Sum.elim u' v' ↔ u = u' ∧ v = v' := by
  simp [funext_iff, Sum.forall]
"#;

const NEGATIVE_CONTROLS: &[(&str, &str)] = &[
    (
        "deriving LawfulBEq without ReflBEq must be refused",
        r#"
inductive BadOpt (α : Type u) where
  | empty : BadOpt α
  | val : α → BadOpt α
  deriving BEq, LawfulBEq
"#,
    ),
    (
        "cases without `@` modifier must reject extra implicit binders",
        r#"
inductive MyRel (r : α → α → Prop) : Sum α α → Prop where
  | mk {a1 a2 : α} (h : r a1 a2) : MyRel r (Sum.inl a1)

theorem no_at {r : α → α → Prop} {x : Sum α α} (h : MyRel r x) : ∃ a b, r a b := by
  cases h with
  | mk a1 a2 h' => exact ⟨a1, a2, h'⟩
"#,
    ),
    (
        "invalid `@[congr]` on non-equality theorem must be refused",
        r#"
@[congr] theorem bad_congr : True := trivial
"#,
    ),
    (
        "genuine axiom must still be refused by `attribute [grind =]`",
        r#"
axiom fake_eq (x : Nat) : x = x
attribute [grind =] fake_eq
"#,
    ),
    (
        "`simpa` must not treat its `using` proof as a rewrite rule",
        r#"
theorem not_a_rewrite (P : Prop) (p : P) : P = True := by
  simpa only [] using p
"#,
    ),
    (
        "unresolved `False` proof hole must never be forged by proof irrelevance",
        r#"
theorem cannot_forge_false (P : Prop) (h : P) : False := by
  exact (?_ : False)
"#,
    ),
    (
        "`simpa using` without `!` must reject semireducible `ite`/`dite` mismatch",
        r#"
theorem get_ite_no_bang {p : Prop} {_ : Decidable p} {b : β} (h) :
    (if p then some b else none).get h = b := by
  simpa [-Option.get_ite, -dite_eq_ite] using Option.get_dite (p := p) (fun _ => b) (by simpa using h)
"#,
    ),
    (
        "`simpa using!` must still execute and reject a broken postponed tactic argument",
        r#"
theorem get_ite_broken_tactic {p : Prop} {_ : Decidable p} {b : β} (h) :
    (if p then some b else none).get h = b := by
  simpa [-Option.get_ite, -dite_eq_ite] using! Option.get_dite (p := p) (fun _ => b) (by exact Nat.zero)
"#,
    ),
];

#[test]
fn option_sum_parity_regressions_and_negative_controls() {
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
                    "Init.Data.Option.Basic",
                    "Init.Data.Option.Instances",
                    "Init.Data.Option.Lemmas",
                    "Init.Data.Sum.Basic",
                    "Init.Data.Sum.Lemmas",
                    "Init.WF",
                ],
            );
            let limits =
                SourceCheckLimits::new(EngineAdmissionLimits::new(Budget::for_stack_bytes(STACK)));
            let positive = imported.engine.check_source_files(
                &[OPTION_SUM_POSITIVE.as_bytes()],
                &KVMap::new(),
                limits,
            );
            assert!(
                matches!(positive, Ok(Outcome::Complete(_))),
                "Option/Sum parity regressions must pass dual-checker admission: {positive:?}"
            );
            for (label, source) in NEGATIVE_CONTROLS {
                let result =
                    imported
                        .engine
                        .check_source_files(&[source.as_bytes()], &KVMap::new(), limits);
                assert!(
                    result.is_err(),
                    "negative control failed ({label}): expected refusal, got {result:?}"
                );
            }
        })
        .expect("spawn the checking thread")
        .join()
        .expect("the checking thread completes");
}
