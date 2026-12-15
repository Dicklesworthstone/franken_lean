//! End-to-end regression tests for foundational `Init/Data` parity mechanisms
//! (`fln-xvsz`): tactic combinators (`repeat'`/`repeat1'`), `where finally`
//! including exposed-module private proof worlds, `@[ext]`/`@[lia]`/named simp
//! and `recommended_spelling`, omitted-type `have` and wildcard `cases`,
//! `Nat` offset patterns and acyclic `cases`, `fun | rfl =>` on compound LHS,
//! `Decidable.decide`/`Decidable.falseTrueCases` congruence, `Nat.pow` pending
//! metavariable folding guard, lifted `let rec` equation theorems in hidden
//! module definitions, and exposed-module nested matchers.
#![forbid(unsafe_code)]
use fln::source_check::modules::{SourceModuleCheck, SourceModuleCheckLimits};
use fln::{
    Budget, Engine, EngineAdmissionLimits, KVMap, Name, SourceCheckLimits, SourceModuleInput,
};
use fln_env::constants::ConstantInfo;

fn budget() -> Budget {
    Budget::for_stack_bytes(2 * 1024 * 1024)
}

fn check_limits() -> SourceCheckLimits {
    SourceCheckLimits::new(EngineAdmissionLimits::new(budget()))
}

fn module_limits() -> SourceModuleCheckLimits {
    SourceModuleCheckLimits::new(check_limits())
}

fn engine() -> Engine {
    Engine::with_source_seed(EngineAdmissionLimits::new(budget()))
        .unwrap()
        .into_complete()
        .unwrap()
}

fn with_unit() -> Engine {
    check_ok(
        &engine(),
        "abbrev Unit : Type := PUnit\nabbrev Unit.unit : Unit := PUnit.unit",
    )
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

fn check_module_ok(base: &Engine, name: &str, source: &str) -> SourceModuleCheck {
    let mod_name = Name::from_components(name.split('.'));
    base.check_source_modules(
        &[SourceModuleInput {
            name: &mod_name,
            source: source.as_bytes(),
        }],
        &mod_name,
        &KVMap::new(),
        module_limits(),
    )
    .unwrap_or_else(|e| panic!("expected module acceptance ({name}):\n{source}\nerror: {e:?}"))
    .into_complete()
    .unwrap()
}

fn check_module_err(base: &Engine, name: &str, source: &str) {
    let mod_name = Name::from_components(name.split('.'));
    let outcome = base.check_source_modules(
        &[SourceModuleInput {
            name: &mod_name,
            source: source.as_bytes(),
        }],
        &mod_name,
        &KVMap::new(),
        module_limits(),
    );
    assert!(
        outcome.is_err(),
        "expected module refusal ({name}), but succeeded:\n{source}"
    );
}

#[test]
fn repeat_prime_and_repeat1_prime_combinators() {
    let base = engine();
    check_ok(
        &base,
        r#"
theorem nested_conjunctions : (Nat → True) ∧ ((Nat → True) ∧ (Nat → True)) := by
  repeat' constructor
  all_goals
    intro _
    exact True.intro

theorem repeat_prime_allows_zero_progress : True := by
  repeat' intro
  exact True.intro

theorem repeat1_prime_succeeds_with_progress : Nat → Nat → True := by
  repeat1' intro
  exact True.intro
"#,
    );
    check_err(
        &base,
        r#"
theorem repeat1_prime_requires_progress : True := by
  repeat1' intro
  exact True.intro
"#,
    );
}

#[test]
fn where_finally_basic_named_zero_and_private_module_world() {
    let base = with_unit();
    check_ok(
        &base,
        r#"
structure PairEq (n : Nat) where
  val : Nat
  eq : val = n

def anonHole (n : Nat) : PairEq n :=
  ⟨n, ?_⟩
where finally
  rfl

def namedHoles (a b : Nat) : (a = a) ∧ (b = b) :=
  ⟨?left_g, ?right_g⟩
where finally
  case left_g => rfl
  case right_g => rfl

def zeroHoles (n : Nat) : Nat := n
where finally
  exact Nat.zero
"#,
    );
    check_err(
        &base,
        r#"
def unsolvedFinally (n : Nat) : n = n := ?_
where finally
  skip
"#,
    );

    // In `module` mode, an `@[expose] public def` solves `Prop`-valued `where finally`
    // holes in the private proof world so private theorems can be used without
    // leaking any private constant into the exported public interface.
    let checked = check_module_ok(
        &base,
        "WhereFinallyPrivate",
        r#"module
prelude
private theorem secret_eq (n : Nat) : n + 0 = n := rfl
@[expose] public section
structure PairEq (n : Nat) where
  val : Nat
  eq : val = n

def exposedPair (n : Nat) : PairEq n :=
  ⟨n + 0, ?_⟩
where finally
  exact secret_eq n
"#,
    );
    let exported = checked
        .entry_exported_declarations
        .as_ref()
        .expect("public exports");
    assert!(exported.contains(&Name::from_components(["exposedPair"])));
    assert!(
        !exported.contains(&Name::from_components(["secret_eq"])),
        "private proof helper must not leak into public interface"
    );

    // Negative control: leaking a private value into a non-`Prop` exposed body is refused.
    check_module_err(
        &base,
        "WhereFinallyLeak",
        r#"module
prelude
private def secret_val : Nat := 7
@[expose] public section
def badExposed : Nat := secret_val
"#,
    );
}

#[test]
fn recommended_spelling_ext_lia_and_named_simp_attributes() {
    let base = with_unit();
    let after = check_ok(
        &base,
        r#"
recommended_spelling "my_add" for "add" in [Nat.add]

@[ext] structure MyPair (α β : Type) where
  fst : α
  snd : β

theorem my_pair_eq (a b : MyPair Nat Nat) (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b := by
  ext <;> assumption

theorem my_pair_iff (a b : MyPair Nat Nat) : a = b ↔ a.fst = b.fst ∧ a.snd = b.snd :=
  MyPair.ext_iff

@[ext (iff := false)] structure NoIff where
  x : Nat

@[ext] class MyOrd (α : Type) where
  cmp : α → α → Nat

theorem my_ord_eq (a b : MyOrd Nat) (h : a.cmp = b.cmp) : a = b :=
  MyOrd.ext h

@[bool_to_prop] theorem my_bp (b : Bool) : b = b := rfl
@[bitvec_to_nat] theorem my_bv (n : Nat) : n = n := rfl
@[grind =, lia =] theorem my_add_zero (n : Nat) : Nat.add n 0 = n := rfl
"#,
    );
    assert!(
        after
            .environment()
            .contains(&Name::from_components(["MyPair", "ext_iff"]))
    );
    assert!(
        !after
            .environment()
            .contains(&Name::from_components(["NoIff", "ext_iff"]))
    );

    check_err(
        &base,
        r#"recommended_spelling "bad" for "bad" in [DefinitelyMissingConst999]"#,
    );
    check_err(
        &base,
        r#"
@[ext] inductive BadExt where
  | a
  | b
"#,
    );
    check_err(
        &base,
        r#"
@[lia =] theorem bad_lia (p : Prop) (h : p) : p := h
"#,
    );
}

#[test]
fn have_omitted_type_and_cases_wildcard_binders() {
    let base = engine();
    check_ok(
        &base,
        r#"
theorem have_cases (b : Bool) : True := by
  have h := by cases b <;> exact True.intro
  exact h

theorem have_param_cases (f : Nat → Bool) : True := by
  have h (x : Nat) := by cases f x <;> exact True.intro
  exact h 0

inductive TwoCase (p : Prop) : Type where
  | no (h : ¬ p)
  | yes (h : p)

theorem wildcard_binder (p : Prop) (d : TwoCase p) : True := by
  cases d with | _ _ => exact True.intro
"#,
    );
    check_err(
        &base,
        r#"
inductive TwoCase (p : Prop) : Type where
  | no (h : ¬ p)
  | yes (h : p)

theorem dup_wildcard_binder (p : Prop) (d : TwoCase p) : True := by
  cases d with | _ x x => exact True.intro
"#,
    );
}

#[test]
fn nat_offset_patterns_and_acyclic_nat_in_legacy_and_module_modes() {
    let nat_le_header = r#"
inductive Nat.le (n : Nat) : Nat → Prop
  | refl : Nat.le n n
  | step : {m : Nat} → Nat.le n m → Nat.le n (Nat.succ m)

theorem Nat.le_step_pred {n : Nat} : ∀ {m : Nat}, Nat.le (Nat.succ n) m → Nat.le n m
  | _, Nat.le.refl => Nat.le.step Nat.le.refl
  | _, Nat.le.step h => Nat.le.step (Nat.le_step_pred h)

theorem Nat.le_of_succ_le_succ {n m : Nat} : Nat.le (Nat.succ n) (Nat.succ m) → Nat.le n m
  | Nat.le.refl => Nat.le.refl
  | Nat.le.step h => Nat.le_step_pred h

theorem Nat.not_succ_le_zero (n : Nat) (h : Nat.le (Nat.succ n) 0) : False := by
  cases h

theorem Nat.lt_irrefl : ∀ (n : Nat), ¬ Nat.le (Nat.succ n) n
  | 0, h => Nat.not_succ_le_zero 0 h
  | Nat.succ n, h => Nat.lt_irrefl n (Nat.le_of_succ_le_succ h)
"#;
    let base = check_ok(&with_unit(), nat_le_header);
    check_ok(
        &base,
        r#"
theorem offset_pattern_preserves_add : ∀ (m : Nat), m + 0 = m
  | 0 => rfl
  | m + 1 => by
      have : (m + 1) + 0 = m + 1 := rfl
      exact this

theorem ne_add_one (n : Nat) : n ≠ n + 1 := fun h => by cases h
theorem add_one_ne (n : Nat) : n + 1 ≠ n := fun h => by cases h
theorem ne_succ (n : Nat) : n ≠ Nat.succ n := fun h => by cases h
"#,
    );
    check_err(
        &base,
        r#"
theorem non_acyclic (n m : Nat) (h : n = m + 1) : False := by cases h
"#,
    );

    check_module_ok(
        &base,
        "AcyclicModule",
        r#"module
prelude
public section
theorem mod_ne_add_one (n : Nat) : n ≠ n + 1 := fun h => by cases h
theorem mod_add_one_ne (n : Nat) : n + 1 ≠ n := fun h => by cases h
"#,
    );
}

#[test]
fn fun_rfl_compound_lhs_and_contradiction_empty_indexed() {
    let base = with_unit();
    check_ok(
        &base,
        r#"
theorem compound_rfl {a b c : Nat} : a + b = c → c = a + b :=
  fun | Eq.refl _ => Eq.refl _

inductive EmptyAtZero : Nat → Prop where
  | pos (n : Nat) : EmptyAtZero (Nat.succ n)

theorem contradiction_empty_index (h : EmptyAtZero 0) : False := by
  contradiction
"#,
    );
    check_err(
        &base,
        r#"
theorem bad_compound_rfl {a b : Nat} : a + b = a → b = 0 :=
  fun | Eq.refl _ => Eq.refl _
"#,
    );
    check_err(
        &base,
        r#"
inductive EmptyAtZero : Nat → Prop where
  | pos (n : Nat) : EmptyAtZero (Nat.succ n)

theorem satisfiable_index (h : EmptyAtZero 1) : False := by
  contradiction
"#,
    );
}

#[test]
fn builtin_decide_congr_rewrites_under_decidable() {
    let base = engine();
    // Exercises built-in `decide` subsingleton congruence on the seed's `Decidable`.
    check_ok(
        &base,
        r#"
theorem false_and_prop (q : Prop) : (False ∧ q) ↔ False :=
  ⟨fun h => h.1, fun h => False.elim h⟩

theorem true_and_prop (q : Prop) : (True ∧ q) ↔ q :=
  ⟨fun h => h.2, fun h => ⟨True.intro, h⟩⟩

theorem decide_true_eq [h : Decidable True] : decide True = true := by
  cases h with
  | isFalse hn => exact False.elim (hn True.intro)
  | isTrue _ => rfl

theorem decide_false_eq [h : Decidable False] : decide False = false := by
  cases h with
  | isFalse _ => rfl
  | isTrue hp => exact False.elim hp

theorem decide_and_congr (p q : Prop) [dpq : Decidable (p ∧ q)] [dp : Decidable p] [dq : Decidable q] :
    decide (p ∧ q) = match decide p with | true => decide q | false => false := by
  cases dp with
  | isFalse hp =>
      have hpf : p ↔ False := ⟨hp, False.elim⟩
      simp only [hpf, false_and_prop, decide_false_eq]
  | isTrue hp =>
      have hpt : p ↔ True := ⟨fun _ => True.intro, fun _ => hp⟩
      simp only [hpt, true_and_prop, decide_true_eq]
"#,
    );
    check_err(
        &base,
        r#"
theorem bad_decide_congr (p q : Prop) [dpq : Decidable (p ∧ q)] [dp : Decidable p] [dq : Decidable q] :
    decide (p ∧ q) = true := by
  cases dp with
  | isFalse hp => rfl
  | isTrue hp => rfl
"#,
    );
}

#[test]
fn nat_pow_pending_mvar_no_brec_explosion() {
    let base = engine();
    // Mirrors `Char.toUpper`: `2 ^ 32` with an unresolved `OfNat` instance on the
    // exponent must stay folded until the pending instance resolves, never unfolding
    // `Nat.pow` into an exponential `Nat.brecOn` term.
    check_ok(
        &base,
        r#"
class MyOfNat (α : Type) (n : Nat) where
  ofNat : α

instance (n : Nat) : MyOfNat Nat n where
  ofNat := n

def myPow (a : Nat) {β : Type} (b : β) [MyOfNat Nat 32] (toNat : β → Nat) : Nat :=
  Nat.pow a (toNat b)

theorem pow_two_32_fast (x : Nat) (h : Nat.pow 2 (MyOfNat.ofNat (α := Nat) 32) = x) :
    4294967296 = x := by
  exact h
"#,
    );
    check_err(
        &base,
        r#"
class MyOfNat (α : Type) (n : Nat) where
  ofNat : α

instance (n : Nat) : MyOfNat Nat n where
  ofNat := n

theorem pow_two_32_wrong (x : Nat) (h : Nat.pow 2 (MyOfNat.ofNat (α := Nat) 32) = x) :
    4294967297 = x := by
  exact h
"#,
    );
}

#[test]
fn lifted_let_rec_equation_theorems_in_hidden_module_def() {
    let base = with_unit();
    // Mirrors `Nat.repeatTR` / `Nat.repeat_eq_repeatTR`: equation-style `let rec`
    // inside a hidden `public def` records its equation info in the private world,
    // and a later `public theorem` proof realizes and rewrites with `myRep.loop`
    // without leaking `myRep.loop` or its equations into the public interface.
    let checked = check_module_ok(
        &base,
        "HiddenLetRecEqns",
        r#"module
prelude
public section
def myRep {α : Type} (f : α → α) (n : Nat) (a : α) : α :=
  let rec loop
    | 0, a => a
    | Nat.succ n, a => loop n (f a)
  loop n a

theorem myRep_zero {α : Type} (f : α → α) (a : α) : myRep f 0 a = a := by
  have h : myRep.loop f 0 a = a := by simp [myRep.loop]
  exact h

theorem myRep_succ {α : Type} (f : α → α) (n : Nat) (a : α) :
    myRep f (Nat.succ n) a = myRep f n (f a) := by
  let rec go : ∀ m, myRep.loop f (Nat.succ m) a = myRep.loop f m (f a)
    | m => by rw [myRep.loop]
  exact go n
"#,
    );
    let priv_env = checked.checked.engine.environment();
    assert!(matches!(
        priv_env.find(&Name::from_components(["myRep", "loop", "eq_1"])),
        Some(ConstantInfo::Thm(_))
    ));
    assert!(matches!(
        priv_env.find(&Name::from_components(["myRep", "loop", "eq_2"])),
        Some(ConstantInfo::Thm(_))
    ));
    let exported = checked
        .entry_exported_declarations
        .as_ref()
        .expect("public exports");
    assert!(exported.contains(&Name::from_components(["myRep"])));
    assert!(exported.contains(&Name::from_components(["myRep_succ"])));
    assert!(
        !exported.contains(&Name::from_components(["myRep", "loop"])),
        "private let rec helper must stay out of public interface"
    );
    assert!(
        !exported.contains(&Name::from_components(["myRep", "loop", "eq_1"])),
        "private let rec equation must stay out of public interface"
    );

    // Negative control 1: wrong theorem must fail.
    check_module_err(
        &base,
        "HiddenLetRecWrong",
        r#"module
prelude
public section
def myRep {α : Type} (f : α → α) (n : Nat) (a : α) : α :=
  let rec loop
    | 0, a => a
    | Nat.succ n, a => loop n (f a)
  loop n a

theorem bad_myRep {α : Type} (f : α → α) (a : α) : myRep f 0 a = f a := by
  simp [myRep, myRep.loop]
"#,
    );

    // Negative control 2: a public theorem signature must not name the private helper.
    check_module_err(
        &base,
        "HiddenLetRecPublicLeak",
        r#"module
prelude
public section
def myRep {α : Type} (f : α → α) (n : Nat) (a : α) : α :=
  let rec loop
    | 0, a => a
    | Nat.succ n, a => loop n (f a)
  loop n a

theorem leak_sig {α : Type} (f : α → α) (a : α) : myRep.loop f 0 a = a := by
  rw [myRep.loop]
"#,
    );
}

#[test]
fn exposed_module_nested_match_and_multi_equation_staging() {
    let base = with_unit();
    check_module_ok(
        &base,
        "ExposedNestedMatch",
        r#"module
prelude
@[expose] public section
inductive Ord3 where
  | lt | eq | gt

def Ord3.then (a b : Ord3) : Ord3 :=
  match a with
  | .lt => .lt
  | .eq => b
  | .gt => .gt

def myLex {α : Type} (cmp : α → α → Ord3) : List α → List α → Ord3
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | x :: xs, y :: ys => match cmp x y with
    | .lt => .lt
    | .eq => myLex cmp xs ys
    | .gt => .gt

theorem myLex_cons {α : Type} {cmp : α → α → Ord3} {x y : α} {xs ys : List α} :
    myLex cmp (x :: xs) (y :: ys) = (cmp x y).then (myLex cmp xs ys) := by
  rw [myLex]
  split <;> simp_all [Ord3.then]
"#,
    );
}
