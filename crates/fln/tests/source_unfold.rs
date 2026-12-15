//! Explicit `unfold` reaches ordinary checked source admission.
#![forbid(unsafe_code)]
use fln::{Budget, Engine, EngineAdmissionLimits, KVMap, Name, SourceCheckLimits};

fn limits() -> SourceCheckLimits {
    SourceCheckLimits::new(EngineAdmissionLimits::new(Budget::for_stack_bytes(
        2 * 1024 * 1024,
    )))
}
fn engine() -> Engine {
    Engine::with_source_seed(limits().admission)
        .unwrap()
        .into_complete()
        .unwrap()
}
fn check(base: &Engine, source: &str) -> Engine {
    base.check_source_files(&[source.as_bytes()], &KVMap::new(), limits())
        .unwrap_or_else(|e| {
            panic!(
                "{source}\
{e:?}"
            )
        })
        .into_complete()
        .unwrap()
        .engine
}
fn reject(base: &Engine, source: &str) {
    let root = base.logical_root(&KVMap::new());
    assert!(
        base.check_source_files(&[source.as_bytes()], &KVMap::new(), limits())
            .is_err(),
        "{source}"
    );
    assert_eq!(base.logical_root(&KVMap::new()), root);
    assert!(!base.environment().contains(&Name::from_components(["bad"])));
}

#[test]
fn unfold_transports_a_branch_that_is_not_a_kernel_reduction() {
    let prelude = check(
        &engine(),
        "abbrev Unit : Type := PUnit\nabbrev Unit.unit : Unit := PUnit.unit",
    );
    let base = check(
        &prelude,
        "def down : Nat → Nat → Nat
  | 0, y => y
  | _+1, 0 => 0
  | n+1, y+1 => down (n+1) y",
    );
    reject(&base, "theorem bad (y : Nat) : down 0 y = y := rfl");
    reject(
        &base,
        "theorem bad (y : Nat) : down 0 y = 1 := by unfold down; rfl",
    );
    reject(
        &base,
        "theorem bad (x y : Nat) (h : down 0 x = y) : x = 1 := by unfold down at h; exact h",
    );
    // The pin stops at the outer occurrence even when its result is
    // another call of the same definition.
    reject(
        &base,
        "theorem bad (y : Nat) : down 0 (down 0 y) = y := by unfold down; rfl",
    );
    reject(
        &base,
        "theorem missing (x y : Nat) (h : x = y) : down 0 x = y := by unfold down at h ⊢; exact h",
    );
    reject(
        &base,
        "def other (x : Nat) := x
theorem missing (x y : Nat) (h : x = y) : down 0 x = y := by unfold down other; exact h",
    );
    let admitted = check(
        &base,
        "theorem direct (y : Nat) : down 0 y = y := by rw [down.eq_def]",
    );
    for start in [&base, &admitted] {
        check(
            start,
            "theorem openCase (n x : Nat) : down n x = down n x := by unfold down; rfl
theorem inContext (n x y : Nat) (h : down n x = y) : down n x = y := by
  unfold down at h ⊢
  exact h",
        );
        reject(
            start,
            "theorem bad (n x : Nat) : down n x = 1 := by unfold down; rfl",
        );
        check(
            start,
            "theorem under : ∀ y : Nat, down 0 y = y := by unfold down; intro y; rfl
theorem nestedUnder : ∀ y : Nat, down 0 (down 0 y) = y := by
  unfold down
  unfold down
  intro y
  rfl
theorem decl (x : Nat) : (fun a : Nat => down 0 a) x = x := by unfold down; rfl",
        );
        check(
            start,
            "theorem zero (y : Nat) : down 0 y = y := by unfold down; rfl
theorem twice (y : Nat) : down 0 (down 0 y) = y := by unfold down; unfold down; rfl
theorem two (x y : Nat) (h : x = y) : down 0 x = down 0 y := by unfold down; exact h
theorem localProof (x y : Nat) (h : down 0 x = down 0 y) : x = y := by unfold down at h; exact h
theorem both (x y : Nat) (h : down 0 x = y) : x = down 0 y := by unfold down at h ⊢; exact h
theorem every (x y : Nat) (h : down 0 x = y) : x = down 0 y := by unfold down at *; exact h
theorem later (x y : Nat) (h : down 0 x = y) (p : h = h) : x = y := by
  unfold down at h
  exact h
def wrap (x : Nat) := down 0 x
theorem many (y : Nat) : wrap y = y := by unfold wrap down; rfl",
        );
        check(
            start,
            "theorem bothSides (y : Nat) : down 0 (down 0 y) = down 0 y := by
  unfold down
  unfold down
  rfl
theorem otherSide (y : Nat) : down 0 y = down 0 (down 0 y) := by
  unfold down
  unfold down
  rfl
theorem app (x y : Nat) (h : x = y) : Nat.succ (down 0 x) = Nat.succ (down 0 y) := by
  unfold down
  rw [h]
theorem back (x y : Nat) (h : x = y) : down 0 x = y := by
  first | unfold down; rfl | unfold down; exact h
theorem read (x y : Nat) (h : down 0 x = y) (p : h = h) : h = h := by
  unfold down at h
  exact p
theorem mixed (x : Nat) : down 0 x = down 0 1 → x = 1 := by
  intro h
  unfold down at h
  exact h",
        );
    }
}

#[test]
fn unfold_expands_selected_safe_definitions_below_applications_and_binders() {
    let base = check(
        &engine(),
        r#"def wrapped (n : Nat) : Nat := n
def twice (n : Nat) : Nat := wrapped (wrapped n)"#,
    );
    check(
        &base,
        r#"theorem result : twice 7 = 7 := by
  unfold twice wrapped
  rfl"#,
    );
    check(
        &base,
        r#"theorem result (P : Nat -> Prop) (h : (n : Nat) -> P n) : (n : Nat) -> P (wrapped n) := by
  unfold wrapped
  exact h"#,
    );
}

#[test]
fn unfold_supports_named_goal_and_wildcard_locations_without_retagging_evidence() {
    let base = check(&engine(), "def wrapped (n : Nat) : Nat := n");
    check(
        &base,
        r#"theorem result (h : wrapped 1 = 1) : wrapped 2 = 2 := by
  unfold wrapped at h ⊢
  exact Eq.refl 2"#,
    );
    check(
        &base,
        r#"theorem result (h : wrapped 1 = 1) : wrapped 2 = 2 := by
  unfold wrapped at *
  rfl"#,
    );
}

#[test]
fn unfold_respects_local_let_shadowing_and_expands_the_selected_local_value() {
    let base = engine();
    check(
        &base,
        r#"theorem result : True := by
  let wrapped : Nat := 3
  have h : wrapped = 3 := by
    unfold wrapped
    rfl
  exact True.intro"#,
    );
}

#[test]
fn unfold_refuses_missing_nondefinitions_and_unsafe_definitions_atomically() {
    let base = check(&engine(), "def wrapped (n : Nat) : Nat := n");
    reject(
        &base,
        r#"theorem bad : True := by
  unfold wrapped
  exact True.intro"#,
    );
    reject(
        &base,
        r#"theorem bad (n : Nat) : n = n := by
  unfold n
  rfl"#,
    );
    let unsafe_base = check(&base, "unsafe def unsafeWrap (n : Nat) : Nat := n");
    reject(
        &unsafe_base,
        r#"theorem bad : True := by
  unfold unsafeWrap
  exact True.intro"#,
    );
}

/// The pin's `unfold f` rewrites every occurrence of a structural definition by its unfold
/// equation (vendored `Lean/Meta/Tactic/Unfold.lean`), so an occurrence whose match the argument
/// does not reduce becomes a `match`. Over `fib (n + 2) = fib n + fib (n + 1)` it leaves
/// `fib n + fib (n + 1) = (match n with …) + match n + 1 with …`, and `rfl` fails there
/// (pinned v4.36.0). Leaving those two calls folded would let `rfl` close the goal.
/// Unfolding both sides of a reflexive equality still succeeds.
#[test]
fn unfold_exposes_the_equation_when_the_match_does_not_reduce() {
    let source = r#"def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib n + fib (n+1)"#;
    let invalid = r#"theorem bad (n : Nat) : fib (n+2) = fib n + fib (n+1) := by
  unfold fib
  rfl"#;
    // Without the Prelude's Unit abbreviations the seed has no recorded
    // matcher for these thunked branches. It must still fail closed.
    let seed = engine();
    let base = check(&seed, source);
    reject(&base, invalid);
    let prelude = check(
        &seed,
        "abbrev Unit : Type := PUnit\nabbrev Unit.unit : Unit := PUnit.unit",
    );
    let recorded = check(&prelude, source);
    reject(&recorded, invalid);
    check(
        &recorded,
        "theorem under : ∀ n : Nat, fib n = fib n := by unfold fib; intro n; rfl
theorem useMatch (g : Nat → Nat)
    (h : ∀ n : Nat, (match n with | 0 => 0 | 1 => 1 | k+2 => fib k + fib (k+1)) = g n) :
    ∀ n : Nat, fib n = g n := by
  unfold fib
  exact h
theorem lam : (fun n => fib n) = (fun n => fib n) := by unfold fib; rfl",
    );
    reject(
        &recorded,
        "theorem bad (g : Nat → Nat)
    (h : ∀ n : Nat, (match n with | 0 => 0 | 1 => 1 | k+2 => fib k + fib (k+1)) = g n) :
    ∀ n : Nat, fib n = g n := by exact h",
    );
    reject(
        &recorded,
        "theorem bad : ∀ n : Nat, fib n = n := by unfold fib; intro n; rfl",
    );
    // The written match must generalize h, which depends on n. Its
    // motive differs from the equation matcher produced in h's type.
    reject(
        &recorded,
        "theorem different (n x : Nat) (h : fib n = x) :
    (match n with | 0 => 0 | 1 => 1 | k+2 => fib k + fib (k+1)) = x := by
  unfold fib at h
  exact h",
    );
    check(
        &recorded,
        "theorem same (n : Nat) : fib n = fib n := by unfold fib; rfl
theorem unchanged (n x : Nat) (h : fib n = x) :
    (match (generalizing := false) n with | 0 => 0 | 1 => 1 | k+2 => fib k + fib (k+1)) = x := by
  unfold fib at h
  exact h",
    );
    check(
        &base,
        r#"theorem result (n : Nat) (h : fib n + fib (n+1) = 3) : fib (n+2) = 3 := by
  unfold fib
  exact h"#,
    );
}
