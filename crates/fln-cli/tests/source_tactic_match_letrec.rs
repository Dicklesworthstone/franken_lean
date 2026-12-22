//! Tactic-mode `match`, `let` patterns, `let rec`, and `refine'` through the installed `lean` over
//! `prelude` and `Init.Core` (`Init.WFTactics` for a `match` in `decreasing_by`). The pin's
//! `match` (vendored `Lean/Elab/Tactic/Match.lean`) is `refine (match … with | p => ?rhs …)`,
//! one alternative per pattern group, then `case rhs => tac` for each tactic alternative in
//! order, each closing its goal; `let rec d` is `refine_lift let rec d; ?_`, the continuation
//! the main goal; `refine' e` is `refine e` whose `_`s are new goals too
//! (`holesAsSyntheticOpaque`), tagged `refine'_i`. Goal display follows the pin's default
//! omission of recursive auxiliary declarations.
//!
//! Every program was run through the pinned `lean` v4.32.0 with the same header first
//! (2026-10-25), and its output is compared with the pinned binary's again when that is present.
#![forbid(unsafe_code)]
use std::path::{Path, PathBuf};
use std::process::Command;

fn pinned_lib() -> Option<PathBuf> {
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .or_else(|| {
            std::env::var_os("HOME").map(|home| {
                PathBuf::from(home)
                    .join(".elan/toolchains")
                    .join(format!("leanprover--lean4---{}", fln::OLEAN_PIN_TAG))
                    .join("lib/lean")
            })
        })
        .filter(|lib| lib.join("Init/WFTactics.olean").is_file());
    assert!(
        lib.is_some() || std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "the pinned Reference library is required"
    );
    if lib.is_none() {
        eprintln!("SKIP: pinned Reference lib/lean absent");
    }
    lib
}

fn workspace(label: &str) -> PathBuf {
    let path = std::env::temp_dir().join(format!(
        "fln-tactic-match-letrec-{label}-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos(),
    ));
    std::fs::create_dir(&path).unwrap();
    path
}

/// The pinned `lean`'s exit code and stdout on `name` in `root`, when the binary is present.
/// Both binaries run from `root` on a relative name, so a message names the file as given.
fn pinned(lib: &Path, root: &Path, name: &str) -> Option<(i32, String)> {
    let lean = lib.parent()?.parent()?.join("bin/lean");
    if !lean.is_file() {
        return None;
    }
    let output = Command::new(lean)
        .arg(name)
        .current_dir(root)
        .env("LEAN_PATH", lib)
        .output()
        .expect("run the pinned lean");
    Some((
        output.status.code().expect("normal pinned exit"),
        String::from_utf8(output.stdout).unwrap(),
    ))
}

/// The installed `lean` on `name` in `root`: its exit code, stdout and stderr. Every program of
/// a test shares one import record, so only the first admits its imports cold.
fn ours(lib: &Path, root: &Path, name: &str) -> (i32, String, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg(name)
        .current_dir(root)
        .env("LEAN_PATH", lib)
        .env("FLN_IMPORT_REUSE_DIR", root.join("records"))
        .output()
        .expect("run lean");
    (
        output.status.code().expect("normal exit"),
        String::from_utf8(output.stdout).unwrap(),
        String::from_utf8(output.stderr).unwrap(),
    )
}

/// `(file, program, the pin's stdout)`: programs the pin accepts.
const ACCEPTED: &[(&str, &str, &str)] = &[
    (
        "MatchTrace.lean",
        r#"prelude
import Init.Core
example (n : Nat) : n + 0 = n := by
  match n with
  | 0 => trace_state; rfl
  | k + 1 => trace_state; rfl
"#,
        "n : Nat\n⊢ 0 + 0 = 0\nn k : Nat\n⊢ k + 1 + 0 = k + 1\n",
    ),
    (
        "DependentMatchTrace.lean",
        r#"prelude
import Init.Core
example (p n m : Nat) (h : n = n) : n + (p + m) = n + (p + m) := by
  match n with
  | 0 => trace_state; rfl
  | k + 1 => trace_state; rfl
"#,
        "p n m : Nat\nh : 0 = 0\n⊢ 0 + (p + m) = 0 + (p + m)\np n m k : Nat\nh : k + 1 = k + 1\n⊢ k + 1 + (p + m) = k + 1 + (p + m)\n",
    ),
    (
        "LetRecTrace.lean",
        r#"prelude
import Init.Core
example : Nat := by
  let rec go : Nat → Nat
    | 0 => 0
    | k + 1 => go k
  trace_state
  exact go 3
"#,
        "⊢ Nat\n",
    ),
    (
        "LetRecTraceLocals.lean",
        r#"prelude
import Init.Core
example : Nat := by
  let rec go : Nat → Nat
    | 0 => 0
    | k + 1 => go k
  have h : go 2 = go 2 := by
    trace_state
    rfl
  let ordinary := 2
  trace_state
  exact go 3
"#,
        "⊢ go 2 = go 2\nh : go 2 = go 2\nordinary : Nat := 2\n⊢ Nat\n",
    ),
    (
        "ScopedAnnotations.lean",
        r#"prelude
import Init.Tactics
def defaulted (flag : Bool := true) (tail : Bool := flag) : Bool := by
  trace_state
  exact tail
#check @defaulted

def automatic (flag : Bool := by exact true) : Bool := by
  trace_state
  exact flag
#check @automatic

/-- info: fun x => x : Nat → Nat -/
#guard_msgs in #check ((fun x => x) : (x : Nat := 0) → Nat)

example : optParam Nat 1 → Nat := fun n => by
  trace_state
  exact n

example : optParam Nat 1 → Nat := by
  intro n
  trace_state
  exact n

example : Nat := by
  let n : optParam Nat 1 := 0
  trace_state
  exact n

example : Nat := by
  have n : optParam Nat 1 := 0
  trace_state
  exact n
"#,
        concat!(
            "flag tail : Bool\n⊢ Bool\n",
            "@defaulted : (flag : optParam Bool true) → optParam Bool flag → Bool\n",
            "flag : Bool\n⊢ Bool\n",
            "@automatic : autoParam Bool automatic._auto_1 → Bool\n",
            "n : Nat\n⊢ Nat\n",
            "n : optParam Nat 1\n⊢ Nat\n",
            "n : optParam Nat 1 := 0\n⊢ Nat\n",
            "n : optParam Nat 1\n⊢ Nat\n",
        ),
    ),
    (
        "LocalRecursiveTrace.lean",
        r#"prelude
import Init.Tactics
def localRecursiveTrace (seed : Nat) : Nat :=
  let rec go (n : Nat) (flag : Bool := true) : Nat :=
    match n with
    | 0 => 0
    | n + 1 => by
        first | (trace "attempt"; fail) | skip
        trace_state
        exact go n + 1
  by
    trace "outer"
    exact go seed

example (seed : Nat) : Nat :=
  let rec go (n : Nat) : Nat :=
    match n with
    | n + 1 => go n
    | 0 => by trace "zero"; exact 0
  go seed
"#,
        "attempt\nseed n✝ : Nat\nflag : Bool\nn : Nat\n⊢ Nat\nouter\nzero\n",
    ),
    (
        "SectionDefaultTraceQuiet.lean",
        r#"prelude
import Init.Tactics
set_option linter.unusedVariables false
section
variable (a := true)
def sectionDefaultTrace (b := 0) : Bool :=
  have : True := by trace_state; trivial
  a
#check sectionDefaultTrace
end
"#,
        "a : Bool\nb : Nat\n⊢ True\nsectionDefaultTrace (a : Bool := true) (b : Nat := 0) : Bool\n",
    ),
    (
        "LetFunctionTrace.lean",
        r#"prelude
import Init.Tactics
set_option linter.unusedVariables false
set_option pp.mvars false
section
variable (a := true)
/--
trace: a : Bool
x : Nat
⊢ ?_ x
---
trace: a : Bool
f : optParam Nat 0 → Nat := fun x => x
⊢ True
-/
#guard_msgs in
example : True :=
  let f (x : Nat := 0) := by trace_state; exact x
  by trace_state; trivial
end
"#,
        "",
    ),
    (
        "GuardedLocalRecursiveTrace.lean",
        r#"prelude
import Init.Tactics
/-!
Let rec, both as `where` and as real `let rec`.
-/
/--
trace: n✝ : Nat
x : Bool
n : Nat
⊢ Nat
-/
#guard_msgs in
def bar := go 1000
where
  go (n : Nat) (x := true) := match n with
    | 0 => 0
    | n+1 => by trace_state; exact go n + 1
/--
trace: n✝ : Nat
x : Bool
n : Nat
⊢ Nat
-/
#guard_msgs in
def bar' :=
  let rec go (n : Nat) (x := true) := match n with
    | 0 => 0
    | n+1 => by trace_state; exact go n + 1
  go 1000
/-- info: bar.go (n : Nat) (x : Bool := true) : Nat -/
#guard_msgs in #check bar.go
/-- info: bar'.go (n : Nat) (x : Bool := true) : Nat -/
#guard_msgs in #check bar'.go
"#,
        "",
    ),
    (
        "LetPattern.lean",
        r#"prelude
import Init.Core
def sumParts (p : Nat × (Nat × Nat)) : Nat := by
  let ⟨a, ⟨b, c⟩⟩ : Nat × (Nat × Nat) := p
  exact a + b + c
example : sumParts (1, 2, 3) = 6 := rfl

example : Nat := by
  let ⟨a, b⟩ : Nat × Nat := (?_, 2)
  exact a + b
  exact 1
"#,
        "",
    ),
    (
        "ClearPattern.lean",
        r#"prelude
import Init.Core
class PatternClass (α : Type) where
  value : Nat

example (p : PatternClass Nat × Nat) : Nat := by
  let ⟨dictionary, result⟩ := p
  clear dictionary
  fail_if_success exact @PatternClass.value Nat _
  exact result

example (p : PatternClass Nat × Nat) : Nat := by
  let ⟨_, _⟩ := p
  exact @PatternClass.value Nat _

example (dictionary : PatternClass Nat) : Nat := by
  let alias := dictionary
  clear alias
  exact @PatternClass.value Nat _

structure CheckedPattern where
  dictionary : PatternClass Nat
  correct : @PatternClass.value Nat dictionary = 0

example (p : CheckedPattern) : Nat := by
  refine let ⟨dictionary, correct⟩ := p; ?_
  fail_if_success clear dictionary
  clear dictionary correct
  fail_if_success exact @PatternClass.value Nat _
  exact 0

example (p : (PatternClass Nat × Nat) × PatternClass Nat) : Nat := by
  let ⟨pair@⟨_, result⟩, independent⟩ := p
  clear independent
  exact result
"#,
        "",
    ),
    (
        r#"Match.lean"#,
        r#"prelude
import Init.Core
example (n : Nat) : n = n := by
  match n with
  | 0 => rfl
  | k + 1 => rfl
"#,
        r#""#,
    ),
    (
        r#"MatchMulti.lean"#,
        r#"prelude
import Init.Core
def h (x : Nat) : Nat :=
  match x with
  | 0 | 1 => 1
  | x + 2 => x + 1
example : h x > 0 := by
  match x with
  | 0 | 1 => decide
  | x + 2 => exact Nat.zero_lt_succ x
"#,
        r#""#,
    ),
    (
        r#"LetRec.lean"#,
        r#"prelude
import Init.Core
theorem foo : True := by
  let rec f (n : Nat) : Nat :=
    match n with
    | .zero => 0
    | .succ n => f n
  trivial
"#,
        r#""#,
    ),
    (
        r#"LetRecUse.lean"#,
        r#"prelude
import Init.Core
theorem A : True ∧ True := by
  let rec B := trivial
  exact And.intro B B
"#,
        r#""#,
    ),
    (
        r#"RefinePrime.lean"#,
        r#"prelude
import Init.Core
example : Nat → Nat := by
  refine' (fun x => _)
  trace_state
  exact x
"#,
        r#"x : Nat
⊢ Nat
"#,
    ),
    (
        r#"RefinePrimeTwo.lean"#,
        r#"prelude
import Init.Core
example (hp : p) (hq : q) : p ∧ q := by
  refine' ⟨_, _⟩
  trace_state
  exact hp
  exact hq
"#,
        r#"case refine'_1
p q : Prop
hp : p
hq : q
⊢ p

case refine'_2
p q : Prop
hp : p
hq : q
⊢ q
"#,
    ),
    (
        r#"RefinePrimeSynth.lean"#,
        r#"prelude
import Init.Core
example (hp : p) (hq : q) : p ∧ q := by
  refine' ⟨?_, _⟩
  trace_state
  exact hp
  exact hq
"#,
        r#"case refine'_1
p q : Prop
hp : p
hq : q
⊢ p

case refine'_2
p q : Prop
hp : p
hq : q
⊢ q
"#,
    ),
    (
        r#"MatchInDecreasing.lean"#,
        r#"prelude
import Init.WFTactics
axiom testSorry {α : Sort _} : α
def foo (n : Nat)  : Nat := foo (n - 1)
decreasing_by
  skip
  match n with
  | 0 => exact testSorry
  | _ + 1 => exact testSorry
"#,
        r#""#,
    ),
    // An alternative shows its pattern variables, not the constructors it was split through.
    (
        r#"NestedCtor.lean"#,
        r#"prelude
import Init.Core
def nested (n : Nat) : Nat :=
  match n with
  | .zero => by trace_state; exact 0
  | .succ (.succ m) => by trace_state; exact m
  | .succ .zero => by trace_state; exact 0
"#,
        "n : Nat\n⊢ Nat\nn m : Nat\n⊢ Nat\nn : Nat\n⊢ Nat\n",
    ),
    (
        r#"NestedPairs.lean"#,
        r#"prelude
import Init.Core
def pairs (n : Nat × Nat) : Nat :=
  match n with
  | (0, k) => by trace_state; exact k
  | (.succ k, 0) => by trace_state; exact k
  | (_, .succ j) => by trace_state; exact j
def chain (n : Nat) : Nat :=
  match n with
  | .succ (.succ m) => by trace_state; exact m
  | .succ _ => by trace_state; exact 1
  | .zero => by trace_state; exact 0
"#,
        concat!(
            "n : Nat × Nat\nk : Nat\n⊢ Nat\n",
            "n : Nat × Nat\nk : Nat\n⊢ Nat\n",
            "n : Nat × Nat\nfst✝ j : Nat\n⊢ Nat\n",
            "n m : Nat\n⊢ Nat\nn n✝ : Nat\n⊢ Nat\nn : Nat\n⊢ Nat\n",
        ),
    ),
    (
        r#"RefineHoleAssigned.lean"#,
        r#"prelude
import Init.Core
theorem assigned : Exists fun n : Nat => n = 3 := by
  refine ⟨_, rfl⟩
"#,
        r#""#,
    ),
];

/// Each program the pin accepts, run as `name`: the pin's output, which ours must equal.
#[test]
fn tactic_match_let_rec_and_refine_prime_run_as_the_pin_does() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace("accepted");
    for (name, program, expected) in ACCEPTED {
        std::fs::write(root.join(name), program).unwrap();
        if let Some((code, stdout)) = pinned(&lib, &root, name) {
            assert_eq!(
                (code, stdout.as_str()),
                (0, *expected),
                "{name}: the pin moved"
            );
        }
        let (code, stdout, stderr) = ours(&lib, &root, name);
        assert_eq!(code, 0, "{name}: {stderr}");
        assert_eq!(stdout, *expected, "{name}: {stderr}");
    }
}

#[test]
fn term_match_goal_display_keeps_source_binders_and_lets() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace("term-match-trace");
    let cases = [
        (
            "DependentNumericMatch.lean",
            r#"prelude
import Init.Core
def demo (n : Nat) : Nat :=
  match n with
  | 0 => by trace_state; exact 0
  | n + 1 => by
      let alias := n
      have h : alias = n := rfl
      trace_state
      exact alias
"#,
            "n : Nat\n⊢ Nat\nn✝ n : Nat\nalias : Nat := n\nh : alias = n\n⊢ Nat\n",
        ),
        (
            "MultiFieldWildcard.lean",
            r#"prelude
import Init.Core
inductive Payload where
  | mk (count : Nat) (active : Bool) : Payload
def demo (p : Payload) : Nat :=
  match p with
  | .mk _ active => by
      trace_state
      exact if active then 2 else 0
"#,
            "p : Payload\ncount✝ : Nat\nactive : Bool\n⊢ Nat\n",
        ),
        (
            "WholeMatchName.lean",
            r#"prelude
import Init.Core
def keep (n : Nat) : Nat :=
  match n with
  | k => by trace_state; exact k
"#,
            "n : Nat\nk : Nat := n\n⊢ Nat\n",
        ),
    ];
    for (name, program, expected) in cases {
        std::fs::write(root.join(name), program).unwrap();
        if let Some((code, stdout)) = pinned(&lib, &root, name) {
            assert_eq!(
                (code, stdout.as_str()),
                (0, expected),
                "{name}: the pin moved"
            );
        }
        let (code, stdout, stderr) = ours(&lib, &root, name);
        assert_eq!(
            (code, stdout.as_str(), stderr.as_str()),
            (0, expected, ""),
            "{name}"
        );
    }
}

#[test]
fn clear_requires_the_equality_of_a_named_pattern() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace("clear-named-pattern");
    let name = "ClearNamedPattern.lean";
    let program = r#"prelude
import Init.Core
example (p : Nat × Nat) : Nat := by
  let pair@⟨value, result⟩ := p
  clear value
  exact result
"#;
    std::fs::write(root.join(name), program).unwrap();
    if let Some((code, stdout)) = pinned(&lib, &root, name) {
        assert_eq!(code, 1, "{stdout}");
        assert!(
            stdout.starts_with(
                "ClearNamedPattern.lean:5:2: error: \
                 Tactic `clear` failed: variable 'h✝' depends on 'value'\n"
            ),
            "{stdout}"
        );
    }
    // The pin's `pair` is a variable with a hypothesis `h✝ : pair = ⟨value, result⟩`. Here it
    // is still a local definition, so the refusal names it instead of the hypothesis.
    let (code, stdout, stderr) = ours(&lib, &root, name);
    assert_eq!(
        (code, stdout.as_str(), stderr.as_str()),
        (
            1,
            "ClearNamedPattern.lean:3:0: error: \
             Tactic `clear` failed: variable 'pair' depends on 'value'\n",
            ""
        )
    );
}

/// `(file, program, this engine's reason)`: programs the pin rejects.
const REFUSED: &[(&str, &str, &str)] = &[
    (
        r#"MatchRefused.lean"#,
        r#"prelude
import Init.Core
example (n : Nat) : n = 0 := by
  match n with
  | 0 => rfl
  | k + 1 => rfl
"#,
        r#"elaboration refused source: source conversion refused: terms are not definitionally equal (not_def_eq)"#,
    ),
    (
        r#"MatchOpenRefused.lean"#,
        r#"prelude
import Init.Core
example (n : Nat) : n = n := by
  match n with
  | 0 => skip
  | k + 1 => rfl
"#,
        r#"elaboration refused source: proof script left 1 unsolved goals"#,
    ),
    (
        r#"RefineHoleRefused.lean"#,
        r#"prelude
import Init.Core
example (hp : p) (hq : q) : p ∧ q := by
  refine ⟨_, _⟩
  exact hp
  exact hq
"#,
        r#"elaboration refused source: refine left a placeholder it could not synthesize"#,
    ),
    (
        r#"RefineWitnessHole.lean"#,
        r#"prelude
import Init.Core
theorem witness : Exists fun n : Nat => n = 3 := by
  refine ⟨_, ?_⟩
  rfl
"#,
        r#"elaboration refused source: refine left a placeholder it could not synthesize"#,
    ),
    (
        r#"RefineHeadHoles.lean"#,
        r#"prelude
import Init.Core
theorem head : Exists fun F : Type → Type => Exists fun β : Type => F β = Option Nat := by
  refine ⟨_, _, ?_⟩
  rfl
"#,
        r#"elaboration refused source: refine left a placeholder it could not synthesize"#,
    ),
];

/// Each program the pin rejects (a false alternative, an alternative left open, a `_` that
/// `refine` cannot make a goal): refused here with this engine's typed reason.
#[test]
fn tactic_match_let_rec_and_refine_prime_fail_where_the_pin_fails() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace("refused");
    for (name, program, reason) in REFUSED {
        std::fs::write(root.join(name), program).unwrap();
        if let Some((code, stdout)) = pinned(&lib, &root, name) {
            assert_eq!(code, 1, "{name}: the pin moved: {stdout}");
        }
        let (code, stdout, stderr) = ours(&lib, &root, name);
        assert_eq!(code, 1, "{name}: {stdout}{stderr}");
        let reason = reason.strip_prefix("elaboration refused source: ").unwrap();
        assert!(
            stdout.trim_end().ends_with(&format!(": error: {reason}")),
            "{name}: {stdout}{stderr}"
        );
        assert!(stdout.starts_with(&format!("{name}:")), "{stdout}");
        assert!(stderr.is_empty(), "{name}: {stderr}");
    }
}

/// `(file, program, this engine's exit code, its refusal)`: programs the pin accepts
/// and this engine refuses, typed.
const TYPED: &[(&str, &str, i32, &str)] = &[(
    r#"OffsetPairHypothesis.lean"#,
    r#"prelude
import Init.Core
example (n m : Nat) (h : n = n) : n + m = n + m := by
  match n with
  | 0 => trace_state; rfl
  | 1 => trace_state; rfl
  | k + 2 => trace_state; rfl
"#,
    5,
    r#"not implemented: the original inaccessible goal name is unavailable"#,
)];

/// The pin displays a hypothesis its match generalized and split twice.
#[test]
fn unsupported_match_goal_display_is_refused_typed() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace("typed");
    for (name, program, expected, reason) in TYPED {
        std::fs::write(root.join(name), program).unwrap();
        if let Some((code, stdout)) = pinned(&lib, &root, name) {
            assert_eq!(code, 0, "{name}: the pin moved: {stdout}");
        }
        let (code, stdout, stderr) = ours(&lib, &root, name);
        assert_eq!(code, *expected, "{name}: {stdout}{stderr}");
        if *expected == 5 {
            assert!(stdout.is_empty(), "{name}: {stdout}");
            assert!(stderr.trim_end().ends_with(reason), "{name}: {stderr}");
        } else {
            let reason = reason
                .strip_prefix("refused source: elaboration refused source: ")
                .unwrap();
            assert!(stdout.starts_with(&format!("{name}:")), "{stdout}");
            assert!(
                stdout.trim_end().ends_with(&format!(": error: {reason}")),
                "{name}: {stdout}"
            );
            assert!(stderr.is_empty(), "{name}: {stderr}");
        }
    }
}
