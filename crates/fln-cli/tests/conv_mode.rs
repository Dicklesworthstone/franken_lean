//! Conversion mode (`conv`) through the installed drop-in `lean`, over `prelude` and the smallest
//! `Init` modules that have it (`Init.Conv`, `Init.Data.Nat.Basic`, `Init.SimpLemmas`, and
//! `Init.NotationExtra` for `calc`). The pin's
//! conv mode (vendored `Lean/Elab/Tactic/Conv/*.lean`, syntax and macros in `Init/Conv.lean`)
//! makes the conv goal `lhs = ?rhs`, shown as `| lhs`; each conv tactic replaces it by goals
//! closing it with an equation, and the block's end closes what is left by reflexivity and
//! replaces the target through `Eq.mpr` (`conv at h`: the hypothesis through `Eq.mp`), then tries
//! `with_reducible rfl`.
//!
//! The programs cover `lhs`/`rhs`/`arg i`/`arg @i`/`arg -i`/`arg 0`/`fun`, `enter [..]` with
//! indices, names and patterns, `congr` (with its case tags, over-applied functions and
//! implications), `ext`/`intro` into `∀`, `fun` and `let`, `pattern` (one occurrence, a list,
//! `*`) and `conv in`, `conv at h`, `rw`/`rewrite`, `change`, `zeta`, `unfold`, `simp only`,
//! `dsimp only`, `simp`, `delta`, `reduce`, `clear`, `apply`, `tactic =>`, `tactic' =>`, `conv' =>`, `rfl`, `skip`, `done`, `·`, `{ }`,
//! `( )`, `first`, `try`, `repeat`, `fail_if_success`, nested `conv =>` blocks, `calc` (with a
//! first step that has no proof), `rw` abstracting as the pin's `kabstract`, and goal display
//! through `trace_state`; then failures the pin reports and transparency boundaries.
//!
//! The original fixture set was run through pinned `lean` v4.32.0 with the same header
//! (2026-10-24). Every test compares its programs with the pinned binary when it is present.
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
        .filter(|lib| lib.join("Init/Conv.olean").is_file());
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
        "fln-conv-mode-{label}-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos(),
    ));
    std::fs::create_dir(&path).unwrap();
    path
}

/// The pinned `lean`'s stdout and exit code on `name` in `root`, when the binary is present.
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

/// Each program the pin accepts, run as `name`: the pin's output, which ours must equal.
#[test]
fn conv_mode_runs_as_the_pin_does() {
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

/// Conv failures the pin reports: the pin's exit 1 and its error, which this engine refuses with,
/// typed, in the pin's words (without the expression or goals the pin appends).
#[test]
fn conv_failures_are_refused_as_the_pin_reports_them() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace("refused");
    for (name, program, message) in REFUSED {
        std::fs::write(root.join(name), program).unwrap();
        if let Some((code, stdout)) = pinned(&lib, &root, name) {
            assert_eq!(code, 1, "{name}: the pin moved: {stdout}");
            assert!(
                stdout.contains(&format!("error: {message}")),
                "{name}: the pin moved: {stdout}"
            );
        }
        let (code, stdout, stderr) = ours(&lib, &root, name);
        assert_eq!(code, 1, "{name}: {stdout}{stderr}");
        assert!(
            stdout.trim_end().ends_with(&format!(": error: {message}")),
            "{name}: {stdout}{stderr}"
        );
        assert!(stdout.starts_with(&format!("{name}:")), "{stdout}");
        assert!(stderr.is_empty(), "{name}: {stderr}");
    }
}

/// `Conv.evalReduce` is `Meta.reduce` at the current transparency, with its
/// default omission of type, proof and implicit arguments. Traces distinguish
/// full recursive reduction from `whnf`, a no-op, or `#reduce`'s stronger mode.
#[test]
fn conv_reduce_normalizes_with_the_reference_transparency_and_traversal() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace("reduce");
    for (name, program, expected) in REDUCE_ACCEPTED {
        std::fs::write(root.join(name), program).unwrap();
        if let Some((code, stdout)) = pinned(&lib, &root, name) {
            assert_eq!(
                (code, stdout.as_str()),
                (0, *expected),
                "{name}: the pin moved"
            );
        }
        let (code, stdout, stderr) = ours(&lib, &root, name);
        assert_eq!(code, 0, "{name}: {stdout}{stderr}");
        assert_eq!(stdout, *expected, "{name}: {stderr}");
        assert!(stderr.is_empty(), "{name}: {stderr}");
    }
}

#[test]
fn conv_reduce_cannot_expose_opaque_bodies_or_turn_false_goals_into_proofs() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace("reduce-refused");
    for (name, program) in REDUCE_REFUSED {
        std::fs::write(root.join(name), program).unwrap();
        if let Some((code, stdout)) = pinned(&lib, &root, name) {
            assert_eq!(code, 1, "{name}: the pin moved: {stdout}");
            assert!(stdout.contains("unsolved goals"), "{name}: {stdout}");
        }
        let (code, stdout, stderr) = ours(&lib, &root, name);
        assert_eq!(code, 1, "{name}: {stdout}{stderr}");
        assert!(
            stdout
                .trim_end()
                .ends_with(": error: proof script left 1 unsolved goals"),
            "{name}: {stdout}{stderr}"
        );
        assert!(stdout.starts_with(&format!("{name}:")), "{stdout}");
        assert!(stderr.is_empty(), "{name}: {stderr}");
    }
}

/// `Conv.evalDelta` uses `deltaExpand`, then `changeLhs`: selected definitions
/// unfold recursively, whereas a selected opaque/theorem or an absent occurrence
/// is a successful no-op. Trace output distinguishes that result from `unfold`
/// or a tactic that ignores its selection; every program is judged by the pin.
#[test]
fn conv_delta_uses_selected_bodies_with_reference_semantics() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace("delta");
    for (name, program, expected) in DELTA_ACCEPTED {
        std::fs::write(root.join(name), program).unwrap();
        if let Some((code, stdout)) = pinned(&lib, &root, name) {
            assert_eq!(
                (code, stdout.as_str()),
                (0, *expected),
                "{name}: the pin moved"
            );
        }
        let (code, stdout, stderr) = ours(&lib, &root, name);
        assert_eq!(code, 0, "{name}: {stdout}{stderr}");
        assert_eq!(stdout, *expected, "{name}: {stderr}");
    }
}

#[test]
fn conv_delta_cannot_expose_opaque_values_or_ignore_unknown_names() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace("delta-refused");
    for (name, program, pin_message, native_message) in DELTA_REFUSED {
        std::fs::write(root.join(name), program).unwrap();
        if let Some((code, stdout)) = pinned(&lib, &root, name) {
            assert_eq!(code, 1, "{name}: the pin moved: {stdout}");
            assert!(stdout.contains(pin_message), "{name}: {stdout}");
        }
        let (code, stdout, stderr) = ours(&lib, &root, name);
        assert_eq!(code, 1, "{name}: {stdout}{stderr}");
        assert!(
            stdout.contains(": error") && stdout.contains(native_message),
            "{name}: {stdout}{stderr}"
        );
        assert!(stdout.starts_with(&format!("{name}:")), "{stdout}");
        assert!(stderr.is_empty(), "{name}: {stderr}");
    }
}

/// Conv `rw` selects and abstracts occurrences as `rw` does, by the pin's `kabstract` (conv
/// `rewrite` is the same `MVarId.rewrite`, vendored Lean/Meta/Tactic/Rewrite.lean:47): every
/// instance at reducible transparency with offsets, and no instance the pin does not find. Each
/// program the pin rejects, with its error, is refused here with this engine's typed reason.
#[test]
fn conv_rewrite_abstracts_as_the_pins_kabstract() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace("kabstract");
    for (name, program, pin_error, reason) in REWRITE_REFUSED {
        std::fs::write(root.join(name), program).unwrap();
        if let Some((code, stdout)) = pinned(&lib, &root, name) {
            assert_eq!(code, 1, "{name}: the pin moved: {stdout}");
            assert!(
                stdout.contains(&format!("error: {pin_error}")),
                "{name}: the pin moved: {stdout}"
            );
        }
        let (code, stdout, stderr) = ours(&lib, &root, name);
        assert_eq!(code, 1, "{name}: {stdout}{stderr}");
        assert!(
            stdout.trim_end().ends_with(&format!(": error: {reason}")),
            "{name}: {stdout}{stderr}"
        );
        assert!(stdout.starts_with(&format!("{name}:")), "{stdout}");
        assert!(stderr.is_empty(), "{name}: {stderr}");
    }
}

/// `(name, program, the pin's error, this engine's reason)`. `AllInstances`: the pin abstracts
/// `f (Nat.succ n)` with `f (n + 1)` (offsets), so the conv block closes the goal and `sorry`
/// has none; abstracting only exact copies would leave a goal for `sorry` and accept.
const REWRITE_REFUSED: &[(&str, &str, &str, &str)] = &[
    (
        "AllInstances.lean",
        r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
import Init.SimpLemmas
import Init.NotationExtra
example (f : Nat → Nat) (n : Nat) (h : f (n + 1) = 0) : f (Nat.succ n) + f (n + 1) = 0 := by
  conv =>
    lhs
    rw [h]
  sorry
"#,
        "No goals to be solved",
        "No goals to be solved",
    ),
    (
        "NoOffsetInstance.lean",
        r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
import Init.SimpLemmas
import Init.NotationExtra
example (f : Nat → Nat) (n : Nat) (h : f n = 0) : f (n + 0) = 0 := by
  conv => lhs; rw [h]
"#,
        "Tactic `rewrite` failed: Did not find an occurrence of the pattern",
        "rewrite found no matching occurrence in the goal",
    ),
    (
        "LocalOnly.lean",
        r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
import Init.SimpLemmas
import Init.NotationExtra
example (m n : Nat) (h : m = n) : m + 0 = n := by
  conv => lhs; rw [h]
"#,
        "unsolved goals",
        "proof script left 1 unsolved goals",
    ),
];

const REDUCE: &str = r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
import Init.SimpLemmas
import Init.NotationExtra

example : (fun n : Nat => n) 7 = 7 := by
  conv =>
    lhs
    reduce
"#;

const REDUCE_ACCEPTED: &[(&str, &str, &str)] = &[
    ("Reduce.lean", REDUCE, ""),
    (
        "ReduceArguments.lean",
        r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
def wrap (n : Nat) : Nat := n
structure Cell where
  value : Nat
def select : Nat -> Nat
  | .zero => 2
  | .succ _ => 5
example (f : Nat -> Nat) : f (wrap ((fun n : Nat => n) (Nat.add 2 3))) = f 5 := by
  conv => lhs; reduce; trace_state
example (f : Nat -> Nat) : f (let n := wrap 7; n) = f 7 := by
  conv => lhs; reduce; trace_state
example (f : Nat -> Nat) : f ((Cell.mk (wrap 9)).value) = f 9 := by
  conv => lhs; reduce; trace_state
example (f : Nat -> Nat) : f (select 3) = f 5 := by
  conv => lhs; reduce; trace_state
"#,
        "f : Nat → Nat\n| f 5\nf : Nat → Nat\n| f 7\nf : Nat → Nat\n| f 9\nf : Nat → Nat\n| f 5\n",
    ),
    (
        "ReduceBinders.lean",
        r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
def wrap.{u} {A : Sort u} (a : A) : A := a
example : (fun n : Nat => wrap (Nat.add n 0)) = (fun n : Nat => n) := by
  conv => lhs; reduce; trace_state
example {A : Nat -> Type} (n : Nat) (x : A n) (f : (i : Nat) -> A i -> Nat) :
    f (wrap n) (id x) = f n x := by
  conv =>
    lhs
    reduce
    tactic => with_reducible exact Eq.refl (f n x)
example (f : Nat -> Nat) (n m : Nat) (h : f (wrap n) = m) : f n = m := by
  conv at h => lhs; reduce
  exact h
axiom indexed {n : Nat} (x : Nat) : Nat
example : @indexed (wrap 1) (wrap 2) = @indexed (wrap 1) 2 := by
  conv =>
    lhs
    reduce
    tactic => with_reducible exact Eq.refl (@indexed (wrap 1) 2)
"#,
        "| fun n => n\n",
    ),
    (
        "ReduceTransparency.lean",
        r#"prelude
import Init.Conv
def hidden : Nat := 4
attribute [irreducible] hidden
opaque sealed : Nat := 7
def wrap.{u} {A : Sort u} (a : A) : A := a
example : hidden = hidden := by
  conv => lhs; reduce; trace_state
example : hidden = 4 := by
  with_unfolding_all conv => lhs; reduce; trace_state
example : sealed = sealed := by
  conv => lhs; reduce; trace_state
example (P : Prop) (h : P) : wrap h = h := by
  conv => lhs; reduce; trace_state
"#,
        // The proof lhs is `⋯`: the pin prints it beneath the proposition `wrap h = ?rhs`.
        "| hidden\n| 4\n| sealed\nP : Prop\nh : P\n| ⋯\n",
    ),
];

const REDUCE_REFUSED: &[(&str, &str)] = &[
    (
        // `reduce` keeps the type `wrap A` (`evalReduce` calls `Meta.reduce` with
        // `skipTypes := true`, vendored `Meta/Reduce.lean:16-20`), so conv's closing `rfl`
        // leaves `wrap A = A` unsolved (measured against the pinned `lean`, 2026-12-10: exit 1,
        // `unsolved goals`).
        "ReduceTypeArgument.lean",
        r#"prelude
import Init.Conv
def wrap.{u} {A : Sort u} (a : A) : A := a
example (A : Type) : wrap A = A := by
  conv => lhs; reduce; trace_state
"#,
    ),
    (
        "ReduceIrreducible.lean",
        r#"prelude
import Init.Conv
def hidden : Nat := 4
attribute [irreducible] hidden
example : hidden = 4 := by conv => lhs; reduce
"#,
    ),
    (
        "ReduceOpaque.lean",
        r#"prelude
import Init.Conv
opaque sealed : Nat := 7
example : sealed = 7 := by with_unfolding_all conv => lhs; reduce
"#,
    ),
    (
        "ReduceFalse.lean",
        r#"prelude
import Init.Conv
def wrap (n : Nat) : Nat := n
example (f : Nat -> Nat) : f (wrap 5) = f 6 := by conv => lhs; reduce
"#,
    ),
];

const DELTA_ACCEPTED: &[(&str, &str, &str)] = &[
    (
        "Delta.lean",
        r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
def double (n : Nat) : Nat := n + n
example (a : Nat) : double a = a + a := by
  conv =>
    lhs
    delta double
"#,
        "",
    ),
    (
        "DeltaSelection.lean",
        r#"prelude
import Init.Conv
def wrap.{u} {α : Sort u} (a : α) : α := a
def alias.{u} {α : Sort u} (a : α) : α := wrap a
example (n : Nat) : alias n = n := by
  conv =>
    lhs
    delta wrap alias
    trace_state
example (α : Type) : wrap α = α := by
  conv =>
    lhs
    delta wrap
example (p : Prop) : wrap p = p := by
  conv =>
    lhs
    delta wrap
"#,
        "n : Nat\n| n\n",
    ),
    (
        "DeltaBinders.lean",
        r#"prelude
import Init.Conv
def wrap (n : Nat) : Nat := n
example : (fun n : Nat => wrap (wrap n)) = (fun n : Nat => n) := by
  conv =>
    lhs
    ext n
    delta wrap
    trace_state
example (n m : Nat) (h : wrap n = m) : n = m := by
  conv at h =>
    lhs
    delta wrap
  exact h
example : ∀ n : Nat, wrap n = n := by
  conv => delta wrap
  intro n
  rfl
"#,
        "n : Nat\n| n\n",
    ),
    (
        "DeltaUnchanged.lean",
        r#"prelude
import Init.Conv
opaque sealed : Nat := 7
theorem witnessed : True := True.intro
example : sealed = sealed := by
  conv =>
    lhs
    delta sealed
    trace_state
example : witnessed = witnessed := by
  conv =>
    lhs
    delta witnessed
    trace_state
example (n : Nat) : n = n := by
  conv =>
    lhs
    delta Nat Nat.succ
"#,
        "| sealed\n| witnessed\n",
    ),
    (
        "DeltaIrreducible.lean",
        r#"prelude
import Init.Conv
@[irreducible] def hidden (n : Nat) : Nat := n
example (n : Nat) : hidden n = n := by
  conv =>
    lhs
    delta hidden
    trace_state
namespace DeltaNames
def wrapped (n : Nat) : Nat := n
example (n : Nat) : wrapped n = n := by
  conv => delta wrapped
example (wrapped : Nat) : DeltaNames.wrapped wrapped = wrapped := by
  conv => delta wrapped
end DeltaNames
open DeltaNames
example (n : Nat) : wrapped n = n := by
  conv => delta wrapped
example (wrapped : Nat) : DeltaNames.wrapped wrapped = wrapped := by
  conv => delta wrapped
example (hidden : Nat) : _root_.hidden hidden = hidden := by
  conv => delta _root_.hidden
"#,
        "n : Nat\n| n\n",
    ),
];

const DELTA_REFUSED: &[(&str, &str, &str, &str)] = &[
    (
        "DeltaOpaque.lean",
        r#"prelude
import Init.Conv
opaque sealed : Nat := 7
example : sealed = 7 := by
  conv =>
    lhs
    delta sealed
"#,
        "unsolved goals",
        "proof script left 1 unsolved goals",
    ),
    (
        "DeltaUnknown.lean",
        r#"prelude
import Init.Conv
def wrapped (n : Nat) : Nat := n
example (n : Nat) : wrapped n = n := by
  conv => delta wrapped missingDefinition
"#,
        "Unknown constant `missingDefinition`",
        "Unknown identifier `missingDefinition`",
    ),
];

const ACCEPTED: &[(&str, &str, &str)] = &[
    (
        "Lhs.lean",
        r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
import Init.SimpLemmas
import Init.NotationExtra
example (x y : Nat) (h : x = y) : x + 0 = y + 0 := by
  conv =>
    lhs
    trace_state
    rw [h]
"#,
        r#"x y : Nat
h : x = y
| x + 0
"#,
    ),
    (
        "Congr.lean",
        r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
import Init.SimpLemmas
import Init.NotationExtra
theorem congr_good {x y : Nat} : x + y = y + x := by
  have I : True := True.intro
  conv =>
    congr
    trace_state
    . rw [Nat.add_comm]
    . rfl
"#,
        r#"case a
x y : Nat
I : True
| x + y

case a
x y : Nat
I : True
| y + x
"#,
    ),
    (
        "AtIntro.lean",
        r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
import Init.SimpLemmas
import Init.NotationExtra
theorem ex1 : a * 2 = 2 * a := by
  have h : ∀ (a b : Nat), a * b = a * b := by
    intros; rfl
  conv at h =>
    intro a b; lhs; rw [Nat.mul_comm]
  trace_state
  exact h 2 a

theorem ex2 : a * 2 = 2 * a := by
  have h : (fun x y => x * y) = Nat.mul := by
    rfl
  conv at h =>
    lhs; intro x y; rw [Nat.mul_comm]
  trace_state
  exact congrFun (congrFun h 2) a
"#,
        r#"a : Nat
h : ∀ (a b : Nat), b * a = a * b
⊢ a * 2 = 2 * a
a : Nat
h : (fun x y => y * x) = Nat.mul
⊢ a * 2 = 2 * a
"#,
    ),
    (
        "Funext.lean",
        r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
import Init.SimpLemmas
import Init.NotationExtra
example : (fun (u : Nat) => u + 0) = id := by
  conv =>
    lhs
    intro u
    trace_state
    change u
  rfl

example (a b : Nat) (h : a = b) : (fun x : Nat => x + a) = (fun x => x + b) := by
  conv =>
    lhs
    ext y
    trace_state
    rw [h]
"#,
        r#"u : Nat
| u + 0
a b : Nat
h : a = b
y : Nat
| y + a
"#,
    ),
    (
        "Forall.lean",
        r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
import Init.SimpLemmas
import Init.NotationExtra
example (P : Nat → Prop) (q : Prop) (h : ∀ n, P n = q) (hq : q) :
    ∀ n, P n := by
  conv => enter [n]; rw [h]
  trace_state
  exact fun _ => hq

example (p : Prop) (P : p → Prop) (q : Prop) (h : ∀ n, P n = q) (hq : q) :
    ∀ n, P n := by
  conv => enter [n]; rw [h]
  trace_state
  exact fun _ => hq

example (p q : Prop) (h : p = q) (hq : q) : ∀ x : Nat, x = x → p := by
  conv =>
    ext x hx
    trace_state
    rw [h]
  intro _ _
  exact hq
"#,
        r#"P : Nat → Prop
q : Prop
h : ∀ (n : Nat), P n = q
hq : q
⊢ ∀ (n : Nat), q
p : Prop
P : p → Prop
q : Prop
h : ∀ (n : p), P n = q
hq : q
⊢ p → q
p q : Prop
h : p = q
hq : q
x : Nat
hx : x = x
| p
"#,
    ),
    (
        "Implies.lean",
        r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
import Init.SimpLemmas
import Init.NotationExtra
example (p₁ p₂ q : Prop) (h : p₁ ↔ p₂) : (p₁ → q) ↔ (p₂ → q) := by
  conv => enter [1, 1]
  conv =>
    enter [1, 1]
    trace_state
    rw [h]

example (p q₁ q₂ : Prop) (h : q₁ ↔ q₂) : (p → q₁) ↔ (p → q₂) := by
  conv => enter [1, 2]
  conv =>
    enter [1, 2]
    rw [h]

example (p q : Prop) (h : p = q) : (p → p) = (q → q) := by
  conv =>
    lhs
    congr
    trace_state
    · rw [h]
    · rw [h]
"#,
        r#"p₁ p₂ q : Prop
h : p₁ ↔ p₂
| p₁
case h₁
p q : Prop
h : p = q
| p

case h₂
p q : Prop
h : p = q
| p
"#,
    ),
    (
        "DependentPi.lean",
        r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
import Init.SimpLemmas
import Init.NotationExtra
example : ∀ (i : Nat) (h : i < 10), (⟨i, h⟩ : Fin 10).val = i := by
  conv =>
    enter [2,1]
    trace_state
  conv =>
    enter [2,2]
    trace_state
  intro i h
  rfl
"#,
        r#"i✝ : Nat
| i✝ < 10
a✝¹ : Nat
a✝ : a✝¹ < 10
| ↑⟨a✝¹, ⋯⟩ = a✝¹
"#,
    ),
    (
        "Explicit.lean",
        r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
import Init.SimpLemmas
import Init.NotationExtra
example (f : {_ : Nat} → Nat → Nat) (h : n = n') : @f n m = @f n' m := by
  conv =>
    enter [1, @1]
    rw [h]

example (f : {_ : Nat} → Nat → Nat) (h : m = m') : @f n m = @f n m' := by
  conv =>
    enter [1, @2]
    rw [h]

example (a b : Nat) (h : b = a) : a + b = a + a := by
  conv =>
    enter [-2, -1]
    trace_state
    rw [h]
"#,
        r#"a b : Nat
h : b = a
| b
"#,
    ),
    (
        "OverApplied.lean",
        r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
import Init.SimpLemmas
import Init.NotationExtra
example (a b : Nat) (g : {α : Type} → α → α) (f : Nat → Nat) (h : a = b) : g f a = g f b := by
  conv =>
    lhs
    congr
    trace_state
    · rfl
    · rw [h]

example (a b : Nat) (g : {α : Type} → α → α) (f : Nat → Nat) (h : a = b) : g f a = g f b := by
  conv =>
    conv => enter [1,2]; trace_state
    conv => enter [1,1]; trace_state
    conv => enter [1,@3]; trace_state
    conv => fail_if_success enter [1,@1]
    rw [h]
"#,
        r#"case a
a b : Nat
g : {α : Type} → α → α
f : Nat → Nat
h : a = b
| f

case a
a b : Nat
g : {α : Type} → α → α
f : Nat → Nat
h : a = b
| a
a b : Nat
g : {α : Type} → α → α
f : Nat → Nat
h : a = b
| a
a b : Nat
g : {α : Type} → α → α
f : Nat → Nat
h : a = b
| f
a b : Nat
g : {α : Type} → α → α
f : Nat → Nat
h : a = b
| a
"#,
    ),
    (
        "Repeat.lean",
        r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
import Init.SimpLemmas
import Init.NotationExtra
example : (fun x y => (0 + x) + (0 + y)) = Nat.add := by
  conv =>
    lhs
    intro x y
    repeat rw [Nat.zero_add]
    trace_state
  rfl
"#,
        r#"x y : Nat
| x + y
"#,
    ),
    (
        "PatternBinders.lean",
        r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
import Init.SimpLemmas
import Init.NotationExtra
def test : (fun x : Nat => id (id x)) = fun x => x := by
  conv in (id _) =>
    trace_state
    simp

def f (x : Nat) := x

def test2 : (fun x => f x)
           =
           (fun x : Nat =>
             have foo := fun y => id (id y)
             foo x) := by
  conv =>
    pattern (id _)
    trace_state
    simp
    trace_state
  rfl
"#,
        r#"x : Nat
| id (id x)
PatternBinders.lean:6:0: warning: Definition `test` is a proposition; use `theorem` instead of `def`

Note: This linter can be disabled with `set_option linter.defProp false`
x y : Nat
| id (id y)
x y : Nat
| y
PatternBinders.lean:13:0: warning: Definition `test2` is a proposition; use `theorem` instead of `def`

Note: This linter can be disabled with `set_option linter.defProp false`
"#,
    ),
    (
        "Occurrences.lean",
        r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
import Init.SimpLemmas
import Init.NotationExtra
example (a b : Nat) : a + a = b := by
  conv =>
    pattern (occs := *) a
    trace_state
  sorry

example (a b : Nat) : a + a + a = b + b + b := by
  conv =>
    pattern (occs := 1 2 3) a
    trace_state
  sorry

example (a b : Nat) (h : a = b) : a + a + a = b + b + b := by
  conv =>
    pattern (occs := 3 1) a
    trace_state
    rw [h]
  trace_state
  rw [h]
"#,
        r#"a b : Nat
| a
Occurrences.lean:6:0: warning: declaration uses `sorry`
a b : Nat
| a

a b : Nat
| a

a b : Nat
| a
Occurrences.lean:12:0: warning: declaration uses `sorry`
a b : Nat
h : a = b
| a

a b : Nat
h : a = b
| a
a b : Nat
h : a = b
⊢ a + a + b = b + b + b
"#,
    ),
    (
        "ConvIn.lean",
        r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
import Init.SimpLemmas
import Init.NotationExtra
example (a b c : Nat) (h : a = b) : c + a = c + b := by
  conv in a => rw [h]

example (a b c : Nat) (h : a = b) (h2 : c + a = 0) : c + b = 0 := by
  conv at h2 in a => rw [h]
  trace_state
  exact h2
"#,
        r#"a b c : Nat
h : a = b
h2 : c + b = 0
⊢ c + b = 0
"#,
    ),
    (
        "Lets.lean",
        r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
import Init.SimpLemmas
import Init.NotationExtra
def g (n : Nat) := n + 1

example (k : Nat) (h : let x := 10; g x = k) : 11 = k := by
  have : g 10 = 11 := rfl
  conv at h => zeta; rw [this]
  trace_state
  exact h

example (k y : Nat) (h : let x := y; g (0+x) = k) : g y = k := by
  conv at h => ext x; lhs; arg 1; rw [Nat.zero_add]
  trace_state
  exact h

example (f : Nat → Nat) (y : Nat) (h : let x := y; let z := y + 1; f (0+x) = 0+z) : f y = y + 1 := by
  conv at h => enter [x, z, 1, 1]; rw [Nat.zero_add]
  conv at h => enter [x, z, 2]; rw [Nat.zero_add]
  trace_state
  exact h
"#,
        r#"k : Nat
h : 11 = k
this : g 10 = 11
⊢ 11 = k
k y : Nat
h :
  let x := y;
  g x = k
⊢ g y = k
f : Nat → Nat
y : Nat
h :
  let x := y;
  let z := y + 1;
  f x = z
⊢ f y = y + 1
"#,
    ),
    (
        "Clear.lean",
        r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
import Init.SimpLemmas
import Init.NotationExtra
example (α : Type) (x y z : α) (h₁ : x = y) (h₂ : y = z) : x = y ∧ y = z := by
  conv =>
    clear h₁
    trace_state
    lhs
    clear h₂
    trace_state
  trace_state
  exact And.intro h₁ h₂

example (α : Type) (x y z : α) (h₁ : x = y) (h₂ : y = z) : x = y ∧ y = z := by
  conv =>
    rhs
    clear x h₁
    trace_state
    rhs
    clear h₂ y
    trace_state
  exact And.intro h₁ h₂
"#,
        r#"α : Type
x y z : α
h₂ : y = z
| x = y ∧ y = z
α : Type
x y z : α
| x = y
α : Type
x y z : α
h₁ : x = y
h₂ : y = z
⊢ x = y ∧ y = z
α : Type
y z : α
h₂ : y = z
| y = z
α : Type
z : α
| z
"#,
    ),
    (
        "Navigation.lean",
        r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
import Init.SimpLemmas
import Init.NotationExtra
def double (n : Nat) : Nat := n + n

example (f g : Nat → Nat → Nat) (a : Nat) (h : f = g) : f a a = g a a := by
  conv =>
    lhs
    arg 0
    trace_state
    rw [h]

example (f : Nat → Nat → Nat) (a b : Nat) (h : a = b) : f a b = f b b := by
  conv =>
    lhs
    fun
    trace_state
    arg 1
    rw [h]

example (a : Nat) : double a = a + a := by
  conv =>
    lhs
    unfold double
    trace_state

example (a b : Nat) (h : a = b) : (let x := a; x + 1) = b + 1 := by
  conv =>
    lhs
    zeta
    trace_state
    rw [h]
"#,
        r#"f g : Nat → Nat → Nat
a : Nat
h : f = g
| f
f : Nat → Nat → Nat
a b : Nat
h : a = b
| f a
a : Nat
| a + a
a b : Nat
h : a = b
| a + 1
"#,
    ),
    (
        "Combinators.lean",
        r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
import Init.SimpLemmas
import Init.NotationExtra
example (a b : Nat) (h : a = b) : a + 0 = b := by
  conv =>
    lhs
    first
      | rw [Nat.zero_add]
      | rw [Nat.add_zero]
    trace_state
  exact h

example (a b : Nat) (h : a = b) : a = b := by
  conv =>
    try rw [Nat.zero_add]
    rw [h]

example (a b : Nat) (h : a = b) : a + b = b + b := by
  conv =>
    lhs
    { arg 1
      rw [h] }
  trace_state

example (a b : Nat) (h : a = b) : a + b = b + b := by
  conv =>
    (lhs; arg 1)
    rw [h]
"#,
        r#"a b : Nat
h : a = b
| a

"#,
    ),
    (
        "Nested.lean",
        r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
import Init.SimpLemmas
import Init.NotationExtra
example (a b : Nat) (h : a = b) : (a + 0) + 0 = b := by
  conv =>
    lhs
    conv =>
      arg 1
      rw [Nat.add_zero]
    trace_state
    rw [Nat.add_zero, h]

def twice : Nat → Nat := fun n => 2*n

def foo1 : (fun x : Nat => id (twice (id x))) = twice := by
  conv in (id _) =>
    trace_state
    conv =>
      enter [1,1]
      trace_state
      simp
      trace_state
    trace_state
  rfl
"#,
        r#"a b : Nat
h : a = b
| a + 0
x : Nat
| id (twice (id x))
x : Nat
| id x
x : Nat
| x
x : Nat
| id (twice x)
Nested.lean:17:0: warning: Definition `foo1` is a proposition; use `theorem` instead of `def`

Note: This linter can be disabled with `set_option linter.defProp false`
"#,
    ),
    (
        "Tactic.lean",
        r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
import Init.SimpLemmas
import Init.NotationExtra
example (a b : Nat) (h : b = a) : a + 0 = b := by
  conv =>
    lhs
    apply Nat.add_zero
  exact h.symm

example (a b : Nat) (h : a = b) : a + 0 = b := by
  conv =>
    lhs
    tactic => exact Nat.add_zero a
  exact h

axiom div_self (x : Nat) : x ≠ 0 → x / x = 1

example (h : x ≠ 0) : x / x + x = x.succ := by
  conv =>
    lhs
    arg 1
    rw [div_self]
    rfl
    tactic => assumption
    done
  show 1 + x = x.succ
  rw [Nat.succ_add, Nat.zero_add]
"#,
        r#""#,
    ),
    (
        "Simp.lean",
        r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
import Init.SimpLemmas
import Init.NotationExtra
def double (n : Nat) : Nat := n + n

example (a : Nat) : 0 + a = a := by
  conv =>
    lhs
    simp only [Nat.zero_add]
    trace_state

example (a : Nat) : double a = a + a := by
  conv =>
    lhs
    dsimp only [double]
    trace_state

example (y : Nat) : (fun x => x + y = 0) = (fun x => False) := by
  conv =>
    conv =>
      lhs
      intro x
      rw [Nat.add_comm]
      trace_state
    trace_state
  trace_state
  sorry
"#,
        r#"a : Nat
| a
a : Nat
| a + a
y x : Nat
| y + x = 0
y : Nat
| (fun x => y + x = 0) = fun x => False
y : Nat
⊢ (fun x => y + x = 0) = fun x => False
Simp.lean:20:0: warning: declaration uses `sorry`
"#,
    ),
    (
        "Calc.lean",
        r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
import Init.SimpLemmas
import Init.NotationExtra
example (P : Nat → Prop) (h : P 4) : P ((1 + 1) + 2) := by
  conv => arg 1; calc
    (1 + 1) + 2
    _ = 2 + 2 := by simp
    _ = 4 := by simp
  exact h

example (a b c : Nat) (h1 : a = b) (h2 : b = c) (P : Nat → Prop) (h : P c) : P a := by
  conv =>
    arg 1
    calc a = b := h1
      _ = c := h2
  exact h

example (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c :=
  calc a
    _ = b := h1
    _ = c := h2
"#,
        r#""#,
    ),
    (
        "Kabstract.lean",
        r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
import Init.SimpLemmas
import Init.NotationExtra
example (f : Nat → Nat) (n : Nat) (h : f (n + 1) = 0) : f (Nat.succ n) + f (n + 1) = 0 := by
  conv =>
    lhs
    rw [h]
    trace_state

example (h : (2:Nat) = 3) : (2:Nat) + 2 = 3 + 3 := by
  conv => lhs; rw [h]

example (a b : Nat) (h : a = b) : a + a = b + b := by
  conv => lhs; rw [h]

example (f : Nat → Nat) (h : f 6 = 0) : f (5 + 1) = 0 := by
  conv => lhs; rw [h]

example (a : Nat) : (a = a) = True := by
  conv => lhs; simp only []
"#,
        r#"f : Nat → Nat
n : Nat
h : f (n + 1) = 0
| 0 + 0
"#,
    ),
];

const REFUSED: &[(&str, &str, &str)] = &[
    (
        "ArgBounds.lean",
        r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
import Init.SimpLemmas
import Init.NotationExtra
example (a b : Nat) (h : a = b) : a + b = b + b := by
  conv =>
    lhs
    arg 3
"#,
        r#"invalid `arg` tactic, application has 2 explicit argument(s) but the index is out of bounds"#,
    ),
    (
        "PatternMissing.lean",
        r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
import Init.SimpLemmas
import Init.NotationExtra
example (a b : Nat) : a + b = b + b := by
  conv =>
    pattern (b + a)
"#,
        r#"`pattern` conv tactic failed, pattern was not found"#,
    ),
    (
        "Unsolved.lean",
        r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
import Init.SimpLemmas
import Init.NotationExtra
axiom div_self (x : Nat) : x ≠ 0 → x / x = 1

example (x : Nat) : x / x = 1 := by
  conv =>
    lhs
    rw [div_self]
"#,
        r#"Tactic `conv` failed: There are unsolved goals"#,
    ),
    (
        "CongrLeaf.lean",
        r#"prelude
import Init.Conv
import Init.Data.Nat.Basic
import Init.SimpLemmas
import Init.NotationExtra
example (a : Nat) : a = a := by
  conv =>
    lhs
    congr
"#,
        r#"invalid `congr` conv tactic, application or implication expected"#,
    ),
];

/// Goal combinators share the ordinary tactic controller: each maps only the original
/// frontier, keeps siblings outside focus, and participates in transactional alternatives.
/// The pinned binary judges each program again whenever it is installed.
#[test]
fn conv_goal_combinators_preserve_frontiers_and_rollback() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace("goal-controls");
    for (name, body) in GOAL_CONTROL_ACCEPTED {
        std::fs::write(root.join(name), format!("{GOAL_CONTROL_HEADER}{body}")).unwrap();
        if let Some((code, stdout)) = pinned(&lib, &root, name) {
            assert_eq!((code, stdout.as_str()), (0, ""), "{name}: {stdout}");
        }
        let (code, stdout, stderr) = ours(&lib, &root, name);
        assert_eq!(code, 0, "{name}: {stdout}{stderr}");
        assert_eq!(stdout, "", "{name}: {stderr}");
    }
}

/// Selecting and renaming a case retains the conversion annotation, while clearing its
/// case tag as the ordinary strict case tactic does.
#[test]
fn conv_cases_keep_goal_names_and_renamed_binder_displays() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace("case-display");
    let name = "CaseDisplay.lean";
    std::fs::write(
        root.join(name),
        format!("{GOAL_CONTROL_HEADER}{GOAL_CONTROL_DISPLAY}"),
    )
    .unwrap();
    let expected = pinned(&lib, &root, name);
    if let Some((code, stdout)) = &expected {
        assert_eq!(*code, 0, "{name}: {stdout}");
    }
    let (code, stdout, stderr) = ours(&lib, &root, name);
    assert_eq!(code, 0, "{name}: {stdout}{stderr}");
    assert!(stdout.contains("case a\n"), "{stdout}");
    assert!(stdout.contains("n : Nat\n"), "{stdout}");
    assert!(stdout.contains("| P n\n"), "{stdout}");
    if let Some((_, expected)) = expected {
        assert_eq!(stdout, expected, "{name}: {stderr}");
    }
}

/// Failure in one mapped goal fails the combinator; strict cases cannot discard side
/// obligations, and a failed rewrite cannot turn an unproved equality into a theorem.
#[test]
fn conv_goal_combinators_preserve_failures_and_obligations() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace("goal-controls-refused");
    for (name, body, native_message) in GOAL_CONTROL_REFUSED {
        std::fs::write(root.join(name), format!("{GOAL_CONTROL_HEADER}{body}")).unwrap();
        if let Some((code, stdout)) = pinned(&lib, &root, name) {
            assert_eq!(code, 1, "{name}: the pin accepted: {stdout}");
        }
        let (code, stdout, stderr) = ours(&lib, &root, name);
        assert_eq!(code, 1, "{name}: {stdout}{stderr}");
        assert!(
            stdout.contains(": error") && stdout.contains(native_message),
            "{name}: {stdout}{stderr}"
        );
        assert!(stdout.starts_with(&format!("{name}:")), "{stdout}");
        assert!(stderr.is_empty(), "{name}: {stderr}");
        assert!(
            !stdout.contains("unsupported tactic") && !stdout.contains("parse refused"),
            "{name}: {stdout}"
        );
    }
}

const GOAL_CONTROL_HEADER: &str =
    "prelude\nimport Init.Conv\nimport Init.Data.Nat.Basic\nimport Init.SimpLemmas\n";

const GOAL_CONTROL_ACCEPTED: &[(&str, &str)] = &[
    (
        "AnyGoalsAndCases.lean",
        r#"theorem ordinary_any (P Q : Prop) (hP : P) (hQ : Q) : P ∧ Q := by
  constructor
  any_goals exact hP
  exact hQ

theorem ordinary_any_rollback (P Q : Prop) (hP : P) (hQ : Q) : P ∧ Q := by
  constructor
  any_goals (first | (exact hP; fail) | exact hQ)
  exact hP

theorem ordinary_any_frontier (P Q : Prop) (hP : P) (hQ : Q) : (P ∧ P) ∧ Q := by
  constructor
  any_goals constructor
  exact hP
  exact hP
  exact hQ

theorem ordinary_any_noop : True := by
  any_goals skip
  exact True.intro

theorem ordinary_any_empty : True := by
  exact True.intro
  fail_if_success any_goals skip

theorem conv_any (a b c d : Nat) (h : a = b) (k : c = d) : a + c = b + d := by
  conv =>
    lhs
    congr
    any_goals rw [h]
    all_goals (try rw [k])

theorem conv_any_rollback (a b c d : Nat) (h : a = b) (k : c = d) : a + c = b + d := by
  conv =>
    lhs
    congr
    any_goals (first | (rw [h]; rw [k]) | rw [k])
    rw [h]

def combine (left right : Nat) : Nat := left + right

theorem conv_case_prime (a b c d : Nat) (h : a = b) (k : c = d) : combine a c = combine b d := by
  conv =>
    lhs
    congr
    case' right => rw [k]
    case right => skip
    case left => rw [h]

theorem conv_case_prime_many (a b c d : Nat) (h : a = b) (k : c = d) : combine a c = combine b d := by
  conv =>
    lhs
    congr
    case' right | left => first | rw [h] | rw [k]
    all_goals rfl

theorem conv_case_prime_rename (P Q : Nat → Prop) (h : ∀ n, P n = Q n) (hq : ∀ n, Q n) : ∀ n, P n := by
  conv =>
    intro
    case' _ n => rw [h n]
  exact hq

theorem conv_next_rename (P Q : Nat → Prop) (h : ∀ n, P n = Q n) (hq : ∀ n, Q n) : ∀ n, P n := by
  conv =>
    intro
    next n => rw [h n]
  exact hq

theorem conv_next_frontier (a b c d : Nat) (h : a = b) (k : c = d) : a + c = b + d := by
  conv =>
    lhs
    congr
    next => rw [h]
    next => rw [k]

axiom guarded (x : Nat) : False → x = x

theorem conv_case_prime_obligation (n : Nat) (h : False) : n = n := by
  conv =>
    lhs
    case' _ => apply guarded
    tactic => exact h
"#,
    ),
    (
        "Sequence.lean",
        r#"example (a b : Nat) (h : a = b) : a + a = b + b := by
  conv =>
    lhs
    congr <;> rw [h]
"#,
    ),
    (
        "AllGoals.lean",
        r#"example (a b : Nat) (h : a = b) : a + a = b + b := by
  conv =>
    lhs
    congr
    all_goals rw [h]
"#,
    ),
    (
        "OriginalFrontier.lean",
        r#"example (a b c d : Nat) (h : a = b) (k : c = d) :
    (a + c) + (a + c) = (b + d) + (b + d) := by
  conv =>
    lhs
    congr
    all_goals congr
    all_goals (first | rw [h] | rw [k])
"#,
    ),
    (
        "SequenceSiblings.lean",
        r#"example (a b c : Nat) (h : a = b) : (a + a) + c = (b + b) + c := by
  conv =>
    lhs
    congr
    congr <;> rw [h]
"#,
    ),
    (
        "EmptyFrontier.lean",
        r#"example (a : Nat) : a = a := by
  conv =>
    lhs
    rfl <;> rw [notADeclaration]
    all_goals rw [notADeclaration]
"#,
    ),
    (
        "Focus.lean",
        r#"example (a b c d : Nat) (h : a = b) (k : c = d) : a + c = b + d := by
  conv =>
    lhs
    congr
    focus
      rw [h]
      rfl
      all_goals rw [notADeclaration]
    rw [k]
"#,
    ),
    (
        "CaseOrder.lean",
        r#"def combine (left right : Nat) : Nat := left + right
example (a b c d : Nat) (h : a = b) (k : c = d) :
    combine a c = combine b d := by
  conv =>
    lhs
    congr
    case right => rw [k]
    case left => rw [h]
"#,
    ),
    (
        "RepeatedCase.lean",
        r#"example (a b : Nat) (h : a = b) : a + a = b + b := by
  conv =>
    lhs
    congr
    case a | a => rw [h]
"#,
    ),
    (
        "CaseList.lean",
        r#"def combine (left right : Nat) : Nat := left + right
example (a b c d : Nat) (h : a = b) (k : c = d) :
    combine a c = combine b d := by
  conv =>
    lhs
    congr
    case right | left => first | rw [k] | rw [h]
"#,
    ),
    (
        "CaseReflexivity.lean",
        r#"def combine (left right : Nat) : Nat := left + right
example (a b c : Nat) (h : a = b) : combine a c = combine b c := by
  conv =>
    lhs
    congr
    case right => skip
    case left => rw [h]
"#,
    ),
    (
        "RenamedBinder.lean",
        r#"example (P Q : Nat → Prop) (h : ∀ n, P n = Q n) (hq : ∀ n, Q n) : ∀ n, P n := by
  conv =>
    intro
    case _ n => rw [h n]
  exact hq
"#,
    ),
    (
        "AllGoalsRollback.lean",
        r#"example (a b c d : Nat) (h : a = b) (k : c = d) : a + c = b + d := by
  conv =>
    lhs
    congr
    first
    | all_goals rw [h]
    | all_goals (first | rw [h] | rw [k])
"#,
    ),
    (
        "CaseRollback.lean",
        r#"def combine (left right : Nat) : Nat := left + right
example (a b c d : Nat) (h : a = b) (k : c = d) :
    combine a c = combine b d := by
  conv =>
    lhs
    congr
    first
    | (case right | left => rw [k])
    | (case left | right => first | rw [h] | rw [k])
"#,
    ),
    (
        "AllGoalsSequencePrecedence.lean",
        r#"example (a b : Nat) (h : a = b) : (a + a) + (a + a) = (b + b) + (b + b) := by
  conv =>
    lhs
    congr
    all_goals congr <;> rw [h]
"#,
    ),
    (
        "SequenceAllGoalsPrecedence.lean",
        r#"example (a b : Nat) (h : a = b) : a + a = b + b := by
  conv =>
    lhs
    congr <;> all_goals rw [h]; rfl
"#,
    ),
];

const GOAL_CONTROL_DISPLAY: &str = r#"example (a b : Nat) (h : a = b) : a + a = b + b := by
  conv =>
    lhs
    congr
    trace_state
    case a => rw [h]
    trace_state
    case a => rw [h]
example (P Q : Nat → Prop) (h : ∀ n, P n = Q n) (hq : ∀ n, Q n) : ∀ n, P n := by
  conv =>
    intro
    case _ n =>
      trace_state
      rw [h n]
  exact hq
"#;

const GOAL_CONTROL_REFUSED: &[(&str, &str, &str)] = &[
    (
        "AnyGoalsFailed.lean",
        r#"example (a b c : Nat) (h : a = b) : c = c := by
  conv =>
    lhs
    any_goals rw [h]
"#,
        "Tactic failed on all goals",
    ),
    (
        "AnyGoalsEmpty.lean",
        r#"example (a : Nat) : a = a := by
  conv =>
    lhs
    rfl
    any_goals skip
"#,
        "Tactic failed on all goals",
    ),
    (
        "CasePrimeMissing.lean",
        r#"example (a : Nat) : a = a := by
  conv =>
    lhs
    case' absent => skip
"#,
        "Case tag `absent` not found.",
    ),
    (
        "CasePrimeObligation.lean",
        r#"axiom guarded (x : Nat) : False → x = x
example (a : Nat) : a = a := by
  conv =>
    lhs
    case' _ => apply guarded
"#,
        "There are unsolved goals",
    ),
    (
        "NextObligation.lean",
        r#"axiom guarded (x : Nat) : False → x = x
example (a : Nat) : a = a := by
  conv =>
    lhs
    next => apply guarded
"#,
        "apply conclusion does not match the goal",
    ),
    (
        "NextNames.lean",
        r#"example (a : Nat) : a = a := by
  conv =>
    lhs
    next extra => skip
"#,
        "too many variable names provided",
    ),
    (
        "MappedFailure.lean",
        r#"example (a b c : Nat) (h : a = b) : a + c = b + c := by
  conv =>
    lhs
    congr
    all_goals rw [h]
"#,
        "rewrite found no matching occurrence",
    ),
    (
        "SequenceFailure.lean",
        r#"example (a b c : Nat) (h : a = b) : a + c = b + c := by
  conv =>
    lhs
    congr <;> rw [h]
"#,
        "rewrite found no matching occurrence",
    ),
    (
        "MissingCase.lean",
        r#"example (a : Nat) : a + a = a + a := by
  conv =>
    lhs
    congr
    case absent => skip
"#,
        "Case tag `absent` not found.",
    ),
    (
        "TooManyCaseNames.lean",
        r#"example (a : Nat) : a = a := by
  conv =>
    lhs
    case _ extra => skip
"#,
        "too many variable names provided",
    ),
    (
        "CaseSideObligation.lean",
        r#"axiom guarded (x : Nat) : False → x = x
example (a : Nat) : a = a := by
  conv =>
    lhs
    case _ => apply guarded
"#,
        "apply conclusion does not match the goal",
    ),
    (
        "UnprovedSibling.lean",
        r#"def combine (left right : Nat) : Nat := left + right
example (a b c d : Nat) (h : a = b) : combine a c = combine b d := by
  conv =>
    lhs
    congr
    case left => rw [h]
"#,
        "unsolved goals",
    ),
];

/// Guard syntax lives in Init.Guard and keeps the same elaboration/comparison
/// semantics in both tactic categories. The target is Conv.getLhs in conv mode.
#[test]
fn conv_guards_check_the_focus_and_live_locals_as_the_pin_does() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace("guards");
    for (name, body) in CONV_GUARD_ACCEPTED {
        let source = format!("prelude\nimport Init.Guard\n{body}");
        std::fs::write(root.join(name), source).unwrap();
        let expected = CONV_GUARD_ACCEPTED_LINTS
            .iter()
            .find(|(lint_name, _)| lint_name == name)
            .map_or("", |(_, lints)| lints);
        if let Some((code, stdout)) = pinned(&lib, &root, name) {
            assert_eq!((code, stdout.as_str()), (0, expected), "{name}: {stdout}");
        }
        let (code, stdout, stderr) = ours(&lib, &root, name);
        assert_eq!(code, 0, "{name}: {stdout}{stderr}");
        assert_eq!(stdout, expected, "{name}: {stdout}{stderr}");
    }
}

/// The pin's own stdout for an accepted guard program that is not silent: its unused-variables
/// linter reports the parameter `h` the `let` shadows and `y`, which only a failed `first`
/// alternative and a `fail_if_success` mention (measured against the pinned `lean`, 2026-12-10).
const CONV_GUARD_ACCEPTED_LINTS: &[(&str, &str)] = &[(
    "GuardScopesAndRecovery.lean",
    "GuardScopesAndRecovery.lean:3:11: warning: Variable name `h` is not explicitly referenced.\n\nHint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:\n  [apply] _h\n\nNote: This linter can be disabled with `set_option linter.unusedVariables false`\nGuardScopesAndRecovery.lean:9:11: warning: Variable name `y` is not explicitly referenced.\n\nHint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:\n  [apply] _y\n\nNote: This linter can be disabled with `set_option linter.unusedVariables false`\n",
)];

#[test]
fn conv_guards_keep_mismatches_and_import_scope_visible() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace("guards-refused");
    for (name, body, message) in CONV_GUARD_REFUSED {
        let source = format!("prelude\nimport Init.Guard\n{body}");
        std::fs::write(root.join(name), source).unwrap();
        if let Some((code, stdout)) = pinned(&lib, &root, name) {
            assert_eq!(code, 1, "{name}: the pin accepted: {stdout}");
        }
        let (code, stdout, stderr) = ours(&lib, &root, name);
        assert_eq!(code, 1, "{name}: {stdout}{stderr}");
        let diagnostic = format!("{stdout}{stderr}");
        assert!(diagnostic.contains(message), "{name}: {diagnostic}");
        assert!(
            !diagnostic.contains("unsupported tactic") && !diagnostic.contains("parse refused"),
            "{name}: {diagnostic}"
        );
    }
    // Init.Conv alone has no Guard declarations. Neither parser category may
    // gain these tactics merely because a builtin implementation exists.
    for (name, guard) in [
        ("TargetNotImported.lean", "guard_target = x"),
        ("ExprNotImported.lean", "guard_expr x = x"),
        ("HypNotImported.lean", "guard_hyp x : Nat"),
    ] {
        let source = format!(
            "prelude\nimport Init.Conv\nexample (x : Nat) : x = x := by\n  conv => lhs; {guard}\n"
        );
        std::fs::write(root.join(name), source).unwrap();
        if let Some((code, stdout)) = pinned(&lib, &root, name) {
            assert_eq!(code, 1, "{name}: the pin accepted: {stdout}");
        }
        let (code, stdout, stderr) = ours(&lib, &root, name);
        assert_eq!(code, 1, "{name}: {stdout}{stderr}");
    }
}

const CONV_GUARD_ACCEPTED: &[(&str, &str)] = &[
    (
        "FocusedGuards.lean",
        r#"example (x : Nat) : x = x := by
  guard_target =ₛ (x = x)
  let y := x
  conv =>
    guard_target = (x = x)
    lhs
    guard_target = x
    guard_target =~ x
    guard_target =ₛ x
    guard_target =ₐ x
    guard_expr x = x
    guard_expr x =~ x
    guard_expr x =ₛ x
    guard_expr x =ₐ x
    guard_hyp x : Nat
    guard_hyp x :~ Nat
    guard_hyp x :ₛ Nat
    guard_hyp x :ₐ Nat
    guard_hyp y : Nat := x
    guard_hyp y :~ Nat :=~ x
    guard_hyp y :ₛ Nat :=ₛ x
    guard_hyp y :ₐ Nat :=ₐ x
example : 7 = 7 := by conv => lhs; guard_target = 7
"#,
    ),
    (
        "GuardScopesAndRecovery.lean",
        r#"example (x h : Nat) : x = x := by
  let h := x
  conv =>
    lhs
    guard_hyp h : Nat :=ₛ x
    guard_expr h = x
example (x y : Nat) : x = x := by
  conv =>
    lhs
    first | guard_expr x = y | guard_target =ₛ x
    fail_if_success guard_target = y
    guard_target = (fun n : Nat => n) x
    fail_if_success guard_target =ₛ (fun n : Nat => n) x
    guard_expr (fun n : Nat => n) =ₐ (fun m : Nat => m)
"#,
    ),
    (
        "GuardTransparency.lean",
        r#"def wrapped (x : Nat) : Nat := x
example (x : Nat) : wrapped x = x := by
  conv =>
    lhs
    fail_if_success guard_target = x
    guard_target =~ x
    guard_target =ₛ wrapped x
    fail_if_success guard_expr wrapped x = x
    guard_expr wrapped x =~ x
  rfl
"#,
    ),
];

const CONV_GUARD_REFUSED: &[(&str, &str, &str)] = &[
    (
        "FocusMismatch.lean",
        "example (x y : Nat) : x = x := by conv => lhs; guard_target = y\n",
        "guard_target: the main goal is not what it was expected to be",
    ),
    (
        "ExpressionMismatch.lean",
        "example (x y : Nat) : x = x := by conv => lhs; guard_expr x =~ y\n",
        "guard_expr: the two terms do not match",
    ),
    (
        "HypothesisMismatch.lean",
        "example (x : Nat) : x = x := by conv => lhs; guard_hyp x : Prop\n",
        "guard_hyp: hypothesis `x` has a different type",
    ),
    (
        "LetValueMismatch.lean",
        "example (x y : Nat) : x = x := by\n  let z := x\n  conv => lhs; guard_hyp z := y\n",
        "guard_hyp: hypothesis `z` has a different value",
    ),
    (
        "GuardsLeaveTheGoal.lean",
        "example (x y : Nat) : x = y := by conv => lhs; guard_target = x\n",
        "unsolved goals",
    ),
];

/// Bridges expose the current frontier while preserving focus and deferred closes.
#[test]
fn conversion_tactic_bridges_preserve_frontiers_and_continuations() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace("tactic-bridges");
    for (name, body) in TACTIC_BRIDGE_ACCEPTED {
        std::fs::write(root.join(name), format!("{GOAL_CONTROL_HEADER}{body}")).unwrap();
        // The bridge that used `h` is rolled back with its branch, so only the linter speaks.
        let expected = if *name == "BridgeRollback.lean" {
            "BridgeRollback.lean:5:23: warning: Variable name `h` is not explicitly referenced.\n\
             \n\
             Hint: The binding can be removed (if unused) or named `_` (if used implicitly). \
             Alternatively, prefix the name with `_` to silence this warning:\n\
             \x20 [apply] _h\n\
             \n\
             Note: This linter can be disabled with `set_option linter.unusedVariables false`\n"
        } else {
            ""
        };
        if let Some((code, stdout)) = pinned(&lib, &root, name) {
            assert_eq!((code, stdout.as_str()), (0, expected), "{name}");
        }
        let (code, stdout, stderr) = ours(&lib, &root, name);
        assert_eq!(code, 0, "{name}: {stdout}{stderr}");
        assert_eq!(stdout, expected, "{name}: {stderr}");
        assert!(stderr.is_empty(), "{name}: {stderr}");
    }
}

/// Ordinary tactics inside the core bridge retain every conversion annotation.
#[test]
fn conversion_tactic_core_preserves_conversion_goal_display() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace("tactic-bridge-display");
    let name = "BridgeDisplay.lean";
    let body = r#"example (a b : Nat) : a + b = a + b := by
  conv =>
    lhs
    congr
    tactic' => trace_state
    all_goals rfl
"#;
    std::fs::write(root.join(name), format!("{GOAL_CONTROL_HEADER}{body}")).unwrap();
    let expected = pinned(&lib, &root, name);
    if let Some((code, stdout)) = &expected {
        assert_eq!(*code, 0, "{name}: {stdout}");
    }
    let (code, stdout, stderr) = ours(&lib, &root, name);
    assert_eq!(code, 0, "{name}: {stdout}{stderr}");
    assert!(stdout.contains("| a\n"), "{stdout}");
    assert!(stdout.contains("| b\n"), "{stdout}");
    assert!(stderr.is_empty(), "{name}: {stderr}");
    if let Some((_, expected)) = expected {
        assert_eq!(stdout, expected, "{name}: {stderr}");
    }
}

/// Bridges cannot discard obligations or skip a failing body on an empty frontier.
#[test]
fn conversion_tactic_bridges_preserve_failures_and_obligations() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace("tactic-bridges-refused");
    for (name, body, native_message) in TACTIC_BRIDGE_REFUSED {
        std::fs::write(root.join(name), format!("{GOAL_CONTROL_HEADER}{body}")).unwrap();
        if let Some((code, stdout)) = pinned(&lib, &root, name) {
            assert_eq!(code, 1, "{name}: the pin accepted: {stdout}");
        }
        let (code, stdout, stderr) = ours(&lib, &root, name);
        assert_eq!(code, 1, "{name}: {stdout}{stderr}");
        assert!(
            stdout.contains(": error") && stdout.contains(native_message),
            "{name}: {stdout}{stderr}"
        );
        assert!(stderr.is_empty(), "{name}: {stderr}");
        assert!(
            !stdout.contains("unsupported tactic") && !stdout.contains("parse refused"),
            "{name}: {stdout}"
        );
    }
}

const TACTIC_BRIDGE_ACCEPTED: &[(&str, &str)] = &[
    (
        "WholeFrontier.lean",
        r#"example (a b : Nat) (h : a = b) : a + a = b + b := by
  conv =>
    lhs
    congr
    tactic' => all_goals exact h
    tactic' => done
"#,
    ),
    (
        "ComposedBridges.lean",
        r#"example (a b : Nat) (h : a = b) : a + a = b + b := by
  conv =>
    lhs
    congr
    tactic' =>
      all_goals conv' => rw [h]
"#,
    ),
    (
        "FocusBoundary.lean",
        r#"example (a b c d : Nat) (h : a = b) (k : c = d) : a + c = b + d := by
  conv =>
    lhs
    congr
    focus
      tactic' => all_goals exact h
    rw [k]
"#,
    ),
    (
        "FocusedTactic.lean",
        r#"example (a b c d : Nat) (h : a = b) (k : c = d) : a + c = b + d := by
  conv =>
    lhs
    congr
    tactic => all_goals exact h
    rw [k]
"#,
    ),
    (
        "BinderClose.lean",
        r#"example (P Q : Nat → Prop) (h : ∀ n, P n = Q n) (hq : ∀ n, Q n) : ∀ n, P n := by
  conv =>
    intro n
    tactic' => exact h n
  exact hq
"#,
    ),
    (
        "BridgeRollback.lean",
        r#"example (a b c : Nat) (h : a = b) (k : a = c) : a + a = c + c := by
  conv =>
    lhs
    congr
    first
    | tactic' =>
        exact h
        fail
    | tactic' =>
        all_goals exact k
"#,
    ),
    (
        "RotateFrontier.lean",
        r#"example (a b c d : Nat) (h : a = b) (k : c = d) : a + c = b + d := by
  conv =>
    lhs
    congr
    tactic' =>
      rotate_left
      exact k
      exact h
"#,
    ),
    (
        "OrdinaryContinuation.lean",
        r#"example (a b : Nat) (h : a = b) : a = b := by
  conv' => rw [h]
  rfl
"#,
    ),
    (
        "InlineConvBody.lean",
        r#"example (a b c : Nat) (h : a = b) : a + c = b + c := by
  conv' => arg 1; rw [h]; rfl
"#,
    ),
    (
        "SequenceConvOperand.lean",
        r#"example (a b : Nat) (h : a = b) : (a = b) ∧ (a = b) := by
  constructor <;> conv' => rw [h]; rfl;
"#,
    ),
    (
        "EmptyOrdinaryFrontier.lean",
        r#"example : True := by
  exact True.intro
  conv' => tactic' => done
"#,
    ),
    (
        "UnchangedOrdinaryGoal.lean",
        r#"example : True := by
  conv' => skip
  exact True.intro
"#,
    ),
    (
        "OuterSeparatorContinuation.lean",
        r#"example : True := by
  conv' => skip;; exact True.intro
"#,
    ),
    (
        // `·` is `Init.NotationExtra`'s, which the header does not import.
        "OuterProofBoundary.lean",
        r#"import Init.NotationExtra
example (a b : Nat) (h : a = b) (P : Prop) (hp : P) : (a + a = b + b) ∧ P := by
  constructor
  · conv =>
      lhs
      congr
      tactic' => all_goals exact h
  · exact hp
"#,
    ),
    (
        "TrailingConvSeparators.lean",
        r#"example (n : Nat) : n = n := by conv' => rfl;
example (n : Nat) : n = n := by conv' => { rfl; }
"#,
    ),
];

const TACTIC_BRIDGE_REFUSED: &[(&str, &str, &str)] = &[
    (
        "BridgeObligation.lean",
        r#"axiom guarded (n : Nat) : False → n = n
example (n : Nat) : n = n := by
  conv =>
    lhs
    tactic' => apply guarded
"#,
        "There are unsolved goals",
    ),
    (
        "EmptyBridgeFailure.lean",
        r#"example (n : Nat) : n = n := by
  conv =>
    lhs
    tactic' => rfl
    tactic' => fail
"#,
        "explicit tactic failure",
    ),
    (
        "OrdinaryBridgeNeedsEquality.lean",
        r#"example : True := by
  conv' => change True
"#,
        "Conversion-mode tactic found an invalid",
    ),
    (
        "OrdinaryBridgeLeavesObligation.lean",
        r#"example (a b : Nat) : a = b := by
  conv' => skip
"#,
        "unsolved goals",
    ),
];

/// Converting lets must preserve the changed annotation and its typing boundary.
#[test]
fn conv_let_to_have_preserves_annotations_and_dependent_lets() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace("let-to-have");
    for (name, body, before, after) in LET_TO_HAVE_ACCEPTED {
        std::fs::write(root.join(name), format!("{GOAL_CONTROL_HEADER}{body}")).unwrap();
        let expected = pinned(&lib, &root, name);
        if let Some((code, stdout)) = &expected {
            assert_eq!(*code, 0, "{name}: {stdout}");
        }
        let (code, stdout, stderr) = ours(&lib, &root, name);
        assert_eq!(code, 0, "{name}: {stdout}{stderr}");
        assert!(stderr.is_empty(), "{name}: {stderr}");
        assert!(stdout.contains(before), "{name}: {stdout}");
        assert!(stdout.contains(after), "{name}: {stdout}");
        if let Some((_, expected)) = expected {
            assert_eq!(stdout, expected, "{name}: {stderr}");
        }
    }
}

#[test]
fn conv_let_to_have_refuses_no_progress() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace("let-to-have-refused");
    for (name, body) in LET_TO_HAVE_REFUSED {
        std::fs::write(root.join(name), format!("{GOAL_CONTROL_HEADER}{body}")).unwrap();
        if let Some((code, stdout)) = pinned(&lib, &root, name) {
            assert_eq!(code, 1, "{name}: the pin accepted: {stdout}");
        }
        let (code, stdout, stderr) = ours(&lib, &root, name);
        assert_eq!(code, 1, "{name}: {stdout}{stderr}");
        assert!(
            stdout.contains("let_to_have") && stdout.contains("failed: made no progress"),
            "{name}: {stdout}{stderr}"
        );
        assert!(stderr.is_empty(), "{name}: {stderr}");
    }
}

const LET_TO_HAVE_ACCEPTED: &[(&str, &str, &str, &str)] = &[
    (
        "LetToHaveTrace.lean",
        r#"example (n : Nat) : (let x := n; x + 1) = n + 1 := by
  conv =>
    lhs
    trace_state
    let_to_have
    trace_state
    fail_if_success let_to_have
"#,
        "let x",
        "have x",
    ),
    (
        "LetToHaveUnderBinder.lean",
        r#"example (n : Nat) :
    (fun m : Nat => let x := n + m; x + x) =
      (fun m : Nat => (n + m) + (n + m)) := by
  conv =>
    lhs
    let_to_have
    trace_state
    fail_if_success let_to_have
"#,
        "fun m",
        "have x",
    ),
    (
        "LetToHaveUniverse.lean",
        r#"universe u
example (α : Type u) (x : α) : (let y := x; y) = x := by
  conv =>
    lhs
    let_to_have
    trace_state
    fail_if_success let_to_have
"#,
        "have y",
        "α",
    ),
    (
        "DependentLetRemains.lean",
        r#"example : (let α := Nat; fun x : α => Nat.succ x) = Nat.succ := by
  conv =>
    lhs
    fail_if_success let_to_have
    trace_state
"#,
        "let α",
        "Nat.succ",
    ),
];

const LET_TO_HAVE_REFUSED: &[(&str, &str)] = &[
    (
        "NoLet.lean",
        r#"example (n : Nat) : n = n := by
  conv =>
    lhs
    let_to_have
"#,
    ),
    (
        "AlreadyHave.lean",
        r#"example (n : Nat) : (have x := n; x + 1) = n + 1 := by
  conv =>
    lhs
    let_to_have
"#,
    ),
    (
        "DependentLet.lean",
        r#"example : (let α := Nat; fun x : α => Nat.succ x) = Nat.succ := by
  conv =>
    lhs
    let_to_have
"#,
    ),
];
