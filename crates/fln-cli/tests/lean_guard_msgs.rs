//! `#guard_msgs` through the installed `lean` front door (bead `fln-guard-msgs-lls1`).
//!
//! The expected exit codes and stdout are the pinned v4.32.0's on the same files (measured
//! 2026-10-09):
//! - A matching `info:` passes silently, including a multi-line doc and a string value.
//! - A matching `#check` passes silently too. On ten `#check` shapes, from `1` to `@Nat.rec`'s
//!   full telescope, this door's line is byte-identical to the pin's.
//! - An unguarded `#eval` around a guarded one still prints.
//! - An empty guard around a silent `def` passes.
//! - A mismatch over `#eval` is an error, exit 1.
//!
//! What this engine does not reproduce is refused with exit 5, never judged:
//! - an expectation with `error:`, `warning:` or `trace:` (their text is not the pin's here);
//! - `drop error`, which needs command-error recovery, and position reporting;
//! - a mismatch over `#check`. Its rendering is not proven to be the pin's in general, so a
//!   difference may be this door's; the pin would report an error.
#![forbid(unsafe_code)]
use std::{
    path::Path,
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};

static NEXT: AtomicUsize = AtomicUsize::new(0);

fn lean(program: &str) -> Output {
    let dir = std::env::temp_dir().join(format!(
        "fln-guard-msgs-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::create_dir(&dir).unwrap();
    let source = dir.join("Main.lean");
    std::fs::write(&source, program).unwrap();
    run(&source)
}

fn run(source: &Path) -> Output {
    Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg(source)
        .output()
        .unwrap()
}

fn stdout(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).into_owned()
}

#[test]
fn a_matching_guard_is_silent_and_its_neighbours_still_print() {
    for program in [
        "/-- info: 4 -/\n#guard_msgs in\n#eval 2 + 2\n",
        "/--\ninfo: 4\n-/\n#guard_msgs in\n#eval 2 + 2\n",
        "/-- info: \"ab\" -/\n#guard_msgs in\n#eval \"ab\"\n",
        "#guard_msgs in\ndef x : Nat := 1\n",
        "/-- info: 1 : Nat -/\n#guard_msgs in\n#check 1\n",
        "/-- info: fun x => x + 1 : Nat → Nat -/\n#guard_msgs in\n#check (fun (x : Nat) => x + 1)\n",
        // The pin's suite (`tests/elab/fieldNamesWithMinus.lean`): a name that is not an
        // identifier prints escaped, `«i-love-lisp»`.
        "structure Minus where\n  «i-love-lisp» : Bool\n/-- info: Minus.«i-love-lisp» (self : Minus) : Bool -/\n#guard_msgs in\n#check Minus.«i-love-lisp»\n",
        // `pp.proofs`: a proof that is not atomic is `⋯` inside a term that is not a proof,
        // and in full when the term printed is one. A promoted index binds `a`. The pin
        // passes all three guards (exit 0, silent).
        "inductive P : Nat → Prop where\n  | mk (n : Nat) : P n\n/-- info: @P.rec : {a : Nat} → {motive : P a → Sort u_1} → motive ⋯ → (t : P a) → motive t -/\n#guard_msgs in\n#check @P.rec\n",
        "inductive Q : Nat → Prop where\n  | zero : Q 0\n  | succ (n : Nat) : Q n → Q (n + 1)\n/-- info: Q.succ 0 Q.zero : Q (0 + 1) -/\n#guard_msgs in\n#check Q.succ 0 Q.zero\n/-- info: Q.succ : ∀ (n : Nat), Q n → Q (n + 1) -/\n#guard_msgs in\n#check @Q.succ\n",
        // A wrapped expectation, as the pin breaks it at width 120: `#guard_msgs` turns
        // newlines into spaces but keeps the indentation, so the breaks must be the pin's.
        "inductive Vec (A : Type) : Nat → Type | nil : Vec A 0 | cons (n : Nat) (x : A) (xs : Vec A n) : Vec A (n + 1)\n/--\ninfo: @Vec.rec : {A : Type} →\n  {motive : (a : Nat) → Vec A a → Sort u_1} →\n    motive 0 Vec.nil →\n      ((n : Nat) → (x : A) → (xs : Vec A n) → motive n xs → motive (n + 1) (Vec.cons n x xs)) →\n        {a : Nat} → (t : Vec A a) → motive a t\n-/\n#guard_msgs in\n#check @Vec.rec\n",
        // `abbrev`, `opaque` and `axiom` (measured 2026-10-10, the pin exits 0 silently on
        // both): an abbreviation unfolds for `rfl` and as a type; an axiom's binders and the
        // section variable it uses print as the pin's signature and `∀`, and a universe it
        // names is the `u_1` that `#check @c` instantiates.
        "abbrev Two := 2\ntheorem two : Two = 2 := rfl\nabbrev Num := Nat\ndef seven : Num := 7\n/-- info: 7 -/\n#guard_msgs in\n#eval seven\n",
        "opaque secret : Nat := 5\nopaque bare : Nat\n/-- info: bare : Nat -/\n#guard_msgs in\n#check bare\naxiom ax : 1 = 1\ntheorem useAx : 1 = 1 := ax\n/-- info: ax : 1 = 1 -/\n#guard_msgs in\n#check ax\naxiom pick {α : Type} (a : α) (p : α → Prop) : α\n/-- info: @pick : {α : Type} → α → (α → Prop) → α -/\n#guard_msgs in\n#check @pick\n/-- info: pick {α : Type} (a : α) (p : α → Prop) : α -/\n#guard_msgs in\n#check pick\nsection\nvariable (n : Nat)\naxiom big : n + 0 = n\nend\n/-- info: big : ∀ (n : Nat), n + 0 = n -/\n#guard_msgs in\n#check @big\naxiom twoParams.{u} {α : Sort u} (a b : α) : a = b\n/-- info: @twoParams : ∀ {α : Sort u_1} (a b : α), a = b -/\n#guard_msgs in\n#check @twoParams\n",
    ] {
        let output = lean(program);
        assert_eq!(output.status.code(), Some(0), "{program}\n{output:?}");
        assert_eq!(stdout(&output), "", "{program}");
    }
    let output = lean("#eval 1\n/-- info: 4 -/\n#guard_msgs in\n#eval 2 + 2\n#eval 3\n");
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    assert_eq!(stdout(&output), "1\n3\n");
}

#[test]
fn a_mismatch_is_the_pins_error() {
    let output = lean("/-- info: 5 -/\n#guard_msgs in\n#eval 2 + 2\n");
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    // The message that was not expected is shown, and then what the guard says of it.
    let shown = stdout(&output);
    let error = shown.strip_prefix("4\n").expect("the guarded message");
    assert!(
        error.contains(
            "Main.lean:2:0: error: ❌️ Docstring on `#guard_msgs` does not match generated \
             message:\n\n- info: 5\n+ info: 4\n"
        ),
        "{shown}"
    );
}

#[test]
fn what_this_engine_cannot_reproduce_is_refused_never_judged() {
    for (program, named, shown) in [
        // What the guard did not expect is shown all the same, as at the pin.
        (
            "/-- error: boom -/\n#guard_msgs in\n#eval 2 + 2\n",
            "expected error",
            "4\n",
        ),
        (
            "/-- info: 4 -/\n#guard_msgs (drop error) in\n#eval 2 + 2\n",
            "dropping error",
            "",
        ),
        (
            "/-- info: 1 : Int -/\n#guard_msgs in\n#check 1\n",
            "#check",
            "1 : Nat\n",
        ),
    ] {
        let output = lean(program);
        assert_eq!(output.status.code(), Some(5), "{program}\n{output:?}");
        assert_eq!(stdout(&output), shown, "{program}");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains(named), "{program}: {stderr}");
    }
}
