//! Installed Lean front door: raw traces and guards, not a synthetic formatter call.
#![forbid(unsafe_code)]
use std::{
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};
static NEXT: AtomicUsize = AtomicUsize::new(0);
fn lean(source: &str) -> Output {
    // Init.Tactics declares trace_state and trace, and imports the
    // #guard_msgs syntax from Init.Notation.
    run(&format!(
        "prelude\nimport Init.Tactics\ninductive Fact : Prop | mk\n{source}"
    ))
}

fn run(source: &str) -> Output {
    let dir = std::env::temp_dir().join(format!(
        "fln-traces-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::create_dir(&dir).unwrap();
    let path = dir.join("Main.lean");
    std::fs::write(&path, source).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_lean"));
    if let Some(lib) = std::env::var_os("FLN_REFERENCE_LIB") {
        command.env("LEAN_PATH", lib);
    }
    let result = command.arg(&path).output().unwrap();
    assert_eq!(std::fs::read_to_string(path).unwrap(), source);
    result
}
fn success(source: &str, expected: &str) {
    let output = lean(source);
    assert_eq!(output.status.code(), Some(0), "{source}\n{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    assert_eq!(String::from_utf8(output.stdout).unwrap(), expected);
}
#[test]
fn bare_prelude_does_not_introduce_trace_state() {
    let output = run(
        "prelude\ninductive Fact : Prop | mk\nexample (h : Fact) : Fact := by trace_state; exact h",
    );
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    assert!(
        String::from_utf8_lossy(&output.stdout)
            .ends_with("Main.lean:3:33: error: unknown tactic\n"),
        "{output:?}"
    );
}

#[test]
fn raw_trace_prints_goals_and_empty_state_in_original_command_order() {
    success(
        "#check Fact\nexample (a b : Fact) : Fact := by\n  trace_state\n  exact (fun (_ : Fact) => a) b\n  trace_state\n#check Fact.mk",
        "Fact : Prop\na b : Fact\n⊢ Fact\n\nFact.mk : Fact\n",
    );
}
#[test]
fn guard_captures_traces_from_failed_choices_and_leaves_neighbours_visible() {
    success(
        "#check Fact\n/-- trace: h : Fact\n⊢ Fact -/\n#guard_msgs in\nexample (h : Fact) : Fact := by\n  first | (trace_state; fail) | exact h\n#check Fact.mk",
        "Fact : Prop\nFact.mk : Fact\n",
    );
    let wrong_category = lean(
        "/-- info: h : Fact\n⊢ Fact -/\n#guard_msgs in\nexample (h : Fact) : Fact := by trace_state; exact h",
    );
    assert_eq!(wrong_category.status.code(), Some(5), "{wrong_category:?}");
    assert!(wrong_category.stdout.is_empty());
}
#[test]
fn guard_filter_drops_trace_without_disabling_proof_checking() {
    success(
        "#guard_msgs (drop trace) in\nexample : Fact := by trace_state; constructor\n#check Fact.mk",
        "Fact.mk : Fact\n",
    );
    success(
        "#guard_msgs (drop info) in\nexample : Fact := by trace_state; constructor\n#check Fact.mk",
        "⊢ Fact\nFact.mk : Fact\n",
    );
    let rejected =
        lean("#guard_msgs (drop trace) in\nexample (P : Prop) : P := by trace_state; constructor");
    assert_eq!(rejected.status.code(), Some(1), "{rejected:?}");
    let diagnostic = String::from_utf8_lossy(&rejected.stdout);
    assert!(
        diagnostic.ends_with("Main.lean:5:0: error: no constructor applies to the current goal\n"),
        "{rejected:?}"
    );
    assert!(
        !diagnostic.contains('⊢'),
        "a failed guard must not leak its trace: {rejected:?}"
    );
    assert!(rejected.stderr.is_empty(), "{rejected:?}");
}
#[test]
fn later_bad_proof_retains_only_completed_command_traces() {
    let output = lean(
        "example : Fact := by trace_state; constructor\nexample (P : Prop) : P := by constructor",
    );
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let diagnostic = String::from_utf8_lossy(&output.stdout);
    assert!(diagnostic.starts_with("⊢ Fact\n"), "{output:?}");
    assert_eq!(diagnostic.matches("⊢ Fact\n").count(), 1, "{output:?}");
    assert!(
        diagnostic.ends_with("Main.lean:5:0: error: no constructor applies to the current goal\n"),
        "{output:?}"
    );
    assert!(output.stderr.is_empty(), "{output:?}");
}

#[test]
fn literal_trace_reaches_the_installed_binary_before_and_after_proof_closure() {
    success(
        "example : Fact := by\n  first | (trace \"first branch\"; fail) | constructor\n  trace \"after proof\"\n  trace_state",
        "first branch\nafter proof\n\n",
    );
}

#[test]
fn literal_message_guards_check_exact_text_and_preserve_failed_choice_order() {
    success(
        "/-- trace: first branch\n---\ntrace: after proof -/\n#guard_msgs in\nexample : Fact := by\n  first | (trace \"first branch\"; fail) | constructor\n  trace \"after proof\"",
        "",
    );
    let mismatch = lean(
        "/-- trace: wrong -/\n#guard_msgs in\nexample : Fact := by trace \"right\"; constructor",
    );
    assert_eq!(mismatch.status.code(), Some(1), "{mismatch:?}");
    assert!(mismatch.stdout.is_empty());
    let wrong_category = lean(
        "/-- info: right -/\n#guard_msgs in\nexample : Fact := by trace \"right\"; constructor",
    );
    assert_eq!(wrong_category.status.code(), Some(1), "{wrong_category:?}");
    assert!(wrong_category.stdout.is_empty());
}
