//! Installed and library CLI source-proof checking. No fake compiler or checker.
//!
//! The `"theorems"` counts include generated ones, and differ from the pin's for three reasons.
//!
//! - Inlined-match proofs: where the pin applies a matcher (`f.match_1`), we inline the `match`,
//!   and on an indexed family the inlined proofs become extra `f._proof_N` theorems.
//! - Seed-gated lemmas: the pin generates `C.inj`, `C.injEq`, `C.sizeOf_spec` and `brecOn.eq`
//!   only where `Eq.propIntro`, `SizeOf`, `PUnit` and `Prod` exist (`Meta/Injective.lean`,
//!   `Meta/SizeOf.lean`, `Elab/MutualInductive.lean`). These files are checked on the built-in
//!   seed, which has neither `Eq.propIntro`, `SizeOf` nor `Prod`.
//! - Proof shapes: our `cases` builds a bare `X.rec` where the pin builds `X.casesOn` with index
//!   transports that become `f._proof_N` (bead `fln-1uysz`, which lists what each count should be).
#![forbid(unsafe_code)]

#[test]
fn indexed_recursive_functions_are_checked_without_publishing_a_bad_suffix() {
    let prefix = file(include_str!(
        "../../../examples/native_indexed_recursion.lean"
    ));
    let bad = file("theorem bad : indexSum 2 two = 4 := by rfl");
    for success in [true, false, true] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_fln"));
        command.args(["check-source", "--json"]).arg(&prefix);
        if !success {
            command.arg(&bad);
        }
        let output = command.output().unwrap();
        assert_eq!(
            output.status.success(),
            success,
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        if success {
            let json = String::from_utf8(output.stdout).unwrap();
            // Pin: 15. We add 8 inlined-match proofs and lack 5 seed-gated lemmas (module notes).
            for expected in ["\"commands\":12", "\"theorems\":18", "\"executed\":false"] {
                assert!(json.contains(expected), "{json}");
            }
            assert!(output.stderr.is_empty());
        } else {
            assert!(output.stdout.is_empty());
            assert!(!output.stderr.is_empty());
        }
    }
}
use std::{
    ffi::OsString,
    path::PathBuf,
    process::Command,
    sync::atomic::{AtomicUsize, Ordering},
};
static NEXT: AtomicUsize = AtomicUsize::new(0);
fn file(text: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "fln-proof-check-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::create_dir(&dir).unwrap();
    let path = dir.join("proof.lean");
    std::fs::write(&path, text).unwrap();
    path
}
fn run(args: Vec<OsString>) -> fln_cli::MultiplexerOutput {
    fln_cli::run(args)
}

#[test]
fn lean_source_diagnostics_use_stdout_and_keep_nonanswers_distinct() {
    // No installed toolchain or synthetic source seed is needed for this
    // unknown-name refusal. The elaborator carries the offending identifier's
    // span, so its location is column 9 (the `Missing` token), including after
    // Unicode and CRLF text.
    for source in [
        "prelude\naxiom α : Type\n  #check Missing\n",
        "prelude\r\naxiom α : Type\r\n  #check Missing\r\n",
    ] {
        let path = file(source);
        let expected = ":3:9: error(lean.unknownIdentifier): Unknown identifier `Missing`\n";
        let output = Command::new(env!("CARGO_BIN_EXE_lean"))
            .arg(&path)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert_eq!(
            String::from_utf8_lossy(&output.stdout),
            format!("{}{expected}", path.display()),
        );
        assert!(output.stderr.is_empty(), "{output:?}");

        let mut input = std::io::Cursor::new(source.as_bytes());
        let stdin = fln_cli::run_lean_with_input([OsString::from("--stdin")], &mut input);
        assert_eq!(stdin.exit_code, 1, "{stdin:?}");
        assert_eq!(stdin.stdout, format!("<stdin>{expected}"));
        assert!(stdin.stderr.is_empty(), "{stdin:?}");

        let mut input = std::io::Cursor::new(source.as_bytes());
        let limited = fln_cli::run_lean_with_input(
            [OsString::from("--stdin"), OsString::from("--max-bytes=1")],
            &mut input,
        );
        assert_eq!(limited.exit_code, 3, "{limited:?}");
        assert!(limited.stdout.is_empty(), "{limited:?}");
        assert!(limited.stderr.starts_with("lean: resource:"), "{limited:?}");
        assert_eq!(std::fs::read(&path).unwrap(), source.as_bytes());
    }
}

#[test]
fn lean_keeps_completed_query_output_before_a_later_source_failure() {
    for (source, expected) in [
        (
            "prelude\n#check Type\n#check Missing\n#check Prop\n",
            "Type : Type 1\n<stdin>:3:7: error(lean.unknownIdentifier): Unknown identifier `Missing`\nProp : Type\n",
        ),
        (
            "prelude\r\n#check Type\r\nnamespace Ω\r\n#check Missing\r\nend Ω\r\n",
            "Type : Type 1\n<stdin>:4:7: error(lean.unknownIdentifier): Unknown identifier `Missing`\n",
        ),
    ] {
        let mut input = std::io::Cursor::new(source.as_bytes());
        let output = fln_cli::run_lean_with_input([OsString::from("--stdin")], &mut input);
        assert_eq!(output.exit_code, 1, "{output:?}");
        assert_eq!(output.stdout, expected);
        assert!(output.stderr.is_empty(), "{output:?}");
    }

    // On the Lean door, an earlier command elaborates and prints its output
    // before a later command's parse error, matching pinned Lean v4.36.0
    // (bead `fln-lean-door-frontend-refusal-route-2pxy` Part 3).
    let mut input = std::io::Cursor::new(b"prelude\n#check Type\n#check (\n");
    let rejected = fln_cli::run_lean_with_input([OsString::from("--stdin")], &mut input);
    assert_eq!(rejected.exit_code, 1, "{rejected:?}");
    assert!(
        rejected
            .stdout
            .starts_with("Type : Type 1\n<stdin>:4:0: error: "),
        "{rejected:?}"
    );
    assert!(rejected.stderr.is_empty(), "{rejected:?}");

    let mut input = std::io::Cursor::new(b"prelude\n#check Type\n#check Prop\n");
    let recovered = fln_cli::run_lean_with_input([OsString::from("--stdin")], &mut input);
    assert_eq!(recovered.exit_code, 0, "{recovered:?}");
    assert_eq!(recovered.stdout, "Type : Type 1\nProp : Type\n");
    assert!(recovered.stderr.is_empty(), "{recovered:?}");
}

#[test]
fn generated_checks_print_checked_values_and_preserve_written_queries() {
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .filter(|path| path.join("Init/Notation.olean").is_file());
    let Some(lib) = lib else {
        assert!(std::env::var_os("FLN_REQUIRE_REFERENCE").is_none());
        eprintln!("SKIP: set FLN_REFERENCE_LIB to the pinned Reference lib/lean");
        return;
    };
    let path = file(
        r#"
module
prelude
public import Init.Notation
macro "showTerm " t:term : command => `(#check $t)
macro "showFixed" : command => `(#check 42)
showFixed
showTerm (Nat.succ 1)
#check (Nat.succ 2)
"#,
    );
    let records = path.parent().unwrap().join("records");
    let run = |command: &mut Command| {
        let output = command
            .arg(&path)
            .env("LEAN_PATH", &lib)
            .env("FLN_IMPORT_REUSE_DIR", &records)
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        String::from_utf8(output.stdout).unwrap()
    };
    let lean = run(&mut Command::new(env!("CARGO_BIN_EXE_lean")));
    assert_eq!(lean, "42 : Nat\nNat.succ 1 : Nat\nNat.succ 2 : Nat\n");
    let json = run(Command::new(env!("CARGO_BIN_EXE_fln")).args(["run", "--json"]));
    assert_eq!(json.matches(r#""event":"check""#).count(), 3, "{json}");
    let mut remaining = json.as_str();
    for text in [
        r#""term":"42","type":"Nat""#,
        r#""term":"Nat.succ 1","type":"Nat""#,
        r#""term":"(Nat.succ 2)","type":"Nat""#,
    ] {
        let (_, after) = remaining
            .split_once(text)
            .unwrap_or_else(|| panic!("{json}"));
        remaining = after;
    }
}

#[test]
fn lean_prints_unresolved_query_parameters_without_exposing_scratch_binders() {
    let source = "prelude\n#check _\n#check (_ : Prop)\n#check (fun x => x)\n#check Prop\n";
    let expected = "?m.2 : ?m.1\n?m.1 : Prop\nfun x => x : ?m.1 → ?m.1\nProp : Type\n";
    let path = file(source);
    let installed = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg(&path)
        .output()
        .unwrap();
    assert_eq!(installed.status.code(), Some(0), "{installed:?}");
    assert_eq!(String::from_utf8_lossy(&installed.stdout), expected);
    assert!(installed.stderr.is_empty(), "{installed:?}");

    let mut input = std::io::Cursor::new(source.as_bytes());
    let library = fln_cli::run_lean_with_input([OsString::from("--stdin")], &mut input);
    assert_eq!(library.exit_code, 0, "{library:?}");
    assert_eq!(library.stdout, expected);
    assert!(library.stderr.is_empty(), "{library:?}");
    assert_eq!(std::fs::read(&path).unwrap(), source.as_bytes());
}

/// A false `by rfl` is refused while elaborating the command at `at`, as at the
/// pin ("Tactic `rfl` failed: The left-hand side … is not definitionally equal to
/// the right-hand side"), and is never left for the kernel to reject.
fn assert_rfl_refused_at(stderr: &str, at: &str) {
    assert!(stderr.contains("\"outcome\":\"elaboration\""), "{stderr}");
    assert!(stderr.contains(at), "{stderr}");
    assert!(stderr.contains("not definitionally equal"), "{stderr}");
}

// FrankenLean's refusal texts for the pinned Reference's reasons. The pin
// (`lean` v4.32.0) says, respectively: "Too many variable names provided at
// alternative", "Invalid target: Index in target's type is not a variable",
// "Type mismatch when assigning motive", and "Type mismatch" at a named
// variable standing in a constructor's parameter position.
const ELIMINATION_ARITY: &str = "elimination has duplicate or excessive binder names";
const INDUCTION_INDEX_NOT_VARIABLE: &str =
    "Invalid target: Index in target's type is not a variable";
const INDUCTION_MOTIVE_MISMATCH: &str = "Type mismatch when assigning motive";
const INACCESSIBLE_PARAMETER: &str = "a constructor parameter is inaccessible in a pattern";

/// Checks `prefix` with the installed `fln check-source --json`, then each
/// refused suffix as a second file after it, re-checking `prefix` after every
/// refusal. The prefix must report every `expected` field with an empty stderr.
/// A refusal must exit non-zero with an empty stdout (no success is published)
/// and, when a reason is given, name it on stderr. Each recovery must print
/// exactly the first report, so a refused batch leaves nothing behind, and the
/// prefix file is never rewritten. Every prefix here is accepted by the pinned
/// Reference `lean` v4.32.0 and every prefix-plus-suffix is refused by it.
fn check_then_refuse_suffixes(prefix: &str, expected: &[&str], refusals: &[(&str, Option<&str>)]) {
    let prefix = file(prefix);
    let original = std::fs::read(&prefix).unwrap();
    let accept = || {
        let output = Command::new(env!("CARGO_BIN_EXE_fln"))
            .args(["check-source", "--json"])
            .arg(&prefix)
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
        assert!(output.status.success(), "{stderr}");
        assert!(stderr.is_empty(), "{stderr}");
        let json = String::from_utf8(output.stdout).unwrap();
        for field in expected {
            assert!(json.contains(field), "{json}");
        }
        json
    };
    let first = accept();
    for (source, reason) in refusals {
        let suffix = file(source);
        let output = Command::new(env!("CARGO_BIN_EXE_fln"))
            .args(["check-source", "--json"])
            .arg(&prefix)
            .arg(&suffix)
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success(),
            "accepted a refused suffix: {source}"
        );
        assert!(output.stdout.is_empty(), "{stderr}");
        assert!(!stderr.is_empty(), "{source}");
        if let Some(reason) = reason {
            assert!(stderr.contains(reason), "{source}\n{stderr}");
        }
        assert_eq!(accept(), first);
        assert_eq!(std::fs::read(&prefix).unwrap(), original);
    }
}

#[test]
fn installed_beq_deriving_checks_recursive_data_and_executes() {
    let source = "inductive Chain (A : Type) where\n\
                  | nil\n| cons (head : A) (tail : Chain A)\n\
                  deriving BEq\n\
                  def xs : Chain Nat := Chain.cons 7 (Chain.cons 9 Chain.nil)\n\
                  theorem same : (xs == xs) = true := by rfl\n\
                  theorem changed : (xs == Chain.cons 7 (Chain.cons 8 Chain.nil)) = false := by rfl";
    check_then_refuse_suffixes(
        source,
        &["\"theorems\":2", "\"executed\":false"],
        &[
            ("theorem wrong : (xs == Chain.nil) = true := by rfl", None),
            (
                "structure Bad where\n run : Nat -> Nat\nderiving BEq",
                Some("failed to generate BEq"),
            ),
            (
                "structure Bad where\n n : Nat\nderiving BEq, UnknownHandler",
                Some("unsupported deriving handler"),
            ),
        ],
    );
    let program = file(&format!(
        "{source}\n#eval if xs == xs then 42 else 0\n#eval if xs == Chain.nil then 0 else 42\n"
    ));
    let output = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg(&program)
        .output()
        .unwrap();
    assert!(output.status.success(), "{:?}", output);
    assert!(output.stderr.is_empty());
    assert_eq!(output.stdout, b"42\n42\n");
}

#[test]
fn installed_decidable_eq_deriving_checks_proofs_and_executes_recursive_decisions() {
    let source = "inductive Chain (A : Type) where\n\
                  | nil\n| cons (head : A) (tail : Chain A)\n\
                  deriving DecidableEq\n\
                  def xs : Chain Nat := Chain.cons 7 (Chain.cons 9 Chain.nil)\n\
                  def ys : Chain Nat := Chain.cons 7 (Chain.cons 8 Chain.nil)\n\
                  theorem same : xs = xs := by decide\n\
                  theorem changed : Not (xs = ys) := by decide";
    check_then_refuse_suffixes(
        source,
        &["\"theorems\":2", "\"executed\":false"],
        &[
            ("theorem wrong : xs = ys := by decide", None),
            (
                "structure Bad where\n run : Nat -> Nat\nderiving DecidableEq",
                Some("failed to generate DecidableEq"),
            ),
            (
                "structure Bad where\n n : Nat\nderiving BEq, DecidableEq, UnknownHandler",
                Some("unsupported deriving handler"),
            ),
        ],
    );
    let program = file(&format!(
        "{source}\n#eval if xs = xs then 42 else 0\n#eval if xs = ys then 0 else 42\n"
    ));
    let output = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg(&program)
        .output()
        .unwrap();
    assert!(output.status.success(), "{:?}", output);
    assert!(output.stderr.is_empty());
    assert_eq!(output.stdout, b"42\n42\n");
}

#[test]
fn installed_structural_hints_check_selected_parameters_and_execute() {
    let source = "def tally (acc n : Nat) : Nat := match n with\n\
                  | .zero => acc\n| .succ k => tally (acc + 1) k\n\
                  termination_by structural n\n\
                  theorem computes : tally 10 32 = 42 := by rfl";
    check_then_refuse_suffixes(
        source,
        &["\"commands\":2", "\"theorems\":1", "\"executed\":false"],
        &[
            (
                "def wrongHint (a b : Nat) : Nat := match a, b with\n\
                 | _, .zero => a\n| _, .succ k => wrongHint (a + 1) k\n\
                 termination_by structural a",
                None,
            ),
            (
                "def wrongType (n : Nat) : Nat := match n with\n\
                 | .zero => 0\n| .succ k => wrongType k\n\
                 termination_by structural (n : Bool)",
                None,
            ),
        ],
    );
    let program = file(&format!("{source}\n#eval tally 10 32\n"));
    let output = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg(&program)
        .output()
        .unwrap();
    assert!(output.status.success(), "{:?}", output);
    assert!(output.stderr.is_empty());
    assert_eq!(output.stdout, b"42\n");
}

#[test]
fn installed_local_recursion_checks_runs_and_replays_without_partial_publication() {
    let text = include_str!("../../../examples/native_local_recursion.lean");
    let source = file(text);
    let checked = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["check-source", "--json"])
        .arg(&source)
        .output()
        .unwrap();
    assert!(checked.status.success(), "{:?}", checked);
    assert!(checked.stderr.is_empty());
    let json = String::from_utf8(checked.stdout).unwrap();
    for expected in ["\"theorems\":1", "\"executed\":false", "\"authority\":true"] {
        assert!(json.contains(expected), "{json}");
    }

    let program = format!("{text}\n#eval answer\n");
    std::fs::write(&source, &program).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg(&source)
        .output()
        .unwrap();
    assert!(output.status.success(), "{:?}", output);
    assert!(output.stderr.is_empty());
    assert_eq!(output.stdout, b"42\n");

    let artifact = source.with_extension("flbc");
    let output = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["run", "--json", "--emit-flbc"])
        .arg(&artifact)
        .arg(&source)
        .output()
        .unwrap();
    assert!(output.status.success(), "{:?}", output);
    assert!(output.stderr.is_empty());
    let json = String::from_utf8(output.stdout).unwrap();
    assert!(json.contains("\"finalValue\":42"), "{json}");
    let retained = std::fs::read(&artifact).unwrap();
    let replay = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["flbc", "run", "--json"])
        .arg(&artifact)
        .output()
        .unwrap();
    assert!(replay.status.success(), "{:?}", replay);
    assert!(replay.stderr.is_empty());
    let json = String::from_utf8(replay.stdout).unwrap();
    assert!(json.contains("\"returnValue\":42"), "{json}");

    std::fs::write(
        &source,
        format!("{program}\ndef bad : Nat := let rec go (n : Nat) : Nat := match n with | .zero => 0 | .succ k => go n; 42"),
    ).unwrap();
    let failed = source.with_extension("failed.flbc");
    let output = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["run", "--json", "--emit-flbc"])
        .arg(&failed)
        .arg(&source)
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
    assert!(!output.stderr.is_empty());
    assert!(!failed.exists());
    assert_eq!(std::fs::read(&artifact).unwrap(), retained);

    std::fs::write(&source, text).unwrap();
    let recovered = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["check-source", "--json"])
        .arg(&source)
        .output()
        .unwrap();
    assert!(recovered.status.success(), "{:?}", recovered);
    assert!(recovered.stderr.is_empty());
}
#[test]
fn installed_binary_checks_a_real_source_proof_file() {
    let path = file(
        "def identity (x : Nat) : Nat := x\ntheorem self (x : Nat) : identity x = x := by rfl\ntheorem symm (x y : Nat) (h : x = y) : y = x := by rw [h]\n",
    );
    let before = std::fs::read(&path).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["check-source", "--json"])
        .arg(&path)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let text = String::from_utf8(output.stdout).unwrap();
    for required in [
        "\"schema\":\"fln.source-check/1\"",
        "\"outcome\":\"complete\"",
        "\"authority\":true",
        "\"commands\":3",
        "\"theorems\":2",
        "\"executed\":false",
    ] {
        assert!(text.contains(required), "{text}");
    }
    assert!(output.stderr.is_empty());
    assert_eq!(std::fs::read(&path).unwrap(), before);
    assert_eq!(
        std::fs::read_dir(path.parent().unwrap()).unwrap().count(),
        1
    );
}

#[test]
fn installed_anonymous_examples_check_silently_execute_queries_and_recover() {
    let text = "example : Type := Nat\nexample : Nat := 7\nexample : 2 + 2 = 4 := by rfl\ndef answer := 42\n";
    let path = file(text);
    let checked = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["check-source", "--json"])
        .arg(&path)
        .output()
        .unwrap();
    assert!(checked.status.success(), "{checked:?}");
    assert!(checked.stderr.is_empty());
    let json = String::from_utf8(checked.stdout).unwrap();
    for expected in ["\"commands\":4", "\"theorems\":0", "\"executed\":false"] {
        assert!(json.contains(expected), "{json}");
    }
    let program = format!("{text}#eval answer\n");
    std::fs::write(&path, &program).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg(&path)
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"42\n");
    assert!(output.stderr.is_empty());
    let output = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["run", "--json"])
        .arg(&path)
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    assert!(
        String::from_utf8(output.stdout)
            .unwrap()
            .contains("\"finalValue\":42")
    );
    assert!(output.stderr.is_empty());

    std::fs::write(&path, format!("{program}example : 0 = 1 := by rfl\n")).unwrap();
    let bad = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg(&path)
        .output()
        .unwrap();
    assert_eq!(bad.status.code(), Some(1), "{bad:?}");
    let diagnostic = String::from_utf8_lossy(&bad.stdout);
    assert!(
        diagnostic.starts_with(&format!("42\n{}:6:0: error: ", path.display())),
        "{bad:?}"
    );
    assert!(diagnostic.contains("not definitionally equal"), "{bad:?}");
    assert!(bad.stderr.is_empty(), "{bad:?}");
    std::fs::write(&path, &program).unwrap();
    let recovered = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg(&path)
        .output()
        .unwrap();
    assert!(recovered.status.success(), "{recovered:?}");
    assert_eq!(recovered.stdout, b"42\n");
    assert!(recovered.stderr.is_empty());
    assert_eq!(std::fs::read_to_string(&path).unwrap(), program);
}
#[test]
fn later_files_can_use_prior_theorems_and_failure_emits_no_partial_success() {
    let one = file("theorem self (x : Nat) : x = x := by rfl");
    let two = file("theorem reuse (x : Nat) : x = x := by apply self");
    let args = vec![
        "check-source".into(),
        "--json".into(),
        one.clone().into_os_string(),
        two.clone().into_os_string(),
    ];
    let output = run(args.clone());
    assert_eq!(output.exit_code, 0, "{}", output.stderr);
    assert!(output.stdout.contains("\"files\":2"));
    std::fs::write(two, "theorem bad : 1 = 2 := by rfl").unwrap();
    let output = run(args);
    assert_eq!(output.exit_code, 1);
    assert!(output.stdout.is_empty());
    assert_rfl_refused_at(&output.stderr, "file 1, command 1, byte 0:");
    assert!(!output.stderr.contains("\"outcome\":\"complete\""));
}
#[test]
fn byte_budget_is_aggregate_and_duplicate_options_are_refused() {
    let path = file("def x : Nat := 1");
    let output = run(vec![
        "check-source".into(),
        "--json".into(),
        "--max-bytes=20".into(),
        path.clone().into_os_string(),
        path.clone().into_os_string(),
    ]);
    assert_eq!(output.exit_code, 3);
    assert!(output.stdout.is_empty());
    assert!(output.stderr.contains("\"authority\":false"));
    for flags in [
        vec!["--json", "--json"],
        vec!["--max-bytes=20", "--max-bytes=30"],
    ] {
        let args = std::iter::once(OsString::from("check-source"))
            .chain(flags.into_iter().map(OsString::from))
            .chain(std::iter::once(path.clone().into_os_string()))
            .collect();
        assert_ne!(run(args).exit_code, 0);
    }
}
#[test]
fn unsupported_commands_never_execute_and_end_of_options_preserves_dash_paths() {
    let path = file("#eval 1");
    let output = run(vec![
        "check-source".into(),
        "--json".into(),
        "--".into(),
        path.clone().into_os_string(),
    ]);
    assert_ne!(output.exit_code, 0);
    assert!(output.stdout.is_empty());
    assert!(output.stderr.contains("\"authority\":false"));
    let dir = path.parent().unwrap();
    std::fs::write(dir.join("-proof.lean"), "theorem same : 7 = 7 := by rfl").unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_fln"))
        .current_dir(dir)
        .args(["check-source", "--", "-proof.lean"])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn installed_binary_checks_quantified_simp_and_selected_definition_proofs() {
    let example = fln_core::checked_workspace_root!().join("examples/native_simplification.lean");
    let output = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["check-source", "--json"])
        .arg(example)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let text = String::from_utf8(output.stdout).unwrap();
    for field in [
        "\"commands\":7",
        "\"theorems\":7",
        "\"executed\":false",
        "\"outcome\":\"complete\"",
    ] {
        assert!(text.contains(field), "{text}");
    }
    assert!(output.stderr.is_empty());
}

#[test]
fn a_late_simp_failure_does_not_emit_partial_success_for_prior_files() {
    let one =
        file("theorem contract (f : Nat -> Nat) (x : Nat) (h : f x = x) : f x = x := by exact h");
    let two = file(
        "theorem use (f : Nat -> Nat) (x : Nat) (h : f x = x) : f (f x) = x := by simp only [contract f, h]",
    );
    let args = vec![
        "check-source".into(),
        "--json".into(),
        one.into_os_string(),
        two.clone().into_os_string(),
    ];
    let complete = run(args.clone());
    assert_eq!(complete.exit_code, 0, "{}", complete.stderr);
    std::fs::write(two, "theorem bad : 1 = 2 := by simp only []").unwrap();
    let refused = run(args);
    assert_ne!(refused.exit_code, 0);
    assert!(refused.stdout.is_empty());
    assert!(!refused.stderr.contains("\"outcome\":\"complete\""));
}

#[test]
fn installed_binary_resolves_source_instances_across_files_without_execution() {
    let one = file(
        "instance (priority := 2000) seven : Inhabited Nat := Inhabited.mk 7\ninstance constantFunction {A : Type} [Inhabited A] : Inhabited (Nat -> A) := Inhabited.mk (fun x => default)",
    );
    let two = file(
        "def dictionary : Inhabited Nat := inferInstance\ndef nested : Nat -> Nat -> Nat := default\ntheorem computes : nested 1 2 = 7 := by rfl",
    );
    let output = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["check-source", "--json"])
        .arg(&one)
        .arg(&two)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(output.stderr.is_empty());
    let text = String::from_utf8(output.stdout).unwrap();
    for required in [
        "\"files\":2",
        "\"commands\":5",
        "\"theorems\":1",
        "\"executed\":false",
    ] {
        assert!(text.contains(required), "{text}");
    }
    std::fs::write(&two, "theorem falseDefault : default = 8 := by rfl").unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["check-source", "--json"])
        .arg(one)
        .arg(two)
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(
        output.stdout.is_empty(),
        "late failure must not expose successful prefix"
    );
    assert_rfl_refused_at(
        &String::from_utf8_lossy(&output.stderr),
        "file 1, command 2, byte 0:",
    );
}

#[test]
fn installed_binary_checks_local_dictionaries_and_conditional_instance_rewrites() {
    let one = file(
        "def consume (i : Inhabited Nat) : Nat := 0\ntheorem rule (P : Prop) [i : Inhabited Nat] (hp : P) : consume i = 0 := by rfl",
    );
    let two = file(
        "def dictionary (i : Inhabited Nat) : Inhabited Nat := inferInstance\ntheorem selected (i : Inhabited Nat) : dictionary i = i := by rfl\ntheorem use (P : Prop) (hp : P) : consume instInhabitedNat = 0 := by simp only [rule P, hp]",
    );
    let args = vec![
        "check-source".into(),
        "--json".into(),
        one.into_os_string(),
        two.clone().into_os_string(),
    ];
    let complete = run(args.clone());
    assert_eq!(complete.exit_code, 0, "{}", complete.stderr);
    for required in [
        "\"files\":2",
        "\"commands\":5",
        "\"theorems\":3",
        "\"executed\":false",
    ] {
        assert!(complete.stdout.contains(required), "{}", complete.stdout);
    }
    std::fs::write(
        two,
        "theorem wrong (i : Inhabited Nat) : default = 0 := by rfl",
    )
    .unwrap();
    let refused = run(args);
    assert_ne!(refused.exit_code, 0);
    assert!(refused.stdout.is_empty());
    assert_rfl_refused_at(&refused.stderr, "file 1, command 2, byte 0:");
}

#[test]
fn installed_binary_checks_source_defined_records_and_recursive_classes() {
    let example = fln_core::checked_workspace_root!().join("examples/native_records.lean");
    let output = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["check-source", "--json"])
        .arg(example)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let text = String::from_utf8(output.stdout).unwrap();
    for required in [
        "\"commands\":8",
        "\"theorems\":2",
        "\"executed\":false",
        "\"authority\":true",
    ] {
        assert!(text.contains(required), "{text}");
    }
    assert!(output.stderr.is_empty());
}

#[test]
fn later_record_file_failure_emits_no_successful_prefix_or_class_registration() {
    let one = file("class Choice (A : Type) where\n  value : A");
    let two = file(
        "instance natChoice : Choice Nat := Choice.mk 13\ntheorem bad : Choice.value = 14 := by rfl",
    );
    let output = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["check-source", "--json"])
        .arg(one)
        .arg(two)
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
    let error = String::from_utf8_lossy(&output.stderr);
    assert_rfl_refused_at(&error, "file 1, command 2, byte 48:");
    assert!(!error.contains("\"outcome\":\"complete\""));
}

#[test]
fn installed_binary_checks_named_fields_and_dependent_projection_chains() {
    let path = file(include_str!("../../../examples/native_record_values.lean"));
    let before = std::fs::read(&path).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["check-source", "--json"])
        .arg(&path)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.contains("\"commands\":10"), "{text}");
    assert!(text.contains("\"theorems\":4"), "{text}");
    assert!(text.contains("\"executed\":false"), "{text}");
    assert_eq!(std::fs::read(&path).unwrap(), before);
}

#[test]
fn late_record_field_failure_emits_no_success_or_output_artifacts() {
    let prefix = file("structure Point where\n  x : Nat\ndef point : Point := { x := 7 }");
    let suffix = file("def failure : Nat := point.unknown");
    let output = run(vec![
        "check-source".into(),
        "--json".into(),
        prefix.into_os_string(),
        suffix.into_os_string(),
    ]);
    assert_ne!(output.exit_code, 0);
    assert!(output.stdout.is_empty());
    assert!(
        output
            .stderr
            .contains("Invalid field `unknown`: The environment does not contain `Point.unknown`"),
        "{}",
        output.stderr
    );
}

#[test]
fn installed_binary_checks_function_dictionaries_and_refuses_late_false_proofs() {
    let one = file(
        "class Choice (A : Type) where\n  value : A\n\
         instance natChoice : Choice Nat := Choice.mk 11\n\
         def dictionary : Nat -> Choice Nat := inferInstance",
    );
    let two = file("theorem result : dictionary 7 = natChoice := by rfl");
    let bad = file("theorem wrong : dictionary 7 = Choice.mk 12 := by rfl");
    for (last, success) in [(&two, true), (&bad, false), (&two, true)] {
        let output = Command::new(env!("CARGO_BIN_EXE_fln"))
            .args(["check-source", "--json"])
            .arg(&one)
            .arg(last)
            .output()
            .unwrap();
        assert_eq!(
            output.status.success(),
            success,
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        if success {
            let text = String::from_utf8(output.stdout).unwrap();
            for required in [
                "\"commands\":4",
                "\"theorems\":1",
                "\"files\":2",
                "\"authority\":true",
                "\"executed\":false",
            ] {
                assert!(text.contains(required), "{text}");
            }
            assert!(output.stderr.is_empty());
        } else {
            assert!(output.stdout.is_empty());
            assert_rfl_refused_at(
                &String::from_utf8_lossy(&output.stderr),
                "file 1, command 3, byte 0:",
            );
        }
    }
}

#[test]
fn installed_binary_checks_instance_dependent_field_receivers_atomically() {
    let prefix = file(
        "structure Point where\n  x : Nat\n\
         def point [Inhabited Nat] : Point := { x := default }",
    );
    let good = file(
        "theorem dotted : point.x = 0 := by rfl\n\
         theorem parenthesized : (point).x = 0 := by rfl",
    );
    let bad = file("theorem wrong : point.x = 1 := by rfl");
    for (suffix, success) in [(&good, true), (&bad, false), (&good, true)] {
        let output = Command::new(env!("CARGO_BIN_EXE_fln"))
            .args(["check-source", "--json"])
            .arg(&prefix)
            .arg(suffix)
            .output()
            .unwrap();
        assert_eq!(
            output.status.success(),
            success,
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        if success {
            let text = String::from_utf8(output.stdout).unwrap();
            for required in [
                "\"commands\":4",
                "\"theorems\":2",
                "\"files\":2",
                "\"authority\":true",
                "\"executed\":false",
            ] {
                assert!(text.contains(required), "{text}");
            }
            assert!(output.stderr.is_empty());
        } else {
            assert!(output.stdout.is_empty());
            assert_rfl_refused_at(
                &String::from_utf8_lossy(&output.stderr),
                "file 1, command 2, byte 0:",
            );
        }
    }
}

#[test]
fn installed_binary_checks_type_position_instances_and_header_refusal_with_recovery() {
    let prefix = file(
        "class Factory where\n  carrier : Type\n  produce : carrier\n\
         instance natFactory : Factory := { carrier := Nat, produce := 7 }",
    );
    let good = file(
        "def keep [Factory] (x : Factory.carrier) : Factory.carrier := x\n\
         def answer : Nat := keep (Factory.produce : Factory.carrier)\n\
         theorem result : answer = 7 := by rfl",
    );
    let bad = file(
        "def inferred {A : Type} [Inhabited A] : Type := A\n\
         def bad (n : Nat) : inferred := n",
    );
    let wrong = file("theorem wrong : Factory.produce = (8 : Nat) := by rfl");
    for (suffix, success) in [(&good, true), (&bad, false), (&wrong, false), (&good, true)] {
        let before = std::fs::read(suffix).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_fln"))
            .args(["check-source", "--json"])
            .arg(&prefix)
            .arg(suffix)
            .output()
            .unwrap();
        assert_eq!(
            output.status.success(),
            success,
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        if success {
            let text = String::from_utf8(output.stdout).unwrap();
            for required in [
                "\"commands\":5",
                "\"theorems\":1",
                "\"files\":2",
                "\"authority\":true",
                "\"executed\":false",
            ] {
                assert!(text.contains(required), "{text}");
            }
            assert!(output.stderr.is_empty());
        } else {
            assert!(output.stdout.is_empty());
            assert!(!output.stderr.is_empty());
            assert!(!String::from_utf8_lossy(&output.stderr).contains("\"outcome\":\"complete\""));
        }
        assert_eq!(std::fs::read(suffix).unwrap(), before);
        assert_eq!(
            std::fs::read_dir(suffix.parent().unwrap()).unwrap().count(),
            1
        );
    }
}

#[test]
fn installed_binary_checks_inductive_constructors_and_recursor_computation_atomically() {
    let prefix = file("inductive Chain where | nil | cons (head : Nat) (tail : Chain)");
    let good = file(
        "def chain : Chain := Chain.cons 3 Chain.nil\n\
                     theorem count : Chain.rec 0 (fun n tail ih => ih + 1) chain = 1 := by rfl",
    );
    let bad = file(
        "theorem wrong : Chain.rec 0 (fun n tail ih => ih + 1) (Chain.cons 3 Chain.nil) = 2 := by rfl",
    );
    for (suffix, success) in [(&good, true), (&bad, false), (&good, true)] {
        let before = std::fs::read(suffix).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_fln"))
            .args(["check-source", "--json"])
            .arg(&prefix)
            .arg(suffix)
            .output()
            .unwrap();
        assert_eq!(
            output.status.success(),
            success,
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        if success {
            let text = String::from_utf8(output.stdout).unwrap();
            for required in [
                "\"commands\":3",
                "\"theorems\":1",
                "\"files\":2",
                "\"authority\":true",
                "\"executed\":false",
            ] {
                assert!(text.contains(required), "{text}");
            }
            assert!(output.stderr.is_empty());
        } else {
            assert!(output.stdout.is_empty());
            assert_rfl_refused_at(
                &String::from_utf8_lossy(&output.stderr),
                "file 1, command 1, byte 0:",
            );
        }
        assert_eq!(std::fs::read(suffix).unwrap(), before);
        assert_eq!(
            std::fs::read_dir(suffix.parent().unwrap()).unwrap().count(),
            1
        );
    }
}

#[test]
fn installed_binary_checks_defaults_updates_and_late_failure_without_partial_success() {
    let prefix = file(
        "structure Config where\n  base : Nat := 3\n  twice : Nat := base + base\ndef custom : Config := { base := 7 }\ndef copied := { custom with base := 20 }",
    );
    let good = file(
        "theorem ok : custom.twice = 14 := by rfl\ntheorem retained : copied.twice = 14 := by rfl",
    );
    let bad = file("theorem wrong : copied.twice = 40 := by rfl");
    for (suffix, success) in [(&good, true), (&bad, false), (&good, true)] {
        let output = Command::new(env!("CARGO_BIN_EXE_fln"))
            .args(["check-source", "--json"])
            .arg(&prefix)
            .arg(suffix)
            .output()
            .unwrap();
        assert_eq!(
            output.status.success(),
            success,
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        if success {
            let text = String::from_utf8(output.stdout).unwrap();
            for expected in [
                "\"commands\":5",
                "\"theorems\":2",
                "\"files\":2",
                "\"authority\":true",
                "\"executed\":false",
            ] {
                assert!(text.contains(expected), "{text}");
            }
            assert!(output.stderr.is_empty());
        } else {
            assert!(output.stdout.is_empty());
            assert_rfl_refused_at(
                &String::from_utf8_lossy(&output.stderr),
                "file 1, command 3, byte 0:",
            );
        }
    }
}

#[test]
fn installed_binary_checks_constructor_matches_and_refuses_an_invalid_unused_branch() {
    let prefix = file(
        "inductive Item (A : Type) where | none | some (value : A)\n\
         def get (item : Item Nat) : Nat := match item with | .none => 0 | .some n => n\n\
         def predecessor (n : Nat) : Nat := match n with | .zero => 0 | .succ k => k",
    );
    let good = file(
        "theorem payload : get (Item.some 12) = 12 := by rfl\ntheorem pred : predecessor 6 = 5 := by rfl",
    );
    let bad = file("def invalid : Nat := match true with | true => 0 | false => (0 : String)");
    for (suffix, success) in [(&good, true), (&bad, false), (&good, true)] {
        let output = Command::new(env!("CARGO_BIN_EXE_fln"))
            .args(["check-source", "--json"])
            .arg(&prefix)
            .arg(suffix)
            .output()
            .unwrap();
        assert_eq!(
            output.status.success(),
            success,
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        if success {
            let text = String::from_utf8(output.stdout).unwrap();
            for expected in [
                "\"commands\":5",
                "\"theorems\":2",
                "\"files\":2",
                "\"authority\":true",
                "\"executed\":false",
            ] {
                assert!(text.contains(expected), "{text}");
            }
            assert!(output.stderr.is_empty());
        } else {
            // The pin refuses `(0 : String)` while elaborating (no `OfNat String 0`)
            // and accepts the same branch at `(0 : Nat)`.
            assert!(output.stdout.is_empty());
            assert!(
                String::from_utf8_lossy(&output.stderr).contains("\"outcome\":\"elaboration\""),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
        }
    }
}

#[test]
fn installed_binary_checks_recursive_functions_and_never_publishes_a_bad_suffix() {
    let prefix = file(
        "def sumAcc (n : Nat) (acc : Nat) : Nat := match n with | .zero => acc | .succ k => sumAcc k (acc + n)\ndef add (n : Nat) (m : Nat) : Nat := match n with | .zero => m | .succ k => let smaller := add k; smaller (m + 1)",
    );
    let good =
        file("theorem sum_ok : sumAcc 4 7 = 17 := by rfl\ntheorem add_ok : add 3 5 = 8 := by rfl");
    let bad = file(
        "def loop (n : Nat) (acc : Nat) : Nat := match n with | .zero => acc | .succ k => let unused := loop n acc; 0",
    );
    let false_proof = file("theorem bad_sum : sumAcc 4 7 = 18 := by rfl");
    for (suffix, success) in [
        (&good, true),
        (&bad, false),
        (&false_proof, false),
        (&good, true),
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_fln"))
            .args(["check-source", "--json"])
            .arg(&prefix)
            .arg(suffix)
            .output()
            .unwrap();
        assert_eq!(
            output.status.success(),
            success,
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        if success {
            let text = String::from_utf8(output.stdout).unwrap();
            for expected in [
                "\"commands\":4",
                "\"theorems\":2",
                "\"files\":2",
                "\"authority\":true",
                "\"executed\":false",
            ] {
                assert!(text.contains(expected), "{text}");
            }
            assert!(output.stderr.is_empty());
        } else {
            assert!(output.stdout.is_empty());
            assert!(!output.stderr.is_empty());
        }
    }
}

#[test]
fn installed_binary_uses_recursive_computed_types_without_guessing_stuck_majors() {
    let prefix = file(
        "def Tower (n : Nat) : Type := match n with | .zero => Nat | .succ k => Tower k -> Tower k",
    );
    let good = file(
        "def identity : Tower 1 := fun x => x\ntheorem ok : identity (9 : Nat) = (9 : Nat) := by rfl",
    );
    let bad = file("def ambiguous (n : Nat) : Tower n := fun x => x");
    // `identity`'s domain is `Tower 0`, as at the pin, which has no `OfNat (Tower 0) 9` (2026-10-10).
    let bare = file("def identity : Tower 1 := fun x => x\ntheorem ok : identity 9 = 9 := by rfl");
    for (suffix, success) in [(&good, true), (&bad, false), (&bare, false), (&good, true)] {
        let output = Command::new(env!("CARGO_BIN_EXE_fln"))
            .args(["check-source", "--json"])
            .arg(&prefix)
            .arg(suffix)
            .output()
            .unwrap();
        assert_eq!(
            output.status.success(),
            success,
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        if success {
            let text = String::from_utf8(output.stdout).unwrap();
            for expected in ["\"commands\":3", "\"theorems\":1", "\"executed\":false"] {
                assert!(text.contains(expected), "{text}");
            }
            assert!(output.stderr.is_empty());
        } else {
            assert!(output.stdout.is_empty());
            assert!(!output.stderr.is_empty());
        }
    }
}

#[test]
fn installed_binary_checks_real_induction_and_dependent_case_proofs() {
    let path = file(include_str!("../../../examples/native_induction.lean"));
    let output = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["check-source", "--json"])
        .arg(path)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let text = String::from_utf8(output.stdout).unwrap();
    for expected in [
        "\"commands\":12",
        // Pin: 20, 10 of them seed-gated, and `unpack._proof_1`, a proof shape we lack
        // (module notes).
        "\"theorems\":9",
        "\"authority\":true",
        "\"executed\":false",
    ] {
        assert!(text.contains(expected), "{text}");
    }
    assert!(output.stderr.is_empty());
}

#[test]
fn failed_induction_branches_never_publish_a_multi_file_success_prefix() {
    let prefix = file("def zero (n : Nat) : Nat := match n with | .zero => 0 | .succ k => zero k");
    let good = file(
        "theorem zero_ok (n : Nat) : zero n = 0 := by induction n with | zero => rfl | succ k ih => exact ih",
    );
    let unfinished = file(
        "theorem zero_ok (n : Nat) : zero n = 0 := by cases n with | zero => rfl | succ k => assumption",
    );
    let false_proof = file(
        "theorem false_proof (n : Nat) : 0 = 1 := by cases n with | zero => rfl | succ k => rfl",
    );
    for (suffix, success) in [
        (&good, true),
        (&unfinished, false),
        (&false_proof, false),
        (&good, true),
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_fln"))
            .args(["check-source", "--json"])
            .arg(&prefix)
            .arg(suffix)
            .output()
            .unwrap();
        assert_eq!(
            output.status.success(),
            success,
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        if success {
            let text = String::from_utf8(output.stdout).unwrap();
            for expected in [
                "\"commands\":2",
                "\"theorems\":1",
                "\"files\":2",
                "\"executed\":false",
            ] {
                assert!(text.contains(expected), "{text}");
            }
            assert!(output.stderr.is_empty());
        } else {
            assert!(output.stdout.is_empty());
            assert!(!output.stderr.is_empty());
        }
    }
}

#[test]
fn installed_binary_checks_generic_collection_laws_through_both_checkers() {
    let path = file(include_str!(
        "../../../examples/native_parameterized_recursion.lean"
    ));
    let output = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["check-source", "--json"])
        .arg(path)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let text = String::from_utf8(output.stdout).unwrap();
    for expected in [
        "\"commands\":14",
        // Pin: 25, 12 of them seed-gated (module notes).
        "\"theorems\":13",
        "\"authority\":true",
        "\"executed\":false",
    ] {
        assert!(text.contains(expected), "{text}");
    }
    assert!(output.stderr.is_empty());
}

#[test]
fn failed_generic_collection_proofs_do_not_publish_a_multi_file_prefix() {
    let prefix = file("inductive Seq (A : Type) where | nil | cons (head : A) (tail : Seq A)");
    let good = file("theorem valid : (Seq.nil : Seq Nat) = Seq.nil := by rfl");
    let bad = file("theorem invalid : Seq.cons 1 Seq.nil = Seq.cons 2 Seq.nil := by rfl");
    for (suffix, success) in [(&good, true), (&bad, false), (&good, true)] {
        let output = Command::new(env!("CARGO_BIN_EXE_fln"))
            .args(["check-source", "--json"])
            .arg(&prefix)
            .arg(suffix)
            .output()
            .unwrap();
        assert_eq!(
            output.status.success(),
            success,
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        if success {
            let text = String::from_utf8(output.stdout).unwrap();
            for expected in [
                "\"commands\":2",
                "\"theorems\":1",
                "\"files\":2",
                "\"executed\":false",
            ] {
                assert!(text.contains(expected), "{text}");
            }
            assert!(output.stderr.is_empty());
        } else {
            assert!(output.stdout.is_empty());
            assert!(!output.stderr.is_empty());
        }
    }
}

#[test]
fn installed_binary_checks_indexed_declarations_and_refuses_wrong_lengths() {
    // The original example deliberately retains the pin's postponed-family
    // refusal in reference_differential.tsv. This positive control fixes P.
    let source = include_str!("../../../examples/native_indexed.lean").replace(
        "Witness.intro 7 true",
        "Witness.intro (P := fun _ => Bool) 7 true",
    );
    let prefix = file(&source);
    let bad = file("def wrong : Vec Nat 0 := two");
    for success in [true, false, true] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_fln"));
        command.args(["check-source", "--json"]).arg(&prefix);
        if !success {
            command.arg(&bad);
        }
        let output = command.output().unwrap();
        assert_eq!(
            output.status.success(),
            success,
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        if success {
            let json = String::from_utf8(output.stdout).unwrap();
            for required in ["\"commands\":8", "\"theorems\":3", "\"executed\":false"] {
                assert!(json.contains(required), "{json}");
            }
            assert!(output.stderr.is_empty());
        } else {
            assert!(output.stdout.is_empty());
            assert!(!output.stderr.is_empty());
        }
    }
}

/// `examples/native_indexed_elimination.lean` is refused by the pin (a `def` by
/// `induction` needs the code generator's unsupported `Vec.rec`, and
/// `Witness`'s two indices are promoted to parameters, so `intro` binds no
/// field). This is the same file in pin syntax: recursion by equations,
/// induction over the genuine `Vec` index, and `cases` on the promoted
/// dependent telescope `Witness A P a value`.
const INDEXED_ELIMINATION: &str = r#"inductive Vec (A : Type) : Nat -> Type where
  | nil : Vec A 0
  | cons (n : Nat) (head : A) (tail : Vec A n) : Vec A (Nat.succ n)

def length {A : Type} : (n : Nat) -> Vec A n -> Nat
  | _, .nil => 0
  | _, .cons k _ tail => Nat.succ (length k tail)

theorem length_ok {A : Type} (n : Nat) (xs : Vec A n) : length n xs = n := by
  induction xs with
  | nil => rfl
  | cons k x tail ih => simp only [length, ih]

def copy {A : Type} : (n : Nat) -> Vec A n -> Vec A n
  | _, .nil => Vec.nil
  | _, .cons k x tail => Vec.cons k x (copy k tail)

theorem copy_ok {A : Type} (n : Nat) (xs : Vec A n) : copy n xs = xs := by
  induction xs with
  | nil => rfl
  | cons k x tail ih => simp only [copy, ih]

def two : Vec Nat 2 := Vec.cons 1 7 (Vec.cons 0 9 Vec.nil)
theorem length_two : length 2 two = 2 := by rfl
theorem copy_two : copy 2 two = two := by rfl

inductive Witness (A : Type) (P : A -> Type) : forall a : A, P a -> Type where
  | intro (a : A) (value : P a) : Witness A P a value

def extract {A : Type} {P : A -> Type} (a : A) (value : P a)
    (w : Witness A P a value) : P a := by
  cases w with
  | intro => exact value

theorem dependent_example :
    extract (P := fun x => Bool) 3 true (Witness.intro (P := fun x => Bool) 3 true) = true := by rfl
"#;

#[test]
fn installed_binary_checks_indexed_induction_and_dependent_cases() {
    check_then_refuse_suffixes(
        INDEXED_ELIMINATION,
        &[
            "\"commands\":11",
            // Pin: 16. We add 4 inlined-match proofs, and lack 6 seed-gated lemmas and
            // `extract._proof_1`, a proof shape (module notes).
            "\"theorems\":13",
            "\"authority\":true",
            "\"executed\":false",
        ],
        // The old example's alternative names fields for the promoted indices.
        &[(
            "theorem named (w : Witness Nat (fun x => Bool) 3 true) : True := by\n  cases w with\n  | intro x v => exact True.intro\n",
            Some(ELIMINATION_ARITY),
        )],
    );
}

#[test]
fn indexed_proof_failure_emits_no_success_and_does_not_poison_the_next_check() {
    let prefix = file(
        "inductive Vec (A : Type) : Nat -> Type where | nil : Vec A 0 | cons (n : Nat) (head : A) (tail : Vec A n) : Vec A (Nat.succ n)",
    );
    let good = file(
        "theorem same {A : Type} (n : Nat) (xs : Vec A n) : n = n := by cases xs with | nil => rfl | cons k x tail => rfl",
    );
    let bad = file(
        "theorem false (n : Nat) (xs : Vec Nat n) : n = 0 := by cases xs with | nil => rfl | cons k x tail => rfl",
    );
    for (suffix, success) in [(&good, true), (&bad, false), (&good, true)] {
        let output = Command::new(env!("CARGO_BIN_EXE_fln"))
            .args(["check-source", "--json"])
            .arg(&prefix)
            .arg(suffix)
            .output()
            .unwrap();
        assert_eq!(
            output.status.success(),
            success,
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        if success {
            assert!(output.stderr.is_empty());
        } else {
            assert!(output.stdout.is_empty());
            assert_rfl_refused_at(
                &String::from_utf8_lossy(&output.stderr),
                "file 1, command 1, byte 0:",
            );
        }
    }
}

#[test]
fn installed_binary_checks_indexed_matches_without_publishing_failed_prefixes() {
    let prefix = file(
        "inductive Vec (A : Type) : Nat -> Type where | nil : Vec A 0 | cons (n : Nat) (head : A) (tail : Vec A n) : Vec A (Nat.succ n)\ndef rebuild {A : Type} (n : Nat) (xs : Vec A n) : Vec A n := match xs with | .nil => Vec.nil | .cons k x tail => Vec.cons k x tail",
    );
    let good =
        file("theorem checked : rebuild 1 (Vec.cons 0 7 Vec.nil) = Vec.cons 0 7 Vec.nil := by rfl");
    let bad =
        file("theorem wrong : rebuild 1 (Vec.cons 0 7 Vec.nil) = Vec.cons 0 9 Vec.nil := by rfl");
    let before = std::fs::read(&prefix).unwrap();
    for (suffix, success) in [(&good, true), (&bad, false), (&good, true)] {
        let output = Command::new(env!("CARGO_BIN_EXE_fln"))
            .args(["check-source", "--json"])
            .arg(&prefix)
            .arg(suffix)
            .output()
            .unwrap();
        assert_eq!(
            output.status.success(),
            success,
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        if success {
            assert!(output.stderr.is_empty());
            let json = String::from_utf8(output.stdout).unwrap();
            for required in [
                "\"commands\":3",
                "\"theorems\":1",
                "\"files\":2",
                "\"executed\":false",
            ] {
                assert!(json.contains(required), "{json}");
            }
        } else {
            assert!(output.stdout.is_empty());
            assert_eq!(output.status.code(), Some(1));
            assert_rfl_refused_at(
                &String::from_utf8_lossy(&output.stderr),
                "file 1, command 2, byte 0:",
            );
        }
        assert_eq!(std::fs::read(&prefix).unwrap(), before);
        assert_eq!(
            std::fs::read_dir(prefix.parent().unwrap()).unwrap().count(),
            1
        );
    }
}

#[test]
fn installed_binary_refuses_hidden_match_hypotheses_and_checks_real_assumptions() {
    for (source, success) in [
        (
            "theorem hidden (n : Nat) : 0 = 0 := match n with | .zero => rfl | .succ k => by assumption",
            false,
        ),
        (
            "theorem real (n : Nat) (h : 0 = 0) : 0 = 0 := match n with | .zero => rfl | .succ k => by assumption",
            true,
        ),
    ] {
        let path = file(source);
        let output = Command::new(env!("CARGO_BIN_EXE_fln"))
            .args(["check-source", "--json"])
            .arg(&path)
            .output()
            .unwrap();
        assert_eq!(
            output.status.success(),
            success,
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        if success {
            assert!(output.stderr.is_empty());
        } else {
            assert!(output.stdout.is_empty());
            assert!(!output.stderr.is_empty());
        }
    }
}

#[test]
fn installed_binary_checks_dependent_index_recursion_and_retains_failure_isolation() {
    // Keep the original negative example/ledger unchanged. Each call in this
    // positive variant states the family before checking its indexed value.
    let source = include_str!("../../../examples/native_dependent_indices.lean")
        .replace("Trace.step 1 2", "Trace.step (P := fun _ => Bool) 1 2")
        .replace(
            "Trace.stop 1 true",
            "Trace.stop (P := fun _ => Bool) 1 true",
        )
        .replace(
            "rebuild 2 false trace",
            "rebuild (P := fun _ => Bool) 2 false trace",
        )
        .replace(
            "copyTrace 2 false trace",
            "copyTrace (P := fun _ => Bool) 2 false trace",
        )
        .replace(
            "depth 2 false trace",
            "depth (P := fun _ => Bool) 2 false trace",
        );
    let prefix = file(&source);
    // Fix the family before testing the false equality, so the pin reaches
    // the intended `rfl` refusal rather than an underconstrained argument.
    let bad = file("theorem bad : depth (P := fun _ => Bool) 2 false trace = 0 := by rfl");
    for success in [true, false, true] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_fln"));
        command.args(["check-source", "--json"]).arg(&prefix);
        if !success {
            command.arg(&bad);
        }
        let output = command.output().unwrap();
        assert_eq!(
            output.status.success(),
            success,
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        if success {
            let json = String::from_utf8(output.stdout).unwrap();
            // Pin: 11. We add 44 inlined-match proofs and lack 5 seed-gated lemmas (module notes).
            for required in ["\"commands\":9", "\"theorems\":50", "\"executed\":false"] {
                assert!(json.contains(required), "{json}");
            }
            assert!(output.stderr.is_empty());
        } else {
            assert!(output.stdout.is_empty());
            assert!(!output.stderr.is_empty());
        }
    }
}

#[test]
fn installed_binary_checks_inductive_propositions_and_atomic_refusals() {
    let prefix = file(include_str!("../../../examples/native_propositions.lean"));
    let before = std::fs::read(&prefix).unwrap();
    let bad = file("theorem impossible : Below 3 0 := Below.refl");
    let extract = file(
        "def witness (A : Type) (P : A -> Prop) (h : HasWitness A P) : A := by cases h with | intro a hp => exact a",
    );
    for suffix in [None, Some(&bad), Some(&extract), None] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_fln"));
        command.args(["check-source", "--json"]).arg(&prefix);
        if let Some(path) = suffix {
            command.arg(path);
        }
        let output = command.output().unwrap();
        assert_eq!(
            output.status.success(),
            suffix.is_none(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        if suffix.is_none() {
            let json = String::from_utf8(output.stdout).unwrap();
            for expected in [
                "\"commands\":15",
                "\"theorems\":8",
                "\"authority\":true",
                "\"executed\":false",
            ] {
                assert!(json.contains(expected), "{json}");
            }
            assert!(output.stderr.is_empty());
        } else {
            assert!(output.stdout.is_empty());
            assert!(!output.stderr.is_empty());
        }
        assert_eq!(std::fs::read(&prefix).unwrap(), before);
    }
}

#[test]
fn installed_constructor_equality_checks_real_proofs_and_failure_isolation() {
    let prefix = file(include_str!(
        "../../../examples/native_constructor_equality.lean"
    ));
    let invalid = file("theorem bad (h : 7 = 7) : 0 = 1 := by contradiction");
    for success in [true, false, true] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_fln"));
        command.args(["check-source", "--json"]).arg(&prefix);
        if !success {
            command.arg(&invalid);
        }
        let output = command.output().unwrap();
        assert_eq!(
            output.status.success(),
            success,
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        if success {
            let json = String::from_utf8(output.stdout).unwrap();
            // Pin: 14, 6 of them seed-gated (module notes).
            for required in ["\"commands\":11", "\"theorems\":8", "\"executed\":false"] {
                assert!(json.contains(required), "{json}");
            }
        } else {
            assert!(output.stdout.is_empty());
            assert!(!output.stderr.is_empty());
        }
    }
}

#[test]
fn constructor_equality_example_crosses_the_installed_checker() {
    let source = include_str!("../../../examples/native_constructor_equalities.lean");
    let input = file(source);
    let bytes = std::fs::read(&input).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["check-source", "--json"])
        .arg(&input)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let json = String::from_utf8(output.stdout).unwrap();
    for expected in [
        "\"commands\":9",
        "\"theorems\":7",
        "\"authority\":true",
        "\"executed\":false",
    ] {
        assert!(json.contains(expected), "{json}");
    }
    assert!(output.stderr.is_empty());
    assert_eq!(std::fs::read(&input).unwrap(), bytes);
    assert_eq!(
        std::fs::read_dir(input.parent().unwrap()).unwrap().count(),
        1
    );
}

#[test]
fn failed_constructor_proofs_do_not_publish_or_poison_an_earlier_file() {
    let prefix = file(include_str!(
        "../../../examples/native_constructor_equalities.lean"
    ));
    let suffix = file(
        "theorem falseProof (a b : Nat) (h : Nat.succ a = Nat.succ b) : 0 = 1 := by\n  injection h with field\n  rfl",
    );
    for good in [true, false, true] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_fln"));
        command.args(["check-source", "--json"]).arg(&prefix);
        if !good {
            command.arg(&suffix);
        }
        let output = command.output().unwrap();
        assert_eq!(
            output.status.success(),
            good,
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        if good {
            assert!(output.stderr.is_empty());
            assert!(
                String::from_utf8(output.stdout)
                    .unwrap()
                    .contains("\"commands\":9")
            );
        } else {
            assert!(output.stdout.is_empty());
            assert!(!output.stderr.is_empty());
        }
    }
}

#[test]
fn installed_heterogeneous_equality_checks_bridges_substitution_and_failure_isolation() {
    let prefix = file(include_str!(
        "../../../examples/native_heterogeneous_equality.lean"
    ));
    let bad = file("theorem invalid : HEq 0 1 := by rfl");
    for valid in [true, false, true] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_fln"));
        command.args(["check-source", "--json"]).arg(&prefix);
        if !valid {
            command.arg(&bad);
        }
        let output = command.output().unwrap();
        assert_eq!(
            output.status.success(),
            valid,
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        if valid {
            let result = String::from_utf8(output.stdout).unwrap();
            // Eight theorems, and `Certificate.valid`: the projection of a proof field is a
            // theorem, as at the pin.
            for field in ["\"commands\":10", "\"theorems\":9", "\"executed\":false"] {
                assert!(result.contains(field), "{result}");
            }
            assert!(output.stderr.is_empty());
        } else {
            assert!(output.stdout.is_empty());
            assert!(!output.stderr.is_empty());
        }
    }
}

/// `examples/native_index_refinement.lean` in pin syntax (the pin refuses the
/// example: `end` is a keyword, and `PairAt`'s and `Witness`'s indices are
/// promoted to parameters, so `mk` and `intro` bind no fields). `cases` still
/// refines `Vec`'s non-variable indices `Nat.succ n` and `2`, and eliminates the
/// impossible `Diagonal 0 1` with no alternatives.
const INDEX_REFINEMENT: &str = r#"inductive Vec (A : Type) : Nat -> Type where
  | nil : Vec A 0
  | cons (n : Nat) (head : A) (tail : Vec A n) : Vec A (Nat.succ n)

def head {A : Type} (n : Nat) (xs : Vec A (Nat.succ n)) : A := by
  cases xs with
  | cons k x tail => exact x

def tail {A : Type} (n : Nat) (xs : Vec A (Nat.succ n)) : Vec A n := by
  cases xs with
  | cons k x rest => exact rest

def second (xs : Vec Nat 2) : Nat := by
  cases xs with
  | cons k x rest =>
    cases rest with
    | cons j y last => exact y

theorem head_ok : head 1 (Vec.cons 1 7 (Vec.cons 0 9 Vec.nil)) = 7 := by rfl
theorem tail_ok : tail 1 (Vec.cons 1 7 (Vec.cons 0 9 Vec.nil)) = Vec.cons 0 9 Vec.nil := by rfl
theorem second_ok : second (Vec.cons 1 7 (Vec.cons 0 9 Vec.nil)) = 9 := by rfl

inductive PairAt : Nat -> Nat -> Type where
  | mk (a b : Nat) : PairAt a b

def repeated (n : Nat) (p : PairAt n n) : Nat := by
  cases p with
  | mk => exact n + n

theorem repeated_ok : repeated 7 (PairAt.mk 7 7) = 14 := by rfl

inductive Witness (A : Type) (P : A -> Type) : forall a : A, P a -> Type where
  | intro (a : A) (value : P a) : Witness A P a value

def getWitness (w : Witness Nat (fun x => Bool) 7 true) : Bool := by
  cases w with
  | intro => exact true

theorem witness_ok : getWitness (Witness.intro (P := fun x => Bool) 7 true) = true := by rfl

inductive Diagonal : Nat -> Nat -> Type where
  | mk (n : Nat) : Diagonal n n

def impossible (x : Diagonal 0 1) : Nat := by cases x
"#;

#[test]
fn installed_fixed_index_cases_preserve_checked_computation_and_batch_isolation() {
    check_then_refuse_suffixes(
        INDEX_REFINEMENT,
        &[
            "\"commands\":15",
            // Pin: 26, 8 of them seed-gated. For their proof shapes we add 22 on `head`, `second`
            // and `tail`, and lack `getWitness._proof_1` and `repeated._proof_1` (module notes).
            "\"theorems\":38",
            "\"executed\":false",
            "\"authority\":true",
        ],
        &[
            // False: the refined `Vec Nat 1` gives no proof of `0 = 1`.
            (
                "theorem invalid (xs : Vec Nat 1) : 0 = 1 := by cases xs with | cons k x tail => rfl",
                None,
            ),
            // The old example's fields for `PairAt`'s promoted indices.
            (
                "def named (p : PairAt 7 7) : Nat := by\n  cases p with\n  | mk a b => exact a + b\n",
                Some(ELIMINATION_ARITY),
            ),
        ],
    );
}

/// `examples/native_constrained_matching.lean` in pin syntax. The pin refuses
/// the example: `PairAt`, `Witness` and `Cell` have promoted indices, so only
/// `_` may stand in those constructor positions, and `second` names the `cons`
/// length field that its literal indices `2` and `1` fix. `match` still refines
/// `Vec`'s non-variable indices and `Choice 1`.
const CONSTRAINED_MATCHING: &str = r#"inductive Vec (A : Type) : Nat -> Type where
  | nil : Vec A 0
  | cons (n : Nat) (head : A) (tail : Vec A n) : Vec A (Nat.succ n)

def head {A : Type} (n : Nat) (xs : Vec A (Nat.succ n)) : A := match xs with
  | .cons k x rest => x

def tail {A : Type} (n : Nat) (xs : Vec A (Nat.succ n)) : Vec A n := match xs with
  | .cons k x rest => rest

def second (xs : Vec Nat 2) : Nat := match xs with
  | .cons _ x rest => match rest with
    | .cons _ y remaining => y

theorem head_ok : head 0 (Vec.cons 0 9 Vec.nil) = 9 := by rfl
theorem tail_ok : tail 0 (Vec.cons 0 9 Vec.nil) = Vec.nil := by rfl
theorem second_ok : second (Vec.cons 1 5 (Vec.cons 0 9 Vec.nil)) = 9 := by rfl

inductive PairAt : Nat -> Nat -> Type where
  | mk (a b : Nat) : PairAt a b

def total (n : Nat) (x : PairAt n n) : Nat := match x with
  | .mk _ _ => n + n

theorem total_ok : total 7 (PairAt.mk 7 7) = 14 := by rfl

inductive Witness (A : Type) (P : A -> Type) : forall a : A, P a -> Type where
  | intro (a : A) (v : P a) : Witness A P a v

def extract (w : Witness Nat (fun x => Bool) 7 true) : Bool := match w with
  | .intro _ _ => true

theorem extract_ok : extract (Witness.intro (P := fun x => Bool) 7 true) = true := by rfl

inductive Choice : Nat -> Type where
  | absent : Choice 0
  | first (x : Nat) : Choice 1
  | second (x : Nat) : Choice 1

def keep (x : Choice 1) : Choice 1 := match x with
  | .first n => Choice.first n
  | rest => rest

theorem keep_ok : keep (Choice.second 9) = Choice.second 9 := by rfl

inductive Cell : Nat -> Type where
  | make (x : Nat) : Cell x

def readIndex (n : Nat) (cell : Cell n) : Nat := match cell with
  | .make _ => let retained := n; retained

theorem cell_reconstructed (n : Nat) (cell : Cell n) : cell = Cell.make n := match cell with
  | .make _ => rfl

theorem index_ok : readIndex 9 (Cell.make 9) = 9 := by rfl
"#;

#[test]
fn installed_fixed_index_matches_check_real_terms_and_recover_after_failure() {
    check_then_refuse_suffixes(
        CONSTRAINED_MATCHING,
        &[
            "\"commands\":20",
            // Pin: 23. We add 39 inlined-match proofs and lack 15 seed-gated lemmas (module notes).
            "\"theorems\":47",
            "\"authority\":true",
            "\"executed\":false",
        ],
        &[
            // False: the refined `Vec Nat 1` gives no proof of `0 = 1`.
            (
                "theorem bad (xs : Vec Nat 1) : 0 = 1 := match xs with | .cons _ x rest => rfl",
                None,
            ),
            // The old example's named variables in `PairAt`'s parameter positions.
            (
                "def named (n : Nat) (x : PairAt n n) : Nat := match x with\n  | .mk a b => a + b\n",
                Some(INACCESSIBLE_PARAMETER),
            ),
        ],
    );
}

/// `examples/native_induction_specialization.lean` in pin syntax. `Walk 3` is
/// a promoted parameter, so `induction` keeps `3` fixed and binds no field for
/// it; `TreeAt`'s index is promoted too, so its two recursive children get
/// separate hypotheses. The example's induction on `Vec A (Nat.succ n)` and on
/// `Diagonal 0 1` is refused by the pin (the index is not a variable), so the
/// non-variable index is refined by `cases` here, with `induction` on the
/// remaining variable-indexed tail.
const PROMOTED_INDUCTION: &str = r#"inductive Walk : Nat -> Type where
  | done (n : Nat) : Walk n
  | step (n : Nat) (child : Walk n) : Walk n

def copyWalk (n : Nat) : Walk n -> Walk n
  | .done _ => Walk.done n
  | .step _ child => Walk.step n (copyWalk n child)

theorem copy_at_three (w : Walk 3) : copyWalk 3 w = w := by
  induction w with
  | done => rfl
  | step child ih => simp only [copyWalk, ih]

def zeroAcc (n : Nat) (w : Walk n) (acc : Nat) : Nat := match w with
  | .done _ => 0
  | .step _ child => zeroAcc n child (acc + 1)

theorem arbitrary_accumulator (w : Walk 3) (acc : Nat) : zeroAcc 3 w acc = 0 := by
  induction w generalizing acc with
  | done => rfl
  | step child ih => simp only [zeroAcc, ih]

inductive TreeAt (A : Type) : Nat -> Type where
  | leaf (n : Nat) (value : A) : TreeAt A n
  | fork (n : Nat) (left right : TreeAt A n) : TreeAt A n

def copyTree {A : Type} (n : Nat) : TreeAt A n -> TreeAt A n
  | .leaf _ value => TreeAt.leaf n value
  | .fork _ left right => TreeAt.fork n (copyTree n left) (copyTree n right)

theorem two_children {A : Type} (n : Nat) (t : TreeAt A n) : copyTree n t = t := by
  induction t with
  | leaf value => rfl
  | fork left right ihl ihr => simp only [copyTree, ihl, ihr]

inductive Vec (A : Type) : Nat -> Type where
  | nil : Vec A 0
  | cons (n : Nat) (head : A) (tail : Vec A n) : Vec A (Nat.succ n)

def copyVec {A : Type} : (n : Nat) -> Vec A n -> Vec A n
  | _, .nil => Vec.nil
  | _, .cons k x rest => Vec.cons k x (copyVec k rest)

def nonemptyHead {A : Type} (n : Nat) (xs : Vec A (Nat.succ n)) : A := by
  cases xs with
  | cons k x rest => exact x

theorem head_value : nonemptyHead 0 (Vec.cons 0 7 Vec.nil) = 7 := by rfl

theorem nonempty_copy {A : Type} (n : Nat) (xs : Vec A (Nat.succ n)) : copyVec (Nat.succ n) xs = xs := by
  cases xs with
  | cons k x rest =>
    simp only [copyVec]
    induction rest generalizing x with
    | nil => rfl
    | cons j y tail ih => simp only [copyVec, ih]

theorem dependent_scope (w : Walk 3) (h : w = w) (P : w = w -> Prop) (hp : P h) : P h := by
  induction w with
  | done => exact hp
  | step child ih => exact hp

inductive Diagonal : Nat -> Nat -> Type where
  | mk (n : Nat) : Diagonal n n

def impossible (d : Diagonal 0 1) : Nat := by cases d
"#;

#[test]
fn installed_promoted_index_induction_checks_both_engines_without_partial_success() {
    check_then_refuse_suffixes(
        PROMOTED_INDUCTION,
        &[
            "\"commands\":16",
            // Pin: 38. We add 2 inlined-match proofs and, for their shape, 5 more on
            // `nonemptyHead`, and lack 18 seed-gated lemmas (module notes).
            "\"theorems\":27",
            "\"executed\":false",
            "\"authority\":true",
        ],
        &[
            // False: no induction hypothesis proves `0 = 1`.
            (
                "theorem bad (w : Walk 3) : 0 = 1 := by induction w with | done => rfl | step child ih => exact ih",
                None,
            ),
            // The old suffix names a field for the promoted `3`.
            (
                "theorem bad (w : Walk 3) : 0 = 1 := by induction w with | done k => rfl | step k child ih => exact ih",
                Some(ELIMINATION_ARITY),
            ),
            // The old example's `induction` on the non-variable index `Nat.succ n`.
            (
                "def headByInduction {A : Type} (n : Nat) (xs : Vec A (Nat.succ n)) : A := by\n  induction xs with\n  | cons k x rest ih => exact x\n",
                Some(INDUCTION_INDEX_NOT_VARIABLE),
            ),
            // The old example's `induction` on the impossible `Diagonal 0 1`.
            (
                "def impossibleByInduction (d : Diagonal 0 1) : Nat := by induction d\n",
                Some(INDUCTION_INDEX_NOT_VARIABLE),
            ),
            // The old example's `TreeAt A n n`: the promoted parameter `n` is
            // also the remaining index, so the motive cannot be assigned.
            (
                "inductive Twin (A : Type) : Nat -> Nat -> Type where\n  | leaf (n : Nat) (value : A) : Twin A n n\n  | fork (n : Nat) (left right : Twin A n n) : Twin A n n\n\ntheorem twin_children {A : Type} (n : Nat) (t : Twin A n n) : t = t := by\n  induction t with\n  | leaf value => rfl\n  | fork left right ihl ihr => rfl\n",
                Some(INDUCTION_MOTIVE_MISMATCH),
            ),
        ],
    );
}

/// `examples/native_constrained_induction.lean` (refused by the pin) in pin
/// syntax. `Loop 7` and `Trace A P (f a) v` eliminate with their promoted
/// parameters fixed, so the child hypotheses are unconditional; the example's
/// conditional `ih rest (HEq.refl 7) (HEq.refl rest)` does not exist in the
/// pin. A length proof at the non-variable index `Nat.succ n` refines it with
/// `cases`, then inducts on the variable-indexed tail.
const PROMOTED_INDUCTION_PROOFS: &str = r#"inductive Loop : Nat -> Type where
  | seed (n : Nat) : Loop n
  | step (n : Nat) (rest : Loop n) : Loop n

def copyLoop (n : Nat) : Loop n -> Loop n
  | .seed _ => Loop.seed n
  | .step _ rest => Loop.step n (copyLoop n rest)

theorem fixed_copy (x : Loop 7) : copyLoop 7 x = x := by
  induction x with
  | seed => rfl
  | step rest ih => simp only [copyLoop, ih]

theorem accumulator_copy (x : Loop 7) (acc : Nat) : copyLoop 7 x = x := by
  induction x generalizing acc with
  | seed => rfl
  | step rest ih => simp only [copyLoop, ih (acc + 1)]

inductive Vec (A : Type) : Nat -> Type where
  | nil : Vec A 0
  | cons (n : Nat) (head : A) (tail : Vec A n) : Vec A (Nat.succ n)

def length : (n : Nat) -> Vec Nat n -> Nat
  | _, .nil => 0
  | _, .cons k _ tail => Nat.succ (length k tail)

theorem positive_length (n : Nat) (xs : Vec Nat (Nat.succ n)) : length (Nat.succ n) xs = Nat.succ n := by
  cases xs with
  | cons k x tail =>
    simp only [length]
    induction tail with
    | nil => rfl
    | cons j y rest ih => simp only [length, ih]

theorem copy_computes : copyLoop 7 (Loop.step 7 (Loop.seed 7)) = Loop.step 7 (Loop.seed 7) := by rfl

theorem length_computes : length 2 (Vec.cons 1 3 (Vec.cons 0 9 Vec.nil)) = 2 := by rfl

inductive Trace (A : Type) (P : A -> Type) : forall a : A, P a -> Type where
  | base (a : A) (v : P a) : Trace A P a v
  | step (a : A) (v : P a) (child : Trace A P a v) : Trace A P a v

def traceCopy {A : Type} {P : A -> Type} (a : A) (v : P a) : Trace A P a v -> Trace A P a v
  | .base _ _ => Trace.base a v
  | .step _ _ child => Trace.step a v (traceCopy a v child)

theorem dependent_copy (A : Type) (P : A -> Type) (f : A -> A) (a : A) (v : P (f a))
    (value : Trace A P (f a) v) : traceCopy (f a) v value = value := by
  induction value with
  | base => rfl
  | step child ih => simp only [traceCopy, ih]
"#;

#[test]
fn installed_promoted_index_induction_checks_proofs_and_rejects_a_false_suffix() {
    check_then_refuse_suffixes(
        PROMOTED_INDUCTION_PROOFS,
        &[
            "\"commands\":12",
            // Pin: 27. We add 2 inlined-match proofs and lack 15 seed-gated lemmas (module notes).
            "\"theorems\":14",
            "\"authority\":true",
            "\"executed\":false",
        ],
        &[
            // False: the hypotheses in scope do not prove `0 = 1`.
            (
                "theorem bad (x : Loop 7) : 0 = 1 := by\n  induction x with\n  | seed => rfl\n  | step rest ih => assumption",
                None,
            ),
            // The old suffix: `induction` on the non-variable index of `Vec Nat 1`.
            (
                "theorem bad (xs : Vec Nat 1) : 0 = 1 := by\n  induction xs with\n  | cons k x tail ih => exact ih tail (HEq.refl 1) (HEq.refl tail)",
                Some(INDUCTION_INDEX_NOT_VARIABLE),
            ),
        ],
    );
}

/// `examples/native_constrained_recursion.lean` in pin syntax. `Walk`,
/// `TreeAt` and `Trace` have promoted indices, so their constructor patterns
/// put `_` in the parameter positions (the example's named variables there are
/// refused by the pin), and the implicit `P` of `Trace` is given explicitly
/// where the pin cannot infer it.
const FIXED_PARAMETER_RECURSION: &str = r#"inductive Walk : Nat -> Type where
  | done (n : Nat) : Walk n
  | step (n : Nat) (child : Walk n) : Walk n

def copyAtSeven (w : Walk 7) : Walk 7 := match w with
  | .done _ => Walk.done 7
  | .step _ child => Walk.step 7 (copyAtSeven child)

def countFrom (w : Walk 7) (acc : Nat) : Nat := match w with
  | .done _ => acc
  | .step _ child => countFrom child (acc + 1)

def sample : Walk 7 := Walk.step 7 (Walk.step 7 (Walk.done 7))
theorem copied : copyAtSeven sample = sample := by rfl
theorem counted : countFrom sample 4 = 6 := by rfl

theorem copy_identity (w : Walk 7) : copyAtSeven w = w := by
  induction w with
  | done => rfl
  | step child ih => simp only [copyAtSeven, ih]

inductive TreeAt : Nat -> Nat -> Type where
  | leaf (a b : Nat) : TreeAt a b
  | fork (a b : Nat) (left right : TreeAt a b) : TreeAt a b

def sizeRepeated (n : Nat) (tree : TreeAt n n) : Nat := match tree with
  | .leaf _ _ => 1
  | .fork _ _ left right => sizeRepeated n left + sizeRepeated n right

theorem two_leaves : sizeRepeated 3 (TreeAt.fork 3 3 (TreeAt.leaf 3 3) (TreeAt.leaf 3 3)) = 2 := by rfl

def combine (w : Walk 7) (a b : Nat) : Nat := match w with
  | .done _ => a * 10 + b
  | .step _ child =>
    let next : Nat -> Nat -> Nat := fun v => combine child v;
    next a (b + 1)

theorem partial_application : combine sample 3 5 = 37 := by rfl

inductive Trace (A : Type) (P : A -> Type) : forall a : A, P a -> Type where
  | base (a : A) (v : P a) : Trace A P a v
  | step (a : A) (v : P a) (child : Trace A P a v) : Trace A P a v

def traceDepth {A : Type} {P : A -> Type} (f : A -> A) (a : A) (v : P (f a))
    (t : Trace A P (f a) v) (acc : Nat) : Nat := match t with
  | .base _ _ => acc
  | .step _ _ child => traceDepth f a v child (acc + 1)

def traceSample : Trace Nat (fun n => Bool) 7 true :=
  Trace.step (P := fun n => Bool) 7 true (Trace.base (P := fun n => Bool) 7 true)
theorem dependent_indices : traceDepth (P := fun n => Bool) Nat.succ 6 true traceSample 4 = 5 := by rfl
"#;

#[test]
fn installed_fixed_parameter_recursion_checks_computations_proofs_and_failure_recovery() {
    check_then_refuse_suffixes(
        FIXED_PARAMETER_RECURSION,
        &[
            "\"commands\":16",
            // Pin: 23, 15 of them seed-gated (module notes).
            "\"theorems\":8",
            "\"authority\":true",
            "\"executed\":false",
        ],
        &[
            // Non-terminating: recurses on `w` itself rather than on `child`.
            (
                "def bad (w : Walk 7) : Nat := match w with | .done _ => 0 | .step _ child => let ignored := bad w; 0",
                None,
            ),
            // The old suffix names variables in `Walk`'s parameter position.
            (
                "def bad (w : Walk 7) : Nat := match w with | .done n => 0 | .step n child => let ignored := bad w; 0",
                Some(INACCESSIBLE_PARAMETER),
            ),
        ],
    );
}

#[test]
fn installed_local_proofs_are_checked_and_never_publish_a_false_suffix() {
    let prefix = file(include_str!("../../../examples/native_local_proofs.lean"));
    let false_suffix = file("theorem bad : 0 = 0 := by\n  have unused : String := 1\n  rfl");
    let original = std::fs::read(&prefix).unwrap();
    for valid in [true, false, true] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_fln"));
        command.args(["check-source", "--json"]).arg(&prefix);
        if !valid {
            command.arg(&false_suffix);
        }
        let output = command.output().unwrap();
        assert_eq!(
            output.status.success(),
            valid,
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        if valid {
            let json = String::from_utf8(output.stdout).unwrap();
            for expected in [
                "\"commands\":12",
                // Pin: 13, 3 of them seed-gated (module notes).
                "\"theorems\":10",
                "\"executed\":false",
                "\"authority\":true",
            ] {
                assert!(json.contains(expected), "{json}");
            }
        } else {
            assert!(output.stdout.is_empty());
            assert!(!output.stderr.is_empty());
        }
        assert_eq!(std::fs::read(&prefix).unwrap(), original);
    }
}

#[test]
fn installed_pattern_matrices_check_all_files_and_preserve_failure_isolation() {
    let prefix = file(include_str!(
        "../../../examples/native_pattern_matrices.lean"
    ));
    let bad = file("theorem invalid : swapped 3 7 = 3 := by rfl");
    let original = std::fs::read(&prefix).unwrap();
    for valid in [true, false, true] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_fln"));
        command.args(["check-source", "--json"]).arg(&prefix);
        if !valid {
            command.arg(&bad);
        }
        let output = command.output().unwrap();
        assert_eq!(
            output.status.success(),
            valid,
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        if valid {
            let json = String::from_utf8(output.stdout).unwrap();
            for field in [
                "\"commands\":15",
                // Pin: 17. We add 28 inlined-match proofs and lack 9 seed-gated lemmas
                // (module notes).
                "\"theorems\":36",
                "\"executed\":false",
                "\"authority\":true",
            ] {
                assert!(json.contains(field), "{json}");
            }
        } else {
            assert!(output.stdout.is_empty());
            assert!(!output.stderr.is_empty());
        }
        assert_eq!(std::fs::read(&prefix).unwrap(), original);
    }
}

/// `examples/native_matrix_recursion.lean` in pin syntax. The pin refuses the
/// example: `Seq` is already an Init declaration (renamed `Chain` here), and
/// `zipVec` names the second vector's length field, which the first fixes. The
/// example's recursive matrix over `Walk 7` becomes `alternate` over `Vec`:
/// the pin-syntax `Walk` matrix (`| .done _, _ => 7 | ...`) is accepted by
/// the pin but refused by FrankenLean, a gap recorded with this rewrite.
const MATRIX_RECURSION: &str = r#"-- Recursive matrix programs and a proof for every input.
inductive Chain (A : Type) where
  | nil
  | cons (value : A) (tail : Chain A)

def zipSum (xs ys : Chain Nat) : Chain Nat := match xs, ys with
  | .nil, _ => Chain.nil
  | .cons x xt, .nil => Chain.nil
  | .cons x xt, .cons y yt => Chain.cons (x + y) (zipSum xt yt)

theorem zip_example : zipSum (Chain.cons 1 (Chain.cons 2 Chain.nil)) (Chain.cons 3 (Chain.cons 4 Chain.nil)) = Chain.cons 4 (Chain.cons 6 Chain.nil) := by rfl

inductive Vec (A : Type) : Nat -> Type where
  | nil : Vec A 0
  | cons (n : Nat) (head : A) (tail : Vec A n) : Vec A (Nat.succ n)

def zipVec (n : Nat) (xs ys : Vec Nat n) : Vec Nat n := match xs, ys with
  | .nil, .nil => Vec.nil
  | .cons k x xt, .cons _ y yt => Vec.cons k (x + y) (zipVec k xt yt)

theorem vector_example : zipVec 2 (Vec.cons 1 1 (Vec.cons 0 2 Vec.nil)) (Vec.cons 1 3 (Vec.cons 0 4 Vec.nil)) = Vec.cons 1 4 (Vec.cons 0 6 Vec.nil) := by rfl

def copyMatrix (n : Nat) (b : Bool) : Nat := match n, b with
  | .zero, _ => 0
  | .succ k, _ => Nat.succ (copyMatrix k b)

theorem copy_all (n : Nat) (b : Bool) : copyMatrix n b = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [copyMatrix, ih]

def accumulate (n : Nat) (flag : Bool) (acc : Nat) : Nat := match n, flag with
  | .zero, _ => acc
  | .succ k, true => accumulate k false (acc + 1)
  | .succ k, false => accumulate k true (acc + 2)

theorem accumulated : accumulate 4 true 10 = 16 := by rfl

def alternate : (n : Nat) -> Vec Nat n -> Bool -> Nat
  | _, .nil, _ => 7
  | _, .cons k _ tail, true => alternate k tail false + 1
  | _, .cons k _ tail, false => alternate k tail true + 2

theorem alternate_ok : alternate 2 (Vec.cons 1 0 (Vec.cons 0 0 Vec.nil)) true = 10 := by rfl

def sumNested (xs : Chain (Chain Nat)) : Nat := match xs with
  | .nil => 0
  | .cons .nil tail => sumNested tail
  | .cons (.cons x inner) tail => x + sumNested tail

theorem nested_ok : sumNested (Chain.cons (Chain.cons 3 Chain.nil) (Chain.cons (Chain.cons 4 Chain.nil) Chain.nil)) = 7 := by rfl

def zipWith {A B C : Type} (f : A -> B -> C) (xs : Chain A) (ys : Chain B) : Chain C := match xs, ys with
  | .nil, _ => Chain.nil
  | .cons x xt, .nil => Chain.nil
  | .cons x xt, .cons y yt => Chain.cons (f x y) (zipWith f xt yt)

theorem polymorphic_ok : zipWith (fun x y => x + y) (Chain.cons 4 Chain.nil) (Chain.cons 5 Chain.nil) = Chain.cons 9 Chain.nil := by rfl
"#;

#[test]
fn installed_recursive_matrices_compute_check_proofs_and_isolate_failed_suffixes() {
    check_then_refuse_suffixes(
        MATRIX_RECURSION,
        &[
            "\"commands\":16",
            // Pin: 19. We add 18 inlined-match proofs and lack 10 seed-gated lemmas (module notes).
            "\"theorems\":27",
            "\"authority\":true",
            "\"executed\":false",
        ],
        &[
            // False: `copyMatrix 2 true` computes 2.
            ("theorem invalid : copyMatrix 2 true = 3 := by rfl", None),
            // The old example's named variable in `Walk`'s parameter position.
            (
                "inductive Walk : Nat -> Type where\n  | done (n : Nat) : Walk n\n  | step (n : Nat) (child : Walk n) : Walk n\n\ndef named (w : Walk 7) : Nat := match w with\n  | .done k => k\n  | .step k child => named child\n",
                Some(INACCESSIBLE_PARAMETER),
            ),
        ],
    );
}

#[test]
fn installed_equation_definitions_check_real_terms_and_reject_late_failures() {
    let prefix = file(include_str!("../../../examples/native_equations.lean"));
    let bad = file("def invalid : Bool -> Nat | true => 0 | false => let unused : String := 1; 0");
    let original = std::fs::read(&prefix).unwrap();
    for valid in [true, false, true] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_fln"));
        command.args(["check-source", "--json"]).arg(&prefix);
        if !valid {
            command.arg(&bad);
        }
        let result = command.output().unwrap();
        assert_eq!(
            result.status.success(),
            valid,
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        if valid {
            let json = String::from_utf8(result.stdout).unwrap();
            for expected in [
                "\"commands\":15",
                // Pin: also 19, but not the same 19: we add 10 inlined-match proofs and lack 10
                // seed-gated lemmas (module notes).
                "\"theorems\":19",
                "\"authority\":true",
                "\"executed\":false",
            ] {
                assert!(json.contains(expected), "{json}");
            }
        } else {
            assert!(result.stdout.is_empty());
            assert!(!result.stderr.is_empty());
        }
        assert_eq!(std::fs::read(&prefix).unwrap(), original);
    }
}

#[test]
fn installed_pattern_functions_check_callbacks_and_isolate_invalid_branches() {
    let prefix = file(include_str!(
        "../../../examples/native_pattern_functions.lean"
    ));
    let invalid = file(
        "theorem bad : 0 = 0 := by\n  have ignored : Bool -> Nat := fun | true => 1 | false => (1 : String)\n  rfl",
    );
    let before = std::fs::read(&prefix).unwrap();
    for valid in [true, false, true] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_fln"));
        command.args(["check-source", "--json"]).arg(&prefix);
        if !valid {
            command.arg(&invalid);
        }
        let output = command.output().unwrap();
        assert_eq!(
            output.status.success(),
            valid,
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        if valid {
            let json = String::from_utf8(output.stdout).unwrap();
            for field in [
                "\"commands\":14",
                "\"theorems\":6",
                "\"authority\":true",
                "\"executed\":false",
            ] {
                assert!(json.contains(field), "{json}");
            }
        } else {
            assert!(output.stdout.is_empty());
            assert!(!output.stderr.is_empty());
        }
        assert_eq!(std::fs::read(&prefix).unwrap(), before);
    }
}

#[test]
fn installed_structural_selection_checks_later_inputs_without_partial_success() {
    let prefix = file(include_str!(
        "../../../examples/native_structural_selection.lean"
    ));
    let invalid =
        file("def bad : Bool -> Nat -> Nat | b, .zero => 0 | b, .succ k => bad b (Nat.succ k)");
    let original = std::fs::read(&prefix).unwrap();
    for valid in [true, false, true] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_fln"));
        command.args(["check-source", "--json"]).arg(&prefix);
        if !valid {
            command.arg(&invalid);
        }
        let output = command.output().unwrap();
        assert_eq!(
            output.status.success(),
            valid,
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        if valid {
            let json = String::from_utf8(output.stdout).unwrap();
            for field in [
                "\"commands\":9",
                // Pin: 11. We add 2 inlined-match proofs and lack 5 seed-gated lemmas
                // (module notes).
                "\"theorems\":8",
                "\"executed\":false",
                "\"authority\":true",
            ] {
                assert!(json.contains(field), "{json}");
            }
        } else {
            assert!(output.stdout.is_empty());
            assert!(!output.stderr.is_empty());
        }
        assert_eq!(std::fs::read(&prefix).unwrap(), original);
    }
}

#[test]
fn installed_literal_patterns_compute_and_preserve_failed_suffix_isolation() {
    let prefix = file(include_str!(
        "../../../examples/native_literal_patterns.lean"
    ));
    let invalid = file("theorem bad : huge 340282366920938463463374607431768211457 = 17 := by rfl");
    let original = std::fs::read(&prefix).unwrap();
    for valid in [true, false, true] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_fln"));
        command.args(["check-source", "--json"]).arg(&prefix);
        if !valid {
            command.arg(&invalid);
        }
        let result = command.output().unwrap();
        assert_eq!(
            result.status.success(),
            valid,
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        if valid {
            let json = String::from_utf8(result.stdout).unwrap();
            for required in [
                "\"commands\":12",
                // Pin: 13, 4 of them seed-gated (module notes).
                "\"theorems\":9",
                "\"authority\":true",
                "\"executed\":false",
            ] {
                assert!(json.contains(required), "{json}");
            }
        } else {
            assert!(result.stdout.is_empty());
            assert!(!result.stderr.is_empty());
        }
        assert_eq!(std::fs::read(&prefix).unwrap(), original);
    }
}

/// The example folds `Accessible` with its recursor directly. The pin refuses it at line 24
/// ("code generator does not support recursor `Accessible.rec`"), and so does the installed
/// check-source in its default mode (bead `franken_lean-z8j.1.6.6`); executing it is the
/// `frontier` lane. The refusal publishes nothing and leaves the file as it was.
#[test]
fn installed_function_children_refuse_direct_recursor_folds_as_the_pin_does() {
    let prefix = file(include_str!(
        "../../../examples/native_function_children.lean"
    ));
    let before = std::fs::read(&prefix).unwrap();
    for _ in 0..2 {
        let result = Command::new(env!("CARGO_BIN_EXE_fln"))
            .args(["check-source", "--json"])
            .arg(&prefix)
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&result.stderr);
        assert!(!result.status.success(), "{stderr}");
        assert!(result.stdout.is_empty(), "{stderr}");
        assert!(
            stderr.contains("code generator does not support recursor `Accessible.rec` yet"),
            "{stderr}"
        );
        assert_eq!(std::fs::read(&prefix).unwrap(), before);
    }
}

#[test]
fn installed_constructor_tactics_check_fields_and_isolate_a_failed_suffix() {
    let prefix = file(include_str!(
        "../../../examples/native_constructor_tactics.lean"
    ));
    let invalid = file("theorem bad : Both (0 = 0) (0 = 1) := by constructor; rfl; rfl");
    let bytes = std::fs::read(&prefix).unwrap();
    for valid in [true, false, true] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_fln"));
        command.args(["check-source", "--json"]).arg(&prefix);
        if !valid {
            command.arg(&invalid);
        }
        let result = command.output().unwrap();
        assert_eq!(
            result.status.success(),
            valid,
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        if valid {
            let json = String::from_utf8(result.stdout).unwrap();
            for expected in [
                "\"commands\":12",
                "\"theorems\":5",
                "\"authority\":true",
                "\"executed\":false",
            ] {
                assert!(json.contains(expected), "{json}");
            }
        } else {
            assert!(result.stdout.is_empty());
            assert!(!result.stderr.is_empty());
        }
        assert_eq!(std::fs::read(&prefix).unwrap(), bytes);
    }
}

#[test]
fn installed_constructor_fallback_preserves_instance_obligations_and_failed_suffixes() {
    let prefix = file(
        "class Missing where\n value : Nat\ninductive Pick where\n | needs (unused : Nat) [Missing] : Pick\n | ready (value : Nat) : Pick\ndef chosen : Pick := by constructor; exact 7\ntheorem checked : chosen = Pick.ready 7 := by rfl",
    );
    let invalid = file("def bad : Pick := by left; exact 7");
    let bytes = std::fs::read(&prefix).unwrap();
    for valid in [true, false, true] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_fln"));
        command.args(["check-source", "--json"]).arg(&prefix);
        if !valid {
            command.arg(&invalid);
        }
        let result = command.output().unwrap();
        assert_eq!(
            result.status.success(),
            valid,
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        if valid {
            let json = String::from_utf8(result.stdout).unwrap();
            for expected in [
                "\"commands\":4",
                "\"theorems\":1",
                "\"authority\":true",
                "\"executed\":false",
            ] {
                assert!(json.contains(expected), "{json}");
            }
            assert!(result.stderr.is_empty());
        } else {
            // `left` applies `needs` alone and keeps its failure, as the pin's
            // `nthConstructor` does ("failed to synthesize Missing"); only
            // `constructor` moves on to the next constructor.
            assert!(result.stdout.is_empty());
            let stderr = String::from_utf8_lossy(&result.stderr);
            assert!(stderr.contains("file 1, command 4, byte 0:"), "{stderr}");
            assert!(
                stderr.contains("native instance search could not resolve all instance arguments"),
                "{stderr}"
            );
        }
        assert_eq!(std::fs::read(&prefix).unwrap(), bytes);
    }
}

#[test]
fn installed_refinement_checks_scoped_holes_and_preserves_failure_isolation() {
    let prefix = file(include_str!("../../../examples/native_refinement.lean"));
    let invalid = file("theorem invalid : 0 = 1 := by refine ?_; rfl");
    let bytes = std::fs::read(&prefix).unwrap();
    for valid in [true, false, true] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_fln"));
        command.args(["check-source", "--json"]).arg(&prefix);
        if !valid {
            command.arg(&invalid);
        }
        let result = command.output().unwrap();
        assert_eq!(
            result.status.success(),
            valid,
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        if valid {
            let json = String::from_utf8(result.stdout).unwrap();
            for expected in [
                "\"commands\":17",
                // Pin: 16, 6 of them seed-gated (module notes).
                "\"theorems\":10",
                "\"authority\":true",
                "\"executed\":false",
            ] {
                assert!(json.contains(expected), "{json}");
            }
        } else {
            assert!(result.stdout.is_empty());
            assert!(!result.stderr.is_empty());
        }
        assert_eq!(std::fs::read(&prefix).unwrap(), bytes);
    }
}

#[test]
fn installed_refinement_final_unification_agrees_with_the_pin() {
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
        .filter(|lib| lib.join("Init.olean").is_file());
    assert!(
        lib.is_some() || std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "the pinned Reference library is required"
    );
    let Some(lib) = lib else {
        eprintln!("SKIP: pinned Reference lib/lean absent");
        return;
    };
    let pinned = lib.parent().unwrap().parent().unwrap().join("bin/lean");
    assert!(pinned.is_file(), "missing pinned oracle: {pinned:?}");
    // Headerless inputs exercise the installed command's implicit Init import,
    // rather than the source engine's seed environment or an explicit prelude.
    let accepted = "theorem simple (n : Nat) : n = n := by refine Eq.refl ?_";
    let path = file(accepted);
    let root = path.parent().unwrap();
    let programs = [
        (accepted, 0, false),
        (
            "def identity {A : Type} (x : A) : A := x\ntheorem same (n : Nat) : identity n = n := by refine Eq.refl ?_",
            0,
            false,
        ),
        (
            "theorem simple (n : Nat) : n = n := by exact Eq.refl ?_",
            0,
            false,
        ),
        (
            "def identity {A : Type} (x : A) : A := x\ntheorem same (n : Nat) : identity n = n := by exact Eq.refl ?_",
            0,
            false,
        ),
        (
            "def annotated : Nat := by refine (7 : ?_)\ntheorem computes : annotated = 7 := by rfl",
            0,
            false,
        ),
        (
            "theorem simple (n : Nat) : n = n := by refine Eq.refl ?_; exact n",
            1,
            true,
        ),
        (
            "def identity {A : Type} (x : A) : A := x\ntheorem same (n : Nat) : identity n = n := by refine Eq.refl ?_; exact n",
            1,
            true,
        ),
        (
            "def annotated : Nat := by refine (7 : ?_); exact Nat\ntheorem computes : annotated = 7 := by rfl",
            1,
            true,
        ),
        (
            "prelude\nimport Init.Tactics\nexample (α : Type) (x : α) : α := by refine x; exact x\n",
            1,
            true,
        ),
        (
            "prelude\r\nimport Init.Tactics\r\nexample (α : Type) (x : α) : α := by refine x; exact x\r\n",
            1,
            true,
        ),
        ("theorem bad (n : Nat) : n = n := Eq.refl ?_", 1, false),
        (
            "theorem bad (n m : Nat) : n = m := by exact Eq.refl ?_",
            1,
            false,
        ),
        // The final acceptance follows all five refusals, with the same import
        // reuse directory. Neither a failed file nor its holes may leak into it.
        (accepted, 0, false),
    ];
    for (index, (source, expected, no_goals)) in programs.into_iter().enumerate() {
        let name = format!("case{index}.lean");
        let source_path = root.join(&name);
        std::fs::write(&source_path, source).unwrap();
        for mut command in [
            Command::new(&pinned),
            Command::new(env!("CARGO_BIN_EXE_lean")),
        ] {
            let executable = command.get_program().to_owned();
            let output = command
                .arg(&name)
                .current_dir(root)
                .env("LEAN_PATH", &lib)
                .env("FLN_IMPORT_REUSE_DIR", root.join("records"))
                .env("LEAN_BACKTRACE", "0")
                .output()
                .unwrap();
            let stdout = String::from_utf8_lossy(&output.stdout);
            let stderr = String::from_utf8_lossy(&output.stderr);
            eprintln!(
                "{executable:?} {name}: exit={:?}\n{stdout}{stderr}",
                output.status.code()
            );
            assert_eq!(
                output.status.code(),
                Some(expected),
                "{executable:?} {name}:\n{stdout}{stderr}"
            );
            if expected == 0 {
                assert!(stdout.is_empty() && stderr.is_empty(), "{stdout}{stderr}");
            } else if no_goals {
                let before = &source[..source.find("exact ").unwrap()];
                let line = before.bytes().filter(|byte| *byte == b'\n').count() + 1;
                let column = before.rsplit('\n').next().unwrap().chars().count();
                assert!(
                    stdout.starts_with(&format!("{name}:{line}:{column}:")),
                    "wrong first error position: {stdout}{stderr}"
                );
                assert!(stdout.contains("No goals to be solved"), "{stdout}{stderr}");
                assert!(stderr.is_empty(), "{stdout}{stderr}");
            }
            assert_eq!(std::fs::read(&source_path).unwrap(), source.as_bytes());
        }
    }
}

#[test]
fn installed_goal_controls_check_scopes_and_isolate_failed_suffixes() {
    let prefix = file(include_str!("../../../examples/native_goal_control.lean"));
    let invalid = file(
        "theorem bad (P : Prop) (p : P) : Both (P -> P) P := by\n  constructor\n  · intro h\n  · exact p\n  exact p",
    );
    let bytes = std::fs::read(&prefix).unwrap();
    for valid in [true, false, true] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_fln"));
        command.args(["check-source", "--json"]).arg(&prefix);
        if !valid {
            command.arg(&invalid);
        }
        let result = command.output().unwrap();
        assert_eq!(
            result.status.success(),
            valid,
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        if valid {
            let json = String::from_utf8(result.stdout).unwrap();
            for expected in [
                "\"commands\":12",
                // Pin: 13, 3 of them seed-gated (module notes).
                "\"theorems\":10",
                "\"authority\":true",
                "\"executed\":false",
            ] {
                assert!(json.contains(expected), "{json}");
            }
        } else {
            assert!(result.stdout.is_empty());
            assert!(!result.stderr.is_empty());
        }
        assert_eq!(std::fs::read(&prefix).unwrap(), bytes);
    }
}

#[test]
fn installed_tactic_sequencing_preserves_checked_frontiers_and_failure_atomicity() {
    let prefix = file(include_str!(
        "../../../examples/native_tactic_sequencing.lean"
    ));
    let invalid = file("theorem bad : Both (0 = 0) (0 = 1) := by constructor <;> rfl");
    let bytes = std::fs::read(&prefix).unwrap();
    for valid in [true, false, true] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_fln"));
        command.args(["check-source", "--json"]).arg(&prefix);
        if !valid {
            command.arg(&invalid);
        }
        let result = command.output().unwrap();
        assert_eq!(
            result.status.success(),
            valid,
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        if valid {
            let json = String::from_utf8(result.stdout).unwrap();
            for expected in [
                "\"commands\":12",
                // Pin: 13, 3 of them seed-gated (module notes).
                "\"theorems\":10",
                "\"authority\":true",
                "\"executed\":false",
            ] {
                assert!(json.contains(expected), "{json}");
            }
        } else {
            assert!(result.stdout.is_empty());
            assert!(!result.stderr.is_empty());
        }
        assert_eq!(std::fs::read(&prefix).unwrap(), bytes);
    }
}

#[test]
fn installed_tactic_alternatives_rollback_and_reject_failed_suffixes() {
    let prefix = file(include_str!(
        "../../../examples/native_tactic_alternatives.lean"
    ));
    let bad = file("theorem impossible : 0 = 1 := by first | try rfl | rfl");
    let before = std::fs::read(&prefix).unwrap();
    for valid in [true, false, true] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_fln"));
        command.args(["check-source", "--json"]).arg(&prefix);
        if !valid {
            command.arg(&bad);
        }
        let result = command.output().unwrap();
        assert_eq!(
            result.status.success(),
            valid,
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        if valid {
            let json = String::from_utf8(result.stdout).unwrap();
            for field in [
                "\"commands\":10",
                "\"theorems\":6",
                "\"authority\":true",
                "\"executed\":false",
            ] {
                assert!(json.contains(field), "{json}");
            }
        } else {
            assert!(result.stdout.is_empty());
            assert!(!result.stderr.is_empty());
        }
        assert_eq!(std::fs::read(&prefix).unwrap(), before);
    }
}

#[test]
fn installed_tactic_repetition_retains_iterations_and_rejects_failed_suffixes() {
    let prefix = file(include_str!(
        "../../../examples/native_tactic_repetition.lean"
    ));
    let invalid = file("theorem impossible : 0 = 1 := by repeat rfl");
    let original = std::fs::read(&prefix).unwrap();
    for valid in [true, false, true] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_fln"));
        command.args(["check-source", "--json"]).arg(&prefix);
        if !valid {
            command.arg(&invalid);
        }
        let result = command.output().unwrap();
        assert_eq!(
            result.status.success(),
            valid,
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        if valid {
            let text = String::from_utf8(result.stdout).unwrap();
            for field in [
                "\"commands\":12",
                "\"theorems\":8",
                "\"authority\":true",
                "\"executed\":false",
            ] {
                assert!(text.contains(field), "{text}");
            }
        } else {
            assert!(result.stdout.is_empty());
            assert!(!result.stderr.is_empty());
        }
        assert_eq!(std::fs::read(&prefix).unwrap(), original);
    }
}

#[test]
fn installed_boolean_conditionals_preserve_all_branch_obligations() {
    let prefix = file(include_str!("../../../examples/native_conditionals.lean"));
    let invalid = file("def bad : Nat := if true then 7 else (1 : String)");
    let original = std::fs::read(&prefix).unwrap();
    for valid in [true, false, true] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_fln"));
        command.args(["check-source", "--json"]).arg(&prefix);
        if !valid {
            command.arg(&invalid);
        }
        let result = command.output().unwrap();
        assert_eq!(
            result.status.success(),
            valid,
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        if valid {
            let text = String::from_utf8(result.stdout).unwrap();
            for field in [
                "\"commands\":12",
                "\"theorems\":7",
                "\"authority\":true",
                "\"executed\":false",
            ] {
                assert!(text.contains(field), "{text}");
            }
        } else {
            assert!(result.stdout.is_empty());
            assert!(!result.stderr.is_empty());
        }
        assert_eq!(std::fs::read(&prefix).unwrap(), original);
    }
}

#[test]
fn installed_decision_instances_compute_and_isolate_failed_suffixes() {
    let prefix = file(include_str!("../../../examples/native_decisions.lean"));
    let invalid = file("def forged : Decidable False := Decidable.isTrue True.intro");
    let before = std::fs::read(&prefix).unwrap();
    for valid in [true, false, true] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_fln"));
        command.args(["check-source", "--json"]).arg(&prefix);
        if !valid {
            command.arg(&invalid);
        }
        let result = command.output().unwrap();
        assert_eq!(
            result.status.success(),
            valid,
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        if valid {
            let json = String::from_utf8(result.stdout).unwrap();
            for field in [
                "\"commands\":10",
                "\"theorems\":6",
                "\"authority\":true",
                "\"executed\":false",
            ] {
                assert!(json.contains(field), "{json}");
            }
        } else {
            assert!(result.stdout.is_empty());
            assert!(!result.stderr.is_empty());
        }
        assert_eq!(std::fs::read(&prefix).unwrap(), before);
    }
}

#[test]
fn installed_decidable_cases_keep_evidence_and_reject_bad_suffixes() {
    let prefix = file(include_str!(
        "../../../examples/native_decidable_cases.lean"
    ));
    let invalid = file("def invalid : Nat := by by_cases h : True; exact 7; exact (1 : String)");
    let before = std::fs::read(&prefix).unwrap();
    for valid in [true, false, true] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_fln"));
        command.args(["check-source", "--json"]).arg(&prefix);
        if !valid {
            command.arg(&invalid);
        }
        let output = command.output().unwrap();
        assert_eq!(
            output.status.success(),
            valid,
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        if valid {
            let json = String::from_utf8(output.stdout).unwrap();
            for field in [
                "\"commands\":10",
                "\"theorems\":6",
                "\"authority\":true",
                "\"executed\":false",
            ] {
                assert!(json.contains(field), "{json}");
            }
        } else {
            assert!(output.stdout.is_empty());
            assert!(!output.stderr.is_empty());
        }
        assert_eq!(std::fs::read(&prefix).unwrap(), before);
    }
}

#[test]
fn installed_decide_produces_proofs_without_accepting_false_suffixes() {
    let prefix = file(include_str!(
        "../../../examples/native_decision_proofs.lean"
    ));
    let invalid = file("theorem forged : False := by decide");
    let before = std::fs::read(&prefix).unwrap();
    for valid in [true, false, true] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_fln"));
        command.args(["check-source", "--json"]).arg(&prefix);
        if !valid {
            command.arg(&invalid);
        }
        let output = command.output().unwrap();
        assert_eq!(
            output.status.success(),
            valid,
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        if valid {
            let json = String::from_utf8(output.stdout).unwrap();
            for field in [
                "\"commands\":12",
                "\"theorems\":9",
                "\"authority\":true",
                "\"executed\":false",
            ] {
                assert!(json.contains(field), "{json}");
            }
        } else {
            assert!(output.stdout.is_empty());
            assert!(!output.stderr.is_empty());
        }
        assert_eq!(std::fs::read(&prefix).unwrap(), before);
    }
}

#[test]
fn installed_proposition_conditionals_retain_invalid_unselected_branches() {
    let prefix = file(include_str!(
        "../../../examples/native_proposition_conditionals.lean"
    ));
    let invalid = file("def invalid : Nat := if True then 7 else (1 : String)");
    let before = std::fs::read(&prefix).unwrap();
    for valid in [true, false, true] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_fln"));
        command.args(["check-source", "--json"]).arg(&prefix);
        if !valid {
            command.arg(&invalid);
        }
        let result = command.output().unwrap();
        assert_eq!(
            result.status.success(),
            valid,
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        if valid {
            let json = String::from_utf8(result.stdout).unwrap();
            for field in [
                "\"commands\":12",
                "\"theorems\":7",
                "\"authority\":true",
                "\"executed\":false",
            ] {
                assert!(json.contains(field), "{json}");
            }
        } else {
            assert!(result.stdout.is_empty());
            assert!(!result.stderr.is_empty());
        }
        assert_eq!(std::fs::read(&prefix).unwrap(), before);
    }
}

/// A reference to an unknown constant is refused with that constant's name, in the pin's
/// words, from term position and from an application head alike. The pin on these two
/// files (v4.32.0, 2026-10-05): `1:39: error(lean.unknownIdentifier): Unknown identifier
/// `notHere`` and `1:36: error(lean.unknownIdentifier): Unknown identifier `Missing.thing``.
#[test]
fn an_unknown_constant_is_refused_by_its_name() {
    for (source, name) in [
        (
            "theorem keep (P : Prop) (h : P) : P := notHere P h\n",
            "notHere",
        ),
        (
            "def again (A : Type) (a : A) : A := Missing.thing\n",
            "Missing.thing",
        ),
    ] {
        let path = file(source);
        let output = Command::new(env!("CARGO_BIN_EXE_fln"))
            .arg("check-source")
            .arg(&path)
            .output()
            .unwrap();
        assert!(!output.status.success(), "{output:?}");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            stderr.contains(&format!("Unknown identifier `{name}`")),
            "{stderr}"
        );
    }
}

/// The pin admits a file's own `axiom` silently; this report counts them, because every
/// theorem that uses one trusts it. Axioms of the base (none in the seed) are not counted, and
/// a file without any keeps the plain wording.
#[test]
fn a_files_own_axioms_are_counted_in_the_report() {
    let axioms = file(
        "axiom unproven : False\naxiom pick {α : Type} (a : α) : α\ntheorem bad : 0 = 1 := False.elim unproven\n",
    );
    let plain = file("theorem t : True := True.intro\n");
    for (path, json, expected) in [
        (&axioms, true, "\"theorems\":1,\"axioms\":2,"),
        (&plain, true, "\"theorems\":1,\"axioms\":0,"),
        (
            &axioms,
            false,
            "Checked 3 source commands (1 theorems, 2 axioms asserted without proof) in 1 files;",
        ),
        (
            &plain,
            false,
            "Checked 1 source commands (1 theorems) in 1 files;",
        ),
    ] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_fln"));
        command.arg("check-source");
        if json {
            command.arg("--json");
        }
        let output = command.arg(path).output().unwrap();
        assert!(output.status.success(), "{output:?}");
        let stdout = String::from_utf8(output.stdout).unwrap();
        assert!(stdout.contains(expected), "{stdout}");
    }
}

#[test]
fn rw_keeps_the_pins_bound_proof_choice_for_a_definition_head() {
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
        .filter(|lib| lib.join("Init.olean").is_file());
    assert!(
        lib.is_some() || std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "the pinned Reference library is required"
    );
    let Some(lib) = lib else {
        eprintln!("SKIP: pinned Reference lib/lean absent");
        return;
    };
    let pinned = lib.parent().unwrap().parent().unwrap().join("bin/lean");
    assert!(pinned.is_file(), "missing pinned oracle: {pinned:?}");
    // Keep the original headerless fixture in the differential ledger. This
    // regression needs only GetElem, avoiding a second full Init admission.
    let source = format!(
        "prelude\nimport Init.GetElem\n{}",
        include_str!("fixtures/source_ladder/rw_assumption_default_transparency.lean")
    );
    let definition = "def drop (xs : Array α) : Array α := xs";
    assert_eq!(source.matches(definition).count(), 1);
    let axiom = source.replacen(definition, "axiom drop : Array α → Array α", 1);
    let path = file(&source);
    let root = path.parent().unwrap();
    std::fs::write(root.join("axiom.lean"), axiom).unwrap();
    // The accepting control and a repeated rejection share the same admitted
    // imports, exercising recovery without changing the proof or tactic.
    for (name, expected) in [("proof.lean", 1), ("axiom.lean", 0), ("proof.lean", 1)] {
        for mut command in [
            Command::new(&pinned),
            Command::new(env!("CARGO_BIN_EXE_lean")),
        ] {
            let executable = command.get_program().to_owned();
            let output = command
                .arg(name)
                .current_dir(root)
                .env("LEAN_PATH", &lib)
                .env("FLN_IMPORT_REUSE_DIR", root.join("records"))
                .env("LEAN_BACKTRACE", "0")
                .output()
                .unwrap();
            let stdout = String::from_utf8_lossy(&output.stdout);
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert_eq!(
                output.status.code(),
                Some(expected),
                "{executable:?} {name}:\n{stdout}{stderr}"
            );
            if expected == 1 {
                assert!(
                    stdout.contains("unsolved goals"),
                    "{executable:?} {name} refused before reaching the goal: {stdout}{stderr}"
                );
                assert!(stderr.is_empty(), "{executable:?} {name}: {stderr}");
            }
        }
    }
}

#[test]
fn lean_door_positions_parse_compilation_and_corrupt_import_refusals_on_stdout() {
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(std::path::PathBuf::from)
        .filter(|path| path.join("Init/Core.olean").is_file());
    assert!(
        lib.is_some() || std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "set FLN_REFERENCE_LIB to the pinned Reference lib/lean"
    );
    let Some(lib) = lib else {
        eprintln!("SKIP: pinned Reference lib/lean absent");
        return;
    };
    let pinned = lib.parent().unwrap().parent().unwrap().join("bin/lean");
    assert!(pinned.is_file(), "missing pinned oracle: {pinned:?}");

    let anchor = file("prelude\n");
    let root = anchor.parent().unwrap();
    let empty_lib = root.join("empty-lib");
    let bad_lib = root.join("bad-lib");
    std::fs::create_dir_all(&empty_lib).unwrap();
    std::fs::create_dir_all(&bad_lib).unwrap();
    std::fs::write(bad_lib.join("Init.olean"), b"not an olean\n").unwrap();

    // 1. Parse refusal (layout column error) matches the pin byte-for-byte on stdout.
    let frob = root.join("Frob.lean");
    std::fs::write(
        &frob,
        "prelude\nimport Init.Core\npartial def frob : Nat → Nat | i =>\ni\n",
    )
    .unwrap();
    // 2. Compilation refusal (`lcAny`) matches the pin byte-for-byte on stdout.
    let shared = root.join("Shared.lean");
    std::fs::write(
        &shared,
        "prelude\ndef Shared.identity (A : Type) (a : A) : A := a\n",
    )
    .unwrap();
    // 3. Corrupted `.olean` import refusal matches the pin byte-for-byte on stdout.
    let bad_init = root.join("BadInit.lean");
    std::fs::write(&bad_init, "import Init\ndef x := 1\n").unwrap();
    // 4. `dependsOnNoncomputable` matches the pin's column and diagnostic tag on stdout.
    let noncomp = root.join("LeftComputable.lean");
    std::fs::write(
        &noncomp,
        "prelude\nnoncomputable def helper (A : Type) (a : A) : A := a\ndef user (A : Type) (a : A) : A := helper A a\n",
    )
    .unwrap();

    for (label, path, lean_path) in [
        ("parse-layout", &frob, &lib),
        ("compile-lcAny", &shared, &empty_lib),
        ("corrupt-olean", &bad_init, &bad_lib),
        ("depends-on-noncomputable", &noncomp, &empty_lib),
    ] {
        let pin = Command::new(&pinned)
            .arg(path)
            .env("LEAN_PATH", lean_path)
            .env("LEAN_BACKTRACE", "0")
            .output()
            .unwrap();
        let ours = Command::new(env!("CARGO_BIN_EXE_lean"))
            .arg(path)
            .env("LEAN_PATH", lean_path)
            .env("FLN_IMPORT_REUSE_DIR", root.join("records"))
            .output()
            .unwrap();
        assert_eq!(pin.status.code(), Some(1), "{label} pin: {pin:?}");
        assert_eq!(ours.status.code(), Some(1), "{label} ours: {ours:?}");
        assert!(
            pin.stderr.is_empty(),
            "{label} pin stderr: {}",
            String::from_utf8_lossy(&pin.stderr)
        );
        assert!(
            ours.stderr.is_empty(),
            "{label} ours stderr: {}",
            String::from_utf8_lossy(&ours.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&ours.stdout),
            String::from_utf8_lossy(&pin.stdout),
            "{label}: stdout diverged from pin"
        );
    }
}

#[test]
fn lean_door_positions_scope_refusals_on_stdout() {
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(std::path::PathBuf::from)
        .filter(|path| path.join("Init/Core.olean").is_file());
    assert!(
        lib.is_some() || std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "set FLN_REFERENCE_LIB to the pinned Reference lib/lean"
    );
    let Some(lib) = lib else {
        eprintln!("SKIP: pinned Reference lib/lean absent");
        return;
    };
    let pinned = lib.parent().unwrap().parent().unwrap().join("bin/lean");
    assert!(pinned.is_file(), "missing pinned oracle: {pinned:?}");

    let anchor = file("prelude\n");
    let root = anchor.parent().unwrap();
    let empty_lib = root.join("empty-lib");
    std::fs::create_dir_all(&empty_lib).unwrap();
    let header = "prelude\ninductive N where\n  | z : N\n  | s : N → N\n";

    for (label, body) in [
        ("open", "open missing\n"),
        ("open-second", "namespace A\nend A\nopen A missing\n"),
        ("export", "export missing (x)\n"),
        ("attribute-reducible", "attribute [reducible] missing\n"),
        ("end-mismatch-single", "namespace Q\nend R\n"),
        ("end-mismatch-word", "namespace Foo\nend Bar\n"),
        ("end-mismatch-prefix", "namespace Q\nend Qa\n"),
        ("end-mismatch-nested", "namespace A.B\nend C.D\n"),
        ("end-missing-name", "namespace Q\nend\n"),
        ("end-unnamed-section", "section\nend R\n"),
        ("end-too-many", "namespace Q\nend A.Q\n"),
        ("end-no-scope", "end R\n"),
    ] {
        let path = root.join(format!("Scope_{label}.lean"));
        std::fs::write(&path, format!("{header}{body}")).unwrap();
        let pin = Command::new(&pinned)
            .arg(&path)
            .env("LEAN_PATH", &empty_lib)
            .env("LEAN_BACKTRACE", "0")
            .output()
            .unwrap();
        let ours = Command::new(env!("CARGO_BIN_EXE_lean"))
            .arg(&path)
            .env("LEAN_PATH", &empty_lib)
            .env("FLN_IMPORT_REUSE_DIR", root.join("records"))
            .output()
            .unwrap();
        assert_eq!(pin.status.code(), Some(1), "{label} pin: {pin:?}");
        assert_eq!(ours.status.code(), Some(1), "{label} ours: {ours:?}");
        assert!(
            pin.stderr.is_empty(),
            "{label} pin stderr: {}",
            String::from_utf8_lossy(&pin.stderr)
        );
        assert!(
            ours.stderr.is_empty(),
            "{label} ours stderr: {}",
            String::from_utf8_lossy(&ours.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&ours.stdout),
            String::from_utf8_lossy(&pin.stdout),
            "{label}: stdout diverged from pin"
        );
    }
}

#[test]
fn lean_door_positions_lexical_errors_like_the_pin() {
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(std::path::PathBuf::from)
        .filter(|path| path.join("Init/Core.olean").is_file());
    assert!(
        lib.is_some() || std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "set FLN_REFERENCE_LIB to the pinned Reference lib/lean"
    );
    let Some(lib) = lib else {
        eprintln!("SKIP: pinned Reference lib/lean absent");
        return;
    };
    let pinned = lib.parent().unwrap().parent().unwrap().join("bin/lean");
    assert!(pinned.is_file(), "missing pinned oracle: {pinned:?}");

    let anchor = file("prelude\n");
    let root = anchor.parent().unwrap();
    let empty_lib = root.join("empty-lib");
    std::fs::create_dir_all(&empty_lib).unwrap();

    for (label, body, first_line_only) in [
        ("hex-ws", "def 0x : Prop := True\n", false),
        ("hex-g", "def 0xg : Prop := True\n", false),
        ("hex-eof", "def 0x\n", true),
        ("check-hex", "#check 0x \n", false),
        ("char-a", "def 'a : Prop := True\n", false),
        ("char-ab", "def 'ab' : Prop := True\n", false),
        ("check-char", "#check 'ab'\n", false),
        ("esc-def", "def «ab : Prop := True\n", false),
        ("check-esc", "#check «ab\n", false),
        ("public-hex", "public def 0x : Prop := True\n", false),
        ("ns-hex", "namespace 0x\n", false),
        ("open-hex", "open 0x\n", false),
        (
            "open-in-hex",
            "namespace Foo\nend Foo\nopen Foo in\ndef 0x : Prop := True\n",
            false,
        ),
    ] {
        let path = root.join(format!("Lex_{label}.lean"));
        std::fs::write(&path, format!("prelude\n{body}")).unwrap();
        let pin = Command::new(&pinned)
            .arg(&path)
            .env("LEAN_PATH", &empty_lib)
            .env("LEAN_BACKTRACE", "0")
            .output()
            .unwrap();
        let ours = Command::new(env!("CARGO_BIN_EXE_lean"))
            .arg(&path)
            .env("LEAN_PATH", &empty_lib)
            .env("FLN_IMPORT_REUSE_DIR", root.join("records"))
            .output()
            .unwrap();
        assert_eq!(pin.status.code(), Some(1), "{label} pin: {pin:?}");
        assert_eq!(ours.status.code(), Some(1), "{label} ours: {ours:?}");
        assert!(pin.stderr.is_empty(), "{label} pin stderr: {pin:?}");
        assert!(ours.stderr.is_empty(), "{label} ours stderr: {ours:?}");
        let pin_stdout = String::from_utf8_lossy(&pin.stdout);
        let ours_stdout = String::from_utf8_lossy(&ours.stdout);
        if first_line_only {
            assert_eq!(
                ours_stdout.lines().next(),
                pin_stdout.lines().next(),
                "{label}: first diagnostic diverged\nours: {ours_stdout}\npin:  {pin_stdout}"
            );
        } else {
            assert_eq!(ours_stdout, pin_stdout, "{label}: stdout diverged from pin");
        }
    }
}

#[test]
fn lean_door_positions_unknown_identifier_refusals_at_offending_syntax() {
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(std::path::PathBuf::from)
        .filter(|path| path.join("Init/Core.olean").is_file());
    assert!(
        lib.is_some() || std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "set FLN_REFERENCE_LIB to the pinned Reference lib/lean"
    );
    let Some(lib) = lib else {
        eprintln!("SKIP: pinned Reference lib/lean absent");
        return;
    };
    let pinned = lib.parent().unwrap().parent().unwrap().join("bin/lean");
    assert!(pinned.is_file(), "missing pinned oracle: {pinned:?}");

    let anchor = file("prelude\n");
    let root = anchor.parent().unwrap();
    let empty_lib = root.join("empty-lib");
    std::fs::create_dir_all(&empty_lib).unwrap();

    for (label, source) in [
        ("prelude-check-nat", "prelude\n\n#check Nat\n"),
        ("prelude-def-dotted", "prelude\n\ndef f := Nat.zero\n"),
        (
            "prelude-def-marker",
            "prelude\ndef marker := Marker.token\n",
        ),
        (
            "prelude-auto-implicit-off",
            "prelude\nset_option autoImplicit false in\ndef marker : Marker := Marker.token\n",
        ),
        (
            "prelude-member-constant",
            "prelude\ninductive T where | a\ndef f := T.nope\n",
        ),
        (
            "prelude-multiline-crlf",
            "prelude\r\ninductive T where | a\r\ndef f : T :=\r\n  missing\r\n",
        ),
        (
            "prelude-relaxed-auto-implicit-off",
            "prelude\nset_option relaxedAutoImplicit false in\ndef f : Marker := Marker\n",
        ),
        (
            "module-private-decl-note",
            "module\nprelude\ninductive N where\n  | z : N\npublic def f : N := N.z\n",
        ),
        (
            "module-private-decl-beats-auto-off",
            "module\nprelude\ninductive N where\n  | z : N\nset_option autoImplicit false in\npublic def f : N := N.z\n",
        ),
        (
            "module-exposed-body-private-decl-note",
            "module\nprelude\ninductive N where\n  | z : N\n@[expose] public def f : Type := N\n",
        ),
        (
            "prelude-print-missing",
            "prelude\ninductive N where\n  | z : N\n#print missing\n",
        ),
        ("prelude-print-sig-missing", "prelude\n#print sig missing\n"),
        (
            "prelude-print-axioms-missing",
            "prelude\n#print axioms missing\n",
        ),
        (
            "prelude-opt-param-missing",
            "prelude\ninductive N where\n  | z : N\ndef f (x : N := N.z) : N := x\n",
        ),
        (
            "prelude-tuple-prod-mk-missing",
            "prelude\naxiom α : Type\n#check (α, α)\n",
        ),
        ("prelude-unit-tuple-missing", "prelude\n#check ()\n"),
        (
            "prelude-explicit-root-prod-mk",
            "prelude\n#check _root_.Prod.mk\n",
        ),
    ] {
        let path = root.join(format!("UnknownIdent_{label}.lean"));
        std::fs::write(&path, source).unwrap();
        let pin = Command::new(&pinned)
            .arg(&path)
            .env("LEAN_PATH", &empty_lib)
            .env("LEAN_BACKTRACE", "0")
            .output()
            .unwrap();
        let ours = Command::new(env!("CARGO_BIN_EXE_lean"))
            .arg(&path)
            .env("LEAN_PATH", &empty_lib)
            .env("FLN_IMPORT_REUSE_DIR", root.join("records"))
            .output()
            .unwrap();
        assert_eq!(pin.status.code(), Some(1), "{label} pin: {pin:?}");
        assert_eq!(ours.status.code(), Some(1), "{label} ours: {ours:?}");
        assert!(pin.stderr.is_empty(), "{label} pin stderr: {pin:?}");
        assert!(ours.stderr.is_empty(), "{label} ours stderr: {ours:?}");
        let pin_stdout = String::from_utf8_lossy(&pin.stdout);
        let ours_stdout = String::from_utf8_lossy(&ours.stdout);
        assert_eq!(ours_stdout, pin_stdout, "{label}: stdout diverged from pin");
    }
}

#[test]
fn lean_door_elaborates_autobound_head_as_field_notation_and_reports_invalid_field() {
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(std::path::PathBuf::from)
        .filter(|path| path.join("Init/Core.olean").is_file());
    assert!(
        lib.is_some() || std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "set FLN_REFERENCE_LIB to the pinned Reference lib/lean"
    );
    let Some(lib) = lib else {
        eprintln!("SKIP: pinned Reference lib/lean absent");
        return;
    };
    let pinned = lib.parent().unwrap().parent().unwrap().join("bin/lean");
    assert!(pinned.is_file(), "missing pinned oracle: {pinned:?}");

    let anchor = file("prelude\n");
    let root = anchor.parent().unwrap();
    let empty_lib = root.join("empty-lib");
    std::fs::create_dir_all(&empty_lib).unwrap();

    // Normalize only internal `?u.<digits>` level-mvar counters whose indices depend on
    // each elaborator's internal metavariable allocation count.
    let normalize_level_mvars = |text: &str| -> String {
        let mut out = String::with_capacity(text.len());
        let bytes = text.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            if bytes[i..].starts_with(b"?u.") {
                out.push_str("?u.<N>");
                i += 3;
                while i < bytes.len() && bytes[i].is_ascii_digit() {
                    i += 1;
                }
            } else {
                let ch = text[i..].chars().next().unwrap();
                out.push(ch);
                i += ch.len_utf8();
            }
        }
        out
    };

    // 1. Auto-bound local heads whose type is not `C ...` produce `lean.invalidField`.
    for (label, source, normalize_mvar) in [
        (
            "autobound-marker-token",
            "prelude\ndef marker : Marker := Marker.token\n",
            true,
        ),
        (
            "autobound-marker-pp-mvars-false",
            "prelude\nset_option pp.mvars false in\ndef marker : Marker := Marker.token\n",
            false,
        ),
        (
            "autobound-marker-app",
            "prelude\ndef marker : Marker := Marker.token Marker\n",
            true,
        ),
        (
            "explicit-local-type-field",
            "prelude\ndef f (T : Type) := T.nope\n",
            false,
        ),
        (
            "explicit-local-prop-field",
            "prelude\ndef f (x : Prop) := x.nope\n",
            false,
        ),
        (
            "explicit-local-sort-u-field",
            "prelude\nuniverse u\ndef f (T : Sort u) := T.nope\n",
            false,
        ),
        (
            "explicit-local-fvar-type-field",
            "prelude\ndef f (T : Type) (x : T) := x.nope\n",
            false,
        ),
        (
            "parens-local-type-field",
            "prelude\ndef f (T : Type) := (T).nope\n",
            false,
        ),
        (
            "parens-global-inductive-field",
            "prelude\ninductive T where | a\ndef f := (T).nope\n",
            false,
        ),
    ] {
        let path = root.join(format!("InvalidField_{label}.lean"));
        std::fs::write(&path, source).unwrap();
        let pin = Command::new(&pinned)
            .arg(&path)
            .env("LEAN_PATH", &empty_lib)
            .env("LEAN_BACKTRACE", "0")
            .output()
            .unwrap();
        let ours = Command::new(env!("CARGO_BIN_EXE_lean"))
            .arg(&path)
            .env("LEAN_PATH", &empty_lib)
            .env("FLN_IMPORT_REUSE_DIR", root.join("records"))
            .output()
            .unwrap();
        assert_eq!(pin.status.code(), Some(1), "{label} pin: {pin:?}");
        assert_eq!(ours.status.code(), Some(1), "{label} ours: {ours:?}");
        assert!(pin.stderr.is_empty(), "{label} pin stderr: {pin:?}");
        assert!(ours.stderr.is_empty(), "{label} ours stderr: {ours:?}");
        let pin_stdout = String::from_utf8_lossy(&pin.stdout);
        let ours_stdout = String::from_utf8_lossy(&ours.stdout);
        if normalize_mvar {
            assert_eq!(
                normalize_level_mvars(&ours_stdout),
                normalize_level_mvars(&pin_stdout),
                "{label}: stdout diverged from pin\nours: {ours_stdout}\npin:  {pin_stdout}"
            );
        } else {
            assert_eq!(ours_stdout, pin_stdout, "{label}: stdout diverged from pin");
        }
    }

    // 2. Positive control: a dotted name whose head is an auto-bound local of structure type
    // elaborates as valid field notation on that local in both the pin and our door.
    let valid = root.join("AutoBoundFieldValid.lean");
    std::fs::write(
        &valid,
        "prelude\ninductive Tok where | mk\nstructure Box where\n  val : Tok\nnoncomputable def get (h : Box → Prop) (_ : h b) : Tok := b.val\n",
    )
    .unwrap();
    for (who, bin) in [
        ("pin", pinned.as_os_str()),
        ("ours", std::ffi::OsStr::new(env!("CARGO_BIN_EXE_lean"))),
    ] {
        let out = Command::new(bin)
            .arg(&valid)
            .env("LEAN_PATH", &empty_lib)
            .env("LEAN_BACKTRACE", "0")
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(0), "{who}: {out:?}");
        assert!(out.stdout.is_empty(), "{who} stdout: {out:?}");
        assert!(out.stderr.is_empty(), "{who} stderr: {out:?}");
    }
}

#[test]
fn lean_door_continues_after_refused_commands_and_reports_every_error() {
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(std::path::PathBuf::from)
        .filter(|path| path.join("Init/Core.olean").is_file());
    assert!(
        lib.is_some() || std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "set FLN_REFERENCE_LIB to the pinned Reference lib/lean"
    );
    let Some(lib) = lib else {
        eprintln!("SKIP: pinned Reference lib/lean absent");
        return;
    };
    let pinned = lib.parent().unwrap().parent().unwrap().join("bin/lean");
    assert!(pinned.is_file(), "missing pinned oracle: {pinned:?}");

    let anchor = file("prelude\n");
    let root = anchor.parent().unwrap();
    let empty_lib = root.join("empty-lib");
    std::fs::create_dir_all(&empty_lib).unwrap();

    for (label, source) in [
        (
            "independent-errors-and-later-check",
            "prelude\ninductive T where | mk\ndef a : T := missing1\ndef b : T := missing2\ndef c : T := T.mk\n#check c\n",
        ),
        (
            "dependent-use-of-failed-decl",
            "prelude\ninductive T where | mk\ndef a : T := missing1\ndef b : T := a\n#check b\n",
        ),
        (
            "single-failure-control",
            "prelude\ninductive T where | mk\ndef a : T := missing1\n",
        ),
        (
            "set-option-in-failure-does-not-leak",
            "prelude\ninductive T where | mk\nset_option autoImplicit false in\ndef a : Marker := T.mk\ndef b : T := T.mk\n#check b\n",
        ),
        (
            "open-scope-failure-then-check",
            "prelude\ninductive T where | mk\nopen NoSuchNs\n#check T.mk\n",
        ),
        (
            "check-error-check-crlf",
            "prelude\r\n#check Type\r\n#check Missing\r\n#check Prop\r\n",
        ),
        (
            "open-in-failure-still-runs-body-and-keeps-outer-section",
            "prelude\nsection\nopen NoSuchNs in\n#check Prop\nend\n#check Prop\n",
        ),
        (
            "open-in-failure-with-failing-body-reports-both",
            "prelude\nopen NoSuchNs in\ndef bad := Missing\n#check Prop\n",
        ),
        (
            "module-public-world-rolls-back-failed-decl",
            "module\nprelude\nprivate def secret := Prop\npublic def bad (x : secret) := x\npublic def good := Prop\n#check good\n",
        ),
        (
            "open-in-failure-keeps-missing-docs-on-good-body",
            "prelude\nset_option linter.missingDocs true in\nopen NoSuchNs in\ndef f := Prop\n",
        ),
    ] {
        let path = root.join(format!("Continue_{label}.lean"));
        std::fs::write(&path, source).unwrap();
        let pin = Command::new(&pinned)
            .arg(&path)
            .env("LEAN_PATH", &empty_lib)
            .env("LEAN_BACKTRACE", "0")
            .output()
            .unwrap();
        let ours = Command::new(env!("CARGO_BIN_EXE_lean"))
            .arg(&path)
            .env("LEAN_PATH", &empty_lib)
            .env("FLN_IMPORT_REUSE_DIR", root.join("records"))
            .output()
            .unwrap();
        assert_eq!(pin.status.code(), Some(1), "{label} pin: {pin:?}");
        assert_eq!(ours.status.code(), Some(1), "{label} ours: {ours:?}");
        assert!(pin.stderr.is_empty(), "{label} pin stderr: {pin:?}");
        assert!(ours.stderr.is_empty(), "{label} ours stderr: {ours:?}");
        assert_eq!(
            String::from_utf8_lossy(&ours.stdout),
            String::from_utf8_lossy(&pin.stdout),
            "{label}: stdout diverged from pin"
        );
    }

    // FL-INV-07: a nonanswer (resource limit, exit 3) after an earlier exit-1
    // refusal must never be downgraded to exit 1; it keeps earlier stdout and
    // reports the nonanswer on stderr with exit 3.
    let mut input = std::io::Cursor::new(
        b"prelude\ninductive T where | mk\ndef a : T := missing1\ndef b : T := T.mk\n",
    );
    let limited = fln_cli::run_lean_with_input(
        [OsString::from("--stdin"), OsString::from("--max-bytes=1")],
        &mut input,
    );
    assert_eq!(limited.exit_code, 3, "{limited:?}");
    assert!(limited.stderr.starts_with("lean: resource:"), "{limited:?}");
}

#[test]
fn unexpected_syntax_shape_stop_classifies_as_capability_exit_5_not_rejection() {
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(std::path::PathBuf::from)
        .filter(|path| path.join("Init/Core.olean").is_file());
    assert!(
        lib.is_some() || std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "set FLN_REFERENCE_LIB to the pinned Reference lib/lean"
    );
    let Some(lib) = lib else {
        eprintln!("SKIP: pinned Reference lib/lean absent");
        return;
    };
    let pinned = lib.parent().unwrap().parent().unwrap().join("bin/lean");
    assert!(pinned.is_file(), "missing pinned oracle: {pinned:?}");

    let anchor = file("prelude\n");
    let root = anchor.parent().unwrap();
    let empty_lib = root.join("empty-lib");
    std::fs::create_dir_all(&empty_lib).unwrap();

    // Valid Lean accepted by the pin (exit 0) that hits our elaborator's
    // `UnexpectedSyntax` shape boundary: FL-INV-07 requires capability exit 5.
    let path = root.join("UnexpectedSyntaxCapability.lean");
    std::fs::write(
        &path,
        "prelude\ninductive T where | mk\ndef f : T := letI g (x : T) : T := x; g T.mk\n",
    )
    .unwrap();
    let pin = Command::new(&pinned)
        .arg(&path)
        .env("LEAN_PATH", &empty_lib)
        .env("LEAN_BACKTRACE", "0")
        .output()
        .unwrap();
    assert_eq!(pin.status.code(), Some(0), "pin moved: {pin:?}");

    let lean = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg(&path)
        .env("LEAN_PATH", &empty_lib)
        .output()
        .unwrap();
    assert_eq!(lean.status.code(), Some(5), "lean door: {lean:?}");
    assert!(lean.stdout.is_empty(), "lean door stdout: {lean:?}");
    let lean_stderr = String::from_utf8_lossy(&lean.stderr);
    assert!(
        lean_stderr.starts_with("lean: capability:")
            && lean_stderr
                .contains("unexpected syntax; expected an inlined local without parameters"),
        "lean door stderr: {lean_stderr}"
    );

    let check = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["check-source", "--json"])
        .arg(&path)
        .env("LEAN_PATH", &empty_lib)
        .output()
        .unwrap();
    assert_eq!(check.status.code(), Some(5), "check-source: {check:?}");
    let check_stderr = String::from_utf8_lossy(&check.stderr);
    assert!(
        check_stderr.contains("\"outcome\":\"capability\"")
            && check_stderr.contains("\"authority\":false"),
        "check-source stderr: {check_stderr}"
    );

    // Composition with multi-command continuation (uyyc + gsah): an earlier
    // exit-1 refusal followed by an UnexpectedSyntax capability stop preserves
    // the earlier diagnostic on stdout and exits 5 (never downgrading to 1).
    let mixed = root.join("MixedErrorThenCapability.lean");
    std::fs::write(
        &mixed,
        "prelude\ninductive T where | mk\ndef a : T := missing1\ndef f : T := letI g (x : T) : T := x; g T.mk\n",
    )
    .unwrap();
    let mixed_out = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg(&mixed)
        .env("LEAN_PATH", &empty_lib)
        .output()
        .unwrap();
    assert_eq!(mixed_out.status.code(), Some(5), "mixed: {mixed_out:?}");
    let mixed_stdout = String::from_utf8_lossy(&mixed_out.stdout);
    let mixed_stderr = String::from_utf8_lossy(&mixed_out.stderr);
    assert!(
        mixed_stdout
            .contains(":3:13: error(lean.unknownIdentifier): Unknown identifier `missing1`"),
        "earlier exit-1 diagnostic lost: {mixed_stdout}"
    );
    assert!(
        mixed_stderr.starts_with("lean: capability:"),
        "later capability stop lost: {mixed_stderr}"
    );
}

#[test]
fn parser_stops_classify_as_capability_exit_5_while_pin_rules_stay_exit_1() {
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(std::path::PathBuf::from)
        .filter(|path| path.join("Init/Core.olean").is_file());
    assert!(
        lib.is_some() || std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "set FLN_REFERENCE_LIB to the pinned Reference lib/lean"
    );
    let Some(lib) = lib else {
        eprintln!("SKIP: pinned Reference lib/lean absent");
        return;
    };
    let pinned = lib.parent().unwrap().parent().unwrap().join("bin/lean");
    assert!(pinned.is_file(), "missing pinned oracle: {pinned:?}");

    let anchor = file("prelude\n");
    let root = anchor.parent().unwrap();
    let empty_lib = root.join("empty-lib");
    std::fs::create_dir_all(&empty_lib).unwrap();

    // 1. Invalid UTF-8 inside a comment is accepted by the pin (exit 0), so
    // our whole-file UTF-8 pre-decode stop must be capability exit 5 (FL-INV-07).
    let non_utf8 = root.join("NonUtf8Comment.lean");
    std::fs::write(&non_utf8, b"prelude\n-- \xff\n#check Prop\n").unwrap();
    let pin_utf8 = Command::new(&pinned)
        .arg(&non_utf8)
        .env("LEAN_PATH", &empty_lib)
        .output()
        .unwrap();
    assert_eq!(pin_utf8.status.code(), Some(0), "pin utf8: {pin_utf8:?}");
    assert_eq!(String::from_utf8_lossy(&pin_utf8.stdout), "Prop : Type\n");

    let lean_utf8 = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg(&non_utf8)
        .env("LEAN_PATH", &empty_lib)
        .output()
        .unwrap();
    assert_eq!(lean_utf8.status.code(), Some(5), "lean utf8: {lean_utf8:?}");
    assert!(lean_utf8.stdout.is_empty(), "lean utf8: {lean_utf8:?}");
    assert!(
        String::from_utf8_lossy(&lean_utf8.stderr).starts_with("lean: capability:"),
        "lean utf8 stderr: {}",
        String::from_utf8_lossy(&lean_utf8.stderr)
    );

    let check_utf8 = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["check-source", "--json"])
        .arg(&non_utf8)
        .env("LEAN_PATH", &empty_lib)
        .output()
        .unwrap();
    assert_eq!(
        check_utf8.status.code(),
        Some(5),
        "check-source utf8: {check_utf8:?}"
    );
    let check_utf8_err = String::from_utf8_lossy(&check_utf8.stderr);
    assert!(
        check_utf8_err.contains("\"outcome\":\"capability\"")
            && check_utf8_err.contains("\"authority\":false"),
        "check-source utf8 stderr: {check_utf8_err}"
    );

    // 2. A character that begins no token (`§`) is an error of the file, where the pin has it,
    // and what stands before it is a command.
    let lex_stop = root.join("SeedLexStop.lean");
    std::fs::write(&lex_stop, "prelude\ndef broken : Prop := Prop § Prop\n").unwrap();
    let [pin_lex, lean_lex] = [&pinned, &PathBuf::from(env!("CARGO_BIN_EXE_lean"))].map(|lean| {
        let output = Command::new(lean)
            .arg(&lex_stop)
            .env("LEAN_PATH", &empty_lib)
            .env("LEAN_BACKTRACE", "0")
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1), "{lean:?}: {output:?}");
        assert!(output.stderr.is_empty(), "{lean:?}: {output:?}");
        let stdout = String::from_utf8(output.stdout).unwrap();
        assert_eq!(stdout.matches(": error: ").count(), 2, "{lean:?}: {stdout}");
        stdout.lines().last().unwrap().to_owned()
    });
    assert_eq!(lean_lex, pin_lex);

    // 3. Authoritative pin rules (`ModuleHeader` and `GeneratedParser` syntax)
    // remain exit-1 rejections positioned on stdout.
    let bad_header = root.join("BadModuleHeader.lean");
    std::fs::write(&bad_header, "module\npublic import all Foo\n").unwrap();
    let pin_header = Command::new(&pinned)
        .arg(&bad_header)
        .env("LEAN_PATH", &empty_lib)
        .output()
        .unwrap();
    let lean_header = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg(&bad_header)
        .env("LEAN_PATH", &empty_lib)
        .output()
        .unwrap();
    assert_eq!(
        pin_header.status.code(),
        Some(1),
        "pin header: {pin_header:?}"
    );
    assert_eq!(
        lean_header.status.code(),
        Some(1),
        "lean header: {lean_header:?}"
    );
    assert!(
        lean_header.stderr.is_empty(),
        "lean header: {lean_header:?}"
    );
    let lean_header_out = String::from_utf8_lossy(&lean_header.stdout);
    assert!(
        lean_header_out.contains(":2:14: error: cannot use `all` with `public import`"),
        "ModuleHeader stdout: {lean_header_out}"
    );
    assert!(
        String::from_utf8_lossy(&pin_header.stdout)
            .contains(":2:14: error: cannot use `all` with `public import`"),
        "pin ModuleHeader stdout: {}",
        String::from_utf8_lossy(&pin_header.stdout)
    );

    let bad_syntax = root.join("BadGeneratedSyntax.lean");
    std::fs::write(&bad_syntax, "prelude\ndef x := (Prop + )\n").unwrap();
    let lean_syntax = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg(&bad_syntax)
        .env("LEAN_PATH", &empty_lib)
        .output()
        .unwrap();
    assert_eq!(
        lean_syntax.status.code(),
        Some(1),
        "lean syntax: {lean_syntax:?}"
    );
    assert!(
        lean_syntax.stderr.is_empty(),
        "lean syntax: {lean_syntax:?}"
    );
    assert!(
        String::from_utf8_lossy(&lean_syntax.stdout).contains(": error: "),
        "lean syntax stdout: {}",
        String::from_utf8_lossy(&lean_syntax.stdout)
    );
}

#[test]
fn lean_door_init_world_recovers_failed_declaration_bodies_with_sorry_ax() {
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(std::path::PathBuf::from)
        .filter(|path| path.join("Init/Core.olean").is_file());
    assert!(
        lib.is_some() || std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "set FLN_REFERENCE_LIB to the pinned Reference lib/lean"
    );
    let Some(lib) = lib else {
        eprintln!("SKIP: pinned Reference lib/lean absent");
        return;
    };
    let pinned = lib.parent().unwrap().parent().unwrap().join("bin/lean");
    assert!(pinned.is_file(), "missing pinned oracle: {pinned:?}");

    let anchor = file("prelude\n");
    let root = anchor.parent().unwrap();
    let records = root.join("records");

    for (label, source) in [
        (
            "typed-def-dep",
            "prelude\nimport Init.Core\ndef a : Nat := missing1\ndef b : Nat := a\n#check b\n",
        ),
        (
            "param-def-dep",
            "prelude\nimport Init.Core\ndef a (x : Nat) : Nat := missing1\ndef b : Nat := a 5\n#check b\n",
        ),
        (
            "theorem-body-dep",
            "prelude\nimport Init.Core\ntheorem t : 1 = 1 := missing1\n#check t\n",
        ),
        (
            "theorem-tactic-dep",
            "prelude\nimport Init.Tactics\ntheorem t : 1 = 1 := by exact missing1\n#check t\n",
        ),
        (
            "abbrev-dep",
            "prelude\nimport Init.Core\nabbrev a : Nat := missing1\ndef b : Nat := a\n#check b\n",
        ),
        (
            "untyped-def-cascades",
            "prelude\nimport Init.Core\ndef a := missing1\ndef b := a\n#check b\n",
        ),
        (
            "eval-depends-on-recovered-sorry",
            "prelude\nimport Init.Data.Repr\ndef a : Nat := missing1\ndef b : Nat := a\n#eval b\n#check b\n",
        ),
    ] {
        let path = root.join(format!("InitRecover_{label}.lean"));
        std::fs::write(&path, source).unwrap();
        let pin = Command::new(&pinned)
            .arg(&path)
            .env("LEAN_PATH", &lib)
            .env("LEAN_BACKTRACE", "0")
            .output()
            .unwrap();
        let ours = Command::new(env!("CARGO_BIN_EXE_lean"))
            .arg(&path)
            .env("LEAN_PATH", &lib)
            .env("FLN_IMPORT_REUSE_DIR", &records)
            .output()
            .unwrap();
        assert_eq!(pin.status.code(), Some(1), "{label} pin: {pin:?}");
        assert_eq!(ours.status.code(), Some(1), "{label} ours: {ours:?}");
        assert!(pin.stderr.is_empty(), "{label} pin stderr: {pin:?}");
        assert!(ours.stderr.is_empty(), "{label} ours stderr: {ours:?}");
        assert_eq!(
            String::from_utf8_lossy(&ours.stdout),
            String::from_utf8_lossy(&pin.stdout),
            "{label}: stdout diverged from pin"
        );
    }

    // Type-mismatch body recovery: `a : Nat` still recovers via `sorryAx` so
    // `def b : Nat := a` and `#check b` succeed without cascading errors.
    let mismatch_path = root.join("InitRecover_type_mismatch.lean");
    std::fs::write(
        &mismatch_path,
        "prelude\nimport Init.Core\ndef a : Nat := true\ndef b : Nat := a\n#check b\n",
    )
    .unwrap();
    let mismatch = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg(&mismatch_path)
        .env("LEAN_PATH", &lib)
        .env("FLN_IMPORT_REUSE_DIR", &records)
        .output()
        .unwrap();
    assert_eq!(mismatch.status.code(), Some(1), "mismatch: {mismatch:?}");
    assert!(mismatch.stderr.is_empty(), "mismatch: {mismatch:?}");
    let mismatch_stdout = String::from_utf8_lossy(&mismatch.stdout);
    assert!(
        mismatch_stdout.contains(": error: Type mismatch")
            && mismatch_stdout.ends_with("\nb : Nat\n"),
        "mismatch stdout: {mismatch_stdout}"
    );

    // Negative control 1 (FL-INV-07): a capability stop (UnexpectedSyntax, exit 5)
    // inside a typed def body must NEVER be masked by sorryAx recovery.
    let cap_path = root.join("InitRecover_capability_not_masked.lean");
    std::fs::write(
        &cap_path,
        "prelude\nimport Init.Core\ndef a : Nat := letI g (x : Nat) : Nat := x; g 1\ndef b : Nat := a\n#check b\n",
    )
    .unwrap();
    let cap = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg(&cap_path)
        .env("LEAN_PATH", &lib)
        .env("FLN_IMPORT_REUSE_DIR", &records)
        .output()
        .unwrap();
    assert_eq!(cap.status.code(), Some(5), "cap: {cap:?}");
    assert!(
        String::from_utf8_lossy(&cap.stderr).starts_with("lean: capability:"),
        "cap stderr: {}",
        String::from_utf8_lossy(&cap.stderr)
    );

    // Negative control 2: recovery never publishes an `.olean` artifact.
    let olean_out = root.join("InitRecover_no_artifact.olean");
    let src_path = root.join("InitRecover_no_artifact.lean");
    std::fs::write(
        &src_path,
        "prelude\nimport Init.Core\ndef a : Nat := missing1\ndef b : Nat := a\n",
    )
    .unwrap();
    let artifact_run = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg("-o")
        .arg(&olean_out)
        .arg(&src_path)
        .env("LEAN_PATH", &lib)
        .env("FLN_IMPORT_REUSE_DIR", &records)
        .output()
        .unwrap();
    assert_eq!(artifact_run.status.code(), Some(1), "{artifact_run:?}");
    assert!(
        !olean_out.exists(),
        "recovered declaration error must not publish .olean artifact"
    );
}

/// The pin declares what it could read of a declaration that breaks off, so what comes after it
/// finds the name, and of the declaration itself it says only that it did not parse.
#[test]
fn a_half_written_declaration_still_declares_its_name() {
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(std::path::PathBuf::from)
        .filter(|path| path.join("Init/Core.olean").is_file());
    assert!(
        lib.is_some() || std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "set FLN_REFERENCE_LIB to the pinned Reference lib/lean"
    );
    let Some(lib) = lib else {
        eprintln!("SKIP: pinned Reference lib/lean absent");
        return;
    };
    let pinned = lib.join("../../bin/lean");
    assert!(pinned.is_file(), "missing pinned oracle: {pinned:?}");
    let anchor = file("prelude\n");
    let root = anchor.parent().unwrap();
    let records = root.join("records");
    let run = |lean: &std::path::Path, path: &std::path::Path| {
        let output = Command::new(lean)
            .arg(path)
            .env("LEAN_PATH", &lib)
            .env("LEAN_BACKTRACE", "0")
            .env("FLN_IMPORT_REUSE_DIR", &records)
            .output()
            .unwrap();
        (
            output.status.code(),
            String::from_utf8(output.stdout).unwrap(),
            String::from_utf8(output.stderr).unwrap(),
        )
    };
    let ours = PathBuf::from(env!("CARGO_BIN_EXE_lean"));

    for (label, body) in [
        ("missing", "def two : Nat := Nat.succ (\n#check two\n"),
        // The value is wrong as well. Nobody is told so.
        ("wrong", "def two : Nat := \"a\" (\n#check two\n"),
        (
            "proof",
            "theorem two : 1 = 1 := by\n  exact (\n#check two\n",
        ),
        (
            "field",
            "structure Two where\n  x : Nat\n  y :\n#check Two.x\n",
        ),
        (
            "constructor",
            "inductive Two where\n  | a\n  | b (n :\n#check Two.a\n",
        ),
        (
            "variable",
            "variable (n : Nat) (m :\ndef two := n\n#check @two\n",
        ),
        ("opaque", "opaque two : Nat →\n#check two\n"),
        ("open", "open Nat (succ\n#check succ\n"),
        (
            "deriving",
            "structure Two where\n  x : Nat\nderiving DecidableEq,\n#check Two.x\n",
        ),
        (
            "scope",
            "namespace Foo\ndef two : Nat := (\nend Foo\n#check Foo.two\n",
        ),
        (
            "used",
            "def two : Nat := 1 +\n\n/-- text -/\ntheorem three : two = two := rfl\n#check three\n",
        ),
        // Nothing comes after it.
        ("last", "def one : Nat := 1\n#check one\ndef two : Nat := ("),
        ("nameless", "@[simp] theorem\n#check Nat\n"),
        // A link in its documentation that leads nowhere is an error, and it is declared.
        (
            "links",
            "/-- [](lean-manual://) [](lean-manual://f) -/\ndef two : Nat := 2\n#check two\n",
        ),
        (
            "field_link",
            "/-- lean-manual://f -/\nstructure Two where\n  /-- lean-manual://g -/\n  x : Nat\n#check Two.x\n",
        ),
        (
            "wrong_link",
            "/-- lean-manual://f -/\ndef two : Nat := foo\n#check two\n",
        ),
        (
            "added_link",
            "def two : Nat := 2\n/-- lean-manual://f lean-manual://g -/\nadd_decl_doc two\n#check two\n",
        ),
        (
            "broken_link",
            "/-- lean-manual://f -/\ndef two : Nat := (\n#check two\n",
        ),
    ] {
        let path = root.join(format!("Half_{label}.lean"));
        std::fs::write(&path, format!("prelude\nimport Init.Core\n{body}")).unwrap();
        let theirs = run(&pinned, &path);
        assert_eq!(theirs.0, Some(1), "{label}: {theirs:?}");
        assert_eq!(run(&ours, &path), theirs, "{label}");
    }

    // That it has no answer for the declaration it says, and does not take it for a mistake.
    let path = root.join("Half_capability.lean");
    std::fs::write(
        &path,
        "prelude\nimport Init.Dynamic\nstructure Power where\n  k : Nat\nderiving TypeName,\n#check Power.k\n",
    )
    .unwrap();
    assert_eq!(run(&pinned, &path).0, Some(1));
    let (code, stdout, stderr) = run(&ours, &path);
    assert_eq!(code, Some(5), "{stdout}{stderr}");
    assert!(
        stdout.ends_with(":5:18: error: unexpected token '#check'; expected term\n"),
        "{stdout}"
    );
    assert!(
        stderr.starts_with("lean: capability:") && stderr.contains("unsupported deriving handler"),
        "{stderr}"
    );
}

#[test]
fn lean_door_elaborates_around_parse_errors_and_splits_trailing_commands() {
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(std::path::PathBuf::from)
        .filter(|path| path.join("Init/Core.olean").is_file());
    assert!(
        lib.is_some() || std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "set FLN_REFERENCE_LIB to the pinned Reference lib/lean"
    );
    let Some(lib) = lib else {
        eprintln!("SKIP: pinned Reference lib/lean absent");
        return;
    };
    let pinned = lib.parent().unwrap().parent().unwrap().join("bin/lean");
    assert!(pinned.is_file(), "missing pinned oracle: {pinned:?}");

    let anchor = file("prelude\n");
    let root = anchor.parent().unwrap();
    let records = root.join("records");

    for (label, source) in [
        (
            "module-visibility",
            concat!(
                "module\r\nprelude\r\n-- λ\r\n",
                "set_option pp.universes true in\r\n",
                "deprecated_syntax Lean.Parser.Term.app (since := 42)\r\n",
                "public def p : Prop := )\r\n",
                "public def Q : Type := Prop\r\n#check Q\r\n",
            ),
        ),
        (
            "frob-between",
            "prelude\nimport Init.Core\n#check Nat\npartial def frob : Nat → Nat | i =>\ni\n#check Nat\n",
        ),
        (
            "def-trailing-same-line",
            "prelude\nimport Init.Core\ndef a : Nat := 1 ) \n#check a\n",
        ),
        (
            "bad-trailing-token-midfile",
            "prelude\nimport Init.Core\ndef ok : Nat := 1\n2\n#check ok\n",
        ),
        (
            "open-with-trailing-token",
            "prelude\nimport Init.Core\nopen Nat\n2\n#check succ\n",
        ),
        (
            "open-in-with-trailing-token",
            "prelude\nimport Init.Core\nopen Nat in def a : Nat := succ 0\n2\n#check a\n",
        ),
    ] {
        let path = root.join(format!("ParseCont_{label}.lean"));
        std::fs::write(&path, source).unwrap();
        let pin = Command::new(&pinned)
            .arg(&path)
            .env("LEAN_PATH", &lib)
            .env("LEAN_BACKTRACE", "0")
            .output()
            .unwrap();
        let ours = Command::new(env!("CARGO_BIN_EXE_lean"))
            .arg(&path)
            .env("LEAN_PATH", &lib)
            .env("FLN_IMPORT_REUSE_DIR", &records)
            .output()
            .unwrap();
        assert_eq!(pin.status.code(), Some(1), "{label} pin: {pin:?}");
        assert_eq!(ours.status.code(), Some(1), "{label} ours: {ours:?}");
        assert!(pin.stderr.is_empty(), "{label} pin stderr: {pin:?}");
        assert!(ours.stderr.is_empty(), "{label} ours stderr: {ours:?}");
        assert_eq!(
            String::from_utf8_lossy(&ours.stdout),
            String::from_utf8_lossy(&pin.stdout),
            "{label}: stdout diverged from pin"
        );
    }

    // 2pxy's Layout0 probe: `def g : Nat := f\n2\n#check g\n` elaborates `def f`,
    // splits `def g : Nat := f` from column-0 `2`, reports both the elaboration
    // Type mismatch at 4:15 and `5:0: error: unexpected token; expected command`,
    // and recovers `g : Nat` via sorryAx so `#check g` prints `g : Nat`.
    let layout0 = root.join("ParseCont_layout0.lean");
    std::fs::write(
        &layout0,
        "prelude\nimport Init.Core\ndef f (n : Nat) : Nat := n\ndef g : Nat := f\n2\n#check g\n",
    )
    .unwrap();
    let pin_layout0 = Command::new(&pinned)
        .arg(&layout0)
        .env("LEAN_PATH", &lib)
        .env("LEAN_BACKTRACE", "0")
        .output()
        .unwrap();
    let ours_layout0 = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg(&layout0)
        .env("LEAN_PATH", &lib)
        .env("FLN_IMPORT_REUSE_DIR", &records)
        .output()
        .unwrap();
    assert_eq!(pin_layout0.status.code(), Some(1), "{pin_layout0:?}");
    assert_eq!(ours_layout0.status.code(), Some(1), "{ours_layout0:?}");
    assert!(ours_layout0.stderr.is_empty(), "{ours_layout0:?}");
    let pin_layout0_out = String::from_utf8_lossy(&pin_layout0.stdout);
    let ours_layout0_out = String::from_utf8_lossy(&ours_layout0.stdout);
    assert!(
        pin_layout0_out.contains(":4:15: error: Type mismatch")
            && pin_layout0_out
                .contains(":5:0: error: unexpected token; expected command\ng : Nat\n"),
        "pin layout0: {pin_layout0_out}"
    );
    assert!(
        ours_layout0_out.contains(": error: Type mismatch")
            && ours_layout0_out
                .contains(":5:0: error: unexpected token; expected command\ng : Nat\n"),
        "ours layout0: {ours_layout0_out}"
    );

    // Commands before and after a broken command still elaborate and print.
    for (label, source, expected_prefix, expected_suffix) in [
        (
            "bad-first-then-good",
            "prelude\nimport Init.Core\ndef bad :=\ndef ok : Nat := 1\n#check ok\n",
            "",
            "\nok : Nat\n",
        ),
        (
            "garbage-after-valid",
            "prelude\nimport Init.Core\ndef ok : Nat := 1\n#check ok\ndef bad :=\n#check ok\n",
            "ok : Nat\n",
            "\nok : Nat\n",
        ),
    ] {
        let path = root.join(format!("ParseCont_{label}.lean"));
        std::fs::write(&path, source).unwrap();
        let ours = Command::new(env!("CARGO_BIN_EXE_lean"))
            .arg(&path)
            .env("LEAN_PATH", &lib)
            .env("FLN_IMPORT_REUSE_DIR", &records)
            .output()
            .unwrap();
        assert_eq!(ours.status.code(), Some(1), "{label}: {ours:?}");
        assert!(ours.stderr.is_empty(), "{label}: {ours:?}");
        let stdout = String::from_utf8_lossy(&ours.stdout);
        assert!(
            stdout.starts_with(expected_prefix)
                && stdout.contains(": error: ")
                && stdout.ends_with(expected_suffix),
            "{label} stdout: {stdout}"
        );
    }

    // Negative control 1: `-o` must NOT emit an `.olean` when any command has a parse error.
    let frob_between = root.join("ParseCont_frob-between.lean");
    let olean_out = root.join("ParseCont_frob-between.olean");
    let compile = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg("-o")
        .arg(&olean_out)
        .arg(&frob_between)
        .env("LEAN_PATH", &lib)
        .env("FLN_IMPORT_REUSE_DIR", &records)
        .output()
        .unwrap();
    assert_eq!(compile.status.code(), Some(1), "compile: {compile:?}");
    assert!(
        !olean_out.exists(),
        "parse errors must never produce an .olean artifact"
    );

    // Negative control 2 (FL-INV-07): a capability stop (exit 5) in a later command
    // after an earlier parse error must still exit 5 and never be demoted to exit 1.
    let cap_path = root.join("ParseCont_capability_not_demoted.lean");
    std::fs::write(
        &cap_path,
        "prelude\nimport Init.Core\ndef bad :=\ntheorem foo (f : Nat → False) : (False.elim (f 0) : Nat) = 1 := by contradiction\n",
    )
    .unwrap();
    let cap = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg(&cap_path)
        .env("LEAN_PATH", &lib)
        .env("FLN_IMPORT_REUSE_DIR", &records)
        .output()
        .unwrap();
    assert_eq!(cap.status.code(), Some(5), "cap: {cap:?}");
    assert!(
        String::from_utf8_lossy(&cap.stdout)
            .ends_with(":3:10: error: unexpected token 'theorem'; expected term\n"),
        "cap stdout: {}",
        String::from_utf8_lossy(&cap.stdout)
    );
    assert!(
        String::from_utf8_lossy(&cap.stderr).contains("lean: capability:"),
        "cap stderr: {}",
        String::from_utf8_lossy(&cap.stderr)
    );
}

#[test]
fn elaboration_subset_stops_classify_as_capability_exit_5_not_rejection() {
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(std::path::PathBuf::from)
        .filter(|path| path.join("Init/Core.olean").is_file());
    assert!(
        lib.is_some() || std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "set FLN_REFERENCE_LIB to the pinned Reference lib/lean"
    );
    let Some(lib) = lib else {
        eprintln!("SKIP: pinned Reference lib/lean absent");
        return;
    };
    let pinned = lib.parent().unwrap().parent().unwrap().join("bin/lean");
    assert!(pinned.is_file(), "missing pinned oracle: {pinned:?}");

    let anchor = file("prelude\n");
    let root = anchor.parent().unwrap();
    let records = root.join("records");

    // Programs that used to stop at these subsets and are now elaborated, as at the pin.
    for (label, source) in [
        (
            "contradiction-order",
            "prelude\nimport Init.Core\ndef foo (x : Nat) (h : Nat.succ x < 0) : Bool := by contradiction\n",
        ),
        (
            "deriving-reflbeq",
            "prelude\nimport Init.LawfulBEqTactics\nstructure Power where\n  k : Nat\n  deriving BEq, ReflBEq\n",
        ),
        (
            "mutual-structural-nested",
            "prelude\nimport Init.Data.List.Basic\ninductive Tree (α : Type) : Type where\n  | node : α → (Bool → List (Tree α)) → Tree α\nmutual\ndef Tree.size : Tree α → Nat\n  | .node _ tsf => Nat.add 1 (Nat.add (size_aux (tsf true)) (size_aux (tsf false)))\ntermination_by structural t => t\ndef Tree.size_aux : List (Tree α) → Nat\n  | [] => 0\n  | t :: ts => Nat.add (size t) (size_aux ts)\nend\n",
        ),
    ] {
        let path = root.join(format!("Dz1l_{label}.lean"));
        std::fs::write(&path, source).unwrap();
        for executable in [&pinned, &PathBuf::from(env!("CARGO_BIN_EXE_lean"))] {
            let output = Command::new(executable)
                .arg(&path)
                .env("LEAN_PATH", &lib)
                .env("LEAN_BACKTRACE", "0")
                .env("FLN_IMPORT_REUSE_DIR", &records)
                .output()
                .unwrap();
            assert_eq!(output.status.code(), Some(0), "{label}: {output:?}");
            assert!(output.stdout.is_empty(), "{label}: {output:?}");
            assert!(output.stderr.is_empty(), "{label}: {output:?}");
        }
    }

    // Pin-accepted programs hitting FrankenLean's bounded deriving, recursion,
    // or contradiction subsets must exit 5 (`lean: capability:`), NEVER exit 1
    // (FL-INV-07, bead `fln-elaboration-limits-reported-as-rejections-dz1l`).
    for (label, source, expected_fragment) in [
        (
            "contradiction-subset",
            "prelude\nimport Init.Core\ntheorem foo (f : Nat → False) : (False.elim (f 0) : Nat) = 1 := by contradiction\n",
            "no supported contradictory evidence",
        ),
        (
            "deriving-unsupported-family",
            "prelude\nimport Init.Data.Ord.Basic\ninductive Ty where | int | bool\ninductive Expr : Ty → Type where | a : Expr Ty.int | b : Expr Ty.bool\nderiving Ord\n",
            "unsupported deriving telescope",
        ),
        (
            "deriving-unsupported-handler",
            "prelude\nimport Init.Dynamic\nstructure Power where\n  k : Nat\n  deriving TypeName\n",
            "unsupported deriving handler",
        ),
        (
            "mutual-structural-unsupported",
            "prelude\nimport Init.Data.List.Basic\nmutual\ndef f : Nat → Nat\n  | 0 => 0\n  | Nat.succ n => g n n\ntermination_by structural n => n\ndef g : Nat → Nat → Nat\n  | _, 0 => 0\n  | k, Nat.succ n => f n\ntermination_by structural _ n => n\nend\n",
            "mutual structural recursion is not supported here",
        ),
    ] {
        let path = root.join(format!("Dz1l_{label}.lean"));
        std::fs::write(&path, source).unwrap();
        let pin = Command::new(&pinned)
            .arg(&path)
            .env("LEAN_PATH", &lib)
            .env("LEAN_BACKTRACE", "0")
            .output()
            .unwrap();
        assert_eq!(pin.status.code(), Some(0), "{label} pin: {pin:?}");
        let ours = Command::new(env!("CARGO_BIN_EXE_lean"))
            .arg(&path)
            .env("LEAN_PATH", &lib)
            .env("FLN_IMPORT_REUSE_DIR", &records)
            .output()
            .unwrap();
        assert_eq!(ours.status.code(), Some(5), "{label} ours: {ours:?}");
        assert!(ours.stdout.is_empty(), "{label} stdout: {ours:?}");
        let stderr = String::from_utf8_lossy(&ours.stderr);
        assert!(
            stderr.contains("lean: capability:") && stderr.contains(expected_fragment),
            "{label} stderr: {stderr}"
        );
    }

    // Negative control: a genuine Lean elaboration rejection stays exit 1 on stdout.
    let rej_path = root.join("Dz1l_genuine_rejection.lean");
    std::fs::write(
        &rej_path,
        "prelude\nimport Init.Core\ntheorem bad : False := by exact Nat.zero\n",
    )
    .unwrap();
    let pin_rej = Command::new(&pinned)
        .arg(&rej_path)
        .env("LEAN_PATH", &lib)
        .env("LEAN_BACKTRACE", "0")
        .output()
        .unwrap();
    let ours_rej = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg(&rej_path)
        .env("LEAN_PATH", &lib)
        .env("FLN_IMPORT_REUSE_DIR", &records)
        .output()
        .unwrap();
    assert_eq!(pin_rej.status.code(), Some(1), "pin rej: {pin_rej:?}");
    assert_eq!(ours_rej.status.code(), Some(1), "ours rej: {ours_rej:?}");
    assert!(ours_rej.stderr.is_empty(), "ours rej stderr: {ours_rej:?}");
}
