//! Installed IO result presentation through the complete actual import loader.
//! All cases retain one Lean executable and record directory. This fixture does
//! not treat a selected-declaration environment as full module admission.
#![forbid(unsafe_code)]

use super::*;

const DEFINITIONS: &str = r#"prelude
import Init.System.IO
import Init.Data.Repr
structure PrintedIO where
  message : String
instance : Repr PrintedIO where
  reprPrec value _ := Std.Format.text value.message
"#;

fn lean_io(workspace: &Workspace, entry: &Path, lib: &Path) -> Run {
    // IO imports the full FilePath closure. Retain the same executable-bound
    // record store for all cases, with normal scheduling and execution limits.
    eprintln!("[checked IO CLI] start {}", entry.display());
    let output = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg(entry)
        .env("LEAN_PATH", lib)
        .env("FLN_IMPORT_REUSE_DIR", full_io_records(workspace))
        .env("LEAN_BACKTRACE", "0")
        .env_remove("LEAN_ABORT_ON_PANIC")
        .output()
        .expect("run the installed lean");
    let run = Run {
        code: output.status.code().expect("normal process exit"),
        stdout: String::from_utf8(output.stdout).unwrap(),
        stderr: String::from_utf8(output.stderr).unwrap(),
    };
    eprintln!("[checked IO CLI] exit {} for {}", run.code, entry.display());
    run
}

#[test]
fn lean_failures_keep_queries_warnings_and_single_execution_effects() {
    let Some(lib) = pinned_lib() else { return };
    let workspace = Workspace::new("lean-observed-prefix");
    let counter = workspace.write("counter.txt", "");
    let path = format!("(System.FilePath.mk {:?})", counter.to_str().unwrap());
    let source = format!(
        r#"{DEFINITIONS}#eval (show IO Unit from do
  let prior ← IO.FS.readFile {path}
  IO.FS.writeFile {path} (prior ++ "x")
  IO.println "prefix-effect λ")
def ignore (unused : Nat) : Nat := 0
#check Nat
#check Missing
"#
    );
    let entry = workspace.write("Prefix.lean", &source);
    let error_line = source[..source.find("#check Missing").unwrap()]
        .bytes()
        .filter(|byte| *byte == b'\n')
        .count()
        + 1;
    let oracle = lib.parent().unwrap().parent().unwrap().join("bin/lean");
    let pinned_prefix = if oracle.is_file() {
        let output = Command::new(&oracle)
            .arg(&entry)
            .env("LEAN_PATH", &lib)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        assert_eq!(std::fs::read_to_string(&counter).unwrap(), "x");
        let stdout = String::from_utf8(output.stdout).unwrap();
        Some(
            stdout
                .strip_suffix(&format!(
                    "{}:{error_line}:7: error(lean.unknownIdentifier): Unknown identifier `Missing`\n",
                    entry.display()
                ))
                .expect("the pinned unknown-name diagnostic moved")
                .to_owned(),
        )
    } else {
        None
    };
    std::fs::write(&counter, "").unwrap();
    let failed = lean_io(&workspace, &entry, &lib);
    assert_eq!(failed.code, 1, "{failed:?}");
    assert!(failed.stderr.is_empty(), "{failed:?}");
    let prefix = failed
        .stdout
        .strip_suffix(&format!(
            "{}:{error_line}:7: error(lean.unknownIdentifier): Unknown identifier `Missing`\n",
            entry.display(),
        ))
        .expect("retain the source refusal after its completed messages");
    assert!(prefix.starts_with("prefix-effect λ\n"), "{failed:?}");
    assert_eq!(prefix.matches("prefix-effect λ\n").count(), 1, "{failed:?}");
    assert!(
        prefix.contains(": warning: Variable name `unused` is not explicitly referenced."),
        "{failed:?}"
    );
    assert!(prefix.ends_with("Nat : Type\n"), "{failed:?}");
    if let Some(pinned_prefix) = pinned_prefix {
        assert_eq!(
            prefix, pinned_prefix,
            "completed messages agree with the pin"
        );
    }
    // Re-executing the prefix to recover its messages would append a second x.
    assert_eq!(std::fs::read_to_string(&counter).unwrap(), "x");

    let guarded = workspace.write(
        "GuardFailure.lean",
        format!("{DEFINITIONS}#eval (42 : Nat)\n/-- info: 8 -/\n#guard_msgs in\n#eval (7 : Nat)\n#eval (99 : Nat)\n"),
    );
    let mismatch = lean_io(&workspace, &guarded, &lib);
    assert_eq!(mismatch.code, 1, "{mismatch:?}");
    assert!(mismatch.stderr.is_empty(), "{mismatch:?}");
    assert!(
        mismatch.stdout.starts_with("42\n7\n") && mismatch.stdout.ends_with("\n99\n"),
        "{mismatch:?}"
    );
    if oracle.is_file() {
        let output = Command::new(&oracle)
            .arg(&guarded)
            .env("LEAN_PATH", &lib)
            .output()
            .unwrap();
        assert_eq!(mismatch.stdout, String::from_utf8(output.stdout).unwrap());
    }

    let raised = workspace.write(
        "RuntimeFailure.lean",
        format!(
            r#"{DEFINITIONS}#check Nat
#eval (show IO Unit from do
  IO.println "before-exception"
  throw (IO.userError "prefix failure"))
#eval (99 : Nat)
"#
        ),
    );
    let exception = lean_io(&workspace, &raised, &lib);
    assert_eq!(exception.code, 1, "{exception:?}");
    assert_eq!(
        exception.stdout,
        format!(
            "Nat : Type\nbefore-exception\n{}:9:0: error: prefix failure\n99\n",
            raised.display()
        ),
        "{exception:?}"
    );
    assert!(exception.stderr.is_empty(), "{exception:?}");
}

/// The pin evaluates with an empty standard input. That of the process is not a program's to read.
#[test]
fn an_evaluation_reads_an_empty_standard_input() {
    use std::io::Write;
    use std::process::Stdio;

    let Some(lib) = pinned_lib() else { return };
    let workspace = Workspace::new("lean-door-empty-stdin");
    let entry = workspace.write(
        "Reads.lean",
        format!(
            r#"{DEFINITIONS}def reads : IO Unit := do
  let stream ← IO.getStdin
  let line ← stream.getLine
  IO.println s!"[{{line}}]"
#eval reads
#eval reads
"#
        ),
    );
    let oracle = lib.parent().unwrap().parent().unwrap().join("bin/lean");
    for lean in [&oracle, &PathBuf::from(env!("CARGO_BIN_EXE_lean"))] {
        let mut child = Command::new(lean)
            .arg(&entry)
            .env("LEAN_PATH", &lib)
            .env("FLN_IMPORT_REUSE_DIR", full_io_records(&workspace))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        // Nobody need read it.
        let _ = child.stdin.take().unwrap().write_all(b"hello\nworld\n");
        let output = child.wait_with_output().unwrap();
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        assert_eq!(output.stdout, b"[]\n[]\n", "{output:?}");
    }
}

#[test]
fn checked_io_results_print_once_refuse_unprintable_actions_and_guard_their_output() {
    let Some(lib) = pinned_lib() else { return };
    let workspace = Workspace::new("lean-door-checked-io");
    let sentinel = workspace.write("sentinel.txt", "preserved");
    let source_path = format!(
        "(System.FilePath.mk {:?})",
        sentinel.to_str().expect("UTF-8 fixture path")
    );

    // The named action stays deferred until its one evaluation. Unit has no
    // result line; the record's checked printer uses its actual String field.
    let positive = workspace.write(
        "Printed.lean",
        format!(
            r#"{DEFINITIONS}def unusedUnreachable : Nat := unreachable!
def savedUnit : IO Unit := IO.println "unit-effect λ"
#eval savedUnit
#eval (show IO PrintedIO from do
  let stream ← IO.getStdout
  stream.putStr "record-effect λ\n"
  pure (PrintedIO.mk "\"io record λ\"\n"))
"#
        ),
    );
    let printed = lean_io(&workspace, &positive, &lib);
    assert_eq!(printed.code, 0, "{printed:?}");
    assert!(printed.stderr.is_empty(), "{printed:?}");
    assert_eq!(
        printed.stdout, "unit-effect λ\nrecord-effect λ\n\"io record λ\"\n",
        "{printed:?}"
    );

    // Exceptions keep their IO disposition. Effects completed before the
    // exception remain visible exactly once; no successful result is printed.
    let exception = workspace.write(
        "Exception.lean",
        format!(
            r#"{DEFINITIONS}#eval (show IO PrintedIO from do
  let stream ← IO.getStdout
  stream.putStr "before-exception\n"
  throw (IO.userError "expected exception λ"))
"#
        ),
    );
    let raised = lean_io(&workspace, &exception, &lib);
    assert_eq!(raised.code, 1, "{raised:?}");
    assert_eq!(
        raised.stdout,
        format!(
            "before-exception\n{}:8:0: error: expected exception λ\n",
            exception.display()
        ),
        "{raised:?}"
    );
    assert!(raised.stderr.is_empty(), "{raised:?}");
    let output = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["run", "--json"])
        .arg(&exception)
        .env("LEAN_PATH", &lib)
        .env("FLN_IMPORT_REUSE_DIR", full_io_records(&workspace))
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    let json = String::from_utf8(output.stderr).unwrap();
    assert!(json.starts_with('{') && json.ends_with("}\n"), "{json}");
    assert!(json.contains("\"class\":\"io-exception\""), "{json}");
    assert_eq!(json.matches("\"stdout\":").count(), 1, "{json}");
    assert!(
        json.contains("\"stdout\":\"before-exception\\n\""),
        "{json}"
    );

    // Printer selection happens before this otherwise valid action can
    // overwrite the sentinel or write stdout. There is no scalar fallback.
    let missing = workspace.write(
        "MissingPrinter.lean",
        format!(
            r#"{DEFINITIONS}inductive UnprintedIO where
  | value
set_option eval.derive.repr false in
#eval (show IO UnprintedIO from do
  IO.FS.writeFile {source_path} "must not write"
  let stream ← IO.getStdout
  stream.putStr "must not print\n"
  pure UnprintedIO.value)
"#
        ),
    );
    let missing = lean_io(&workspace, &missing, &lib);
    assert_eq!(missing.code, 1, "{missing:?}");
    assert!(missing.stderr.is_empty(), "{missing:?}");
    // The message is the whole output: the action never ran.
    let (position, message) = missing.stdout.split_once(": error: ").expect("an error");
    assert!(position.contains("MissingPrinter.lean:"), "{missing:?}");
    assert_eq!(
        message,
        "could not synthesize a `Repr` or `ToString` instance for type\n  UnprintedIO\n"
    );
    assert_eq!(std::fs::read(&sentinel).unwrap(), b"preserved");

    // Stream output is one info message before the separately printed value.
    // A guarded action really executes once, including non-stream effects;
    // the guard compares its isolated messages rather than suppressing IO.
    for (file, type_, result, expected) in [
        ("GuardUnit.lean", "Unit", "()", "info: guard-effect"),
        (
            "GuardFormat.lean",
            "PrintedIO",
            "PrintedIO.mk \"guard-value\"",
            "info: guard-effect\n---\ninfo: guard-value",
        ),
    ] {
        let guarded = workspace.write(
            file,
            format!(
                r#"{DEFINITIONS}/-- {expected} -/
#guard_msgs in
#eval (show IO {type_} from do
  IO.FS.writeFile {source_path} "guard ran"
  let stream ← IO.getStdout
  stream.putStr "guard-effect\n"
  pure ({result}))
"#
            ),
        );
        let checked = lean_io(&workspace, &guarded, &lib);
        assert_eq!(checked.code, 0, "{checked:?}");
        assert!(checked.stdout.is_empty(), "{checked:?}");
        assert!(checked.stderr.is_empty(), "{checked:?}");
        assert_eq!(std::fs::read(&sentinel).unwrap(), b"guard ran");
        if type_ == "Unit" {
            // FLBC publication validates guards on the PreferRaw route too.
            // A retained isolated transcript authorizes judging silent Unit;
            // it must not be mistaken for a Raw batch without that transcript.
            let artifact = workspace.0.join("guarded-unit.flbc");
            workspace
                .run(
                    &guarded,
                    Some(&lib),
                    &["--emit-flbc", artifact.to_str().unwrap()],
                )
                .complete();
            assert!(artifact.is_file());

            let wrong = workspace.write(
                "WrongGuardUnit.lean",
                format!("{DEFINITIONS}/-- info: different -/\n#guard_msgs in\n#eval IO.println \"guard-effect\"\n"),
            );
            let refused_artifact = workspace.0.join("wrong-guard-unit.flbc");
            workspace
                .run(
                    &wrong,
                    Some(&lib),
                    &["--emit-flbc", refused_artifact.to_str().unwrap()],
                )
                .refused("guard-msgs", 1);
            assert!(!refused_artifact.exists());
        }
    }

    let streams = workspace.write(
        "Streams.lean",
        format!(
            r#"{DEFINITIONS}def xs : Array Nat := #[1, 2]
#eval IO.print "first"
#eval IO.eprintln "second"
#eval (dbgTrace "traced" fun _ => (1 : Nat))
#eval (@panicCore Nat (Inhabited.mk 7) "recover")
#eval ([] : List Nat).head!
#eval xs[5]! == 1
#eval xs[1]! == 2
#eval "after"
"#
        ),
    );
    let captured = lean_io(&workspace, &streams, &lib);
    assert_eq!(captured.code, 0, "{captured:?}");
    assert!(captured.stderr.is_empty(), "{captured:?}");
    // The pin observation disables backtraces: compare the original message
    // and its stream, never host-dependent return addresses.
    let list_panic = "PANIC at List.head! Init.Data.List.BasicAux:80:12: empty list";
    let array_panic = "Error: index out of bounds";
    assert_eq!(
        captured.stdout,
        format!(
            "first\nsecond\ntraced\n1\nrecover\n7\n{list_panic}\n0\n{array_panic}\nfalse\ntrue\n\"after\"\n"
        )
    );
    let output = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["run", "--json"])
        .arg(&streams)
        .env("LEAN_PATH", &lib)
        .env("FLN_IMPORT_REUSE_DIR", full_io_records(&workspace))
        .env("LEAN_BACKTRACE", "0")
        .env_remove("LEAN_ABORT_ON_PANIC")
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    let json = String::from_utf8(output.stdout).unwrap();
    assert!(json.starts_with('{') && json.ends_with("}\n"), "{json}");
    assert_eq!(json.matches("\"stdout\":").count(), 1, "{json}");
    assert!(
        json.contains(&format!(
            "\"stdout\":\"firstsecond\\ntraced\\nrecover\\n{list_panic}\\n{array_panic}\\n\""
        )),
        "{json}"
    );
    // The fallback value belongs to the implicit Inhabited dictionary, not
    // to a scalar argument. The old malformed application must stay refused.
    let malformed = workspace.write(
        "MalformedPanic.lean",
        format!("{DEFINITIONS}#eval (panicCore (7 : Nat) \"recover\")\n"),
    );
    let refused = lean_io(&workspace, &malformed, &lib);
    assert_eq!(refused.code, 1, "{refused:?}");
    assert!(refused.stderr.is_empty(), "{refused:?}");
    assert!(
        refused
            .stdout
            .starts_with(&format!("{}:", malformed.display())),
        "{refused:?}"
    );
    assert!(
        refused.stdout.contains(": error: Type mismatch"),
        "{refused:?}"
    );

    // An action's output is a message of its own, as the pin's `#eval` logs it from inside
    // `withIsolatedStreams`: printed where the command is (after an earlier command's
    // warning), judged by a guard over it, and dropped with `drop info`, while the action's
    // other effects happen. The expected bytes are the pinned v4.32.0's on this file
    // (measured 2026-10-21).
    let guarded = workspace.write(
        "Guarded.lean",
        format!(
            r#"{DEFINITIONS}def warned : Nat := sorry
#eval IO.println "first"
/-- info: guarded λ -/
#guard_msgs in
#eval (show IO Unit from do
  IO.FS.writeFile {source_path} "written"
  IO.println "guarded λ")
/--
info: y
---
info: printed record
-/
#guard_msgs in
#eval (show IO PrintedIO from do
  IO.print "y"
  pure (PrintedIO.mk "printed record"))
#guard_msgs (drop info) in
#eval IO.println "dropped"
#eval (show IO PrintedIO from do
  IO.print "no newline"
  pure (PrintedIO.mk "record"))
#eval IO.println "last"
"#
        ),
    );
    let ran = lean_io(&workspace, &guarded, &lib);
    let expected = format!(
        "{}:8:4: warning: declaration uses `sorry`\nfirst\nno newline\nrecord\nlast\n",
        guarded.display()
    );
    assert_eq!(
        (ran.code, ran.stdout.as_str(), ran.stderr.as_str()),
        (0, expected.as_str(), ""),
        "{ran:?}"
    );
    assert_eq!(std::fs::read(&sentinel).unwrap(), b"written");

    // A guard whose expectation the output does not match is an error, as at the pin.
    let mismatch = workspace.write(
        "Mismatch.lean",
        format!(
            "{DEFINITIONS}/-- info: expected -/\n#guard_msgs in\n#eval IO.println \"actual\"\n"
        ),
    );
    let failed = lean_io(&workspace, &mismatch, &lib);
    assert_eq!(failed.code, 1, "{failed:?}");
    assert!(failed.stderr.is_empty(), "{failed:?}");
    assert!(
        failed.stdout.starts_with("actual\n")
            && failed
                .stdout
                .ends_with("\n\n- info: expected\n+ info: actual\n"),
        "{failed:?}"
    );
}
