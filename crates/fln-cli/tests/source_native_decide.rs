//! `native_decide` and `decide +native` (vendored `src/Lean/Elab/Tactic/Decide.lean:57-100,
//! 186-189`, `src/Lean/Meta/Native.lean`), through the drop-in `lean` over `prelude` files. The
//! decision is compiled and run on this engine's own VM; on `true` the axiom
//! `<decl>._native.<tactic>.ax_…` is admitted before the declaration citing it, so `#print
//! axioms` lists it under the pin's name. Every program here was run through the pinned `lean`
//! v4.32.0 first (2026-10-23); the verdicts below are its verdicts, and each program runs through
//! the pinned binary again in the test when it is present.
#![forbid(unsafe_code)]
use std::path::{Path, PathBuf};
use std::process::Command;

const TACTICS: &str = "prelude\nimport Init.Tactics\n";

/// Accepted by the pin and here, printing exactly what the pin prints.
const ACCEPTED: &[(&str, &str, &str)] = &[
    (
        "theorem_and_its_axiom",
        "theorem t1 : 2 + 2 = 4 := by native_decide\n#print axioms t1\n#print t1\n",
        "'t1' depends on axioms: [t1._native.native_decide.ax_1_1]\ntheorem t1 : 2 + 2 = 4 :=\n\
         of_decide_eq_true t1._native.native_decide.ax_1_1\n",
    ),
    (
        "decide_native",
        "theorem t3 : 2 + 2 = 4 := by decide +native\n#print axioms t3\n",
        "'t3' depends on axioms: [t3._native.decide.ax_1_1]\n",
    ),
    (
        "one_axiom_per_goal",
        "theorem e10 : (1 = 1) ∧ (2 = 2) := by constructor <;> native_decide\n#print axioms e10\n",
        "'e10' depends on axioms: [e10._native.native_decide.ax_1_1, \
         e10._native.native_decide.ax_1_2]\n",
    ),
    // Backtracking restores the environment but not the name generator, and every axiom
    // `addDecl` checks asynchronously advances it (`Lean/CoreM.lean:407-410`,
    // `Lean/AddDecl.lean:167-169`).
    (
        "backtracking_keeps_the_index",
        "theorem g1 : 3 = 3 := by\n  first | (native_decide; fail) | (native_decide; fail) | \
         native_decide\n#print axioms g1\ntheorem g5 : 3 = 3 := by\n  first | (decide +native; \
         fail) | native_decide\n#print axioms g5\ntheorem g6 : 3 = 3 := by\n  have h : 2 = 2 := by \
         native_decide\n  native_decide\n#print axioms g6\n",
        "'g1' depends on axioms: [g1._native.native_decide.ax_1_3]\n'g5' depends on axioms: \
         [g5._native.native_decide.ax_1_2]\n'g6' depends on axioms: \
         [g6._native.native_decide.ax_1_1, g6._native.native_decide.ax_1_2]\n",
    ),
    // Only a theorem elaborated asynchronously names its axioms in a forked generator.
    (
        "definitions_namespaces_and_sync_theorems",
        "def d1 : 1 = 1 := by native_decide\n#print axioms d1\nnamespace N\ntheorem a5 : 1 = 1 := \
         by native_decide\nend N\n#print axioms N.a5\nset_option Elab.async false in\ntheorem e5 : \
         1 = 1 := by native_decide\n#print axioms e5\n",
        "definitions_namespaces_and_sync_theorems.lean:3:0: warning: Definition `d1` is a \
         proposition; use `theorem` instead of `def`\n\nNote: This linter can be disabled with \
         `set_option linter.defProp false`\n'd1' depends on axioms: [d1._native.native_decide.ax_1]\n\
         'N.a5' depends on axioms: [N.a5._native.native_decide.ax_1_1]\n'e5' depends on axioms: \
         [e5._native.native_decide.ax_1]\n",
    ),
    (
        "instance_defined_in_the_file",
        "inductive Color where\n  | red | green\ndef Color.isRed : Color → Bool\n  | .red => true\n  \
         | .green => false\ndef Good (c : Color) : Prop := c.isRed = true\ninstance (c : Color) : \
         Decidable (Good c) := decEq c.isRed true\ntheorem goodRed : Good .red := by \
         native_decide\n#print axioms goodRed\nexample : ¬ Good .green := by native_decide\n",
        "'goodRed' depends on axioms: [goodRed._native.native_decide.ax_1_1]\n",
    ),
    // A false example under a guard expecting the pin's message, and `first` taking the next
    // alternative after a false or open decision.
    (
        "guarded_false_and_fallbacks",
        "/--\nerror: Tactic `native_decide` evaluated that the proposition\n  2 + 2 = 5\nis \
         false\n-/\n#guard_msgs in\nexample : 2 + 2 = 5 := by native_decide\nexample (p : Prop) \
         [Decidable p] (h : p) : p := by\n  first | native_decide | exact h\nexample : 2 + 2 = 4 := \
         by\n  first | (native_decide; fail) | native_decide\n",
        "",
    ),
    (
        "guarded_false_theorem",
        "/--\nerror: Tactic `native_decide` evaluated that the proposition\n  2 + 2 = 5\nis \
         false\n-/\n#guard_msgs in\ntheorem guardedFalse (unused : Nat) : 2 + 2 = 5 := \
         by native_decide\n#print axioms guardedFalse\ntheorem following : 2 + 2 = 5 := \
         guardedFalse 0\n#print axioms following\n",
        "'guardedFalse' depends on axioms: [sorryAx]\n'following' depends on axioms: [sorryAx]\n",
    ),
    (
        "guarded_false_hypothesis",
        concat!(
            "/--\nerror: Tactic `native_decide` evaluated that the proposition\n  1 = 2\nis false\n-/\n",
            "#guard_msgs in\ntheorem nestedGuard : (1 = 2) ∧ (3 = 3) := by\n",
            "  have bad : 1 = 2 := by native_decide\n  exact ⟨bad, rfl⟩\n",
            "#print axioms nestedGuard\ntheorem following : 1 = 2 := nestedGuard.1\n",
            "#print axioms following\n",
        ),
        "'nestedGuard' depends on axioms: [sorryAx]\n'following' depends on axioms: [sorryAx]\n",
    ),
    (
        "compiled_definition",
        "def d2 : Fin 10 := ⟨3, by native_decide⟩\n#print axioms d2\n",
        "'d2' depends on axioms: [d2._native.native_decide.ax_1]\n",
    ),
    (
        "guarded_open_decision_theorem",
        "/--\nerror: Expected type must not contain free variables\n  n = 0\n\nHint: Use the \
         `+revert` option to automatically clean up and revert free variables\n-/\n#guard_msgs in\n\
         theorem openDecision (n : Nat) : n = 0 := by native_decide\n\
         #print axioms openDecision\n",
        "'openDecision' depends on axioms: [sorryAx]\n",
    ),
];

/// Accepted by the pin and here over a larger import, printing exactly what the pin prints.
const ACCEPTED_IMPORTS: &[(&str, &str, &str, &str)] = &[
    (
        "guarded_noncomputable_theorem",
        "prelude\nimport Init.Tactics\nimport Init.Classical\n",
        concat!(
            "open scoped Classical\n/--\n",
            "error: Tactic `native_decide` failed. Error: failed to compile definition, ",
            "consider marking it as 'noncomputable' because it depends on ",
            "'Classical.propDecidable', which is 'noncomputable'\n-/\n",
            "#guard_msgs in\n",
            "theorem guardedNoncomputable : ∃ k : Nat, 2 = 2 * k := by native_decide\n",
            "#print axioms guardedNoncomputable\n",
            "theorem following : ∃ k : Nat, 2 = 2 * k := guardedNoncomputable\n",
            "#print axioms following\n",
            "/--\n",
            "error: Tactic `native_decide` failed. Error: failed to compile definition, ",
            "consider marking it as 'noncomputable' because it depends on ",
            "'Classical.propDecidable', which is 'noncomputable'\n-/\n",
            "#guard_msgs in\n",
            "theorem nested : ∃ k : Nat, 2 = 2 * k := by\n",
            "  have h : ∃ k : Nat, 2 = 2 * k := by native_decide;\n",
            "  exact h\n",
            "#print axioms nested\n",
        ),
        "'guardedNoncomputable' depends on axioms: [sorryAx]\n\
         'following' depends on axioms: [sorryAx]\n'nested' depends on axioms: [sorryAx]\n",
    ),
    (
        "list_range",
        "prelude\nimport Init.Data.List.Basic\n",
        "theorem r : (List.range 100).length = 100 := by native_decide\n#print axioms r\n",
        "'r' depends on axioms: [r._native.native_decide.ax_1_1]\n",
    ),
    (
        "uint8_arithmetic",
        "prelude\nimport Init.Data.UInt.Basic\n",
        "theorem u : (-1 : UInt8) = 255 := by native_decide\n#print axioms u\nexample : \
         (200 : UInt8) + 100 = 44 := by native_decide\n",
        "'u' depends on axioms: [u._native.native_decide.ax_1_1]\n",
    ),
    (
        "guarded_uint_conversion",
        "prelude\nimport Init.Tactics\nimport Init.Data.UInt.Basic\nimport Init.Data.Repr\n",
        concat!(
            "/--\nerror: Tactic `native_decide` evaluated that the proposition\n",
            "  (Nat.toUInt64 123456789012345678901).toNat = 123456789012345678901\n",
            "is false\n-/\n#guard_msgs in\n",
            "theorem guardedConversion : False := by\n",
            "  have : (123456789012345678901).toUInt64.toNat = 123456789012345678901 := by native_decide\n",
            "  simp [Nat.toUInt64] at this\n",
            "#print axioms guardedConversion\n",
        ),
        "'guardedConversion' depends on axioms: [propext, sorryAx]\n",
    ),
    (
        "compiled_definition_evaluated",
        "prelude\nimport Init.Tactics\nimport Init.Data.Repr\n",
        "def d2 : Fin 10 := ⟨3, by native_decide⟩\n#print axioms d2\n#eval d2.val\n",
        "'d2' depends on axioms: [d2._native.native_decide.ax_1]\n3\n",
    ),
    (
        "array_native_map_true",
        "prelude\nimport Init.Data.Array.Basic\n",
        "theorem a : (#[1, 2, 3].map (· + 1)).size = 3 := by native_decide\n#print axioms a\n",
        "'a' depends on axioms: [propext, a._native.native_decide.ax_1_1]\n",
    ),
];

/// Rejected by the pin and here, with the pin's words (its first line).
const REJECTED: &[(&str, &str, &str, &str)] = &[
    (
        "false",
        TACTICS,
        "example : 2 + 2 = 5 := by native_decide\n",
        "Tactic `native_decide` evaluated that the proposition",
    ),
    (
        "decide_native_false",
        TACTICS,
        "example : 2 + 2 = 5 := by decide +native\n",
        "Tactic `decide` evaluated that the proposition",
    ),
    (
        "free_variable",
        TACTICS,
        "example (n : Nat) : n + 0 = n := by native_decide\n",
        "Expected type must not contain free variables",
    ),
    // The instance is the local one, so the decision mentions a local.
    (
        "local_instance",
        TACTICS,
        "example [inst : Decidable (1 = 1)] : 1 = 1 := by native_decide\n",
        "Tactic `native_decide` failed: Cannot native decide proposition with free variables",
    ),
    (
        "array_native_map_false",
        "prelude\nimport Init.Data.Array.Basic\n",
        "example : (#[1, 2, 3].map (· + 1)).size = 4 := by native_decide\n",
        "Tactic `native_decide` evaluated that the proposition",
    ),
];

/// Accepted by the pin; a typed non-answer here (exit 5), never a verdict.
const REFUSED: &[(&str, &str, &str, &str)] = &[
    (
        "guarded_multi_tactic_theorem",
        TACTICS,
        "/--\nerror: Tactic `native_decide` evaluated that the proposition\n  2 + 2 = 5\nis \
         false\n-/\n#guard_msgs in\ntheorem guardedMulti : 2 + 2 = 5 := by\n  skip\n  native_decide\n",
        "not implemented: `#guard_msgs`",
    ),
    // An instance's route does not carry the axiom to admission.
    (
        "instance_route",
        TACTICS,
        "instance : Inhabited (PLift (2 = 2)) := ⟨⟨by native_decide⟩⟩\n",
        "native evaluation is not available here",
    ),
];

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
        .filter(|lib| lib.join("Init/Tactics.olean").is_file());
    assert!(
        lib.is_some() || std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "the pinned Reference library is required"
    );
    if lib.is_none() {
        eprintln!("SKIP: pinned Reference lib/lean absent");
    }
    lib
}

fn workspace() -> PathBuf {
    let path = std::env::temp_dir().join(format!(
        "fln-native-decide-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos(),
    ));
    std::fs::create_dir(&path).unwrap();
    path
}

/// Exit code, stdout and stderr of `binary` on `args`, run from `root`.
fn run_args(
    binary: &Path,
    lib: &Path,
    root: &Path,
    args: &[&str],
) -> (Option<i32>, String, String) {
    let reuse = std::env::var_os("FLN_IMPORT_REUSE_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("records"));
    let output = Command::new(binary)
        .args(args)
        .current_dir(root)
        .env("LEAN_PATH", lib)
        .env("FLN_IMPORT_REUSE_DIR", reuse)
        .env("LEAN_BACKTRACE", "0")
        .output()
        .expect("run lean");
    (
        output.status.code(),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

/// Exit code, stdout and stderr of `binary` on `<name>.lean`, run from `root`.
fn run(binary: &Path, lib: &Path, root: &Path, name: &str) -> (Option<i32>, String, String) {
    let file = format!("{name}.lean");
    run_args(binary, lib, root, &[file.as_str()])
}

/// This crate's `lean` on `header` + `program`, and the pinned `lean` when it is installed.
#[allow(clippy::type_complexity)]
fn check(
    lib: &Path,
    root: &Path,
    name: &str,
    header: &str,
    program: &str,
) -> ((Option<i32>, String, String), Option<(Option<i32>, String)>) {
    std::fs::write(
        root.join(format!("{name}.lean")),
        format!("{header}{program}"),
    )
    .unwrap();
    let ours = run(Path::new(env!("CARGO_BIN_EXE_lean")), lib, root, name);
    let pinned = lib
        .parent()
        .and_then(Path::parent)
        .map(|toolchain| toolchain.join("bin/lean"))
        .filter(|lean| lean.is_file())
        .map(|lean| {
            let (code, stdout, _) = run(&lean, lib, root, name);
            (code, stdout)
        });
    (ours, pinned)
}

#[test]
fn kernel_decide_matches_the_pin() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace();
    // Kernel conversion can unfold `two` despite its elaborator transparency.
    // The failed branch must discard its auxiliary, and the next branch can reuse the name.
    let program = "@[irreducible] def two : Nat := 2\n\
        theorem checked : two = 2 := by decide +kernel\n\
        #print checked\n\
        #print axioms checked\n\
        theorem fallback : 3 = 3 := by\n  \
          first | (decide +kernel; fail) | decide (kernel := true)\n\
        #print fallback\n";
    let expected = "theorem checked : two = 2 :=\nchecked._proof_1_1\n\
        'checked' does not depend on any axioms\n\
        theorem fallback : 3 = 3 :=\nfallback._proof_1_1\n";
    let ((code, stdout, stderr), pinned) = check(&lib, &root, "kernel_decide", TACTICS, program);
    assert_eq!(code, Some(0), "{stdout}{stderr}");
    assert_eq!(stdout, expected);
    if let Some((code, stdout)) = pinned {
        assert_eq!(code, Some(0), "{stdout}");
        assert_eq!(stdout, expected);
    }

    let recovery = "/--\nerror: Tactic `decide` proved that the proposition\n  2 + 2 = 5\nis false\n-/\n\
        #guard_msgs in\n\
        theorem kernelFalse : 2 + 2 = 5 := by decide +kernel\n\
        theorem dependsOnKernelFalse : 2 + 2 = 5 := kernelFalse\n\
        #print axioms kernelFalse\n\
        #print axioms dependsOnKernelFalse\n";
    let expected = "'kernelFalse' depends on axioms: [sorryAx]\n\
        'dependsOnKernelFalse' depends on axioms: [sorryAx]\n";
    let ((code, stdout, stderr), pinned) =
        check(&lib, &root, "kernel_false_guard", TACTICS, recovery);
    assert_eq!(code, Some(0), "{stdout}{stderr}");
    assert_eq!(stdout, expected);
    if let Some((code, stdout)) = pinned {
        assert_eq!(code, Some(0), "{stdout}");
        assert_eq!(stdout, expected);
    }

    for (name, program, message) in [
        (
            "kernel_false",
            "example : 2 + 2 = 5 := by decide +kernel\n",
            "Tactic `decide` proved that the proposition\n  2 + 2 = 5\nis false",
        ),
        (
            "kernel_conflict",
            "example : 2 + 2 = 4 := by native_decide +kernel -native\n",
            "Tactic `native_decide` failed: Cannot simultaneously set both `+kernel` and `+native`",
        ),
    ] {
        let ((code, stdout, stderr), pinned) = check(&lib, &root, name, TACTICS, program);
        assert_eq!(code, Some(1), "{name}: {stdout}{stderr}");
        assert!(stdout.contains(message), "{name}: {stdout}{stderr}");
        if let Some((code, stdout)) = pinned {
            assert_eq!(code, Some(1), "{name}: {stdout}");
            assert!(stdout.contains(message), "{name}: {stdout}");
        }
    }

    let stuck = "opaque hidden : Nat := 2\nexample : hidden = 3 := by decide +kernel\n";
    let ((code, stdout, stderr), pinned) = check(&lib, &root, "kernel_stuck", TACTICS, stuck);
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    assert!(!stdout.contains("is false") && !stderr.contains("is false"));
    if let Some((code, stdout)) = pinned {
        assert_eq!(code, Some(1), "{stdout}");
        assert_eq!(
            stdout,
            "kernel_stuck.lean:4:27: error: Tactic `decide` failed to reduce\n\
             \x20 @decide (hidden = 3) (instDecidableEqNat hidden 3)\n\
             to `true` or `false`.\n\
             \n\
             Reduction got stuck at\n\
             \x20 hidden.beq 3\n",
            "the pin moved"
        );
    }
}

/// What the pin says about a false proposition and about one that mentions a local, and where.
#[test]
fn a_decision_that_fails_says_what_the_pin_says() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace();
    let program = "\
theorem plain : 2 + 2 = 5 := by decide
theorem late : 1 = 1 \u{2227} 3 < 2 := \u{27e8}by decide, by decide\u{27e9}
example : 3 < 2 := by decide +kernel
theorem open_ (n : Nat) (h : n = 0) : n + 0 = n := by decide
theorem shadowed (n : Nat) : \u{2200} n : Nat, n = n := by intro n; decide
example (n : Nat) : let m := n; m = 0 := by intro m; decide +kernel
example : let m := 2; m = 3 := by intro m; decide
theorem goesOn : 2 + 2 = 4 := by first | (have : 2 = 3 := by decide; rfl) | decide
#print axioms goesOn
#check @plain
";
    let ((code, stdout, stderr), pinned) = check(&lib, &root, "decision_fails", TACTICS, program);
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    for said in [
        "Tactic `decide` proved that the proposition\n  2 + 2 = 5\nis false",
        "Expected type must not contain free variables\n  n + 0 = n\n\nHint: Use the `+revert` \
         option to automatically clean up and revert free variables",
        "'goesOn' does not depend on any axioms",
    ] {
        assert!(stdout.contains(said), "{said}\n{stdout}{stderr}");
    }
    if let Some((code, theirs)) = pinned {
        assert_eq!(code, Some(1), "{theirs}");
        assert_eq!(stdout, theirs, "{stderr}");
    }
}

#[test]
fn check_prints_checked_auxiliaries_from_its_own_scratch_environment() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace();
    let program = "#check (by decide +kernel : 1 = 1)\n\
        #check (show 2 + 2 = 4 from by decide +kernel)\n\
        #check (show 1 = 1 from rfl)\n\
        #check (by (as_aux_lemma => rfl) : 3 = 3)\n\
        theorem _check._proof_1 : 4 = 4 := rfl\n\
        #check (by decide +kernel : 5 = 5)\n\
        #check _check._proof_1\n";
    let expected = "_check._proof_1 : 1 = 1\n\
        have this := _check._proof_1;\nthis : 2 + 2 = 4\n\
        have this := rfl;\nthis : 1 = 1\n\
        _check._proof_1 : 3 = 3\n\
        _check._proof_2 : 5 = 5\n\
        _check._proof_1 : 4 = 4\n";
    let ((code, stdout, stderr), pinned) =
        check(&lib, &root, "check_scratch_aux", TACTICS, program);
    assert_eq!(code, Some(0), "{stdout}{stderr}");
    assert_eq!(stdout, expected);
    assert!(stderr.is_empty(), "{stderr}");
    if let Some((code, stdout)) = pinned {
        assert_eq!(code, Some(0), "{stdout}");
        assert_eq!(stdout, expected);
    }
}

#[test]
fn check_runs_native_decisions_in_its_own_scratch_environment() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace();
    let program = "#check (by native_decide : 1 = 1)\n\
        #check (by decide +native : 2 + 2 = 4)\n\
        #check (by first | (native_decide; fail) | native_decide : 3 = 3)\n\
        /--\nerror: Tactic `native_decide` evaluated that the proposition\n  1 = 2\nis false\n-/\n\
        #guard_msgs in\n#check (by native_decide : 1 = 2)\n\
        theorem _check._native.native_decide.ax_1 : 4 = 4 := rfl\n\
        #check (by native_decide : 5 = 5)\n\
        #check _check._native.native_decide.ax_1\n";
    let expected = "of_decide_eq_true _check._native.native_decide.ax_1 : 1 = 1\n\
        of_decide_eq_true _check._native.decide.ax_1 : 2 + 2 = 4\n\
        of_decide_eq_true _check._native.native_decide.ax_2 : 3 = 3\n\
        of_decide_eq_true _check._native.native_decide.ax_2 : 5 = 5\n\
        _check._native.native_decide.ax_1 : 4 = 4\n";
    let ((code, stdout, stderr), pinned) =
        check(&lib, &root, "check_native_scratch", TACTICS, program);
    assert_eq!(code, Some(0), "{stdout}{stderr}");
    assert_eq!(stdout, expected);
    assert!(stderr.is_empty(), "{stderr}");
    if let Some((code, stdout)) = pinned {
        assert_eq!(code, Some(0), "{stdout}");
        assert_eq!(stdout, expected);
    }

    for (name, source, position, description) in [
        (
            "native_at",
            "#check (by /- λ -/ native_decide : 1 = 2)\n",
            "3:19",
            "`native_decide` evaluated",
        ),
        (
            "configured_at",
            "#check (by\n  decide +native : 1 = 2)\n",
            "4:2",
            "`decide` evaluated",
        ),
        (
            "crlf_at",
            "#check (by\r\n  decide +native : 1 = 2)\r\n",
            "4:2",
            "`decide` evaluated",
        ),
        (
            "kernel_at",
            "theorem f : 1 = 2 := by\n  decide +kernel\n",
            "4:2",
            "`decide` proved",
        ),
    ] {
        let expected = format!(
            "{name}.lean:{position}: error: Tactic {description} that the proposition\n  1 = 2\nis false\n"
        );
        let ((code, stdout, stderr), pinned) = check(&lib, &root, name, TACTICS, source);
        assert_eq!(code, Some(1), "{stdout}{stderr}");
        assert_eq!(stdout, expected);
        assert!(stderr.is_empty(), "{stderr}");
        if let Some((code, stdout)) = pinned {
            assert_eq!(code, Some(1), "{stdout}");
            assert_eq!(stdout, expected);
        }
    }
}

#[test]
fn check_prints_captured_native_output_after_the_query_result() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace();
    let program = "def traced : Nat := dbgTrace \"scratch native proof\" (fun _ => 7)\n\
        #check (by native_decide : traced = 7)\n\
        #check traced\n";
    let expected = "of_decide_eq_true _check._native.native_decide.ax_1 : traced = 7\n\
        scratch native proof\ntraced : Nat\n";
    let ((code, stdout, stderr), pinned) = check(
        &lib,
        &root,
        "check_native_capture",
        "prelude\nimport Init.Tactics\nimport Init.Util\n",
        program,
    );
    assert_eq!(code, Some(0), "{stdout}{stderr}");
    assert_eq!(stdout, expected);
    assert!(stderr.is_empty(), "{stderr}");
    if let Some((code, stdout)) = pinned {
        assert_eq!(code, Some(0), "{stdout}");
        assert_eq!(stdout, expected);
    }
}

#[test]
fn fixed_width_numeral_equality_simplifies_with_checked_proofs() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace();
    let header = "prelude\nimport Init.Tactics\nimport Init.Data.UInt.Basic\n";
    let program = "theorem distinct8 (h : (256 : UInt8) = 1) : False := by simp at h\n\
        theorem distinct16 (h : (65536 : UInt16) = 1) : False := by simp at h\n\
        theorem distinct32 (h : (4294967296 : UInt32) = 1) : False := by simp at h\n\
        theorem distinct64 (h : (18446744073709551615 : UInt64) = 1) : False := by simpa using h.symm.symm\n\
        theorem wrapped : (18446744073709551617 : UInt64) = 1 := by simp\n\
        abbrev Byte := UInt8\n\
        theorem aliasProof (h : (256 : Byte) = 1) : False := by simp at h\n\
        example (h : (UInt8.ofNat 257).toNat = 0) : False := by simp at h\n\
        example (h : (UInt16.ofNat 65537).toNat = 0) : False := by simp at h\n\
        example (h : (UInt32.ofNat 4294967297).toNat = 0) : False := by simp at h\n\
        example (h : (UInt64.ofNat 18446744073709551617).toNat = 0) : False := by simp at h\n\
        axiom UnrelatedConversionProp : Prop\n\
        axiom UInt64.reduceOfNat : UnrelatedConversionProp\n\
        example : (UInt64.ofNat 18446744073709551617).toNat = 1 := by\n  simp only [UInt64.reduceOfNat, UInt64.reduceToNat]\n\
        #print axioms distinct8\n#print axioms distinct16\n#print axioms distinct32\n\
        #print axioms distinct64\n#print axioms wrapped\n#print axioms aliasProof\n";
    let expected = "'distinct8' depends on axioms: [propext]\n\
        'distinct16' depends on axioms: [propext]\n\
        'distinct32' depends on axioms: [propext]\n\
        'distinct64' depends on axioms: [propext]\n\
        'wrapped' depends on axioms: [propext]\n\
        'aliasProof' depends on axioms: [propext]\n";
    let ((code, stdout, stderr), pinned) =
        check(&lib, &root, "fixed_width_defaults", header, program);
    assert_eq!(code, Some(0), "{stdout}{stderr}");
    assert_eq!(stdout, expected);
    assert!(stderr.is_empty(), "{stderr}");
    if let Some((code, stdout)) = pinned {
        assert_eq!(code, Some(0), "{stdout}");
        assert_eq!(stdout, expected);
    }

    let ((code, stdout, stderr), pinned) = check(
        &lib,
        &root,
        "unimported_uint_simproc_name",
        header,
        "example (h : (256 : UInt8) = 1) : False := by simpa only [UInt8.reduceEq] using h\n",
    );
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    assert!(stdout.contains("UInt8.reduceEq"), "{stdout}{stderr}");
    if let Some((code, stdout)) = pinned {
        assert_eq!(code, Some(1), "{stdout}");
        assert!(stdout.contains("UInt8.reduceEq"), "{stdout}");
    }

    let ((code, stdout, stderr), pinned) = check(
        &lib,
        &root,
        "shadowed_uint_name",
        header,
        "axiom P : Prop\naxiom UInt8.reduceEq : P\n\
         theorem usesTheorem : P := by simp only [UInt8.reduceEq]\n#print axioms usesTheorem\n",
    );
    let expected = "'usesTheorem' depends on axioms: [P, propext, UInt8.reduceEq]\n";
    assert_eq!(code, Some(0), "{stdout}{stderr}");
    assert_eq!(stdout, expected);
    assert!(stderr.is_empty(), "{stderr}");
    if let Some((code, stdout)) = pinned {
        assert_eq!(code, Some(0), "{stdout}");
        assert_eq!(stdout, expected);
    }
}

#[test]
fn native_decide_matches_the_pin() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    // One workspace, so each import closure is admitted once for every program.
    let root = workspace();
    let accepted = ACCEPTED
        .iter()
        .map(|&(name, program, expected)| (name, TACTICS, program, expected))
        .chain(ACCEPTED_IMPORTS.iter().copied());
    for (name, header, program, expected) in accepted {
        let ((code, stdout, stderr), pinned) = check(&lib, &root, name, header, program);
        assert_eq!(code, Some(0), "{name}: {program}\n{stderr}");
        assert_eq!(stdout, expected, "{name}: {program}");
        if let Some((code, stdout)) = pinned {
            assert_eq!(code, Some(0), "{name}: the pinned lean rejects it");
            assert_eq!(stdout, expected, "{name}: the pinned lean prints otherwise");
        }
    }
    for &(name, header, program, message) in REJECTED {
        let ((code, stdout, stderr), pinned) = check(&lib, &root, name, header, program);
        assert_eq!(code, Some(1), "{name}: {program}\n{stdout}{stderr}");
        assert!(
            stdout.contains(message),
            "{name}: not the pin's refusal\n{stdout}{stderr}"
        );
        assert!(stderr.is_empty(), "{name}: {stderr}");
        if let Some((code, stdout)) = pinned {
            assert_eq!(code, Some(1), "{name}: the pinned lean accepts it");
            assert!(stdout.contains(message), "{name}: the pin says\n{stdout}");
        }
    }
    for &(name, header, program, message) in REFUSED {
        let ((code, _, stderr), pinned) = check(&lib, &root, name, header, program);
        assert_eq!(code, Some(5), "{name}: not a typed non-answer\n{stderr}");
        assert!(stderr.contains(message), "{name}: {stderr}");
        if let Some((code, _)) = pinned {
            assert_eq!(code, Some(0), "{name}: the pinned lean rejects it");
        }
    }
}

#[test]
fn a_failed_array_fold_reports_the_checked_proposition_after_local_bindings() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace();
    let header = "prelude\nimport Init.Tactics\nimport Init.NotationExtra\n\
                  import Init.Data.Array.Basic\nimport Init.Data.List.Control\n";
    let program = r#"#check (#[] : Array Nat)
#check #[1, 2, 3]
#check ((· + ·) : Nat → Nat → Nat)
#check fun (x : Nat) => ((x + ·) : Nat → Nat)

/--
error: Tactic `native_decide` evaluated that the proposition
  foldl (fun x1 x2 => x1 + x2) 0 #[1, 2, 3] 0 5 = 0
is false
-/
#guard_msgs in
theorem Array.foldRefuses : False := by
  let x := #[1,2,3].foldl (. + .) 0 (stop := 5)
  have : x = 6 := by rfl
  have : x = 0 := by native_decide
  contradiction

#print axioms Array.foldRefuses
"#;
    let expected = "#[] : Array Nat\n#[1, 2, 3] : Array Nat\n\
                    fun x1 x2 => x1 + x2 : Nat → Nat → Nat\n\
                    fun x x_1 => x + x_1 : Nat → Nat → Nat\n\
                    'Array.foldRefuses' depends on axioms: [sorryAx]\n";
    let ((code, stdout, stderr), pinned) =
        check(&lib, &root, "guarded_array_fold", header, program);
    assert_eq!(code, Some(0), "{stdout}{stderr}");
    assert_eq!(stdout, expected);
    assert!(stderr.is_empty(), "{stderr}");
    if let Some((code, stdout)) = pinned {
        assert_eq!(code, Some(0), "{stdout}");
        assert_eq!(stdout, expected);
    }
}

#[test]
fn an_unguarded_false_theorem_reports_an_error() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace();
    let ((code, stdout, stderr), pinned) = check(
        &lib,
        &root,
        "unguarded_false_theorem",
        TACTICS,
        "theorem unguardedFalse : 2 + 2 = 5 := by native_decide\n",
    );
    let message = "Tactic `native_decide` evaluated that the proposition";
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    assert!(stdout.contains(message), "{stdout}{stderr}");
    if let Some((code, stdout)) = pinned {
        assert_eq!(code, Some(1), "{stdout}");
        assert!(stdout.contains(message), "{stdout}");
    }
}

/// An instance that panics while it is evaluated: the pin prints the message and continues with
/// the `Inhabited` default, `isTrue`, so the proof stands (vendored
/// `tests/elab/decideNativePanic.lean`). Both accept and emit identical stdout/stderr across
/// default `stderrAsMessages`, `set_option stderrAsMessages false`, and `#guard_msgs`.
#[test]
fn a_panicking_evaluation_continues_with_the_default_as_the_pin_does() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace();
    let header_defs = "inductive ItsTrue2 : Prop\n  | mk\ninstance : Inhabited (Decidable ItsTrue2) := \
                       ⟨isTrue .mk⟩\ninstance : Decidable ItsTrue2 := panic \"oh no\"\n";
    for (name, tail, expected_stdout, expected_stderr) in [
        (
            "panicking",
            "example : ItsTrue2 := by native_decide\n",
            "oh no\n",
            "",
        ),
        (
            "panicking_stderr_false",
            "set_option stderrAsMessages false\nexample : ItsTrue2 := by native_decide\n",
            "",
            "oh no\n",
        ),
        (
            "panicking_guarded_theorem",
            "/-- info: oh no -/\n#guard_msgs in\ntheorem t : ItsTrue2 := by native_decide\n",
            "",
            "",
        ),
        (
            "panicking_guarded_example",
            "#guard_msgs in\nexample : ItsTrue2 := by native_decide\n",
            "oh no\n",
            "",
        ),
    ] {
        let program = format!("{header_defs}{tail}");
        std::fs::write(
            root.join(format!("{name}.lean")),
            format!("{TACTICS}{program}"),
        )
        .unwrap();
        let (code, stdout, stderr) = run(Path::new(env!("CARGO_BIN_EXE_lean")), &lib, &root, name);
        assert_eq!(code, Some(0), "{name}: {stdout}{stderr}");
        assert_eq!(stdout, expected_stdout, "{name} stdout");
        assert_eq!(stderr, expected_stderr, "{name} stderr");
        if let Some(pin) = lib
            .parent()
            .and_then(Path::parent)
            .map(|toolchain| toolchain.join("bin/lean"))
            .filter(|lean| lean.is_file())
        {
            let (pin_code, pin_stdout, pin_stderr) = run(&pin, &lib, &root, name);
            assert_eq!(pin_code, Some(0), "{name}: the pinned lean rejects it");
            assert_eq!(pin_stdout, expected_stdout, "{name}: pin stdout");
            assert_eq!(pin_stderr, expected_stderr, "{name}: pin stderr");
        }
    }
}

/// Firing `panic!`, `assert!`, `unreachable!`, and `dbg_trace` surface forms match the pinned
/// `lean` on both `#eval` (`lean <file>`) and `def main` (`lean --run <file>`), stdout and stderr.
#[test]
fn firing_panic_assert_unreachable_and_dbg_trace_match_the_pin_under_eval_and_main() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace();
    let pin = lib
        .parent()
        .and_then(Path::parent)
        .map(|toolchain| toolchain.join("bin/lean"))
        .filter(|lean| lean.is_file());
    let eval_src = concat!(
        "prelude\nimport Init.Data.Nat.Basic\nimport Init.System.IO\n",
        "def f (n : Nat) : Nat := if n > 3 then panic! \"big\" else n\n",
        "def g (n : Nat) : Nat := assert! n < 3; n + 1\n",
        "def h (b : Bool) : Nat := if b then 10 else unreachable!\n",
        "def traced (n : Nat) : Nat := dbg_trace \"seen\"; n + 1\n",
        "#eval f 2\n#eval f 5\n#eval g 1\n#eval g 4\n#eval h true\n#eval h false\n#eval traced 4\n",
    );
    std::fs::write(root.join("PanicEval.lean"), eval_src).unwrap();
    let (code, stdout, stderr) = run(
        Path::new(env!("CARGO_BIN_EXE_lean")),
        &lib,
        &root,
        "PanicEval",
    );
    assert_eq!(code, Some(0), "{stdout}{stderr}");
    assert!(stderr.is_empty(), "{stderr}");
    if let Some(pin) = &pin {
        let (pin_code, pin_stdout, pin_stderr) = run(pin, &lib, &root, "PanicEval");
        assert_eq!(pin_code, Some(0));
        assert_eq!(stdout, pin_stdout);
        assert_eq!(stderr, pin_stderr);
    }

    let main_src = concat!(
        "prelude\nimport Init.Data.Nat.Basic\nimport Init.System.IO\n",
        "def f (n : Nat) : Nat := if n > 3 then panic! \"big\" else n\n",
        "def g (n : Nat) : Nat := assert! n < 3; n + 1\n",
        "def h (b : Bool) : Nat := if b then 10 else unreachable!\n",
        "def traced (n : Nat) : Nat := dbg_trace \"seen\"; n + 1\n",
        "def main : IO Unit := do\n",
        "  IO.println (f 5)\n",
        "  IO.println (g 4)\n",
        "  IO.println (h false)\n",
        "  IO.println (traced 4)\n",
    );
    std::fs::write(root.join("PanicMain.lean"), main_src).unwrap();
    let (m_code, m_out, m_err) = run_args(
        Path::new(env!("CARGO_BIN_EXE_lean")),
        &lib,
        &root,
        &["--run", "PanicMain.lean"],
    );
    assert_eq!(m_code, Some(0), "{m_out}{m_err}");
    if let Some(pin) = &pin {
        let (p_code, p_out, p_err) = run_args(pin, &lib, &root, &["--run", "PanicMain.lean"]);
        assert_eq!(p_code, Some(0));
        assert_eq!(m_out, p_out);
        assert_eq!(m_err, p_err);
    }
}
