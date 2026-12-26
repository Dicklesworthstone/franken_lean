//! CLI acceptance tests and pinned Reference Lean differential parity for `#eval`
//! presentation, `format.width` / `pp.oneline` / `eval.type` / `eval.pp`, and
//! `#guard_msgs` + `guard_msgs.diff` (GitHub issue #9).
#![forbid(unsafe_code)]

use std::{
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::{Arc, Mutex, PoisonError, Weak},
};

use fln_core::scratch::ScratchRoot;

/// One source file and the directory it lives in, which goes when this does.
struct SourceFile {
    path: PathBuf,
    _root: ScratchRoot,
}

impl std::ops::Deref for SourceFile {
    type Target = Path;

    fn deref(&self) -> &Path {
        &self.path
    }
}

fn write_temp_lean(tag: &str, source: &str) -> SourceFile {
    let root = ScratchRoot::suite(tag).unwrap();
    let path = root.join("Main.lean");
    std::fs::write(&path, source).unwrap();
    SourceFile { path, _root: root }
}

/// The import records the running tests share, so an import is admitted once per process.
/// Each test holds them for its whole body and the last one to finish reclaims them.
fn records() -> Arc<ScratchRoot> {
    static SHARED: Mutex<Weak<ScratchRoot>> = Mutex::new(Weak::new());
    let mut shared = SHARED.lock().unwrap_or_else(PoisonError::into_inner);
    shared.upgrade().unwrap_or_else(|| {
        let root = Arc::new(ScratchRoot::suite("eval-guard-records").unwrap());
        *shared = Arc::downgrade(&root);
        root
    })
}

fn pinned_lib() -> Option<PathBuf> {
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .or_else(|| {
            std::env::var_os("ELAN_HOME").map(|elan| {
                PathBuf::from(elan)
                    .join("toolchains")
                    .join(format!("leanprover--lean4---{}", fln::OLEAN_PIN_TAG))
                    .join("lib/lean")
            })
        })
        .or_else(|| {
            std::env::var_os("HOME").map(|home| {
                PathBuf::from(home)
                    .join(".elan/toolchains")
                    .join(format!("leanprover--lean4---{}", fln::OLEAN_PIN_TAG))
                    .join("lib/lean")
            })
        })
        .filter(|lib| lib.join("Init/Core.olean").is_file())
        .map(|lib| std::path::absolute(lib).expect("resolve the Reference library"));
    assert!(
        lib.is_some() || std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "FLN_REQUIRE_REFERENCE is set but pinned Reference lib/lean is absent"
    );
    lib
}

fn run_native(path: &Path, lib: Option<&Path>) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_lean"));
    if let Some(lib) = lib {
        cmd.env("LEAN_PATH", lib);
    } else {
        cmd.env_remove("LEAN_PATH");
        cmd.env_remove("ELAN_HOME");
    }
    if std::env::var_os("FLN_IMPORT_REUSE_DIR").is_none() {
        cmd.env("FLN_IMPORT_REUSE_DIR", records().path());
    }
    cmd.arg(path).output().unwrap()
}

fn run_fln_seed(path: &Path) -> Output {
    Command::new(env!("CARGO_BIN_EXE_fln"))
        .env_remove("LEAN_PATH")
        .env_remove("ELAN_HOME")
        .args(["run", "--json"])
        .arg(path)
        .output()
        .unwrap()
}

fn reference_lean() -> Option<PathBuf> {
    if let Some(raw) = std::env::var_os("FLN_GUARD_REFERENCE_LEAN")
        .or_else(|| std::env::var_os("FLN_REFERENCE_LEAN"))
    {
        let reference = PathBuf::from(raw);
        assert!(
            reference.is_file(),
            "the Reference must be an existing executable: {}",
            reference.display()
        );
        let version = Command::new(&reference).arg("--githash").output().unwrap();
        assert!(version.status.success(), "{version:?}");
        assert_eq!(
            String::from_utf8(version.stdout).unwrap().trim(),
            fln::OLEAN_PIN_COMMIT,
            "the Reference does not match fln::OLEAN_PIN_COMMIT"
        );
        return Some(reference);
    }
    if std::env::var_os("FLN_REQUIRE_REFERENCE").is_some() {
        panic!("FLN_REQUIRE_REFERENCE is set but FLN_REFERENCE_LEAN is unset");
    }
    None
}

fn reference_lib() -> Option<PathBuf> {
    pinned_lib()
}

fn run_oracle(oracle: &Path, path: &Path, lib: Option<&Path>) -> Output {
    let mut cmd = Command::new(oracle);
    if let Some(lib) = lib {
        cmd.env("LEAN_PATH", lib);
    }
    cmd.arg(path).output().unwrap()
}

fn assert_parity_success(tag: &str, source: &str, expected_stdout: &str, lib: Option<&Path>) {
    let path = write_temp_lean(tag, source);
    let native = run_native(&path, lib);
    assert_eq!(
        native.status.code(),
        Some(0),
        "{tag}\n{source}\nnative={native:?}"
    );
    assert_eq!(
        String::from_utf8_lossy(&native.stdout),
        expected_stdout,
        "{tag}\n{source}"
    );
    assert!(
        native.stderr.is_empty(),
        "{tag}\n{source}\nstderr={}",
        String::from_utf8_lossy(&native.stderr)
    );
    if let Some(oracle) = reference_lean() {
        let reference = run_oracle(&oracle, &path, lib);
        assert_eq!(
            reference.status.code(),
            native.status.code(),
            "{tag}\n{source}\nreference={reference:?}"
        );
        assert_eq!(
            reference.stdout, native.stdout,
            "{tag}\n{source}\nreference={reference:?}"
        );
        assert_eq!(
            reference.stderr, native.stderr,
            "{tag}\n{source}\nreference={reference:?}"
        );
    }
}

#[test]
fn acceptance_1_numeric_eval_minimal_and_lean_importing_environments_match_pin() {
    let _records = records();
    // Minimal headerless seed environment via `fln run --json` (no external `.olean` required).
    let seed_path = write_temp_lean("at1-seed-num", "#eval 2 + 2\n");
    let seed = run_fln_seed(&seed_path);
    assert_eq!(seed.status.code(), Some(0), "{seed:?}");
    let seed_stdout = String::from_utf8_lossy(&seed.stdout);
    assert!(seed_stdout.contains("\"finalValue\":4"), "{seed_stdout}");

    // Real pinned Lean-importing environment (`prelude` + `Init.Data.Repr`/`Init.Notation`)
    // compared byte-for-byte with Reference Lean when available.
    if let Some(lib) = reference_lib() {
        assert_parity_success(
            "at1-imported-minimal",
            concat!(
                "prelude\n",
                "import Init.Data.Repr\n",
                "import Init.Notation\n",
                "#eval (2 : Nat) + 2\n",
                "/-- info: 42 -/\n",
                "#guard_msgs in\n",
                "#eval (40 : Nat) + 2\n",
            ),
            "4\n",
            Some(&lib),
        );
    }
}

#[test]
fn acceptance_1_overlapping_printers_and_absent_printer_cli() {
    let _records = records();
    // End-to-end CLI execution over real pinned `Init.Data.Repr` + `Init.Data.ToString.Basic`
    // + `Init.Notation` + `Lean.MessageData` / `Lean.Expr` / `Lean.ToExpr` contracts.
    if let Some(lib) = reference_lib() {
        let source = concat!(
            "prelude\n",
            "import Init.Data.Repr\n",
            "import Init.Data.ToString.Basic\n",
            "import Init.Notation\n",
            "inductive Lean.Level where | zero | succ (u : Lean.Level)\n",
            "inductive Lean.Literal where | natVal (v : Nat) | strVal (v : String)\n",
            "inductive Lean.BinderInfo where | default | implicit | strictImplicit | instImplicit\n",
            "inductive Lean.Expr where\n",
            "  | bvar (i : Nat) | fvar (n : Lean.Name) | mvar (n : Lean.Name) | sort (u : Lean.Level)\n",
            "  | const (n : Lean.Name) (us : List Lean.Level) | app (f a : Lean.Expr)\n",
            "  | lam (n : Lean.Name) (t b : Lean.Expr) (bi : Lean.BinderInfo)\n",
            "  | forallE (n : Lean.Name) (t b : Lean.Expr) (bi : Lean.BinderInfo)\n",
            "  | letE (n : Lean.Name) (t v b : Lean.Expr) (nd : Bool)\n",
            "  | lit (v : Lean.Literal) | mdata (d : Nat) (e : Lean.Expr)\n",
            "  | proj (n : Lean.Name) (i : Nat) (s : Lean.Expr)\n",
            "inductive Lean.MessageData where | ofFormat (f : Std.Format) | ofExpr (e : Lean.Expr)\n",
            "class Lean.ToExpr (α : Type) where\n",
            "  toExpr : α → Lean.Expr\n",
            "  toTypeExpr : Lean.Expr\n",
            "inductive Overlap where | mk\n",
            "instance : Lean.ToExpr Overlap where\n",
            "  toExpr _ := Lean.Expr.lit (Lean.Literal.strVal \"toExpr-first\")\n",
            "  toTypeExpr := Lean.Expr.const (Lean.Name.str Lean.Name.anonymous \"Overlap\") List.nil\n",
            "instance : Repr Overlap where reprPrec _ _ := Std.Format.text \"repr-second\"\n",
            "instance : ToString Overlap where toString _ := \"toString-third\"\n",
            "inductive ReprAndStr where | mk\n",
            "instance : Repr ReprAndStr where reprPrec _ _ := Std.Format.text \"repr-wins\"\n",
            "instance : ToString ReprAndStr where toString _ := \"toString-loses\"\n",
            "inductive OnlyStr where | mk\n",
            "instance : ToString OnlyStr where toString _ := \"fallback-string\"\n",
            "/-- info: \"toExpr-first\" -/\n",
            "#guard_msgs in\n",
            "#eval Overlap.mk\n",
            "set_option eval.pp false in\n",
            "/-- info: repr-second -/\n",
            "#guard_msgs in\n",
            "#eval Overlap.mk\n",
            "set_option eval.pp false in\n",
            "set_option eval.type true in\n",
            "/-- info: repr-second : Overlap -/\n",
            "#guard_msgs in\n",
            "#eval Overlap.mk\n",
            "/-- info: repr-wins -/\n",
            "#guard_msgs in\n",
            "#eval ReprAndStr.mk\n",
            "/-- info: fallback-string -/\n",
            "#guard_msgs in\n",
            "#eval OnlyStr.mk\n",
        );
        let path = write_temp_lean("at1-overlap-imported", source);
        let output = run_native(&path, Some(&lib));
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        assert_eq!(String::from_utf8_lossy(&output.stdout), "");
        assert!(output.stderr.is_empty(), "{output:?}");

        // With the pin's printing classes imported, a missing printer is the pin's own error.
        let absent_imported = concat!(
            "prelude\n",
            "import Init.Data.Repr\n",
            "import Init.Data.ToString.Basic\n",
            "inductive NoPrinter where | mk\n",
            "set_option eval.derive.repr false in\n",
            "#eval NoPrinter.mk\n",
        );
        let absent_imp_path = write_temp_lean("at1-absent-imported", absent_imported);
        let absent_imp = run_native(&absent_imp_path, Some(&lib));
        assert_eq!(absent_imp.status.code(), Some(1), "{absent_imp:?}");
        assert_eq!(
            String::from_utf8_lossy(&absent_imp.stdout),
            format!(
                "{}:6:0: error: could not synthesize a `Repr` or `ToString` instance for type\n  NoPrinter\n",
                absent_imp_path.display()
            )
        );
        assert!(absent_imp.stderr.is_empty(), "{absent_imp:?}");
    }

    // Absent printer also refuses explicitly in an isolated `prelude` world (no `.olean` needed).
    let absent_source = concat!(
        "prelude\n",
        "inductive NoPrinter where | mk\n",
        "#eval NoPrinter.mk\n",
    );
    let absent_path = write_temp_lean("at1-absent-prelude", absent_source);
    let absent = run_native(&absent_path, None);
    assert_eq!(absent.status.code(), Some(5), "{absent:?}");
    assert!(absent.stdout.is_empty());
    let stderr = String::from_utf8_lossy(&absent.stderr);
    assert!(stderr.contains("capability"), "{stderr}");
}

#[test]
fn acceptance_2_proposition_proof_type_value_widths_and_eval_type_match_pin() {
    let _records = records();
    let Some(lib) = reference_lib() else {
        return;
    };
    // Proposition, value, `format.width`, `pp.oneline`, and `eval.type` (including real
    // width-triggered `pp.oneline` truncation and multi-line wrapping) + guarded proof/type errors.
    assert_parity_success(
        "at2-prop-value-options-guarded-errors",
        concat!(
            "prelude\n",
            "import Init.Data.Repr\n",
            "import Init.Data.ToString.Basic\n",
            "import Init.Notation\n",
            "import Init.Data.Nat.Basic\n",
            "structure VeryLongStructureNameWithFields where\n",
            "  firstField : Nat\n",
            "  secondField : Nat\n",
            "  deriving Repr\n",
            "#eval 1 + 1 = 2\n",
            "set_option eval.type true in\n",
            "#eval 1 + 1 = 2\n",
            "set_option eval.type true in\n",
            "#eval 2 + 2\n",
            "set_option format.width 10 in\n",
            "set_option eval.type true in\n",
            "#eval 2 + 2\n",
            "set_option pp.oneline true in\n",
            "set_option format.width 10 in\n",
            "set_option eval.type true in\n",
            "#eval (VeryLongStructureNameWithFields.mk 1 2, VeryLongStructureNameWithFields.mk 3 4)\n",
            "set_option format.width 10 in\n",
            "set_option eval.type true in\n",
            "#eval (VeryLongStructureNameWithFields.mk 1 2, VeryLongStructureNameWithFields.mk 3 4)\n",
            "/-- error: Cannot evaluate, proofs are not computationally relevant -/\n",
            "#guard_msgs in\n",
            "#eval (rfl : 1 = 1)\n",
            "/-- error: Cannot evaluate, types are not computationally relevant -/\n",
            "#guard_msgs in\n",
            "#eval Nat\n",
        ),
        concat!(
            "true\n",
            "true : Bool\n",
            "4 : Nat\n",
            "4 : Nat\n",
            "({ firstField := 1, secondField := 2 }, { firstField := 3, secondField := 4 }) : VeryLongStructureNameWithFields × [...]\n",
            "({ firstField := 1, secondField := 2 },\n { firstField := 3, secondField := 4 }) : VeryLongStructureNameWithFields × VeryLongStructureNameWithFields\n",
        ),
        Some(&lib),
    );

    // Unguarded proof and type evaluations both exit 1 with Lean's exact messages.
    for (tag, src, expected_msg) in [
        (
            "at2-proof-err",
            "prelude\nimport Init.Data.Repr\nimport Init.Notation\n#eval (rfl : 1 = 1)\n",
            "Cannot evaluate, proofs are not computationally relevant",
        ),
        (
            "at2-type-err",
            "prelude\nimport Init.Data.Repr\nimport Init.Notation\n#eval Nat\n",
            "Cannot evaluate, types are not computationally relevant",
        ),
    ] {
        let path = write_temp_lean(tag, src);
        let native = run_native(&path, Some(&lib));
        assert_eq!(native.status.code(), Some(1), "{tag}: {native:?}");
        let native_out = format!(
            "{}{}",
            String::from_utf8_lossy(&native.stdout),
            String::from_utf8_lossy(&native.stderr)
        );
        assert!(native_out.contains(expected_msg), "{tag}: {native_out}");
        if let Some(oracle) = reference_lean() {
            let reference = run_oracle(&oracle, &path, Some(&lib));
            assert_eq!(reference.status.code(), Some(1), "{tag}: {reference:?}");
            let ref_out = format!(
                "{}{}",
                String::from_utf8_lossy(&reference.stdout),
                String::from_utf8_lossy(&reference.stderr)
            );
            assert!(ref_out.contains(expected_msg), "{tag}: {ref_out}");
        }
    }
}

#[test]
fn acceptance_3_guard_msgs_match_mismatch_extra_diagnostic_diff_and_no_leak() {
    let _records = records();
    let Some(lib) = reference_lib() else {
        return;
    };
    const HEADER: &str = "prelude\nimport Init.Data.Repr\nimport Init.Notation\n";
    // 1. Matching message passes silently (verified against pin).
    assert_parity_success(
        "at3-match",
        &format!("{HEADER}/-- info: 4 -/\n#guard_msgs in\n#eval 2 + 2\n"),
        "",
        Some(&lib),
    );

    // 2. Deliberate mismatch with default `guard_msgs.diff = true` shows `-` / `+` line diff.
    let diff_on_path = write_temp_lean(
        "at3-diff-on",
        &format!("{HEADER}/-- info: 5 -/\n#guard_msgs in\n#eval 2 + 2\n"),
    );
    let diff_on = run_native(&diff_on_path, Some(&lib));
    assert_eq!(diff_on.status.code(), Some(1), "{diff_on:?}");
    let stderr_on = String::from_utf8_lossy(&diff_on.stderr);
    assert!(
        stderr_on.contains("Docstring on `#guard_msgs` does not match generated message"),
        "{stderr_on}"
    );
    assert!(
        stderr_on.contains("- info: 5\n+ info: 4"),
        "expected unified line diff when guard_msgs.diff is true:\n{stderr_on}"
    );
    if let Some(oracle) = reference_lean() {
        let reference = run_oracle(&oracle, &diff_on_path, Some(&lib));
        assert_eq!(reference.status.code(), Some(1));
        let ref_all = format!(
            "{}{}",
            String::from_utf8_lossy(&reference.stdout),
            String::from_utf8_lossy(&reference.stderr)
        );
        assert!(ref_all.contains("- info: 5\n+ info: 4"), "{ref_all}");
    }

    // 3. Deliberate mismatch with `set_option guard_msgs.diff false` shows raw produced text.
    let diff_off_path = write_temp_lean(
        "at3-diff-off",
        &format!(
            "{HEADER}set_option guard_msgs.diff false in\n/-- info: 5 -/\n#guard_msgs in\n#eval 2 + 2\n"
        ),
    );
    let diff_off = run_native(&diff_off_path, Some(&lib));
    assert_eq!(diff_off.status.code(), Some(1), "{diff_off:?}");
    let stderr_off = String::from_utf8_lossy(&diff_off.stderr);
    assert!(
        stderr_off.contains("Docstring on `#guard_msgs` does not match generated message"),
        "{stderr_off}"
    );
    assert!(stderr_off.contains("\n\ninfo: 4\n"), "{stderr_off}");
    assert!(
        !stderr_off.contains("- info: 5"),
        "guard_msgs.diff false must suppress diff markers:\n{stderr_off}"
    );
    if let Some(oracle) = reference_lean() {
        let reference = run_oracle(&oracle, &diff_off_path, Some(&lib));
        assert_eq!(reference.status.code(), Some(1));
        let ref_all = format!(
            "{}{}",
            String::from_utf8_lossy(&reference.stdout),
            String::from_utf8_lossy(&reference.stderr)
        );
        assert!(ref_all.contains("\n\ninfo: 4\n"), "{ref_all}");
        assert!(!ref_all.contains("- info: 5"), "{ref_all}");
    }

    // 4. Unexpected extra diagnostic: empty guard fails with `-\n+ info: 4` (and raw `info: 4` when diff=false).
    let extra_path = write_temp_lean(
        "at3-extra-on",
        &format!("{HEADER}#guard_msgs in\n#eval 2 + 2\n"),
    );
    let extra = run_native(&extra_path, Some(&lib));
    assert_eq!(extra.status.code(), Some(1), "{extra:?}");
    let stderr_extra = String::from_utf8_lossy(&extra.stderr);
    assert!(
        stderr_extra.contains("-\n+ info: 4"),
        "expected empty-vs-extra diff:\n{stderr_extra}"
    );

    // Unexpected extra sorry warning on a theorem guarded for empty output.
    let extra_warn_path = write_temp_lean(
        "at3-extra-warn",
        &format!("{HEADER}#guard_msgs in\ntheorem usesSorry : 1 = 1 := sorry\n"),
    );
    let extra_warn = run_native(&extra_warn_path, Some(&lib));
    assert_eq!(extra_warn.status.code(), Some(1), "{extra_warn:?}");
    let stderr_warn = String::from_utf8_lossy(&extra_warn.stderr);
    assert!(
        stderr_warn.contains("-\n+ warning: declaration uses `sorry`"),
        "expected unexpected sorry warning in diff:\n{stderr_warn}"
    );

    // 5. Failed guarded command must not leak declarations or confer proof acceptance.
    let leak_path = write_temp_lean(
        "at3-no-leak-mismatch",
        &format!(
            "{HEADER}/-- info: expected-but-missing -/\n#guard_msgs in\ndef mustNotBeObservedAfterMismatch : Nat := 99\n#eval mustNotBeObservedAfterMismatch\n"
        ),
    );
    let leak = run_native(&leak_path, Some(&lib));
    assert_eq!(leak.status.code(), Some(1), "{leak:?}");
    assert!(
        leak.stdout.is_empty(),
        "commands after a failed guard must not produce output: {:?}",
        String::from_utf8_lossy(&leak.stdout)
    );

    let bad_proof_path = write_temp_lean(
        "at3-no-proof-acceptance",
        &format!(
            "{HEADER}/-- error: Unknown identifier `missingProof` -/\n#guard_msgs in\nexample : 1 = 2 := missingProof\ntheorem stillUnprovable : 1 = 2 := rfl\n"
        ),
    );
    let bad_proof = run_native(&bad_proof_path, Some(&lib));
    assert_eq!(bad_proof.status.code(), Some(1), "{bad_proof:?}");
    let bad_proof_out = format!(
        "{}{}",
        String::from_utf8_lossy(&bad_proof.stdout),
        String::from_utf8_lossy(&bad_proof.stderr)
    );
    assert!(
        bad_proof_out.contains("error:"),
        "failed proof after guarded error must report an error and not accept: {bad_proof_out}"
    );
    if let Some(oracle) = reference_lean() {
        let reference = run_oracle(&oracle, &bad_proof_path, Some(&lib));
        assert_eq!(reference.status.code(), Some(1), "{reference:?}");
    }
}
