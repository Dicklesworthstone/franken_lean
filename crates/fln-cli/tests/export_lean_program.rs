#![forbid(unsafe_code)]
//! `fln export` against the pinned `leanexport` program.
//!
//! `fixtures/export/ExportBasics.olean` was compiled by the pinned `lean` from
//! the `.lean` file beside it, and `ExportBasics.ndjson` is what the pinned
//! `leanexport --export-unsafe ExportBasics -- NAMES` printed for it, so the
//! byte comparison needs no Lean installation. The last two tests ask the
//! pinned programs themselves.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// Every kind of declaration: axiom, quotient, recursive, nested, mutual and
/// indexed inductive types, structures, definitions, theorem, opaque, unsafe.
const NAMES: [&str; 20] = [
    "Ax",
    "Eq.refl",
    "Quot.lift",
    "OfNat.ofNat",
    "List.rec",
    "String.ofList",
    "Pair",
    "Tree.rec",
    "Odd.step",
    "Unary",
    "compose",
    "twice",
    "swap",
    "big",
    "text",
    "same",
    "lifted",
    "hidden",
    "loop",
    "«odd name».«with.dot»",
];

fn fixtures() -> PathBuf {
    fln_core::checked_manifest_dir!().join("tests/fixtures/export")
}

fn fln(search: &Path, arguments: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_fln"))
        .arg("export")
        .args(arguments)
        .env("LEAN_PATH", search)
        .output()
        .expect("run fln export")
}

fn text(output: Output) -> String {
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).expect("the export is UTF-8")
}

/// The first line names the program that wrote the file; the rest must agree.
fn assert_same_export(ours: &str, pin: &str) {
    for (index, (ours, pin)) in ours.lines().zip(pin.lines()).enumerate().skip(1) {
        assert_eq!(ours, pin, "line {}", index + 1);
    }
    assert_eq!(ours.lines().count(), pin.lines().count());
}

fn scratch(test: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("export-{test}"));
    std::fs::create_dir_all(&dir).expect("create the scratch directory");
    dir
}

/// The pinned toolchain's own program, or `None` when it is not installed and
/// `FLN_REQUIRE_REFERENCE` does not demand it.
fn pinned(program: &str) -> Option<Command> {
    let lean = std::env::var_os("FLN_REFERENCE_LEAN").map(PathBuf::from);
    let found = lean
        .as_deref()
        .and_then(Path::parent)
        .map(|bin| bin.join(program))
        .filter(|path| path.is_file());
    let Some(path) = found else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "FLN_REFERENCE_LEAN has no `{program}` beside it"
        );
        eprintln!("typed_skip reason=pin-absent program={program}");
        return None;
    };
    let toolchain = path.parent().and_then(Path::parent).expect("a toolchain");
    let mut command = Command::new(&path);
    command
        .env("LEAN_SYSROOT", toolchain)
        .env_remove("LEAN_PATH");
    Some(command)
}

fn pinned_library() -> PathBuf {
    PathBuf::from(std::env::var_os("FLN_REFERENCE_LIB").expect("FLN_REFERENCE_LIB"))
}

/// Run the pinned independent checker on one export.
fn nanoda(test: &str, export: &str) -> Option<Output> {
    let mut checker = pinned("nanoda_bin")?;
    let dir = scratch(test);
    let config = dir.join("nanoda.json");
    std::fs::write(
        &config,
        r#"{"use_stdin":true,"permitted_axioms":["propext","Quot.sound","Classical.choice"],"unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true}"#,
    )
    .expect("write the checker configuration");
    let input = dir.join("export.ndjson");
    std::fs::write(&input, export).expect("write the export");
    let input = std::fs::File::open(&input).expect("open the export");
    Some(
        checker
            .arg(&config)
            .stdin(input)
            .output()
            .expect("run nanoda"),
    )
}

#[test]
fn every_declaration_kind_is_written_as_the_pin_writes_it() {
    let pin = std::fs::read_to_string(fixtures().join("ExportBasics.ndjson")).expect("read");
    let artifact = fixtures().join("ExportBasics.olean");
    let artifact = artifact.to_str().expect("a UTF-8 path");
    for input in ["ExportBasics", artifact] {
        let mut arguments = vec!["--export-unsafe", input, "--"];
        arguments.extend(NAMES);
        let ours = text(fln(&fixtures(), &arguments));
        assert!(ours.starts_with(r#"{"meta":{"exporter":{"name":"fln","#));
        assert_same_export(&ours, &pin);
    }
}

#[test]
fn a_module_without_names_exports_its_whole_environment_without_unsafe_declarations() {
    let whole = text(fln(&fixtures(), &["ExportBasics"]));
    let with_unsafe = text(fln(&fixtures(), &["--export-unsafe", "ExportBasics"]));
    // `loop` occurs only as the unsafe definition's name.
    assert!(!whole.contains(r#""str":"loop""#));
    assert!(with_unsafe.contains(r#""str":"loop""#));
    assert!(whole.contains(r#""str":"swap""#) && whole.contains(r#""str":"with.dot""#));
}

#[test]
fn refusals_write_no_export_and_keep_an_existing_file() {
    let kept = scratch("refusals").join("kept.ndjson");
    std::fs::write(&kept, "earlier export\n").expect("write");
    let kept_text = kept.to_str().expect("a UTF-8 path");
    let cases: [(&[&str], i32, &str); 3] = [
        (&["ExportBasics", "--", "swap", "absent"], 1, "`absent`"),
        (&["No.Such.Module"], 1, "`No.Such.Module`"),
        (&["--max-bytes", "1000", "ExportBasics"], 3, "--max-bytes"),
    ];
    for (arguments, code, message) in cases {
        let mut all = vec!["--output", kept_text];
        all.extend(arguments);
        let output = fln(&fixtures(), &all);
        assert_eq!(output.status.code(), Some(code), "{arguments:?}");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains(message), "{arguments:?}: {stderr}");
        assert!(output.stdout.is_empty());
        assert_eq!(
            std::fs::read_to_string(&kept).expect("read"),
            "earlier export\n"
        );
    }
    // The pin's own option for the first case: skip what is missing.
    let skipped = text(fln(
        &fixtures(),
        &["--ignore-missing", "ExportBasics", "--", "swap", "absent"],
    ));
    let alone = text(fln(&fixtures(), &["ExportBasics", "--", "swap"]));
    assert_eq!(skipped, alone);
}

#[test]
fn output_and_summary_describe_the_same_export() {
    let path = scratch("summary").join("nested/swap.ndjson");
    let path_text = path.to_str().expect("a UTF-8 path");
    let summary = text(fln(
        &fixtures(),
        &[
            "--json",
            "--output",
            path_text,
            "ExportBasics",
            "--",
            "swap",
        ],
    ));
    let written = std::fs::read_to_string(&path).expect("read the export");
    assert_eq!(
        written,
        text(fln(&fixtures(), &["ExportBasics", "--", "swap"]))
    );
    assert!(summary.starts_with(r#"{"schema":"fln.export/2","format":"3.1.0","#));
    assert!(summary.contains(&format!(r#""output_bytes":{}}}"#, written.len())));
}

#[test]
fn library_theorems_match_the_pin_and_pass_an_independent_checker() {
    let names = [
        "Nat.add_comm",
        "List.map_map",
        "Array.size_push",
        "String.append",
        "Fin.rev",
        "UInt8.toNat_add",
    ];
    let Some(mut exporter) = pinned("leanexport") else {
        return;
    };
    let pin = text(
        exporter
            .args(["Init", "--"])
            .args(names)
            .output()
            .expect("run leanexport"),
    );
    let mut arguments = vec!["Init", "--"];
    arguments.extend(names);
    let ours = text(fln(&pinned_library(), &arguments));
    assert_same_export(&ours, &pin);
    let Some(accepted) = nanoda("library", &ours) else {
        return;
    };
    let stderr = String::from_utf8_lossy(&accepted.stderr);
    assert!(accepted.status.success(), "{stderr}");
}

#[test]
fn a_checked_source_file_exports_a_proof_the_independent_checker_really_checks() {
    if pinned("nanoda_bin").is_none() {
        return;
    }
    let source = scratch("source").join("Mine.lean");
    std::fs::write(
        &source,
        "prelude\nimport Init.Prelude\n\
         theorem mine (p q : Prop) (h : And p q) : And q p := And.intro h.right h.left\n",
    )
    .expect("write the source");
    let source = source.to_str().expect("a UTF-8 path");
    let export = text(fln(&pinned_library(), &[source]));
    let accepted = nanoda("source", &export).expect("nanoda is present");
    let stderr = String::from_utf8_lossy(&accepted.stderr);
    assert!(accepted.status.success(), "{stderr}");

    // The last theorem is `mine`. Offer its statement as its own proof.
    let theorem = export
        .lines()
        .rfind(|line| line.starts_with(r#"{"thm":"#))
        .expect("a theorem");
    let field = |key: &str| {
        let rest = theorem.split_once(key).expect("a theorem field").1;
        rest.split([',', '}']).next().expect("a term number")
    };
    let (statement, proof) = (field(r#""type":"#), field(r#""value":"#));
    let forged = theorem.replace(
        &format!(r#""value":{proof}"#),
        &format!(r#""value":{statement}"#),
    );
    assert_ne!(forged, theorem);
    let rejected = nanoda("forged", &export.replace(theorem, &forged)).expect("nanoda is present");
    assert!(!rejected.status.success());
}
