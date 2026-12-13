//! Source-pipeline Reference differential (bead franken_lean-z8j.1.5).
//!
//! Examples, the source ladder and registered do-suite fixtures are judged by
//! the pinned Reference `lean` (Tribunal oracle, D8 capacity 1) and by FrankenLean's
//! two source front doors (`lean` and `fln check-source`). The observed
//! acceptance and `#eval`/`#check` output must match the checked-in ledger row
//! for that file, and every divergence must carry a class naming why it exists.
//! An unclassified divergence, a changed outcome, or a stale row fails, so the
//! ledger shrinks as divergences are fixed and cannot silently grow.
//!
//! FrankenLean's outcome is `accept` when its drop-in `lean` exits 0,
//! `check-only` when only `fln check-source` does, and `reject` when both return
//! a completed rejection. Typed native nonanswers fail the measurement. The
//! dangerous direction is accepting source the Reference rejects, whichever
//! door does it.
//! Output is compared only when the Reference and FrankenLean's `lean` both
//! accept: the two plain stdouts must be equal once every warning the Reference
//! reports (`--json`, its linters) is removed from both. A linter this door lacks
//! is not compared; a warning only this door prints is a difference.
//!
//! Without the pinned Reference toolchain the test prints a typed SKIP; set
//! `FLN_REQUIRE_REFERENCE=1` in any job that installs the pin so absence fails.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

const LEDGER: &str = "crates/fln-cli/tests/fixtures/reference_differential.tsv";
const LADDER: &str = "crates/fln-cli/tests/fixtures/source_ladder";
const REGISTERED_DO: &str = "crates/fln/tests/fixtures/reference_do";
const WORKERS: usize = 8;

#[derive(Debug, Clone, PartialEq, Eq)]
struct Observed {
    reference: &'static str,
    frankenlean: &'static str,
    output: &'static str,
    reference_first_error: String,
}

#[derive(Debug, Clone)]
struct LedgerRow {
    reference: String,
    frankenlean: String,
    output: String,
    class: String,
    note: String,
}

fn reference_lean(root: &Path) -> Result<PathBuf, String> {
    let lock = std::fs::read_to_string(root.join("SUITE.lock"))
        .map_err(|error| format!("cannot read SUITE.lock: {error}"))?;
    let tag = lock
        .lines()
        .map(str::trim)
        .find(|line| line.starts_with("reference "))
        .and_then(|line| {
            line.split_whitespace()
                .find_map(|word| word.strip_prefix("tag="))
        })
        .ok_or("SUITE.lock has no reference tag")?
        .to_owned();
    let elan = std::env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|home| PathBuf::from(home).join(".elan")))
        .ok_or("neither ELAN_HOME nor HOME is set")?;
    let lean = elan
        .join("toolchains")
        .join(format!("leanprover--lean4---{tag}"))
        .join("bin")
        .join("lean");
    if lean.is_file() {
        Ok(lean)
    } else {
        Err(format!(
            "pinned Reference lean not found at {}",
            lean.display()
        ))
    }
}

/// Decode the JSON string value of `key` in one flat JSON object line.
fn json_string_field(line: &str, key: &str) -> Option<String> {
    let needle = format!("\"{key}\":\"");
    let start = line.find(&needle)? + needle.len();
    let mut out = String::new();
    let mut chars = line[start..].chars();
    while let Some(ch) = chars.next() {
        match ch {
            '"' => return Some(out),
            '\\' => match chars.next()? {
                'n' => out.push('\n'),
                't' => out.push('\t'),
                'r' => out.push('\r'),
                'b' => out.push('\u{8}'),
                'f' => out.push('\u{c}'),
                'u' => {
                    let code: String = chars.by_ref().take(4).collect();
                    let mut value = u32::from_str_radix(&code, 16).ok()?;
                    if (0xD800..0xDC00).contains(&value) {
                        if chars.next()? != '\\' || chars.next()? != 'u' {
                            return None;
                        }
                        let low: String = chars.by_ref().take(4).collect();
                        let low = u32::from_str_radix(&low, 16).ok()?;
                        value = 0x10000 + ((value - 0xD800) << 10) + (low - 0xDC00);
                    }
                    out.push(char::from_u32(value)?);
                }
                other => out.push(other),
            },
            other => out.push(other),
        }
    }
    None
}

fn native_outcome(
    lean: &std::process::Output,
    check: &std::process::Output,
) -> Result<&'static str, String> {
    let completed = |output: &std::process::Output, surface: &str| match output.status.code() {
        Some(0) => Ok(true),
        Some(1) => Ok(false),
        _ => Err(format!(
            "{surface} returned a nonanswer ({:?}):\n{}{}",
            output.status.code(),
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )),
    };
    let lean_accepts = completed(lean, "lean")?;
    let check_accepts = completed(check, "fln check-source")?;
    Ok(if lean_accepts {
        "accept"
    } else if check_accepts {
        "check-only"
    } else {
        "reject"
    })
}

fn observe(reference: &Path, file: &Path) -> Observed {
    let reference_run = Command::new(reference)
        .arg("--json")
        .arg(file)
        .output()
        .expect("run pinned Reference lean");
    let reference_json = String::from_utf8_lossy(&reference_run.stdout);
    let mut first_error = String::new();
    // Each warning as the pin's plain output prints it, `file:line:column: warning: data`.
    let mut warnings = Vec::new();
    for line in reference_json.lines().filter(|line| line.starts_with('{')) {
        let severity = json_string_field(line, "severity").unwrap_or_default();
        let data = json_string_field(line, "data").unwrap_or_default();
        let position = |field: &str| {
            line.split("\"pos\":{")
                .nth(1)
                .and_then(|pos| pos.split(&format!("\"{field}\":")).nth(1))
                .and_then(|rest| rest.split(|c: char| !c.is_ascii_digit()).next())
                .unwrap_or("?")
                .to_owned()
        };
        if severity == "error" && first_error.is_empty() {
            first_error = format!(
                "{}: {}",
                position("line"),
                data.lines().next().unwrap_or_default()
            );
        } else if severity == "warning" {
            warnings.push(format!(
                "{}:{}:{}: warning: {data}\n",
                file.display(),
                position("line"),
                position("column")
            ));
        }
    }
    let reference_accepts = reference_run.status.success();

    let lean_run = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg(file)
        .output()
        .expect("run FrankenLean lean");
    let check_run = Command::new(env!("CARGO_BIN_EXE_fln"))
        .arg("check-source")
        .arg(file)
        .output()
        .expect("run fln check-source");
    let frankenlean = native_outcome(&lean_run, &check_run)
        .unwrap_or_else(|error| panic!("{}: {error}", file.display()));
    if file
        .parent()
        .is_some_and(|dir| dir.ends_with(REGISTERED_DO))
    {
        assert!(
            check_run.status.success(),
            "{}: registered seed program failed check-source: {}",
            file.display(),
            String::from_utf8_lossy(&check_run.stderr)
        );
    }

    let output = if reference_accepts && lean_run.status.success() {
        let plain = Command::new(reference)
            .arg(file)
            .output()
            .expect("run pinned Reference lean");
        // The pin's warnings are not compared: each is removed from both outputs, so a linter
        // this door lacks is not a difference, while a warning only this door prints is.
        let without_warnings = |bytes: &[u8]| {
            let mut text = String::from_utf8_lossy(bytes).into_owned();
            for warning in &warnings {
                if let Some(at) = text.find(warning.as_str()) {
                    text.replace_range(at..at + warning.len(), "");
                }
            }
            text
        };
        if without_warnings(&lean_run.stdout) == without_warnings(&plain.stdout) {
            "match"
        } else {
            "differ"
        }
    } else {
        "n/a"
    };
    Observed {
        reference: if reference_accepts {
            "accept"
        } else {
            "reject"
        },
        frankenlean,
        output,
        reference_first_error: first_error,
    }
}

fn corpus(root: &Path, dirs: &[&str], minimum: usize) -> Vec<String> {
    let mut files = Vec::new();
    for dir in dirs {
        let entries = std::fs::read_dir(root.join(dir)).expect("read corpus directory");
        for entry in entries {
            let path = entry.expect("corpus entry").path();
            if path.extension().and_then(|ext| ext.to_str()) == Some("lean") {
                let relative = path.strip_prefix(root).expect("corpus under root");
                files.push(relative.to_string_lossy().into_owned());
            }
        }
    }
    files.sort();
    assert!(
        files.len() >= minimum,
        "incomplete scan of {dirs:?}: only {} files",
        files.len()
    );
    files
}

fn load_ledger(root: &Path) -> BTreeMap<String, LedgerRow> {
    let text = std::fs::read_to_string(root.join(LEDGER)).expect("read differential ledger");
    let mut rows = BTreeMap::new();
    for (number, line) in text.lines().enumerate() {
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let fields: Vec<&str> = line.split('\t').collect();
        assert_eq!(
            fields.len(),
            6,
            "{LEDGER}:{}: expected 6 tab-separated fields",
            number + 1
        );
        let previous = rows.insert(
            fields[0].to_owned(),
            LedgerRow {
                reference: fields[1].to_owned(),
                frankenlean: fields[2].to_owned(),
                output: fields[3].to_owned(),
                class: fields[4].to_owned(),
                note: fields[5].to_owned(),
            },
        );
        assert!(
            previous.is_none(),
            "{LEDGER}: duplicate row for {}",
            fields[0]
        );
    }
    rows
}

/// The class a row may carry for its observed outcome.
fn class_is_valid(observed: &Observed, row: &LedgerRow) -> bool {
    match (observed.reference, observed.frankenlean, observed.output) {
        ("accept", "accept", "match") | ("reject", "reject", _) => row.class == "agree",
        ("accept", "accept", _) => row.class == "output-defect" && !row.note.is_empty(),
        // The drop-in `lean` door refuses Reference-accepted source (possibly
        // while the checker door accepts it): a capability gap, not a false accept.
        ("accept", "check-only" | "reject", _) => row.class == "unsupported",
        ("reject", "accept" | "check-only", _) => {
            matches!(
                row.class.as_str(),
                "fln-defect" | "missing-prelude" | "behavior-note" | "oracle-investigation"
            ) && !row.note.is_empty()
        }
        _ => false,
    }
}

#[test]
fn every_source_fixture_matches_its_reference_differential_ledger_row() {
    let root = fln_core::checked_workspace_root!();
    check_fixture_group(&root, corpus(&root, &["examples", LADDER], 100), false);
}

#[test]
fn registered_do_fixtures_match_the_pinned_reference() {
    let root = fln_core::checked_workspace_root!();
    check_fixture_group(&root, corpus(&root, &[REGISTERED_DO], 6), true);
}

// Partition the ledger by directory, never by the discovered files. That
// way even a stale row belongs to exactly one of the two pin-required tests.
fn check_fixture_group(root: &Path, files: Vec<String>, registered_do: bool) {
    let reference = match reference_lean(root) {
        Ok(reference) => reference,
        Err(reason) => {
            assert!(
                std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
                "FLN_REQUIRE_REFERENCE is set but {reason}"
            );
            eprintln!("SKIP source_reference_differential: {reason}");
            return;
        }
    };

    let next = AtomicUsize::new(0);
    let observed = Mutex::new(BTreeMap::new());
    std::thread::scope(|scope| {
        for _ in 0..WORKERS {
            scope.spawn(|| {
                loop {
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    let Some(file) = files.get(index) else { break };
                    let result = observe(&reference, &root.join(file));
                    observed.lock().unwrap().insert(file.clone(), result);
                }
            });
        }
    });
    let observed = observed.into_inner().unwrap();

    let mut ledger = load_ledger(root);
    ledger.retain(|file, _| Path::new(file).starts_with(REGISTERED_DO) == registered_do);
    let mut problems = Vec::new();
    for (file, seen) in &observed {
        let proposed = format!(
            "{file}\t{}\t{}\t{}\tCLASS\t{}",
            seen.reference, seen.frankenlean, seen.output, seen.reference_first_error
        );
        match ledger.get(file) {
            None => problems.push(format!("no ledger row; observed: {proposed}")),
            Some(row) => {
                if row.reference != seen.reference
                    || row.frankenlean != seen.frankenlean
                    || row.output != seen.output
                {
                    problems.push(format!(
                        "outcome changed (ledger {} / {} / {}); observed: {proposed}",
                        row.reference, row.frankenlean, row.output
                    ));
                } else if !class_is_valid(seen, row) {
                    problems.push(format!(
                        "class `{}` is not valid for this outcome; observed: {proposed}",
                        row.class
                    ));
                }
            }
        }
    }
    for file in ledger.keys() {
        if !observed.contains_key(file) {
            problems.push(format!("stale ledger row for {file}: no such corpus file"));
        }
    }
    let divergent = observed
        .values()
        .filter(|seen| seen.reference == "reject" && seen.frankenlean != "reject")
        .count();
    eprintln!(
        "source_reference_differential: {} files, {divergent} accepted by FrankenLean but rejected by the Reference",
        observed.len()
    );
    assert!(
        problems.is_empty(),
        "{} ledger problem(s) in {LEDGER}:\n{}",
        problems.len(),
        problems.join("\n")
    );
}

#[test]
fn json_string_field_decodes_escapes_and_surrogate_pairs() {
    let line = r#"{"data":"a\"b\\c\ndé😀","severity":"information"}"#;
    assert_eq!(
        json_string_field(line, "data").as_deref(),
        Some("a\"b\\c\nd\u{e9}\u{1F600}")
    );
    assert_eq!(
        json_string_field(line, "severity").as_deref(),
        Some("information")
    );
    assert_eq!(json_string_field(line, "missing"), None);
}

#[test]
fn real_native_nonanswers_cannot_become_parity_verdicts() {
    use std::io::Write;
    use std::process::Stdio;

    let accepted = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg("--version")
        .output()
        .unwrap();
    let mut child = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg("--stdin")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(b"prelude\ndef broken :")
        .unwrap();
    let rejected = child.wait_with_output().unwrap();
    let exhausted = Command::new(env!("CARGO_BIN_EXE_lean"))
        .args(["--max-bytes=1", "--run", "/missing/Main.lean", "too big"])
        .output()
        .unwrap();
    assert_eq!(accepted.status.code(), Some(0));
    assert_eq!(rejected.status.code(), Some(1));
    assert_eq!(exhausted.status.code(), Some(3));
    assert!(String::from_utf8_lossy(&exhausted.stderr).starts_with("lean: resource:"));
    assert_eq!(native_outcome(&accepted, &accepted).unwrap(), "accept");
    assert_eq!(native_outcome(&rejected, &accepted).unwrap(), "check-only");
    assert_eq!(native_outcome(&rejected, &rejected).unwrap(), "reject");
    for (lean, check) in [
        (&exhausted, &accepted),
        (&exhausted, &rejected),
        (&rejected, &exhausted),
        (&accepted, &exhausted),
    ] {
        assert!(native_outcome(lean, check).is_err());
    }
}

#[test]
fn class_rules_refuse_an_unclassified_false_acceptance() {
    let observed = Observed {
        reference: "reject",
        frankenlean: "accept",
        output: "n/a",
        reference_first_error: "3: Type mismatch".to_owned(),
    };
    let row = |class: &str, note: &str| LedgerRow {
        reference: "reject".to_owned(),
        frankenlean: "accept".to_owned(),
        output: "n/a".to_owned(),
        class: class.to_owned(),
        note: note.to_owned(),
    };
    assert!(!class_is_valid(&observed, &row("agree", "")));
    assert!(!class_is_valid(&observed, &row("fln-defect", "")));
    assert!(class_is_valid(
        &observed,
        &row("fln-defect", "bead franken_lean-z8j.1.6.3")
    ));
}

/// The seed-dialect freeze, held without the pin (bead fln-ew20): every file
/// this repository presents as Lean has a ledger row, and a row that does not
/// `agree` with the Reference must be one of `DIVERGENCE_ALLOWANCE`. Whether
/// each row still describes the real outcome is the pinned rig's job above.
fn freeze_problems(
    files: &[String],
    ledger: &BTreeMap<String, LedgerRow>,
    allowance: &[&str],
) -> Vec<String> {
    let allowed: std::collections::BTreeSet<&str> = allowance.iter().copied().collect();
    let mut problems = Vec::new();
    for file in ledger.keys() {
        if Path::new(file).starts_with(REGISTERED_DO) && !files.contains(file) {
            problems.push(format!("{file}: no registered fixture for ledger row"));
        }
    }
    for file in files {
        match ledger.get(file) {
            None => problems.push(format!(
                "{file}: no ledger row; derive it with the pinned rig, and a new example must agree"
            )),
            Some(row)
                if Path::new(file).starts_with(REGISTERED_DO)
                    && (row.reference != "accept"
                        || row.frankenlean != "accept"
                        || row.output != "match"
                        || row.class != "agree") =>
            {
                problems.push(format!(
                    "{file}: registered source must be accepted with matching output"
                ));
            }
            Some(row) if row.class != "agree" && !allowed.contains(file.as_str()) => {
                problems.push(format!(
                    "{file}: class `{}` is outside the frozen divergence allowance; a new or changed \
                     example must agree with the Reference",
                    row.class
                ));
            }
            Some(_) => {}
        }
    }
    problems
}

#[test]
fn every_corpus_file_has_a_row_and_no_new_divergence_is_admitted() {
    let root = fln_core::checked_workspace_root!();
    let mut files = corpus(&root, &["examples", LADDER], 100);
    files.extend(corpus(&root, &[REGISTERED_DO], 6));
    let ledger = load_ledger(&root);
    assert!(
        files.len() >= 100 && ledger.len() >= 100,
        "corpus {} files, ledger {} rows: a broken scan is not a clean corpus",
        files.len(),
        ledger.len()
    );
    let problems = freeze_problems(&files, &ledger, DIVERGENCE_ALLOWANCE);
    assert!(
        problems.is_empty(),
        "{} freeze problem(s) in {LEDGER}:\n{}",
        problems.len(),
        problems.join("\n")
    );
}

#[test]
fn registered_sources_cannot_be_frozen_as_divergences_or_mutual_rejections() {
    let path = format!("{REGISTERED_DO}/plant.lean");
    let files = vec![path.clone()];
    let mut ledger = BTreeMap::new();
    let allowance = [path.as_str()];
    assert_eq!(freeze_problems(&files, &ledger, &allowance).len(), 1);
    for (reference, frankenlean, output, class, valid) in [
        ("reject", "accept", "n/a", "fln-defect", false),
        ("accept", "check-only", "n/a", "unsupported", false),
        ("reject", "reject", "n/a", "agree", false),
        ("accept", "accept", "differ", "agree", false),
        ("accept", "accept", "match", "fln-defect", false),
        ("accept", "accept", "match", "agree", true),
    ] {
        ledger.insert(
            path.clone(),
            LedgerRow {
                reference: reference.into(),
                frankenlean: frankenlean.into(),
                output: output.into(),
                class: class.into(),
                note: String::new(),
            },
        );
        let problems = freeze_problems(&files, &ledger, &allowance);
        if valid {
            assert!(problems.is_empty());
            assert_eq!(freeze_problems(&[], &ledger, &allowance).len(), 1);
        } else {
            assert_eq!(problems.len(), 1);
            assert!(problems[0].starts_with(&path));
        }
    }
}

#[test]
fn the_freeze_refuses_unledgered_or_newly_divergent_files_and_admits_a_repair() {
    let row = |class: &str| LedgerRow {
        reference: "accept".to_owned(),
        frankenlean: "accept".to_owned(),
        output: "match".to_owned(),
        class: class.to_owned(),
        note: String::new(),
    };
    let files: Vec<String> = ["a.lean", "b.lean", "c.lean"]
        .into_iter()
        .map(str::to_owned)
        .collect();
    let mut ledger = BTreeMap::from([
        ("a.lean".to_owned(), row("agree")),
        ("b.lean".to_owned(), row("fln-defect")),
    ]);
    // `c.lean` has no row, and `b.lean` diverges without an allowance entry.
    let problems = freeze_problems(&files, &ledger, &[]);
    assert_eq!(problems.len(), 2, "{problems:?}");
    assert!(
        problems[0].starts_with("b.lean: class `fln-defect`"),
        "{problems:?}"
    );
    assert!(
        problems[1].starts_with("c.lean: no ledger row"),
        "{problems:?}"
    );
    // An allowed divergence passes; a missing row still does not.
    ledger.insert("c.lean".to_owned(), row("agree"));
    assert!(freeze_problems(&files, &ledger, &["b.lean"]).is_empty());
    assert_eq!(freeze_problems(&files, &ledger, &[]).len(), 1);
    // A repaired row agrees, so its entry can be deleted.
    ledger.insert("b.lean".to_owned(), row("agree"));
    assert!(freeze_problems(&files, &ledger, &[]).is_empty());
}

#[test]
fn fln_5efd_semireducible_ofnat_diagnostics_match_reference_pin() {
    use std::io::Write;
    use std::process::Stdio;

    let root = fln_core::checked_workspace_root!();
    let reference = match reference_lean(&root) {
        Ok(reference) => reference,
        Err(reason) => {
            assert!(
                std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
                "FLN_REQUIRE_REFERENCE is set but {reason}"
            );
            eprintln!(
                "SKIP fln_5efd_semireducible_ofnat_diagnostics_match_reference_pin: {reason}"
            );
            return;
        }
    };

    let control = "crates/fln-cli/tests/fixtures/source_ladder/ofnat_alias_control.lean";
    let ref_control = Command::new(&reference)
        .current_dir(&root)
        .arg(control)
        .output()
        .expect("run pinned Reference lean on fln-5efd control");
    assert_eq!(ref_control.status.code(), Some(0), "{ref_control:?}");
    let fln_control = Command::new(env!("CARGO_BIN_EXE_lean"))
        .current_dir(&root)
        .arg(control)
        .output()
        .expect("run FrankenLean lean on fln-5efd control");
    assert_eq!(fln_control.status.code(), Some(0), "{fln_control:?}");
    assert!(fln_control.stdout.is_empty(), "{fln_control:?}");
    assert!(fln_control.stderr.is_empty(), "{fln_control:?}");

    for rejected in [
        "crates/fln-cli/tests/fixtures/source_ladder/ofnat_semireducible_carrier_projection.lean",
        "crates/fln-cli/tests/fixtures/source_ladder/ofnat_semireducible_carrier_ascription.lean",
    ] {
        // Run the pinned Reference oracle FIRST (fln-5efd acceptance).
        let ref_out = Command::new(&reference)
            .current_dir(&root)
            .arg(rejected)
            .output()
            .expect("run pinned Reference lean on fln-5efd rejected fixture");
        assert_eq!(ref_out.status.code(), Some(1), "{rejected}: {ref_out:?}");
        let ref_diag = String::from_utf8_lossy(&ref_out.stdout);
        assert!(
            ref_diag.contains("error(lean.synthInstanceFailed): failed to synthesize instance of type class\n  OfNat b.carrier 31\n"),
            "{rejected}: unexpected Reference diagnostic:\n{ref_diag}"
        );

        let fln_out = Command::new(env!("CARGO_BIN_EXE_lean"))
            .current_dir(&root)
            .arg(rejected)
            .output()
            .expect("run FrankenLean lean on fln-5efd rejected fixture");
        assert_eq!(fln_out.status.code(), Some(1), "{rejected}: {fln_out:?}");
        assert!(fln_out.stderr.is_empty(), "{rejected}: {fln_out:?}");
        let fln_diag = String::from_utf8_lossy(&fln_out.stdout);
        assert_eq!(
            fln_diag, ref_diag,
            "{rejected}: FrankenLean diagnostic text diverged from pinned Reference lean"
        );
    }

    let guarded = "\
prelude
import Init.Core
structure Carrier where
  carrier : Type
structure Value (A : Type) where
  value : A
structure Both extends Carrier, Value carrier where
  tag : Nat
def b : Both := { carrier := Nat, value := 31, tag := 37 }
def castV (b : Both) : Value b.carrier := b.toValue
/--
error: failed to synthesize instance of type class
  OfNat b.carrier 31
numerals are polymorphic in Lean, but the numeral `31` cannot be used in a context where the expected type is
  b.carrier
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : (castV b).value = 31 := by rfl
/--
error: failed to synthesize instance of type class
  OfNat b.carrier 31
numerals are polymorphic in Lean, but the numeral `31` cannot be used in a context where the expected type is
  b.carrier
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : (b.toValue.value : Nat) = 31 := by rfl
";
    for (label, use_reference) in [("reference", true), ("frankenlean", false)] {
        let mut command = if use_reference {
            Command::new(&reference)
        } else {
            Command::new(env!("CARGO_BIN_EXE_lean"))
        };
        let mut child = command
            .current_dir(&root)
            .arg("--stdin")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn lean --stdin");
        child
            .stdin
            .take()
            .expect("stdin pipe")
            .write_all(guarded.as_bytes())
            .expect("write guarded fln-5efd source");
        let output = child.wait_with_output().expect("wait lean --stdin");
        assert_eq!(
            output.status.code(),
            Some(0),
            "{label} #guard_msgs failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
    }
}

/// Rows that did not agree with the Reference when the freeze was enforced
/// (fln-ew20, measured at 022c8ce3). One-way: delete an entry once its row
/// agrees; never add one.
const DIVERGENCE_ALLOWANCE: &[&str] = &[
    "crates/fln-cli/tests/fixtures/source_ladder/induction_rw.lean",
    "crates/fln-cli/tests/fixtures/source_ladder/inductive_equation_compiler.lean",
    "crates/fln-cli/tests/fixtures/source_ladder/init_lemma_reference.lean",
    "crates/fln-cli/tests/fixtures/source_ladder/io_main.lean",
    "crates/fln-cli/tests/fixtures/source_ladder/option_do_notation.lean",
    "crates/fln-cli/tests/fixtures/source_ladder/string_interpolation.lean",
    "examples/native_constrained_matching.lean",
    "examples/native_constrained_recursion.lean",
    "examples/native_constructor_tactics.lean",
    "examples/native_equality_transport.lean",
    "examples/native_index_refinement.lean",
    "examples/native_indexed_elimination.lean",
    "examples/native_induction_specialization.lean",
    "examples/native_matrix_recursion.lean",
    "examples/native_quotients.lean",
    "examples/native_recursion.lean",
    "examples/native_simp_hypotheses.lean",
];
