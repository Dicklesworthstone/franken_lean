//! Real installed multi-target builds reuse checks, never trusted disk artifacts.
#![forbid(unsafe_code)]
use std::{
    io::{BufRead, BufReader, Write},
    path::{Path, PathBuf},
    process::{Child, ChildStdout, Command, Output, Stdio},
    sync::atomic::{AtomicUsize, Ordering},
};

static NEXT: AtomicUsize = AtomicUsize::new(0);
struct Package(PathBuf);
impl Package {
    fn new(root: &str) -> Self {
        let path = std::env::temp_dir().join(format!(
            "fln-lake-session-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        let package = Self(path);
        package.write(
            "lakefile.toml",
            format!("name = \"incremental\"\n[[lean_lib]]\nname = \"{root}\"\n"),
        );
        package
    }
    fn write(&self, relative: &str, bytes: impl AsRef<[u8]>) {
        let path = self.0.join(relative);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, bytes).unwrap();
    }
    fn build(&self, targets: &[&str], imports: Option<&Path>) -> Output {
        self.build_with(&[], targets, imports)
    }
    /// Each package keeps its own record store, so no test reads another's records
    /// (bead `franken_lean-z8j.1.1`).
    fn build_with(&self, options: &[&str], targets: &[&str], imports: Option<&Path>) -> Output {
        self.command(imports)
            .args(options)
            .args(targets)
            .output()
            .unwrap()
    }
    fn command(&self, imports: Option<&Path>) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_lake"));
        command
            .arg("--dir")
            .arg(&self.0)
            .args(["--json", "build"])
            .env("LEAN_PATH", imports.unwrap_or(&self.0.join("no-imports")))
            .env("FLN_IMPORT_REUSE_DIR", self.0.join(".records"));
        command
    }
    fn artifact(&self, name: &str) -> Vec<u8> {
        std::fs::read(
            self.output_dir()
                .join(format!("{}.olean", name.replace('.', "/"))),
        )
        .unwrap()
    }
    fn output_dir(&self) -> PathBuf {
        self.0.join(".lake/build/lib/lean")
    }
}
impl Drop for Package {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}
/// `cached` counts modules re-admitted from persisted records; `reused`, modules
/// reused from an earlier target of the same invocation.
fn success(output: Output, modules: usize, elaborated: usize, reused: usize, cached: usize) {
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    let report = String::from_utf8(output.stdout).unwrap();
    for field in [
        format!("\"modules_built\":{modules}"),
        format!("\"module_elaborations\":{elaborated}"),
        format!("\"module_checks_reused\":{reused}"),
        format!("\"modules_cached\":{cached}"),
        "\"admission\":\"K1+independent-checker\"".to_owned(),
    ] {
        assert!(report.contains(&field), "{field}: {report}");
    }
}
fn failure(output: Output) {
    assert!(!output.status.success(), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    assert!(!output.stderr.is_empty(), "{output:?}");
}
const BASE: &str = "prelude\ndef Lib.identity (P : Prop) (h : P) : P := h\n";
fn library() -> Package {
    let package = Package::new("Lib");
    package.write("Lib/Base.lean", BASE);
    for side in ["Left", "Right"] {
        package.write(
            &format!("Lib/{side}.lean"),
            format!("prelude\nimport Lib.Base\ntheorem Lib.{side} (P : Prop) (h : P) : P := Lib.identity P h\n"),
        );
    }
    package
}

struct Watch {
    child: Child,
    reports: BufReader<ChildStdout>,
}

impl Watch {
    fn start(package: &Package, args: &[&str], imports: Option<&Path>) -> Self {
        Self::spawn(package.command(imports), args)
    }

    fn spawn(mut command: Command, args: &[&str]) -> Self {
        let mut child = command
            .arg("--watch=stdin")
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let reports = BufReader::new(child.stdout.take().unwrap());
        Self { child, reports }
    }

    fn report(&mut self, trigger: &[u8], fields: &[&str]) -> String {
        self.child
            .stdin
            .as_mut()
            .unwrap()
            .write_all(trigger)
            .unwrap();
        let mut report = String::new();
        self.reports.read_line(&mut report).unwrap();
        assert!(
            report.starts_with("{\"schema\":\"fln.lake-build/2\","),
            "{report}"
        );
        for field in fields {
            assert!(report.contains(field), "missing {field} in {report}");
        }
        report
    }

    fn finish(mut self, expected: i32) {
        drop(self.child.stdin.take());
        assert_eq!(self.child.wait().unwrap().code(), Some(expected));
        assert!(self.reports.fill_buf().unwrap().is_empty());
    }
}

#[test]
fn resident_build_tracks_source_and_dependency_edits_and_repairs_products() {
    let package = library();
    let mut watch = Watch::start(&package, &["+Lib.Left:olean"], None);
    watch.report(b"", &["\"module_elaborations\":2"]);
    let before = package.artifact("Lib.Left");
    package.write(".lake/build/lib/lean/Lib/Left.olean", b"corrupt");
    watch.report(
        b"\r\n",
        &[
            "\"module_elaborations\":0",
            "\"module_checks_reused\":2",
            "\"modules_cached\":0",
            "\"reused_build_context\":true",
        ],
    );
    assert_eq!(package.artifact("Lib.Left"), before);
    let changed =
        "prelude\nimport Lib.Base\ntheorem Lib.new (P : Prop) (h : P) : P := Lib.identity P h\n";
    package.write("Lib/Left.lean", changed);
    watch.report(
        b"\n",
        &["\"module_elaborations\":1", "\"module_checks_reused\":1"],
    );
    let good = package.artifact("Lib.Left");
    assert_ne!(before, good);
    let base = package.artifact("Lib.Base");
    package.write("Lib/Base.lean", BASE.replace("identity", "different"));
    watch.report(b"\n", &["\"status\":\"error\"", "Lib.identity"]);
    assert_eq!(package.artifact("Lib.Left"), good);
    assert_eq!(package.artifact("Lib.Base"), base);
    package.write("Lib/Base.lean", BASE);
    let recovered = watch.report(b"\n", &["\"status\":\"success\""]);
    assert!(!recovered.contains("reused_build_context"));
    assert_eq!(package.artifact("Lib.Left"), good);
    watch.finish(0);
}

#[test]
fn resident_default_library_reloads_configuration_and_editor_positions() {
    let package = Package::new("Proofs");
    let config =
        "name = \"example\"\ndefaultTargets = [\"Proofs\"]\n[[lean_lib]]\nname = \"Proofs\"\n";
    let source = "prelude\nimport Proofs.Base\ntheorem again (P : Prop) (h : P) : P := keep P h\n";
    package.write("lakefile.toml", config);
    package.write(
        "Proofs/Base.lean",
        "prelude\ntheorem keep (P : Prop) (h : P) : P := h\n",
    );
    package.write("Proofs.lean", source);
    let mut watch = Watch::start(&package, &[], None);
    watch.report(b"", &["\"facet\":\"leanArts\"", "\"metadata_modules\":2"]);
    let bytes = |path: &str| std::fs::read(package.0.join(path)).unwrap();
    let original = bytes(".lake/build/lib/lean/Proofs.ilean");
    let object = package.artifact("Proofs");
    package.write(
        "lakefile.toml",
        format!("buildDir = \"alternate\"\n{config}"),
    );
    watch.report(
        b"\n",
        &["\"module_checks_reused\":2", "alternate/ir/Proofs.c"],
    );
    assert_eq!(object, bytes("alternate/lib/lean/Proofs.olean"));
    assert_eq!(original, bytes("alternate/lib/lean/Proofs.ilean"));
    package.write("Proofs.lean", format!("-- position change\n{source}"));
    watch.report(
        b"\n",
        &["\"module_elaborations\":1", "\"module_checks_reused\":1"],
    );
    let edited = bytes("alternate/lib/lean/Proofs.ilean");
    assert_ne!(edited, original);
    assert_eq!(original, bytes(".lake/build/lib/lean/Proofs.ilean"));
    watch.finish(0);
    let cold = package.build_with(&["--import-posture=recheck"], &[], None);
    success(cold, 2, 2, 0, 0);
    assert_eq!(edited, bytes("alternate/lib/lean/Proofs.ilean"));
}

#[test]
fn resident_input_is_bounded_and_never_interpreted_as_another_command() {
    let package = library();
    let mut child = package
        .command(None)
        .args(["--watch=stdin", "+Lib.Base:olean"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(b"clean\n\n").unwrap();
    let output = child.wait_with_output().unwrap();
    assert_eq!(output.status.code(), Some(1));
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert_eq!(stdout.lines().count(), 1);
    assert!(stdout.contains("\"status\":\"success\""));
    assert!(String::from_utf8_lossy(&output.stderr).contains("expects a blank line"));
    assert!(!package.artifact("Lib.Base").is_empty());
    failure(package.build(&["--watch=stdin", "--watch=stdin", "+Lib.Base:olean"], None));
}

#[test]
fn resident_build_revalidates_the_census_even_when_every_import_is_unchanged() {
    let census = match std::env::var_os("FLN_BUILTIN_PARTITION") {
        Some(path) => PathBuf::from(path),
        None => {
            let path = fln_core::checked_workspace_root!().join("contracts/builtin_partition.tsv");
            if !path.is_file() {
                eprintln!("SKIP: installed policy test requires {}", path.display());
                return;
            }
            path
        }
    };
    let producer = Package::new("Ext");
    producer.write("Ext.lean", BASE);
    success(producer.build(&["+Ext:olean"], None), 1, 1, 0, 0);
    let package = Package::new("Use");
    package.write("Use.lean", "prelude\nimport Ext\n");
    let policy = "sysroot/share/franken_lean/builtin_partition.tsv";
    let original = std::fs::read(census).unwrap();
    package.write(policy, &original);
    let mut command = package.command(Some(&producer.output_dir()));
    command.env("LEAN_SYSROOT", package.0.join("sysroot"));
    let mut watch = Watch::spawn(command, &["+Use:olean"]);
    watch.report(b"", &["\"status\":\"success\""]);
    watch.report(b"\n", &["\"reused_build_context\":true"]);
    let before = package.artifact("Use");
    package.write(policy, "damaged census\n");
    watch.report(b"\n", &["policy-refusal", "exact pinned census"]);
    assert_eq!(package.artifact("Use"), before);
    package.write(policy, original);
    watch.report(b"\n", &["\"status\":\"success\""]);
    watch.finish(0);
}

#[test]
fn resident_build_rechecks_changed_external_bytes_under_the_same_module_name() {
    let producer = Package::new("Ext");
    producer.write("Ext.lean", BASE);
    success(producer.build(&["+Ext:olean"], None), 1, 1, 0, 0);
    let search = producer.output_dir();
    let package = Package::new("Use");
    package.write(
        "Use.lean",
        "prelude\nimport Ext\ntheorem useIt (P : Prop) (h : P) : P := Lib.identity P h\n",
    );
    let mut watch = Watch::start(&package, &["+Use:olean"], Some(&search));
    watch.report(b"", &["\"module_elaborations\":1"]);
    watch.report(
        b"\n",
        &[
            "\"reused_build_context\":true",
            "\"module_checks_reused\":1",
        ],
    );
    let good = package.artifact("Use");
    let object = search.join("Ext.olean");
    let previous = object.metadata().unwrap();
    producer.write("Ext.lean", BASE.replace("identity", "switched"));
    success(producer.build(&["+Ext:olean"], None), 1, 1, 0, 0);
    let file = std::fs::File::options().write(true).open(object).unwrap();
    file.set_modified(previous.modified().unwrap()).unwrap();
    assert_eq!(file.metadata().unwrap().len(), previous.len());
    watch.report(b"\n", &["\"status\":\"error\"", "Lib.identity"]);
    assert_eq!(package.artifact("Use"), good);
    watch.finish(1);
}

#[test]
fn resident_build_honors_recheck_and_runs_commands_again() {
    let package = library();
    let mut watch = Watch::start(
        &package,
        &["--import-posture=recheck", "+Lib.Left:olean"],
        None,
    );
    for trigger in [b"".as_slice(), b"\n"] {
        let report = watch.report(
            trigger,
            &["\"module_elaborations\":2", "\"module_checks_reused\":0"],
        );
        assert!(!report.contains("reused_build_context"));
    }
    watch.finish(0);
    let mut watch = Watch::start(&package, &["+Lib.Base:olean"], None);
    watch.report(b"", &["\"status\":\"success\""]);
    for term in ["Prop", "Type"] {
        package.write("Lib/Base.lean", format!("{BASE}#check {term}\n"));
        let report = watch.report(
            b"\n",
            &[
                &format!("\"commandOutput\":\"{term} : "),
                "\"modules_cached\":0",
            ],
        );
        assert!(!report.contains("reused_build_context"));
    }
    watch.finish(0);
}

#[test]
fn command_modules_report_in_order_and_never_replay_declaration_records() {
    let package = library();
    let path = "Lib/Base.lean";
    let targets = ["+Lib.Left:olean", "+Lib.Right:olean"];
    let source = format!("{BASE}#check Prop\n#check Type\n");
    package.write(path, &source);
    let mut artifacts = Vec::new();
    for jobs in ["1", "8"] {
        let output = package.build_with(&["--jobs", jobs], &targets, None);
        assert!(output.status.success(), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        let report = String::from_utf8(output.stdout).unwrap();
        assert!(report.contains("\"modules_cached\":0"), "{report}");
        assert!(report.contains("\"module_elaborations\":3,"), "{report}");
        assert!(
            report.contains("\"module_records\":\"disabled-source-commands\""),
            "{report}"
        );
        assert_eq!(report.matches("\"commandOutput\":").count(), 1, "{report}");
        assert!(
            report.contains("\"commandOutput\":\"Prop : Type\\nType : Type 1\\n\""),
            "{report}"
        );
        let current = ["Lib.Base", "Lib.Left", "Lib.Right"].map(|name| package.artifact(name));
        if artifacts.is_empty() {
            artifacts.extend(current);
        } else {
            assert_eq!(artifacts, current);
        }
    }
    // Command output belongs to build diagnostics, never the query path list.
    let query = Command::new(env!("CARGO_BIN_EXE_lake"))
        .current_dir(&package.0)
        .args(["query", "+Lib.Left:olean"])
        .env("LEAN_PATH", package.0.join("no-imports"))
        .env("FLN_IMPORT_REUSE_DIR", package.0.join(".records"))
        .output()
        .unwrap();
    assert!(query.status.success(), "{query:?}");
    let paths = String::from_utf8(query.stdout).unwrap();
    assert_eq!(paths.lines().count(), 1);
    assert!(paths.trim_end().ends_with("Lib/Left.olean"), "{paths}");

    // A failed check in a dependency must withhold even an earlier changed target.
    package.write("Lib/Other.lean", "prelude\ndef other (x : Prop) := x\n");
    package.write(path, format!("{source}#check unknownInDependency\n"));
    let refused = package.build(&["+Lib.Other:olean", "+Lib.Left:olean"], None);
    assert_eq!(refused.status.code(), Some(1), "{refused:?}");
    let diagnostic = String::from_utf8_lossy(&refused.stderr);
    assert!(
        diagnostic.contains("Lib.Base") && diagnostic.contains("unknownInDependency"),
        "{diagnostic}"
    );
    assert!(refused.stdout.is_empty());
    assert!(!package.output_dir().join("Lib/Other.olean").exists());
    assert_eq!(package.artifact("Lib.Base"), artifacts[0]);
    assert_eq!(package.artifact("Lib.Left"), artifacts[1]);
}

#[test]
fn passing_guards_hide_messages_and_a_changed_guard_blocks_publication() {
    let package = library();
    let path = "Lib/Base.lean";
    let targets = ["+Lib.Base:olean"];
    // The guard syntax is declared in Init.Notation. A bare prelude world
    // must never acquire this command just because Lake routes queries.
    let guard = "/-- info: Prop : Type -/\n#guard_msgs in #check Prop\n";
    package.write(path, format!("{BASE}{guard}"));
    failure(package.build(&targets, None));
    assert!(!package.output_dir().join("Lib/Base.olean").exists());
    let library = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .or_else(|| {
            std::env::var_os("HOME").map(|home| {
                PathBuf::from(home).join(format!(
                    ".elan/toolchains/leanprover--lean4---{}/lib/lean",
                    fln::OLEAN_PIN_TAG
                ))
            })
        });
    let Some(library) = library.filter(|path| path.join("Init/Notation.olean").is_file()) else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "missing pinned Init.Notation"
        );
        eprintln!("SKIP: pinned Init.Notation unavailable for guard execution");
        return;
    };
    let source = format!("prelude\nimport Init.Notation\ndef wrapped (p : Prop) := p\n{guard}");
    package.write(path, &source);
    let guarded = package.build(&targets, Some(&library));
    assert!(guarded.status.success(), "{guarded:?}");
    let report = String::from_utf8(guarded.stdout).unwrap();
    assert!(!report.contains("commandOutput"), "{report}");
    assert!(report.contains("disabled-source-commands"), "{report}");
    let artifact = package.artifact("Lib.Base");
    package.write(
        path,
        source.replace("info: Prop : Type", "info: Prop : Nat"),
    );
    let refused = package.build(&targets, Some(&library));
    // The ordinary Lean renderer does not claim authoritative mismatch
    // diagnostics for #check text. Preserve that typed capability stop.
    assert_eq!(refused.status.code(), Some(5), "{refused:?}");
    let detail = String::from_utf8_lossy(&refused.stderr);
    assert!(
        detail.contains("differs from the docstring") && detail.contains("info: Prop : Type"),
        "{detail}"
    );
    failure(refused);
    assert_eq!(package.artifact("Lib.Base"), artifact);
}

#[test]
fn query_spelling_in_trivia_keeps_verified_module_reuse() {
    let package = library();
    package.write(
        "Lib/Base.lean",
        format!("-- #eval bogus\n{BASE}/- #check bogus -/\n"),
    );
    success(package.build(&["+Lib.Base:olean"], None), 1, 1, 0, 0);
    success(package.build(&["+Lib.Base:olean"], None), 1, 0, 0, 1);
}

#[test]
fn sibling_targets_share_the_checked_dependency_and_keep_artifact_bytes() {
    let package = library();
    success(package.build(&["+Lib.Left:olean"], None), 2, 2, 0, 0);
    let base = package.artifact("Lib.Base");
    let left = package.artifact("Lib.Left");
    // Base and Left are re-admitted from this package's records; Right reuses the
    // Base its sibling target just obtained.
    success(
        package.build(&["+Lib.Left:olean", "+Lib.Right:olean"], None),
        3,
        1,
        1,
        2,
    );
    assert_eq!(package.artifact("Lib.Base"), base);
    assert_eq!(package.artifact("Lib.Left"), left);
    let right = package.artifact("Lib.Right");
    success(
        package.build(&["+Lib.Right:olean", "+Lib.Left:olean"], None),
        3,
        0,
        1,
        3,
    );
    assert_eq!(package.artifact("Lib.Right"), right);
    assert_eq!(package.artifact("Lib.Left"), left);
}

#[test]
fn requested_dependency_is_not_elaborated_again_and_duplicate_targets_are_deduplicated() {
    for targets in [
        ["+Lib.Base:olean", "+Lib.Left:olean", "+Lib.Base:olean"],
        ["+Lib.Left:olean", "+Lib.Base:olean", "+Lib.Left:olean"],
    ] {
        success(library().build(&targets, None), 2, 2, 1, 0);
    }
}

#[test]
fn a_new_invocation_rechecks_source_and_ignores_forged_previous_products() {
    let package = library();
    let targets = ["+Lib.Left:olean", "+Lib.Right:olean"];
    let recheck =
        |package: &Package| package.build_with(&["--import-posture", "recheck"], &targets, None);
    success(recheck(&package), 3, 3, 1, 0);
    let original = package.artifact("Lib.Base");
    package.write(
        ".lake/build/lib/lean/Lib/Base.olean",
        b"forged cache success",
    );
    success(recheck(&package), 3, 3, 1, 0);
    assert_eq!(package.artifact("Lib.Base"), original);
    package.write(
        "Lib/Base.lean",
        format!("{BASE}def Lib.extra (P : Prop) (h : P) : P := h\n"),
    );
    success(recheck(&package), 3, 3, 1, 0);
    assert_ne!(package.artifact("Lib.Base"), original);
}

/// The default posture's twin of the test above (bead `franken_lean-z8j.1.1`): a new
/// invocation re-admits each module from its record instead of elaborating it, still
/// never reads the previous output, and an edited source is elaborated again.
#[test]
fn a_new_invocation_re_admits_records_and_ignores_forged_previous_products() {
    let package = library();
    let targets = ["+Lib.Left:olean", "+Lib.Right:olean"];
    success(package.build(&targets, None), 3, 3, 1, 0);
    let original = package.artifact("Lib.Base");
    package.write(
        ".lake/build/lib/lean/Lib/Base.olean",
        b"forged cache success",
    );
    success(package.build(&targets, None), 3, 0, 1, 3);
    assert_eq!(package.artifact("Lib.Base"), original);
    package.write(
        "Lib/Base.lean",
        format!("{BASE}def Lib.extra (P : Prop) (h : P) : P := h\n"),
    );
    success(package.build(&targets, None), 3, 3, 1, 0);
    assert_ne!(package.artifact("Lib.Base"), original);
}

#[test]
fn a_late_target_failure_cannot_publish_any_cached_or_changed_artifact() {
    let package = library();
    let targets = ["+Lib.Left:olean", "+Lib.Right:olean"];
    success(package.build(&targets, None), 3, 3, 1, 0);
    let original: Vec<_> = ["Lib.Base", "Lib.Left", "Lib.Right"]
        .iter()
        .map(|name| (*name, package.artifact(name)))
        .collect();
    package.write(
        "Lib/Base.lean",
        format!("{BASE}def Lib.changed (P : Prop) (h : P) : P := h\n"),
    );
    package.write(
        "Lib/Right.lean",
        "prelude\nimport Lib.Base\ntheorem invalid (P : Prop) : P := by rfl\n",
    );
    failure(package.build(&targets, None));
    for (name, bytes) in original {
        assert_eq!(package.artifact(name), bytes);
    }
}

#[test]
fn a_previous_target_cannot_lend_an_unimported_source_declaration() {
    let package = library();
    package.write(
        "Lib/Steal.lean",
        "prelude\ndef stolen (P : Prop) (h : P) : P := Lib.identity P h\n",
    );
    failure(package.build(&["+Lib.Left:olean", "+Lib.Steal:olean"], None));
    assert!(!package.output_dir().exists());
}

#[test]
fn changing_external_roots_replaces_the_bound_import_world_without_name_leakage() {
    let producer = Package::new("Ext");
    for side in ["A", "B"] {
        producer.write(
            &format!("Ext/{side}.lean"),
            format!("prelude\ndef Ext.{side} (P : Prop) (h : P) : P := h\n"),
        );
    }
    success(
        producer.build(&["+Ext.A:olean", "+Ext.B:olean"], None),
        2,
        2,
        0,
        0,
    );
    let package = Package::new("Lib");
    for (module, import) in [("First", "A"), ("Second", "B"), ("Third", "A")] {
        package.write(
            &format!("Lib/{module}.lean"),
            format!("prelude\nimport Ext.{import}\ndef Lib.{module} (P : Prop) (h : P) : P := Ext.{import} P h\n"),
        );
    }
    let search = producer.output_dir();
    success(
        package.build(
            &["+Lib.First:olean", "+Lib.Second:olean", "+Lib.Third:olean"],
            Some(&search),
        ),
        3,
        3,
        0,
        0,
    );
    let before = package.artifact("Lib.Second");
    package.write(
        "Lib/Second.lean",
        "prelude\nimport Ext.B\ndef stolen (P : Prop) (h : P) : P := Ext.A P h\n",
    );
    failure(package.build(&["+Lib.First:olean", "+Lib.Second:olean"], Some(&search)));
    assert_eq!(package.artifact("Lib.Second"), before);
}

/// A module that cannot parse is refused before its implicit `Init` import is
/// resolved or admitted (bead `fln-parse-before-imports-j8p6`). With an empty
/// search path the refusal is the parse error; a parseable module still reaches
/// the import, so the preflight cannot be skipping the import step.
#[test]
fn an_unparseable_module_is_refused_before_its_imports_are_resolved() {
    let package = Package::new("Demo");
    package.write("Demo/Basic.lean", "this is not lean @@@ garbage\n");
    let garbage = package.build(&["+Demo.Basic:olean"], None);
    let stderr = String::from_utf8_lossy(&garbage.stderr).into_owned();
    failure(garbage);
    assert!(stderr.contains("parse refused source"), "{stderr}");
    assert!(!stderr.contains("is neither a source file"), "{stderr}");

    package.write("Demo/Basic.lean", "def answer : Nat := 6 * 7\n");
    let parseable = package.build(&["+Demo.Basic:olean"], None);
    let stderr = String::from_utf8_lossy(&parseable.stderr).into_owned();
    failure(parseable);
    assert!(
        stderr.contains("import `Init` is neither a source file"),
        "{stderr}"
    );
    assert!(!package.output_dir().exists());
}

#[test]
fn prelude_syntax_is_parsed_before_resolving_only_its_declared_imports() {
    let package = Package::new("Demo");
    let source = "module\nprelude\npublic import Init.Prelude\npublic meta import Init.Prelude\n\
                  public section\nsyntax:1024 (name := coeNotation) \"↑\" term:1024 : term\n\
                  syntax:1024 (name := coeFunNotation) \"⇑\" term:1024 : term\n";
    // Init.Coe introduces these names. Loading all of Init to preflight
    // this header would reject the second command as a parser collision.
    package.write("Demo/Base.lean", source);
    let result = package.build(&["+Demo.Base:olean"], None);
    let error = String::from_utf8(result.stderr.clone()).unwrap();
    failure(result);
    assert!(
        error.contains("import `Init.Prelude` is neither a source file"),
        "{error}"
    );

    // A malformed declaration must still fail at the original byte,
    // before attempting to resolve the missing Prelude.
    let invalid = format!("{source}def ok (p : Prop) := p\nthis is not lean )))(\n");
    package.write("Demo/Base.lean", &invalid);
    let result = package.build(&["+Demo.Base:olean"], None);
    let error = String::from_utf8(result.stderr.clone()).unwrap();
    failure(result);
    let at = invalid.find("this is not lean").unwrap();
    assert!(
        error.contains(&format!("byte {at}:")) && error.contains("parse refused source"),
        "{error}"
    );
    assert!(!package.output_dir().exists());
}

#[test]
fn lake_build_jobs_produces_byte_identical_olean_artifacts() {
    let mut artifacts_by_jobs = Vec::new();
    for jobs in ["1", "4", "8"] {
        let package = Package::new("ParLib");
        package.write(
            "ParLib/Base.lean",
            "prelude\n\
             inductive Nat where | zero | succ (n : Nat)\n\
             def a : Nat := Nat.zero\n\
             def b : Nat := Nat.succ a\n\
             def c (x : Nat) : Nat := Nat.succ x\n\
             def d : Nat := c b\n",
        );
        package.write(
            "ParLib/Main.lean",
            "prelude\nimport ParLib.Base\n\
             def e : Nat := c d\n\
             def f : Nat := c e\n",
        );
        success(
            package.build_with(&["--jobs", jobs], &["+ParLib.Main:olean"], None),
            2,
            2,
            0,
            0,
        );
        artifacts_by_jobs.push((
            jobs,
            package.artifact("ParLib.Base"),
            package.artifact("ParLib.Main"),
        ));
    }
    let (_, base_1, main_1) = &artifacts_by_jobs[0];
    for (jobs, base_n, main_n) in &artifacts_by_jobs[1..] {
        assert_eq!(base_n, base_1, "ParLib.Base differed at --jobs {jobs}");
        assert_eq!(main_n, main_1, "ParLib.Main differed at --jobs {jobs}");
    }
}
