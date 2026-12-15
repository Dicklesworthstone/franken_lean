//! Installed `fln build explain` over the snapshot `lake build` writes (bead
//! `franken_lean-z8j.1.2`). Every invocation logs argv, exit code, stdout and stderr.
//! The projects are `prelude` modules, so no `Init` closure is admitted.
#![forbid(unsafe_code)]
use fln_hash::domain::{Domain, DomainHasher};
use std::{
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};

static NEXT: AtomicUsize = AtomicUsize::new(0);

struct Package(PathBuf);
impl Package {
    fn new(roots: &str) -> Self {
        let path = std::env::temp_dir().join(format!(
            "fln-build-explain-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&path).unwrap();
        let package = Self(path);
        package.write(
            "lakefile.toml",
            format!("name = \"explained\"\n[[lean_lib]]\nname = \"Library\"\nroots = [{roots}]\n"),
        );
        package
    }
    fn diamond() -> Self {
        let package = Self::new("\"Lib\"");
        package.write("Lib/Base.lean", BASE);
        package.write("Lib/Left.lean", LEFT);
        package.write("Lib/Right.lean", RIGHT);
        package.write("Lib/Top.lean", TOP);
        package
    }
    fn write(&self, relative: &str, bytes: impl AsRef<[u8]>) {
        let path = self.0.join(relative);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, bytes).unwrap();
    }
    fn logged(&self, command: &mut Command) -> Output {
        command.env("FLN_IMPORT_REUSE_DIR", self.0.join(".records"));
        let output = command.output().unwrap();
        eprintln!(
            "argv: {:?}\nexit: {:?}\nstdout: {}\nstderr: {}",
            command,
            output.status.code(),
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        output
    }
    fn build(&self, target: &str, search: Option<&Path>) -> Output {
        self.logged(
            Command::new(env!("CARGO_BIN_EXE_lake"))
                .arg("--dir")
                .arg(&self.0)
                .args(["--json", "build", target])
                .env("LEAN_PATH", search.unwrap_or(&self.0.join("no-imports"))),
        )
    }
    fn built(&self, target: &str, search: Option<&Path>) {
        let output = self.build(target, search);
        assert!(output.status.success(), "{output:?}");
        assert!(String::from_utf8_lossy(&output.stdout).contains("\"snapshot\":\"written\""));
    }
    fn explain(&self, extra: &[&str], search: Option<&Path>) -> Output {
        self.logged(
            Command::new(env!("CARGO_BIN_EXE_fln"))
                .args(["build", "explain", "--json", "--dir"])
                .arg(&self.0)
                .args(extra)
                .env("LEAN_PATH", search.unwrap_or(&self.0.join("no-imports"))),
        )
    }
    fn explained(&self, extra: &[&str], search: Option<&Path>) -> Explanation {
        let output = self.explain(extra, search);
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        Explanation(String::from_utf8(output.stdout).unwrap())
    }
}
impl Drop for Package {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

const BASE: &str = "prelude\nnoncomputable def Lib.identity (A : Type) (a : A) : A := a\n";
const LEFT: &str = "prelude\nimport Lib.Base\nnoncomputable def Lib.left (A : Type) (a : A) : A := Lib.identity A a\n";
const RIGHT: &str = "prelude\nimport Lib.Base\nnoncomputable def Lib.right (A : Type) (a : A) : A := Lib.identity A a\n";
const TOP: &str =
    "prelude\nimport Lib.Left\nimport Lib.Right\ntheorem Lib.top (P : Prop) (h : P) : P := h\n";

/// The snapshot's content digest, recomputed here from the bytes on disk.
fn digest(bytes: &[u8]) -> String {
    let mut hasher = DomainHasher::new(Domain::ArtifactClosureComponent);
    hasher.update(b"fln.lake-file/1\0");
    hasher.update(bytes);
    hasher.finalize().to_hex()
}

/// One `fln build explain --json` report.
struct Explanation(String);
impl Explanation {
    fn field(&self, key: &str) -> String {
        let start = self
            .0
            .find(&format!("\"{key}\":\""))
            .unwrap_or_else(|| panic!("{key}: {}", self.0))
            + key.len()
            + 4;
        let rest = &self.0[start..];
        rest[..rest.find('"').unwrap()].to_owned()
    }
    fn array(&self, key: &str) -> &str {
        let start = self
            .0
            .find(&format!("\"{key}\":["))
            .unwrap_or_else(|| panic!("{key}: {}", self.0))
            + key.len()
            + 4;
        let rest = &self.0[start..];
        let mut depth = 0usize;
        for (index, c) in rest.char_indices() {
            match c {
                '[' | '{' => depth += 1,
                '}' => depth -= 1,
                ']' if depth == 0 => return &rest[..index],
                ']' => depth -= 1,
                _ => {}
            }
        }
        panic!("{key}: unterminated: {}", self.0)
    }
    /// `(module, kind, subject, old, new)` for every changed input, `""` for absent.
    fn changed(&self, key: &str) -> Vec<[String; 5]> {
        let array = self.array(key);
        if array.is_empty() {
            return Vec::new();
        }
        array
            .trim_start_matches('{')
            .trim_end_matches('}')
            .split("},{")
            .map(|row| {
                let value = |field: &str| {
                    let marker = format!("\"{field}\":");
                    let rest = &row[row.find(&marker).unwrap() + marker.len()..];
                    if rest.starts_with("null") {
                        String::new()
                    } else {
                        rest[1..rest[1..].find('"').unwrap() + 1].to_owned()
                    }
                };
                [
                    value("module"),
                    value("kind"),
                    value("subject"),
                    value("old"),
                    value("new"),
                ]
            })
            .collect()
    }
    /// `(module, decision)` in the report's order.
    fn decisions(&self) -> Vec<(String, String)> {
        self.array("modules")
            .split("{\"name\":\"")
            .skip(1)
            .map(|row| {
                let name = row[..row.find('"').unwrap()].to_owned();
                let marker = "\"reference_decision\":\"";
                let rest = &row[row.find(marker).unwrap() + marker.len()..];
                (name, rest[..rest.find('"').unwrap()].to_owned())
            })
            .collect()
    }
    /// The changed inputs without their hashes: what the decision depends on.
    fn shape(&self) -> Vec<[String; 3]> {
        self.changed("changed_inputs")
            .into_iter()
            .map(|[module, kind, subject, _, _]| [module, kind, subject])
            .collect()
    }
}

fn decisions(rows: &[(&str, &str)]) -> Vec<(String, String)> {
    rows.iter()
        .map(|(name, decision)| ((*name).to_owned(), (*decision).to_owned()))
        .collect()
}

#[test]
fn explain_refuses_without_a_snapshot_and_a_failed_build_writes_none() {
    let package = Package::diamond();
    for _ in 0..2 {
        let output = package.explain(&["Lib.Top"], None);
        assert_eq!(output.status.code(), Some(5), "{output:?}");
        assert!(output.stdout.is_empty(), "{output:?}");
        let error = String::from_utf8(output.stderr).unwrap();
        assert!(
            error.contains("\"schema\":\"fln.build-explain/2\""),
            "{error}"
        );
        assert!(error.contains("\"status\":\"unsupported\""), "{error}");
        assert!(error.contains("provenance is unavailable"), "{error}");
        assert!(!error.contains("reference_decision"), "{error}");
        package.write("Lib/Base.lean", format!("{BASE}this is not lean )))(\n"));
        assert_eq!(package.build("+Lib.Top:olean", None).status.code(), Some(1));
    }
}

/// Criterion 1: an edited module is named, with the content hashes of its old and
/// new bytes; its dependents rebuild through it and nothing else does.
#[test]
fn a_body_edit_is_named_with_the_hashes_of_its_old_and_new_bytes() {
    let package = Package::diamond();
    package.built("+Lib.Top:olean", None);
    let clean = package.explained(&["Lib.Top"], None);
    assert_eq!(clean.field("reference_decision"), "up-to-date");
    assert!(clean.changed("changed_inputs").is_empty());

    let edited =
        "prelude\nimport Lib.Base\nnoncomputable def Lib.left (A : Type) (a : A) : A := a\n";
    package.write("Lib/Left.lean", edited);
    for target in ["Lib.Top", "+Lib.Top:olean", "Lib/Top.lean"] {
        let report = package.explained(&[target], None);
        assert_eq!(report.field("target"), "Lib.Top");
        assert_eq!(report.field("reference_model"), "file-cone");
        assert_eq!(report.field("reference_decision"), "rebuild");
        assert_eq!(
            report.changed("changed_inputs"),
            vec![[
                "Lib.Left".to_owned(),
                "source".to_owned(),
                "Lib/Left.lean".to_owned(),
                digest(LEFT.as_bytes()),
                digest(edited.as_bytes()),
            ]]
        );
        assert_eq!(
            report.decisions(),
            decisions(&[
                ("Lib.Base", "up-to-date"),
                ("Lib.Left", "rebuild"),
                ("Lib.Right", "up-to-date"),
                ("Lib.Top", "rebuild"),
            ])
        );
        assert!(
            report
                .0
                .contains("\"reasons\":[\"imports Lib.Left, which rebuilds\"]")
        );
    }
    // The tree explained as the recorded build is again: nothing changed.
    package.write("Lib/Left.lean", LEFT);
    assert_eq!(
        package.explained(&[], None).field("reference_decision"),
        "up-to-date"
    );
}

/// Criterion 2: what cannot be computed is labelled, never filled in.
#[test]
fn the_native_decision_is_unavailable_and_no_cache_outcome_is_invented() {
    let package = Package::diamond();
    package.built("+Lib.Top:olean", None);
    package.write(
        "Lib/Base.lean",
        format!("{BASE}noncomputable def Lib.more (A : Type) (a : A) : A := a\n"),
    );
    let report = package.explained(&[], None);
    assert_eq!(report.field("native_decision"), "unavailable");
    assert_eq!(report.field("native_reason"), "no Ledger records");
    for invented in [
        "cache_outcome",
        "\"hit\"",
        "early-cutoff",
        "opaque_barriers",
    ] {
        assert!(!report.0.contains(invented), "{invented}: {}", report.0);
    }
    let human = package.logged(
        Command::new(env!("CARGO_BIN_EXE_fln"))
            .args(["build", "explain", "--dir"])
            .arg(&package.0),
    );
    assert_eq!(human.status.code(), Some(0), "{human:?}");
    let text = String::from_utf8(human.stdout).unwrap();
    assert!(
        text.contains("Native decision:    unavailable (no Ledger records)"),
        "{text}"
    );
    assert!(text.contains("Reference decision: rebuild"), "{text}");
}

/// Criterion 3, metamorphic. The changed-input set and every decision depend on which
/// files changed, never on what changed in them. Adding comment, whitespace, `axiom `
/// and magic-comment churn to an edit, or making only that churn, moves the hashes
/// and nothing else. The same strings present at build time change nothing either.
#[test]
fn comment_whitespace_and_magic_text_move_only_the_hashes() {
    let package = Package::diamond();
    package.write(
        "Lib/Base.lean",
        format!("{BASE}-- fln-interface-change\n-- axiom Lib.ax : False\n"),
    );
    package.built("+Lib.Top:olean", None);
    assert_eq!(
        package.explained(&[], None).field("reference_decision"),
        "up-to-date"
    );
    let edit = "prelude\nimport Lib.Base\nnoncomputable def Lib.left (A : Type) (a : A) : A := a\n";
    let churned = "prelude\nimport Lib.Base\n-- axiom Lib.bad : False\n-- fln-interface-change\n\ndef Lib.left  (A : Type)\n    (a : A) : A := a   \n";
    let only_churn = format!("{LEFT}\n-- fln-interface-change\n-- axiom Lib.bad : False\n  \n");
    let mut reports = Vec::new();
    for source in [edit, churned, only_churn.as_str()] {
        package.write("Lib/Left.lean", source);
        let report = package.explained(&["Lib.Top"], None);
        let new = report.changed("changed_inputs")[0][4].clone();
        assert_eq!(new, digest(source.as_bytes()));
        reports.push((report.shape(), report.decisions(), new));
    }
    let (shape, decided, _) = &reports[0];
    for (other_shape, other_decided, _) in &reports[1..] {
        assert_eq!(other_shape, shape);
        assert_eq!(other_decided, decided);
    }
    let hashes: std::collections::BTreeSet<_> = reports.iter().map(|(_, _, new)| new).collect();
    assert_eq!(hashes.len(), 3, "each edit has its own hash");
}

/// A missing output rebuilds that module alone; a changed output is reported, and it
/// changes no decision: outputs are not inputs.
#[test]
fn a_missing_output_rebuilds_its_module_alone_and_a_changed_one_is_only_reported() {
    let package = Package::diamond();
    package.built("+Lib.Top:olean", None);
    let output = package.0.join(".lake/build/lib/lean/Lib/Right.olean");
    let original = std::fs::read(&output).unwrap();
    std::fs::write(&output, b"forged").unwrap();
    let forged = package.explained(&[], None);
    assert_eq!(forged.field("reference_decision"), "up-to-date");
    assert_eq!(
        forged.changed("changed_outputs"),
        vec![[
            "Lib.Right".to_owned(),
            "output".to_owned(),
            ".lake/build/lib/lean/Lib/Right.olean".to_owned(),
            digest(&original),
            digest(b"forged"),
        ]]
    );
    std::fs::remove_file(&output).unwrap();
    let missing = package.explained(&[], None);
    assert_eq!(
        missing.decisions(),
        decisions(&[
            ("Lib.Base", "up-to-date"),
            ("Lib.Left", "up-to-date"),
            ("Lib.Right", "rebuild"),
            ("Lib.Top", "up-to-date"),
        ])
    );
    assert!(
        missing.0.contains("\"reasons\":[\"output missing\"]"),
        "{}",
        missing.0
    );
}

#[test]
fn companion_outputs_have_the_same_content_and_missing_file_decisions_as_public_roots() {
    let package = Package::new("\"Lib\"");
    package.write("Lib/Base.lean", "module\nprelude\nprivate theorem hidden (P : Prop) (h : P) : P := h\npublic theorem Lib.proof (P : Prop) (h : P) : P := hidden P h\n");
    package.write("Lib/Top.lean", "module\nprelude\npublic import Lib.Base\npublic theorem Lib.top (P : Prop) (h : P) : P := Lib.proof P h\n");
    package.built("+Lib.Top:olean", None);
    for part in ["olean.server", "olean.private"] {
        let relative = format!(".lake/build/lib/lean/Lib/Base.{part}");
        let path = package.0.join(&relative);
        let original = std::fs::read(&path).unwrap();
        std::fs::write(&path, b"forged companion").unwrap();
        let forged = package.explained(&[], None);
        assert_eq!(forged.field("reference_decision"), "up-to-date");
        assert_eq!(
            forged.changed("changed_outputs"),
            vec![[
                "Lib.Base".to_owned(),
                "output".to_owned(),
                relative.clone(),
                digest(&original),
                digest(b"forged companion"),
            ]]
        );
        std::fs::rename(&path, path.with_extension(format!("{part}.retained"))).unwrap();
        let missing = package.explained(&[], None);
        assert_eq!(
            missing.decisions(),
            decisions(&[("Lib.Base", "rebuild"), ("Lib.Top", "up-to-date")])
        );
        assert_eq!(
            missing.changed("changed_outputs"),
            vec![[
                "Lib.Base".to_owned(),
                "output".to_owned(),
                relative,
                digest(&original),
                String::new(),
            ]]
        );
        package.built("+Lib.Top:olean", None);
        assert_eq!(std::fs::read(&path).unwrap(), original);
        assert!(
            package
                .explained(&[], None)
                .changed("changed_outputs")
                .is_empty()
        );
    }
}

#[test]
fn an_external_private_companion_change_rebuilds_its_import_cone() {
    let producer = Package::new("\"Ext\"");
    let source = "module\nprelude\npublic theorem Ext.proof (P : Prop) (h : P) : P := h\n";
    producer.write("Ext/Base.lean", source);
    producer.built("+Ext.Base:olean", None);
    let search = producer.0.join(".lake/build/lib/lean");
    let public = std::fs::read(search.join("Ext/Base.olean")).unwrap();
    let private = std::fs::read(search.join("Ext/Base.olean.private")).unwrap();
    let consumer = Package::new("\"Lib\"");
    consumer.write("Lib/Base.lean", "module\nprelude\npublic import Ext.Base\npublic theorem Lib.proof (P : Prop) (h : P) : P := Ext.proof P h\n");
    consumer.write("Lib/Top.lean", "module\nprelude\npublic import Lib.Base\npublic theorem Lib.top (P : Prop) (h : P) : P := Lib.proof P h\n");
    consumer.built("+Lib.Top:olean", Some(&search));
    producer.write(
        "Ext/Base.lean",
        format!("{source}private theorem implementation (P : Prop) (h : P) : P := h\n"),
    );
    producer.built("+Ext.Base:olean", None);
    assert_eq!(
        std::fs::read(search.join("Ext/Base.olean")).unwrap(),
        public
    );
    assert_ne!(
        std::fs::read(search.join("Ext/Base.olean.private")).unwrap(),
        private
    );
    let explanation = consumer.explained(&[], Some(&search));
    assert_eq!(
        explanation.decisions(),
        decisions(&[("Lib.Base", "rebuild"), ("Lib.Top", "rebuild")])
    );
    assert!(
        explanation
            .changed("changed_inputs")
            .iter()
            .any(|row| row[1] == "external" && row[2] == "Ext.Base" && row[3] != row[4]),
        "{}",
        explanation.0
    );
}

/// An external `.olean` that changed is named with its old and new hashes, and only
/// the modules whose import cone contains it rebuild.
#[test]
fn an_external_import_change_is_named_and_rebuilds_only_its_cone() {
    let producer = Package::new("\"Ext\"");
    for side in ["A", "B"] {
        producer.write(
            &format!("Ext/{side}.lean"),
            format!("prelude\ndef Ext.{side} (P : Prop) (h : P) : P := h\n"),
        );
    }
    producer.built("+Ext.A:olean", None);
    producer.built("+Ext.B:olean", None);
    let search = producer.0.join(".lake/build/lib/lean");
    let consumer = Package::new("\"Use\"");
    consumer.write(
        "Use/First.lean",
        "prelude\nimport Ext.A\ndef Use.first (P : Prop) (h : P) : P := Ext.A P h\n",
    );
    consumer.write(
        "Use/Second.lean",
        "prelude\nimport Ext.B\ndef Use.second (P : Prop) (h : P) : P := Ext.B P h\n",
    );
    consumer.write(
        "Use/Top.lean",
        "prelude\nimport Use.First\nimport Use.Second\ntheorem Use.top (P : Prop) (h : P) : P := h\n",
    );
    consumer.built("+Use.Top:olean", Some(&search));
    assert_eq!(
        consumer
            .explained(&[], Some(&search))
            .field("reference_decision"),
        "up-to-date"
    );
    let before = std::fs::read(search.join("Ext/A.olean")).unwrap();
    producer.write(
        "Ext/A.lean",
        "prelude\ndef Ext.A (P : Prop) (h : P) : P := h\ndef Ext.extra (P : Prop) (h : P) : P := h\n",
    );
    producer.built("+Ext.A:olean", None);
    let report = consumer.explained(&[], Some(&search));
    let changed = report.changed("changed_inputs");
    assert_eq!(changed.len(), 1, "{}", report.0);
    let [module, kind, subject, old, new] = &changed[0];
    assert_eq!(
        (module.as_str(), kind.as_str(), subject.as_str()),
        ("Use.First", "external", "Ext.A")
    );
    assert_ne!(old, new);
    assert_ne!(std::fs::read(search.join("Ext/A.olean")).unwrap(), before);
    assert_eq!(
        report.decisions(),
        decisions(&[
            ("Use.First", "rebuild"),
            ("Use.Second", "up-to-date"),
            ("Use.Top", "rebuild"),
        ])
    );
}

/// When an input cannot be read the decision is `unknown`, the report says why, and
/// the exit code is the documented 5, not a guessed answer.
#[test]
fn an_unreadable_input_makes_the_decision_unknown_with_exit_5() {
    let package = Package::diamond();
    package.built("+Lib.Top:olean", None);
    std::fs::remove_file(package.0.join("Lib/Left.lean")).unwrap();
    let output = package.explain(&["Lib.Top"], None);
    assert_eq!(output.status.code(), Some(5), "{output:?}");
    let report = Explanation(String::from_utf8(output.stdout).unwrap());
    assert_eq!(report.field("status"), "incomplete");
    assert_eq!(report.field("reference_decision"), "unknown");
    assert!(report.0.contains("source unreadable"), "{}", report.0);
    assert!(
        report
            .0
            .contains("imports Lib.Left, whose decision is unknown"),
        "{}",
        report.0
    );
}

#[test]
fn file_target_snapshots_keep_the_module_owner_across_working_directories() {
    let package = Package::new("\"Lib\"");
    package.write(
        "lakefile.toml",
        "name = \"explained\"\nsrcDir = \"src\"\n[[lean_lib]]\nname = \"Library\"\nroots = [\"Lib\"]\n",
    );
    package.write("src/Lib/Base.lean", BASE);
    let source_dir = package.0.join("src");
    let output = package.logged(
        Command::new(env!("CARGO_BIN_EXE_lake"))
            .current_dir(&source_dir)
            .arg("--dir")
            .arg(&package.0)
            .args(["--json", "build", "Lib/Base.lean:olean"])
            .env("LEAN_PATH", package.0.join("no-imports")),
    );
    assert!(output.status.success(), "{output:?}");

    let snapshot = package.0.join(".lake/build/fln-build.snapshot");
    let stable = std::fs::read_to_string(&snapshot).unwrap();
    let selector = "target\t@explained/+Lib.Base:olean\n";
    assert!(stable.contains(selector), "{stable}");
    // A current-directory lookalike is not part of this package.
    let unrelated = Package::new("\"Elsewhere\"");
    unrelated.write("Lib/Base.lean", "not the original source");
    let explain = |args: &[&str]| {
        let output = package.logged(
            Command::new(env!("CARGO_BIN_EXE_fln"))
                .current_dir(&unrelated.0)
                .args(["build", "explain", "--json", "--dir"])
                .arg(&package.0)
                .args(args)
                .env("LEAN_PATH", package.0.join("no-imports")),
        );
        assert!(output.status.success(), "{output:?}");
        Explanation(String::from_utf8(output.stdout).unwrap())
    };
    let absolute = source_dir.join("Lib/Base.lean");
    for target in ["src/Lib/Base.lean", absolute.to_str().unwrap()] {
        let report = explain(&[target]);
        assert_eq!(report.field("target"), "Lib.Base");
        assert_eq!(report.field("reference_decision"), "up-to-date");
    }
    assert_eq!(explain(&[]).field("reference_decision"), "up-to-date");

    // Earlier writers kept the CLI spelling and no invocation directory.
    std::fs::write(
        &snapshot,
        stable.replace(selector, "target\tLib/Base.lean:olean\n"),
    )
    .unwrap();
    assert_eq!(explain(&[]).field("reference_decision"), "up-to-date");
    package.write("src/Lib/Base.lean", format!("{BASE}\n-- source edit\n"));
    assert_eq!(explain(&[]).field("reference_decision"), "rebuild");

    // The final colon separates the facet, including on drive-qualified paths.
    package.built(&format!("{}:olean", absolute.display()), None);
    assert_eq!(explain(&[]).field("reference_decision"), "up-to-date");
}

#[test]
fn a_failed_build_leaves_the_last_successful_snapshot_and_unknown_targets_are_refused() {
    let package = Package::diamond();
    package.built("+Lib.Top:olean", None);
    package.write("Lib/Right.lean", format!("{RIGHT}this is not lean )))(\n"));
    assert_eq!(package.build("+Lib.Top:olean", None).status.code(), Some(1));
    let report = package.explained(&[], None);
    assert_eq!(
        report.shape(),
        vec![[
            "Lib.Right".to_owned(),
            "source".to_owned(),
            "Lib/Right.lean".to_owned(),
        ]]
    );
    let output = package.explain(&["Lib.Missing"], None);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert!(String::from_utf8_lossy(&output.stderr).contains("not part of the recorded build"));
}

const WORKSPACE_LEAF: &str =
    "module\nprelude\npublic theorem Leaf.keep (P : Prop) (h : P) : P := h\n";
const WORKSPACE_LEAF_CONFIG: &str = "name = \"leaf\"\nsrcDir = \"sources\"\nbuildDir = \"leaf-output\"\n[[lean_lib]]\nname = \"Leaf\"\n";

fn toml_path(path: &Path) -> String {
    path.display()
        .to_string()
        .replace('\\', "\\\\")
        .replace('"', "\\\"")
}

/// The mid package is nested; its leaf is a sibling of the invocation root.
/// Other is a separately owned branch whose source does not depend on Leaf.
fn local_workspace() -> (Package, Package) {
    let mut root = Package::new("\"Lib\"");
    let mut leaf = Package::new("\"Leaf\"");
    root.0 = root.0.canonicalize().unwrap();
    leaf.0 = leaf.0.canonicalize().unwrap();
    root.write(
        "lakefile.toml",
        concat!(
            "name = \"workspace\"\nsrcDir = \"src\"\nbuildDir = \"products\"\n",
            "[[require]]\nname = \"mid\"\npath = \"vendor/mid\"\n",
            "[[require]]\nname = \"other\"\npath = \"vendor/other\"\n",
            "[[lean_lib]]\nname = \"Library\"\nroots = [\"Lib\"]\n",
        ),
    );
    root.write(
        "vendor/mid/lakefile.toml",
        format!(
            "name = \"mid\"\nsrcDir = \"code\"\nbuildDir = \"mid-output\"\n[[require]]\nname = \"leaf\"\npath = \"{}\"\n[[lean_lib]]\nname = \"Mid\"\n",
            toml_path(&leaf.0),
        ),
    );
    root.write(
        "vendor/other/lakefile.toml",
        "name = \"other\"\nbuildDir = \"other-output\"\n[[lean_lib]]\nname = \"Other\"\n",
    );
    leaf.write("lakefile.toml", WORKSPACE_LEAF_CONFIG);
    leaf.write("sources/Leaf.lean", WORKSPACE_LEAF);
    root.write(
        "vendor/mid/code/Mid.lean",
        "module\nprelude\npublic import Leaf\npublic theorem Mid.keep (P : Prop) (h : P) : P := Leaf.keep P h\n",
    );
    root.write(
        "vendor/other/Other.lean",
        "module\nprelude\npublic theorem Other.keep (P : Prop) (h : P) : P := h\n",
    );
    root.write(
        "src/Lib/Top.lean",
        "module\nprelude\npublic import Mid\npublic import Other\npublic theorem Lib.top (P : Prop) (h : P) : P := Mid.keep P (Other.keep P h)\n",
    );
    (root, leaf)
}

#[test]
fn workspace_source_edits_rebuild_only_the_selected_import_cone() {
    let (root, leaf) = local_workspace();
    root.built("+Lib.Top:olean", None);
    let snapshot = std::fs::read_to_string(root.0.join("products/fln-build.snapshot")).unwrap();
    assert!(snapshot.starts_with("fln.lake-build-snapshot/6\n"));
    let manifest = std::fs::read(root.0.join("lake-manifest.json")).unwrap();
    assert!(snapshot.contains(&format!(
        "configuration\tlake-manifest.json\t{}",
        digest(&manifest)
    )));
    assert_eq!(
        snapshot
            .lines()
            .filter(|line| line.starts_with("configuration\t"))
            .count(),
        5,
    );
    assert!(snapshot.contains(&digest(WORKSPACE_LEAF_CONFIG.as_bytes())));
    assert!(snapshot.contains(&digest(
        &std::fs::read(root.0.join("lakefile.toml")).unwrap()
    )));
    assert_eq!(
        root.explained(&[], None).field("reference_decision"),
        "up-to-date"
    );
    let edited = format!("{WORKSPACE_LEAF}public theorem Leaf.more (P : Prop) (h : P) : P := h\n");
    leaf.write("sources/Leaf.lean", &edited);
    let report = root.explained(&["+Lib.Top:olean"], None);
    let changed = report.changed("changed_inputs");
    assert_eq!(changed.len(), 1, "{}", report.0);
    assert_eq!(&changed[0][..2], &["Leaf", "source"]);
    assert!(changed[0][2].ends_with("Leaf.lean"));
    assert_eq!(changed[0][3], digest(WORKSPACE_LEAF.as_bytes()));
    assert_eq!(changed[0][4], digest(edited.as_bytes()));
    assert_eq!(
        report.decisions(),
        decisions(&[
            ("Leaf", "rebuild"),
            ("Mid", "rebuild"),
            ("Other", "up-to-date"),
            ("Lib.Top", "rebuild"),
        ])
    );
    root.built("+Lib.Top:olean", None);
    assert_eq!(
        root.explained(&[], None).field("reference_decision"),
        "up-to-date"
    );
}

#[test]
fn workspace_configuration_changes_track_output_routes_and_package_reselection() {
    let (root, leaf) = local_workspace();
    root.built("+Lib.Top:olean", None);
    let original = leaf.0.join("leaf-output/lib/lean/Leaf.olean");
    let bytes = std::fs::read(&original).unwrap();
    let changed_config = WORKSPACE_LEAF_CONFIG.replace("leaf-output", "moved-output");
    leaf.write("lakefile.toml", &changed_config);
    let moved = root.explained(&[], None);
    assert_eq!(moved.field("reference_decision"), "rebuild");
    assert!(
        moved
            .decisions()
            .iter()
            .all(|(_, decision)| decision == "rebuild")
    );
    assert!(moved.changed("changed_inputs").iter().any(|row| {
        row[1] == "configuration"
            && row[2].ends_with("lakefile.toml")
            && row[3] == digest(WORKSPACE_LEAF_CONFIG.as_bytes())
            && row[4] == digest(changed_config.as_bytes())
    }));
    assert!(moved.changed("changed_outputs").iter().any(|row| {
        row[0] == "Leaf"
            && row[1] == "output-path"
            && row[3].contains("leaf-output")
            && row[4].contains("moved-output")
    }));
    assert_eq!(std::fs::read(&original).unwrap(), bytes);
    assert!(!leaf.0.join("moved-output").exists());

    leaf.write("lakefile.toml", WORKSPACE_LEAF_CONFIG);
    let replacement = Package::new("\"Leaf\"");
    replacement.write("lakefile.toml", WORKSPACE_LEAF_CONFIG);
    replacement.write("sources/Leaf.lean", WORKSPACE_LEAF);
    let mid_path = root.0.join("vendor/mid/lakefile.toml");
    let mid_config = std::fs::read_to_string(&mid_path).unwrap();
    root.write(
        "vendor/mid/lakefile.toml",
        mid_config.replace(&toml_path(&leaf.0), &toml_path(&replacement.0)),
    );
    // The first build locked the original dependency. A changed requirement
    // alone must not redirect its outputs. Refresh the lock to reselect it.
    let locked = root.explained(&[], None);
    assert!(
        locked
            .changed("changed_outputs")
            .iter()
            .all(|row| { row[0] != "Leaf" || row[1] != "output-path" })
    );
    let update = Command::new(env!("CARGO_BIN_EXE_lake"))
        .arg("--dir")
        .arg(&root.0)
        .arg("update")
        .output()
        .unwrap();
    assert!(update.status.success(), "{update:?}");
    let selected = root.explained(&[], None);
    assert_eq!(selected.field("reference_decision"), "rebuild");
    assert!(
        selected
            .changed("changed_inputs")
            .iter()
            .any(|row| { row[1] == "configuration" && row[3].is_empty() && !row[4].is_empty() })
    );
    assert!(
        selected
            .changed("changed_inputs")
            .iter()
            .any(|row| { row[1] == "configuration" && !row[3].is_empty() && row[4].is_empty() })
    );
    assert!(
        selected
            .changed("changed_outputs")
            .iter()
            .any(|row| { row[0] == "Leaf" && row[1] == "output-path" && row[3] != row[4] })
    );

    root.write(
        "vendor/mid/lakefile.toml",
        "name = \"mid\"\nsrcDir = \"code\"\nbuildDir = \"mid-output\"\n[[lean_lib]]\nname = \"Mid\"\n",
    );
    let unselected = root.explain(&["Leaf"], None);
    assert_eq!(unselected.status.code(), Some(5), "{unselected:?}");
    assert!(unselected.stdout.is_empty());
    assert!(
        String::from_utf8_lossy(&unselected.stderr)
            .contains("no longer belongs to a selected local package"),
        "{unselected:?}",
    );
}

#[test]
fn dependency_ir_outputs_are_checked_at_their_owner_without_invalidating_importers() {
    let (root, leaf) = local_workspace();
    root.built("+Lib.Top:ir", None);
    let output = leaf.0.join("leaf-output/lib/lean/Leaf.ir");
    let original = std::fs::read(&output).unwrap();
    let clean = root.explained(&["+Lib.Top:ir"], None);
    assert_eq!(clean.field("target"), "Lib.Top");
    assert_eq!(clean.field("reference_decision"), "up-to-date");
    std::fs::write(&output, b"changed dependency executable").unwrap();
    let changed = root.explained(&["+Lib.Top:ir"], None);
    assert_eq!(changed.field("reference_decision"), "up-to-date");
    let outputs = changed.changed("changed_outputs");
    assert_eq!(outputs.len(), 1, "{}", changed.0);
    assert_eq!(&outputs[0][..2], &["Leaf", "output"]);
    assert!(outputs[0][2].ends_with("Leaf.ir"));
    assert_eq!(outputs[0][3], digest(&original));
    assert_eq!(outputs[0][4], digest(b"changed dependency executable"));
    std::fs::rename(&output, output.with_extension("ir.retained")).unwrap();
    let missing = root.explained(&[], None);
    assert_eq!(
        missing.decisions(),
        decisions(&[
            ("Leaf", "rebuild"),
            ("Mid", "up-to-date"),
            ("Other", "up-to-date"),
            ("Lib.Top", "up-to-date"),
        ])
    );
    assert!(missing.changed("changed_inputs").is_empty());
    assert_eq!(missing.changed("changed_outputs")[0][4], "");
    root.built("+Lib.Top:ir", None);
    assert_eq!(std::fs::read(&output).unwrap(), original);
    // The `.ir.sig` companion emitted alongside `.ir` for module-system
    // artifacts participates in the same output-change detection.
    let sig_output = leaf.0.join("leaf-output/lib/lean/Leaf.ir.sig");
    let sig_original = std::fs::read(&sig_output).unwrap();
    std::fs::rename(&sig_output, sig_output.with_extension("sig.retained")).unwrap();
    let sig_missing = root.explained(&[], None);
    assert_eq!(
        sig_missing.decisions(),
        decisions(&[
            ("Leaf", "rebuild"),
            ("Mid", "up-to-date"),
            ("Other", "up-to-date"),
            ("Lib.Top", "up-to-date"),
        ])
    );
    let sig_outputs = sig_missing.changed("changed_outputs");
    assert_eq!(sig_outputs.len(), 1, "{}", sig_missing.0);
    assert!(sig_outputs[0][2].ends_with("Leaf.ir.sig"));
    assert_eq!(sig_outputs[0][3], digest(&sig_original));
    assert_eq!(sig_outputs[0][4], "");
    root.built("+Lib.Top:ir", None);
    assert_eq!(std::fs::read(sig_output).unwrap(), sig_original);
}

#[test]
fn a_forged_absolute_snapshot_artifact_path_is_reported_but_never_followed() {
    let (root, leaf) = local_workspace();
    root.built("+Lib.Top:olean", None);
    let snapshot_path = root.0.join("products/fln-build.snapshot");
    let snapshot = std::fs::read_to_string(&snapshot_path).unwrap();
    let sentinel = leaf.0.join("not-an-artifact");
    std::fs::create_dir(&sentinel).unwrap();
    let sentinel = sentinel.display().to_string().replace('\\', "\\\\");
    let forged = snapshot
        .lines()
        .map(|line| {
            if !line.starts_with("module\tLeaf\t") {
                return line.to_owned();
            }
            let mut fields: Vec<_> = line.split('\t').collect();
            fields[4] = &sentinel;
            fields.join("\t")
        })
        .collect::<Vec<_>>()
        .join("\n")
        + "\n";
    assert_ne!(forged, snapshot);
    root.write("products/fln-build.snapshot", forged);
    let report = root.explained(&[], None);
    assert_eq!(report.field("reference_decision"), "rebuild");
    assert!(!report.0.contains("output unreadable"), "{}", report.0);
    let outputs = report.changed("changed_outputs");
    assert_eq!(outputs.len(), 1, "{}", report.0);
    assert_eq!(&outputs[0][..2], &["Leaf", "output-path"]);
    assert!(outputs[0][3].contains("not-an-artifact"));
    assert!(outputs[0][4].ends_with("Leaf.olean"));
    assert!(report.changed("changed_inputs").is_empty());
}

#[test]
fn legacy_workspace_snapshots_without_configuration_identity_remain_unknown() {
    let (root, _leaf) = local_workspace();
    root.built("+Lib.Top:olean", None);
    let snapshot = std::fs::read_to_string(root.0.join("products/fln-build.snapshot")).unwrap();
    let legacy = snapshot
        .replacen("fln.lake-build-snapshot/6", "fln.lake-build-snapshot/3", 1)
        .lines()
        .filter(|line| !line.starts_with("configuration\t"))
        .collect::<Vec<_>>()
        .join("\n")
        + "\n";
    root.write("products/fln-build.snapshot", legacy);
    let output = root.explain(&[], None);
    assert_eq!(output.status.code(), Some(5), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    let report = Explanation(String::from_utf8(output.stdout).unwrap());
    assert_eq!(report.field("status"), "incomplete");
    assert_eq!(report.field("reference_decision"), "unknown");
    assert!(
        report
            .decisions()
            .iter()
            .all(|(_, decision)| decision == "unknown")
    );
    assert!(
        report
            .0
            .contains("configuration identities were not recorded")
    );
    root.built("+Lib.Top:olean", None);
    assert_eq!(
        root.explained(&[], None).field("reference_decision"),
        "up-to-date"
    );
}
