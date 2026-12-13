//! Real installed multi-target builds reuse checks, never trusted disk artifacts.
#![forbid(unsafe_code)]
use std::{
    path::{Path, PathBuf},
    process::{Command, Output},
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
        Command::new(env!("CARGO_BIN_EXE_lake"))
            .arg("--dir")
            .arg(&self.0)
            .args(["--json", "build"])
            .args(options)
            .args(targets)
            .env("LEAN_PATH", imports.unwrap_or(&self.0.join("no-imports")))
            .env("FLN_IMPORT_REUSE_DIR", self.0.join(".records"))
            .output()
            .unwrap()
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
