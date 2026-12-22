//! Installed Lake executables: real source closure, Golem main, argv and status.
#![forbid(unsafe_code)]

use std::{
    ffi::OsString,
    path::PathBuf,
    process::{Command, Output},
    sync::{
        Mutex, MutexGuard, OnceLock,
        atomic::{AtomicUsize, Ordering},
    },
};

static NEXT: AtomicUsize = AtomicUsize::new(0);
static IMPORT_STORE: OnceLock<PathBuf> = OnceLock::new();
static EXECUTION: Mutex<()> = Mutex::new(());

fn serial_execution() -> MutexGuard<'static, ()> {
    EXECUTION
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
}

struct Package(PathBuf);

impl Package {
    fn new(config: &str) -> Self {
        Self::with_configuration("lakefile.toml", config)
    }

    fn with_configuration(file: &str, config: &str) -> Self {
        let path = std::env::temp_dir().join(format!(
            "fln-lake-executable-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed),
        ));
        std::fs::create_dir(&path).unwrap();
        let package = Self(path);
        package.write(file, config);
        package
    }

    fn write(&self, relative: &str, source: &str) {
        let path = self.0.join(relative);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, source).unwrap();
    }

    fn run(&self, arguments: &[&str], reference: Option<&Reference>) -> Output {
        self.run_with_jobs(arguments, reference, 2)
    }

    fn run_with_jobs(
        &self,
        arguments: &[&str],
        reference: Option<&Reference>,
        jobs: usize,
    ) -> Output {
        let store = IMPORT_STORE.get_or_init(|| {
            let path = std::env::temp_dir().join(format!(
                "fln-lake-executable-imports-{}",
                std::process::id(),
            ));
            std::fs::create_dir_all(&path).unwrap();
            path
        });
        Command::new(env!("CARGO_BIN_EXE_lake"))
            .arg("--dir")
            .arg(&self.0)
            .arg("--jobs")
            .arg(jobs.to_string())
            .args(arguments)
            .current_dir(std::env::temp_dir())
            .env(
                "LEAN_PATH",
                reference.map_or_else(|| self.0.join("absent-imports"), |r| r.lib.clone()),
            )
            .env("FLN_IMPORT_REUSE_DIR", store)
            .output()
            .unwrap()
    }
}

impl Drop for Package {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

struct Reference {
    lake: PathBuf,
    lib: PathBuf,
}

fn reference() -> Option<&'static Reference> {
    static REFERENCE: OnceLock<Option<Reference>> = OnceLock::new();
    REFERENCE
        .get_or_init(|| {
            let row = include_str!("../../../SUITE.lock")
                .lines()
                .find(|line| line.starts_with("reference leanprover/lean4 "))
                .unwrap();
            let field = |key: &str| {
                row.split_whitespace()
                    .find_map(|word| word.strip_prefix(key))
                    .unwrap()
            };
            let lean = std::env::var_os("FLN_REFERENCE_LEAN")
                .or_else(|| std::env::var_os("FLN_REFERENCE_BIN"))
                .map(PathBuf::from)
                .or_else(|| {
                    std::env::var_os("FLN_REFERENCE_LIB")
                        .map(|path| PathBuf::from(path).join("../../bin/lean"))
                })
                .or_else(|| {
                    std::env::var_os("HOME").map(|home| {
                        PathBuf::from(home)
                            .join(".elan/toolchains")
                            .join(format!("leanprover--lean4---{}", field("tag=")))
                            .join("bin/lean")
                    })
                })
                .filter(|binary| binary.is_file());
            let Some(lean) = lean else {
                assert!(
                    std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
                    "pinned Reference required for Lake executable tests",
                );
                eprintln!("SKIP: pinned Reference absent; executable rejection controls still run");
                return None;
            };
            let pin = Command::new(&lean).arg("--githash").output().unwrap();
            assert!(pin.status.success(), "{pin:?}");
            assert_eq!(
                String::from_utf8(pin.stdout).unwrap().trim(),
                field("commit=")
            );
            let lib = std::env::var_os("FLN_REFERENCE_LIB")
                .map(PathBuf::from)
                .unwrap_or_else(|| lean.parent().unwrap().join("../lib/lean"));
            assert!(
                lib.join("Init/System/IO.olean").is_file(),
                "{}",
                lib.display()
            );
            let lake = lean.with_file_name("lake");
            assert!(lake.is_file(), "{}", lake.display());
            Some(Reference { lake, lib })
        })
        .as_ref()
}

fn text(bytes: &[u8]) -> &str {
    std::str::from_utf8(bytes).unwrap()
}

const CONFIG: &str = concat!(
    "name = \"program\"\n",
    "srcDir = \"src\"\n",
    "buildDir = \"artifacts\"\n",
    "[[lean_lib]]\n",
    "name = \"Core\"\n",
    "roots = [\"Shared\"]\n",
    "srcDir = \"library\"\n",
    "[[lean_exe]]\n",
    "name = \"runner\"\n",
    "root = \"App.Main\"\n",
    "srcDir = \"application\"\n",
);

const LEAN_CONFIG: &str = r#"import Lake
open System Lake DSL
def entryName (suffix : String) : Lean.Name :=
  Lean.Name.str (Lean.Name.str Lean.Name.anonymous "App") suffix
package program where
  srcDir := FilePath.mk ("s" ++ "rc")
  buildDir := FilePath.mk "artifacts"
lean_lib Core where
  roots := #[`Shared]
  srcDir := FilePath.mk ("lib" ++ "rary")
@[default_target] lean_exe runner where
  root := entryName "Main"
  srcDir := FilePath.mk ("appli" ++ "cation")
"#;

const LIBRARY: &str = concat!(
    "prelude\nimport Init.System.IO\n",
    "def Shared.decorate (value : String) : String := \"prefix:\" ++ value\n",
);

const MAIN: &str = concat!(
    "prelude\nimport Shared\n",
    "def main (args : List String) : IO UInt32 := do\n",
    "  for value in args do\n",
    "    IO.println (Shared.decorate value)\n",
    "  pure 7\n",
);

fn executable() -> Package {
    let package = Package::new(CONFIG);
    package.write("src/library/Shared.lean", LIBRARY);
    package.write("src/application/App/Main.lean", MAIN);
    package
}

#[test]
fn configured_root_library_directory_and_raw_argv_match_the_reference() {
    let _guard = serial_execution();
    let Some(reference) = reference() else {
        return;
    };
    let native = executable();
    let oracle = executable();
    let args = [
        "--help",
        "--version",
        "--json",
        "--jobs=0",
        "--import-posture=invalid",
        "--fln-max-steps=0",
        "--dir",
        "/missing",
        "--",
        "",
        "λ🙂",
        "a b",
    ];
    let mut command = vec!["exe", "runner"];
    command.extend(args);
    let output = native.run_with_jobs(&command, Some(reference), 1);
    let expected = args.map(|arg| format!("prefix:{arg}\n")).join("");
    assert_eq!(output.status.code(), Some(7), "{output:?}");
    assert_eq!(text(&output.stdout), expected, "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    assert!(!native.0.join("artifacts").exists());

    // The oracle builds and runs this same package through real Lake, rather
    // than treating our source parser or target planner as its own oracle.
    let output = Command::new(&reference.lake)
        .arg("--dir")
        .arg(&oracle.0)
        .args(&command)
        .env("LEAN_PATH", &reference.lib)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(7), "{output:?}");
    assert_eq!(text(&output.stdout), expected, "{output:?}");

    let alias = native.run(&["exec", "runner", "alias"], Some(reference));
    assert_eq!(alias.status.code(), Some(7), "{alias:?}");
    assert_eq!(text(&alias.stdout), "prefix:alias\n");
}

#[test]
fn checked_lean_configuration_computes_executable_roots_and_refuses_invalid_values() {
    let _guard = serial_execution();
    let Some(reference) = reference() else {
        return;
    };
    let package = Package::with_configuration("lakefile.lean", LEAN_CONFIG);
    let oracle = Package::with_configuration("lakefile.lean", LEAN_CONFIG);
    for package in [&package, &oracle] {
        package.write("src/library/Shared.lean", LIBRARY);
        package.write("src/application/App/Main.lean", MAIN);
    }

    let presence = package.run(&["check-build"], Some(reference));
    assert!(presence.status.success(), "{presence:?}");
    let unavailable = package.run(&["build"], Some(reference));
    assert_eq!(unavailable.status.code(), Some(5), "{unavailable:?}");
    assert!(
        text(&unavailable.stderr).contains("default library and executable facets are unavailable"),
        "{unavailable:?}",
    );
    let output = package.run(&["exe", "runner", "computed"], Some(reference));
    assert_eq!(output.status.code(), Some(7), "{output:?}");
    assert_eq!(text(&output.stdout), "prefix:computed\n", "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    assert!(!package.0.join("artifacts").exists());

    let oracle = Command::new(&reference.lake)
        .arg("--dir")
        .arg(&oracle.0)
        .args(["exe", "runner", "computed"])
        .env("LEAN_PATH", &reference.lib)
        .output()
        .unwrap();
    assert_eq!(oracle.status.code(), output.status.code(), "{oracle:?}");
    assert_eq!(oracle.stdout, output.stdout, "{oracle:?}");

    package.write(
        "src/application/App/Other.lean",
        "prelude\nimport Shared\ndef main : IO UInt32 := do\n  IO.println \"other\"\n  pure 11\n",
    );
    package.write(
        "lakefile.lean",
        &LEAN_CONFIG.replace("root := entryName \"Main\"", "root := entryName \"Other\""),
    );
    let changed = package.run(&["exe", "runner"], Some(reference));
    assert_eq!(changed.status.code(), Some(11), "{changed:?}");
    assert_eq!(text(&changed.stdout), "other\n", "{changed:?}");
    assert!(changed.stderr.is_empty(), "{changed:?}");

    for (invalid, expected_exit) in [
        (
            LEAN_CONFIG.replace("root := entryName \"Main\"", "root := (42 : Nat)"),
            1,
        ),
        (
            LEAN_CONFIG.replace(
                "root := entryName \"Main\"",
                "root := Lean.Name.str Lean.Name.anonymous \"../escape\"",
            ),
            5,
        ),
        (
            LEAN_CONFIG.replace(
                "root := entryName \"Main\"",
                "root := Lean.Name.num Lean.Name.anonymous 1",
            ),
            5,
        ),
        (
            format!(
                "{LEAN_CONFIG}lean_exe other where\n  root := entryName \"Main\"\n  srcDir := \"other\"\n"
            ),
            1,
        ),
        (
            LEAN_CONFIG.replace(
                "srcDir := FilePath.mk (\"appli\" ++ \"cation\")",
                "srcDir := FilePath.mk (\"appli\" ++ \"cation\")\n  moreLinkArgs := #[\"-unexpected\"]",
            ),
            5,
        ),
    ] {
        package.write("lakefile.lean", &invalid);
        let refused = package.run(&["exe", "runner", "must not print"], Some(reference));
        assert_eq!(
            refused.status.code(),
            Some(expected_exit),
            "{invalid}\n{refused:?}"
        );
        assert!(refused.stdout.is_empty(), "{invalid}\n{refused:?}");
        assert!(!package.0.join("artifacts").exists());
    }
    package.write("lakefile.lean", LEAN_CONFIG);
    let repaired = package.run(&["exe", "runner", "repaired"], Some(reference));
    assert_eq!(repaired.status.code(), Some(7), "{repaired:?}");
    assert_eq!(text(&repaired.stdout), "prefix:repaired\n", "{repaired:?}");

    let default = Package::with_configuration(
        "lakefile.lean",
        "import Lake\nopen Lake DSL\npackage defaulted\nlean_exe Main\n",
    );
    default.write(
        "Main.lean",
        "def main : IO Unit := IO.println \"default-root\"\n",
    );
    let output = default.run(&["exe", "Main"], Some(reference));
    assert!(output.status.success(), "{output:?}");
    assert_eq!(text(&output.stdout), "default-root\n", "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
}

#[test]
fn quoted_executable_names_select_their_declared_modules() {
    let _guard = serial_execution();
    let Some(reference) = reference() else {
        return;
    };
    let package = Package::with_configuration(
        "lakefile.lean",
        r#"import Lake
open Lake DSL
package demo where
  version := v!"0.1.0"
@[default_target] lean_exe "my-tool" where
  root := `Main
lean_exe "tool.name" where
  root := `Quoted
lean_exe tool.name where
  root := `Nested
"#,
    );
    for (selector, module) in [
        ("my-tool", "Main"),
        ("«tool.name»", "Quoted"),
        ("tool.name", "Nested"),
    ] {
        package.write(
            &format!("{module}.lean"),
            &format!("def main : IO Unit := IO.println \"{module}\"\n"),
        );
        let output = package.run(&["exe", selector], Some(reference));
        assert!(output.status.success(), "{selector}: {output:?}");
        assert_eq!(text(&output.stdout), format!("{module}\n"));
        assert!(output.stderr.is_empty(), "{selector}: {output:?}");
    }
}

#[test]
fn native_execution_rechecks_changed_library_source_and_preserves_nonzero_status() {
    let _guard = serial_execution();
    let Some(reference) = reference() else {
        return;
    };
    let package = executable();
    let first = package.run(&["exe", "runner", "same"], Some(reference));
    assert_eq!(first.status.code(), Some(7), "{first:?}");
    assert_eq!(text(&first.stdout), "prefix:same\n");
    package.write(
        "src/library/Shared.lean",
        "prelude\nimport Init.System.IO\ndef Shared.decorate (value : String) : String := \"changed:\" ++ value\n",
    );
    let next = package.run(&["exe", "runner", "same"], Some(reference));
    assert_eq!(next.status.code(), Some(7), "{next:?}");
    assert_eq!(text(&next.stdout), "changed:same\n");
    assert!(!package.0.join("artifacts").exists());
}

#[test]
fn ordinary_executable_loads_implicit_init() {
    let _guard = serial_execution();
    let Some(reference) = reference() else {
        return;
    };
    let package = Package::new(SIMPLE_CONFIG);
    package.write(
        "Main.lean",
        "def main : IO Unit := IO.println \"implicit-init\"\n",
    );
    let output = package.run(&["exe", "runner"], Some(reference));
    assert!(output.status.success(), "{output:?}");
    assert_eq!(text(&output.stdout), "implicit-init\n", "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    assert!(!package.0.join(".lake/build").exists());
}

#[test]
fn frontend_output_and_main_are_each_executed_once() {
    let _guard = serial_execution();
    let Some(reference) = reference() else {
        return;
    };
    let package = executable();
    package.write(
        "src/application/App/Main.lean",
        "prelude\nimport Shared\n#eval IO.println \"frontend\"\ndef main : IO Unit := IO.println \"main\"\n",
    );
    let output = package.run(&["exe", "runner"], Some(reference));
    assert!(output.status.success(), "{output:?}");
    // The pin's Lake logs the build, the frontend's `#eval` output included,
    // on stderr (`info: …/Main.lean:3:0: frontend`); stdout carries only main's.
    assert_eq!(text(&output.stdout), "main\n", "{output:?}");
    assert_eq!(
        text(&output.stderr).matches("frontend").count(),
        1,
        "{output:?}"
    );
}

#[test]
fn checked_main_contract_and_vm_nonanswers_keep_their_dispositions() {
    let _guard = serial_execution();
    let Some(reference) = reference() else {
        return;
    };
    let package = executable();
    package.write(
        "src/application/App/Main.lean",
        "prelude\nimport Shared\ndef main : IO UInt32 := pure 300\n",
    );
    let output = package.run(&["exe", "runner"], Some(reference));
    assert_eq!(output.status.code(), Some(44), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");

    let stopped = package.run(&["--fln-max-steps", "1", "exe", "runner"], Some(reference));
    assert_eq!(stopped.status.code(), Some(3), "{stopped:?}");
    assert!(stopped.stdout.is_empty(), "{stopped:?}");
    assert!(
        text(&stopped.stderr).contains("inconclusive"),
        "{stopped:?}"
    );

    package.write(
        "src/application/App/Main.lean",
        "prelude\nimport Shared\ndef main : Nat := 1\n",
    );
    let invalid = package.run(&["exe", "runner"], Some(reference));
    assert_eq!(invalid.status.code(), Some(1), "{invalid:?}");
    assert!(invalid.stdout.is_empty(), "{invalid:?}");
    assert!(
        text(&invalid.stderr).contains("main` function must have type"),
        "{invalid:?}"
    );
}

#[test]
fn bad_dependency_cannot_run_main_and_repair_recovers() {
    let _guard = serial_execution();
    let Some(reference) = reference() else {
        return;
    };
    let package = executable();
    package.write(
        "src/library/Shared.lean",
        &format!("{LIBRARY}theorem impossible (P Q : Prop) (h : P) : Q := h\n"),
    );
    let refused = package.run(&["exe", "runner", "must not print"], Some(reference));
    assert_eq!(refused.status.code(), Some(1), "{refused:?}");
    assert!(refused.stdout.is_empty(), "{refused:?}");
    let diagnostic = text(&refused.stderr);
    assert!(diagnostic.contains("module `Shared`"), "{refused:?}");
    assert!(diagnostic.contains("not_def_eq"), "{refused:?}");
    assert!(!package.0.join("artifacts").exists());
    package.write("src/library/Shared.lean", LIBRARY);
    let recovered = package.run(&["exe", "runner", "recovered"], Some(reference));
    assert_eq!(recovered.status.code(), Some(7), "{recovered:?}");
    assert_eq!(text(&recovered.stdout), "prefix:recovered\n");
}

const SIMPLE_CONFIG: &str =
    "name = \"isolated\"\n[[lean_exe]]\nname = \"runner\"\nroot = \"Main\"\n";

#[test]
fn unknown_targets_and_undeclared_source_imports_are_refused() {
    let package = Package::new(SIMPLE_CONFIG);
    package.write("Main.lean", "prelude\nimport Loose\n");
    package.write(
        "Loose.lean",
        "prelude\ntheorem valid (P : Prop) (h : P) : P := h\n",
    );
    let unknown = package.run(&["exe", "missing"], None);
    assert_eq!(unknown.status.code(), Some(1), "{unknown:?}");
    assert!(
        text(&unknown.stderr).contains("unknown executable"),
        "{unknown:?}"
    );
    let loose = package.run(&["exe", "runner"], None);
    assert_eq!(loose.status.code(), Some(1), "{loose:?}");
    assert!(text(&loose.stderr).contains("import `Loose`"), "{loose:?}");
    assert!(loose.stdout.is_empty(), "{loose:?}");

    package.write(
        "lakefile.toml",
        &format!("{SIMPLE_CONFIG}[[lean_lib]]\nname = \"Loose\"\n"),
    );
    let declared = package.run(&["exe", "runner"], None);
    assert_eq!(declared.status.code(), Some(1), "{declared:?}");
    assert!(
        text(&declared.stderr).contains("unknown executable declaration `main`"),
        "{declared:?}"
    );
    let library = package.run(&["exe", "Loose"], None);
    assert_eq!(library.status.code(), Some(1), "{library:?}");
    assert!(
        text(&library.stderr).contains("unknown executable"),
        "{library:?}"
    );
}

#[test]
fn executable_targets_cannot_alias_the_same_root_module() {
    let config = format!(
        "{SIMPLE_CONFIG}[[lean_exe]]\nname = \"other\"\nroot = \"Main\"\nsrcDir = \"other\"\n",
    );
    let package = Package::new(&config);
    package.write("Main.lean", "prelude\n");
    let refused = package.run(&["exe", "runner"], None);
    assert_eq!(refused.status.code(), Some(1), "{refused:?}");
    assert!(
        text(&refused.stderr).contains("share root module `Main`"),
        "{refused:?}",
    );
    assert!(refused.stdout.is_empty(), "{refused:?}");

    // Only the selected executable is read. Distinct, unused targets need not
    // have source files before this program can reach its main check.
    package.write(
        "lakefile.toml",
        &format!(
            "{SIMPLE_CONFIG}[[lean_exe]]\nname = \"other\"\nroot = \"Other\"\nsrcDir = \"other\"\n",
        ),
    );
    let distinct = package.run(&["exe", "runner"], None);
    assert_eq!(distinct.status.code(), Some(1), "{distinct:?}");
    assert!(
        text(&distinct.stderr).contains("unknown executable declaration `main`"),
        "{distinct:?}",
    );
}

#[test]
fn source_cycles_and_directory_escape_never_execute() {
    let package = Package::new(&format!("{SIMPLE_CONFIG}[[lean_lib]]\nname = \"Lib\"\n",));
    package.write("Main.lean", "prelude\nimport Lib.A\n");
    package.write("Lib/A.lean", "prelude\nimport Lib.B\n");
    package.write("Lib/B.lean", "prelude\nimport Lib.A\n");
    let cycle = package.run(&["exe", "runner"], None);
    assert_eq!(cycle.status.code(), Some(1), "{cycle:?}");
    assert!(
        text(&cycle.stderr).to_lowercase().contains("cycl"),
        "{cycle:?}"
    );
    assert!(cycle.stdout.is_empty(), "{cycle:?}");

    package.write(
        "lakefile.toml",
        "name = \"escape\"\nsrcDir = \"..\"\n[[lean_exe]]\nname = \"runner\"\nroot = \"Main\"\n",
    );
    let escaped = package.run(&["exe", "runner"], None);
    assert_eq!(escaped.status.code(), Some(5), "{escaped:?}");
    assert!(
        text(&escaped.stderr).contains("must stay within the package"),
        "{escaped:?}"
    );
    assert!(escaped.stdout.is_empty(), "{escaped:?}");
}

#[cfg(unix)]
#[test]
fn source_symlinks_are_refused_before_their_targets_are_read() {
    let package = Package::new(SIMPLE_CONFIG);
    let outside = Package::new(SIMPLE_CONFIG);
    outside.write("Main.lean", "prelude\n");
    std::os::unix::fs::symlink(outside.0.join("Main.lean"), package.0.join("Main.lean")).unwrap();
    let output = package.run(&["exe", "runner"], None);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert!(
        text(&output.stderr).contains("refusing symlink"),
        "{output:?}"
    );
    assert!(output.stdout.is_empty(), "{output:?}");
}

#[test]
fn executable_arguments_are_bounded_before_configuration_is_loaded() {
    let package = Package::new("not valid configuration");
    let output = fln_cli::run_lake([
        OsString::from("--dir"),
        package.0.as_os_str().to_owned(),
        OsString::from("exe"),
        OsString::from("runner"),
        OsString::from("x".repeat(fln_cli::SOURCE_RUN_DEFAULT_MAX_BYTES)),
    ]);
    assert_eq!(output.exit_code, 3, "{output:?}");
    assert!(
        output.stderr.contains("script arguments exceed"),
        "{output:?}"
    );
    assert!(!output.stderr.contains("configuration"), "{output:?}");
}

#[cfg(unix)]
#[test]
fn non_utf8_program_arguments_are_not_lossily_rewritten_or_parsed_as_lake_options() {
    use std::os::unix::ffi::OsStringExt;
    let package = Package::new("not valid configuration");
    let output = fln_cli::run_lake([
        OsString::from("--dir"),
        package.0.as_os_str().to_owned(),
        OsString::from("exe"),
        OsString::from("runner"),
        OsString::from_vec(vec![0xff]),
    ]);
    assert_eq!(output.exit_code, 1, "{output:?}");
    assert!(
        output
            .stderr
            .contains("script argument 0 is not valid UTF-8"),
        "{output:?}"
    );
    assert!(!output.stderr.contains("configuration"), "{output:?}");
}

#[test]
fn leading_options_restart_after_the_command_and_end_before_program_arguments() {
    let package = Package::new(SIMPLE_CONFIG);
    package.write("Main.lean", "prelude\n");
    for args in [
        vec![
            "--",
            "exe",
            "--import-posture",
            "recheck",
            "runner",
            "--import-posture",
            "invalid",
        ],
        vec!["exe", "--", "runner", "--jobs=0"],
        vec!["--", "exe", "--", "runner", "--help"],
    ] {
        let output = package.run(&args, None);
        assert_eq!(output.status.code(), Some(1), "{args:?}: {output:?}");
        assert!(
            text(&output.stderr).contains("unknown executable declaration `main`"),
            "{args:?}: {output:?}",
        );
        assert!(output.stdout.is_empty(), "{output:?}");
    }
    let duplicate = package.run(
        &[
            "--import-posture=recheck",
            "exe",
            "--import-posture=recheck",
            "runner",
        ],
        None,
    );
    assert_eq!(duplicate.status.code(), Some(1), "{duplicate:?}");
    assert!(
        text(&duplicate.stderr).contains("--import-posture may be supplied at most once"),
        "{duplicate:?}",
    );
}

#[test]
fn directory_option_values_are_never_commands_or_posture_options() {
    let package = Package::new(SIMPLE_CONFIG);
    for directory in ["exe", "--import-posture=invalid"] {
        package.write(&format!("{directory}/lakefile.toml"), SIMPLE_CONFIG);
        package.write(&format!("{directory}/Main.lean"), "prelude\n");
        let output = Command::new(env!("CARGO_BIN_EXE_lake"))
            .current_dir(&package.0)
            .args(["--dir", directory, "exe", "runner"])
            .env("LEAN_PATH", package.0.join("absent-imports"))
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert!(
            text(&output.stderr).contains("unknown executable declaration `main`"),
            "{directory}: {output:?}",
        );
        assert!(output.stdout.is_empty(), "{output:?}");
    }
}

#[test]
fn help_names_the_native_execution_contract_without_claiming_linked_artifacts() {
    let output = fln_cli::run_lake(["help", "exe"].map(OsString::from));
    assert_eq!(output.exit_code, 0, "{output:?}");
    assert!(
        output.stdout.contains("runs main once on Golem"),
        "{output:?}"
    );
    assert!(
        output.stdout.contains("does not emit a native binary"),
        "{output:?}"
    );
}

#[test]
fn configured_test_and_lint_drivers_match_pinned_arguments_streams_and_status() {
    let _guard = serial_execution();
    let Some(reference) = reference() else {
        return;
    };
    let toml = format!(
        "testDriver = 'runner'\ntestDriverArgs = ['configured', '', 'λ🙂']\nlintDriver = 'runner'\nlintDriverArgs = ['lint', 'two words']\n{CONFIG}",
    );
    let lean = LEAN_CONFIG
        .replace(
            "package program where",
            concat!(
                "package program where\n",
                "  testDriver := \"run\" ++ \"ner\"\n",
                "  testDriverArgs := Array.push #[\"configured\", \"\"] (\"λ\" ++ \"🙂\")\n",
                "  lintDriver := \"\"\n",
                "  lintDriverArgs := #[\"lint\", \"two words\"]",
            ),
        )
        .replace(
            "@[default_target] lean_exe",
            "@[default_target, lint_driver] lean_exe",
        );
    let source = MAIN.replace("  pure 7", "  IO.eprintln \"driver-stderr\"\n  pure 7");
    let cli = ["--help", "--json", "--jobs=0", "--", "", "a b"];
    for (file, config) in [("lakefile.toml", toml), ("lakefile.lean", lean)] {
        let native = Package::with_configuration(file, &config);
        let oracle = Package::with_configuration(file, &config);
        for package in [&native, &oracle] {
            package.write("src/library/Shared.lean", LIBRARY);
            package.write("src/application/App/Main.lean", &source);
        }
        for (command, configured) in [
            ("test", vec!["configured", "", "λ🙂"]),
            ("lint", vec!["lint", "two words"]),
        ] {
            let mut args = vec![command, "--"];
            args.extend(cli);
            let expected = configured
                .into_iter()
                .chain(cli)
                .map(|arg| format!("prefix:{arg}\n"))
                .collect::<String>();
            let actual = native.run_with_jobs(&args, Some(reference), 1);
            assert_eq!(
                actual.status.code(),
                Some(7),
                "{file} {command}: {actual:?}"
            );
            assert_eq!(text(&actual.stdout), expected, "{actual:?}");
            assert_eq!(text(&actual.stderr), "driver-stderr\n", "{actual:?}");
            assert!(!native.0.join("artifacts").exists());
            let pinned = Command::new(&reference.lake)
                .arg("--quiet")
                .arg("--dir")
                .arg(&oracle.0)
                .args(&args)
                .env("LEAN_PATH", &reference.lib)
                .output()
                .unwrap();
            assert_eq!(pinned.status.code(), actual.status.code(), "{pinned:?}");
            assert_eq!(pinned.stdout, actual.stdout, "{pinned:?}");
            assert_eq!(pinned.stderr, actual.stderr, "{pinned:?}");
        }
        native.write(
            "src/library/Shared.lean",
            &format!("{LIBRARY}theorem impossible (P Q : Prop) (h : P) : Q := h\n"),
        );
        let refused = native.run_with_jobs(&["test", "--", "must-not-run"], Some(reference), 1);
        assert_eq!(refused.status.code(), Some(1), "{refused:?}");
        assert!(refused.stdout.is_empty(), "{refused:?}");
        assert!(text(&refused.stderr).contains("not_def_eq"), "{refused:?}");
        assert!(
            !text(&refused.stderr).contains("driver-stderr"),
            "{refused:?}"
        );
    }
}

#[test]
fn dependency_drivers_keep_the_assigned_owner_and_root_configured_arguments() {
    let _guard = serial_execution();
    let Some(reference) = reference() else {
        return;
    };
    let config = concat!(
        "name = 'consumer'\n",
        "testDriver = 'toolAlias/runner'\n",
        "testDriverArgs = ['root-test']\n",
        "lintDriver = 'runner'\n",
        "lintDriverArgs = ['root-lint']\n",
        "[[require]]\nname = 'toolAlias'\npath = 'tools'\n",
        "[[lean_exe]]\nname = 'runner'\nroot = 'RootMain'\n",
    );
    let native = Package::new(config);
    let oracle = Package::new(config);
    for package in [&native, &oracle] {
        package.write(
            "tools/lakefile.toml",
            concat!(
                "name = 'declaredTools'\n",
                "testDriver = 'runner'\ntestDriverArgs = ['dependency-args-must-not-leak']\n",
                "[[lean_lib]]\nname = 'Tools'\n",
                "[[lean_exe]]\nname = 'runner'\nroot = 'ToolMain'\nsrcDir = 'app'\n",
            ),
        );
        package.write(
            "tools/Tools.lean",
            "prelude\ntheorem Tools.keep (P : Prop) (h : P) : P := h\n",
        );
        package.write(
            "tools/app/ToolMain.lean",
            concat!(
                "prelude\nimport Init.System.IO\nimport Tools\n",
                "def main (args : List String) : IO UInt32 := do\n",
                "  for arg in args do\n    IO.println (\"dependency:\" ++ arg)\n",
                "  IO.eprintln \"dependency-stderr\"\n  pure 11\n",
            ),
        );
        package.write(
            "RootMain.lean",
            concat!(
                "prelude\nimport Init.System.IO\n",
                "def main (args : List String) : IO UInt32 := do\n",
                "  for arg in args do\n    IO.println (\"root:\" ++ arg)\n",
                "  IO.eprintln \"root-stderr\"\n  pure 9\n",
            ),
        );
    }
    let mut first_lock = None;
    for (command, status, stdout, stderr) in [
        (
            "test",
            11,
            "dependency:root-test\ndependency:cli\n",
            "dependency-stderr\n",
        ),
        ("lint", 9, "root:root-lint\nroot:cli\n", "root-stderr\n"),
    ] {
        let args = ["--quiet", command, "--", "cli"];
        let actual = native.run_with_jobs(&args, Some(reference), 1);
        assert_eq!(actual.status.code(), Some(status), "{actual:?}");
        assert_eq!(text(&actual.stdout), stdout, "{actual:?}");
        let expected_stderr = |package: &Package| {
            if command == "test" {
                format!(
                    "warning: toolAlias: ignoring missing manifest:\n  {}\n{stderr}",
                    package
                        .0
                        .canonicalize()
                        .unwrap()
                        .join("tools/lake-manifest.json")
                        .display()
                )
            } else {
                stderr.to_owned()
            }
        };
        assert_eq!(text(&actual.stderr), expected_stderr(&native), "{actual:?}");
        let pinned = Command::new(&reference.lake)
            .arg("--dir")
            .arg(&oracle.0)
            .args(args)
            .env("LEAN_PATH", &reference.lib)
            .output()
            .unwrap();
        assert_eq!(pinned.status.code(), actual.status.code(), "{pinned:?}");
        assert_eq!(pinned.stdout, actual.stdout, "{pinned:?}");
        assert_eq!(text(&pinned.stderr), expected_stderr(&oracle), "{pinned:?}");
        let bytes = std::fs::read(native.0.join("lake-manifest.json")).unwrap();
        assert_eq!(
            bytes,
            std::fs::read(oracle.0.join("lake-manifest.json")).unwrap()
        );
        assert_eq!(&bytes, first_lock.get_or_insert_with(|| bytes.clone()));
        assert!(!native.0.join("tools/lake-manifest.json").exists());
    }
    let stopped = native.run_with_jobs(&["--fln-max-steps=1", "test"], Some(reference), 1);
    assert_eq!(stopped.status.code(), Some(3), "{stopped:?}");
    assert!(stopped.stdout.is_empty(), "{stopped:?}");
    assert!(
        text(&stopped.stderr).contains("inconclusive"),
        "{stopped:?}"
    );
    assert!(!native.0.join(".lake").exists());
    assert!(!native.0.join("tools/.lake").exists());
}

#[test]
fn lean_driver_attributes_and_fields_require_checked_unambiguous_values() {
    let _guard = serial_execution();
    let Some(reference) = reference() else {
        return;
    };
    let config = LEAN_CONFIG.replace(
        "@[default_target]",
        "@[default_target, test_driver, lint_driver]",
    );
    let package = Package::with_configuration("lakefile.lean", &config);
    package.write("src/library/Shared.lean", LIBRARY);
    package.write("src/application/App/Main.lean", MAIN);
    for command in ["test", "lint"] {
        let output = package.run_with_jobs(&[command, "--", "tagged"], Some(reference), 1);
        assert_eq!(output.status.code(), Some(7), "{output:?}");
        assert_eq!(text(&output.stdout), "prefix:tagged\n", "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
    }
    for (field, class, diagnostic) in [
        (
            "testDriver := \"runner\"",
            "input",
            "cannot both set testDriver",
        ),
        (
            "lintDriver := \"runner\"",
            "input",
            "cannot both set lintDriver",
        ),
        ("testDriverArgs := (#[1] : Array Nat)", "elaboration", ""),
        ("lintDriver := (7 : Nat)", "elaboration", ""),
    ] {
        package.write(
            "lakefile.lean",
            &config.replace(
                "package program where",
                &format!("package program where\n  {field}"),
            ),
        );
        let refused = package.run_with_jobs(
            &["--json", "test", "--", "must-not-run"],
            Some(reference),
            1,
        );
        assert_eq!(refused.status.code(), Some(1), "{field}: {refused:?}");
        assert!(refused.stdout.is_empty(), "{refused:?}");
        assert!(
            text(&refused.stderr).contains(&format!("\"class\":\"{class}\"")),
            "{refused:?}"
        );
        assert!(text(&refused.stderr).contains(diagnostic), "{refused:?}");
    }
    assert!(!package.0.join("artifacts").exists());
}

#[test]
fn library_test_drivers_build_only_the_selected_package_and_preserve_prior_outputs() {
    let config = "name = 'root'\ntestDriver = 'Proofs'\n[[lean_lib]]\nname = 'Proofs'\n";
    let package = Package::new(config);
    package.write(
        "Proofs.lean",
        "prelude\ntheorem keep (P : Prop) (h : P) : P := h\n",
    );
    let built = package.run(&["--json", "test"], None);
    assert!(built.status.success(), "{built:?}");
    assert!(
        text(&built.stdout).contains("\"facet\":\"leanArts\""),
        "{built:?}"
    );
    let object = package.0.join(".lake/build/lib/lean/Proofs.olean");
    let good = std::fs::read(&object).unwrap();
    assert!(!good.is_empty() && package.0.join(".lake/build/ir/Proofs.c").is_file());
    package.write(
        "Proofs.lean",
        "prelude\ntheorem wrong (P : Prop) : P := P\n",
    );
    let refused = package.run(&["--json", "test"], None);
    assert_eq!(refused.status.code(), Some(1), "{refused:?}");
    assert!(
        text(&refused.stderr).contains("fln.lake-test/1"),
        "{refused:?}"
    );
    assert_eq!(std::fs::read(&object).unwrap(), good);

    let tools = Package::new(concat!(
        "name = 'root'\ntestDriver = 'tools/Proofs'\nlintDriver = 'tools/Proofs'\n",
        "[[require]]\nname = 'tools'\npath = 'child'\n",
        "[[lean_lib]]\nname = 'Proofs'\n",
    ));
    tools.write("Proofs.lean", "invalid unrelated target");
    tools.write(
        "child/lakefile.toml",
        "name = 'other'\n[[lean_lib]]\nname = 'Proofs'\n",
    );
    tools.write("child/Proofs.lean", "prelude\n");
    let lint = tools.run(&["lint"], None);
    assert_eq!(lint.status.code(), Some(1), "{lint:?}");
    assert!(!tools.0.join("child/.lake").exists());
    let built = tools.run(&["test"], None);
    assert!(built.status.success(), "{built:?}");
    assert!(tools.0.join("child/.lake/build/ir/Proofs.c").is_file());
    assert!(!tools.0.join(".lake/build/ir/Proofs.c").exists());

    let configured = Package::new(&format!("testDriverArgs = ['']\n{config}"));
    let refused = configured.run(&["test"], None);
    assert_eq!(refused.status.code(), Some(1), "{refused:?}");
    assert!(
        text(&refused.stderr).contains("arguments cannot be passed to a library"),
        "{refused:?}"
    );
    assert!(!configured.0.join(".lake").exists());
}

#[test]
fn driver_selection_is_root_scoped_and_refuses_missing_or_unsupported_drivers() {
    let config = concat!(
        "name = 'root'\ntestDriver = 'runner'\nlintDriver = 'runner'\n",
        "[[require]]\nname = 'toolAlias'\npath = 'tools'\n",
        "[[lean_lib]]\nname = 'Proofs'\n",
    );
    let package = Package::new(config);
    package.write("Proofs.lean", "module\nprelude\n");
    package.write("tools/lakefile.toml", SIMPLE_CONFIG);
    package.write("tools/Main.lean", "prelude\n");
    for command in ["test", "lint"] {
        let unqualified = package.run(&["--json", command], None);
        assert_eq!(unqualified.status.code(), Some(1), "{unqualified:?}");
        assert!(unqualified.stdout.is_empty(), "{unqualified:?}");
        assert!(
            text(&unqualified.stderr).contains("unknown script"),
            "{unqualified:?}"
        );
        assert!(text(&unqualified.stderr).contains(&format!("fln.lake-{command}/1")));
    }
    for (selector, diagnostic) in [
        ("", "no test driver configured"),
        ("absent", "unknown script"),
        ("missing/runner", "unknown test driver package"),
        ("isolated/runner", "unknown test driver package"),
        ("@toolAlias/runner", "unknown test driver package"),
        ("/runner", "unknown test driver package"),
        ("toolAlias/runner/extra", "too many '/'"),
    ] {
        package.write(
            "lakefile.toml",
            &config.replace(
                "testDriver = 'runner'",
                &format!("testDriver = '{selector}'"),
            ),
        );
        let refused = package.run(&["--json", "test"], None);
        assert_eq!(refused.status.code(), Some(1), "{selector}: {refused:?}");
        assert!(refused.stdout.is_empty(), "{refused:?}");
        assert!(
            text(&refused.stderr).contains(diagnostic),
            "{selector}: {refused:?}"
        );
        assert!(
            text(&refused.stderr).contains("\"class\":\"input\""),
            "{refused:?}"
        );
    }
    let library = config.replace("testDriver = 'runner'", "testDriver = 'Proofs'");
    package.write("lakefile.toml", &library);
    let library_args = package.run(&["test", "--", "not-a-library-argument"], None);
    assert!(
        text(&library_args.stderr).contains("arguments cannot be passed to a library"),
        "{library_args:?}"
    );
    package.write(
        "lakefile.toml",
        &config.replace("testDriver = 'runner'", "testDriver = 'toolAlias/runner'"),
    );
    let selected = package.run(&["test"], None);
    assert_eq!(selected.status.code(), Some(1), "{selected:?}");
    assert!(
        text(&selected.stderr).contains("unknown executable declaration `main`"),
        "{selected:?}"
    );
    assert!(!package.0.join(".lake").exists());
    assert!(!package.0.join("tools/.lake").exists());
    // The same library is a driver: the pinned lake builds it ("Built Proofs", exit 0). A
    // `module` file gets a runtime and a meta initializer as well as its own.
    let package = Package::new(&library);
    package.write("Proofs.lean", "module\nprelude\n");
    package.write("tools/lakefile.toml", SIMPLE_CONFIG);
    package.write("tools/Main.lean", "prelude\n");
    let built = package.run(&["--json", "test"], None);
    assert_eq!(built.status.code(), Some(0), "{built:?}");
    assert!(
        text(&built.stdout).contains("\"facet\":\"leanArts\""),
        "{built:?}"
    );
    let compiled = std::fs::read_to_string(package.0.join(".lake/build/ir/Proofs.c")).unwrap();
    for initializer in [
        "runtime_initialize_root_Proofs",
        "meta_initialize_root_Proofs",
        " *initialize_root_Proofs",
    ] {
        assert!(
            compiled.contains(&format!("{initializer}(uint8_t builtin)")),
            "{initializer}: {compiled}"
        );
    }
    assert!(!package.0.join("tools/.lake").exists());
    let script = Package::with_configuration(
        "lakefile.lean",
        "import Lake\nopen Lake DSL\npackage scripts\n@[test_driver] script check := return 0\n",
    );
    let refused = script.run(&["--json", "test"], None);
    assert_eq!(refused.status.code(), Some(5), "{refused:?}");
    assert!(refused.stdout.is_empty(), "{refused:?}");
    assert!(
        text(&refused.stderr).contains("\"class\":\"unsupported\""),
        "{refused:?}"
    );
    assert!(
        text(&refused.stderr).contains("`script` configuration"),
        "{refused:?}"
    );
}

#[test]
fn driver_cli_validates_arguments_before_configuration_and_reserves_lake_options() {
    let package = Package::new("not a valid configuration");
    for command in ["test", "lint"] {
        let positional = package.run(&["--json", command, "unseparated"], None);
        assert_eq!(positional.status.code(), Some(1), "{positional:?}");
        assert!(
            text(&positional.stderr).contains("unexpected arguments"),
            "{positional:?}"
        );
        assert!(!text(&positional.stderr).contains("Lake configuration"));
        let output = fln_cli::run_lake([
            OsString::from("--dir"),
            package.0.as_os_str().to_owned(),
            OsString::from(command),
            OsString::from("--"),
            OsString::from("x".repeat(fln_cli::SOURCE_RUN_DEFAULT_MAX_BYTES)),
        ]);
        assert_eq!(output.exit_code, 3, "{output:?}");
        assert!(
            output.stderr.contains("script arguments exceed"),
            "{output:?}"
        );
        assert!(!output.stderr.contains("configuration"), "{output:?}");
        let help = package.run(&[command, "--help"], None);
        assert!(help.status.success(), "{help:?}");
        assert!(text(&help.stdout).contains("executed once on Golem"));
        assert!(help.stderr.is_empty(), "{help:?}");
    }
    let builtin = package.run(&["lint", "--builtin-only"], None);
    assert_eq!(builtin.status.code(), Some(5), "{builtin:?}");
    assert!(text(&builtin.stderr).contains("unavailable"), "{builtin:?}");
    let builtin_json = package.run(&["--json", "lint", "--builtin-only"], None);
    assert_eq!(builtin_json.status.code(), Some(5), "{builtin_json:?}");
    assert!(
        text(&builtin_json.stderr).contains("\"status\":\"unsupported\""),
        "{builtin_json:?}"
    );
    assert!(
        text(&builtin_json.stderr).contains("unavailable"),
        "{builtin_json:?}"
    );
}
