//! Native Lean module output produces reusable logical and executable parts.
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT: AtomicU64 = AtomicU64::new(0);

struct Directory(PathBuf);

impl Directory {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "fln-lean-output-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed),
        ));
        std::fs::create_dir_all(&path).unwrap();
        Self(path)
    }

    fn write(&self, file: &str, source: &str) -> PathBuf {
        let path = self.0.join(file);
        std::fs::write(&path, source).unwrap();
        path
    }
}

fn compile(directory: &Directory, source: &Path, artifact: &Path) -> Output {
    Command::new(env!("CARGO_BIN_EXE_lean"))
        .current_dir(&directory.0)
        .args(["-j1", "-o"])
        .arg(artifact)
        .arg(source)
        .env("LEAN_PATH", &directory.0)
        .env_remove("FLN_IMPORTED_MACROS")
        .env_remove("FLN_IMPORTED_SYNTAX")
        .output()
        .unwrap()
}

fn succeeds(output: &Output) {
    assert!(
        output.status.success(),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
}

fn parts(path: &Path) -> Vec<PathBuf> {
    let append = |suffix: &str| {
        let mut value = path.as_os_str().to_os_string();
        value.push(suffix);
        PathBuf::from(value)
    };
    vec![
        path.to_path_buf(),
        append(".server"),
        append(".private"),
        path.with_extension("ir"),
    ]
}

const MODULE: &str = "module\nprelude\npublic inductive Value where | no | yes\npublic def identity (value : Value) : Value := value\n#check identity\n";

#[test]
fn native_lean_outputs_a_complete_family_and_reimports_it_without_source() {
    let directory = Directory::new();
    let source = directory.write("Main.lean", MODULE);
    let artifact = directory.0.join("Main.olean");
    let output = compile(&directory, &source, &artifact);
    succeeds(&output);
    assert_eq!(
        String::from_utf8_lossy(&output.stdout)
            .matches("identity :")
            .count(),
        1,
    );
    for path in parts(&artifact) {
        assert!(!std::fs::read(path).unwrap().is_empty());
    }
    std::fs::rename(&source, directory.0.join("Main.source.saved")).unwrap();
    let consumer = directory.write(
        "Consumer.lean",
        "module\nprelude\npublic import Main\npublic def selected : Value := identity Value.yes\n#check selected\n",
    );
    let output = compile(&directory, &consumer, &directory.0.join("Consumer.olean"));
    succeeds(&output);
    assert!(String::from_utf8_lossy(&output.stdout).contains("selected :"));
}

#[test]
fn failed_source_or_ir_compilation_preserves_every_previous_part() {
    let directory = Directory::new();
    let source = directory.write("Main.lean", MODULE);
    let artifact = directory.0.join("Main.olean");
    succeeds(&compile(&directory, &source, &artifact));
    let snapshot: Vec<_> = parts(&artifact)
        .into_iter()
        .map(|path| {
            let bytes = std::fs::read(&path).unwrap();
            (path, bytes)
        })
        .collect();
    for changed in [
        "module\nprelude\npublic def broken : Missing := missing\n",
        "module\nprelude\npublic inductive Value where | no | yes\npublic def higher (f : (Value -> Value) -> Value) : Value := f (fun x => x)\n",
    ] {
        std::fs::write(&source, changed).unwrap();
        let output = compile(&directory, &source, &artifact);
        assert!(!output.status.success(), "{output:?}");
        assert_ne!(output.status.code(), Some(2), "-o must reach compilation");
        for (path, bytes) in &snapshot {
            assert_eq!(&std::fs::read(path).unwrap(), bytes);
        }
    }
}

#[test]
fn output_aliases_and_stale_companions_never_overwrite_inputs_or_outputs() {
    let directory = Directory::new();
    let source = directory.write("Main.lean", MODULE);
    let output = compile(&directory, &source, &source);
    assert!(!output.status.success());
    assert_eq!(std::fs::read_to_string(&source).unwrap(), MODULE);

    let artifact = directory.0.join("Main.olean");
    std::fs::write(artifact.with_extension("ilean"), b"old editor metadata").unwrap();
    let output = compile(&directory, &source, &artifact);
    assert!(!output.status.success());
    assert_eq!(
        std::fs::read(artifact.with_extension("ilean")).unwrap(),
        b"old editor metadata",
    );
    for path in parts(&artifact) {
        assert!(!path.exists());
    }
}

#[test]
fn artifact_output_requires_a_rooted_module_but_read_only_input_keeps_its_fallback() {
    let directory = Directory::new();
    let working = Directory::new();
    let source = directory.write("Main.lean", MODULE);
    let artifact = directory.0.join("Main.olean");
    let checked = Command::new(env!("CARGO_BIN_EXE_lean"))
        .current_dir(&working.0)
        .arg("-j1")
        .arg(&source)
        .env("LEAN_PATH", &directory.0)
        .env_remove("FLN_IMPORTED_MACROS")
        .env_remove("FLN_IMPORTED_SYNTAX")
        .output()
        .unwrap();
    succeeds(&checked);
    assert!(String::from_utf8_lossy(&checked.stdout).contains("identity :"));

    let output = compile(&working, &source, &artifact);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("contained in root directory"),
        "{output:?}",
    );
    for path in parts(&artifact) {
        assert!(!path.exists());
    }
    assert_eq!(std::fs::read_to_string(&source).unwrap(), MODULE);
}

#[test]
fn output_cannot_replace_a_transitive_local_source() {
    let directory = Directory::new();
    let dependency = directory.write("Value.lean", MODULE);
    directory.write(
        "Intermediate.lean",
        "module\nprelude\npublic import Value\n",
    );
    let source_text = "module\nprelude\npublic import Intermediate\npublic def selected : Value := identity Value.yes\n";
    let source = directory.write("Main.lean", source_text);
    let output = compile(&directory, &source, &dependency);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert!(
        String::from_utf8_lossy(&output.stderr)
            .contains("module output must not replace a source input"),
        "{output:?}",
    );
    assert_eq!(std::fs::read_to_string(&dependency).unwrap(), MODULE);
    assert_eq!(std::fs::read_to_string(&source).unwrap(), source_text);
    for path in parts(&dependency).into_iter().skip(1) {
        assert!(!path.exists());
    }
}

#[test]
fn output_cannot_replace_any_selected_dependency_artifact() {
    let directory = Directory::new();
    let provider = directory.write("Provider.lean", MODULE);
    let artifact = directory.0.join("Provider.olean");
    succeeds(&compile(&directory, &provider, &artifact));
    std::fs::rename(&provider, directory.0.join("Provider.source.saved")).unwrap();
    let snapshot: Vec<_> = parts(&artifact)
        .into_iter()
        .map(|path| {
            let bytes = std::fs::read(&path).unwrap();
            (path, bytes)
        })
        .collect();
    let source = directory.write(
        "Main.lean",
        "module\nprelude\npublic import Provider\npublic def selected : Value := identity Value.yes\n",
    );
    // The last path has a fresh public filename but would replace Provider.ir.
    for output_path in [
        artifact.clone(),
        artifact.with_extension("olean.server"),
        artifact.with_extension("olean.private"),
        artifact.with_extension("renamed"),
    ] {
        let output = compile(&directory, &source, &output_path);
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert!(
            String::from_utf8_lossy(&output.stderr)
                .contains("module output must not replace an imported artifact"),
            "{output:?}",
        );
        for (path, bytes) in &snapshot {
            assert_eq!(&std::fs::read(path).unwrap(), bytes);
        }
        for path in parts(&output_path) {
            if !snapshot.iter().any(|(original, _)| original == &path) {
                assert!(!path.exists());
            }
        }
    }
}

#[cfg(unix)]
#[test]
fn output_cannot_replace_the_real_file_behind_a_source_symlink() {
    let directory = Directory::new();
    let source = directory.write("Actual.lean", MODULE);
    let alias = directory.0.join("Alias.lean");
    std::os::unix::fs::symlink(&source, &alias).unwrap();
    let output = compile(&directory, &alias, &source);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert!(
        String::from_utf8_lossy(&output.stderr)
            .contains("module output must not replace a source input"),
        "{output:?}",
    );
    assert_eq!(std::fs::read_to_string(&source).unwrap(), MODULE);
    assert!(std::fs::symlink_metadata(&alias).unwrap().is_symlink());
    for path in parts(&source).into_iter().skip(1) {
        assert!(!path.exists());
    }
}

#[test]
fn the_publication_lock_cannot_be_used_as_an_artifact_destination() {
    let directory = Directory::new();
    let source = directory.write("Main.lean", MODULE);
    let artifact = directory.0.join(".fln-olean-build.lock");
    let output = compile(&directory, &source, &artifact);
    assert!(!output.status.success(), "{output:?}");
    assert!(String::from_utf8_lossy(&output.stderr).contains("lock"));
    for path in parts(&artifact) {
        assert!(!path.exists());
    }
    assert_eq!(std::fs::read_to_string(&source).unwrap(), MODULE);
}

#[test]
fn output_flags_accept_real_compilation_and_reject_conflicting_modes() {
    let directory = Directory::new();
    let source = directory.write(
        "Legacy.lean",
        "prelude\ninductive Value where | no | yes\ndef identity (value : Value) : Value := value\n",
    );
    for (index, flag) in ["--olean=", "-o"].into_iter().enumerate() {
        let artifact = directory.0.join(format!("Legacy{index}.olean"));
        let output = Command::new(env!("CARGO_BIN_EXE_lean"))
            .current_dir(&directory.0)
            .arg(format!("{flag}{}", artifact.display()))
            .arg(&source)
            .output()
            .unwrap();
        succeeds(&output);
        assert!(artifact.is_file());
        assert!(artifact.with_extension("ir").is_file());
        assert!(!artifact.with_extension("olean.server").exists());
    }
    for mode in ["--stdin", "--src-deps", "--deps-json", "--run"] {
        let output = Command::new(env!("CARGO_BIN_EXE_lean"))
            .args(["-o", "never.olean", mode])
            .arg(&source)
            .current_dir(&directory.0)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(2), "{mode}: {output:?}");
        assert!(!directory.0.join("never.olean").exists());
    }
}

#[test]
fn the_pin_imports_native_cli_output_and_executes_its_ir() {
    let Some(lean) = std::env::var_os("FLN_REFERENCE_LEAN") else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "the pinned Reference executable is required",
        );
        eprintln!("SKIP: set FLN_REFERENCE_LEAN to the pinned executable");
        return;
    };
    let pin = include_str!("../../../SUITE.lock")
        .lines()
        .find(|line| line.starts_with("reference "))
        .unwrap()
        .split_whitespace()
        .find_map(|field| field.strip_prefix("commit="))
        .unwrap();
    let version = Command::new(&lean).arg("--githash").output().unwrap();
    succeeds(&version);
    assert_eq!(String::from_utf8_lossy(&version.stdout).trim(), pin);

    let directory = Directory::new();
    let source = directory.write("Main.lean", MODULE);
    succeeds(&compile(
        &directory,
        &source,
        &directory.0.join("Main.olean"),
    ));
    std::fs::rename(&source, directory.0.join("Main.source.saved")).unwrap();
    directory.write(
        "Consumer.lean",
        "module\nprelude\npublic import Main\npublic def selected : Value := identity Value.yes\n",
    );
    let compiled = Command::new(&lean)
        .current_dir(&directory.0)
        .env("LEAN_PATH", &directory.0)
        .args(["-j1", "-o", "Consumer.olean", "Consumer.lean"])
        .output()
        .unwrap();
    succeeds(&compiled);
    directory.write(
        "Driver.lean",
        r#"import Lean.Environment
import Lean.ImportingFlag
import Main
unsafe def main : IO Unit := do
  let env ← Lean.importModules #[{ module := `Consumer, isMeta := true }] {} 1024
  let value ← IO.ofExcept (env.evalConst Value {} `selected)
  match value with
  | .no => IO.println "0"
  | .yes => IO.println "1"
"#,
    );
    let output = Command::new(&lean)
        .current_dir(&directory.0)
        .env("LEAN_PATH", &directory.0)
        .args(["-j1", "--run", "Driver.lean"])
        .output()
        .unwrap();
    succeeds(&output);
    assert_eq!(String::from_utf8_lossy(&output.stdout).trim(), "1");
}
