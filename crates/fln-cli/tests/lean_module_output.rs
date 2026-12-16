//! Native Lean module output produces reusable logical and executable parts.

#![forbid(unsafe_code)]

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

fn compile_metadata(
    directory: &Directory,
    source: &Path,
    olean: Option<&Path>,
    ilean: &Path,
) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_lean"));
    command
        .current_dir(&directory.0)
        .arg("-j1")
        .env("LEAN_PATH", &directory.0)
        .env_remove("FLN_IMPORTED_MACROS")
        .env_remove("FLN_IMPORTED_SYNTAX");
    if let Some(path) = olean {
        command.arg("-o").arg(path);
    }
    command.arg("-i").arg(ilean).arg(source).output().unwrap()
}

fn metadata(path: &Path) -> fln::Ilean {
    fln::decode_ilean(&std::fs::read(path).unwrap(), fln::IleanBudget::default()).unwrap()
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
    // `#check identity` prints the pin's signature line, once.
    assert_eq!(
        String::from_utf8_lossy(&output.stdout)
            .matches("identity (value : Value) : Value\n")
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
    assert!(
        String::from_utf8_lossy(&checked.stdout).contains("identity (value : Value) : Value\n")
    );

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
    // A module-system file: the pin writes a standalone `.ir` only for one. A legacy file's
    // executable entries belong inside its `.olean`, which the pin writes alone.
    let source = directory.write("Flags.lean", METADATA_MODULE);
    for (index, flag) in ["--olean=", "-o"].into_iter().enumerate() {
        let artifact = directory.0.join(format!("Flags{index}.olean"));
        let output = Command::new(env!("CARGO_BIN_EXE_lean"))
            .current_dir(&directory.0)
            .arg(format!("{flag}{}", artifact.display()))
            .arg(&source)
            .output()
            .unwrap();
        succeeds(&output);
        assert!(artifact.is_file());
        assert!(artifact.with_extension("ir").is_file());
        assert!(artifact.with_extension("olean.server").is_file());
    }
    for mode in ["--stdin", "--src-deps", "--deps", "--deps-json", "--run"] {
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

const METADATA_MODULE: &str = "module\nprelude\npublic inductive Value where | no | yes\npublic def identity (value : Value) : Value := value\n";
const HIGHER_ORDER_MODULE: &str = "module\nprelude\npublic inductive Value where | no | yes\npublic def higher (f : (Value -> Value) -> Value) : Value := f (fun x => x)\n";

#[test]
fn lean_pairs_checked_metadata_with_arbitrarily_named_module_output() {
    let directory = Directory::new();
    let source = directory.write("Main.lean", METADATA_MODULE);
    let artifact = directory.0.join("Renamed.olean");
    let editor = directory.0.join("editor");
    std::fs::create_dir(&editor).unwrap();
    let index = editor.join("References.ilean");
    succeeds(&compile_metadata(
        &directory,
        &source,
        Some(&artifact),
        &index,
    ));
    let decoded = metadata(&index);
    assert_eq!(decoded.module, "Main");
    assert!(decoded.direct_imports.is_empty());
    assert!(decoded.decls.contains_key("identity"));
    let value = &decoded.references[&fln::IleanRefIdent::Const {
        module: "Main".to_owned(),
        name: "Value".to_owned(),
    }];
    assert!(value.definition.is_some());
    assert_eq!(value.usages.len(), 2);
    assert!(
        value
            .usages
            .iter()
            .all(|usage| usage.parent_decl.as_deref() == Some("identity"))
    );
    for path in parts(&artifact) {
        assert!(!std::fs::read(path).unwrap().is_empty());
    }
    assert!(!artifact.with_extension("ilean").exists());
    for root in [&directory.0, &editor] {
        assert!(!root.join(".fln-olean-build.lock").exists());
    }
}

#[test]
fn metadata_only_output_does_not_require_native_ir_or_create_logical_artifacts() {
    let directory = Directory::new();
    let source = directory.write("Main.lean", HIGHER_ORDER_MODULE);
    let index = directory.0.join("Main.ilean");
    succeeds(&compile_metadata(&directory, &source, None, &index));
    let decoded = metadata(&index);
    assert!(decoded.decls.contains_key("higher"));
    let before = std::fs::read(&index).unwrap();
    let artifact = directory.0.join("Main.olean");
    for path in parts(&artifact) {
        assert!(!path.exists());
    }
    // The same admitted source has a higher-order ABI outside the current
    // native IR exporter. An explicit paired request must still refuse it.
    let compiled = compile_metadata(&directory, &source, Some(&artifact), &index);
    assert!(!compiled.status.success(), "{compiled:?}");
    assert_ne!(compiled.status.code(), Some(2));
    assert_eq!(std::fs::read(&index).unwrap(), before);
    for path in parts(&artifact) {
        assert!(!path.exists());
    }
}

#[test]
fn editor_refusals_preserve_the_whole_previous_family_and_prevent_command_effects() {
    let directory = Directory::new();
    let source = directory.write("Main.lean", METADATA_MODULE);
    let artifact = directory.0.join("Main.olean");
    let index = directory.0.join("Main.ilean");
    succeeds(&compile_metadata(
        &directory,
        &source,
        Some(&artifact),
        &index,
    ));
    let snapshot: Vec<_> = parts(&artifact)
        .into_iter()
        .chain(std::iter::once(index.clone()))
        .map(|path| {
            let bytes = std::fs::read(&path).unwrap();
            (path, bytes)
        })
        .collect();
    let unsupported = "module\nprelude\npublic inductive Value where | no | yes\npublic def identity (value : Value) : Value := match value with | .no => .no | .yes => .yes\n";
    std::fs::write(&source, unsupported).unwrap();
    let refused = compile_metadata(&directory, &source, Some(&artifact), &index);
    assert_eq!(refused.status.code(), Some(5), "{refused:?}");
    assert!(String::from_utf8_lossy(&refused.stderr).contains(".ilean"));
    // Even a valid printing command is refused before any command output.
    std::fs::write(&source, MODULE).unwrap();
    let refused = compile_metadata(&directory, &source, Some(&artifact), &index);
    assert_eq!(refused.status.code(), Some(5), "{refused:?}");
    assert!(refused.stdout.is_empty(), "{refused:?}");
    assert!(String::from_utf8_lossy(&refused.stderr).contains("mixed command"));
    for (path, bytes) in &snapshot {
        assert_eq!(&std::fs::read(path).unwrap(), bytes);
    }
    // Metadata at a different path cannot authorize leaving the old adjacent
    // reference index beside a replaced logical module.
    std::fs::write(&source, METADATA_MODULE).unwrap();
    let elsewhere = directory.0.join("Other.ilean");
    let refused = compile_metadata(&directory, &source, Some(&artifact), &elsewhere);
    assert!(!refused.status.success(), "{refused:?}");
    assert!(String::from_utf8_lossy(&refused.stderr).contains("coordinated replacement"));
    assert!(!elsewhere.exists());
    for (path, bytes) in &snapshot {
        assert_eq!(&std::fs::read(path).unwrap(), bytes);
    }
}

#[test]
fn editor_output_cannot_replace_sources_requested_parts_or_imported_artifacts() {
    let directory = Directory::new();
    let source = directory.write("Main.lean", METADATA_MODULE);
    let artifact = directory.0.join("Main.olean");
    for index in [
        source.clone(),
        artifact.clone(),
        artifact.with_extension("ir"),
        artifact.with_extension("olean.server"),
        directory.0.join(".fln-olean-build.lock"),
    ] {
        let output = compile_metadata(&directory, &source, Some(&artifact), &index);
        assert!(!output.status.success(), "{}: {output:?}", index.display());
        assert_eq!(std::fs::read_to_string(&source).unwrap(), METADATA_MODULE);
        for path in parts(&artifact) {
            assert!(!path.exists());
        }
    }
    let index = directory.0.join("Main.ilean");
    succeeds(&compile_metadata(
        &directory,
        &source,
        Some(&artifact),
        &index,
    ));
    std::fs::rename(&source, directory.0.join("Main.source.saved")).unwrap();
    let consumer = directory.write(
        "Consumer.lean",
        "module\nprelude\npublic import Main\npublic def selected : Value := identity Value.yes\n",
    );
    let imported: Vec<_> = parts(&artifact)
        .into_iter()
        .chain(std::iter::once(index))
        .map(|path| {
            let bytes = std::fs::read(&path).unwrap();
            (path, bytes)
        })
        .collect();
    for (path, before) in &imported {
        let output = compile_metadata(&directory, &consumer, None, path);
        assert!(!output.status.success(), "{}: {output:?}", path.display());
        assert!(String::from_utf8_lossy(&output.stderr).contains("imported artifact"));
        assert_eq!(&std::fs::read(path).unwrap(), before);
    }
    let consumer_index = directory.0.join("Consumer.ilean");
    succeeds(&compile_metadata(
        &directory,
        &consumer,
        None,
        &consumer_index,
    ));
    let decoded = metadata(&consumer_index);
    let identity = &decoded.references[&fln::IleanRefIdent::Const {
        module: "Main".to_owned(),
        name: "identity".to_owned(),
    }];
    assert!(identity.definition.is_none());
    assert_eq!(identity.usages.len(), 1);
}

#[test]
fn editor_output_flag_forms_and_conflicting_modes_are_checked() {
    let directory = Directory::new();
    let source = directory.write("Main.lean", METADATA_MODULE);
    for (number, flag) in ["-i", "--ilean", "-i", "--ilean="].into_iter().enumerate() {
        let index = directory.0.join(format!("Metadata{number}.ilean"));
        let mut command = Command::new(env!("CARGO_BIN_EXE_lean"));
        command.current_dir(&directory.0);
        if number < 2 {
            command.arg(flag).arg(&index);
        } else {
            command.arg(format!("{flag}{}", index.display()));
        }
        let output = command.arg(&source).output().unwrap();
        succeeds(&output);
        assert_eq!(metadata(&index).module, "Main");
    }
    for mode in ["--stdin", "--src-deps", "--deps", "--deps-json", "--run"] {
        let output = Command::new(env!("CARGO_BIN_EXE_lean"))
            .current_dir(&directory.0)
            .args(["-i", "never.ilean", mode])
            .arg(&source)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(2), "{mode}: {output:?}");
        assert!(!directory.0.join("never.ilean").exists());
    }
    for flags in [
        vec!["-i"],
        vec!["--ilean="],
        vec!["-i", "one.ilean", "--ilean", "two.ilean"],
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_lean"))
            .current_dir(&directory.0)
            .args(flags)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(2), "{output:?}");
    }
}

fn pinned_reference() -> Option<std::ffi::OsString> {
    let Some(lean) = std::env::var_os("FLN_REFERENCE_LEAN") else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "the pinned Reference executable is required",
        );
        eprintln!("SKIP: set FLN_REFERENCE_LEAN to the pinned executable");
        return None;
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
    Some(lean)
}

#[test]
fn installed_library_serves_dependency_queries_and_checked_imports_after_lean_path() {
    let producer = Directory::new();
    let client = Directory::new();
    let library = producer.0.join("lib/lean");
    std::fs::create_dir_all(&library).unwrap();
    let source = producer.write("Installed.lean", "prelude\naxiom installed : Prop\n");
    let object = library.join("Installed.olean");
    succeeds(&compile(&producer, &source, &object));
    client.write("Use.lean", "prelude\nimport Installed\n#check installed\n");
    let local = client.0.join("objects");
    std::fs::create_dir(&local).unwrap();
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_lean"))
            .current_dir(&client.0)
            .env("LEAN_SYSROOT", &producer.0)
            .env("LEAN_PATH", &local)
            .env("ELAN_HOME", &client.0)
            .env("FLN_IMPORT_REUSE_DIR", client.0.join("records"))
            .env_remove("FLN_IMPORTED_MACROS")
            .env_remove("FLN_IMPORTED_SYNTAX")
            .args(args)
            .output()
            .unwrap()
    };
    let check_path = |args: &[&str], expected: &Path| {
        let out = run(args);
        succeeds(&out);
        assert_eq!(out.stdout, format!("{}\n", expected.display()).as_bytes());
    };
    check_path(&["--print-libdir"], &library);
    check_path(&["--deps", "Use.lean"], &object);
    let out = run(&["Use.lean"]);
    succeeds(&out);
    assert_eq!(out.stdout, b"installed : Prop\n");

    // An invalid shadowing artifact must still fail admission. A verified
    // record for the installed object cannot repair it or redirect the lookup.
    let shadow = client.write("objects/Installed.olean", "invalid object");
    check_path(&["--deps", "Use.lean"], &shadow);
    let bad = run(&["Use.lean"]);
    assert_eq!(bad.status.code(), Some(1), "{bad:?}");
    let diagnostic = String::from_utf8(bad.stdout).unwrap();
    assert!(diagnostic.contains("invalid header"), "{diagnostic}");
    assert!(
        diagnostic.contains(&*shadow.to_string_lossy()),
        "{diagnostic}"
    );
}

#[test]
fn object_dependencies_resolve_the_first_prefix_without_loading_the_artifact() {
    let dir = Directory::new();
    for path in ["first/Lib", "second/Lib", "first/Init"] {
        std::fs::create_dir_all(dir.0.join(path)).unwrap();
    }
    dir.write(
        "second/Lib/Child.olean",
        "deliberately not a valid artifact",
    );
    dir.write("first/Top.olean", "");
    let source = dir.write("Input.lean",
        "module\npublic import Lib.Child\nmeta import Lib.«A.B»\nimport Top.Missing\nimport Lib.Child\n#unfinished\n");
    let search = std::env::join_paths(["first", "second"]).unwrap();
    let run = |mut command: Command, stdin: bool| {
        command
            .current_dir(&dir.0)
            .env("LEAN_PATH", &search)
            .arg("--deps");
        if stdin {
            command
                .arg("--stdin")
                .stdin(std::fs::File::open(&source).unwrap());
        } else {
            command.arg(&source);
        }
        command.output().unwrap()
    };
    let expected = [
        "first/Init.olean",
        "first/Init.olean",
        "first/Lib/Child.olean",
        "first/Lib/A.B.olean",
        "first/Top/Missing.olean",
        "first/Lib/Child.olean",
    ]
    .map(|s| {
        format!(
            "{}\n",
            PathBuf::from(s).components().collect::<PathBuf>().display()
        )
    })
    .concat();
    let native = |stdin| run(Command::new(env!("CARGO_BIN_EXE_lean")), stdin);
    let pin = pinned_reference();
    for stdin in [false, true] {
        let output = native(stdin);
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, expected.as_bytes());
        assert!(output.stderr.is_empty());
        if let Some(pin) = &pin {
            let reference = run(Command::new(pin), stdin);
            assert!(reference.status.success(), "{reference:?}");
            assert_eq!(output.stdout, reference.stdout);
        }
    }
    dir.write(
        "Input.lean",
        "prelude\nimport Top\nimport NoSuchPrefix.Child\n",
    );
    let missing = native(false);
    assert_eq!(missing.status.code(), Some(1));
    assert_eq!(
        missing.stdout,
        format!("{}\n", Path::new("first").join("Top.olean").display()).as_bytes()
    );
    assert!(
        String::from_utf8_lossy(&missing.stderr).contains("unknown module prefix 'NoSuchPrefix'")
    );
    dir.write("Input.lean", "prelude\n#check Unknown");
    let empty = native(false);
    succeeds(&empty);
    assert!(empty.stdout.is_empty());
    for bad in ["prelude\nimport", "prelude\nimport Lib.«../Outside»"] {
        dir.write("Input.lean", bad);
        let refused = native(false);
        assert!(!refused.status.success(), "{refused:?}");
        assert!(refused.stdout.is_empty(), "{refused:?}");
    }
    let bounded = Command::new(env!("CARGO_BIN_EXE_lean"))
        .args(["--deps", "--max-bytes=3"])
        .arg(&source)
        .output()
        .unwrap();
    assert_eq!(bounded.status.code(), Some(3), "{bounded:?}");
    assert!(bounded.stdout.is_empty());
}

#[test]
fn cli_editor_metadata_matches_the_pinned_producer() {
    let Some(lean) = pinned_reference() else {
        return;
    };
    for source_text in [
        METADATA_MODULE,
        HIGHER_ORDER_MODULE,
        "module\nprelude\npublic axiom P : Prop\npublic theorem retain (h : P) : P := h\n",
    ] {
        let directory = Directory::new();
        let source = directory.write("Main.lean", source_text);
        let native = directory.0.join("Native.ilean");
        let reference = directory.0.join("Reference.ilean");
        succeeds(&compile_metadata(&directory, &source, None, &native));
        let output = Command::new(&lean)
            .current_dir(&directory.0)
            .args(["-j1", "-i"])
            .arg(&reference)
            .arg(&source)
            .env("LEAN_PATH", &directory.0)
            .output()
            .unwrap();
        succeeds(&output);
        assert_eq!(metadata(&native), metadata(&reference), "{source_text}");
    }
}

#[test]
fn the_pin_imports_native_cli_output_and_executes_its_ir() {
    let Some(lean) = pinned_reference() else {
        return;
    };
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
  -- A prelude module has no `casesOn`, at the pin too, so the enum is read as its scalar.
  IO.println (unsafeCast value : UInt8)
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

#[test]
fn lake_publishes_embedded_legacy_ir_for_artifact_only_consumers() {
    let package = Directory::new();
    package.write(
        "lakefile.toml",
        "name = \"example\"\n[[lean_lib]]\nname = \"Legacy\"\n",
    );
    let source = package.write(
        "Legacy.lean",
        "prelude\ninductive Value where | no | yes\ndef identity (v : Value) : Value := v\n",
    );
    let build = || {
        let out = Command::new(env!("CARGO_BIN_EXE_lake"))
            .current_dir(&package.0)
            .args(["--json", "build", "+Legacy:olean"])
            .env("LEAN_PATH", &package.0)
            .env("FLN_IMPORT_REUSE_DIR", package.0.join("records"))
            .env_remove("FLN_IMPORTED_MACROS")
            .env_remove("FLN_IMPORTED_SYNTAX")
            .output()
            .unwrap();
        succeeds(&out);
        String::from_utf8(out.stdout).unwrap()
    };
    let root = package.0.join(".lake/build/lib/lean");
    let olean = root.join("Legacy.olean");
    let direct = package.0.join("Legacy.olean");
    succeeds(&compile(&package, &source, &direct));
    let expected = std::fs::read(&direct).unwrap();
    for _ in 0..2 {
        let report = build();
        assert!(report.contains("\"embeddedIr\":true"), "{report}");
        assert_eq!(std::fs::read(&olean).unwrap(), expected);
        assert!(!olean.with_extension("ir").exists());
    }
    if let Some(pin) = pinned_reference() {
        let client = Directory::new();
        // Observe the runtime tag directly, as in the lean -o test below.
        // A prelude-only inductive need not export the casesOn helper.
        client.write(
            "Client.lean",
            "import Legacy\n#eval (unsafeCast (identity Value.yes) : UInt8)\n",
        );
        let out = Command::new(pin)
            .current_dir(&client.0)
            .env("LEAN_PATH", &root)
            .args(["-j1", "Client.lean"])
            .output()
            .unwrap();
        succeeds(&out);
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "1");
    }
    // The logical facet is still available for unsupported runtime layouts.
    // A rebuild must replace the previous implementation and report the gap.
    package.write(
        "Legacy.lean",
        "prelude\ninductive Value where | no | yes (f : Prop -> Value)\ndef identity (v : Value) : Value := v\n",
    );
    let report = build();
    assert!(report.contains("\"embeddedIr\":false"), "{report}");
    assert!(report.contains("\"embeddedIrReason\":"), "{report}");
    assert_ne!(std::fs::read(olean).unwrap(), expected);
}

#[test]
fn lean_compiles_legacy_files_with_embedded_ir_and_the_pin_executes_them() {
    let directory = Directory::new();
    let legacy = concat!(
        "prelude\n",
        "inductive Value where | no | yes\n",
        "def identity (value : Value) : Value := value\n",
    );
    let source = directory.write("Legacy.lean", legacy);
    let olean = directory.0.join("Legacy.olean");
    succeeds(&compile(&directory, &source, &olean));
    assert!(olean.is_file());
    for absent in [
        olean.with_extension("olean.server"),
        olean.with_extension("olean.private"),
        olean.with_extension("ir"),
        olean.with_extension("ir.sig"),
    ] {
        assert!(
            !absent.exists(),
            "legacy lean -o must emit only .olean, not {}",
            absent.display()
        );
    }
    let bytes = std::fs::read(&olean).unwrap();
    let decoded = fln::decode_ir_artifact(&bytes, 16 << 20).unwrap();
    assert!(
        decoded
            .decls
            .iter()
            .any(|decl| decl.name().to_display_string() == "identity"),
        "legacy .olean must embed compiled IR for identity: {:?}",
        decoded.decls
    );

    let Some(lean) = pinned_reference() else {
        return;
    };
    std::fs::rename(&source, directory.0.join("Legacy.source.saved")).unwrap();
    directory.write(
        "Consumer.lean",
        "prelude\nimport Legacy\ndef selected : Value := identity Value.yes\n",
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
import Legacy
unsafe def main : IO Unit := do
  let env ← Lean.importModules #[{ module := `Consumer, isMeta := true }] {} 1024
  let value ← IO.ofExcept (env.evalConst Value {} `selected)
  IO.println (unsafeCast value : UInt8)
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

    // An admitted module whose compiled ABI is outside the native IR exporter
    // must fail as a nonanswer capability stop (exit 5, `lean: unsupported:`),
    // never as an authoritative exit-1 rejection (FL-INV-07).
    let unsupported_source = directory.write(
        "UnsupportedCarrier.lean",
        "prelude\ninductive Value where | no | yes (f : Prop -> Value)\ndef identity (value : Value) : Value := value\n",
    );
    let unsupported_olean = directory.0.join("UnsupportedCarrier.olean");
    let refused = compile(&directory, &unsupported_source, &unsupported_olean);
    assert_eq!(refused.status.code(), Some(5), "{refused:?}");
    assert!(refused.stdout.is_empty(), "{refused:?}");
    assert!(
        String::from_utf8_lossy(&refused.stderr).starts_with("lean: unsupported:"),
        "{refused:?}"
    );
    assert!(!unsupported_olean.exists());
}
