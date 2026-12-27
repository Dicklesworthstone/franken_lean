//! The `reuse-verified` import posture at the real front doors (bead `fln-uyuz`):
//! `fln check-source` and `lake build` over the pinned Reference's own `.olean`
//! files, with the real on-disk record store and the real binary as checker.
//! Nothing here is mocked: every refusal is planted in real bytes on disk.
#![forbid(unsafe_code)]

use fln::source_check::modules::reuse::{CheckerIdentity, ImportReuseRecord};
use fln_olean::base_image::{BaseImageView, MappedBaseImage};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

static NEXT: AtomicUsize = AtomicUsize::new(0);

/// A scratch directory removed when the test passes.
struct Scratch(PathBuf);
impl Scratch {
    fn new(tag: &str) -> Self {
        let path = std::env::temp_dir().join(format!(
            "fln-import-reuse-{tag}-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&path).unwrap();
        Self(path)
    }
    fn write(&self, relative: &str, bytes: impl AsRef<[u8]>) -> PathBuf {
        let path = self.0.join(relative);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(&path, bytes).unwrap();
        path
    }
    fn files(&self, relative: &str) -> Vec<String> {
        let mut names: Vec<String> = std::fs::read_dir(self.0.join(relative))
            .map(|entries| {
                entries
                    .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
                    .collect()
            })
            .unwrap_or_default();
        names.sort();
        names
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        if !std::thread::panicking() {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }
}

fn pinned_lib() -> Option<PathBuf> {
    let lib = std::env::var_os("HOME").map(PathBuf::from).map(|home| {
        home.join(".elan/toolchains")
            .join(format!("leanprover--lean4---{}", fln::OLEAN_PIN_TAG))
            .join("lib/lean")
    });
    let present = lib
        .as_ref()
        .is_some_and(|lib| lib.join("Init/Prelude.olean").is_file());
    assert!(
        present || std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "FLN_REQUIRE_REFERENCE is set but the pinned Reference lib/lean is absent"
    );
    if std::env::var_os("LEAN_PATH").is_some() {
        return None;
    }
    lib.filter(|_| present)
}

/// The value of a JSON string member `"name":"…"`, the first one in `text`.
fn member<'a>(text: &'a str, name: &str) -> Option<&'a str> {
    let start = text.find(&format!("\"{name}\":\""))? + name.len() + 4;
    let end = text[start..].find('"')? + start;
    Some(&text[start..end])
}

/// The report with its `"oleanImports":{…}` object removed: everything that must not
/// depend on how the imports were obtained.
fn without_imports(text: &str) -> String {
    let start = text
        .find(",\"oleanImports\":{")
        .expect("an oleanImports object");
    let end = text[start..].find('}').expect("its end") + start + 1;
    format!("{}{}", &text[..start], &text[end..])
}

/// A copy of `binary` at `relative` with bytes appended: the same program built from the
/// same admission authority, with other executable bytes. `fs::copy` carries the
/// executable bits; the appended bytes are never read.
fn appended_copy(scratch: &Scratch, binary: &Path, relative: &str) -> PathBuf {
    let copy = scratch.0.join(relative);
    std::fs::create_dir_all(copy.parent().unwrap()).unwrap();
    std::fs::copy(binary, &copy).unwrap();
    std::io::Write::write_all(
        &mut std::fs::OpenOptions::new()
            .append(true)
            .open(&copy)
            .unwrap(),
        b"\0fln-uyuz another executable\0",
    )
    .unwrap();
    copy
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

/// The store after one admission of `Init.Prelude`: the record of the closure and that of the
/// module, the bundle with the sealed module, the set of all modules of that import, the list of
/// those of the closure (same key), and the key these imports stood for last.
fn prelude_records(scratch: &Scratch, closure_key: &str) -> Vec<String> {
    let store = scratch.0.join("records");
    let records = scratch.files("records");
    let closure = format!("{closure_key}.record");
    let list = format!("{closure_key}.list");
    let of_kind = |kind| -> Vec<&String> {
        let named = records.iter().filter(|name| name.ends_with(kind));
        named.filter(|name| **name != closure).collect()
    };
    let (modules, bundles, last) = (of_kind(".record"), of_kind(".baseimg"), of_kind(".last"));
    let ([module], [bundle], [last]) = (&modules[..], &bundles[..], &last[..]) else {
        panic!("one module record, one bundle and one last key beside {closure}: {records:?}");
    };
    assert_eq!(hex(&std::fs::read(store.join(last)).unwrap()), closure_key);
    let mut expected = vec![
        closure.clone(),
        list,
        "sets".to_owned(),
        (*module).clone(),
        (*bundle).clone(),
        (*last).clone(),
    ];
    expected.sort();
    assert_eq!(records, expected);
    assert_eq!(scratch.files("records/sets").len(), 1);
    assert!(module.ends_with(".record"), "{records:?}");
    let bytes = std::fs::read(store.join(module)).unwrap();
    assert!(bytes.starts_with(b"fln.import-module-reuse-record/1\n"));
    // The bundle opens only if its own seal verifies. It has the name of its contents and is
    // bound to the authority of the record, but to no import: others may use it too.
    let record = ImportReuseRecord::parse(&std::fs::read(store.join(&closure)).unwrap())
        .expect("the stored closure record");
    let sealed = MappedBaseImage::open(&store.join(bundle), None).expect("a sealed bundle");
    let seal = sealed.seal();
    assert_eq!(format!("{}.baseimg", hex(&seal.inputs_digest)), **bundle);
    assert_eq!(seal.authority_digest, record.checker.0);
    assert_eq!(seal.logical_root, [0; 32]);
    records
}

struct Run {
    output: Output,
    seconds: f64,
}
impl Run {
    fn stdout(&self) -> String {
        assert!(self.output.status.success(), "{:?}", self.output);
        String::from_utf8(self.output.stdout.clone()).unwrap()
    }
}

fn check_source(entry: &Path, store: &Path, extra: &[&str]) -> Run {
    check_source_with(
        Command::new(env!("CARGO_BIN_EXE_fln")),
        entry,
        store,
        extra,
        None,
    )
}

fn check_source_with(
    mut command: Command,
    entry: &Path,
    store: &Path,
    extra: &[&str],
    lean_path: Option<&Path>,
) -> Run {
    command
        .args(["check-source", "--json"])
        .args(extra)
        .arg(entry)
        .env("FLN_IMPORT_REUSE_DIR", store);
    if let Some(lean_path) = lean_path {
        command.env("LEAN_PATH", lean_path);
    }
    let started = Instant::now();
    let output = command.output().expect("run fln check-source");
    Run {
        output,
        seconds: started.elapsed().as_secs_f64(),
    }
}

// `Init.Prelude` declares `Eq` but not its `=` notation (`Init.Notation`'s), so the pin reads
// `n = n` here as "expected token" (2026-10-23).
const PRELUDE_SOURCE: &str = "prelude\nimport Init.Prelude\ntheorem keep (P : Prop) (h : P) : P := h\ntheorem use_nat (n : Nat) : Eq n n := rfl\n";

/// The positive half at `check-source`: the first run admits the real `Init.Prelude`
/// closure through the council and records it; the second rebuilds it from the
/// record, says so with the same closure key, and reports everything else identically.
#[test]
fn check_source_reuses_its_recorded_prelude_closure_and_says_so() {
    let Some(_) = pinned_lib() else {
        eprintln!("SKIP: pinned Reference lib/lean absent or LEAN_PATH overrides it");
        return;
    };
    let scratch = Scratch::new("check-source");
    let entry = scratch.write("src/Main.lean", PRELUDE_SOURCE);
    let store = scratch.0.join("records");
    let first = check_source(&entry, &store, &[]);
    let first_out = first.stdout();
    assert!(
        first_out.contains(
            "\"oleanImports\":{\"trust\":\"reuse-verified\",\"admission\":\"council\",\"reusedModules\":0,\"councilModules\":1,\"closureKey\":\""
        ),
        "{first_out}"
    );
    assert_eq!(member(&first_out, "record"), Some("absent"), "{first_out}");
    assert_eq!(
        member(&first_out, "recordWrite"),
        Some("stored"),
        "{first_out}"
    );
    let key = member(&first_out, "closureKey").unwrap().to_owned();
    let records = prelude_records(&scratch, &key);

    // Full private inventory in council-v4.36.0.tsv. Pin the fresh admission
    // as well as the reuse so dropping a declaration in both cannot pass.
    assert_eq!(fln::OLEAN_PIN_TAG, "v4.36.0");
    assert!(
        first_out.contains("\"modules\":1,\"declarations\":2352}"),
        "{first_out}"
    );
    let second = check_source(&entry, &store, &[]);
    let second_out = second.stdout();
    assert!(
        second_out.contains(&format!(
            "\"oleanImports\":{{\"trust\":\"reuse-verified\",\"admission\":\"reused\",\"reusedModules\":1,\"councilModules\":0,\"closureKey\":\"{key}\",\"record\":\"hit\",\"modules\":1,\"declarations\":2352}}"
        )),
        "{second_out}"
    );
    assert_eq!(without_imports(&first_out), without_imports(&second_out));
    assert_eq!(scratch.files("records"), records);
    assert!(second_out.contains("\"theorems\":2"), "{second_out}");
    eprintln!(
        "check-source Init.Prelude: council {:.2} s, reuse-verified {:.2} s",
        first.seconds, second.seconds
    );

    // `--import-posture recheck` admits again, names no key or record, and never
    // writes the store.
    let recheck = check_source(&entry, &store, &["--import-posture", "recheck"]);
    let recheck_out = recheck.stdout();
    assert!(
        recheck_out.contains(
            "\"oleanImports\":{\"trust\":\"recheck\",\"admission\":\"council\",\"reusedModules\":0,\"councilModules\":1,\"modules\":1,\"declarations\":2352}"
        ),
        "{recheck_out}"
    );
    assert_eq!(without_imports(&first_out), without_imports(&recheck_out));
    assert_eq!(scratch.files("records"), records);

    // The key of the last run only says where to look first. Whatever stands there, the answer
    // is the same, and the right key stands there afterwards.
    let last = records.iter().find(|name| name.ends_with(".last")).unwrap();
    let last = store.join(last);
    let right = std::fs::read(&last).unwrap();
    let another: Vec<u8> = right.iter().map(|byte| !byte).collect();
    for wrong in [&another[..], &right[..31], b""] {
        std::fs::write(&last, wrong).unwrap();
        assert_eq!(check_source(&entry, &store, &[]).stdout(), second_out);
        assert_eq!(prelude_records(&scratch, &key), records);
    }
}

/// A `module` file sees what its imports export. The first run makes that world and seals it
/// beside the modules of the closure. Later runs answer the same, from both images or without.
#[test]
fn a_module_file_seals_the_world_it_was_checked_in() {
    let Some(_) = pinned_lib() else {
        eprintln!("SKIP: pinned Reference lib/lean absent or LEAN_PATH overrides it");
        return;
    };
    let scratch = Scratch::new("module-world");
    let entry = scratch.write("src/Main.lean", format!("module\n{PRELUDE_SOURCE}"));
    let store = scratch.0.join("records");
    let first = check_source(&entry, &store, &[]);
    let first_out = first.stdout();
    assert_eq!(member(&first_out, "admission"), Some("council"));
    assert!(first_out.contains("\"theorems\":2"), "{first_out}");
    let key = member(&first_out, "closureKey").unwrap().to_owned();

    // The next run is told of the closure and of the world.
    let records = scratch.files("records");
    let last = records.iter().find(|name| name.ends_with(".last")).unwrap();
    let last = hex(&std::fs::read(store.join(last)).unwrap());
    let world = &format!("{}.baseimg", last.strip_prefix(&key).unwrap());
    let images = records.iter().filter(|name| name.ends_with(".baseimg"));
    let bundles: Vec<&String> = images.filter(|name| *name != world).collect();
    let [bundle] = bundles[..] else {
        panic!("one bundle beside {world}: {records:?}");
    };
    assert!(records.contains(world), "{records:?}");
    // It opens under its own key only, and for the authority that admitted the closure.
    let bytes = std::fs::read(store.join(format!("{key}.record"))).unwrap();
    let record = ImportReuseRecord::parse(&bytes).expect("the stored closure record");
    let sealed = MappedBaseImage::open(&store.join(world), None).expect("a sealed world");
    assert_eq!(
        format!("{}.baseimg", hex(&sealed.seal().inputs_digest)),
        *world
    );
    assert_eq!(sealed.seal().authority_digest, record.checker.0);

    let second = check_source(&entry, &store, &[]);
    let second_out = second.stdout();
    assert_eq!(member(&second_out, "admission"), Some("reused"));
    assert_eq!(without_imports(&first_out), without_imports(&second_out));
    assert_eq!(scratch.files("records"), records);
    let mut command = Command::new(env!("CARGO_BIN_EXE_fln"));
    command.env("FLN_NO_BASE_IMAGE", "1");
    let plain = check_source_with(command, &entry, &store, &[], None);
    let plain_out = plain.stdout();
    assert_eq!(without_imports(&first_out), without_imports(&plain_out));
    eprintln!(
        "check-source of a module over Init.Prelude: council {:.2} s, sealed {:.2} s, \
         records only {:.2} s",
        first.seconds, second.seconds, plain.seconds
    );

    // A world that is missing its end, or is the bundle, is made again.
    let right = std::fs::read(store.join(world)).unwrap();
    let other = std::fs::read(store.join(bundle)).unwrap();
    for wrong in [&right[..right.len() - 1], &other[..]] {
        std::fs::write(store.join(world), wrong).unwrap();
        let again = check_source(&entry, &store, &[]).stdout();
        assert_eq!(without_imports(&first_out), without_imports(&again));
        assert!(std::fs::read(store.join(world)).unwrap() == right);
    }
    assert_eq!(scratch.files("records"), records);
}

/// Several plain files read a sealed closure as one does: what its modules registered is there for
/// each of them, here the class `Inhabited`.
#[test]
fn a_file_imported_from_source_reads_what_a_sealed_closure_registered() {
    let Some(lib) = pinned_lib() else {
        eprintln!("SKIP: pinned Reference lib/lean absent or LEAN_PATH overrides it");
        return;
    };
    let scratch = Scratch::new("plain-program");
    scratch.write(
        "src/Helper.lean",
        "prelude\nimport Init.Prelude\ninstance made : Inhabited Nat := Inhabited.mk 3\n",
    );
    let entry = scratch.write(
        "src/Main.lean",
        "prelude\nimport Helper\ntheorem same : Eq (@Inhabited.default Nat _) 3 := rfl\n#check made\n",
    );
    let run = |without_images: bool| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_lean"));
        command
            .arg(&entry)
            .current_dir(entry.parent().unwrap())
            .env("LEAN_PATH", &lib)
            .env("FLN_IMPORT_REUSE_DIR", scratch.0.join("records"));
        if without_images {
            command.env("FLN_NO_BASE_IMAGE", "1");
        }
        let output = command.output().expect("run lean");
        assert!(output.stderr.is_empty(), "{output:?}");
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        String::from_utf8(output.stdout).unwrap()
    };
    // Admitted and sealed, read from what was sealed, and put together from the records.
    for without_images in [false, false, true] {
        assert_eq!(run(without_images), "made : Inhabited Nat\n");
    }
    let records = scratch.files("records");
    assert!(
        records.iter().any(|name| name.ends_with(".baseimg")),
        "{records:?}"
    );
}

/// The planted negatives at `check-source`, on a private copy of the real Prelude:
///
/// * one changed byte (inside a docstring, so every declaration is unchanged and only
///   the key can tell) misses the record and the council admits again;
/// * another executable built from the same admission authority (the same program with
///   bytes appended) finds the record under the same key: import records are keyed by
///   the authority, not by executable bytes (bead `fln-import-reuse-composes-4ngt`);
/// * a record of another authority, planted under this authority's key, is refused as
///   another checker's.
#[test]
fn a_changed_olean_byte_or_another_checker_forces_readmission() {
    let Some(lib) = pinned_lib() else {
        eprintln!("SKIP: pinned Reference lib/lean absent or LEAN_PATH overrides it");
        return;
    };
    let scratch = Scratch::new("negatives");
    let entry = scratch.write("src/Main.lean", PRELUDE_SOURCE);
    let store = scratch.0.join("records");
    let search = scratch.0.join("lib");
    let parts = ["olean", "olean.server", "olean.private"];
    let original: Vec<Vec<u8>> = parts
        .iter()
        .map(|part| std::fs::read(lib.join("Init/Prelude").with_extension(part)).unwrap())
        .collect();
    let install = |bytes: &[Vec<u8>]| {
        for (part, bytes) in parts.iter().zip(bytes) {
            scratch.write(&format!("lib/Init/Prelude.{part}"), bytes);
        }
    };
    install(&original);
    let run = |command| check_source_with(command, &entry, &store, &[], Some(&search));
    let original_run = || run(Command::new(env!("CARGO_BIN_EXE_fln"))).stdout();

    let first = original_run();
    assert_eq!(member(&first, "admission"), Some("council"), "{first}");
    assert_eq!(member(&first, "recordWrite"), Some("stored"), "{first}");
    let key = member(&first, "closureKey").unwrap().to_owned();
    assert_eq!(member(&original_run(), "record"), Some("hit"));

    // One byte of the server part's `id` docstring.
    let mut changed = original.clone();
    let needle = b"The identity function";
    let at = changed[1]
        .windows(needle.len())
        .position(|window| window == needle)
        .expect("the Prelude's `id` docstring")
        + needle.len()
        - 1;
    changed[1][at] = b'X';
    install(&changed);
    let flipped = original_run();
    assert_eq!(member(&flipped, "admission"), Some("council"), "{flipped}");
    assert_eq!(member(&flipped, "record"), Some("absent"), "{flipped}");
    assert_ne!(
        member(&flipped, "closureKey"),
        Some(key.as_str()),
        "{flipped}"
    );
    // The declarations did not change, so the council's roots are the original ones:
    // the key, not a root, is what refused the record.
    assert_eq!(without_imports(&first), without_imports(&flipped));
    install(&original);

    // Another executable with the same admission authority answers from the first
    // binary's record, under the same key.
    let other = appended_copy(&scratch, Path::new(env!("CARGO_BIN_EXE_fln")), "bin/fln");
    let copy_run = || run(Command::new(&other)).stdout();
    let elsewhere = copy_run();
    assert_eq!(member(&elsewhere, "record"), Some("hit"), "{elsewhere}");
    assert_eq!(
        member(&elsewhere, "admission"),
        Some("reused"),
        "{elsewhere}"
    );
    assert_eq!(
        member(&elsewhere, "closureKey"),
        Some(key.as_str()),
        "{elsewhere}"
    );
    assert_eq!(without_imports(&first), without_imports(&elsewhere));

    // Another authority's record, planted where this one looks: the stored record with
    // its checker identity replaced and its seal recomputed, so only the identity differs.
    let path = store.join(format!("{key}.record"));
    let mut foreign =
        ImportReuseRecord::parse(&std::fs::read(&path).unwrap()).expect("the stored record");
    foreign.checker = CheckerIdentity::of_authority("another admission authority").digest();
    std::fs::write(&path, foreign.to_bytes()).unwrap();
    let planted = original_run();
    assert_eq!(
        member(&planted, "record"),
        Some("refused:checker-identity"),
        "{planted}"
    );
    // The closure record is foreign, but this authority's own Prelude module record,
    // stored by the first run, is independently bound: it recovers the closure without
    // another council and repairs the closure record.
    assert_eq!(member(&planted, "admission"), Some("reused"), "{planted}");
    assert!(
        planted.contains("\"reusedModules\":1,\"councilModules\":0"),
        "{planted}"
    );
    assert_eq!(member(&planted, "recordWrite"), Some("stored"), "{planted}");
    assert_eq!(without_imports(&first), without_imports(&planted));
    assert_eq!(member(&copy_run(), "record"), Some("hit"));
}

/// `lake build` takes the same posture for the external closure it imports, and its
/// report names it per closure. Another executable built from the same admission
/// authority reuses the import record but not the module's source record, which binds
/// the module's source to what that executable elaborated it to.
#[test]
fn lake_build_reuses_its_recorded_import_closure_and_says_so() {
    let Some(_) = pinned_lib() else {
        eprintln!("SKIP: pinned Reference lib/lean absent or LEAN_PATH overrides it");
        return;
    };
    let scratch = Scratch::new("lake");
    scratch.write(
        "pkg/lakefile.toml",
        "name = \"reuse\"\n[[lean_lib]]\nname = \"Lib\"\nroots = [\"Lib\"]\n",
    );
    scratch.write("pkg/Lib.lean", PRELUDE_SOURCE);
    let store = scratch.0.join("records");
    let build = |lake: &Path| {
        let started = Instant::now();
        let output = Command::new(lake)
            .arg("--dir")
            .arg(scratch.0.join("pkg"))
            .args(["--json", "build", "+Lib:olean"])
            .env("FLN_IMPORT_REUSE_DIR", &store)
            .output()
            .unwrap();
        Run {
            output,
            seconds: started.elapsed().as_secs_f64(),
        }
    };
    let lake = PathBuf::from(env!("CARGO_BIN_EXE_lake"));
    let first = build(&lake);
    let first_out = first.stdout();
    assert!(
        first_out.contains("\"import_posture\":\"reuse-verified\",\"imports\":[{\"trust\":\"reuse-verified\",\"admission\":\"council\",\"reusedModules\":0,\"councilModules\":1,\"closureKey\":\""),
        "{first_out}"
    );
    assert_eq!(
        member(&first_out, "recordWrite"),
        Some("stored"),
        "{first_out}"
    );
    let key = member(&first_out, "closureKey").unwrap().to_owned();
    let artifact = scratch.0.join("pkg/.lake/build/lib/lean/Lib.olean");
    let first_artifact = std::fs::read(&artifact).unwrap();

    let second = build(&lake);
    let second_out = second.stdout();
    let reused = format!(
        "\"imports\":[{{\"trust\":\"reuse-verified\",\"admission\":\"reused\",\"reusedModules\":1,\"councilModules\":0,\"closureKey\":\"{key}\",\"record\":\"hit\"}}]"
    );
    assert!(second_out.contains(&reused), "{second_out}");
    assert!(
        second_out.contains("\"modules_cached\":1,\"module_elaborations\":0"),
        "{second_out}"
    );
    assert_eq!(
        std::fs::read(&artifact).unwrap(),
        first_artifact,
        "the module built against the reused closure is byte-identical"
    );
    eprintln!(
        "lake build over Init.Prelude: council {:.2} s, reuse-verified {:.2} s",
        first.seconds, second.seconds
    );

    let other = appended_copy(&scratch, &lake, "bin/lake");
    let third_out = build(&other).stdout();
    assert!(third_out.contains(&reused), "{third_out}");
    assert!(
        third_out.contains("\"modules_cached\":0,\"module_elaborations\":1"),
        "{third_out}"
    );
    assert_eq!(std::fs::read(&artifact).unwrap(), first_artifact);
}

/// A local module's own `@[defeq]` tag (a naked `:= rfl` theorem's) and `noncomputable` tag
/// are written into its `.olean` and carried by its source-module record: a rebuild reuses
/// every record rather than refusing the one whose journals it could not parse. The pinned
/// `lean` beside the library, when present, reads the tags back from the written `.olean`.
#[test]
fn lake_build_writes_and_reuses_a_modules_own_defeq_and_noncomputable_tags() {
    let Some(lib) = pinned_lib() else {
        eprintln!("SKIP: pinned Reference lib/lean absent or LEAN_PATH overrides it");
        return;
    };
    let scratch = Scratch::new("lake-tags");
    scratch.write(
        "pkg/lakefile.toml",
        "name = \"tags\"\n[[lean_lib]]\nname = \"Lib\"\nroots = [\"Lib\"]\n",
    );
    scratch.write(
        "pkg/Lib/A.lean",
        "prelude\nimport Init.Prelude\ntheorem use_nat (n : Nat) : Eq n n := rfl\n\
         theorem keep (P : Prop) (h : P) : P := h\n\
         noncomputable def pick : Nat := Classical.choice (Nonempty.intro Nat.zero)\n",
    );
    scratch.write(
        "pkg/Lib.lean",
        "prelude\nimport Lib.A\ndef two : Nat := Nat.succ (Nat.succ Nat.zero)\n",
    );
    let store = scratch.0.join("records");
    let build = || {
        Command::new(env!("CARGO_BIN_EXE_lake"))
            .arg("--dir")
            .arg(scratch.0.join("pkg"))
            .args(["--json", "build", "+Lib:olean"])
            .env("FLN_IMPORT_REUSE_DIR", &store)
            .output()
            .unwrap()
    };
    let first = build();
    assert!(first.status.success(), "{first:?}");
    let second = build();
    assert!(second.status.success(), "{second:?}");
    let report = String::from_utf8(second.stdout).unwrap();
    let records: Vec<&str> = report
        .match_indices("\"record\":\"")
        .map(|(at, _)| {
            let value = &report[at + 10..];
            &value[..value.find('"').unwrap()]
        })
        .collect();
    assert_eq!(records, ["hit", "hit", "hit"], "{report}");

    let pinned = lib
        .parent()
        .and_then(Path::parent)
        .map(|toolchain| toolchain.join("bin/lean"))
        .filter(|lean| lean.is_file());
    let Some(pinned) = pinned else {
        eprintln!("SKIP: no pinned lean beside the library; the written tags were not read back");
        return;
    };
    let probe = scratch.write(
        "Probe.lean",
        "import Lib.A\nimport Lean\nopen Lean in\n#eval show CoreM Unit from do\n  \
         let env ← getEnv\n  IO.println s!\"{defeqAttr.hasTag env `use_nat} \
         {defeqAttr.hasTag env `keep} {isNoncomputable env `pick}\"\n",
    );
    let built = scratch.0.join("pkg/.lake/build/lib/lean");
    let read = Command::new(pinned)
        .arg(&probe)
        .env(
            "LEAN_PATH",
            format!("{}:{}", built.display(), lib.display()),
        )
        .output()
        .unwrap();
    assert!(read.status.success(), "{read:?}");
    assert_eq!(String::from_utf8(read.stdout).unwrap(), "true false true\n");
}

/// The G1 door has no posture: `check-olean` refuses the option outright and reports
/// `recheck`, and `trust-producer` is refused at the doors that do take one.
#[test]
fn check_olean_has_no_posture_and_trust_producer_is_refused() {
    let fln = env!("CARGO_BIN_EXE_fln");
    let refused = Command::new(fln)
        .args([
            "check-olean",
            "--json",
            "--import-posture",
            "reuse-verified",
            "x.olean",
        ])
        .output()
        .unwrap();
    assert!(!refused.status.success(), "{refused:?}");
    let message = String::from_utf8_lossy(&refused.stderr).into_owned()
        + &String::from_utf8_lossy(&refused.stdout);
    assert!(message.contains("--import-posture"), "{message}");

    let producer = Command::new(fln)
        .args([
            "check-source",
            "--import-posture",
            "trust-producer",
            "x.lean",
        ])
        .output()
        .unwrap();
    assert!(!producer.status.success(), "{producer:?}");
    let message = String::from_utf8_lossy(&producer.stderr).into_owned();
    assert!(
        message.contains("trust-producer") && message.contains("not implemented"),
        "{message}"
    );

    let Some(lib) = pinned_lib() else {
        eprintln!("SKIP: pinned Reference lib/lean absent or LEAN_PATH overrides it");
        return;
    };
    let scratch = Scratch::new("check-olean");
    let store = scratch.0.join("records");
    let checked = Command::new(fln)
        .args(["check-olean", "--json"])
        .arg(lib.join("Init/Prelude.olean"))
        .env("FLN_IMPORT_REUSE_DIR", &store)
        .output()
        .unwrap();
    let out = String::from_utf8(checked.stdout.clone()).unwrap();
    assert!(checked.status.success(), "{checked:?}");
    assert!(
        out.contains("\"outcome\":\"complete\",\"authority\":true,\"trust\":\"recheck\","),
        "{out}"
    );
    assert!(
        !store.exists(),
        "check-olean must not touch the record store"
    );
}

/// fln-52qv's budget test. Under `import Init`, two nested comparisons on `Nat` ask
/// for `Decidable (a < b)` and `Decidable (b < 10)` in one declaration. Without the
/// discrimination-tree filter each tries every `Decidable` instance in `Init`, and the
/// declaration runs out of budget. With the filter each tries the pin's short list.
/// The pin, with `import Init`, accepts it and the bead's own `if n < 5` (`control`).
///
/// With the narrowing call replaced by the full candidate list, this test at
/// `eac0c3f0` refuses both programs: `"outcome":"resource"`, "unification step limit
/// 100000 reached". Before fln-gkhu, at `b76d5590`, the same mutant refused the nested
/// program at the heartbeat limit after 1,562 candidate trials (36 with the filter) and
/// completed `if n < 5` in 815, which is why the nested program is the subject. Each
/// program is checked on its own, so neither outcome can mask the other's.
///
/// On demand: a fresh record store admits all of `Init` through the council first,
/// about 16 minutes in release with `--jobs 16`. Run it with
///
/// ```text
/// FLN_REQUIRE_REFERENCE=1 cargo test --release -p fln-cli --test source_import_reuse \
///     -- --ignored --exact nested_nat_comparisons_under_import_init_fit_the_default_budget
/// ```
///
/// Under `FLN_REQUIRE_REFERENCE=1` a missing pin, or a `LEAN_PATH` that overrides it,
/// fails the lane instead of skipping it.
#[test]
#[ignore = "on-demand: a fresh council of the whole pinned Init (about 16 minutes in release)"]
fn nested_nat_comparisons_under_import_init_fit_the_default_budget() {
    let Some(_) = pinned_lib() else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "FLN_REQUIRE_REFERENCE is set but the pinned lib/lean is absent or LEAN_PATH overrides it"
        );
        eprintln!("SKIP: pinned Reference lib/lean absent or LEAN_PATH overrides it");
        return;
    };
    let scratch = Scratch::new("instance-index-budget");
    let store = scratch.0.join("records");
    let nested = scratch.write(
        "nested/Main.lean",
        "import Init\ndef f2 (a b : Nat) : Nat := if a < b then (if b < 10 then 1 else 2) else 3\n",
    );
    let control = scratch.write(
        "control/Main.lean",
        "import Init\ndef f (n : Nat) : Nat := if n < 5 then n else 5\n",
    );
    let outcome = |entry: &Path| {
        let run = check_source(entry, &store, &["--jobs", "16"]);
        let report = format!(
            "{}{}",
            String::from_utf8_lossy(&run.output.stdout),
            String::from_utf8_lossy(&run.output.stderr)
        );
        eprintln!("check-source {}: {:.1} s", entry.display(), run.seconds);
        let admitted = run.output.status.success()
            && report.contains("\"outcome\":\"complete\",\"authority\":true")
            && report.contains("\"commands\":1");
        (admitted, report)
    };
    // The first run admits Init through the council; the second reuses its record.
    let (nested_admitted, nested_report) = outcome(&nested);
    let (control_admitted, control_report) = outcome(&control);
    assert!(
        nested_admitted && control_admitted,
        "nested comparisons admitted: {nested_admitted} ({nested_report}); \
         `if n < 5` control admitted: {control_admitted} ({control_report})"
    );
}
