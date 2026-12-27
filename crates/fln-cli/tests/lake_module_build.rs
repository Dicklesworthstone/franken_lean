//! Installed Lake module builds, real codec inspection and downstream imports.
#![forbid(unsafe_code)]
use std::{
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};

#[path = "support/executable.rs"]
mod executable;

static NEXT: AtomicUsize = AtomicUsize::new(0);
struct Package(PathBuf);
impl Package {
    fn new(config: &str) -> Self {
        let path = std::env::temp_dir().join(format!(
            "fln-lake-modules-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&path).unwrap();
        let package = Self(path);
        package.write("lakefile.toml", config);
        package
    }
    fn write(&self, relative: &str, bytes: impl AsRef<[u8]>) {
        let path = self.0.join(relative);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, bytes).unwrap();
    }
    fn build(&self, targets: &[&str]) -> Output {
        self.build_with_lean_path(targets, &self.0.join("no-imports"))
    }
    fn build_with_lean_path(&self, targets: &[&str], lean_path: &Path) -> Output {
        Command::new(env!("CARGO_BIN_EXE_lake"))
            .arg("--dir")
            .arg(&self.0)
            .args(["--json", "build"])
            .args(targets)
            .env("LEAN_PATH", lean_path)
            // A store of the package's own, never the user's (bead `franken_lean-z8j.1.1`).
            .env("FLN_IMPORT_REUSE_DIR", self.0.join(".records"))
            .output()
            .unwrap()
    }
    fn artifact(&self, module: &str) -> PathBuf {
        self.0
            .join(".lake/build/lib/lean")
            .join(format!("{}.olean", module.replace('.', "/")))
    }
}
impl Drop for Package {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

const CONFIG: &str = "name = \"checked\"\ndefaultTargets = [\"Library\"]\n[[lean_lib]]\nname = \"Library\"\nroots = [\"Lib\"]\n";
const BASE: &str = "prelude\nnoncomputable def Lib.identity (A : Type) (a : A) : A := a\n";
const TOP: &str = "prelude\nimport Lib.Base\nnoncomputable def Lib.again (A : Type) (a : A) : A := Lib.identity A a\ntheorem Lib.proof (P : Prop) (h : P) : P := h\n";
const MODULE_BASE: &str = "module\nprelude\npublic inductive Token where\n | left\n | right\nprivate def hidden (x : Token) : Token := x\n@[expose] public def identity (x : Token) : Token := x\nprivate theorem localProof (P : Prop) (h : P) : P := h\npublic theorem keep (P : Prop) (h : P) : P := localProof P h\n";
const MODULE_TOP: &str = "module\nprelude\npublic import Lib.Base\npublic theorem forwards (P : Prop) (h : P) : P := keep P h\n";
const FAMILY_PARTS: [&str; 3] = ["olean", "olean.server", "olean.private"];

#[test]
fn ordinary_external_import_still_authenticates_the_installed_census() {
    let producer = Package::new(CONFIG);
    producer.write("Lib/Base.lean", BASE);
    success(&producer.build(&["+Lib.Base:olean"]));
    let client = Package::new("name = \"consumer\"\n[[lean_lib]]\nname = \"Client\"\n");
    client.write("Client.lean", TOP);
    // A well-formed empty table is still the wrong epoch. No extension
    // declarations in the imported module require an index.
    client.write(
        "sysroot/share/franken_lean/builtin_partition.tsv",
        "constant_count\t0\n",
    );
    let build = |root| {
        Command::new(env!("CARGO_BIN_EXE_lake"))
            .arg("--dir")
            .arg(&client.0)
            .args(["--json", "build", "+Client:olean"])
            .env("LEAN_PATH", producer.0.join(".lake/build/lib/lean"))
            .env("LEAN_SYSROOT", client.0.join(root))
            .env("FLN_IMPORT_REUSE_DIR", client.0.join(".records"))
            .env_remove("FLN_MACRO_PARTITION")
            .env_remove("FLN_SYNTAX_MODULES")
            .output()
            .unwrap()
    };
    let message = failure(&build("sysroot"));
    assert!(message.contains("policy-refusal"), "{message}");
    assert!(message.contains("exact pinned census"), "{message}");
    assert!(!client.artifact("Client").exists());
    success(&build("without-policy"));
}

#[test]
fn ilean_facets_publish_resolved_references_and_repair_changed_metadata() {
    check_ilean_build_repair_and_query(BASE, TOP, None);
}

#[test]
fn ilean_records_follow_checked_sources_and_recover_without_affecting_admission() {
    let package = library();
    let targets = ["+Lib.Top:ilean"];
    let top = package.artifact("Lib.Top").with_extension("ilean");
    let base = package.artifact("Lib.Base").with_extension("ilean");
    let records = || {
        std::fs::read_dir(package.0.join(".records/source-ilean"))
            .unwrap()
            .map(|entry| {
                let path = entry.unwrap().path();
                let bytes = std::fs::read(&path).unwrap();
                (path, bytes)
            })
            .collect::<std::collections::BTreeMap<_, _>>()
    };
    let cold = success(&package.build(&targets));
    assert!(cold.contains("\"module_elaborations\":2"), "{cold}");
    let original = std::fs::read(&top).unwrap();
    let previous_base = std::fs::read(&base).unwrap();
    let stored = records();
    assert_eq!(stored.len(), 2);
    let (path, record) = stored
        .iter()
        .find(|(_, bytes)| bytes.starts_with(&original))
        .unwrap();
    // Leave an observable marker to distinguish a hit from recompute + save.
    let epoch = std::time::SystemTime::UNIX_EPOCH;
    std::fs::File::options()
        .write(true)
        .open(path)
        .unwrap()
        .set_modified(epoch)
        .unwrap();
    std::fs::write(&top, b"stale output").unwrap();
    let warm = success(&package.build(&targets));
    assert!(warm.contains("\"modules_cached\":2"), "{warm}");
    assert!(warm.contains("\"module_elaborations\":0"), "{warm}");
    assert_eq!(std::fs::metadata(path).unwrap().modified().unwrap(), epoch);
    assert_eq!(std::fs::read(&top).unwrap(), original);

    // Keep the payload valid and canonical but move a declaration. Rechecking
    // must ignore the damaged record and leave the store untouched.
    let mut stale = fln::decode_ilean(&original, Default::default()).unwrap();
    stale.decls.get_mut("Lib.again").unwrap().range_start_line += 1;
    let mut damaged = fln::encode_ilean(&stale, Default::default()).unwrap();
    damaged.extend_from_slice(&record[original.len()..]);
    std::fs::write(path, &damaged).unwrap();
    let forced = success(&package.build(&["--import-posture=recheck", targets[0]]));
    assert!(forced.contains("\"module_records\":\"off\""), "{forced}");
    assert!(forced.contains("\"module_elaborations\":2"), "{forced}");
    assert_eq!(std::fs::read(path).unwrap(), damaged);
    assert_eq!(std::fs::read(&top).unwrap(), original);

    let repaired = success(&package.build(&targets));
    assert!(repaired.contains("\"modules_cached\":2"), "{repaired}");
    assert_eq!(records(), stored);
    assert_eq!(std::fs::read(&top).unwrap(), original);

    // A dependency comment preserves its logical root, so Top is re-admitted.
    // Both editor keys must move, even though only Base's positions changed.
    package.write("Lib/Base.lean", format!("-- comment\n{BASE}"));
    let edited = success(&package.build(&targets));
    assert!(edited.contains("\"modules_cached\":1"), "{edited}");
    assert!(edited.contains("\"module_elaborations\":1"), "{edited}");
    assert_eq!(records().len(), 4);
    assert_eq!(std::fs::read(&top).unwrap(), original);
    assert_ne!(std::fs::read(&base).unwrap(), previous_base);
}

#[test]
fn ilean_records_survive_worker_changes_but_track_budgets_and_dependency_bytes() {
    let package = library();
    let target = "+Lib.Top:ilean";
    let products = || {
        ["Lib.Base", "Lib.Top"]
            .map(|name| std::fs::read(package.artifact(name).with_extension("ilean")).unwrap())
    };
    let records = || {
        std::fs::read_dir(package.0.join(".records/source-ilean"))
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .collect::<std::collections::BTreeSet<_>>()
    };
    let cold = success(&package.build(&["--jobs=1", target]));
    assert!(cold.contains("\"module_elaborations\":2"), "{cold}");
    let original = products();
    let stored = records();
    assert_eq!(stored.len(), 2);
    // Catch both a second key and a recomputation that rewrites the same key.
    let epoch = std::time::SystemTime::UNIX_EPOCH;
    for path in &stored {
        std::fs::File::options()
            .write(true)
            .open(path)
            .unwrap()
            .set_modified(epoch)
            .unwrap();
    }
    let warm = success(&package.build(&["--jobs=4", target]));
    assert!(warm.contains("\"modules_cached\":2"), "{warm}");
    assert!(warm.contains("\"module_elaborations\":0"), "{warm}");
    assert_eq!(products(), original);
    assert_eq!(records(), stored);
    for path in &stored {
        assert_eq!(std::fs::metadata(path).unwrap().modified().unwrap(), epoch);
    }

    // Each limit still partitions the editor store independently, even when
    // the same checked source records fit within both limits.
    for (limit, count) in [("--max-bytes=4096", 4), ("--max-modules=2", 6)] {
        let report = success(&package.build(&["--jobs=4", limit, target]));
        assert!(report.contains("\"modules_cached\":2"), "{report}");
        assert_eq!(products(), original);
        assert_eq!(records().len(), count, "{limit}");
    }
    package.write("Lib/Base.lean", format!("-- moved\n{BASE}"));
    let edited = success(&package.build(&["--jobs=4", target]));
    assert!(edited.contains("\"modules_cached\":1"), "{edited}");
    assert_eq!(records().len(), 8);
    let [base, top] = products();
    assert_ne!(base, original[0]);
    assert_eq!(top, original[1]);
}

#[test]
fn failed_ilean_batch_keeps_the_completed_dependency_record() {
    let package = library();
    package.write(
        "Lib/Top.lean",
        TOP.replace(": P := h", ": P := by focus exact h"),
    );
    let error = unsupported_failure(&package.build(&["--jobs=2", "+Lib.Top:ilean"]));
    assert!(error.contains(".ilean"), "{error}");
    let base = package.artifact("Lib.Base");
    assert!(!base.exists());
    assert!(!base.with_extension("ilean").exists());

    // The successful prefix is reusable even though Lake published no family.
    let records: Vec<_> = std::fs::read_dir(package.0.join(".records/source-ilean"))
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .collect();
    assert_eq!(records.len(), 1, "{records:?}");
    let path = &records[0];
    assert_eq!(path.extension().unwrap(), "record");
    let sealed = std::fs::read(path).unwrap();
    let epoch = std::time::SystemTime::UNIX_EPOCH;
    std::fs::File::options()
        .write(true)
        .open(path)
        .unwrap()
        .set_modified(epoch)
        .unwrap();
    let warm = success(&package.build(&["--jobs=2", "+Lib.Base:ilean"]));
    assert!(warm.contains("\"modules_cached\":1"), "{warm}");
    let product = std::fs::read(base.with_extension("ilean")).unwrap();
    assert_eq!(sealed.split_last_chunk::<32>().unwrap().0, product);
    assert_eq!(std::fs::metadata(path).unwrap().modified().unwrap(), epoch);
}

#[test]
fn tactic_ilean_facets_preserve_imported_references_through_rebuild_and_query() {
    let Some(reference) = pinned_family_reference() else {
        return;
    };
    let base = BASE.replacen("prelude\n", "prelude\nimport Init.Tactics\n", 1);
    let source = TOP
        .replace("import Lib.Base", "import Init.Tactics\nimport Lib.Base")
        .replace(": P := h", ": P := by\n  try exact Lib.identity\n  exact h")
        .replace(
            ": A := Lib.identity A a",
            ": A := by\n  first\n  | exact Lib.identity\n  | apply Lib.identity A\n    exact a",
        );
    check_ilean_build_repair_and_query(&base, &source, Some(&reference));
}

fn check_ilean_build_repair_and_query(base: &str, source: &str, reference: Option<&Path>) {
    let package = Package::new(CONFIG);
    package.write("Lib/Base.lean", base);
    package.write("Lib/Top.lean", source);
    let lean_path = reference.map_or_else(
        || package.0.join("no-imports"),
        |reference| {
            std::env::var_os("FLN_REFERENCE_LIB")
                .map(PathBuf::from)
                .unwrap_or_else(|| reference.parent().unwrap().join("../lib/lean"))
        },
    );
    let targets = [
        "+Lib.Top:olean",
        "+Lib.Top:ilean",
        "+Lib.Base:ilean",
        "+Lib.Top:ilean",
    ];
    let report = success(&package.build_with_lean_path(&targets, &lean_path));
    assert!(report.contains("\"metadata_modules\":2"), "{report}");
    assert!(report.contains("\"snapshot\":\"written\""), "{report}");
    let base_path = package.artifact("Lib.Base");
    let top_path = package.artifact("Lib.Top");
    let metadata_path = top_path.with_extension("ilean");
    let original = std::fs::read(&metadata_path).unwrap();
    let metadata = fln::decode_ilean(&original, fln::IleanBudget::default()).unwrap();
    if let Some(reference) = reference {
        // Lean v4.36.0's LCNF compiler requires `impureSigExt` for imported
        // computational defs when compiling `Lib.again`, so the pinned
        // reference producer builds its own `Lib/Base.olean` into an isolated
        // directory before emitting `ReferenceTop.ilean`.
        let reference_lib = package.0.join("reference-lib");
        let reference_base = reference_lib.join("Lib/Base.olean");
        std::fs::create_dir_all(reference_base.parent().unwrap()).unwrap();
        let base_oracle = Command::new(reference)
            .current_dir(&package.0)
            .arg("-o")
            .arg(&reference_base)
            .arg("Lib/Base.lean")
            .output()
            .unwrap();
        assert!(base_oracle.status.success(), "{base_oracle:?}");
        let oracle = Command::new(reference)
            .current_dir(&package.0)
            .args(["-i", "ReferenceTop.ilean", "Lib/Top.lean"])
            .env("LEAN_PATH", &reference_lib)
            .output()
            .unwrap();
        assert!(oracle.status.success(), "{oracle:?}");
        assert_eq!(
            metadata,
            fln::decode_ilean(
                &std::fs::read(package.0.join("ReferenceTop.ilean")).unwrap(),
                fln::IleanBudget::default()
            )
            .unwrap(),
            "Lake tactic metadata differs from the actual pinned producer"
        );
    }
    assert_eq!(metadata.module, "Lib.Top");
    assert!(metadata.decls.contains_key("Lib.again"));
    assert!(
        metadata.references[&fln::IleanRefIdent::Const {
            module: "Lib.Top".to_owned(),
            name: "Lib.proof".to_owned(),
        }]
            .definition
            .is_some(),
    );
    let expected_imports: &[&str] = if reference.is_some() {
        &["Init.Tactics", "Lib.Base"]
    } else {
        &["Lib.Base"]
    };
    assert_eq!(
        metadata
            .direct_imports
            .iter()
            .map(|import| import.module.as_str())
            .collect::<Vec<_>>(),
        expected_imports
    );
    let identity = &metadata.references[&fln::IleanRefIdent::Const {
        module: "Lib.Base".to_owned(),
        name: "Lib.identity".to_owned(),
    }];
    let expected_identity_uses: &[&str] = if reference.is_some() {
        &["Lib.again", "Lib.again", "Lib.proof"]
    } else {
        &["Lib.again"]
    };
    assert_eq!(
        identity
            .usages
            .iter()
            .map(|usage| usage.parent_decl.as_deref().unwrap())
            .collect::<Vec<_>>(),
        expected_identity_uses
    );
    assert!(base_path.is_file() && top_path.is_file());
    assert!(base_path.with_extension("ilean").is_file());
    let previous_olean = std::fs::read(&top_path).unwrap();

    let explain = || {
        success(
            &Command::new(env!("CARGO_BIN_EXE_fln"))
                .args(["build", "explain", "--json", "--dir"])
                .arg(&package.0)
                .arg("+Lib.Top:ilean")
                .env("LEAN_PATH", &lean_path)
                .output()
                .unwrap(),
        )
    };
    let fresh = explain();
    assert!(
        fresh.contains("\"reference_decision\":\"up-to-date\""),
        "{fresh}",
    );
    std::fs::write(&metadata_path, b"forged editor references").unwrap();
    let changed = explain();
    assert!(changed.contains("\"kind\":\"output\""), "{changed}");
    assert!(changed.contains("Top.ilean"), "{changed}");
    std::fs::rename(
        &metadata_path,
        metadata_path.with_extension("ilean.retained"),
    )
    .unwrap();
    let missing = explain();
    assert!(
        missing.contains("\"reference_decision\":\"rebuild\""),
        "{missing}",
    );
    success(&package.build_with_lean_path(&targets, &lean_path));
    assert_eq!(std::fs::read(&metadata_path).unwrap(), original);
    assert_eq!(std::fs::read(&top_path).unwrap(), previous_olean);

    // Query emits each requested result in its original order, including a
    // repeated facet; the output is obtained from this build's artifacts.
    let queried = Command::new(env!("CARGO_BIN_EXE_lake"))
        .arg("--dir")
        .arg(&package.0)
        .arg("query")
        .args(targets)
        .env("LEAN_PATH", &lean_path)
        .env("FLN_IMPORT_REUSE_DIR", package.0.join(".records"))
        .output()
        .unwrap();
    let canonical = |path: &Path| path.canonicalize().unwrap().display().to_string();
    assert_eq!(
        success(&queried),
        format!(
            "{}\n{}\n{}\n{}\n",
            canonical(&top_path),
            canonical(&metadata_path),
            canonical(&base_path.with_extension("ilean")),
            canonical(&metadata_path),
        ),
    );
}

#[test]
fn unsupported_ilean_keeps_previous_artifacts_and_does_not_leave_stale_references() {
    let package = library();
    let targets = ["+Lib.Top:ilean", "+Lib.Base:ilean"];
    success(&package.build(&targets));
    let paths = [
        package.artifact("Lib.Base"),
        package.artifact("Lib.Base").with_extension("ilean"),
        package.artifact("Lib.Top"),
        package.artifact("Lib.Top").with_extension("ilean"),
        package.0.join(".lake/build/fln-build.snapshot"),
    ];
    let before: Vec<_> = paths
        .iter()
        .map(|path| std::fs::read(path).unwrap())
        .collect();
    let with_unobserved_control = TOP.replace(": P := h", ": P := by focus exact h");
    package.write("Lib/Top.lean", &with_unobserved_control);
    let error = unsupported_failure(&package.build(&targets));
    assert!(error.contains("\"status\":\"unsupported\""), "{error}");
    assert!(error.contains("\"authority\":false"), "{error}");
    assert!(error.contains("\"class\":\"capability\""), "{error}");
    assert!(error.contains(".ilean"), "{error}");
    for (path, previous) in paths.iter().zip(&before) {
        assert_eq!(std::fs::read(path).unwrap(), *previous);
    }
    // Admission still supports the program. It is metadata extraction, not
    // theorem checking, that refuses this explicitly requested facet.
    let admission_only = library();
    admission_only.write("Lib/Top.lean", &with_unobserved_control);
    success(&admission_only.build(&["+Lib.Top:olean"]));
    let error = unsupported_failure(&package.build(&["+Lib.Top:olean"]));
    assert!(error.contains("\"status\":\"unsupported\""), "{error}");
    assert!(error.contains("\"authority\":false"), "{error}");
    assert!(error.contains("\"class\":\"capability\""), "{error}");
    assert!(error.contains(".ilean"), "{error}");
    for (path, previous) in paths.iter().zip(&before) {
        assert_eq!(std::fs::read(path).unwrap(), *previous);
    }
    package.write("Lib/Top.lean", TOP);
    success(&package.build(&targets));
    for (path, previous) in paths[..4].iter().zip(&before) {
        assert_eq!(std::fs::read(path).unwrap(), *previous);
    }
}

#[test]
fn native_ir_facets_export_checked_recursive_primitive_definitions() {
    let Some(reference) = pinned_family_reference() else {
        return;
    };
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .unwrap_or_else(|| reference.parent().unwrap().join("../lib/lean"));
    let package = Package::new(CONFIG);
    let source = concat!(
        "module\nprelude\npublic import Init.Notation\n",
        "public import Init.Data.String.Bootstrap\n",
        "public import Init.Data.Nat.Bitwise.Basic\n",
        "public inductive Lib.Choice where | first | second | third\n",
        "public inductive Lib.Single where | only\n",
        "public def Lib.structuralCount : Nat → Nat\n",
        "  | 0 => 42\n",
        "  | Nat.succ n => Lib.structuralCount n\n",
        "public def Lib.structuralAdd : Nat → Nat\n",
        "  | 0 => 0\n",
        "  | Nat.succ n => Lib.structuralAdd n + 2\n",
        "public partial def Lib.partialCount (n : Nat) : Nat :=\n",
        "  if n == 0 then 42 else Lib.partialCount (n - 1)\n",
        "public partial def Lib.partialCountLt (n : Nat) : Nat :=\n",
        "  if n < 1 then 7 else Lib.partialCountLt (n - 1)\n",
        "public partial def Lib.partialCountLe (n : Nat) : Nat :=\n",
        "  if n ≤ 0 then 9 else Lib.partialCountLe (n - 1)\n",
        "public partial def Lib.textCount (n : Nat) : String :=\n",
        "  if n == 0 then \"done\" else Lib.textCount (n - 1)\n",
        "public partial def Lib.truthCount (n : Nat) : Bool :=\n",
        "  if n == 0 then true else Lib.truthCount (n - 1)\n",
        "public partial def Lib.flagNat (b : Bool) : Nat :=\n",
        "  if b then Lib.flagNat false else 23\n",
        "public partial def Lib.flagText (b : Bool) : String :=\n",
        "  if b then Lib.flagText false else \"flag\"\n",
        "public partial def Lib.flagBool (b : Bool) : Bool :=\n",
        "  if b then Lib.flagBool false else true\n",
        "public partial def Lib.stringSpin (s : String) : String := Lib.stringSpin s\n",
        "public partial def Lib.spin (n : Nat) : Nat := Lib.spin (n + 1)\n",
        "public partial def Lib.accumulate (n total : Nat) : Nat :=\n",
        "  if n == 0 then total else Lib.accumulate (n - 1) (total + 2)\n",
        "public partial def Lib.dropSecond (n ignored : Nat) : Nat :=\n",
        "  if n == 0 then 7 else Lib.dropSecond (n - 1) ignored\n",
        "public partial def Lib.swap (n left right : Nat) : Nat :=\n",
        "  if n == 0 then left else Lib.swap (n - 1) right left\n",
        "public partial def Lib.flags (n : Nat) (value ignored : Bool) : Bool :=\n",
        "  if n == 0 then value else Lib.flags (n - 1) value ignored\n",
        "public partial def Lib.dropText (n : Nat) (ignored : String) : Nat :=\n",
        "  if n == 0 then 7 else Lib.dropText (n - 1) ignored\n",
        "public partial def Lib.identityArg (n ignored : Nat) : Nat :=\n",
        "  if n == 0 then 7 else Lib.identityArg (n - 1) (ignored + 0)\n",
        "public partial def Lib.changedArg (n ignored : Nat) : Nat :=\n",
        "  if n == 0 then 7 else Lib.changedArg (n - 1) (ignored + 2)\n",
        "public partial def Lib.erasedProduct (n ignored : Nat) : Nat :=\n",
        "  if n == 0 then 7 else Lib.erasedProduct (n - 1) (ignored * 0)\n",
        "public partial def Lib.subSelf (n ignored : Nat) : Nat :=\n",
        "  if n == 0 then 7 else Lib.subSelf (n - 1) (ignored - ignored)\n",
        "public partial def Lib.eqSelf (n ignored : Nat) : Nat :=\n",
        "  if ignored == ignored then n else Lib.eqSelf n ignored\n",
        "public partial def Lib.leSelf (n ignored : Nat) : Nat :=\n",
        "  if Nat.ble ignored ignored then n else Lib.leSelf n ignored\n",
        "public partial def Lib.branchFact (n : Nat) (b : Bool) : Nat :=\n",
        "  if (if b then b else true) then n else Lib.branchFact n b\n",
        "public partial def Lib.identityBool (n : Nat) (b : Bool) : Nat :=\n",
        "  if n == 0 then 7 else Lib.identityBool (n - 1) (if b then true else b)\n",
        "public partial def Lib.spinBoth (a b : Nat) : Nat := Lib.spinBoth a b\n",
        "public partial def Lib.divide (n value operand : Nat) : Nat :=\n",
        "  if n == 0 then value else Lib.divide (n - 1) (value / operand) operand\n",
        "public partial def Lib.remainder (n value operand : Nat) : Nat :=\n",
        "  if n == 0 then value else Lib.remainder (n - 1) (value % operand) operand\n",
        "public partial def Lib.mask (n value operand : Nat) : Nat :=\n",
        "  if n == 0 then value else Lib.mask (n - 1) (value &&& operand) operand\n",
        "public partial def Lib.bitsOr (n value operand : Nat) : Nat :=\n",
        "  if n == 0 then value else Lib.bitsOr (n - 1) (value ||| operand) operand\n",
        "public partial def Lib.bitsXor (n value operand : Nat) : Nat :=\n",
        "  if n == 0 then value else Lib.bitsXor (n - 1) (value ^^^ operand) operand\n",
        "public partial def Lib.shiftLeft (n value operand : Nat) : Nat :=\n",
        "  if n == 0 then value else Lib.shiftLeft (n - 1) (value <<< operand) operand\n",
        "public partial def Lib.shiftRight (n value operand : Nat) : Nat :=\n",
        "  if n == 0 then value else Lib.shiftRight (n - 1) (value >>> operand) operand\n",
        "public partial def Lib.divideIdentity (n ignored : Nat) : Nat :=\n",
        "  if n == 0 then 7 else Lib.divideIdentity (n - 1) (ignored / 1)\n",
        "public partial def Lib.divideZero (n ignored : Nat) : Nat :=\n",
        "  if n == 0 then 7 else Lib.divideZero (n - 1) (ignored / 0)\n",
        "public partial def Lib.divideWidePower (n ignored : Nat) : Nat :=\n",
        "  if n == 0 then 7 else Lib.divideWidePower (n - 1) (ignored / 18446744073709551616)\n",
        "public partial def Lib.divideWideOther (n ignored : Nat) : Nat :=\n",
        "  if n == 0 then 7 else Lib.divideWideOther (n - 1) (ignored / 18446744073709551617)\n",
        "public partial def Lib.moduloZero (n ignored : Nat) : Nat :=\n",
        "  if n == 0 then 7 else Lib.moduloZero (n - 1) (ignored % 0)\n",
        "public partial def Lib.moduloOne (n ignored : Nat) : Nat :=\n",
        "  if n == 0 then 7 else Lib.moduloOne (n - 1) (ignored % 1)\n",
        "public partial def Lib.maskZero (n ignored : Nat) : Nat :=\n",
        "  if n == 0 then 7 else Lib.maskZero (n - 1) (ignored &&& 0)\n",
        "public partial def Lib.orZero (n ignored : Nat) : Nat :=\n",
        "  if n == 0 then 7 else Lib.orZero (n - 1) (ignored ||| 0)\n",
        "public partial def Lib.xorZero (n ignored : Nat) : Nat :=\n",
        "  if n == 0 then 7 else Lib.xorZero (n - 1) (ignored ^^^ 0)\n",
        "public partial def Lib.leftZero (n ignored : Nat) : Nat :=\n",
        "  if n == 0 then 7 else Lib.leftZero (n - 1) (ignored <<< 0)\n",
        "public partial def Lib.rightZero (n ignored : Nat) : Nat :=\n",
        "  if n == 0 then 7 else Lib.rightZero (n - 1) (ignored >>> 0)\n",
        "public partial def Lib.foldShift127 (n ignored : Nat) : Nat :=\n",
        "  if n == 0 then 7 else Lib.foldShift127 (n - 1) (Nat.shiftLeft 1 127)\n",
        "public partial def Lib.carryChoice (n : Nat) (value : Lib.Choice) : Lib.Choice :=\n",
        "  if n == 0 then value else Lib.carryChoice (n - 1) value\n",
        "public partial def Lib.resetChoice (n : Nat) (value : Lib.Choice) : Lib.Choice :=\n",
        "  if n == 0 then value else Lib.resetChoice (n - 1) Lib.Choice.third\n",
        "public partial def Lib.dropChoice (n : Nat) (ignored : Lib.Choice) : Nat :=\n",
        "  if n == 0 then 7 else Lib.dropChoice (n - 1) ignored\n",
        "public partial def Lib.dropSingle (n : Nat) (ignored : Lib.Single) : Nat :=\n",
        "  if n == 0 then 7 else Lib.dropSingle (n - 1) ignored\n",
    );
    package.write("Lib/Top.lean", source);
    let binary = package.0.join("native-bin/lake");
    std::fs::create_dir_all(binary.parent().unwrap()).unwrap();
    executable::copy_executable(Path::new(env!("CARGO_BIN_EXE_lake")), &binary);
    let build = || {
        Command::new(&binary)
            .arg("--dir")
            .arg(&package.0)
            .args(["--json", "build", "+Lib.Top:ir"])
            .env("LEAN_PATH", &lib)
            .env("FLN_IMPORT_REUSE_DIR", package.0.join(".records"))
            .output()
            .unwrap()
    };
    let report = success(&build());
    assert!(report.contains("\"executable_modules\":1"), "{report}");
    let artifact = package.artifact("Lib.Top");
    let ir_path = artifact.with_extension("ir");
    let bytes = std::fs::read(&ir_path).unwrap();
    let view = fln_olean::region::OleanView::parse(&bytes).unwrap();
    let blocks = view
        .extension_payloads(fln_olean::region::WalkBudget::default(), 16 << 20)
        .unwrap();
    let ir = fln_olean::ir::decode_ir(&blocks, Default::default()).unwrap();
    let mut users = std::collections::BTreeSet::new();
    for declaration in &ir.decls {
        assert!(
            !declaration
                .name()
                .to_display_string()
                .contains("_unsafe_rec")
        );
        if matches!(declaration, fln_olean::ir::IrDecl::Function { .. }) {
            users.insert(emitted_ir_name_key(declaration.name()));
        }
    }
    for entry in [
        "Lib.structuralCount",
        "Lib.structuralAdd",
        "Lib.partialCount",
        "Lib.partialCountLt",
        "Lib.partialCountLe",
        "Lib.textCount",
        "Lib.truthCount",
        "Lib.flagNat",
        "Lib.flagText",
        "Lib.flagBool",
        "Lib.stringSpin",
        "Lib.spin",
        "Lib.accumulate",
        "Lib.dropSecond",
        "Lib.swap",
        "Lib.flags",
        "Lib.dropText",
        "Lib.identityArg",
        "Lib.changedArg",
        "Lib.erasedProduct",
        "Lib.subSelf",
        "Lib.eqSelf",
        "Lib.leSelf",
        "Lib.branchFact",
        "Lib.identityBool",
        "Lib.spinBoth",
        "Lib.divide",
        "Lib.remainder",
        "Lib.mask",
        "Lib.bitsOr",
        "Lib.bitsXor",
        "Lib.shiftLeft",
        "Lib.shiftRight",
        "Lib.divideIdentity",
        "Lib.divideZero",
        "Lib.divideWidePower",
        "Lib.divideWideOther",
        "Lib.moduloZero",
        "Lib.moduloOne",
        "Lib.maskZero",
        "Lib.orZero",
        "Lib.xorZero",
        "Lib.leftZero",
        "Lib.rightZero",
        "Lib.foldShift127",
        "Lib.carryChoice",
        "Lib.resetChoice",
        "Lib.dropChoice",
        "Lib.dropSingle",
    ] {
        assert!(
            ir.decls
                .iter()
                .any(|declaration| declaration.name().to_display_string() == entry)
        );
    }
    assert!(ir.initializers.is_empty());

    // Independently compile the same source with the pin. Reduced entries are
    // part of the calling convention, including simplifications before
    // reduceArity, changed/permuted self arguments and the no-used-slot case.
    // Comparing emitted signatures catches a guessed mask even when a normal
    // source consumer could inline a logical body and conceal the discrepancy.
    // Both compilers receive the exact same checked imports. Notation alone
    // supplies no String inhabitant for these partial result types; the pinned
    // Bootstrap module owns that instance.
    package.write("ReferenceMasks.lean", source);
    let reference_output = Command::new(&reference)
        .args(["-o", "ReferenceMasks.olean", "ReferenceMasks.lean"])
        .current_dir(&package.0)
        .env("LEAN_PATH", &lib)
        .output()
        .unwrap();
    assert!(reference_output.status.success(), "{reference_output:?}");
    let reference_bytes = std::fs::read(package.0.join("ReferenceMasks.ir")).unwrap();
    let reference_sig_path = package.0.join("ReferenceMasks.ir.sig");
    let reference_sig_bytes = reference_sig_path
        .is_file()
        .then(|| std::fs::read(&reference_sig_path).unwrap());
    let reference_view = match &reference_sig_bytes {
        Some(sig) => fln_olean::region::OleanView::parse_with_dependencies(
            &reference_bytes,
            &[sig.as_slice()],
        ),
        None => fln_olean::region::OleanView::parse(&reference_bytes),
    }
    .unwrap();
    let reference_blocks = reference_view
        .extension_payloads(fln_olean::region::WalkBudget::default(), 16 << 20)
        .unwrap();
    let reference_ir = fln_olean::ir::decode_ir(&reference_blocks, Default::default()).unwrap();
    let signature = |module: &fln_olean::ir::IrModule, label: &str| {
        module
            .decls
            .iter()
            .find_map(|declaration| match declaration {
                fln_olean::ir::IrDecl::Function {
                    name,
                    params,
                    result,
                    ..
                } if name.to_display_string() == label => Some((
                    params
                        .iter()
                        .map(|param| (param.ty.clone(), param.borrow))
                        .collect::<Vec<_>>(),
                    result.clone(),
                )),
                _ => None,
            })
    };
    for label in [
        "Lib.accumulate",
        "Lib.dropSecond",
        "Lib.swap",
        "Lib.flags",
        "Lib.dropText",
        "Lib.identityArg",
        "Lib.changedArg",
        "Lib.erasedProduct",
        "Lib.subSelf",
        "Lib.eqSelf",
        "Lib.leSelf",
        "Lib.branchFact",
        "Lib.identityBool",
        "Lib.spinBoth",
        "Lib.divide",
        "Lib.remainder",
        "Lib.mask",
        "Lib.bitsOr",
        "Lib.bitsXor",
        "Lib.shiftLeft",
        "Lib.shiftRight",
        "Lib.divideIdentity",
        "Lib.divideZero",
        "Lib.divideWidePower",
        "Lib.divideWideOther",
        "Lib.moduloZero",
        "Lib.moduloOne",
        "Lib.maskZero",
        "Lib.orZero",
        "Lib.xorZero",
        "Lib.leftZero",
        "Lib.rightZero",
        "Lib.foldShift127",
        "Lib.carryChoice",
        "Lib.resetChoice",
        "Lib.dropChoice",
        "Lib.dropSingle",
    ] {
        assert!(signature(&reference_ir, label).is_some(), "{label}");
        for suffix in ["", "._redArg", "._boxed", "._redArg._boxed"] {
            let entry = format!("{label}{suffix}");
            assert_eq!(
                signature(&ir, &entry),
                signature(&reference_ir, &entry),
                "source ABI for {entry} differs from the pin"
            );
        }
    }
    let warm = success(&build());
    assert!(warm.contains("\"modules_cached\":1"), "{warm}");
    assert!(warm.contains("\"module_elaborations\":0"), "{warm}");
    assert_eq!(std::fs::read(&ir_path).unwrap(), bytes);

    // The pin compiles downstream calls against the native logical artifacts
    // and executes their emitted IR, including a partial opaque interface.
    package.write(
        "UseRecursive.lean",
        concat!(
            "import Lib.Top\n",
            "#eval Lib.structuralCount 0\n",
            "#eval Lib.structuralCount 12\n",
            "#eval Lib.structuralAdd 0\n",
            "#eval Lib.structuralAdd 7\n",
            "#eval Lib.structuralAdd 21\n",
            "#eval Lib.partialCount 0\n",
            "#eval Lib.partialCount 12\n",
            "#eval Lib.partialCountLt 0\n",
            "#eval Lib.partialCountLt 12\n",
            "#eval Lib.partialCountLe 0\n",
            "#eval Lib.partialCountLe 12\n",
            "#eval Lib.textCount 0\n",
            "#eval Lib.textCount 12\n",
            "#eval Lib.truthCount 0\n",
            "#eval Lib.truthCount 12\n",
            "#eval Lib.flagNat false\n",
            "#eval Lib.flagNat true\n",
            "#eval Lib.flagText false\n",
            "#eval Lib.flagText true\n",
            "#eval Lib.flagBool false\n",
            "#eval Lib.flagBool true\n",
            "#eval Lib.accumulate 7 28\n",
            "#eval Lib.dropSecond 12 999\n",
            "#eval Lib.swap 7 11 42\n",
            "#eval Lib.swap 8 11 42\n",
            "#eval Lib.flags 12 false true\n",
            "#eval Lib.flags 12 true false\n",
            "#eval Lib.dropText 12 \"unused heap argument\"\n",
            "#eval Lib.identityArg 12 999\n",
            "#eval Lib.changedArg 12 999\n",
            "#eval Lib.erasedProduct 12 999\n",
            "#eval Lib.subSelf 12 999\n",
            "#eval Lib.eqSelf 42 999\n",
            "#eval Lib.leSelf 42 999\n",
            "#eval Lib.branchFact 42 false\n",
            "#eval Lib.identityBool 12 false\n",
        ),
    );
    let search = package.0.join(".lake/build/lib/lean");
    let consume = |path: &str| {
        Command::new(&reference)
            .arg(package.0.join(path))
            .env("LEAN_PATH", &search)
            .output()
            .unwrap()
    };
    let pinned = consume("UseRecursive.lean");
    assert!(pinned.status.success(), "{pinned:?}");
    assert!(pinned.stderr.is_empty(), "{pinned:?}");
    assert_eq!(
        std::str::from_utf8(&pinned.stdout).unwrap(),
        "42\n42\n0\n14\n42\n42\n42\n7\n7\n9\n9\n\"done\"\n\"done\"\ntrue\ntrue\n23\n23\n\"flag\"\n\"flag\"\ntrue\ntrue\n42\n7\n42\n11\nfalse\ntrue\n7\n7\n7\n7\n7\n42\n42\n42\n7\n"
    );

    package.write("RuntimeRecursive.lean", concat!(
        "import Lean\n",
        "unsafe def main : IO Unit := do\n",
        "  Lean.enableInitializersExecution\n",
        "  let env ← Lean.importModules #[{ module := `Lib.Top, isMeta := true }] {} (loadExts := true)\n",
        "  for entry in #[`Lib.structuralCount, `Lib.structuralAdd, `Lib.partialCount, `Lib.partialCountLt, `Lib.partialCountLe] do\n",
        "    match env.evalConst (Nat → Nat) {} entry (checkMeta := false) with\n",
        "    | .ok run => for n in [0, 7, 21] do IO.println (run n)\n",
        "    | .error message => throw (IO.userError message)\n",
        "  match env.evalConst (Nat → String) {} `Lib.textCount (checkMeta := false) with\n",
        "  | .ok run => for n in [0, 12] do IO.println (run n)\n",
        "  | .error message => throw (IO.userError message)\n",
        "  match env.evalConst (Nat → Bool) {} `Lib.truthCount (checkMeta := false) with\n",
        "  | .ok run => for n in [0, 12] do IO.println (run n)\n",
        "  | .error message => throw (IO.userError message)\n",
        "  match env.evalConst (Bool → Nat) {} `Lib.flagNat (checkMeta := false) with\n",
        "  | .ok run => for b in [false, true] do IO.println (run b)\n",
        "  | .error message => throw (IO.userError message)\n",
        "  match env.evalConst (Bool → String) {} `Lib.flagText (checkMeta := false) with\n",
        "  | .ok run => for b in [false, true] do IO.println (run b)\n",
        "  | .error message => throw (IO.userError message)\n",
        "  match env.evalConst (Bool → Bool) {} `Lib.flagBool (checkMeta := false) with\n",
        "  | .ok run => for b in [false, true] do IO.println (run b)\n",
        "  | .error message => throw (IO.userError message)\n",
        "  match env.evalConst (Nat → Nat → Nat) {} `Lib.accumulate (checkMeta := false) with\n",
        "  | .ok run => IO.println (run 7 28)\n",
        "  | .error message => throw (IO.userError message)\n",
        "  for entry in #[`Lib.dropSecond, `Lib.identityArg, `Lib.changedArg, `Lib.erasedProduct, `Lib.subSelf] do\n",
        "    match env.evalConst (Nat → Nat → Nat) {} entry (checkMeta := false) with\n",
        "    | .ok run => IO.println (run 12 999)\n",
        "    | .error message => throw (IO.userError message)\n",
        "  match env.evalConst (Nat → Nat → Nat → Nat) {} `Lib.swap (checkMeta := false) with\n",
        "  | .ok run => IO.println (run 7 11 42); IO.println (run 8 11 42)\n",
        "  | .error message => throw (IO.userError message)\n",
        "  match env.evalConst (Nat → Bool → Bool → Bool) {} `Lib.flags (checkMeta := false) with\n",
        "  | .ok run => IO.println (run 12 false true); IO.println (run 12 true false)\n",
        "  | .error message => throw (IO.userError message)\n",
        "  match env.evalConst (Nat → String → Nat) {} `Lib.dropText (checkMeta := false) with\n",
        "  | .ok run => IO.println (run 12 \"unused heap argument\")\n",
        "  | .error message => throw (IO.userError message)\n",
        "  for entry in #[`Lib.dropSecond._redArg, `Lib.identityArg._redArg, `Lib.erasedProduct._redArg, `Lib.identityBool._redArg] do\n",
        "    match env.evalConst (Nat → Nat) {} entry (checkMeta := false) with\n",
        "    | .ok run => IO.println (run 12)\n",
        "    | .error message => throw (IO.userError message)\n",
        "  match env.evalConst (Nat → Bool → Bool) {} `Lib.flags._redArg (checkMeta := false) with\n",
        "  | .ok run => IO.println (run 12 false); IO.println (run 12 true)\n",
        "  | .error message => throw (IO.userError message)\n",
    ));
    let runtime = || {
        Command::new(&reference)
            .args(["--run", "RuntimeRecursive.lean"])
            .current_dir(&package.0)
            .env("LEAN_PATH", &search)
            .output()
            .unwrap()
    };
    let pinned = runtime();
    assert!(pinned.status.success(), "{pinned:?}");
    assert_eq!(
        std::str::from_utf8(&pinned.stdout).unwrap(),
        "42\n42\n42\n0\n14\n42\n42\n42\n42\n7\n7\n7\n9\n9\n9\ndone\ndone\ntrue\ntrue\n23\n23\nflag\nflag\ntrue\ntrue\n42\n7\n7\n7\n7\n7\n42\n11\nfalse\ntrue\n7\n7\n7\n7\n7\nfalse\ntrue\n"
    );

    // Resolve executable entries dynamically so logical-body inlining cannot
    // hide a broken enum result, source wrapper, or reduced calling convention.
    // The singleton's tagged carrier differs from a multi-constructor UInt8.
    package.write("RuntimeEnumRecursive.lean", concat!(
        "import Lean\nimport Lib.Top\n",
        "def ordinal : Lib.Choice → Nat\n",
        "  | .first => 0 | .second => 1 | .third => 2\n",
        "unsafe def main : IO Unit := do\n",
        "  Lean.enableInitializersExecution\n",
        "  let env ← Lean.importModules #[{ module := `Lib.Top, isMeta := true }] {} (loadExts := true)\n",
        "  for entry in #[`Lib.carryChoice, `Lib.resetChoice] do\n",
        "    match env.evalConst (Nat → Lib.Choice → Lib.Choice) {} entry (checkMeta := false) with\n",
        "    | .ok run =>\n",
        "      for n in [0, 12] do\n",
        "        for value in [Lib.Choice.first, Lib.Choice.second, Lib.Choice.third] do\n",
        "          IO.println (ordinal (run n value))\n",
        "    | .error message => throw (IO.userError message)\n",
        "  match env.evalConst (Nat → Lib.Choice → Nat) {} `Lib.dropChoice (checkMeta := false) with\n",
        "  | .ok run => IO.println (run 12 Lib.Choice.third)\n",
        "  | .error message => throw (IO.userError message)\n",
        "  match env.evalConst (Nat → Lib.Single → Nat) {} `Lib.dropSingle (checkMeta := false) with\n",
        "  | .ok run => IO.println (run 12 Lib.Single.only)\n",
        "  | .error message => throw (IO.userError message)\n",
        "  for entry in #[`Lib.dropChoice._redArg, `Lib.dropSingle._redArg] do\n",
        "    match env.evalConst (Nat → Nat) {} entry (checkMeta := false) with\n",
        "    | .ok run => IO.println (run 12)\n",
        "    | .error message => throw (IO.userError message)\n",
    ));
    let enums = Command::new(&reference)
        .args(["--run", "RuntimeEnumRecursive.lean"])
        .current_dir(&package.0)
        .env("LEAN_PATH", &search)
        .output()
        .unwrap();
    assert!(enums.status.success(), "{enums:?}");
    assert!(enums.stderr.is_empty(), "{enums:?}");
    assert_eq!(
        std::str::from_utf8(&enums.stdout).unwrap(),
        "0\n1\n2\n0\n1\n2\n0\n1\n2\n2\n2\n2\n7\n7\n7\n7\n"
    );

    // Dynamic lookup forces execution of our physical IR, including borrowed
    // native operands and bignum results. A closed #eval could conceal these
    // paths through source-body inlining. Nat.div and Nat.mod intentionally
    // differ at zero, and these operands cross two machine-word boundaries.
    package.write("RuntimeArithmetic.lean", concat!(
        "import Lean\n",
        "unsafe def main : IO Unit := do\n",
        "  Lean.enableInitializersExecution\n",
        "  let env ← Lean.importModules #[{ module := `Lib.Top, isMeta := true }] {} (loadExts := true)\n",
        "  let value : Nat := 340282366920938463463374607431768211498\n",
        "  for (entry, operand) in [(`Lib.divide, 2), (`Lib.divide, 0), (`Lib.divide, 18446744073709551617), (`Lib.remainder, 0), (`Lib.remainder, 18446744073709551617), (`Lib.mask, 255), (`Lib.bitsOr, 5), (`Lib.bitsXor, 42), (`Lib.shiftLeft, 65), (`Lib.shiftRight, 65)] do\n",
        "    match env.evalConst (Nat → Nat → Nat → Nat) {} entry (checkMeta := false) with\n",
        "    | .ok run => IO.println (run 1 value operand)\n",
        "    | .error message => throw (IO.userError message)\n",
        "  for entry in #[`Lib.divideIdentity, `Lib.divideZero, `Lib.divideWidePower, `Lib.divideWideOther, `Lib.moduloZero, `Lib.moduloOne, `Lib.maskZero, `Lib.orZero, `Lib.xorZero, `Lib.leftZero, `Lib.rightZero, `Lib.foldShift127] do\n",
        "    match env.evalConst (Nat → Nat → Nat) {} entry (checkMeta := false) with\n",
        "    | .ok run => IO.println (run 3 value)\n",
        "    | .error message => throw (IO.userError message)\n",
        "  for entry in #[`Lib.divideIdentity._redArg, `Lib.maskZero._redArg, `Lib.orZero._redArg, `Lib.xorZero._redArg, `Lib.leftZero._redArg, `Lib.rightZero._redArg, `Lib.foldShift127._redArg] do\n",
        "    match env.evalConst (Nat → Nat) {} entry (checkMeta := false) with\n",
        "    | .ok run => IO.println (run 3)\n",
        "    | .error message => throw (IO.userError message)\n",
    ));
    let arithmetic = Command::new(&reference)
        .args(["--run", "RuntimeArithmetic.lean"])
        .current_dir(&package.0)
        .env("LEAN_PATH", &search)
        .output()
        .unwrap();
    assert!(arithmetic.status.success(), "{arithmetic:?}");
    assert!(arithmetic.stderr.is_empty(), "{arithmetic:?}");
    assert_eq!(
        std::str::from_utf8(&arithmetic.stdout).unwrap(),
        concat!(
            "170141183460469231731687303715884105749\n0\n18446744073709551615\n",
            "340282366920938463463374607431768211498\n43\n42\n",
            "340282366920938463463374607431768211503\n",
            "340282366920938463463374607431768211456\n",
            "12554203470773361527671578846415332833754237391119671361536\n9223372036854775808\n",
            "7\n7\n7\n7\n7\n7\n7\n7\n7\n7\n7\n7\n",
            "7\n7\n7\n7\n7\n7\n7\n",
        )
    );

    if let Some(partition) = emitted_ir_partition() {
        let run = |entry: &str, argument: u64, fuel: Option<u64>| {
            let mut command = Command::new(env!("CARGO_BIN_EXE_fln"));
            command
                .args(["ir", "run", "--json", "--entry", entry, "--partition"])
                .arg(&partition)
                .arg("--nat")
                .arg(argument.to_string())
                .arg(&ir_path);
            for user in &users {
                command.arg("--user-key").arg(user);
            }
            if let Some(fuel) = fuel {
                command.arg("--fln-max-steps").arg(fuel.to_string());
            }
            command.output().unwrap()
        };
        for (entry, argument, expected) in [
            ("Lib.structuralCount", 0, 42),
            ("Lib.structuralCount", 12, 42),
            ("Lib.structuralAdd", 0, 0),
            ("Lib.structuralAdd", 7, 14),
            ("Lib.structuralAdd", 21, 42),
            ("Lib.partialCount", 0, 42),
            ("Lib.partialCount", 12, 42),
            ("Lib.partialCountLt", 0, 7),
            ("Lib.partialCountLt", 12, 7),
            ("Lib.partialCountLe", 0, 9),
            ("Lib.partialCountLe", 12, 9),
            ("Lib.truthCount", 0, 1),
            ("Lib.truthCount", 12, 1),
        ] {
            let output = run(entry, argument, None);
            let report = success(&output);
            assert!(
                report.contains(&format!("\"value\":{expected},")),
                "{entry} {argument}: {report}"
            );
        }
        for argument in [0, 12] {
            let report = success(&run("Lib.textCount", argument, None));
            assert!(
                report.contains("\"value\":\"done\","),
                "textCount {argument}: {report}"
            );
        }
        let exhausted = run("Lib.spin", 21, Some(64));
        assert_eq!(exhausted.status.code(), Some(3), "{exhausted:?}");
        assert!(exhausted.stdout.is_empty(), "{exhausted:?}");
        let report = String::from_utf8(exhausted.stderr).unwrap();
        assert!(report.contains("\"outcome\":\"inconclusive\""), "{report}");
        assert!(report.contains("\"value\":null"), "{report}");
    }

    // Exporting code must not expose the arbitrary inhabitant stored in a
    // partial opaque or make its computation available to proof reduction.
    package.write(
        "OpaqueRecursive.lean",
        "prelude\nimport Lib.Top\ntheorem opaqueValue : Lib.partialCount 0 = 42 := Eq.refl (Lib.partialCount 0)\n",
    );
    assert!(!consume("OpaqueRecursive.lean").status.success());
    let check_proof = |path: &str| {
        Command::new(env!("CARGO_BIN_EXE_fln"))
            .args(["check-source", "--json"])
            .arg(package.0.join(path))
            .env(
                "LEAN_PATH",
                std::env::join_paths([search.as_path(), lib.as_path()]).unwrap(),
            )
            .env("FLN_IMPORT_REUSE_DIR", package.0.join(".records"))
            .output()
            .unwrap()
    };
    let rejected = check_proof("OpaqueRecursive.lean");
    assert_eq!(rejected.status.code(), Some(1), "{rejected:?}");
    package.write("ReflexiveRecursive.lean", "prelude\nimport Lib.Top\ntheorem opaqueRefl : Lib.partialCount 0 = Lib.partialCount 0 := Eq.refl (Lib.partialCount 0)\n");
    assert!(consume("ReflexiveRecursive.lean").status.success());
    let accepted = check_proof("ReflexiveRecursive.lean");
    assert!(accepted.status.success(), "{accepted:?}");

    let previous = family_bytes(&package, "Lib.Top");
    let snapshot = package.0.join(".lake/build/fln-build.snapshot");
    let previous_snapshot = std::fs::read(&snapshot).unwrap();
    for (unsupported, reason) in [
        (
            "public unsafe opaque Lib.unchecked : Nat := 9\n",
            "unsafe or partial source export",
        ),
        (
            "public partial def Lib.higherOrder (f : Nat → Nat) (n : Nat) : Nat := Lib.higherOrder f n\n",
            "recursive source exports require closed primitive or fieldless-enum signatures",
        ),
        (
            "public inductive Lib.Payload where | wrap (n : Nat)\npublic partial def Lib.payload (n : Nat) (value : Lib.Payload) : Lib.Payload := if n == 0 then value else Lib.payload (n - 1) value\n",
            "recursive source exports require closed primitive or fieldless-enum signatures",
        ),
        (
            "public partial def Lib.unknownOperation (n ignored : Nat) : Nat := if n == 0 then 7 else Lib.unknownOperation (n - 1) (Nat.pred ignored)\n",
            "recursive source operation",
        ),
        (
            "public partial def Lib.literalBeq (n x : Nat) : Nat := if Nat.beq 0 0 then n else Lib.literalBeq x n\n",
            "recursive source literal comparison",
        ),
        (
            "public partial def Lib.literalBle (n x : Nat) : Nat := if Nat.ble 0 0 then n else Lib.literalBle x n\n",
            "recursive source literal comparison",
        ),
        (
            "public partial def Lib.literalDictionary (n x : Nat) : Nat := if 0 == 0 then n else Lib.literalDictionary x n\n",
            "recursive source literal comparison",
        ),
    ] {
        package.write("Lib/Top.lean", format!("{source}{unsupported}"));
        let refused = unsupported_failure(&build());
        assert!(refused.contains(reason), "{refused}");
        assert_eq!(family_bytes(&package, "Lib.Top"), previous);
        assert_eq!(std::fs::read(&ir_path).unwrap(), bytes);
        assert_eq!(std::fs::read(&snapshot).unwrap(), previous_snapshot);
    }
    package.write("Lib/Top.lean", source);
    success(&build());
    assert_eq!(std::fs::read(&ir_path).unwrap(), bytes);
}

fn success(output: &Output) -> String {
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    String::from_utf8(output.stdout.clone()).unwrap()
}
fn failure(output: &Output) -> String {
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    String::from_utf8(output.stderr.clone()).unwrap()
}
fn unsupported_failure(output: &Output) -> String {
    assert_eq!(output.status.code(), Some(5), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    String::from_utf8(output.stderr.clone()).unwrap()
}
fn inspect(path: &Path) -> String {
    success(
        &Command::new(env!("CARGO_BIN_EXE_fln"))
            .args(["olean", "inspect", "--constants"])
            .arg(path)
            .output()
            .unwrap(),
    )
}

fn emitted_ir_partition() -> Option<PathBuf> {
    if let Some(path) = std::env::var_os("FLN_BUILTIN_PARTITION") {
        let path = PathBuf::from(path);
        assert!(
            path.is_file(),
            "explicit IR partition is absent: {}",
            path.display()
        );
        return Some(path);
    }
    let path = fln_core::checked_workspace_root!().join("contracts/builtin_partition.tsv");
    if path.is_file() {
        Some(path)
    } else {
        eprintln!(
            "SKIP: native execution of emitted IR requires the pinned partition at {}; pinned Reference consumers still run",
            path.display(),
        );
        None
    }
}

fn emitted_ir_name_key(name: &fln::Name) -> String {
    let mut components = Vec::new();
    let mut cursor = name.clone();
    while !cursor.is_anonymous() {
        components.push(match cursor.leaf_view() {
            fln::LeafView::Str(part) => {
                // These compiler-generated fixture names are printable ASCII;
                // their debug strings therefore use JSON-compatible quoting.
                assert!(part.is_ascii() && !part.bytes().any(|byte| byte.is_ascii_control()));
                format!("/s{part:?}")
            }
            fln::LeafView::Num(part) => format!("/n{part}"),
            fln::LeafView::Anonymous => unreachable!("the loop excludes anonymous names"),
        });
        cursor = cursor.parent();
    }
    let key = format!("a{}", components.into_iter().rev().collect::<String>());
    assert_eq!(
        fln::imported_ir::parse_name_key(&key, 16 * 1024, 128).unwrap(),
        *name,
    );
    key
}

fn library() -> Package {
    let package = Package::new(CONFIG);
    package.write("Lib/Base.lean", BASE);
    package.write("Lib/Top.lean", TOP);
    package
}

fn module_library() -> Package {
    let package = Package::new(CONFIG);
    package.write("Lib/Base.lean", MODULE_BASE);
    package.write("Lib/Top.lean", MODULE_TOP);
    package
}

fn file_target_command(package: &Package, cwd: &Path, command: &str, targets: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_lake"))
        .current_dir(cwd)
        .arg("--dir")
        .arg(&package.0)
        .args(["--json", command])
        .args(targets)
        .env("LEAN_PATH", package.0.join("no-imports"))
        .env("FLN_IMPORT_REUSE_DIR", package.0.join(".records"))
        .output()
        .unwrap()
}

#[test]
fn source_file_facets_use_configured_directories_and_publish_importable_products() {
    let package = Package::new(concat!(
        "name = \"path-build\"\nsrcDir = \"source\"\nbuildDir = \"out\"\n",
        "[[lean_lib]]\nname = \"Library\"\nroots = [\"Lib\"]\nsrcDir = \"logical\"\n",
    ));
    package.write(
        "source/logical/Lib/Base.lean",
        "prelude\ntheorem Lib.identity (P : Prop) (h : P) : P := h\n",
    );
    package.write(
        "source/logical/Lib/Top.lean",
        "prelude\nimport Lib.Base\ntheorem Lib.again (P : Prop) (h : P) : P := Lib.identity P h\n",
    );
    let target = "./source/logical/Lib/Top.lean:ilean";
    let report = success(&file_target_command(
        &package,
        &package.0,
        "build",
        &[target],
    ));
    assert!(report.contains("\"modules_built\":2"), "{report}");
    assert!(report.contains("\"metadata_modules\":2"), "{report}");
    let directory = package.0.join("out/lib/lean");
    let artifact = directory.join("Lib/Top.olean");
    let metadata_path = artifact.with_extension("ilean");
    let original = std::fs::read(&artifact).unwrap();
    let metadata = std::fs::read(&metadata_path).unwrap();
    assert!(inspect(&artifact).contains("Lib.again"));
    assert!(directory.join("Lib/Base.olean").is_file());
    assert_eq!(
        fln::decode_ilean(&metadata, fln::IleanBudget::default())
            .unwrap()
            .module,
        "Lib.Top",
    );
    let absolute = format!(
        "{}:ilean",
        package.0.join("source/logical/Lib/Top.lean").display()
    );
    let warm = success(&package.build(&[&absolute]));
    assert!(warm.contains("\"modules_cached\":2"), "{warm}");
    assert_eq!(std::fs::read(&artifact).unwrap(), original);
    assert_eq!(std::fs::read(&metadata_path).unwrap(), metadata);
    // All three selectors name one checked module, not three separately
    // reconstructed source worlds. Query order and duplicates are retained.
    let query = success(&file_target_command(
        &package,
        &package.0,
        "query",
        &[target, "/+Lib.Top:ilean", "@/+Lib.Top:ilean"],
    ));
    let lines: Vec<_> = query.lines().collect();
    assert_eq!(lines.len(), 3, "{query}");
    assert!(lines.iter().all(|line| *line == lines[0]), "{query}");
    assert!(
        query.contains(&metadata_path.display().to_string()),
        "{query}"
    );

    package.write(
        "Consumer.lean",
        "prelude\nimport Lib.Top\ntheorem downstream (P : Prop) (h : P) : P := Lib.again P h\n",
    );
    let mut consumers = vec![PathBuf::from(env!("CARGO_BIN_EXE_lean"))];
    if let Some(reference) = pinned_family_reference() {
        consumers.push(reference);
    }
    for binary in consumers {
        let output = Command::new(&binary)
            .current_dir(&package.0)
            .arg("Consumer.lean")
            .env("LEAN_PATH", &directory)
            .env("FLN_IMPORT_REUSE_DIR", package.0.join(".consumer-records"))
            .output()
            .unwrap();
        assert!(output.status.success(), "{}: {output:?}", binary.display());
        assert!(output.stderr.is_empty(), "{output:?}");
    }
}

#[test]
fn source_file_ir_facets_use_the_same_tripartite_checked_artifact_pipeline() {
    let package = module_library();
    let targets = ["Lib/Top.lean:ir", "Lib/Top.lean:ilean"];
    let report = success(&file_target_command(
        &package, &package.0, "build", &targets,
    ));
    assert!(report.contains("\"executable_modules\":2"), "{report}");
    let mut originals = Vec::new();
    for module in ["Lib.Base", "Lib.Top"] {
        let artifact = package.artifact(module);
        originals.push(family_bytes(&package, module));
        let ir = std::fs::read(artifact.with_extension("ir")).unwrap();
        let view = fln_olean::region::OleanView::parse(&ir).unwrap();
        let blocks = view
            .extension_payloads(fln_olean::region::WalkBudget::default(), 16 << 20)
            .unwrap();
        let decoded =
            fln_olean::ir::decode_ir(&blocks, fln_olean::ir::IrDecodeLimits::default()).unwrap();
        if module == "Lib.Base" {
            assert!(
                !decoded.decls.is_empty(),
                "the data/identity module must emit code"
            );
        }
        assert!(artifact.with_extension("ilean").is_file());
    }
    let warm = success(&package.build(&["+Lib.Top:ir", "+Lib.Top:ilean"]));
    assert!(warm.contains("\"modules_cached\":2"), "{warm}");
    for (module, original) in ["Lib.Base", "Lib.Top"].into_iter().zip(originals) {
        assert_eq!(family_bytes(&package, module), original);
    }
}

#[test]
fn overlapping_ir_targets_preserve_the_single_root_family_across_edits() {
    let package = module_library();
    let products = || {
        let mut files = Vec::new();
        for name in ["Lib.Base", "Lib.Top"] {
            for suffix in ["olean", "olean.server", "olean.private", "ir", "ir.sig"] {
                files.push(std::fs::read(package.artifact(name).with_extension(suffix)).unwrap());
            }
        }
        files
    };
    success(&package.build(&["+Lib.Top:ir"]));
    let before = products();
    let warm = success(&package.build(&["+Lib.Base:ir", "+Lib.Top:ir"]));
    assert!(warm.contains("\"module_checks_reused\":1"), "{warm}");
    assert!(warm.contains("\"modules_cached\":2"), "{warm}");
    assert_eq!(products(), before);
    package.write("Lib/Base.lean", MODULE_BASE.replace("identity", "renamed"));
    let changed = success(&package.build(&["+Lib.Top:ir", "+Lib.Base:ir"]));
    assert!(changed.contains("\"module_elaborations\":2"), "{changed}");
    let after = products();
    assert_ne!(after[3], before[3]);
    success(&package.build(&["+Lib.Top:ir"]));
    assert_eq!(products(), after);
}

#[test]
fn switching_facets_rebuilds_installed_companions_across_source_edits() {
    let package = module_library();
    let base = package.artifact("Lib.Base");
    let top = package.artifact("Lib.Top");
    success(&package.build(&["+Lib.Top:ir"]));
    let old_ir = std::fs::read(base.with_extension("ir")).unwrap();
    let old_olean = std::fs::read(&base).unwrap();

    // Query returns just the selected path while preserving both IR artifacts.
    let query = success(&file_target_command(
        &package,
        &package.0,
        "query",
        &["+Lib.Top:ilean"],
    ));
    assert_eq!(
        query.trim(),
        format!("\"{}\"", top.with_extension("ilean").display())
    );
    assert_eq!(std::fs::read(base.with_extension("ir")).unwrap(), old_ir);

    // A changed dependency introduces a new local import. The retained IR and
    // metadata now need that module too, despite requesting only the root olean.
    package.write(
        "Lib/New.lean",
        "module\nprelude\npublic theorem witness (P : Prop) (h : P) : P := h\n",
    );
    let changed = MODULE_BASE
        .replace(
            "module\nprelude\n",
            "module\nprelude\npublic import Lib.New\n",
        )
        .replace("def identity", "def renamedIdentity");
    package.write("Lib/Base.lean", changed);
    let report = success(&package.build(&["+Lib.Top:olean"]));
    assert!(report.contains("\"facet\":\"olean\""), "{report}");
    assert!(report.contains("\"executable_modules\":3"), "{report}");
    assert!(report.contains("\"metadata_modules\":3"), "{report}");
    assert_ne!(std::fs::read(&base).unwrap(), old_olean);
    let ir = std::fs::read(base.with_extension("ir")).unwrap();
    assert_ne!(ir, old_ir);
    let view = fln_olean::region::OleanView::parse(&ir).unwrap();
    let blocks = view
        .extension_payloads(Default::default(), 16 << 20)
        .unwrap();
    let decoded = fln_olean::ir::decode_ir(&blocks, Default::default()).unwrap();
    assert!(
        decoded
            .decls
            .iter()
            .any(|decl| decl.name().to_display_string() == "renamedIdentity")
    );
    let bytes = std::fs::read(base.with_extension("ilean")).unwrap();
    let metadata = fln::decode_ilean(&bytes, Default::default()).unwrap();
    assert!(metadata.decls.contains_key("renamedIdentity"));
    assert!(!metadata.decls.contains_key("identity"));
    for suffix in ["ir", "ilean", "olean"] {
        assert!(package.artifact("Lib.New").with_extension(suffix).is_file());
    }
}

#[test]
fn split_olean_selectors_build_and_query_the_checked_family() {
    let package = module_library();
    let report = success(&package.build(&["+Lib.Top:olean.private"]));
    assert!(report.contains("\"facet\":\"olean.private\""), "{report}");
    let targets = [
        "+Lib.Base:olean.server",
        "@/+Lib.Top:olean.private",
        "+Lib.Base:olean.server",
    ];
    let query = Command::new(env!("CARGO_BIN_EXE_lake"))
        .arg("--dir")
        .arg(&package.0)
        .arg("query")
        .args(targets)
        .env("LEAN_PATH", package.0.join("no-imports"))
        .env("FLN_IMPORT_REUSE_DIR", package.0.join(".records"))
        .output()
        .unwrap();
    let server = package
        .artifact("Lib.Base")
        .with_extension("olean.server")
        .canonicalize()
        .unwrap();
    let private = package
        .artifact("Lib.Top")
        .with_extension("olean.private")
        .canonicalize()
        .unwrap();
    assert_eq!(
        success(&query).lines().map(Path::new).collect::<Vec<_>>(),
        [server.as_path(), private.as_path(), server.as_path()]
    );
    let explain = || {
        success(
            &Command::new(env!("CARGO_BIN_EXE_fln"))
                .args(["build", "explain", "--json", "--dir"])
                .arg(&package.0)
                .arg("+Lib.Top:olean.private")
                .env("LEAN_PATH", package.0.join("no-imports"))
                .output()
                .unwrap(),
        )
    };
    let report = explain();
    assert!(
        report.contains("\"reference_decision\":\"up-to-date\""),
        "{report}"
    );
    std::fs::remove_file(&private).unwrap();
    let report = explain();
    assert!(
        report.contains("\"reference_decision\":\"rebuild\""),
        "{report}"
    );
    assert!(report.contains("Top.olean.private"), "{report}");
}

#[test]
fn ir_signature_facets_query_explain_and_repair_the_whole_ir_family() {
    let package = module_library();
    let top = package.artifact("Lib.Top");
    let sig = top.with_extension("ir.sig");
    let ir = top.with_extension("ir");
    let base = package.artifact("Lib.Base").with_extension("ir.sig");
    // A partial installation must also recover on an admission-only request.
    package.write(".lake/build/lib/lean/Lib/Top.ir.sig", b"stale");
    let repaired = success(&package.build(&["+Lib.Top:olean"]));
    assert!(repaired.contains("\"executable_modules\":2"), "{repaired}");
    let expected = std::fs::read(&sig).unwrap();
    assert!(fln_olean::region::OleanView::parse(&expected).is_ok());
    assert!(base.is_file() && ir.is_file());
    let target = "+Lib.Top:ir.sig";
    let explain = || {
        success(
            &Command::new(env!("CARGO_BIN_EXE_fln"))
                .args(["build", "explain", "--json", "--dir"])
                .arg(&package.0)
                .arg(target)
                .env("LEAN_PATH", package.0.join("no-imports"))
                .output()
                .unwrap(),
        )
    };
    std::fs::write(&sig, b"changed").unwrap();
    let changed = explain();
    // The pinned Lake trace reports an existing file as current even when
    // its bytes drift. Our snapshot also identifies the changed output.
    assert!(
        changed.contains("\"reference_decision\":\"up-to-date\""),
        "{changed}"
    );
    assert!(changed.contains("\"kind\":\"output\""), "{changed}");
    assert!(changed.contains("Top.ir.sig"), "{changed}");
    std::fs::rename(&sig, top.with_extension("ir.sig.retained")).unwrap();
    let missing = explain();
    assert!(
        missing.contains("\"reference_decision\":\"rebuild\""),
        "{missing}"
    );
    assert!(missing.contains("Top.ir.sig"), "{missing}");
    let warm = success(&package.build(&[target]));
    assert!(warm.contains("\"facet\":\"ir.sig\""), "{warm}");
    assert!(warm.contains("\"module_elaborations\":0"), "{warm}");
    assert_eq!(std::fs::read(&sig).unwrap(), expected);
    let fresh = explain();
    assert!(
        fresh.contains("\"reference_decision\":\"up-to-date\""),
        "{fresh}"
    );
    let query = success(&file_target_command(
        &package,
        &package.0,
        "query",
        &[
            target,
            "Lib/Top.lean:ir",
            "@checked/+Lib.Base:ir.sig",
            target,
        ],
    ));
    let expected = [&sig, &ir, &base, &sig].map(|p| format!("{:?}", p.canonicalize().unwrap()));
    assert_eq!(query.lines().collect::<Vec<_>>(), expected);
}

#[test]
fn split_facets_on_legacy_sources_never_return_stale_outputs_or_publish_other_targets() {
    let package = library();
    package.write("Lib/Other.lean", MODULE_BASE);
    for (command, suffix) in [
        ("build", "olean.server"),
        ("query", "olean.private"),
        ("query", "ir.sig"),
    ] {
        let stale = package.artifact("Lib.Top").with_extension(suffix);
        std::fs::create_dir_all(stale.parent().unwrap()).unwrap();
        std::fs::write(&stale, b"stale").unwrap();
        let error = file_target_command(
            &package,
            &package.0,
            command,
            &["+Lib.Other:olean", &format!("+Lib.Top:{suffix}")],
        );
        let error = failure(&error);
        assert!(
            error.contains("has no") && error.contains(suffix),
            "{error}"
        );
        assert_eq!(std::fs::read(stale).unwrap(), b"stale");
        assert!(!package.artifact("Lib.Other").exists());
        assert!(!package.artifact("Lib.Top").exists());
        assert!(!package.0.join(".lake/build/fln-build.snapshot").exists());
    }
}

#[test]
fn explain_distinguishes_unbuilt_facets_from_an_unchanged_legacy_module() {
    let explain = |package: &Package, suffix| {
        Command::new(env!("CARGO_BIN_EXE_fln"))
            .args(["build", "explain", "--json", "--dir"])
            .arg(&package.0)
            .arg(format!("+Lib.Top:{suffix}"))
            .env("LEAN_PATH", package.0.join("no-imports"))
            .output()
            .unwrap()
    };
    let package = library();
    success(&package.build(&["+Lib.Top:olean"]));
    for suffix in ["olean.server", "olean.private", "ir.sig"] {
        std::fs::write(package.artifact("Lib.Top").with_extension(suffix), b"stale").unwrap();
        let output = explain(&package, suffix);
        assert_eq!(output.status.code(), Some(5), "{output:?}");
        assert!(output.stdout.is_empty(), "{output:?}");
        let error = String::from_utf8(output.stderr).unwrap();
        assert!(
            error.contains(&format!("has no {suffix} output")),
            "{error}"
        );
    }
    package.write("Lib/Top.lean", MODULE_BASE);
    let report = success(&explain(&package, "olean.private"));
    assert!(
        report.contains("\"reference_decision\":\"rebuild\""),
        "{report}"
    );

    let package = module_library();
    success(&package.build(&["+Lib.Top:olean"]));
    for suffix in ["ir", "ir.sig", "ilean"] {
        std::fs::write(package.artifact("Lib.Top").with_extension(suffix), b"stale").unwrap();
        let report = success(&explain(&package, suffix));
        assert!(
            report.contains("\"reference_decision\":\"rebuild\""),
            "{report}"
        );
        assert!(
            report.contains(&format!("{suffix} facet was not part")),
            "{report}"
        );
    }
}

#[test]
fn source_file_targets_keep_dependency_package_output_ownership() {
    let package = Package::new(concat!(
        "name = \"root\"\nsrcDir = \"src\"\nbuildDir = \"root-out\"\n",
        "[[require]]\nname = \"dependency\"\npath = \"dependency\"\n",
        "[[lean_lib]]\nname = \"Application\"\nroots = [\"App\"]\n",
    ));
    package.write(
        "dependency/lakefile.toml",
        concat!(
            "name = \"provider\"\nsrcDir = \"source\"\nbuildDir = \"dep-out\"\n",
            "[[lean_lib]]\nname = \"Provider\"\nroots = [\"Dep\"]\nsrcDir = \"logical\"\n",
        ),
    );
    package.write(
        "dependency/source/logical/Dep/Base.lean",
        "prelude\ntheorem Dep.proof (P : Prop) (h : P) : P := h\n",
    );
    package.write(
        "src/App/Top.lean",
        "prelude\nimport Dep.Base\ntheorem App.proof (P : Prop) (h : P) : P := Dep.proof P h\n",
    );
    let target = "src/App/Top.lean:ilean";
    success(&file_target_command(
        &package,
        &package.0,
        "build",
        &[target],
    ));
    let dep_artifact = package.0.join("dependency/dep-out/lib/lean/Dep/Base.olean");
    let app_artifact = package.0.join("root-out/lib/lean/App/Top.olean");
    assert!(inspect(&dep_artifact).contains("Dep.proof"));
    assert!(inspect(&app_artifact).contains("App.proof"));
    assert!(!package.0.join("root-out/lib/lean/Dep/Base.olean").exists());
    let dep_target = "dependency/source/logical/Dep/Base.lean:ilean";
    let query = success(&file_target_command(
        &package,
        &package.0,
        "query",
        &[dep_target, "@dependency/+Dep.Base:ilean", target],
    ));
    let lines: Vec<_> = query.lines().collect();
    assert_eq!(lines.len(), 3, "{query}");
    assert_eq!(lines[0], lines[1]);
    assert!(lines[0].contains("dependency/dep-out/lib/lean/Dep/Base.ilean"));
    assert!(lines[2].contains("root-out/lib/lean/App/Top.ilean"));
}

#[test]
fn source_file_targets_obey_globs_and_caller_directory_without_partial_publication() {
    let package = Package::new(concat!(
        "name = \"selected\"\n[[lean_lib]]\nname = \"Library\"\n",
        "roots = [\"Lib\"]\nglobs = [\"Lib.Top\"]\n",
    ));
    let source = "prelude\ntheorem checked (P : Prop) (h : P) : P := h\n";
    for path in [
        "Lib/Top.lean",
        "Lib/Excluded.lean",
        "Undeclared.lean",
        "caller/Lib/Top.lean",
    ] {
        package.write(path, source);
    }
    for target in ["Lib/Excluded.lean:olean", "Undeclared.lean:olean"] {
        let error = failure(&file_target_command(
            &package,
            &package.0,
            "build",
            &[target],
        ));
        assert!(error.contains("\"authority\":false"), "{error}");
        assert!(!package.0.join(".lake").exists());
    }
    let caller = package.0.join("caller");
    let error = failure(&file_target_command(
        &package,
        &caller,
        "build",
        &["Lib/Top.lean:olean"],
    ));
    assert!(error.contains("\"authority\":false"), "{error}");
    assert!(!package.0.join(".lake").exists());
    success(&file_target_command(
        &package,
        &caller,
        "build",
        &["../Lib/Top.lean:olean"],
    ));
    let original = std::fs::read(package.artifact("Lib.Top")).unwrap();
    let snapshot = package.0.join(".lake/build/fln-build.snapshot");
    let original_snapshot = std::fs::read(&snapshot).unwrap();
    let error = failure(&file_target_command(
        &package,
        &package.0,
        "build",
        &["Lib/Top.lean:olean", "Lib/Excluded.lean:olean"],
    ));
    assert!(error.contains("\"authority\":false"), "{error}");
    assert_eq!(
        std::fs::read(package.artifact("Lib.Top")).unwrap(),
        original
    );
    assert_eq!(std::fs::read(snapshot).unwrap(), original_snapshot);
}

#[test]
fn source_file_lookup_does_not_hide_named_targets_behind_unrelated_files() {
    let package = Package::new(CONFIG);
    package.write(
        "Lib.Top",
        "this is an unrelated file, not the module source",
    );
    package.write(
        "Lib/Top.lean",
        "prelude\ntheorem selected (P : Prop) (h : P) : P := h\n",
    );
    success(&file_target_command(
        &package,
        &package.0,
        "build",
        &["Lib.Top:olean"],
    ));
    assert!(inspect(&package.artifact("Lib.Top")).contains("selected"));
}

#[test]
fn source_file_targets_preserve_explicit_owner_and_refuse_conflicting_modules() {
    let package = Package::new(concat!(
        "name = \"root\"\nsrcDir = \"one\"\n",
        "[[require]]\nname = \"dependency\"\npath = \"dependency\"\n",
        "[[lean_lib]]\nname = \"RootLibrary\"\nroots = [\"Shared\"]\n",
    ));
    package.write(
        "dependency/lakefile.toml",
        concat!(
            "name = \"provider\"\nsrcDir = \"two\"\nbuildDir = \"out\"\n",
            "[[lean_lib]]\nname = \"DependencyLibrary\"\nroots = [\"Shared\"]\n",
        ),
    );
    package.write(
        "one/Shared.lean",
        "prelude\ntheorem fromRoot (P : Prop) (h : P) : P := h\n",
    );
    package.write(
        "dependency/two/Shared.lean",
        "prelude\ntheorem fromDependency (P : Prop) (h : P) : P := h\n",
    );
    let dependency = "dependency/two/Shared.lean:olean";
    success(&file_target_command(
        &package,
        &package.0,
        "build",
        &[dependency],
    ));
    let artifact = package.0.join("dependency/out/lib/lean/Shared.olean");
    let original = std::fs::read(&artifact).unwrap();
    let inspected = inspect(&artifact);
    assert!(inspected.contains("fromDependency"));
    assert!(!inspected.contains("fromRoot"));
    assert!(!package.artifact("Shared").exists());
    let error = unsupported_failure(&file_target_command(
        &package,
        &package.0,
        "build",
        &["one/Shared.lean:olean", dependency],
    ));
    assert!(error.contains("different packages"), "{error}");
    assert_eq!(std::fs::read(artifact).unwrap(), original);
    assert!(!package.artifact("Shared").exists());
}

#[cfg(unix)]
#[test]
fn source_file_targets_refuse_file_and_directory_symlinks_before_canonicalizing() {
    let package = Package::new(CONFIG);
    package.write(
        "Lib/Top.lean",
        "prelude\ntheorem selected (P : Prop) (h : P) : P := h\n",
    );
    std::os::unix::fs::symlink("Lib/Top.lean", package.0.join("Entry.lean")).unwrap();
    std::os::unix::fs::symlink("Lib", package.0.join("shortcut")).unwrap();
    for target in ["Entry.lean:olean", "shortcut/Top.lean:olean"] {
        let error = failure(&file_target_command(
            &package,
            &package.0,
            "build",
            &[target],
        ));
        assert!(error.contains("refusing symlink"), "{error}");
        assert!(!package.0.join(".lake").exists());
    }
    success(&file_target_command(
        &package,
        &package.0,
        "build",
        &["Lib/Top.lean:olean"],
    ));
    assert!(package.artifact("Lib.Top").is_file());
}

/// An IR build adds the compiler's public signatures to the logical files so
/// downstream Lean code can call the exports. Decode each part independently
/// and compare all declarations and noncompiler extension entries across facets.
fn assert_ir_preserves_logical_family(original: &[Vec<u8>], compiled: &[Vec<u8>]) {
    use fln_olean::{decl::DeclDecoder, region::OleanView, source_extensions};

    assert_eq!(original.len(), FAMILY_PARTS.len());
    assert_eq!(compiled.len(), FAMILY_PARTS.len());
    for index in 0..FAMILY_PARTS.len() {
        let logical = |family: &[Vec<u8>], with_ir: bool| {
            let dependencies: Vec<_> = family[..index].iter().map(Vec::as_slice).collect();
            let view = OleanView::parse_with_dependencies(&family[index], &dependencies).unwrap();
            let declarations = DeclDecoder::new(&view, Default::default())
                .decode_module_constants()
                .unwrap();
            let data = view.module_data(Default::default()).unwrap();
            let mut blocks = view
                .extension_payloads(Default::default(), 16 << 20)
                .unwrap();
            for extension in ["Lean.IR.declMapExt", "Lean.Compiler.LCNF.impureSigExt"] {
                let name = fln::Name::from_components(extension.split('.'));
                let block = blocks.iter().find(|block| block.name == name);
                assert_eq!(
                    block.is_some_and(|block| !block.entries.is_empty()),
                    with_ir
                );
                blocks.retain(|block| block.name != name);
            }
            // An entry is copied out of its file in the order in which its objects lie there. An
            // empty list of axioms is the same object as any other empty array, and the compiler's
            // tables can come to that first. So this table is compared by what it says.
            let axioms = source_extensions::exported_axioms_extension_name();
            let (axioms, blocks): (Vec<_>, Vec<_>) =
                blocks.into_iter().partition(|block| block.name == axioms);
            let axioms = source_extensions::decode(&axioms, Default::default())
                .unwrap()
                .exported_axioms;
            assert!(!axioms.is_empty());
            (data.is_module, data.imports, declarations, blocks, axioms)
        };
        assert_eq!(logical(original, false), logical(compiled, true));
    }
}

#[test]
fn fieldless_enum_ir_facets_preserve_admission_and_replay_from_checked_cache() {
    // This exact two-constructor module used to refuse its executable facet.
    // Retain it as a positive before testing genuinely unsupported payloads.
    let package = module_library();
    success(&package.build(&["+Lib.Top:olean"]));
    let previous: Vec<_> = ["Lib.Base", "Lib.Top"]
        .into_iter()
        .map(|name| family_bytes(&package, name))
        .collect();
    let report = success(&package.build(&["+Lib.Top:ir"]));
    assert!(report.contains("\"executable_modules\":2"), "{report}");
    let mut executables = Vec::new();
    let mut compiled_families = Vec::new();
    for (name, original) in ["Lib.Base", "Lib.Top"].into_iter().zip(&previous) {
        let compiled = family_bytes(&package, name);
        if name == "Lib.Base" {
            assert_ir_preserves_logical_family(original, &compiled);
        } else {
            // The proof-only module has no executable signature to add.
            assert_eq!(&compiled, original);
        }
        compiled_families.push(compiled);
        let bytes = std::fs::read(package.artifact(name).with_extension("ir")).unwrap();
        if name == "Lib.Base" {
            let view = fln_olean::region::OleanView::parse(&bytes).unwrap();
            let blocks = view
                .extension_payloads(fln_olean::region::WalkBudget::default(), 16 << 20)
                .unwrap();
            let ir = fln_olean::ir::decode_ir(&blocks, Default::default()).unwrap();
            let fln_olean::ir::IrDecl::Function { params, result, .. } = ir
                .decls
                .iter()
                .find(|declaration| declaration.name() == &fln::Name::from_components(["identity"]))
                .unwrap()
            else {
                panic!("checked enum identity export")
            };
            assert_eq!(params.len(), 1);
            assert_eq!(params[0].ty, fln_olean::ir::IrType::UInt8);
            assert_eq!(*result, fln_olean::ir::IrType::UInt8);
        }
        executables.push(bytes);
    }
    let warm = success(&package.build(&["+Lib.Top:ir"]));
    assert!(warm.contains("\"modules_cached\":2"), "{warm}");
    assert!(warm.contains("\"module_elaborations\":0"), "{warm}");
    for (index, name) in ["Lib.Base", "Lib.Top"].into_iter().enumerate() {
        assert_eq!(family_bytes(&package, name), compiled_families[index]);
        assert_eq!(
            std::fs::read(package.artifact(name).with_extension("ir")).unwrap(),
            executables[index],
        );
    }
}

#[test]
fn boxed_data_ir_facets_build_import_and_execute_payloads() {
    let Some(reference) = pinned_family_reference() else {
        return;
    };
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .unwrap_or_else(|| reference.parent().unwrap().join("../lib/lean"));
    let package = Package::new(CONFIG);
    package.write(
        "Lib/Base.lean",
        concat!(
            "module\nprelude\npublic import Init.Notation\n",
            "public structure Lib.Payload where\n  number : Nat\n  text : String\n",
            "public inductive Lib.Message where\n  | empty\n  | value (number : Nat) (text : String)\n",
            "public structure Lib.NatBox where\n  value : Nat\n",
            "public structure Lib.StringBox where\n  value : String\n",
            "public structure Lib.BoolBox where\n  value : Bool\n",
            "public def Lib.makePayload (number : Nat) (text : String) : Lib.Payload := Lib.Payload.mk number text\n",
        ),
    );
    let top = concat!(
        "module\nprelude\npublic import Lib.Base\n",
        // Preserve the exact declarations previously listed as unsupported.
        "public structure Lib.Packed where\n  flag : Bool\n  number : Nat\n",
        "public def Lib.bad (p : Lib.Packed) : Lib.Packed := p\n",
        "public def Lib.makePacked (flag : Bool) (number : Nat) : Lib.Packed := Lib.Packed.mk flag number\n",
        "public def Lib.packedFlag (p : Lib.Packed) : Bool := p.flag\n",
        "public def Lib.packedNumber (p : Lib.Packed) : Nat := p.number\n",
        "public def Lib.makeNatBox (n : Nat) : Lib.NatBox := Lib.NatBox.mk n\n",
        "public def Lib.readNatBox (p : Lib.NatBox) : Nat := p.value\n",
        "public def Lib.makeStringBox (s : String) : Lib.StringBox := Lib.StringBox.mk s\n",
        "public def Lib.readStringBox (p : Lib.StringBox) : String := p.value\n",
        "public def Lib.keepStringBox (p : Lib.StringBox) : Lib.StringBox := p\n",
        "public def Lib.makeBoolBox (b : Bool) : Lib.BoolBox := Lib.BoolBox.mk b\n",
        "public def Lib.readBoolBox (p : Lib.BoolBox) : Bool := match p with | .mk b => b\n",
        "public def Lib.payloadIdentity (p : Lib.Payload) : Lib.Payload := p\n",
        "public def Lib.payloadText (p : Lib.Payload) : String := p.text\n",
        "public def Lib.applyPayload (f : Lib.Payload -> Lib.Payload) (p : Lib.Payload) : Lib.Payload := f p\n",
        "public def Lib.messageText (m : Lib.Message) : String := match m with | .empty => \"empty\" | .value _ text => text\n",
        "public def Lib.makeMessage (number : Nat) (text : String) : Lib.Message := Lib.Message.value number text\n",
        "public def Lib.keepNumber (_p : Lib.Payload) (n : Nat) : Nat := n\n",
        "public def Lib.user.recOn (n : Nat) : Nat := n\n",
    );
    package.write("Lib/Top.lean", top);
    let build = || {
        Command::new(env!("CARGO_BIN_EXE_lake"))
            .arg("--dir")
            .arg(&package.0)
            .args(["--json", "build", "+Lib.Top:ir"])
            .env("LEAN_PATH", &lib)
            .env("FLN_IMPORT_REUSE_DIR", package.0.join(".records"))
            .output()
            .unwrap()
    };
    let report = success(&build());
    assert!(report.contains("\"executable_modules\":2"), "{report}");
    let originals: Vec<_> = ["Lib.Base", "Lib.Top"]
        .into_iter()
        .map(|name| {
            (
                family_bytes(&package, name),
                std::fs::read(package.artifact(name).with_extension("ir")).unwrap(),
            )
        })
        .collect();
    let warm = success(&build());
    assert!(warm.contains("\"modules_cached\":2"), "{warm}");
    assert!(warm.contains("\"module_elaborations\":0"), "{warm}");
    for (index, name) in ["Lib.Base", "Lib.Top"].into_iter().enumerate() {
        assert_eq!(family_bytes(&package, name), originals[index].0);
        assert_eq!(
            std::fs::read(package.artifact(name).with_extension("ir")).unwrap(),
            originals[index].1,
        );
    }
    package.write("heap.txt", "boxed heap payload");
    package.write("number.txt", "184467440737095516160");
    // Every logical companion and executable file was produced by Lake above.
    // The pin must compile a downstream user of these native data declarations,
    // then dynamically load their emitted functions instead of inlining bodies.
    package.write(
        "BoxedRuntime.lean",
        concat!(
            "import Lean\nimport Lib.Top\n",
            "private unsafe def fetch (α : Type) (env : Lean.Environment) (n : Lean.Name) : IO α :=\n",
            "  match env.evalConst α {} n (checkMeta := false) with\n",
            "  | .error message => throw (IO.userError message)\n",
            "  | .ok value => pure value\n",
            "unsafe def main : IO Unit := do\n",
            "  let heap ← IO.FS.readFile \"heap.txt\"\n",
            "  let digits ← IO.FS.readFile \"number.txt\"\n",
            "  let large := digits.toNat!\n",
            "  Lean.enableInitializersExecution\n",
            "  let env ← Lean.importModules #[{ module := `Lib.Top, isMeta := true }] {} (loadExts := true)\n",
            "  let make ← fetch (Nat -> String -> Lib.Payload) env `Lib.makePayload\n",
            "  let keep ← fetch (Lib.Payload -> Lib.Payload) env `Lib.payloadIdentity\n",
            "  let text ← fetch (Lib.Payload -> String) env `Lib.payloadText\n",
            "  let invoke ← fetch ((Lib.Payload -> Lib.Payload) -> Lib.Payload -> Lib.Payload) env `Lib.applyPayload\n",
            "  let message ← fetch (Nat -> String -> Lib.Message) env `Lib.makeMessage\n",
            "  let messageText ← fetch (Lib.Message -> String) env `Lib.messageText\n",
            "  let keepNumber ← fetch (Lib.Payload -> Nat -> Nat) env `Lib.keepNumber\n",
            "  let reduced ← fetch (Nat -> Nat) env `Lib.keepNumber._redArg\n",
            "  let ordinary ← fetch (Nat -> Nat) env `Lib.user.recOn\n",
            "  let makePacked ← fetch (Bool -> Nat -> Lib.Packed) env `Lib.makePacked\n",
            "  let keepPacked ← fetch (Lib.Packed -> Lib.Packed) env `Lib.bad\n",
            "  let packedFlag ← fetch (Lib.Packed -> Bool) env `Lib.packedFlag\n",
            "  let packedNumber ← fetch (Lib.Packed -> Nat) env `Lib.packedNumber\n",
            "  let makeNatBox ← fetch (Nat -> Lib.NatBox) env `Lib.makeNatBox\n",
            "  let readNatBox ← fetch (Lib.NatBox -> Nat) env `Lib.readNatBox\n",
            "  let makeStringBox ← fetch (String -> Lib.StringBox) env `Lib.makeStringBox\n",
            "  let readStringBox ← fetch (Lib.StringBox -> String) env `Lib.readStringBox\n",
            "  let keepStringBox ← fetch (Lib.StringBox -> Lib.StringBox) env `Lib.keepStringBox\n",
            "  let makeBoolBox ← fetch (Bool -> Lib.BoolBox) env `Lib.makeBoolBox\n",
            "  let readBoolBox ← fetch (Lib.BoolBox -> Bool) env `Lib.readBoolBox\n",
            "  let p := make large heap\n",
            "  let q := keep p\n",
            "  IO.println (reprStr (q.number, q.text, p.text))\n",
            "  let r := invoke (fun x => Lib.Payload.mk (x.number + 1) (x.text ++ \"!\")) p\n",
            "  IO.println (reprStr (r.number, r.text, p.text))\n",
            "  IO.println (text p)\n",
            "  IO.println (messageText (message large heap))\n",
            "  IO.println (messageText Lib.Message.empty)\n",
            "  IO.println (keepNumber p 42)\n",
            "  IO.println (reduced 43)\n",
            "  IO.println (ordinary 44)\n",
            "  let packed := makePacked true large\n",
            "  let packedCopy := keepPacked packed\n",
            "  IO.println (reprStr (packedFlag packedCopy, packedNumber packedCopy, packed.number))\n",
            "  IO.println (reprStr (packedFlag (makePacked false large), packedNumber packed))\n",
            "  let numberBox := makeNatBox large\n",
            "  IO.println (reprStr (readNatBox numberBox, numberBox.value))\n",
            "  let stringBox := makeStringBox heap\n",
            "  let stringCopy := keepStringBox stringBox\n",
            "  IO.println (reprStr (readStringBox stringCopy, readStringBox stringBox, heap))\n",
            "  IO.println (reprStr (readBoolBox (makeBoolBox false), readBoolBox (makeBoolBox true)))\n",
        ),
    );
    let output = Command::new(&reference)
        .current_dir(&package.0)
        .env("LEAN_PATH", package.0.join(".lake/build/lib/lean"))
        .args(["-j", "1", "--run", "BoxedRuntime.lean"])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "native data companions and IR: {}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    assert!(output.stderr.is_empty(), "{output:?}");
    assert_eq!(
        String::from_utf8(output.stdout).unwrap(),
        concat!(
            "(184467440737095516160, \"boxed heap payload\", \"boxed heap payload\")\n",
            "(184467440737095516161, \"boxed heap payload!\", \"boxed heap payload\")\n",
            "boxed heap payload\nboxed heap payload\nempty\n42\n43\n44\n",
            "(true, 184467440737095516160, 184467440737095516160)\n",
            "(false, 184467440737095516160)\n",
            "(184467440737095516160, 184467440737095516160)\n",
            "(\"boxed heap payload\", \"boxed heap payload\", \"boxed heap payload\")\n",
            "(false, true)\n",
        ),
    );
    let snapshot = package.0.join(".lake/build/fln-build.snapshot");
    let previous_snapshot = std::fs::read(&snapshot).unwrap();
    for (replacement, reason, declaration) in [
        (
            concat!(
                "module\nprelude\npublic import Lib.Base\n",
                "public structure Lib.Packed where\n  flag : Bool\n  number : Nat\n  proof : True\n",
                "public def Lib.bad (p : Lib.Packed) : Lib.Packed := p\n",
            ),
            "source export carrier",
            "Lib.Packed",
        ),
        (
            concat!(
                "module\nprelude\npublic import Lib.Base\n",
                "public def Lib.user.recOn (_f : Nat -> Nat) (n : Nat) : Nat := n\n",
            ),
            "unused higher-order source parameter",
            "Lib.user.recOn",
        ),
    ] {
        // Generated auxiliaries may be omitted; unsupported ordinary functions
        // with the same suffix must still fail without replacing any artifacts.
        package.write("Lib/Top.lean", replacement);
        let report = unsupported_failure(&build());
        assert!(report.contains(reason), "{report}");
        assert!(report.contains(declaration), "{report}");
        for (index, name) in ["Lib.Base", "Lib.Top"].into_iter().enumerate() {
            assert_eq!(family_bytes(&package, name), originals[index].0);
            assert_eq!(
                std::fs::read(package.artifact(name).with_extension("ir")).unwrap(),
                originals[index].1,
            );
        }
        assert_eq!(std::fs::read(&snapshot).unwrap(), previous_snapshot);
    }
}

#[test]
fn singleton_enum_ir_facet_uses_the_tagged_source_carrier() {
    let package = Package::new(CONFIG);
    package.write("Lib/Base.lean", "module\nprelude\n");
    // Keep the exact singleton input formerly used as the failure control in
    // the pinned module execution test below.
    package.write(
        "Lib/Top.lean",
        "module\nprelude\npublic import Lib.Base\npublic inductive Token where | mk\npublic def Lib.identity (x : Token) : Token := x\n",
    );
    success(&package.build(&["+Lib.Top:ir"]));
    let bytes = std::fs::read(package.artifact("Lib.Top").with_extension("ir")).unwrap();
    let view = fln_olean::region::OleanView::parse(&bytes).unwrap();
    let blocks = view
        .extension_payloads(fln_olean::region::WalkBudget::default(), 16 << 20)
        .unwrap();
    let ir = fln_olean::ir::decode_ir(&blocks, Default::default()).unwrap();
    let fln_olean::ir::IrDecl::Function { params, result, .. } = ir
        .decls
        .iter()
        .find(|declaration| declaration.name() == &fln::Name::from_components(["Lib", "identity"]))
        .unwrap()
    else {
        panic!("checked singleton identity export")
    };
    assert_eq!(params.len(), 1);
    assert_eq!(params[0].ty, fln_olean::ir::IrType::Tagged);
    assert_eq!(*result, fln_olean::ir::IrType::Tagged);
}

fn large_module_library_source() -> String {
    use std::fmt::Write;
    let mut source = MODULE_BASE.to_owned();
    for index in 0..72 {
        writeln!(
            source,
            "@[expose] public def forward{index} (x : Token) : Token := x"
        )
        .unwrap();
    }
    source
}

#[test]
fn cold_library_ir_and_editor_products_match_serial_recheck_and_warm_reuse() {
    let package = Package::new(CONFIG);
    package.write("Lib/Base.lean", large_module_library_source());
    package.write("Lib.lean", MODULE_TOP);
    let products = || {
        let mut files = Vec::new();
        for name in ["Lib.Base", "Lib"] {
            files.extend(family_bytes(&package, name));
            for suffix in ["ir", "ir.sig", "ilean", "trace"] {
                files.push(std::fs::read(package.artifact(name).with_extension(suffix)).unwrap());
            }
        }
        files.push(std::fs::read(package.0.join(".lake/build/ir/Lib/Base.c")).unwrap());
        files
    };
    let cold = success(&package.build(&["--jobs=2"]));
    assert!(cold.contains("\"module_elaborations\":2"), "{cold}");
    let expected = products();
    let bytes = std::fs::read(package.artifact("Lib.Base").with_extension("ilean")).unwrap();
    let editor = fln::decode_ilean(&bytes, Default::default()).unwrap();
    assert!(editor.decls.contains_key("forward71"));
    let warm = success(&package.build(&["--jobs=2"]));
    assert!(warm.contains("\"modules_cached\":2"), "{warm}");
    assert_eq!(products(), expected);
    let serial = success(&package.build(&["--jobs=1", "--import-posture", "recheck"]));
    assert!(serial.contains("\"module_elaborations\":2"), "{serial}");
    assert_eq!(products(), expected);
    let parallel = success(&package.build(&["--jobs=8", "--import-posture", "recheck"]));
    assert!(parallel.contains("\"module_elaborations\":2"), "{parallel}");
    assert_eq!(products(), expected);
    let cached = success(&package.build(&["--jobs=32"]));
    assert!(cached.contains("\"modules_cached\":2"), "{cached}");
    assert_eq!(products(), expected);
}

#[test]
fn library_ir_compiler_refusal_precedes_later_replacement_scheduling_failure() {
    let package = Package::new(CONFIG);
    // Rechecking Base populates the editor before Lib. This keeps Lib on
    // the parallel definition path even on its first build.
    package.write(
        "Lib/Base.lean",
        "module\nprelude\npublic theorem prerequisite (P : Prop) (h : P) : P := h\n",
    );
    let mut source =
        large_module_library_source().replacen("prelude\n", "prelude\npublic import Lib.Base\n", 1);
    source.push_str(concat!(
        "private unsafe def runtime (x y : Token) : Token := y\n",
        "@[implemented_by runtime] private unsafe def middle (x y : Token) : Token := x\n",
    ));
    // The compiler visits the environment in trie order. After forward47
    // and forward69, ignoredFn and badOverride share a two-job batch.
    let early = "public def ignoredFn (_f : Token -> Token) (x : Token) : Token := x\n";
    let later = "@[implemented_by middle] public def badOverride (x y : Token) : Token := x\n";
    let refuse = |jobs| {
        let error = unsupported_failure(&package.build(&[jobs, "--import-posture", "recheck"]));
        assert!(!package.artifact("Lib").exists());
        assert!(!package.artifact("Lib").with_extension("ir").exists());
        error
    };
    package.write("Lib.lean", format!("{source}{later}"));
    let setup = refuse("--jobs=8");
    assert!(
        setup.contains("private intermediate executable replacement is not exported"),
        "{setup}"
    );
    package.write("Lib.lean", format!("{source}{early}"));
    let compiler = refuse("--jobs=1");
    assert!(compiler.contains("compiling `ignoredFn`"), "{compiler}");
    package.write("Lib.lean", format!("{source}{early}{later}"));
    let serial = refuse("--jobs=1");
    assert!(
        serial.contains("unused higher-order source parameter"),
        "{serial}"
    );
    assert_eq!(serial, compiler);
    for jobs in ["--jobs=3", "--jobs=8", "--jobs=32"] {
        assert_eq!(refuse(jobs), serial, "{jobs}");
    }
}

#[test]
fn cold_library_source_failure_precedes_a_dependency_editor_failure() {
    let package = Package::new(CONFIG);
    let mut source = large_module_library_source();
    source.push_str("public theorem extra (P : Prop) (h : P) : P := by focus exact h\n");
    package.write("Lib/Base.lean", source);
    // Base must be checked before Alpha despite their order in the input map.
    package.write(
        "Lib/Alpha.lean",
        "module\nprelude\npublic theorem bad (P Q : Prop) (h : P) : Q := h\n",
    );
    package.write(
        "Lib.lean",
        "module\nprelude\npublic import Lib.Base\npublic import Lib.Alpha\n",
    );
    let serial = failure(&package.build(&["--jobs=1"]));
    assert!(serial.contains("Lib.Alpha"), "{serial}");
    assert_eq!(failure(&package.build(&["--jobs=2"])), serial);
    assert!(!package.0.join(".records/source-modules").exists());
    assert!(!package.0.join(".records/source-ilean").exists());
    assert!(!package.artifact("Lib.Base").exists());
    package.write(
        "Lib/Alpha.lean",
        "module\nprelude\npublic theorem ok (P : Prop) (h : P) : P := h\n",
    );
    let error = unsupported_failure(&package.build(&["--jobs=8"]));
    assert!(error.contains(".ilean"), "{error}");
    assert!(!package.0.join(".records/source-ilean").exists());
    assert!(!package.artifact("Lib.Base").exists());
    package.write("Lib/Base.lean", large_module_library_source());
    success(&package.build(&["--jobs=8"]));
    let bytes = std::fs::read(package.artifact("Lib.Base").with_extension("ilean")).unwrap();
    let metadata = fln::decode_ilean(&bytes, Default::default()).unwrap();
    assert!(metadata.decls.contains_key("forward71"));
    assert!(!metadata.decls.contains_key("extra"));
}

#[test]
fn cold_library_ir_errors_precede_editor_errors_without_saving_editor_records() {
    let package = Package::new(CONFIG);
    let source = large_module_library_source();
    let bad_ir = source.replace(" | right\n", " | right (previous : Prop -> Token)\n");
    let bad_editor = "public theorem extra (P : Prop) (h : P) : P := by focus exact h\n";
    let refuse = |text: &str| {
        package.write("Lib.lean", text);
        let error = unsupported_failure(&package.build(&["--jobs=2"]));
        assert!(!package.artifact("Lib").exists());
        assert!(!package.artifact("Lib").with_extension("ilean").exists());
        assert!(!package.0.join(".records/source-ilean").exists());
        error
    };
    let both = refuse(&format!("{bad_ir}{bad_editor}"));
    assert!(both.contains("source export carrier"), "{both}");
    let editor = refuse(&format!("{source}{bad_editor}"));
    assert!(editor.contains(".ilean"), "{editor}");
    let ir = refuse(&bad_ir);
    assert!(ir.contains("source export carrier"), "{ir}");
    // The final input really can produce editor metadata on its own.
    success(&package.build(&["--jobs=2", "+Lib:ilean"]));
    assert!(package.artifact("Lib").with_extension("ilean").is_file());
}

#[test]
fn unsupported_ir_facet_preserves_the_previous_admission_artifacts() {
    let package = module_library();
    package.write(
        "Lib/Base.lean",
        MODULE_BASE.replace(" | right\n", " | right (previous : Prop -> Token)\n"),
    );
    success(&package.build(&["+Lib.Top:olean"]));
    let previous: Vec<_> = ["Lib.Base", "Lib.Top"]
        .into_iter()
        .map(|name| family_bytes(&package, name))
        .collect();
    let report = unsupported_failure(&package.build(&["+Lib.Top:ir"]));
    assert!(report.contains("source export carrier"), "{report}");
    for (name, original) in ["Lib.Base", "Lib.Top"].into_iter().zip(previous) {
        assert_eq!(family_bytes(&package, name), original);
        assert!(!package.artifact(name).with_extension("ir").exists());
    }
    assert!(
        !package
            .0
            .join(".lake/build/lib/lean/.fln-olean-build.lock")
            .exists()
    );
}

#[test]
fn legacy_nat_modules_refuse_unusable_standalone_ir_without_replacing_artifacts() {
    let package = Package::new(CONFIG);
    package.write(
        "Lib/Top.lean",
        concat!(
            "prelude\n",
            "inductive Nat where | zero | succ (n : Nat)\n",
            "def Lib.answer : Nat := Nat.zero\n",
        ),
    );
    success(&package.build(&["+Lib.Top:olean"]));
    let artifact = package.artifact("Lib.Top");
    let previous = std::fs::read(&artifact).unwrap();
    let snapshot = package.0.join(".lake/build/fln-build.snapshot");
    let previous_snapshot = std::fs::read(&snapshot).unwrap();
    let report = unsupported_failure(&package.build(&["+Lib.Top:ir"]));
    assert!(
        report.contains("standalone IR requires a module-system file"),
        "{report}"
    );
    assert_eq!(std::fs::read(&artifact).unwrap(), previous);
    assert_eq!(std::fs::read(&snapshot).unwrap(), previous_snapshot);
    assert!(!artifact.with_extension("ir").exists());
    assert!(
        !package
            .0
            .join(".lake/build/lib/lean/.fln-olean-build.lock")
            .exists()
    );
}

#[test]
fn native_ir_facets_build_dependencies_and_execute_in_the_pinned_reference() {
    let Some(reference) = pinned_family_reference() else {
        return;
    };
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .unwrap_or_else(|| reference.parent().unwrap().join("../lib/lean"));
    let package = Package::new(CONFIG);
    package.write(
        "Lib/Base.lean",
        concat!(
            "module\nprelude\npublic import Init.Notation\n",
            "@[expose] public def Lib.choose (b : Bool) (x y : Nat) : Nat := if b then x else y\n",
            "public def Lib.answer : Nat := 42\n",
        ),
    );
    package.write(
        "Lib/Top.lean",
        concat!(
            "module\nprelude\npublic import Lib.Base\n",
            "public def Lib.increment (n : Nat) : Nat := n + 1\n",
            "public def Lib.sum (x y : Nat) : Nat := x + y\n",
            "public def Lib.letSum (x ignored y : Nat) : Nat := let next := x + 2; next + y\n",
            "@[expose] public def Lib.selection : Nat := Lib.choose true 41 6\n",
        ),
    );
    let build = || {
        Command::new(env!("CARGO_BIN_EXE_lake"))
            .arg("--dir")
            .arg(&package.0)
            .args(["--json", "build", "+Lib.Top:ir", "+Lib.Base:olean"])
            .env("LEAN_PATH", &lib)
            .env("FLN_IMPORT_REUSE_DIR", package.0.join(".records"))
            .output()
            .unwrap()
    };
    let report = success(&build());
    assert!(report.contains("\"modules_built\":2"), "{report}");
    assert!(report.contains("\"facet\":\"ir\""), "{report}");
    assert!(report.contains("\"executable_modules\":2"), "{report}");
    let mut originals = Vec::new();
    let mut users = std::collections::BTreeSet::new();
    for name in ["Lib.Base", "Lib.Top"] {
        let path = package.artifact(name).with_extension("ir");
        assert!(report.contains(&path.display().to_string()), "{report}");
        let bytes = std::fs::read(&path).unwrap();
        let view = fln_olean::region::OleanView::parse(&bytes).unwrap();
        let blocks = view
            .extension_payloads(fln_olean::region::WalkBudget::default(), 16 << 20)
            .unwrap();
        let ir =
            fln_olean::ir::decode_ir(&blocks, fln_olean::ir::IrDecodeLimits::default()).unwrap();
        assert!(!ir.decls.is_empty());
        assert!(ir.initializers.is_empty());
        for declaration in &ir.decls {
            if matches!(declaration, fln_olean::ir::IrDecl::Function { .. }) {
                users.insert(emitted_ir_name_key(declaration.name()));
            }
        }
        originals.push(bytes);
    }
    // Re-encoding a checked cache hit must replace the entire family, including
    // executable code, without treating disk IR as checked compiler input.
    let warm_report = success(&build());
    assert!(
        warm_report.contains("\"modules_cached\":2"),
        "{warm_report}"
    );
    assert!(
        warm_report.contains("\"module_elaborations\":0"),
        "{warm_report}"
    );
    for (name, original) in ["Lib.Base", "Lib.Top"].into_iter().zip(&originals) {
        assert_eq!(
            &std::fs::read(package.artifact(name).with_extension("ir")).unwrap(),
            original
        );
    }
    package.write(
        "Consumer.lean",
        concat!(
            "import Lib.Top\n",
            "#eval Lib.answer\n",
            "#eval Lib.choose true 41 6\n",
            "#eval Lib.choose false 41 6\n",
            "#eval Lib.increment 41\n",
            "#eval Lib.selection\n",
            "#eval Lib.sum 19 23\n",
            "#eval (Lib.sum 40) 2\n",
            "#eval Lib.letSum 30 999 10\n",
        ),
    );
    let output = Command::new(&reference)
        .arg(package.0.join("Consumer.lean"))
        .current_dir(&package.0)
        .env("LEAN_PATH", package.0.join(".lake/build/lib/lean"))
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    assert_eq!(
        String::from_utf8(output.stdout).unwrap(),
        "42\n41\n6\n42\n41\n42\n42\n42\n"
    );
    // Runtime lookup prevents `[expose]` companion bodies from being inlined
    // into the consumer. The interpreter must load these exact emitted IR
    // functions, including the Boolean source ABI and both case arms.
    package.write(
        "Runtime.lean",
        concat!(
            "import Lean\n",
            "unsafe def main : IO Unit := do\n",
            "  Lean.enableInitializersExecution\n",
            "  let env ← Lean.importModules #[{ module := `Lib.Top, isMeta := true }] {} (loadExts := true)\n",
            "  match env.evalConst Nat {} `Lib.answer (checkMeta := false) with\n",
            "  | .ok answer => IO.println answer\n",
            "  | .error message => throw (IO.userError message)\n",
            "  match env.evalConst (Bool → Nat → Nat → Nat) {} `Lib.choose (checkMeta := false),\n",
            "        env.evalConst (Nat → Nat) {} `Lib.increment (checkMeta := false) with\n",
            "  | .ok choose, .ok increment =>\n",
            "    IO.println (choose true 41 6)\n",
            "    IO.println (choose false 41 6)\n",
            "    IO.println (increment 41)\n",
            "  | .error message, _ => throw (IO.userError message)\n",
            "  | _, .error message => throw (IO.userError message)\n",
            "  match env.evalConst (Nat → Nat → Nat) {} `Lib.sum (checkMeta := false),\n",
            "        env.evalConst (Nat → Nat → Nat → Nat) {} `Lib.letSum (checkMeta := false),\n",
            "        env.evalConst (Nat → Nat → Nat) {} `Lib.letSum._redArg (checkMeta := false) with\n",
            "  | .ok sum, .ok letSum, .ok reduced =>\n",
            "    IO.println (sum 19 23)\n",
            "    IO.println (letSum 30 999 10)\n",
            "    IO.println (reduced 30 10)\n",
            "  | .error message, _, _ => throw (IO.userError message)\n",
            "  | _, .error message, _ => throw (IO.userError message)\n",
            "  | _, _, .error message => throw (IO.userError message)\n",
        ),
    );
    let interpret = || {
        let output = Command::new(&reference)
            .args(["--run", "Runtime.lean"])
            .current_dir(&package.0)
            .env("LEAN_PATH", package.0.join(".lake/build/lib/lean"))
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        String::from_utf8(output.stdout).unwrap()
    };
    assert_eq!(interpret(), "42\n41\n6\n42\n42\n42\n42\n");

    // Execute the same physical files on Golem through the installed IR door.
    // Explicit user names preserve generated numeric components; native extern
    // classification still comes only from the verified pinned partition.
    let partition = emitted_ir_partition();
    let native_entry = |entry: &str, arguments: &[&str], max_steps: Option<u64>| {
        let partition = partition.as_ref()?;
        let mut command = Command::new(env!("CARGO_BIN_EXE_fln"));
        command
            .args(["ir", "run", "--json", "--entry", entry, "--partition"])
            .arg(partition)
            .args(arguments)
            .arg(package.artifact("Lib.Base").with_extension("ir"))
            .arg(package.artifact("Lib.Top").with_extension("ir"));
        for user in &users {
            command.arg("--user-key").arg(user);
        }
        if let Some(max_steps) = max_steps {
            command.arg("--fln-max-steps").arg(max_steps.to_string());
        }
        Some(command.output().unwrap())
    };
    let native = |max_steps| native_entry("Lib.increment", &["--nat", "41"], max_steps);
    let check_native = |expected: u64| {
        if let Some(output) = native(None) {
            let report = success(&output);
            assert!(report.contains("\"outcome\":\"complete\""), "{report}");
            assert!(
                report.contains(&format!("\"value\":{expected},")),
                "{report}"
            );
            assert!(report.contains("\"authority\":false"), "{report}");
        }
    };
    check_native(42);
    for (entry, arguments) in [
        ("Lib.sum", vec!["--nat", "19", "--nat", "23"]),
        (
            "Lib.letSum",
            vec!["--nat", "30", "--nat", "999", "--nat", "10"],
        ),
        ("Lib.letSum._redArg", vec!["--nat", "30", "--nat", "10"]),
    ] {
        if let Some(output) = native_entry(entry, &arguments, None) {
            let report = success(&output);
            assert!(
                report.contains("\"outcome\":\"complete\""),
                "{entry}: {report}"
            );
            assert!(report.contains("\"value\":42,"), "{entry}: {report}");
        }
    }
    if let Some(exhausted) = native(Some(1)) {
        assert_eq!(exhausted.status.code(), Some(3), "{exhausted:?}");
        assert!(exhausted.stdout.is_empty(), "{exhausted:?}");
        let report = String::from_utf8(exhausted.stderr).unwrap();
        assert!(report.contains("\"outcome\":\"inconclusive\""), "{report}");
        assert!(report.contains("\"value\":null"), "{report}");
        assert!(report.contains("\"authority\":false"), "{report}");
    }

    // Change only the source-facing entry, preserving its checked logical
    // companion and every internal helper. Direct lookup must observe 99.
    use fln_olean::ir::write::{IrWriteInput, IrWriteLimits, encode_ir};
    use fln_olean::ir::{IrArg, IrBody, IrDecl, IrExpr, IrLit, IrNat, IrStmt, IrTerminal};
    use fln_olean::write::{ModuleWriteInput, OleanWriteHeader};
    let original = &originals[1];
    let view = fln_olean::region::OleanView::parse(original).unwrap();
    let metadata = view
        .module_data(fln_olean::region::WalkBudget::default())
        .unwrap();
    let blocks = view
        .extension_payloads(fln_olean::region::WalkBudget::default(), 16 << 20)
        .unwrap();
    let mut ir = fln_olean::ir::decode_ir(&blocks, Default::default()).unwrap();
    let exported = ir
        .decls
        .iter_mut()
        .find(|declaration| declaration.name().to_display_string() == "Lib.increment")
        .unwrap();
    let IrDecl::Function {
        params,
        result,
        body,
        ..
    } = exported
    else {
        panic!("compiled source function")
    };
    // Compile the very same sources in an isolated output tree. The caller
    // owns a borrowed Nat throughout the call, including the mutant below.
    let oracle = package.0.join("oracle");
    std::fs::create_dir_all(oracle.join("Lib")).unwrap();
    for module in ["Base", "Top"] {
        let output = Command::new(&reference)
            .current_dir(&package.0)
            .arg("-o")
            .arg(oracle.join(format!("Lib/{module}.olean")))
            .arg(format!("Lib/{module}.lean"))
            .env("LEAN_PATH", std::env::join_paths([&oracle, &lib]).unwrap())
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
    }
    // The pin shares objects between its .ir and .ir.sig regions.
    let signature = std::fs::read(oracle.join("Lib/Top.ir.sig")).unwrap();
    let bytes = std::fs::read(oracle.join("Lib/Top.ir")).unwrap();
    let pin = fln_olean::region::OleanView::parse_with_dependencies(&bytes, &[&signature]).unwrap();
    let blocks = pin
        .extension_payloads(fln_olean::region::WalkBudget::default(), 16 << 20)
        .unwrap();
    let pinned_ir = fln_olean::ir::decode_ir(&blocks, Default::default()).unwrap();
    let Some(IrDecl::Function {
        params: pinned_params,
        ..
    }) = pinned_ir
        .decls
        .iter()
        .find(|declaration| declaration.name().to_display_string() == "Lib.increment")
    else {
        panic!("pinned source function")
    };
    assert_eq!(pinned_params.len(), 1);
    assert!(pinned_params[0].borrow);
    assert_eq!(params.len(), 1);
    assert_eq!(params[0].ty, pinned_params[0].ty);
    assert_eq!(params[0].borrow, pinned_params[0].borrow);
    let returned = params[0].x + 1;
    *body = IrBody {
        stmts: vec![IrStmt::VDecl {
            x: returned,
            ty: result.clone(),
            expr: IrExpr::Lit(IrLit::Num(IrNat::Small(99))),
        }],
        terminal: Box::new(IrTerminal::Ret(IrArg::Var(returned))),
    };
    let extra_names = view
        .extra_const_names(fln_olean::region::WalkBudget::default())
        .unwrap();
    let mutant = encode_ir(
        IrWriteInput {
            module: ModuleWriteInput {
                is_module: metadata.is_module,
                imports: &metadata.imports,
                constants: &[],
                extra_const_names: &extra_names,
            },
            declarations: &ir.decls,
            initializers: &ir.initializers,
            additional_extensions: &[],
        },
        OleanWriteHeader {
            version: view.header.version,
            flags: view.header.flags,
            lean_version: &view.header.lean_version,
            githash: &view.header.githash,
            base_addr: view.header.base_addr,
        },
        IrWriteLimits::default(),
    )
    .unwrap();
    let output_ir = package.artifact("Lib.Top").with_extension("ir");
    std::fs::write(&output_ir, &mutant.bytes).unwrap();
    assert_eq!(interpret(), "42\n41\n6\n99\n42\n42\n42\n");
    check_native(99);
    std::fs::write(output_ir, original).unwrap();
    check_native(42);
    // Internal dictionaries do not widen the exported source ABI. Refusing an
    // unsupported source carrier and a later source error must preserve every
    // last-good output and snapshot.
    let families: Vec<_> = ["Lib.Base", "Lib.Top"]
        .into_iter()
        .map(|name| family_bytes(&package, name))
        .collect();
    let snapshot = package.0.join(".lake/build/fln-build.snapshot");
    let previous_snapshot = std::fs::read(&snapshot).unwrap();
    for (source, unsupported_export) in [
        (
            "module\nprelude\npublic import Lib.Base\npublic inductive Token (A : Type) where | mk (value : A)\npublic def Lib.identity (x : Token Nat) : Token Nat := x\n",
            true,
        ),
        (
            "module\nprelude\npublic import Lib.Base\npublic def bad : Nat := true\n",
            false,
        ),
    ] {
        package.write("Lib/Top.lean", source);
        let failed = build();
        let report = if unsupported_export {
            unsupported_failure(&failed)
        } else {
            failure(&failed)
        };
        if unsupported_export {
            assert!(report.contains("source export carrier"), "{report}");
            assert!(report.contains("\"class\":\"unsupported\""), "{report}");
        }
        for (index, name) in ["Lib.Base", "Lib.Top"].into_iter().enumerate() {
            assert_eq!(family_bytes(&package, name), families[index]);
            assert_eq!(
                std::fs::read(package.artifact(name).with_extension("ir")).unwrap(),
                originals[index]
            );
        }
        assert_eq!(std::fs::read(&snapshot).unwrap(), previous_snapshot);
    }
    package.write("Lib/Top.lean", vec![b' '; 1024 * 1024 + 1]);
    let exhausted = build();
    assert_eq!(exhausted.status.code(), Some(3), "{exhausted:?}");
    assert!(exhausted.stdout.is_empty(), "{exhausted:?}");
    let report = String::from_utf8(exhausted.stderr).unwrap();
    assert!(report.contains("\"status\":\"inconclusive\""), "{report}");
    assert!(report.contains("\"class\":\"resource\""), "{report}");
    assert!(report.contains("\"authority\":false"), "{report}");
    for (index, name) in ["Lib.Base", "Lib.Top"].into_iter().enumerate() {
        assert_eq!(family_bytes(&package, name), families[index]);
        assert_eq!(
            std::fs::read(package.artifact(name).with_extension("ir")).unwrap(),
            originals[index]
        );
    }
    assert_eq!(std::fs::read(&snapshot).unwrap(), previous_snapshot);
    assert!(
        !package
            .0
            .join(".lake/build/lib/lean/.fln-olean-build.lock")
            .exists()
    );
}

#[test]
fn opaque_module_ir_preserves_opacity_and_executes_in_the_pinned_reference() {
    let Some(reference) = pinned_family_reference() else {
        return;
    };
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .unwrap_or_else(|| reference.parent().unwrap().join("../lib/lean"));
    let package = Package::new(CONFIG);
    let source = concat!(
        "module\nprelude\npublic import Init.Notation\n",
        "public opaque Lib.answer : Nat := 42\n",
        "public opaque Lib.choose (b : Bool) (x y : Nat) : Nat := if b then x else y\n",
    );
    package.write("Lib/Top.lean", source);
    let build = || {
        Command::new(env!("CARGO_BIN_EXE_lake"))
            .arg("--dir")
            .arg(&package.0)
            .args(["--json", "build", "+Lib.Top:ir"])
            .env("LEAN_PATH", &lib)
            .env("FLN_IMPORT_REUSE_DIR", package.0.join(".records"))
            .output()
            .unwrap()
    };
    let report = success(&build());
    assert!(report.contains("\"executable_modules\":1"), "{report}");
    let artifact = package.artifact("Lib.Top");
    let ir_path = artifact.with_extension("ir");
    let logical = family_bytes(&package, "Lib.Top");
    let executable = std::fs::read(&ir_path).unwrap();
    let snapshot = package.0.join(".lake/build/fln-build.snapshot");
    success(&build());
    assert_eq!(family_bytes(&package, "Lib.Top"), logical);
    assert_eq!(std::fs::read(&ir_path).unwrap(), executable);
    let previous_snapshot = std::fs::read(&snapshot).unwrap();

    // An opaque declaration cannot be inlined from its logical public body.
    // This consumer therefore needs the exact executable companion we emitted.
    let consumer = Package::new("name = \"opaque_consumer\"\n");
    consumer.write(
        "Consumer.lean",
        concat!(
            "import Lib.Top\n",
            "#eval Lib.answer\n",
            "#eval Lib.choose true 17 23\n",
            "#eval Lib.choose false 17 23\n",
        ),
    );
    let import_paths = [package.0.join(".lake/build/lib/lean"), lib.clone()];
    let search = std::env::join_paths(import_paths).unwrap();
    let output = Command::new(&reference)
        .arg(consumer.0.join("Consumer.lean"))
        .current_dir(&consumer.0)
        .env("LEAN_PATH", &search)
        .output()
        .unwrap();
    assert_eq!(success(&output), "42\n17\n23\n");

    // Both logical readers must still refuse unfolding the opaque body. The
    // reflexive control separates opacity from a broken import or tactic path.
    for (index, (body, accepted)) in [
        ("example : Lib.answer = Lib.answer := by rfl", true),
        ("example : Lib.answer = 42 := by rfl", false),
    ]
    .into_iter()
    .enumerate()
    {
        let file = consumer.0.join(format!("Opacity{index}.lean"));
        std::fs::write(
            &file,
            format!("prelude\nimport Init.Core\nimport Lib.Top\n{body}\n"),
        )
        .unwrap();
        let native = Command::new(env!("CARGO_BIN_EXE_fln"))
            .args(["check-source", "--json", "--import-posture", "recheck"])
            .arg(&file)
            .current_dir(&consumer.0)
            .env("LEAN_PATH", &search)
            .env("FLN_IMPORT_REUSE_DIR", consumer.0.join(".records"))
            .output()
            .unwrap();
        assert_eq!(
            native.status.code(),
            Some(if accepted { 0 } else { 1 }),
            "native opacity control: {native:?}"
        );
        let pinned = Command::new(&reference)
            .arg(&file)
            .current_dir(&consumer.0)
            .env("LEAN_PATH", &search)
            .output()
            .unwrap();
        assert_eq!(
            pinned.status.success(),
            accepted,
            "pinned opacity control: {pinned:?}"
        );
    }

    // Unsafe opaque declarations stay refused at the IR safety boundary
    // (`ir.rs`; unsafe defs are exported since commit 216631ae3f). Refusal
    // must preserve the last-good safe opaque artifact family.
    package.write(
        "Lib/Top.lean",
        format!("{source}public unsafe opaque Lib.unsafeValue : Nat := 9\n"),
    );
    let refused = unsupported_failure(&build());
    assert!(
        refused.contains("unsafe or partial source export"),
        "{refused}"
    );
    assert_eq!(family_bytes(&package, "Lib.Top"), logical);
    assert_eq!(std::fs::read(&ir_path).unwrap(), executable);
    assert_eq!(std::fs::read(&snapshot).unwrap(), previous_snapshot);
}

fn family_bytes(package: &Package, module: &str) -> Vec<Vec<u8>> {
    FAMILY_PARTS
        .iter()
        .map(|part| std::fs::read(package.artifact(module).with_extension(part)).unwrap())
        .collect()
}

/// Keep the pin's real bootstrap, including cond's exposed matcher, the
/// Decidable disjunction's dotted branches and the two-list recursive proof.
/// None of these declarations can be supplied by an import or a source seed.
#[test]
fn prelude_through_list_has_dec_eq_exports_a_recheckable_module_family() {
    let source = include_str!("../../../vendor/lean4-src/src/Init/Prelude.lean");
    let (prefix, _) = source
        .split_once("\ninstance {α : Type u} [DecidableEq α] : DecidableEq (List α)")
        .expect("declaration immediately following List.hasDecEq in the pinned Prelude");
    let package = Package::new("name = \"bootstrap\"\n[[lean_lib]]\nname = \"Init\"\n");
    package.write("Init/Prelude.lean", prefix);
    let cold = success(&package.build(&["+Init.Prelude:olean"]));
    assert!(cold.contains("\"module_elaborations\":1"), "{cold}");
    let parts = family_bytes(&package, "Init.Prelude");
    assert!(parts.iter().all(|bytes| !bytes.is_empty()));
    let constants = inspect(&package.artifact("Init.Prelude"));
    for name in ["cond.match_1", "List.hasDecEq"] {
        assert!(
            constants.contains(&format!(" def {name} ")),
            "missing {name} in the checked Prelude prefix"
        );
    }
    let report = success(
        &Command::new(env!("CARGO_BIN_EXE_fln"))
            .args(["check-module", "--json", "Init.Prelude"])
            .arg(package.0.join(".lake/build/lib/lean"))
            .output()
            .unwrap(),
    );
    assert!(report.contains("\"authority\":true"), "{report}");
    assert!(
        report.contains("\"checkers\":[\"k1\",\"independent\"]"),
        "{report}"
    );
}

#[test]
fn module_families_build_rebuild_and_reimport_with_public_visibility() {
    let package = module_library();
    let targets = ["+Lib.Top:olean", "+Lib.Base:olean"];
    let report = success(&package.build(&targets));
    assert!(report.contains("\"modules_built\":2"), "{report}");
    for module in ["Lib.Base", "Lib.Top"] {
        for part in FAMILY_PARTS {
            let path = package.artifact(module).with_extension(part);
            assert!(path.is_file(), "{}", path.display());
            assert!(report.contains(&path.display().to_string()), "{report}");
        }
        assert!(!package.artifact(module).with_extension("ir").exists());
    }
    let original = family_bytes(&package, "Lib.Base");
    success(&package.build(&targets));
    assert_eq!(family_bytes(&package, "Lib.Base"), original);
    for part in FAMILY_PARTS {
        std::fs::write(package.artifact("Lib.Base").with_extension(part), b"forged").unwrap();
    }
    success(&package.build(&targets));
    assert_eq!(family_bytes(&package, "Lib.Base"), original);

    // Separate packages and processes consume only the published artifact search
    // path. No source fallback can accidentally make the companions unnecessary.
    let client = Package::new("name = \"consumer\"\n[[lean_lib]]\nname = \"Consumer\"\n");
    client.write(
        "Consumer.lean",
        "module\nprelude\npublic import Lib.Top\npublic theorem consumerProof (P : Prop) (h : P) : P := forwards P h\n",
    );
    let library = package.0.join(".lake/build/lib/lean");
    let output = Command::new(env!("CARGO_BIN_EXE_lake"))
        .arg("--dir")
        .arg(&client.0)
        .args(["--json", "build", "+Consumer:olean"])
        .env("LEAN_PATH", &library)
        .env("FLN_IMPORT_REUSE_DIR", client.0.join(".records"))
        .output()
        .unwrap();
    success(&output);
    assert_eq!(family_bytes(&client, "Consumer").len(), 3);
    let search = std::env::join_paths([client.0.join(".lake/build/lib/lean"), library]).unwrap();
    let probes = Package::new("name = \"probes\"\n");
    let cases = [
        (
            "theorem use (P : Token -> Prop) (x : Token) (h : P x) : P (identity x) := h\ntheorem useProof (P : Prop) (h : P) : P := consumerProof P h",
            true,
        ),
        (
            "theorem wrong (P : Token -> Prop) (h : P Token.left) : P (identity Token.right) := h",
            false,
        ),
        ("def stolen (x : Token) : Token := hidden x", false),
        (
            "theorem stolen (P : Prop) (h : P) : P := localProof P h",
            false,
        ),
    ];
    let reference = pinned_family_reference();
    for (index, (body, accepted)) in cases.into_iter().enumerate() {
        let file = format!("Probe{index}.lean");
        probes.write(&file, format!("module\nprelude\nimport Consumer\n{body}\n"));
        let output = Command::new(env!("CARGO_BIN_EXE_fln"))
            .args(["check-source", "--json", "--import-posture", "recheck"])
            .arg(probes.0.join(&file))
            .current_dir(&probes.0)
            .env("LEAN_PATH", &search)
            .env("FLN_IMPORT_REUSE_DIR", probes.0.join(".records"))
            .output()
            .unwrap();
        assert_eq!(
            output.status.code(),
            Some(if accepted { 0 } else { 1 }),
            "{file}: {output:?}"
        );
        if let Some(binary) = &reference {
            let output = Command::new(binary)
                .arg(probes.0.join(&file))
                .current_dir(&probes.0)
                .env("LEAN_PATH", &search)
                .output()
                .unwrap();
            assert_eq!(
                output.status.success(),
                accepted,
                "pinned Reference {file}: {output:?}"
            );
        }
    }
}

fn pinned_family_reference() -> Option<PathBuf> {
    let row = include_str!("../../../SUITE.lock")
        .lines()
        .find(|line| line.starts_with("reference leanprover/lean4 "))
        .unwrap();
    let field = |key: &str| {
        row.split_whitespace()
            .find_map(|word| word.strip_prefix(key))
            .unwrap()
    };
    let binary = std::env::var_os("FLN_REFERENCE_LEAN")
        .or_else(|| std::env::var_os("FLN_REFERENCE_BIN"))
        .map(PathBuf::from)
        .or_else(|| {
            std::env::var_os("FLN_REFERENCE_LIB")
                .map(|lib| PathBuf::from(lib).join("../../bin/lean"))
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
    let Some(binary) = binary else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "pinned Reference required"
        );
        eprintln!("SKIP: pinned Reference absent; native artifact reimports still run");
        return None;
    };
    let output = Command::new(&binary).arg("--githash").output().unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(
        String::from_utf8(output.stdout).unwrap().trim(),
        field("commit=")
    );
    Some(binary)
}

#[test]
fn cached_constructor_reusing_an_argument_survives_separate_world_replay() {
    let Some(reference) = pinned_family_reference() else {
        return;
    };
    let library = reference.parent().unwrap().join("../lib/lean");
    let package = Package::new(CONFIG);
    package.write(
        "Lib.lean",
        r#"module
prelude
public import Init.Prelude
public section
inductive Label where
  | start
  | field (pre : Label) (key : String)
  | index (pre : Label) (n : Nat)
with
  @[computed_field, inline] size : Label → Nat
    | .start => 1
    | .field pre _ => Nat.add 1 pre.size
    | .index _ n => n
"#,
    );
    let build = || success(&package.build_with_lean_path(&["+Lib:olean"], &library));
    let images = || {
        ["olean", "olean.server", "olean.private"].map(|extension| {
            std::fs::read(package.artifact("Lib").with_extension(extension)).unwrap()
        })
    };
    let cold = build();
    assert!(cold.contains("\"module_elaborations\":1"), "{cold}");
    let original = images();
    let warm = build();
    assert!(warm.contains("\"modules_cached\":1"), "{warm}");
    assert!(warm.contains("\"module_elaborations\":0"), "{warm}");
    assert_eq!(images(), original);

    // An ordinary import also sees the checked, private getter bodies. A
    // malformed smart unfolding companion can leave these applications stuck
    // even though the direct recursor reduces and both Lake builds succeeded.
    let search = std::env::join_paths([package.0.join(".lake/build/lib/lean"), library]).unwrap();
    let check = |file: &str| {
        Command::new(&reference)
            .current_dir(&package.0)
            .env("LEAN_PATH", &search)
            .arg(file)
            .output()
            .unwrap()
    };
    package.write(
        "Consumer.lean",
        r#"prelude
import Lib
theorem base : Eq (Label.size Label.start) 1 := Eq.refl _
theorem step : Eq (Label.size (Label.field Label.start "λ")) 2 := Eq.refl _
theorem wide : Eq (Label.size (Label.index Label.start 18446744073709551616)) 18446744073709551616 := Eq.refl _
"#,
    );
    success(&check("Consumer.lean"));
    package.write(
        "Wrong.lean",
        "prelude\nimport Lib\ntheorem wrong : Eq (Label.size (Label.index Label.start 73)) 74 := Eq.refl 73\n",
    );
    let wrong = check("Wrong.lean");
    assert_eq!(wrong.status.code(), Some(1), "{wrong:?}");
    assert!(
        String::from_utf8_lossy(&wrong.stdout).contains("Type mismatch"),
        "{wrong:?}"
    );

    // The compiler's local constructor stores n in two slots. The inline
    // projection selects only n, so the pin drops s from the reduced entry.
    package.write(
        "Lib/Pick.lean",
        r#"module
prelude
public import Lib
public def wide (s : String) (n : Nat) : Nat :=
  Label.size (Label.index (Label.field Label.start s) n)
"#,
    );
    let library = reference.parent().unwrap().join("../lib/lean");
    success(&package.build_with_lean_path(&["+Lib.Pick:ir"], &library));
    let ir = package.artifact("Lib.Pick").with_extension("ir");
    let module = fln::decode_ir_artifact(&std::fs::read(&ir).unwrap(), 64 << 20).unwrap();
    use fln_olean::ir::{IrArg, IrStmt, IrTerminal};
    for (entry, arity) in [("wide", 2), ("wide._redArg", 1)] {
        assert!(
            module.decls.iter().any(|row| matches!(row,
                fln::IrDecl::Function { name, params, body, .. } if name.to_display_string() == entry
                    && params.len() == arity && params.iter().all(|p| p.borrow)
                    && matches!(body.stmts.as_slice(), [IrStmt::Inc { x, checked: true, n: 1, .. }] if *x == params[arity-1].x)
                    && matches!(body.terminal.as_ref(), IrTerminal::Ret(IrArg::Var(x)) if *x == params[arity-1].x)
            )),
            "{entry}"
        );
        if let Some(partition) = emitted_ir_partition() {
            let mut command = Command::new(env!("CARGO_BIN_EXE_fln"));
            command
                .args(["ir", "run", "--json", "--entry", entry, "--partition"])
                .arg(partition);
            if arity == 2 {
                command.args(["--string", "λ"]);
            }
            command.args(["--nat", "18446744073709551616"]).arg(&ir);
            for row in &module.decls {
                command
                    .arg("--user-key")
                    .arg(emitted_ir_name_key(row.name()));
            }
            let report = success(&command.output().unwrap());
            assert!(
                report.contains("\"value\":18446744073709551616,"),
                "{report}"
            );
        }
    }

    // The parameter copy must not license eliminating a call that has
    // not itself been proved to be a tree of the validated constructors.
    package.write(
        "Lib/Indirect.lean",
        r#"module
prelude
public import Lib
public section
def makePath (s : String) : Label := Label.field Label.start s
def indirect (s : String) (n : Nat) := Label.size (Label.index (makePath s) n)
"#,
    );
    let report =
        unsupported_failure(&package.build_with_lean_path(&["+Lib.Indirect:ir"], &library));
    assert!(report.contains("specializable source call"), "{report}");
    assert!(
        !package
            .artifact("Lib.Indirect")
            .with_extension("ir")
            .exists()
    );
}

// The imported Prelude comes from Lake, including its private recursion
// workers. The oracle uses its ordinary Init for the #eval printers.
fn exercise_source_prelude(client: &Package, library: &Path, reference: Option<&Path>) {
    let program = r#"def named (s : String) (n : Nat) : Lean.Name :=
  Lean.Name.num (Lean.Name.str Lean.Name.anonymous s) n
def namedHash (s : String) (n : Nat) : Nat :=
  BitVec.toNat (UInt64.toBitVec (Lean.Name.hash (named s n)))
def lastNumber (x : Lean.Name) : Nat := match x with
  | .anonymous => 1
  | .str _ _ => 2
  | .num _ n => n
def cmp (a b : Nat) : Nat := match Nat.decLt a b with
  | .isTrue _ => 42
  | .isFalse _ => 8
def eqChoice (a b : Nat) : Nat := match Nat.decEq a b with
  | .isTrue _ => 31
  | .isFalse _ => 21
def leChoice (a b : Nat) : Nat := match Nat.decLe a b with
  | .isTrue _ => 77
  | .isFalse _ => 33
#eval lastNumber (named "λ" 73)
#eval lastNumber (named "λ🙂" 18446744073709551616)
#eval namedHash "λ🙂" 73
#eval namedHash "λ🙂" 18446744073709551615
#eval namedHash "λ🙂" 18446744073709551616
#eval namedHash "λ🙂" 17
#eval cmp 7 7
#eval cmp 7 8
#eval eqChoice 7 7
#eval eqChoice 7 8
#eval leChoice 7 7
#eval leChoice 8 7
#eval Nat.sub (Nat.mul 7 9) (Nat.pow 2 3)
#eval Nat.ble 42 42
#eval Nat.beq 0 1

#eval Nat.div 340282366920938463463374607431768211507 97
#eval Nat.mod 340282366920938463463374607431768211507 97
#eval Nat.div 123 0
#eval Nat.mod 123 0
def chooseText (a b : String) : Nat := match String.decEq a b with
  | .isTrue _ => 42
  | .isFalse _ => 8
def pickLetter (a b : Char) : Nat := match instDecidableEqChar a b with
  | .isTrue _ => 42
  | .isFalse _ => 8
def sizeChars (a b : Nat) : Nat :=
  String.utf8ByteSize (String.ofList (List.cons (Char.ofNat a) (List.cons (Char.ofNat b) List.nil)))
#eval String.utf8ByteSize "λ🙂"
#eval String.utf8ByteSize ""
#eval chooseText "λ🙂" "λ🙂"
#eval chooseText "a" "b"
#eval Char.utf8Size (Char.ofNat 128578)
#eval UInt32.toNat (Char.val (Char.ofNat 955))
#eval UInt32.toNat (Char.val (Char.ofNat 55296))
#eval UInt32.toNat (Char.val (Char.ofNat 128578))
#eval pickLetter (Char.ofNat 955) (Char.ofNat 955)
#eval pickLetter (Char.ofNat 955) (Char.ofNat 956)
#eval String.utf8ByteSize (String.ofList (List.cons (Char.ofNat 955) List.nil))
#eval sizeChars 955 128578
"#;
    let expected = [
        "73",
        "18446744073709551616",
        "6348203099626296291",
        "5476939109064811536",
        "1241495806796008814",
        "1241495806796008814",
        "8",
        "42",
        "31",
        "21",
        "77",
        "33",
        "55",
        "true",
        "false",
        "3508065638360190344983243375585239293",
        "86",
        "0",
        "123",
        "6",
        "0",
        "42",
        "8",
        "4",
        "955",
        "0",
        "128578",
        "42",
        "8",
        "2",
        "6",
    ];
    // In a `module`, `#eval` runs only what a `meta` import makes available.
    client.write(
        "Exercise.lean",
        format!(
            "module\nprelude\npublic import Init.Prelude\npublic meta import Init.Prelude\npublic section\n{program}"
        ),
    );
    let report = success(
        &Command::new(env!("CARGO_BIN_EXE_fln"))
            .current_dir(&client.0)
            .env("LEAN_PATH", library)
            .env("FLN_IMPORT_REUSE_DIR", client.0.join(".records"))
            .args(["run", "--json", "Exercise.lean"])
            .output()
            .unwrap(),
    );
    assert!(report.contains("\"authority\":true"), "{report}");
    // Keep numbers above u64::MAX exact.
    let values = report
        .split("\"value\":")
        .skip(1)
        .map(|field| field.split_once(',').unwrap().0)
        .collect::<Vec<_>>();
    assert_eq!(values, expected, "{report}");
    if let Some(reference) = reference {
        client.write("Oracle.lean", program);
        let oracle = success(
            &Command::new(reference)
                .current_dir(&client.0)
                .env_remove("LEAN_PATH")
                .args(["-j1", "Oracle.lean"])
                .output()
                .unwrap(),
        );
        assert_eq!(oracle.lines().collect::<Vec<_>>(), values);
    }
}

#[test]
fn source_prelude_compiles_literals_and_unboxes_renamed_dictionaries() {
    let package = Package::new("name = \"bootstrap\"\n[[lean_lib]]\nname = \"Init\"\n");
    package.write(
        "Init/Prelude.lean",
        include_str!("../../../vendor/lean4-src/src/Init/Prelude.lean"),
    );
    success(&package.build(&["+Init.Prelude:olean"]));
    let library = package.0.join(".lake/build/lib/lean");
    let prelude = package.artifact("Init.Prelude");
    assert!(!prelude.with_extension("ir").exists());
    let logical = std::fs::read(&prelude).unwrap();
    let view = fln_olean::region::OleanView::parse(&logical).unwrap();
    let blocks = view
        .extension_payloads(Default::default(), 64 << 20)
        .unwrap();
    let headers = fln_olean::ir::decode_ir(&blocks, Default::default()).unwrap();
    let tag_lookup = |module: &fln_olean::ir::IrModule| {
        module
            .decls
            .iter()
            .filter(|d| {
                matches!(
                    d.name().to_display_string().as_str(),
                    "getObjTagNat" | "getObjTagNat._boxed"
                )
            })
            .cloned()
            .collect::<Vec<_>>()
    };
    let tags = tag_lookup(&headers);
    assert_eq!(tags.len(), 2);
    let warm = package.build(&["+Init.Prelude:olean"]);
    success(&warm);
    assert!(String::from_utf8_lossy(&warm.stdout).contains("\"modules_cached\":1"));
    assert_eq!(std::fs::read(&prelude).unwrap(), logical);
    // Export actual quotations through both their helper and raw conversion
    // contracts. Only the freshly built Prelude is on the library path.
    let notation = Package::new(
        "name = \"notation\"\n[[lean_lib]]\nname = \"Selected\"\nroots = [\"Init.Coe\", \"Init.Notation\"]\n",
    );
    notation.write(
        "Init/Coe.lean",
        include_str!("../../../vendor/lean4-src/src/Init/Coe.lean"),
    );
    notation.write(
        "Init/Notation.lean",
        include_str!("../../../vendor/lean4-src/src/Init/Notation.lean"),
    );
    success(&notation.build_with_lean_path(&["+Init.Notation:ir"], &library));
    let artifact = notation.artifact("Init.Notation");
    let emitted = fln::imported_ir::decode_ir_artifact_with_sig(
        &std::fs::read(artifact.with_extension("ir")).unwrap(),
        Some(&std::fs::read(artifact.with_extension("ir.sig")).unwrap()),
        64 << 20,
    )
    .unwrap();
    assert!(!emitted.decls.is_empty());
    let client = Package::new(CONFIG);
    let literal = "module\nprelude\npublic import Init.Prelude\npublic def answer : Nat := 42\n";
    client.write("Literal.lean", literal);
    let native = Package::new("name = \"literal\"\n[[lean_lib]]\nname = \"Literal\"\n");
    native.write("Literal.lean", literal);
    success(&native.build_with_lean_path(&["+Literal:ir"], &library));
    let bytes = std::fs::read(native.artifact("Literal").with_extension("ir")).unwrap();
    let view = fln_olean::region::OleanView::parse(&bytes).unwrap();
    let blocks = view
        .extension_payloads(Default::default(), 4 << 20)
        .unwrap();
    let direct = fln_olean::ir::decode_ir(&blocks, Default::default()).unwrap();
    assert_eq!(direct.decls.len(), 1);
    assert_eq!(direct.decls[0].name().to_display_string(), "answer");

    // The structural Nat.add in a source-built Prelude has a checked
    // obligation and a direct Nat.rec worker. A literal alone never exercises
    // the recognition of that implementation or its executable closure.
    let arithmetic = Package::new("name = \"arith\"\n[[lean_lib]]\nname = \"Arith\"\n");
    arithmetic.write(
        "Arith.lean",
        "module\nprelude\npublic import Init.Prelude\npublic def plus (x y : Nat) := Nat.add x y\n",
    );
    success(&arithmetic.build_with_lean_path(&["+Arith:ir"], &library));
    let path = arithmetic.artifact("Arith").with_extension("ir");
    let cold = std::fs::read(&path).unwrap();
    let module = fln::decode_ir_artifact(&cold, 64 << 20).unwrap();
    assert!(module.decls.iter().any(|declaration| matches!(declaration,
        fln::IrDecl::Function { name, params, .. } if name.to_display_string() == "plus"
            && params.len() == 2 && params.iter().all(|p| p.borrow))));
    let replay = success(&arithmetic.build_with_lean_path(&["+Arith:ir"], &library));
    assert!(replay.contains("\"module_elaborations\":0"), "{replay}");
    assert_eq!(std::fs::read(&path).unwrap(), cold);
    if let Some(partition) = emitted_ir_partition() {
        let mut run = Command::new(env!("CARGO_BIN_EXE_fln"));
        run.args(["ir", "run", "--json", "--entry", "plus", "--partition"])
            .arg(partition)
            .args(["--nat", "19", "--nat", "23"])
            .arg(&path);
        for entry in &module.decls {
            run.arg("--user-key").arg(emitted_ir_name_key(entry.name()));
        }
        let report = success(&run.output().unwrap());
        assert!(report.contains("\"value\":42,"), "{report}");
    }
    let compile = |reference: &Path, module: &str, root: &Path| {
        let output = Command::new(reference)
            .current_dir(&client.0)
            .env("LEAN_PATH", root)
            .args([
                "-j1",
                "-o",
                &format!("{module}.olean"),
                &format!("{module}.lean"),
            ])
            .output()
            .unwrap();
        success(&output);
        let bytes = std::fs::read(client.0.join(format!("{module}.ir"))).unwrap();
        let sig = std::fs::read(client.0.join(format!("{module}.ir.sig"))).unwrap();
        let view = fln_olean::region::OleanView::parse_with_dependencies(&bytes, &[&sig]).unwrap();
        let blocks = view
            .extension_payloads(Default::default(), 4 << 20)
            .unwrap();
        fln_olean::ir::decode_ir(&blocks, Default::default()).unwrap()
    };
    let reference = pinned_family_reference();
    exercise_source_prelude(&client, &library, reference.as_deref());
    if let Some(reference) = &reference {
        let pin = reference.parent().unwrap().join("../lib/lean");
        // A closed numeral can compute without the imported matcher row.
        // A variable exercises smart unfolding of the exported Nat.add.
        client.write(
            "Variable.lean",
            "prelude\nimport Init.Prelude\ntheorem add_zero (n : Nat) : Eq (Nat.add n 0) n := Eq.refl n\n",
        );
        for root in [&pin, &library] {
            success(
                &Command::new(reference)
                    .current_dir(&client.0)
                    .env("LEAN_PATH", root)
                    .args(["-j1", "Variable.lean"])
                    .output()
                    .unwrap(),
            );
        }
        let expected = compile(reference, "Literal", &pin);
        assert_eq!(expected.decls.len(), 1);
        assert_eq!(expected.decls[0].name().to_display_string(), "answer");
        assert_eq!(direct.decls, expected.decls);
        let actual = compile(reference, "Literal", &library);
        assert_eq!(actual.decls, expected.decls);
        // The reference compiler synthesizes a call to the tag extern when
        // deriving a new constructor index, even in a file with no literals.
        let pinned = std::fs::read(pin.join("Init/Prelude.olean")).unwrap();
        let view = fln_olean::region::OleanView::parse(&pinned).unwrap();
        let blocks = view
            .extension_payloads(Default::default(), 64 << 20)
            .unwrap();
        let oracle = fln_olean::ir::decode_ir(&blocks, Default::default()).unwrap();
        assert_eq!(tags, tag_lookup(&oracle));
        let replacements = |module: &fln_olean::ir::IrModule| {
            let mut entries = module
                .decls
                .iter()
                .filter(|d| {
                    let name = d.name().to_display_string();
                    name.starts_with("Lean.Name.") && name.contains("._override")
                })
                .cloned()
                .collect::<Vec<_>>();
            entries.sort_by(|a, b| a.name().quick_cmp(b.name()));
            entries
        };
        let expected = replacements(&oracle);
        assert_eq!(expected.len(), 7);
        assert_eq!(replacements(&headers), expected);
        client.write(
            "NameClient.lean",
            r#"module
prelude
public import Init.Prelude
public section
def named (s : String) (n : Nat) : Lean.Name :=
  Lean.Name.num (Lean.Name.str Lean.Name.anonymous s) n
def namedHash (s : String) (n : Nat) : UInt64 := Lean.Name.hash (named s n)
def lastNumber (x : Lean.Name) : Nat := match x with
  | .anonymous => 1
  | .str _ _ => 2
  | .num _ n => n
def answer : Nat := lastNumber (named "λ" 73)
"#,
        );
        let expected = compile(reference, "NameClient", &pin);
        let ir = client.0.join("NameClient.ir");
        let expected_bytes = std::fs::read(&ir).unwrap();
        let actual = compile(reference, "NameClient", &library);
        assert!(!expected.decls.is_empty());
        assert_eq!(actual.decls, expected.decls);
        assert_eq!(std::fs::read(&ir).unwrap(), expected_bytes);
        if let Some(partition) = emitted_ir_partition() {
            let hash =
                fln_core::name::Name::num(fln_core::name::Name::from_components(["λ"]), 73).hash();
            let output = Command::new(env!("CARGO_BIN_EXE_fln"))
                .args(["ir", "run", "--json", "--entry", "namedHash", "--partition"])
                .arg(partition)
                .args(["--user", "namedHash", "--user", "named"])
                .args(["--string", "λ", "--nat", "73"])
                .arg(&ir)
                .output()
                .unwrap();
            let report = success(&output);
            assert!(report.contains(&format!("\"value\":{hash},")), "{report}");
            assert!(
                report.contains("mirror:Lean.Name.str._override"),
                "{report}"
            );
            assert!(
                report.contains("mirror:Lean.Name.num._override"),
                "{report}"
            );
        }
        client.write(
            "Inspect.lean",
            "module\nprelude\npublic import Init.Prelude\npublic section\n\
             inductive Switch where | left | right (value : Nat)\n\
             def pick (tag : Switch) : Nat := match tag with\n\
             | .left => 0\n| .right n => n\n",
        );
        let expected = compile(reference, "Inspect", &pin);
        let actual = compile(reference, "Inspect", &library);
        assert_eq!(actual.decls, expected.decls);
    }
    let producer = Package::new(CONFIG);
    let source = "module\nprelude\npublic import Init.Prelude\npublic section\n\
                  @[expose] def repack (x : Nat) : OfNat Nat x := @OfNat.mk Nat x x\n";
    producer.write("Lib.lean", source);
    success(&producer.build_with_lean_path(&["+Lib:ir"], &library));
    let product = producer.artifact("Lib");
    let bytes = std::fs::read(product.with_extension("ir")).unwrap();
    let view = fln_olean::region::OleanView::parse(&bytes).unwrap();
    let blocks = view
        .extension_payloads(Default::default(), 4 << 20)
        .unwrap();
    let ir = fln_olean::ir::decode_ir(&blocks, Default::default()).unwrap();
    let loader = |decl: &fln_olean::ir::IrDecl| decl.name().to_display_string();
    assert_eq!(
        ir.decls.iter().map(loader).collect::<Vec<_>>(),
        ["repack", "repack._boxed"]
    );
    if let Some(reference) = &reference {
        client.write("Lib.lean", source);
        let pin = reference.parent().unwrap().join("../lib/lean");
        assert_eq!(ir.decls, compile(reference, "Lib", &pin).decls);
    }

    // Each decoy has the same type as repack. Only the first body and
    // calling policy justify publishing the identity and its adapter.
    let controls = format!(
        "{source}\
         def regular (x : Nat) : OfNat Nat x := @OfNat.mk Nat x x\n\
         @[expose] def changed (x : Nat) : OfNat Nat x := @OfNat.mk Nat x (Nat.succ x)\n\
         @[expose] noncomputable def logical (x : Nat) : OfNat Nat x := @OfNat.mk Nat x x\n\
         @[expose, implemented_by changed]\n\
         def replaced (x : Nat) : OfNat Nat x := @OfNat.mk Nat x x\n\
         @[expose, noinline] def hidden (x : Nat) : OfNat Nat x := @OfNat.mk Nat x x\n\
         private def internalOnly (x : Nat) : OfNat Nat x := @OfNat.mk Nat x x\n\
         @[expose] def occupied (x : Nat) : OfNat Nat x := @OfNat.mk Nat x x\n\
         def occupied._boxed (x : Nat) : Nat := Nat.succ x\n"
    );
    // Use a fresh build. Lake must rebuild installed IR companions on
    // edits, which would also require compiling every decoy as executable.
    let logical = Package::new(CONFIG);
    logical.write("Lib.lean", controls);
    success(&logical.build_with_lean_path(&["+Lib:olean"], &library));
    let artifact = logical.artifact("Lib");
    assert!(!artifact.with_extension("ir").exists());
    let bytes = std::fs::read(artifact).unwrap();
    let view = fln_olean::region::OleanView::parse(&bytes).unwrap();
    let blocks = view
        .extension_payloads(Default::default(), 4 << 20)
        .unwrap();
    let exported = fln_olean::ir::decode_ir(&blocks, Default::default()).unwrap();
    assert_eq!(
        exported.decls.iter().map(loader).collect::<Vec<_>>(),
        ir.decls.iter().map(loader).collect::<Vec<_>>()
    );
}

#[test]
fn polymorphic_extern_interfaces_preserve_borrowing_and_compilation_time_tags() {
    use fln_olean::ir::{IrDecl, IrType};

    let Some(reference) = pinned_family_reference() else {
        return;
    };
    let pin = reference.parent().unwrap().join("../lib/lean");
    let library = Package::new(CONFIG);
    let source = concat!(
        "module\nprelude\npublic import Init.Prelude\npublic section\n",
        "@[extern \"tag_observation\", tagged_return]\n",
        "unsafe opaque observeTag {α : Sort u} (x : @& α) : Nat\n",
        "@[extern \"late_observation\"]\n",
        "unsafe opaque inspectValue {α : Type} (x : α) : Nat\n",
        "attribute [tagged_return] inspectValue\n",
    );
    library.write("Lib.lean", source);
    let read = |path: &Path| {
        let bytes = std::fs::read(path).unwrap();
        let view = fln_olean::region::OleanView::parse(&bytes).unwrap();
        let blocks = view
            .extension_payloads(Default::default(), 4 << 20)
            .unwrap();
        fln_olean::ir::decode_ir(&blocks, Default::default()).unwrap()
    };
    let output = Command::new(reference)
        .current_dir(&library.0)
        .env("LEAN_PATH", &pin)
        .args(["-j1", "-o", "Lib.olean", "Lib.lean"])
        .output()
        .unwrap();
    success(&output);
    let expected = read(&library.0.join("Lib.olean"));
    assert_eq!(expected.decls.len(), 4);
    for facet in ["+Lib:olean", "+Lib:ir"] {
        success(&library.build_with_lean_path(&[facet], &pin));
        let headers = read(&library.artifact("Lib"));
        assert_eq!(headers.decls, expected.decls);
        for (name, borrowed, result) in [
            ("observeTag", true, IrType::Tagged),
            ("inspectValue", false, IrType::TObject),
        ] {
            let Some(IrDecl::Extern {
                params, result: ty, ..
            }) = headers
                .decls
                .iter()
                .find(|d| d.name().to_display_string() == name)
            else {
                panic!("missing extern {name}");
            };
            assert_eq!(params.len(), 2);
            assert_eq!(params[0].ty, IrType::Erased);
            assert_eq!(params[1].ty, IrType::TObject);
            assert_eq!(params[1].borrow, borrowed);
            assert_eq!(*ty, result);
        }
    }
}

#[test]
fn applied_sum_exports_use_the_imported_layout_and_keep_last_good_products() {
    use fln::imported_ir::{VerifiedPartition, compile, decode_ir_artifact_with_sig};

    // Only the logical data declarations are imported. All executable code
    // under test comes from a separate, freshly compiled consumer.
    let schema = Package::new(
        "name = \"data\"\n[[lean_lib]]\nname = \"Init\"\n[[lean_lib]]\nname = \"Schema\"\n",
    );
    schema.write(
        "Init/Prelude.lean",
        include_str!("../../../vendor/lean4-src/src/Init/Prelude.lean"),
    );
    schema.write(
        "Schema.lean",
        r#"module
prelude
public import Init.Prelude
public section
inductive Envelope (α β : Type) where
  | empty
  | pair (left : α) (right : β)
inductive Flip (α : Type) where
  | filled (value : α)
  | empty
inductive Marked (α : Type) where
  | empty
  | filled (value : α) (tag : Bool)
inductive Stamped (α : Type) where
  | empty
  | filled (value : α) (h : True)
"#,
    );
    success(&schema.build(&["+Schema:olean"]));
    let library = schema.0.join(".lake/build/lib/lean");
    let client = Package::new("name = \"client\"\n[[lean_lib]]\nname = \"Variants\"\n");
    client.write(
        "Variants.lean",
        r#"module
prelude
public import Schema
public section
def absent : Option Nat := @Option.none Nat
def present : Option Nat := @Option.some Nat 42
def gift (n : Nat) : Option Nat := @Option.some Nat n
def carry (x : Option Nat) : Option Nat := x
def text : Option String := @Option.some String "hello"
def flag : Option Bool := @Option.some Bool Bool.true
def many : List Nat := @List.cons Nat 11 (@List.cons Nat 22 (@List.nil Nat))
def readBack (x : Option Nat) : Nat := match x with
  | .none => 19
  | .some n => n
def result : Nat := readBack present
def fallback : Nat := readBack absent
def envelope : Envelope Bool Nat := @Envelope.pair Bool Nat Bool.true 23
inductive Parcel (α β : Type) where
  | empty
  | pair (left : α) (right : β)
def parcel : Parcel String Nat := @Parcel.pair String Nat "package" 37
def ship (s : String) (n : Nat) : Parcel String Nat := @Parcel.pair String Nat s n
def pack (b : Bool) (_ : String) (n : Nat) : Envelope Bool Nat := @Envelope.pair Bool Nat b n
def skip (_ : Option Nat) : Nat := 7
"#,
    );
    success(&client.build_with_lean_path(&["+Variants:ir"], &library));
    let artifact = client.artifact("Variants");
    let ir = std::fs::read(artifact.with_extension("ir")).unwrap();
    let sig = std::fs::read(artifact.with_extension("ir.sig")).unwrap();
    let before = family_bytes(&client, "Variants");
    let build = || client.build_with_lean_path(&["+Variants:ir", "+Variants:ilean"], &library);
    let report = success(&build());
    assert!(report.contains("\"metadata_modules\":1"), "{report}");
    assert_eq!(family_bytes(&client, "Variants"), before);
    assert_eq!(std::fs::read(artifact.with_extension("ir")).unwrap(), ir);
    assert_eq!(
        std::fs::read(artifact.with_extension("ir.sig")).unwrap(),
        sig
    );
    let editor = std::fs::read(artifact.with_extension("ilean")).unwrap();
    let metadata = fln::decode_ilean(&editor, fln::IleanBudget::default()).unwrap();
    for (constructor, line) in [("Option.none", 12), ("Option.some", 13)] {
        let key = fln::IleanRefIdent::Const {
            module: "Init.Prelude".into(),
            name: constructor.into(),
        };
        let uses = &metadata.references[&key].usages;
        assert!(uses.iter().any(|site| {
            site.parent_decl.as_deref() == Some("readBack")
                && site.start_line == line
                && site.start_character == 4
                && site.end_character == 9
        }));
    }
    let pair = &metadata.references[&fln::IleanRefIdent::Const {
        module: "Variants".into(),
        name: "Parcel.pair".into(),
    }];
    assert_eq!(
        pair.definition.as_ref().unwrap().parent_decl.as_deref(),
        Some("Parcel")
    );
    assert_eq!(pair.usages.len(), 2);
    let module = decode_ir_artifact_with_sig(&ir, Some(&sig), 4 << 20).unwrap();
    let mut helpers: Vec<_> = module
        .decls
        .iter()
        .map(|d| d.name().to_display_string())
        .filter(|name| name.starts_with("Parcel."))
        .collect();
    helpers.sort();
    assert_eq!(
        helpers,
        [
            "Parcel.ctorElim",
            "Parcel.ctorElim._boxed",
            "Parcel.ctorElim._redArg",
            "Parcel.ctorIdx._impl",
            "Parcel.ctorIdx._impl._boxed",
            "Parcel.ctorIdx._impl._redArg",
            "Parcel.ctorIdx._impl._redArg._boxed",
            "Parcel.empty.elim",
            "Parcel.empty.elim._redArg",
            "Parcel.pair.elim",
            "Parcel.pair.elim._redArg",
        ]
    );
    if let Some(path) = emitted_ir_partition() {
        let policy =
            VerifiedPartition::from_pinned_tsv(&std::fs::read_to_string(path).unwrap()).unwrap();
        let users = module.decls.iter().map(|d| d.name().clone()).collect();
        let run = |entry: &str| {
            let compiled = compile(
                std::slice::from_ref(&module),
                &fln::Name::from_components([entry]),
                &[],
                &policy,
                &users,
                Default::default(),
            )
            .unwrap();
            let run = compiled.execute(fln::VmExecutionLimits::user_program(), None);
            let fln::Outcome::Complete(fln::VmExit::Returned(done)) = run.outcome else {
                panic!("Golem did not return from {entry}");
            };
            done.value
        };
        assert_eq!(run("absent").unbox(), 0);
        let present = run("present");
        assert_eq!(present.obj_tag(), 1);
        assert_eq!(present.try_ctor_child(0).unwrap().unbox(), 42);
        assert_eq!(run("flag").try_ctor_child(0).unwrap().unbox(), 1);
        assert_eq!(run("envelope").try_ctor_child(1).unwrap().unbox(), 23);
        assert_eq!(run("parcel").try_ctor_child(1).unwrap().unbox(), 37);
        assert_eq!(run("result").unbox(), 42);
        assert_eq!(run("fallback").unbox(), 19);
    }
    if let Some(reference) = pinned_family_reference() {
        client.write(
            "Check.lean",
            r#"import Lean
import Variants
open Lean
private unsafe def fetch (A : Type) (env : Environment) (n : Name) : IO A :=
  match env.evalConst A {} n (checkMeta := false) with
  | .error message => throw (IO.userError message)
  | .ok value => pure value
unsafe def main : IO Unit := do
  enableInitializersExecution
  let env ← importModules #[{ module := `Variants, isMeta := true }] {} (loadExts := true)
  let absent ← fetch (Option Nat) env `absent
  let present ← fetch (Option Nat) env `present
  let gift ← fetch (Nat → Option Nat) env `gift
  let carry ← fetch (Option Nat → Option Nat) env `carry
  let text ← fetch (Option String) env `text
  let flag ← fetch (Option Bool) env `flag
  let many ← fetch (List Nat) env `many
  let big := 2 ^ 100 + 37
  IO.println (absent == none)
  let some 42 := present | throw (IO.userError "wrong imported Option payload")
  IO.println (carry present == gift 42)
  IO.println (carry (gift big) == some big)
  IO.println (carry none == none)
  IO.println (text == some "hello")
  IO.println (flag == some true)
  IO.println (many == [11,22])
  let readBack ← fetch (Option Nat → Nat) env `readBack
  let result ← fetch Nat env `result
  let fallback ← fetch Nat env `fallback
  IO.println (readBack (some big) == big)
  IO.println (readBack none == 19)
  IO.println (result == 42)
  IO.println (fallback == 19)
  let parcel ← fetch (Parcel String Nat) env `parcel
  let ship ← fetch (String → Nat → Parcel String Nat) env `ship
  let pack ← fetch (Bool → String → Nat → Envelope Bool Nat) env `pack
  let reduced ← fetch (Bool → Nat → Envelope Bool Nat) env `pack._redArg
  IO.println (match pack true "ignored" big with | .pair b n => b && n == big | .empty => false)
  IO.println (match reduced false big with | .pair b n => !b && n == big | .empty => false)
  let skip ← fetch (Option Nat → Nat) env `skip
  IO.println (match parcel with | .pair left right => left == "package" && right == 37 | .empty => false)
  IO.println (skip (some big) == 7)
  let tag ← fetch (Parcel String Nat → Nat) env `Parcel.ctorIdx._impl._redArg
  let boxed ← fetch (Unit → Unit → Parcel String Nat → Nat) env `Parcel.ctorIdx._impl._boxed
  let redBox ← fetch (Parcel String Nat → Nat) env `Parcel.ctorIdx._impl._redArg._boxed
  for f in [tag, boxed () (), redBox] do
    IO.println (f .empty == 0)
    IO.println (f parcel == 1)
  IO.println (Parcel.ctorIdx parcel == 1)
  let empty ← fetch (Parcel String Nat → Nat → Nat) env `Parcel.empty.elim._redArg
  let pair ← fetch (Parcel String Nat → (String → Nat → Nat) → Nat) env `Parcel.pair.elim._redArg
  let choose ← fetch (Parcel String Nat → (String → Nat → Nat) → Nat) env `Parcel.ctorElim._redArg
  let boxedElim ← fetch (Unit → Unit → Unit → Nat → Parcel String Nat → Unit → (String → Nat → Nat) → Nat) env `Parcel.ctorElim._boxed
  let payload := Parcel.pair ("hello" ++ toString big) big
  let project := fun (s : String) (n : Nat) => if s == "hello" ++ toString big then n + 1 else 0
  IO.println (empty .empty big == big)
  IO.println (pair payload project == big + 1)
  IO.println (pair (ship ("hello" ++ toString big) big) project == big + 1)
  IO.println (choose payload project == big + 1)
  IO.println (boxedElim () () () 1 payload () project == big + 1)
  IO.println (pair parcel (fun s n => if s == "package" then n else 0) == 37)
"#,
        );
        let pin = reference.parent().unwrap().join("../lib/lean");
        // Keep the pin's own library complete when loading Lean itself.
        for part in FAMILY_PARTS {
            let bytes = std::fs::read(schema.artifact("Schema").with_extension(part)).unwrap();
            client.write(&format!("data/Schema.{part}"), bytes);
        }
        let paths =
            std::env::join_paths([artifact.parent().unwrap(), &client.0.join("data"), &pin])
                .unwrap();
        let output = Command::new(reference)
            .current_dir(&client.0)
            .env("LEAN_PATH", paths)
            .args(["-j1", "--run", "Check.lean"])
            .output()
            .unwrap();
        assert_eq!(success(&output), "true\n".repeat(28));
    }

    let family = family_bytes(&client, "Variants");
    let snapshot = client.0.join(".lake/build/fln-build.snapshot");
    let last_good = std::fs::read(&snapshot).unwrap();
    for value in [
        "Option (Option Nat) := @Option.none (Option Nat)",
        "Flip Nat := @Flip.empty Nat",
        "Marked Bool := @Marked.filled Bool Bool.true Bool.true",
        "Stamped Nat := @Stamped.empty Nat",
    ] {
        client.write(
            "Variants.lean",
            format!("module\nprelude\npublic import Schema\npublic def bad : {value}\n"),
        );
        let report = unsupported_failure(&build());
        assert!(report.contains("compiling `bad`"), "{report}");
        assert!(report.contains("source export carrier"), "{report}");
        assert_eq!(family_bytes(&client, "Variants"), family);
        assert_eq!(
            std::fs::read(artifact.with_extension("ilean")).unwrap(),
            editor
        );
        assert_eq!(std::fs::read(artifact.with_extension("ir")).unwrap(), ir);
        assert_eq!(
            std::fs::read(artifact.with_extension("ir.sig")).unwrap(),
            sig
        );
        assert_eq!(std::fs::read(&snapshot).unwrap(), last_good);
    }
}

#[test]
fn concrete_dictionary_closures_round_trip_syntax_and_keep_owned_list_elements() {
    let Some(reference) = pinned_family_reference() else {
        return;
    };
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .unwrap_or_else(|| reference.parent().unwrap().join("../lib/lean"));
    let package = Package::new("name = \"checked\"\n[[lean_lib]]\nname = \"Example\"\n");
    // Use fresh declaration names. The reference binary has built-in
    // implementations of the actual Init.Notation coercions.
    let source = r#"module
prelude
public import Init.Coe
public section
namespace Example
open Lean
def singleton : Coe SyntaxNodeKind SyntaxNodeKinds where
  coe k := List.cons k List.nil
def project {ks : SyntaxNodeKinds} : CoeOut (TSyntax ks) Syntax where
  coe stx := stx.raw
def inject : Coe Syntax (TSyntax (List.cons `rawStx List.nil)) where
  coe stx := ⟨stx⟩
def asSome {α : Type u} : Coe α (Option α) where
  coe := Option.some
class LiftNat (R : Type u) where
  apply : Nat → R
def identityNat : LiftNat Nat where
  apply n := n
@[expose, reducible] def castNat {R : Type u} [LiftNat R] : Nat → R :=
  LiftNat.apply
def wrapNat {R : Type u} [LiftNat R] : CoeTail Nat R where
  coe := castNat
def alsoWrapNat {R : Type u} [LiftNat R] : CoeHTCT Nat R where
  coe := castNat
end Example
"#;
    package.write("Example.lean", source);
    package.write("oracle/Example.lean", source);
    package.write(
        "Check.lean",
        r#"import Lean
open Lean
private unsafe def fetch (A : Type) (env : Environment) (n : Name) : IO A :=
  match env.evalConst A {} n (checkMeta := false) with
  | .error message => throw (IO.userError message)
  | .ok value => pure value
unsafe def main : IO Unit := do
  enableInitializersExecution
  let env ← importModules #[{ module := `Example, isMeta := true }] {} (loadExts := true)
  let single ← fetch (Name → List Name) env `Example.singleton
  let inject ← fetch (Syntax → Syntax) env `Example.inject
  let project ← fetch (List Name → Syntax → Syntax) env `Example.project
  let someName ← fetch (Unit → Name → Option Name) env `Example.asSome._redArg
  let identity ← fetch (Nat → Nat) env `Example.identityNat
  let cast ← fetch ((Nat → Nat) → Nat → Nat) env `Example.castNat._redArg
  let wrap ← fetch ((Nat → Nat) → Nat → Nat) env `Example.wrapNat._redArg
  let alsoWrap ← fetch ((Nat → Nat) → Nat → Nat) env `Example.alsoWrapNat._redArg
  let big := 2 ^ 100 + 37
  IO.println (identity big == big)
  IO.println (cast (fun n => n + 1) big == big + 1)
  IO.println (wrap (fun n => n * 2) 21 == 42)
  IO.println (alsoWrap (fun n => n + 2) 40 == 42)
  for key in [Name.anonymous, `First.second, Name.num `Third 37] do
    IO.println (someName () key == some key)
    IO.println (single key == [key])
    let value := Syntax.node .none key #[Syntax.missing]
    IO.println (project [key] (inject value) == value)
  IO.println ((project [] (inject .missing)).isMissing)
"#,
    );
    let oracle = package.0.join("oracle");
    let output = Command::new(&reference)
        .current_dir(&oracle)
        .env("LEAN_PATH", &lib)
        .args(["-j1", "-o", "Example.olean", "Example.lean"])
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let run = |path: &Path| {
        Command::new(&reference)
            .current_dir(&package.0)
            .env("LEAN_PATH", std::env::join_paths([path, &lib]).unwrap())
            .args(["-j1", "--run", "Check.lean"])
            .output()
            .unwrap()
    };
    let expected = success(&run(&oracle));
    assert_eq!(expected, "true\n".repeat(14));
    let targets = ["+Example:ir"];
    let built = package.build_with_lean_path(&targets, &lib);
    assert!(built.status.success(), "{built:?}");
    let artifact = package.artifact("Example");
    assert_eq!(success(&run(artifact.parent().unwrap())), expected);
    for part in FAMILY_PARTS {
        let bytes = std::fs::read(artifact.with_extension(part)).unwrap();
        package.write(&format!("omitted/Example.{part}"), bytes);
    }
    let missing = run(&package.0.join("omitted"));
    assert!(!missing.status.success(), "{missing:?}");
    assert!(
        String::from_utf8_lossy(&missing.stderr).contains("Example.singleton"),
        "{missing:?}"
    );
}

#[test]
fn coercions_build_from_source_and_execute_in_a_fresh_interpreter() {
    let Some(reference) = pinned_family_reference() else {
        return;
    };
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .unwrap_or_else(|| reference.parent().unwrap().join("../lib/lean"));
    let package = Package::new(
        "name = \"checked\"\n[[lean_lib]]\nname = \"Library\"\nroots = [\"Init.Coe\", \"Coercions\"]\n",
    );
    for part in FAMILY_PARTS {
        let part = format!("Init/Prelude.{part}");
        package.write(
            &format!("inputs/{part}"),
            std::fs::read(lib.join(part)).unwrap(),
        );
    }
    let inputs = package.0.join("inputs");
    let source = include_str!("../../../vendor/lean4-src/src/Init/Coe.lean");
    package.write("Init/Coe.lean", source);
    let build = |target| success(&package.build_with_lean_path(&[target], &inputs));
    let cold = build("+Init.Coe:ir");
    assert!(cold.contains("\"module_elaborations\":1"), "{cold}");
    let warm = build("+Init.Coe:ir");
    assert!(warm.contains("\"modules_cached\":1"), "{warm}");

    // The pin has native symbols for Init.Coe. A fresh namespace forces
    // evalConst to use this module. Make the global Bool coercion explicit,
    // since the local Probe.Coe class cannot install one in the root class.
    let (header, rest) = source.split_once("public section\n").unwrap();
    let (before, after) = rest.split_once("  coe b := b\n").unwrap();
    let fresh = format!(
        "{header}public section\nnamespace Probe\n{before}  coe b := Eq b true\n{after}\nend Probe\n"
    );
    package.write("Coercions.lean", &fresh);
    build("+Coercions:ir");
    package.write("pin/Coercions.lean", &fresh);
    let oracle = package.0.join("pin");
    let output = Command::new(&reference)
        .current_dir(&oracle)
        .env("LEAN_PATH", &lib)
        .args(["-j1", "-o", "Coercions.olean", "Coercions.lean"])
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    package.write("Consumer.lean", r#"import Lean
private unsafe def fetch (A : Type) (env : Lean.Environment) (n : Lean.Name) : IO A :=
  match env.evalConst A {} n (checkMeta := false) with
  | .error message => throw (IO.userError message)
  | .ok value => pure value
private opaque Dictionary : Type
unsafe def main : IO Unit := do
  Lean.enableInitializersExecution
  let env ← Lean.importModules #[{ module := `Coercions, isMeta := true }] {} (loadExts := true)
  let combine ← fetch ((Nat → Nat) → (Nat → Nat) → Nat → Nat) env `Probe.instCoeTCOfCoe._redArg
  let opposite ← fetch ((Nat → Nat) → (Nat → Nat) → Nat → Nat) env `Probe.instCoeOTCOfCoeOut._redArg
  let relay ← fetch ((Nat → Nat) → Nat → Nat) env `Probe.instCoeOutOfCoeFun._redArg
  let ident ← fetch (Unit → Nat → Nat) env `Probe.instCoeHTCT._redArg
  let sub ← fetch (Unit → Nat → Nat) env `Probe.subtypeCoe._redArg
  let pack ← fetch (Nat → Nat) env `Probe.instCoeT._redArg
  let extract ← fetch (Nat → Nat) env `Probe.instCoeTOfCoeDep._redArg
  let invoke ← fetch (Nat → (Nat → Nat) → Nat) env `Probe.instCoeTOfCoeHTCT._redArg
  let dec ← fetch (Bool → Bool) env `Probe.decPropToBool._redArg
  let twice := fun x : Nat => 2 * x
  let succ := fun x : Nat => x + 1
  IO.println (reprStr (combine twice succ 20, opposite twice succ 20,
    relay succ 7, ident () 9, extract (pack 11), invoke 6 twice, sub () 23, dec true, dec false))
  let cmap ← fetch ((Nat → Nat) → Dictionary → Option Nat → Option Nat) env `Probe.Lean.Internal.coeM._redArg
  let liftMap ← fetch (Dictionary → (Nat → Nat) → Dictionary → Option Nat → List Nat) env `Probe.Lean.Internal.liftCoeM._redArg
  let flatten : ∀ {α : Type}, Option α → List α := fun {_} v => v.toList ++ v.toList
  let opt : Dictionary := unsafeCast (inferInstance : Monad.{0,0} Option)
  let list : Dictionary := unsafeCast ({pure := fun x => [x], bind := fun xs f => xs.flatMap f} : Monad.{0,0} List)
  let dup : Dictionary := unsafeCast (@flatten)
  IO.println (reprStr (cmap twice opt (some 21), cmap twice opt none,
    liftMap dup succ list (some 41), liftMap dup succ list none))
"#);
    let consume = |root: &Path| {
        Command::new(&reference)
            .current_dir(&package.0)
            .env("LEAN_PATH", std::env::join_paths([root, &lib]).unwrap())
            .args(["-j1", "--run", "Consumer.lean"])
            .output()
            .unwrap()
    };
    let expected = success(&consume(&oracle));
    assert_eq!(
        expected,
        "(42, 41, 8, 9, 11, 12, 23, true, false)\n(some 42, none, [42, 42], [])\n"
    );
    // Keep the local Init/ directory off the oracle's search path. Its
    // interpreter needs the complete installed Init to import Lean.
    let native = package.artifact("Coercions");
    for part in FAMILY_PARTS {
        let bytes = std::fs::read(native.with_extension(part)).unwrap();
        package.write(&format!("omitted/Coercions.{part}"), &bytes);
        package.write(&format!("native/Coercions.{part}"), &bytes);
    }
    for part in ["ir", "ir.sig"] {
        package.write(
            &format!("native/Coercions.{part}"),
            std::fs::read(native.with_extension(part)).unwrap(),
        );
    }
    assert_eq!(success(&consume(&package.0.join("native"))), expected);
    let missing = consume(&package.0.join("omitted"));
    assert!(!missing.status.success(), "{missing:?}");
    assert!(
        String::from_utf8_lossy(&missing.stderr).contains("Probe.instCoeTCOfCoe._redArg"),
        "{missing:?}"
    );
}

#[test]
fn module_family_failures_preserve_all_previous_parts_and_ir() {
    let package = library();
    success(&package.build(&["+Lib.Top:olean"]));
    assert!(
        !package
            .artifact("Lib.Base")
            .with_extension("olean.private")
            .exists()
    );
    package.write("Lib/Base.lean", MODULE_BASE);
    package.write("Lib/Top.lean", MODULE_TOP);
    success(&package.build(&["+Lib.Top:olean"]));
    let base = family_bytes(&package, "Lib.Base");
    let top = family_bytes(&package, "Lib.Top");
    package.write(
        "Lib/Bad.lean",
        "module\nprelude\npublic theorem bad (P Q : Prop) (h : P) : Q := h\n",
    );
    failure(&package.build(&["+Lib.Top:olean", "+Lib.Bad:olean"]));
    assert_eq!(family_bytes(&package, "Lib.Base"), base);
    assert_eq!(family_bytes(&package, "Lib.Top"), top);
    for part in FAMILY_PARTS {
        assert!(!package.artifact("Lib.Bad").with_extension(part).exists());
    }
    package.write(
        "Lib/Base.lean",
        "prelude\ndef replacement (P : Prop) (h : P) : P := h\n",
    );
    assert!(
        unsupported_failure(&package.build(&["+Lib.Base:olean"]))
            .contains("coordinated replacement")
    );
    assert_eq!(family_bytes(&package, "Lib.Base"), base);
    package.write("Lib/Base.lean", MODULE_BASE);
    let ir = package.artifact("Lib.Base").with_extension("ir");
    std::fs::write(&ir, b"existing executable IR").unwrap();
    let rebuilt = success(&package.build(&["+Lib.Top:olean"]));
    assert!(rebuilt.contains("\"executable_modules\":1"), "{rebuilt}");
    let bytes = std::fs::read(ir).unwrap();
    assert!(fln_olean::region::OleanView::parse(&bytes).is_ok());
    assert!(!package.artifact("Lib.Top").with_extension("ir").exists());
    assert_ir_preserves_logical_family(&base, &family_bytes(&package, "Lib.Base"));
    assert_eq!(family_bytes(&package, "Lib.Top"), top);
}

#[test]
fn module_family_preflight_checks_every_companion_before_replacing_any_module() {
    let package = module_library();
    for part in FAMILY_PARTS {
        package.write(
            &format!(".lake/build/lib/lean/Lib/Base.{part}"),
            format!("previous {part}"),
        );
    }
    let previous = family_bytes(&package, "Lib.Base");
    std::fs::create_dir_all(package.artifact("Lib.Top").with_extension("olean.private")).unwrap();
    let error = failure(&package.build(&["+Lib.Top:olean"]));
    assert!(error.contains("not a regular file"), "{error}");
    assert_eq!(family_bytes(&package, "Lib.Base"), previous);
    assert!(!package.artifact("Lib.Top").exists());
    assert!(
        !package
            .artifact("Lib.Top")
            .with_extension("olean.server")
            .exists()
    );
}

#[cfg(unix)]
#[test]
fn dangling_ir_and_companion_symlinks_cannot_bypass_family_preflight() {
    for part in ["ir", "ir.sig", "ilean", "olean.server", "olean.private"] {
        let package = module_library();
        package.write(
            ".lake/build/lib/lean/Lib/Base.olean",
            "previous public root",
        );
        std::os::unix::fs::symlink(
            package.0.join("absent"),
            package.artifact("Lib.Base").with_extension(part),
        )
        .unwrap();
        assert!(failure(&package.build(&["+Lib.Top:olean"])).contains("symlink"));
        assert_eq!(
            std::fs::read(package.artifact("Lib.Base")).unwrap(),
            b"previous public root"
        );
        assert!(!package.artifact("Lib.Top").exists());
    }
}

#[test]
fn builds_real_module_closure_and_downstream_source_imports_it() {
    let package = library();
    let report = success(&package.build(&["+Lib.Top:olean"]));
    assert!(report.contains("\"modules_built\":2"), "{report}");
    assert!(report.contains("\"modules_cached\":0"), "{report}");
    let base = inspect(&package.artifact("Lib.Base"));
    let top = inspect(&package.artifact("Lib.Top"));
    assert!(base.contains("Lib.identity"), "{base}");
    assert!(top.contains("Lib.again"), "{top}");
    assert!(
        !top.contains("Lib.identity"),
        "imported declarations were duplicated: {top}"
    );

    let consumer = Package::new("name = \"consumer\"\n[[lean_lib]]\nname = \"Consumer\"\n");
    consumer.write(
        "Consumer.lean",
        "prelude\nimport Consumer.Helper\nnoncomputable def downstream (A : Type) (a : A) : A := Consumer.forward A a\n",
    );
    consumer.write(
        "Consumer/Helper.lean",
        "prelude\nimport Lib.Top\nnoncomputable def Consumer.forward (A : Type) (a : A) : A := Lib.again A a\n",
    );
    let out = Command::new(env!("CARGO_BIN_EXE_lake"))
        .arg("--dir")
        .arg(&consumer.0)
        .args(["--json", "build", "+Consumer:olean"])
        .env("LEAN_PATH", package.0.join(".lake/build/lib/lean"))
        .env("FLN_IMPORT_REUSE_DIR", consumer.0.join(".records"))
        .output()
        .unwrap();
    success(&out);
    assert!(inspect(&consumer.artifact("Consumer")).contains("downstream"));
    assert!(inspect(&consumer.artifact("Consumer.Helper")).contains("Consumer.forward"));

    let client = Package::new("name = \"client\"\n");
    client.write(
        "Use.lean",
        "prelude\nimport Consumer\ntheorem imported (P : Prop) (h : P) : P := Lib.proof P h\n",
    );
    let search = std::env::join_paths([
        consumer.0.join(".lake/build/lib/lean"),
        package.0.join(".lake/build/lib/lean"),
    ])
    .unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["check-source", "--json", "--import-posture", "recheck"])
        .arg(client.0.join("Use.lean"))
        .env("LEAN_PATH", search)
        .output()
        .unwrap();
    let report = success(&out);
    assert!(
        report.contains("\"trust\":\"recheck\",\"admission\":\"council\""),
        "{report}"
    );
}

#[test]
fn rebuilds_changed_bytes_and_never_trusts_forged_or_stale_outputs() {
    let package = library();
    package.write(
        ".lake/build/lib/lean/Lib/Base.olean",
        "fln-olean-artifact:Lib.Base",
    );
    success(&package.build(&["Lib.Top:olean"]));
    let original = std::fs::read(package.artifact("Lib.Base")).unwrap();
    let source_modified = std::fs::metadata(package.0.join("Lib/Base.lean"))
        .unwrap()
        .modified()
        .unwrap();
    success(&package.build(&["Lib.Top:olean"]));
    assert_eq!(
        std::fs::read(package.artifact("Lib.Base")).unwrap(),
        original
    );
    package.write(
        "Lib/Base.lean",
        format!("{BASE}noncomputable def Lib.second (A : Type) (a : A) : A := a\n"),
    );
    std::fs::File::options()
        .write(true)
        .open(package.0.join("Lib/Base.lean"))
        .unwrap()
        .set_times(std::fs::FileTimes::new().set_modified(source_modified))
        .unwrap();
    success(&package.build(&["Lib.Top:olean"]));
    assert_ne!(
        std::fs::read(package.artifact("Lib.Base")).unwrap(),
        original
    );
    assert!(inspect(&package.artifact("Lib.Base")).contains("Lib.second"));
}

#[test]
fn source_failure_and_multiple_target_failure_preserve_every_previous_artifact() {
    let package = library();
    success(&package.build(&["+Lib.Top:olean"]));
    let base = std::fs::read(package.artifact("Lib.Base")).unwrap();
    let top = std::fs::read(package.artifact("Lib.Top")).unwrap();
    for invalid in [
        "this is not Lean (((",
        "theorem falseProof (P : Prop) : P := by rfl",
    ] {
        package.write("Lib/Base.lean", format!("prelude\n{invalid}\n"));
        let error = failure(&package.build(&["+Lib.Top:olean"]));
        assert!(error.contains("Lib.Base"), "{error}");
        assert_eq!(std::fs::read(package.artifact("Lib.Base")).unwrap(), base);
        assert_eq!(std::fs::read(package.artifact("Lib.Top")).unwrap(), top);
    }
    package.write(
        "Lib/Base.lean",
        format!("{BASE}noncomputable def Lib.newValue (A : Type) (a : A) : A := a\n"),
    );
    package.write("Lib/Bad.lean", "prelude\ninvalid !!!\n");
    failure(&package.build(&["+Lib.Top:olean", "+Lib.Bad:olean"]));
    assert_eq!(std::fs::read(package.artifact("Lib.Base")).unwrap(), base);
    assert!(!package.artifact("Lib.Bad").exists());
    success(&package.build(&["+Lib.Top:olean"]));
}

#[test]
fn respects_declared_roots_directories_and_does_not_check_unrelated_source() {
    let package = Package::new(
        "name = \"dirs\"\nsrcDir = \"src\"\nbuildDir = \"products\"\n[[lean_lib]]\nname = \"OtherName\"\nroots = [\"Lib\"]\nsrcDir = \"proofs\"\n",
    );
    package.write("src/proofs/Lib/Base.lean", BASE);
    package.write("src/proofs/Lib/Top.lean", TOP);
    package.write("src/proofs/Lib/Unrelated.lean", "garbage !!!");
    success(&package.build(&["+Lib.Top:olean"]));
    assert!(package.0.join("products/lib/lean/Lib/Top.olean").is_file());
    assert!(
        !package
            .0
            .join("products/lib/lean/Lib/Unrelated.olean")
            .exists()
    );
    let error = failure(&package.build(&["+Outside:olean"]));
    assert!(error.contains("declared lean_lib"), "{error}");
}

#[test]
fn library_globs_build_explicit_facets_outside_roots_and_preserve_failed_outputs() {
    let package = Package::new(concat!(
        "name = \"globbed\"\nsrcDir = \"sources\"\n",
        "[[lean_lib]]\nname = \"Library\"\nroots = []\n",
        "srcDir = \"proofs\"\nglobs = [\"Lib.Base\", \"Lib.Top\"]\n",
    ));
    package.write("sources/proofs/Lib/Base.lean", BASE);
    package.write("sources/proofs/Lib/Top.lean", TOP);
    package.write("sources/proofs/Lib/Excluded.lean", "not valid Lean !!!\n");
    let targets = ["+Lib.Top:olean", "+Lib.Top:ilean"];
    let report = success(&package.build(&targets));
    assert!(report.contains("\"modules_built\":2"), "{report}");
    assert!(report.contains("\"metadata_modules\":2"), "{report}");
    let top = package.artifact("Lib.Top");
    let original = std::fs::read(&top).unwrap();
    let metadata = std::fs::read(top.with_extension("ilean")).unwrap();
    assert!(!package.artifact("Lib.Excluded").exists());
    let error = failure(&package.build(&["+Lib.Excluded:olean"]));
    assert!(error.contains("declared lean_lib"), "{error}");
    package.write(
        "sources/proofs/Lib/Top.lean",
        "prelude\nimport Lib.Base\nimport Lib.Excluded\n",
    );
    let error = failure(&package.build(&targets));
    assert!(error.contains("Lib.Excluded"), "{error}");
    assert_eq!(std::fs::read(&top).unwrap(), original);
    assert_eq!(
        std::fs::read(top.with_extension("ilean")).unwrap(),
        metadata
    );
    assert!(!package.artifact("Lib.Excluded").exists());
    package.write("sources/proofs/Lib/Top.lean", TOP);
    success(&package.build(&targets));
}

#[test]
fn library_globs_distinguish_exact_descendant_and_root_selection() {
    for (fields, selected, excluded) in [
        (
            "roots = []\nglobs = [\"Lib.*\"]\n",
            vec!["Lib", "Lib.Child", "Lib.Child.Deep"],
            vec!["Library", "Other"],
        ),
        (
            "roots = [\"Lib\"]\nglobs = \"Lib.+\"\n",
            vec!["Lib.Child", "Lib.Child.Deep"],
            vec!["Lib", "Library"],
        ),
        (
            "roots = [\"Lib\"]\nglobs = [\"Lib.Child\"]\n",
            vec!["Lib.Child"],
            vec!["Lib", "Lib.Child.Deep"],
        ),
        (
            "roots = [\"Lib\"]\nglobs = [\"Lib\"]\n",
            vec!["Lib", "Lib.Child", "Lib.Child.Deep"],
            vec!["Library"],
        ),
        (
            "roots = [\"Lib\"]\nglobs = []\n",
            vec![],
            vec!["Lib", "Lib.Child"],
        ),
    ] {
        let package = Package::new(&format!(
            "name = \"globbed\"\n[[lean_lib]]\nname = \"Library\"\n{fields}",
        ));
        for module in selected.iter().chain(&excluded) {
            package.write(&format!("{}.lean", module.replace('.', "/")), BASE);
        }
        for module in &selected {
            success(&package.build(&[&format!("+{module}:olean")]));
            assert!(package.artifact(module).is_file(), "{module}: {fields}");
        }
        for module in &excluded {
            let error = failure(&package.build(&[&format!("+{module}:olean")]));
            assert!(error.contains("declared lean_lib"), "{module}: {error}");
            assert!(!package.artifact(module).exists(), "{module}: {fields}");
        }
    }
}

#[test]
fn library_defaults_publish_all_companions_and_repair_damaged_outputs() {
    let package = library();
    // A directory with modules does not supply the missing root file.
    for args in [&[][..], &["Library"][..]] {
        let missing = failure(&package.build(args));
        assert!(missing.contains("Lib.lean"), "{missing}");
        assert!(!package.0.join(".lake").exists());
    }
    package.write("Lib.lean", TOP);
    let cold = success(&package.build(&[]));
    assert!(cold.contains("\"facet\":\"leanArts\""), "{cold}");
    assert!(cold.contains("\"modules_built\":2"), "{cold}");
    assert!(!package.artifact("Lib.Top").exists());
    let build = package.0.join(".lake/build");
    let read = |path: &str| std::fs::read(build.join(path)).unwrap();
    let mut expected = Vec::new();
    for stem in ["Lib", "Lib/Base"] {
        let trace = String::from_utf8(read(&format!("lib/lean/{stem}.trace"))).unwrap();
        for (directory, extension) in [("lib/lean", "olean"), ("lib/lean", "ilean"), ("ir", "c")] {
            let path = format!("{directory}/{stem}.{extension}");
            let bytes = read(&path);
            assert!(!bytes.is_empty());
            let hash = fln_core::lean_hash::mix_hash(
                fln::Name::anonymous().hash(),
                fln_core::lean_hash::murmur_hash_64a(&bytes, 11),
            );
            assert_eq!(
                read(&format!("{path}.hash")),
                format!("{hash:016x}").as_bytes()
            );
            assert!(
                trace.contains(&format!("\"{hash:016x}.{extension}\"")),
                "{trace}"
            );
            expected.push((path.clone(), bytes));
            expected.push((format!("{path}.hash"), read(&format!("{path}.hash"))));
        }
        for path in [
            format!("ir/{stem}.setup.json"),
            format!("lib/lean/{stem}.trace"),
        ] {
            expected.push((path.clone(), read(&path)));
        }
    }
    let c = String::from_utf8(read("ir/Lib.c")).unwrap();
    // The same BASE file and module name built by Lake v4.36.0.
    assert_eq!(read("lib/lean/Lib/Base.ilean.hash"), b"765f79f1f5feb9d6");
    assert!(c.contains("initialize_checked_Lib(uint8_t builtin)"), "{c}");
    assert!(c.contains("initialize_checked_Lib_Base(builtin)"), "{c}");
    let setup = String::from_utf8(read("ir/Lib.setup.json")).unwrap();
    assert!(
        setup.contains(package.artifact("Lib.Base").to_str().unwrap()),
        "{setup}"
    );
    let then = std::time::SystemTime::UNIX_EPOCH + std::time::Duration::from_secs(1_600_000_000);
    for (path, _) in &expected {
        std::fs::File::options()
            .write(true)
            .open(build.join(path))
            .unwrap()
            .set_modified(then)
            .unwrap();
    }
    let warm = success(&package.build(&["Library:leanArts", "Library"]));
    assert!(warm.contains("\"modules_cached\":2"), "{warm}");
    for (path, _) in &expected {
        assert_eq!(
            std::fs::metadata(build.join(path))
                .unwrap()
                .modified()
                .unwrap(),
            then,
            "{path}"
        );
    }
    let verify = || {
        for (path, bytes) in &expected {
            assert_eq!(&read(path), bytes, "{path}");
        }
    };
    verify();
    package.write(".lake/build/ir/Lib/Base.c", "forged");
    package.write(".lake/build/lib/lean/Lib.trace", "forged");
    let explain = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["build", "explain", "--json", "--dir"])
        .arg(&package.0)
        .arg("--faithful-invalidation")
        .output()
        .unwrap();
    let report = success(&explain);
    assert!(
        report.contains("ir/Lib/Base.c") && report.contains("Lib.trace"),
        "{report}"
    );
    success(&package.build(&["+Lib:olean"]));
    verify();
    package.write(
        "Lib/Base.lean",
        "prelude\ntheorem broken : False := by rfl\n",
    );
    failure(&package.build(&[]));
    verify();
    package.write(
        "Lib/Base.lean",
        format!("{BASE}theorem more (P : Prop) (h : P) : P := h\n"),
    );
    let previous = read("lib/lean/Lib.trace");
    success(&package.build(&["Library"]));
    assert!(inspect(&package.artifact("Lib.Base")).contains("more"));
    assert_ne!(read("lib/lean/Lib.trace"), previous);
    assert!(!package.artifact("Lib.Top").exists());
}

#[test]
fn library_private_lookup_in_lean_follows_the_checked_import_all_closure() {
    let producer = Package::new(CONFIG);
    producer.write("Lib/Base.lean", MODULE_BASE);
    producer.write("Lib/Mid.lean", MODULE_TOP);
    producer.write(
        "Lib.lean",
        "module\nprelude\nimport Lib.Mid\nimport all Lib.Base\n",
    );
    success(&producer.build(&[]));
    // Keep sources out of the consumer's search path. Reuse the import
    // records across grants and refusals to catch stale visibility.
    let client = Package::new(CONFIG);
    let run = |source: &str| {
        client.write("Consumer.lean", source);
        Command::new(env!("CARGO_BIN_EXE_lean"))
            .current_dir(&client.0)
            .env("LEAN_PATH", producer.0.join(".lake/build/lib/lean"))
            .env("FLN_IMPORT_REUSE_DIR", client.0.join(".records"))
            .arg("Consumer.lean")
            .output()
            .unwrap()
    };
    for imports in [
        "import all Lib.Base",
        "import Lib.Base\nimport all Lib.Base",
        "import all Lib",
    ] {
        let source = format!(
            "module\nprelude\n{imports}\ndef localFn (x : Token) : Token := hidden x\n#check hidden\n"
        );
        let output = success(&run(&source));
        assert!(
            output.contains("hidden") && output.contains("Token"),
            "{output}"
        );
    }
    for header in [
        "module\nprelude\nimport Lib.Base",
        "module\nprelude\nimport all Lib.Mid",
        "prelude\nimport Lib.Base",
    ] {
        let output = run(&format!(
            "{header}\ndef bad (x : Token) : Token := hidden x\n"
        ));
        assert_eq!(output.status.code(), Some(1), "{header}: {output:?}");
        assert!(
            String::from_utf8_lossy(&output.stdout).contains("Unknown identifier `hidden`"),
            "{header}: {output:?}"
        );
    }
    for (private, declaration, owner) in [
        (
            "import all Lib.Base",
            "@[expose] public def bad (x : Token) : Token := hidden x",
            "`Lib.Base`",
        ),
        (
            "import all Lib.Base",
            "public def bad (x : hidden Token.left) : Token := Token.left",
            "`Lib.Base`",
        ),
        (
            "private def hidden (x : Token) : Token := x",
            "@[expose] public def bad (x : Token) : Token := hidden x",
            "the current module",
        ),
    ] {
        let output = run(&format!(
            "module\nprelude\npublic import Lib.Base\n{private}\n{declaration}\n"
        ));
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        let note = format!("A private declaration `hidden` (from {owner}) exists");
        assert!(
            String::from_utf8_lossy(&output.stdout).contains(&note),
            "{output:?}"
        );
    }
}

#[test]
fn library_module_projection_exports_match_the_pin_and_repair_the_entire_family() {
    let package = Package::new(CONFIG);
    let source = format!(
        "{MODULE_BASE}\
        @[expose] public def first (x _y : Token) : Token := x\n\
        @[expose] public def last (_x y : Token) : Token := y\n"
    );
    package.write("Lib/Base.lean", source);
    package.write("Lib.lean", MODULE_TOP);
    let cold = success(&package.build(&[]));
    assert!(cold.contains("\"executable_modules\":2"), "{cold}");
    let build = package.0.join(".lake/build");
    let setup = std::fs::read_to_string(build.join("ir/Lib.setup.json")).unwrap();
    assert!(setup.contains("\"isModule\":true"), "{setup}");
    assert!(setup.contains("Lib/Base.olean.server"), "{setup}");
    assert!(setup.contains("Lib/Base.ir.sig"), "{setup}");
    assert!(!setup.contains(".private"), "{setup}");
    let c = std::fs::read_to_string(build.join("ir/Lib/Base.c")).unwrap();
    for name in [
        "___private_Lib_Base_0__hidden",
        "_identity",
        "_first",
        "_last",
        "_last___redArg",
    ] {
        let export = format!("lp_checked{name}");
        assert!(c.contains(&format!("uint8_t {export}(")), "{c}");
        assert!(
            c.contains(&format!("lean_object *{export}___boxed(")),
            "{c}"
        );
    }
    let object = package.artifact("Lib.Base");
    let decode = |root: &Path| {
        let mut decls = fln::imported_ir::decode_ir_artifact_with_sig(
            &std::fs::read(root.with_extension("ir")).unwrap(),
            Some(&std::fs::read(root.with_extension("ir.sig")).unwrap()),
            16 << 20,
        )
        .unwrap()
        .decls;
        decls.sort_by(|a, b| a.name().quick_cmp(b.name()));
        decls
    };
    let produced = decode(&object);
    assert_eq!(produced.len(), 12);
    if let Some(reference) = pinned_family_reference() {
        let oracle = Command::new(reference)
            .current_dir(&package.0)
            .args(["-o", "Oracle.olean", "Lib/Base.lean"])
            .output()
            .unwrap();
        assert!(oracle.status.success(), "{oracle:?}");
        assert_eq!(produced, decode(&package.0.join("Oracle.olean")));
    }
    let mut saved = Vec::new();
    for name in ["Lib", "Lib.Base"] {
        let object = package.artifact(name);
        let trace = std::fs::read_to_string(object.with_extension("trace")).unwrap();
        assert!(trace.contains("\"m\":true"), "{trace}");
        for part in [
            "olean",
            "olean.server",
            "olean.private",
            "ir",
            "ir.sig",
            "ilean",
        ] {
            let file = object.with_extension(part);
            let bytes = std::fs::read(&file).unwrap();
            let hash = fln_core::lean_hash::mix_hash(
                fln::Name::anonymous().hash(),
                fln_core::lean_hash::murmur_hash_64a(&bytes, 11),
            );
            let sidecar = object.with_extension(format!("{part}.hash"));
            let digest = format!("{hash:016x}").into_bytes();
            assert_eq!(std::fs::read(&sidecar).unwrap(), digest);
            assert!(
                trace.contains(&format!("\"{hash:016x}.{part}\"")),
                "{trace}"
            );
            saved.extend([(file, bytes), (sidecar, digest)]);
        }
    }
    for ext in [
        "ir.hash",
        "ir.sig.hash",
        "olean.private.hash",
        "olean.server.hash",
    ] {
        std::fs::write(object.with_extension(ext), b"stale").unwrap();
    }
    let explain = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["build", "explain", "--json", "--dir"])
        .arg(&package.0)
        .arg("--faithful-invalidation")
        .output()
        .unwrap();
    let report = success(&explain);
    for ext in [
        "ir.hash",
        "ir.sig.hash",
        "olean.private.hash",
        "olean.server.hash",
    ] {
        assert!(report.contains(&format!("Base.{ext}")), "{report}");
    }
    let warm = success(&package.build(&["+Lib:olean"]));
    assert!(warm.contains("\"modules_cached\":2"), "{warm}");
    for (path, bytes) in saved {
        assert_eq!(std::fs::read(&path).unwrap(), bytes, "{}", path.display());
    }
}

#[test]
fn library_source_and_module_queries_return_the_published_c_path_or_unit() {
    let package = library();
    let file = "Lib/Top.lean";
    let build = success(&package.build(&["+Lib.Top:c"]));
    assert!(build.contains("\"facet\":\"c\""), "{build}");
    let c = package.0.join(".lake/build/ir/Lib/Top.c");
    let bytes = std::fs::read(&c).unwrap();
    assert!(!bytes.is_empty());
    package.write(".lake/build/ir/Lib/Top.c", b"damaged");
    let output = success(&file_target_command(
        &package,
        &package.0,
        "query",
        &[file, "Lib/Top.lean:c", "+Lib.Top:leanArts", "+Lib.Top:c"],
    ));
    let path = c
        .canonicalize()
        .unwrap()
        .display()
        .to_string()
        .replace('\\', "\\\\")
        .replace('"', "\\\"");
    assert_eq!(output, format!("null\n\"{path}\"\nnull\n\"{path}\"\n"));
    assert_eq!(std::fs::read(&c).unwrap(), bytes);
    let report = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["build", "explain", "--json", "--dir"])
        .arg(&package.0)
        .arg("+Lib.Top:c")
        .output()
        .unwrap();
    assert!(success(&report).contains("\"reference_decision\":\"up-to-date\""));
}

#[test]
fn library_module_imports_route_by_phase_and_visibility() {
    let package = Package::new(CONFIG);
    package.write("Lib/Base.lean", MODULE_BASE);
    package.write("Lib/Mid.lean", "module\nprelude\nimport Lib.Base\n");
    package.write("Lib.lean", "module\nprelude\nimport Lib.Mid\n");
    success(&package.build(&[]));
    let ir = package.0.join(".lake/build/ir");
    let setup = || std::fs::read_to_string(ir.join("Lib.setup.json")).unwrap();
    assert!(!setup().contains("Lib/Base."), "{}", setup());
    package.write(
        "Lib.lean",
        "module\nprelude\nmeta import Lib.Mid\nimport all Lib.Base\n",
    );
    success(&package.build(&[]));
    assert!(setup().contains("Lib/Base.olean.private"), "{}", setup());
    assert!(!setup().contains("Lib/Mid.olean.private"), "{}", setup());
    let c = std::fs::read_to_string(ir.join("Lib.c")).unwrap();
    let calls: Vec<_> = c
        .lines()
        .filter_map(|line| line.split_once("result = ").map(|(_, call)| call))
        .collect();
    assert_eq!(
        calls,
        [
            "runtime_initialize_checked_Lib_Base(builtin);",
            "runtime_initialize_checked_Lib_Mid(builtin);",
            "initialize_checked_Lib_Mid(builtin);",
            "initialize_checked_Lib_Base(builtin);",
            "runtime_initialize_checked_Lib(builtin);",
            "meta_initialize_checked_Lib(builtin);",
        ]
    );
    let (runtime, rest) = c
        .split_once("LEAN_EXPORT lean_object *meta_initialize_checked_Lib(")
        .unwrap();
    let (meta, _) = rest
        .split_once("LEAN_EXPORT lean_object *initialize_checked_Lib(")
        .unwrap();
    assert!(runtime.contains(calls[0]) && !runtime.contains(calls[1]));
    assert!(meta.contains(calls[1]) && !meta.contains(calls[0]));
}

#[test]
fn library_setup_lists_transitive_imports_but_c_initializes_direct_edges_only() {
    let package = Package::new(CONFIG);
    package.write("Lib.lean", TOP);
    package.write("Lib/Base.lean", "prelude\nimport Lib.Leaf\n");
    package.write("Lib/Leaf.lean", BASE);
    success(&package.build(&[]));
    let ir = package.0.join(".lake/build/ir");
    let setup = std::fs::read_to_string(ir.join("Lib.setup.json")).unwrap();
    for name in ["Lib.Base", "Lib.Leaf"] {
        assert!(
            setup.contains(&format!(
                "\"{name}\":[[\"{}\"]]",
                package.artifact(name).display()
            )),
            "{setup}"
        );
    }
    let c = std::fs::read_to_string(ir.join("Lib.c")).unwrap();
    assert!(c.contains("initialize_checked_Lib_Base(builtin)"), "{c}");
    assert!(!c.contains("initialize_checked_Lib_Leaf"), "{c}");
}

#[test]
fn library_literals_use_checked_producers_and_reject_unimplemented_functions() {
    let Some(reference) = pinned_family_reference() else {
        return;
    };
    let path = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .unwrap_or_else(|| reference.parent().unwrap().join("../lib/lean"));
    let package = Package::new(CONFIG);
    package.write(
        "Lib.lean",
        "-- Library entry point\nprelude\nimport Lib.Base\n",
    );
    package.write(
        "Lib/Base.lean",
        "prelude\nimport Init.Prelude\ndef greeting := \"héllo🌾\"\ndef amount : Nat := 42\n",
    );
    let build = || package.build_with_lean_path(&[], &path);
    success(&build());
    let output = package.0.join(".lake/build/ir/Lib/Base.c");
    let c = std::fs::read_to_string(&output).unwrap();
    assert!(
        c.contains(
            r#"lean_mk_string_unchecked("\150\303\251\154\154\157\360\237\214\276", 10, 6)"#
        ),
        "{c}"
    );
    assert!(
        c.contains("lp_checked_amount = lean_uint64_to_nat(UINT64_C(42))"),
        "{c}"
    );
    let meta = fln::decode_ilean(
        &std::fs::read(package.artifact("Lib").with_extension("ilean")).unwrap(),
        fln::IleanBudget::default(),
    )
    .unwrap();
    assert_eq!(meta.direct_imports.len(), 1);
    assert_eq!(meta.direct_imports[0].module, "Lib.Base");
    assert!(meta.decls.is_empty() && meta.references.is_empty());
    package.write(
        "Lib/Base.lean",
        "prelude\nimport Init.Prelude\ndef echo (n : Nat) : Nat := Nat.add n n\n",
    );
    success(&build());
    let c = std::fs::read_to_string(&output).unwrap();
    assert!(c.contains("lean_nat_add(x1, x1)"), "{c}");
    package.write(
        "Lib/Base.lean",
        "prelude\nimport Init.Prelude\ndef echo (n : Nat) : Nat := Nat.add (Nat.add n n) n\n",
    );
    success(&build());
    let c = std::fs::read_to_string(&output).unwrap();
    assert!(
        c.contains("lean_nat_add(x2, x1);\n  lean_dec(x2);\n  return x3;"),
        "{c}"
    );
    let object = std::fs::read(package.artifact("Lib.Base")).unwrap();
    // A unary call still has no C lowering. Neither product may be
    // overwritten by the failed generation.
    package.write(
        "Lib/Base.lean",
        "prelude\nimport Init.Prelude\ndef echo (n : Nat) : Nat := Nat.add (Nat.pred n) n\n",
    );
    let error = unsupported_failure(&build());
    assert!(
        error.contains("native C lowering") && error.contains("echo"),
        "{error}"
    );
    assert_eq!(std::fs::read_to_string(output).unwrap(), c);
    assert_eq!(std::fs::read(package.artifact("Lib.Base")).unwrap(), object);
}

fn declarations(file: PathBuf) -> Vec<fln::IrDecl> {
    let bytes = std::fs::read(file).unwrap();
    let mut decls = fln::decode_ir_artifact(&bytes, bytes.len()).unwrap().decls;
    decls.sort_by(|a, b| a.name().quick_cmp(b.name()));
    decls
}

#[test]
fn library_user_inductive_projections_match_pinned_ir() {
    let package = Package::new(CONFIG);
    let source = "prelude\ninductive Token where\n  | atom\n  | more (tail : Token)\n\
         def keep (x _y : Token) : Token := x\n\
         def last (_x y : Token) : Token := y\n";
    package.write("Lib.lean", source);
    success(&package.build(&[]));
    let output = package.0.join(".lake/build/ir/Lib.c");
    let c = std::fs::read_to_string(&output).unwrap();
    let object = std::fs::read(package.artifact("Lib")).unwrap();
    for (function, selected, unused) in [("keep", 1, 2), ("last", 2, 1)] {
        for (suffix, cleanup) in [
            ("", format!("(void)x{unused};")),
            ("___boxed", "lean_dec(x2);\n  lean_dec(x1);".to_owned()),
        ] {
            let expected = format!(
                "lp_checked_{function}{suffix}(lean_object *x1, lean_object *x2) {{\n  \
                 lean_inc(x{selected});\n  {cleanup}\n  return x{selected};"
            );
            assert!(c.contains(&expected), "{c}");
        }
    }

    if let Some(reference) = pinned_family_reference() {
        let oracle = Command::new(reference)
            .current_dir(&package.0)
            .args(["-o", "Oracle.olean", "Lib.lean"])
            .output()
            .unwrap();
        assert!(oracle.status.success(), "{oracle:?}");
        let expected = declarations(package.0.join("Oracle.olean"));
        assert_eq!(expected.len(), 8);
        assert_eq!(declarations(package.artifact("Lib")), expected);
    }

    // Constructing a new value must never take the direct return path.
    let source = format!("{source}def wrap (x : Token) : Token := Token.more x\n");
    package.write("Lib.lean", &source);
    success(&package.build(&[]));
    let c = std::fs::read_to_string(&output).unwrap();
    assert!(
        c.contains(
            "lp_checked_wrap(lean_object *x1) {\n  \
        lean_object *x2 = lean_alloc_ctor(1, 1, 0);\n  lean_ctor_set(x2, 0, x1);\n  return x2;"
        ),
        "{c}"
    );
    let updated = std::fs::read(package.artifact("Lib")).unwrap();
    assert_ne!(updated, object);
    if let Some(reference) = pinned_family_reference() {
        let oracle = Command::new(reference)
            .current_dir(&package.0)
            .args(["-o", "WithWrap.olean", "Lib.lean"])
            .output()
            .unwrap();
        assert!(oracle.status.success(), "{oracle:?}");
        let expected = declarations(package.0.join("WithWrap.olean"));
        assert_eq!(expected.len(), 9);
        assert_eq!(declarations(package.artifact("Lib")), expected);
    }

    let source = format!("{source}def pooled : Token := Token.more Token.atom\n");
    package.write("Lib.lean", &source);
    success(&package.build(&[]));
    let c = std::fs::read_to_string(&output).unwrap();
    let pooled = std::fs::read(package.artifact("Lib")).unwrap();
    assert_ne!(pooled, updated);
    assert!(c.contains("static lean_ctor_object fln_storage_0 ="), "{c}");
    assert!(
        c.contains("lp_checked_pooled = &fln_storage_0.m_header;"),
        "{c}"
    );
    if let Some(reference) = pinned_family_reference() {
        let oracle = Command::new(reference)
            .current_dir(&package.0)
            .args(["-o", "WithPool.olean", "Lib.lean"])
            .output()
            .unwrap();
        assert!(oracle.status.success(), "{oracle:?}");
        let expected = declarations(package.0.join("WithPool.olean"));
        assert_eq!(expected.len(), 11);
        assert_eq!(declarations(package.artifact("Lib")), expected);
    }

    // A reduced-arity constructor still needs an adapter. A failed edit
    // must leave the entire successful constant graph available.
    package.write(
        "Lib.lean",
        format!("{source}def reduced (x _y : Token) : Token := Token.more x\n"),
    );
    let error = unsupported_failure(&package.build(&[]));
    assert!(
        error.contains("native C lowering") && error.contains("reduced"),
        "{error}"
    );
    assert_eq!(std::fs::read_to_string(output).unwrap(), c);
    assert_eq!(std::fs::read(package.artifact("Lib")).unwrap(), pooled);
}

#[test]
fn library_closed_constructors_share_across_exports_and_rebuilds() {
    let package = Package::new(CONFIG);
    let source = r#"prelude
inductive Token where
  | atom
  | more (tail : Token)
  | pair (a b : Token)
def pooled : Token := Token.more Token.atom
def deep : Token := Token.more (Token.more Token.atom)
def twin : Token := Token.pair (Token.more Token.atom) (Token.more Token.atom)
def mix (x : Token) : Token := Token.pair (Token.more Token.atom) x
def variant : Token := Token.pair Token.atom (Token.more Token.atom)
"#;
    package.write("Lib.lean", source);
    success(&package.build(&[]));
    let output = package.0.join(".lake/build/ir/Lib.c");
    let c = std::fs::read_to_string(&output).unwrap();
    assert_eq!(c.matches("static lean_ctor_object ").count(), 4, "{c}");
    assert_eq!(c.matches("lean_alloc_ctor(").count(), 1, "{c}");
    assert!(
        c.contains("lp_checked_pooled = &fln_storage_0.m_header;"),
        "{c}"
    );
    assert!(c.contains("lean_object *x2 = fln_closed_0;"), "{c}");
    let actual = declarations(package.artifact("Lib"));
    assert_eq!(actual.len(), 9);
    if let Some(reference) = pinned_family_reference() {
        let oracle = Command::new(reference)
            .current_dir(&package.0)
            .args(["-o", "Pool.olean", "Lib.lean"])
            .output()
            .unwrap();
        assert!(oracle.status.success(), "{oracle:?}");
        assert_eq!(actual, declarations(package.0.join("Pool.olean")));
    }
    let object = std::fs::read(package.artifact("Lib")).unwrap();
    success(&package.build(&[]));
    assert_eq!(std::fs::read_to_string(&output).unwrap(), c);
    assert_eq!(std::fs::read(package.artifact("Lib")).unwrap(), object);

    // A direct alias and a reference from a worker both load the constant.
    package.write(
        "Lib.lean",
        format!("{source}def alias : Token := pooled\ndef reuse (x : Token) : Token := Token.pair x pooled\n"),
    );
    success(&package.build(&[]));
    let c = std::fs::read_to_string(&output).unwrap();
    assert_eq!(c.matches("static lean_ctor_object ").count(), 4, "{c}");
    assert!(
        c.contains("lp_checked_alias = &fln_storage_0.m_header;"),
        "{c}"
    );
    assert!(c.contains("lp_checked_reuse(lean_object *x1)"), "{c}");
    if let Some(reference) = pinned_family_reference() {
        let oracle = Command::new(reference)
            .current_dir(&package.0)
            .args(["-o", "Reused.olean", "Lib.lean"])
            .output()
            .unwrap();
        assert!(oracle.status.success(), "{oracle:?}");
        let expected = declarations(package.0.join("Reused.olean"));
        assert_eq!(expected.len(), 11);
        assert_eq!(declarations(package.artifact("Lib")), expected);
    }

    // The pin preserves a named dependency in a lifted helper even
    // when the C backend can reuse an existing identical allocation.
    package.write(
        "Lib.lean",
        format!("{source}def other : Token := Token.more pooled\n"),
    );
    success(&package.build(&[]));
    let c = std::fs::read_to_string(output).unwrap();
    assert_eq!(c.matches("static lean_ctor_object ").count(), 4, "{c}");
    let actual = declarations(package.artifact("Lib"));
    assert_eq!(actual.len(), 11);
    if let Some(reference) = pinned_family_reference() {
        let oracle = Command::new(reference)
            .current_dir(&package.0)
            .args(["-o", "Named.olean", "Lib.lean"])
            .output()
            .unwrap();
        assert!(oracle.status.success(), "{oracle:?}");
        assert_eq!(actual, declarations(package.0.join("Named.olean")));
    }
}

#[test]
fn library_user_inductive_constructors_match_pinned_ir() {
    let package = Package::new(CONFIG);
    package.write(
        "Lib.lean",
        r#"prelude
inductive Token where
  | atom
  | more (tail : Token)
  | pair (a b : Token)
def wrap (x : Token) : Token := Token.more x
def combine (x y : Token) : Token := Token.pair x y
def flip (x y : Token) : Token := Token.pair y x
def dup (x : Token) : Token := Token.pair x x
def twice (x : Token) : Token := Token.more (Token.more x)
def leaf : Token := Token.atom
def pick (x : Token) : Token := Token.pair Token.atom x
def nest (x : Token) : Token := Token.pair (Token.more x) x
def nest2 (x : Token) : Token := Token.pair x (Token.more x)
def twin (x : Token) : Token := Token.pair (Token.more x) (Token.more x)
def three (x : Token) : Token := Token.pair (Token.pair x x) x
"#,
    );
    success(&package.build(&[]));
    let c = std::fs::read_to_string(package.0.join(".lake/build/ir/Lib.c")).unwrap();
    for part in [
        "lp_checked_leaf = lean_box(0);",
        "lean_ctor_set(x3, 0, x2);\n  lean_ctor_set(x3, 1, x1);",
        "lp_checked_dup(lean_object *x1) {\n  lean_inc(x1);",
        "lp_checked_three(lean_object *x1) {\n  lean_inc_n(x1, 2);",
        "lean_inc_ref(x2);\n  lean_object *x3 = lean_alloc_ctor(2, 2, 0);",
        "lean_ctor_set(x3, 0, x2);\n  lean_ctor_set(x3, 1, x2);",
    ] {
        assert!(c.contains(part), "{c}");
    }
    let actual = declarations(package.artifact("Lib"));
    assert_eq!(actual.len(), 11);
    if let Some(reference) = pinned_family_reference() {
        let oracle = Command::new(reference)
            .current_dir(&package.0)
            .args(["-o", "Oracle.olean", "Lib.lean"])
            .output()
            .unwrap();
        assert!(oracle.status.success(), "{oracle:?}");
        assert_eq!(actual, declarations(package.0.join("Oracle.olean")));
    }
}

#[test]
fn library_record_constructors_keep_heap_and_tagged_parameter_order() {
    let Some(reference) = pinned_family_reference() else {
        return;
    };
    let path = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .unwrap_or_else(|| reference.parent().unwrap().join("../lib/lean"));
    let package = Package::new(CONFIG);
    package.write(
        "Lib.lean",
        "prelude\nimport Init.Prelude\nstructure Row where\n  n : Nat\n  s : String\n\
         def row (n : Nat) (s : String) : Row := Row.mk n s\n\
         def reversed (s : String) (n : Nat) : Row := Row.mk n s\n",
    );
    success(&package.build_with_lean_path(&[], &path));
    let oracle = Command::new(reference)
        .current_dir(&package.0)
        .env("LEAN_PATH", &path)
        .args(["-o", "Oracle.olean", "-i", "Oracle.ilean", "Lib.lean"])
        .output()
        .unwrap();
    assert!(oracle.status.success(), "{oracle:?}");
    let expected = declarations(package.0.join("Oracle.olean"));
    assert_eq!(expected.len(), 2);
    assert_eq!(declarations(package.artifact("Lib")), expected);
    let editor =
        |path| fln::decode_ilean(&std::fs::read(path).unwrap(), Default::default()).unwrap();
    assert_eq!(
        editor(package.artifact("Lib").with_extension("ilean")),
        editor(package.0.join("Oracle.ilean")),
    );
    let c = std::fs::read_to_string(package.0.join(".lake/build/ir/Lib.c")).unwrap();
    for (function, n, s) in [("row", 1, 2), ("reversed", 2, 1)] {
        let body = format!(
            "lp_checked_{function}(lean_object *x1, lean_object *x2) {{\n  \
             lean_object *x3 = lean_alloc_ctor(0, 2, 0);\n  \
             lean_ctor_set(x3, 0, x{n});\n  lean_ctor_set(x3, 1, x{s});\n  return x3;"
        );
        assert!(c.contains(&body), "{c}");
    }
}

#[test]
fn library_object_projections_match_pinned_ir_and_emit_borrowed_and_owned_c() {
    let Some(reference) = pinned_family_reference() else {
        return;
    };
    let path = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .unwrap_or_else(|| reference.parent().unwrap().join("../lib/lean"));
    let package = Package::new(CONFIG);
    package.write(
        "Lib.lean",
        "prelude\nimport Init.Prelude\n\
         def echo (n : Nat) : Nat := n\n\
         def echoText (s : String) : String := s\n\
         def keep (x _y : Nat) : Nat := x\n\
         def lastNat (_s : String) (n : Nat) : Nat := n\n\
         def middle (_x y _z : Nat) : Nat := y\n\
         def lastText (_n : Nat) (s : String) : String := s\n",
    );
    success(&package.build_with_lean_path(&[], &path));
    let oracle = Command::new(reference)
        .current_dir(&package.0)
        .env("LEAN_PATH", &path)
        .args(["-o", "Oracle.olean", "Lib.lean"])
        .output()
        .unwrap();
    assert!(oracle.status.success(), "{oracle:?}");
    let expected = declarations(package.0.join("Oracle.olean"));
    assert_eq!(expected.len(), 20);
    assert_eq!(declarations(package.artifact("Lib")), expected);
    let c = std::fs::read_to_string(package.0.join(".lake/build/ir/Lib.c")).unwrap();
    for decl in &expected {
        let function = decl.name().to_display_string().replace("._", "___");
        assert!(
            c.contains(&format!("lean_object *lp_checked_{function}(")),
            "{c}"
        );
    }
    assert!(c.contains("lean_inc(x1);\n  return x1;"), "{c}");
    assert!(
        c.contains("lean_inc_ref(x2);\n  lean_dec_ref(x2);\n  lean_dec(x1);\n  return x2;"),
        "{c}"
    );
    assert!(
        c.contains("lean_inc(x2);\n  lean_dec(x3);\n  lean_dec(x2);\n  lean_dec(x1);"),
        "{c}"
    );

    let source = std::fs::read_to_string(package.0.join("Lib.lean")).unwrap();
    package.write(
        "Lib.lean",
        format!("{source}def twice (n : Nat) : Nat := Nat.add n n\n"),
    );
    success(&package.build_with_lean_path(&[], &path));
    let c = std::fs::read_to_string(package.0.join(".lake/build/ir/Lib.c")).unwrap();
    assert!(c.contains("lp_checked_twice(") && c.contains("lean_nat_add(x1, x1)"));
    let expected = declarations(package.artifact("Lib"));
    assert_eq!(expected.len(), 22);
    package.write(
        "Lib.lean",
        format!("{source}def twice (n : Nat) : Nat := Nat.add (Nat.add n n) n\n"),
    );
    success(&package.build_with_lean_path(&[], &path));
    let c = std::fs::read_to_string(package.0.join(".lake/build/ir/Lib.c")).unwrap();
    assert!(
        c.contains("lean_nat_add(x2, x1);\n  lean_dec(x2);\n  lean_dec(x1);\n  return x3;"),
        "{c}"
    );
    let expected = declarations(package.artifact("Lib"));
    assert_eq!(expected.len(), 22);
    package.write(
        "Lib.lean",
        format!("{source}def twice (n : Nat) : Nat := Nat.add (Nat.pred n) n\n"),
    );
    let error = unsupported_failure(&package.build_with_lean_path(&[], &path));
    assert!(
        error.contains("native C lowering unavailable for twice") && error.contains("in Lib"),
        "{error}"
    );
    assert_eq!(
        std::fs::read_to_string(package.0.join(".lake/build/ir/Lib.c")).unwrap(),
        c
    );
    assert_eq!(declarations(package.artifact("Lib")), expected);
}

#[test]
fn library_nat_calls_match_the_pin_and_keep_the_boxed_release_order() {
    let Some(reference) = pinned_family_reference() else {
        return;
    };
    let path = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .unwrap_or_else(|| reference.parent().unwrap().join("../lib/lean"));
    let package = Package::new(CONFIG);
    package.write(
        "Lib.lean",
        "prelude\nimport Init.Prelude\n\
         def twice (n : Nat) : Nat := Nat.add n n\n\
         def plus (x y : Nat) : Nat := Nat.add x y\n\
         def diff (x y : Nat) : Nat := Nat.sub y x\n\
         def square (n : Nat) : Nat := Nat.mul n n\n\
         def times (x y : Nat) : Nat := Nat.mul x y\n\
         def addOne (x : Nat) : Nat := Nat.add x 1\n",
    );
    success(&package.build_with_lean_path(&[], &path));
    let oracle = Command::new(reference)
        .current_dir(&package.0)
        .env("LEAN_PATH", &path)
        .args(["-o", "Oracle.olean", "Lib.lean"])
        .output()
        .unwrap();
    assert!(oracle.status.success(), "{oracle:?}");
    let expected = declarations(package.0.join("Oracle.olean"));
    assert_eq!(expected.len(), 12);
    assert_eq!(declarations(package.artifact("Lib")), expected);
    let c = std::fs::read_to_string(package.0.join(".lake/build/ir/Lib.c")).unwrap();
    for body in [
        "lean_nat_add(x1, x1);\n  return x2;",
        "lean_nat_mul(x1, x1);\n  lean_dec(x1);\n  return x2;",
        "lean_nat_sub(x2, x1);\n  lean_dec(x2);\n  lean_dec(x1);\n  return x3;",
    ] {
        assert!(c.contains(body), "{body} missing from {c}");
    }
    assert_eq!(
        c.matches("lean_uint64_to_nat(UINT64_C(1));\n  lean_object *x3 = lean_nat_add(x1, x2);")
            .count(),
        2,
        "both direct and boxed entries need distinct literal and result slots: {c}"
    );
    let include = path.join("../../include");
    if include.join("lean/lean.h").is_file() {
        let check = Command::new("cc")
            .args(["-fsyntax-only", "-I"])
            .arg(include)
            .arg(package.0.join(".lake/build/ir/Lib.c"))
            .output();
        match check {
            Ok(output) => assert!(output.status.success(), "{output:?}"),
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                eprintln!("SKIP C syntax check: no system C compiler");
            }
            Err(error) => panic!("cannot check generated C: {error}"),
        }
    }
}

#[test]
fn library_nested_nat_calls_share_values_and_match_pinned_ownership() {
    let Some(reference) = pinned_family_reference() else {
        return;
    };
    let path = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .unwrap_or_else(|| reference.parent().unwrap().join("../lib/lean"));
    let package = Package::new(CONFIG);
    package.write(
        "Lib.lean",
        r#"prelude
import Init.Prelude
def triple (n : Nat) : Nat := Nat.add (Nat.add n n) n
def pairSum (x y : Nat) : Nat := Nat.add (Nat.add x x) (Nat.add y y)
def poly (x y z : Nat) : Nat := Nat.add (Nat.mul x y) z
def twiceSum (x y : Nat) : Nat := let z := Nat.add x y; Nat.add z z
def share (x y : Nat) : Nat := let z := Nat.add x y; Nat.add (Nat.add z z) z
def reuse (x y : Nat) : Nat := Nat.add (Nat.add x y) (Nat.add x y)
def scattered (x y : Nat) : Nat := Nat.add (Nat.add x 1) (Nat.add y 1)
def increment (x : Nat) : Nat := Nat.add (Nat.add x 3) 7
def mixed (x y : Nat) : Nat := Nat.add (Nat.mul y x) (Nat.sub x y)
"#,
    );
    success(&package.build_with_lean_path(&[], &path));
    let oracle = Command::new(reference)
        .current_dir(&package.0)
        .env("LEAN_PATH", &path)
        .args(["-o", "Oracle.olean", "-i", "Oracle.ilean", "Lib.lean"])
        .output()
        .unwrap();
    assert!(oracle.status.success(), "{oracle:?}");
    let expected = declarations(package.0.join("Oracle.olean"));
    assert_eq!(expected.len(), 18);
    assert_eq!(declarations(package.artifact("Lib")), expected);
    let metadata = |file| {
        fln::decode_ilean(&std::fs::read(file).unwrap(), fln::IleanBudget::default()).unwrap()
    };
    assert_eq!(
        metadata(package.artifact("Lib").with_extension("ilean")),
        metadata(package.0.join("Oracle.ilean"))
    );
    let c = std::fs::read_to_string(package.0.join(".lake/build/ir/Lib.c")).unwrap();
    let function = |name: &str| {
        c.split_once(&format!("*lp_checked_{name}("))
            .unwrap()
            .1
            .split_once("\n}")
            .unwrap()
            .0
    };
    for name in ["twiceSum", "reuse"] {
        let worker = function(name);
        assert_eq!(worker.matches("lean_nat_add(x1, x2)").count(), 1);
        assert_eq!(worker.matches("lean_dec(x3)").count(), 1);
        assert!(
            worker.contains("lean_nat_add(x3, x3);\n  lean_dec(x3);\n  return x4;"),
            "{worker}"
        );
    }
    let mixed = function("mixed___boxed");
    assert!(mixed.contains("lean_nat_add(x3, x4);\n  lean_dec(x4);\n  lean_dec(x3);\n  lean_dec(x2);\n  lean_dec(x1);\n  return x5;"), "{mixed}");
    let shared = function("share");
    assert!(
        shared.contains("lean_nat_add(x4, x3);\n  lean_dec(x3);\n  lean_dec(x4);\n  return x5;"),
        "{shared}"
    );
    let scattered = function("scattered");
    assert_eq!(scattered.matches("lean_uint64_to_nat").count(), 1);
    assert!(!scattered.contains("lean_dec(x3)"));

    // Real imported homogeneous instances use a forwarding lambda and
    // recursive companions absent from the minimal source seed.
    package.write(
        "Lib.lean",
        r#"prelude
import Init.Notation
def triple (n : Nat) : Nat := n + n + n
def pairSum (x y : Nat) : Nat := (x + x) + (y + y)
def poly (x y z : Nat) : Nat := x * y + z
def twiceSum (x y : Nat) : Nat := let z := x + y; z + z
def share (x y : Nat) : Nat := let z := x + y; z + z + z
def reuse (x y : Nat) : Nat := (x + y) + (x + y)
def scattered (x y : Nat) : Nat := (x + 1) + (y + 1)
def increment (x : Nat) : Nat := x + 3 + 7
def mixed (x y : Nat) : Nat := y * x + (x - y)
"#,
    );
    success(&package.build_with_lean_path(&[], &path));
    assert_eq!(declarations(package.artifact("Lib")), expected);
    let notation = std::fs::read_to_string(package.0.join(".lake/build/ir/Lib.c")).unwrap();
    assert!(notation.contains("initialize_Init_Notation("));
    for name in [
        "triple",
        "pairSum",
        "poly",
        "twiceSum",
        "share",
        "reuse",
        "scattered",
        "increment",
        "mixed",
    ] {
        for symbol in [name.to_owned(), format!("{name}___boxed")] {
            let body = function(&symbol);
            assert!(
                notation.contains(&format!("*lp_checked_{symbol}({body}\n}}")),
                "{symbol}"
            );
        }
    }
}

#[test]
fn library_builds_select_multiple_roots_globs_and_refuse_incomplete_families() {
    let package = Package::new(
        r#"name = "my_lib"
defaultTargets = ["First", "Second"]
[[lean_lib]]
name = "First"
roots = ["Root", "Other"]
[[lean_lib]]
name = "Second"
globs = ["Tree.+"]
[[lean_lib]]
name = "Excluded"
"#,
    );
    for stem in ["Root", "Other", "Tree/One", "Tree/Sub/Two"] {
        package.write(&format!("{stem}.lean"), "prelude\n");
    }
    package.write("Excluded.lean", "invalid input");
    success(&package.build(&["First"]));
    assert!(package.artifact("Root").exists());
    assert!(package.artifact("Other").exists());
    assert!(!package.artifact("Tree.One").exists());
    success(&package.build(&[]));
    assert!(package.artifact("Tree.One").exists());
    assert!(package.artifact("Tree.Sub.Two").exists());
    assert!(!package.artifact("Excluded").exists());
    let root = package.artifact("Root");
    let old = std::fs::read(&root).unwrap();
    package.write(
        "Root.lean",
        "prelude\ntheorem ok (P : Prop) (h : P) : P := h\n",
    );
    // A module-system file is now a valid library input. Use a checked
    // higher-order payload whose native export carrier is still unsupported.
    package.write(
        "Tree/One.lean",
        MODULE_BASE.replace(" | right\n", " | right (previous : Prop -> Token)\n"),
    );
    let error = unsupported_failure(&package.build(&[]));
    assert!(error.contains("source export carrier"), "{error}");
    assert_eq!(std::fs::read(&root).unwrap(), old);
    assert!(
        !package
            .artifact("Tree.One")
            .with_extension("olean.private")
            .exists()
    );
    package.write("Tree/One.lean", MODULE_BASE);
    success(&package.build(&[]));
    assert_ne!(std::fs::read(&root).unwrap(), old);
    assert!(
        package
            .artifact("Tree.One")
            .with_extension("ir.hash")
            .is_file()
    );
}

#[test]
fn refuses_incomplete_facets_unhandled_settings_and_missing_implicit_init() {
    let package = library();
    for args in [vec!["+Lib.Top:o"], vec!["+Lib.Top:olean", "--no-build"]] {
        let error = unsupported_failure(&package.build(&args));
        assert!(error.contains("unavailable"), "{error}");
        assert!(!package.0.join(".lake").exists());
    }
    // TOML defaults name declared targets, not CLI module/facet expressions.
    package.write(
        "lakefile.toml",
        CONFIG.replace("[\"Library\"]", "[\"+Lib.Top:olean\"]"),
    );
    unsupported_failure(&package.build(&[]));
    assert!(!package.0.join(".lake").exists());
    package.write("lakefile.toml", CONFIG);
    package.write("Lib/Base.lean", "def plain (A : Type) (a : A) : A := a\n");
    let error = failure(&package.build(&["+Lib.Base:olean"]));
    assert!(
        error.contains("Init") && error.contains("search path"),
        "{error}"
    );
    assert!(!package.0.join(".lake").exists());
    for setting in [
        "precompileModules = true",
        "moreLeanArgs = [\"-DautoImplicit=false\"]",
    ] {
        package.write("lakefile.toml", format!("{CONFIG}{setting}\n"));
        let error = unsupported_failure(&package.build(&["+Lib.Top:olean"]));
        assert!(error.contains("unsupported"), "{error}");
        assert!(!package.0.join(".lake").exists());
    }
}

/// A module whose functions have no C code yet can be checked and published without it, if
/// that is what was asked for. It is checked as in any other build.
#[test]
fn a_lean_only_build_publishes_checked_modules_without_c_code() {
    const TOKENS: &str = "prelude\ninductive Token where\n  | atom\n  | more (tail : Token)\n\
         def keep (x _y : Token) : Token := x\n";
    let package = Package::new(CONFIG);
    let base = "prelude\ninductive Token where\n  | atom\n  | more (tail : Token)\n\
         def reduced (x _y : Token) : Token := Token.more x\n";
    let top = "prelude\nimport Lib.Base\ntheorem kept (P : Prop) (h : P) : P := h\n";
    package.write("Lib/Base.lean", base);
    package.write("Lib.lean", top);
    let error = unsupported_failure(&package.build(&["Library"]));
    assert!(error.contains("native C lowering"), "{error}");
    assert!(error.contains("`lake build --fln-lean-only`"), "{error}");
    assert!(!package.0.join(".lake/build").exists());

    let objects = [package.artifact("Lib"), package.artifact("Lib.Base")];
    let ir = package.0.join(".lake/build/ir");
    for targets in [
        vec!["--fln-lean-only"],
        vec!["Library", "--fln-lean-only"],
        vec!["--fln-lean-only", "+Lib"],
        vec!["--fln-lean-only", "+Lib:leanArts"],
    ] {
        let report = success(&package.build(&targets));
        assert!(report.contains("\"facet\":\"olean\""), "{report}");
        assert!(report.contains("\"modules_built\":2"), "{report}");
        for object in &objects {
            assert!(object.is_file());
            assert!(!object.with_extension("ilean").exists());
        }
        assert!(!ir.exists());
    }
    // What was named with its facet is still made, or refused.
    let error = unsupported_failure(&package.build(&["--fln-lean-only", "+Lib.Base:c"]));
    assert!(error.contains("native C lowering"), "{error}");

    // A wrong proof is a wrong proof.
    let old = std::fs::read(&objects[0]).unwrap();
    let wrong = format!("{top}theorem wrong (P : Prop) : P := P\n");
    package.write("Lib.lean", wrong);
    failure(&package.build(&["--fln-lean-only"]));
    assert_eq!(std::fs::read(&objects[0]).unwrap(), old);

    // No C file of a complete build stays beside modules that it does not belong to.
    package.write("Lib.lean", top);
    package.write("Lib/Base.lean", BASE);
    success(&package.build(&["Library"]));
    let c = ir.join("Lib/Base.c");
    let old_c = std::fs::read(&c).unwrap();
    package.write("Lib/Base.lean", TOKENS);
    success(&package.build(&["--fln-lean-only"]));
    assert_ne!(std::fs::read(&c).unwrap(), old_c);
    let old = std::fs::read(&objects[1]).unwrap();
    package.write("Lib/Base.lean", base);
    let error = unsupported_failure(&package.build(&["--fln-lean-only"]));
    assert!(error.contains("`lake clean`"), "{error}");
    assert_eq!(std::fs::read(&objects[1]).unwrap(), old);

    let other = package.build(&["--fln-lean-only", "--backend=c"]);
    assert!(!other.status.success(), "{other:?}");
    assert!(
        String::from_utf8_lossy(&other.stderr).contains("--fln-lean-only"),
        "{other:?}"
    );
}

#[test]
fn cycles_leaked_sibling_declarations_and_resource_overflow_never_publish() {
    let package = library();
    package.write("Lib/Base.lean", "prelude\nimport Lib.Top\n");
    assert!(failure(&package.build(&["+Lib.Top:olean"])).contains("cycle"));
    package.write("Lib/Base.lean", BASE);
    package.write(
        "Lib/Sibling.lean",
        "prelude\nnoncomputable def leak (A : Type) (a : A) : A := Lib.identity A a\n",
    );
    package.write(
        "Lib/Top.lean",
        "prelude\nimport Lib.Base\nimport Lib.Sibling\n",
    );
    assert!(failure(&package.build(&["+Lib.Top:olean"])).contains("Lib.Sibling"));
    package.write("Lib/Base.lean", vec![b' '; 1024 * 1024 + 1]);
    let exhausted = package.build(&["+Lib.Base:olean"]);
    assert_eq!(exhausted.status.code(), Some(3), "{exhausted:?}");
    assert!(exhausted.stdout.is_empty(), "{exhausted:?}");
    let error = String::from_utf8(exhausted.stderr).unwrap();
    assert!(error.contains("\"status\":\"inconclusive\""), "{error}");
    assert!(error.contains("\"class\":\"resource\""), "{error}");
    assert!(error.contains("\"authority\":false"), "{error}");
    assert!(!package.0.join(".lake").exists());
}

#[test]
fn lake_source_budgets_are_checked_before_loading_the_package() {
    let package = Package::new(CONFIG);
    for flags in [
        &["--max-bytes"][..],
        &["--max-modules="],
        &["--max-modules", "-1"],
        &["--max-bytes=0"],
        &["--max-modules=4097"],
        &["--max-bytes", "67108865"],
        &["--max-modules=9999999999999999999999999"],
        &["--max-bytes", "1", "--max-bytes=2"],
        &["--max-modules=1", "--max-modules", "2"],
    ] {
        let detail = failure(&package.build(flags));
        assert!(detail.contains("--max-"), "{flags:?} {detail}");
    }
    let other = Command::new(env!("CARGO_BIN_EXE_lake"))
        .current_dir(&package.0)
        .args(["--max-modules", "2", "env"])
        .output()
        .unwrap();
    assert!(failure(&other).contains("require lake build or lake query"));
    assert!(!package.0.join(".lake").exists());
}

#[test]
fn lake_source_budgets_cover_discovery_checking_warm_reuse_and_explanation() {
    let package = Package::new(CONFIG);
    let mut root = String::from("prelude\nimport Lib.Base\n");
    let base = format!("{BASE}-- {}\n", "x".repeat(1024 * 1024));
    package.write("Lib/Base.lean", &base);
    let leaf = "prelude\n";
    for index in 0..255 {
        package.write(&format!("Lib/M{index}.lean"), leaf);
        root.push_str(&format!("import Lib.M{index}\n"));
    }
    root.push_str("noncomputable def again (A : Type) (a : A) : A := Lib.identity A a\n");
    package.write("Lib.lean", &root);
    let bytes = base.len() + root.len() + 255 * leaf.len();
    let exact = format!("--max-bytes={bytes}");
    let short = format!("--max-bytes={}", bytes - 1);
    let stopped = |output: Output, cause: &str| {
        assert_eq!(output.status.code(), Some(3), "{output:?}");
        assert!(output.stdout.is_empty());
        let detail = String::from_utf8(output.stderr).unwrap();
        for field in [
            "\"status\":\"inconclusive\"",
            "\"class\":\"resource\"",
            "\"authority\":false",
            cause,
        ] {
            assert!(detail.contains(field), "{detail}");
        }
    };
    let explain = |flags: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_fln"))
            .current_dir(&package.0)
            .args(["build", "explain", "--json"])
            .args(flags)
            .env("LEAN_PATH", package.0.join("no-imports"))
            .output()
            .unwrap()
    };
    stopped(package.build(&["+Lib:olean"]), "1048576-byte");
    stopped(package.build(&[&exact, "+Lib:olean"]), "exceeds 256");
    let check = |flags: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_fln"))
            .current_dir(&package.0)
            .args(["check-source", "--json", &exact])
            .args(flags)
            .arg("Lib.lean")
            .env("LEAN_PATH", package.0.join("no-imports"))
            .output()
            .unwrap()
    };
    let limited = check(&[]);
    assert_eq!(limited.status.code(), Some(3), "{limited:?}");
    let detail = String::from_utf8(limited.stderr).unwrap();
    assert!(detail.contains("\"outcome\":\"resource\""));
    assert!(detail.contains("\"authority\":false"));
    assert!(detail.contains("exceeds 256"));
    let checked = success(&check(&["--max-modules", "257"]));
    assert!(checked.contains("\"files\":257"), "{checked}");
    assert!(checked.contains(&format!("\"sourceBytes\":{bytes},")));
    assert!(!package.0.join(".lake").exists());

    let cold = success(&package.build(&[&exact, "--max-modules", "257", "+Lib:olean"]));
    assert!(cold.contains("\"modules_built\":257"), "{cold}");
    assert!(cold.contains("\"module_elaborations\":257"), "{cold}");
    assert!(inspect(&package.artifact("Lib")).contains("again"));
    let warm = success(&package.build(&[
        "--watch=stdin",
        "--max-modules=257",
        "--max-bytes",
        &bytes.to_string(),
        "+Lib:olean",
    ]));
    assert!(warm.contains("\"modules_cached\":257"), "{warm}");
    assert!(warm.contains("\"module_elaborations\":0"), "{warm}");
    let report = success(&explain(&[&exact, "--max-modules=257"]));
    assert!(report.contains("\"reference_decision\":\"up-to-date\""));

    // The header query and artifact request must share the same source reads.
    let mixed = Command::new(env!("CARGO_BIN_EXE_lake"))
        .current_dir(&package.0)
        .args(["--max-modules", "257", "--json", "query", &exact])
        .args(["+Lib:transImports", "+Lib:olean"])
        .env("LEAN_PATH", package.0.join("no-imports"))
        .env("FLN_IMPORT_REUSE_DIR", package.0.join(".records"))
        .output()
        .unwrap();
    let results = success(&mixed);
    assert_eq!(results.lines().count(), 2);
    assert!(results.contains("\"Lib.M254\""));
    assert!(results.contains("Lib.olean"));

    let snapshot = package.0.join(".lake/build/fln-build.snapshot");
    let previous = std::fs::read(&snapshot).unwrap();
    let object = std::fs::read(package.artifact("Lib")).unwrap();
    stopped(explain(&[&exact]), "exceeds 256");
    stopped(explain(&[&short, "--max-modules=257"]), "byte input limit");
    stopped(
        package.build(&[&short, "--max-modules=257", "+Lib:olean"]),
        "byte input limit",
    );
    stopped(package.build(&[&exact, "+Lib:olean"]), "exceeds 256");
    assert_eq!(std::fs::read(snapshot).unwrap(), previous);
    assert_eq!(std::fs::read(package.artifact("Lib")).unwrap(), object);
}

#[test]
fn output_preflight_refuses_bad_destinations_before_replacing_any_artifact() {
    let package = library();
    package.write(".lake/build/lib/lean/Lib/Base.olean", "previous artifact");
    std::fs::create_dir_all(package.artifact("Lib.Top")).unwrap();
    let error = failure(&package.build(&["+Lib.Top:olean"]));
    assert!(error.contains("not a regular file"), "{error}");
    assert_eq!(
        std::fs::read(package.artifact("Lib.Base")).unwrap(),
        b"previous artifact"
    );
}

#[cfg(unix)]
#[test]
fn symlinked_sources_and_output_directories_are_refused() {
    let package = Package::new(CONFIG);
    let outside = Package::new(CONFIG);
    outside.write("Base.lean", BASE);
    std::fs::create_dir_all(package.0.join("Lib")).unwrap();
    std::os::unix::fs::symlink(outside.0.join("Base.lean"), package.0.join("Lib/Base.lean"))
        .unwrap();
    let error = failure(&package.build(&["+Lib.Base:olean"]));
    assert!(error.contains("symlink"), "{error}");
    assert!(!package.0.join(".lake").exists());

    let package = library();
    std::fs::create_dir_all(package.0.join(".lake/build/lib")).unwrap();
    std::os::unix::fs::symlink(&outside.0, package.0.join(".lake/build/lib/lean")).unwrap();
    assert!(failure(&package.build(&["+Lib.Top:olean"])).contains("symlink"));
    assert!(!outside.0.join("Lib/Top.olean").exists());
}

/// `lake build --jobs N` admits the external `.olean` closure N modules at a time
/// and builds the same report and the same artifact bytes at every N. The
/// consumer's closure holds two siblings that import only `Lib.Base`.
#[test]
fn external_imports_build_identically_at_one_and_several_jobs() {
    let library =
        Package::new("name = \"checked\"\n[[lean_lib]]\nname = \"Library\"\nroots = [\"Lib\"]\n");
    library.write("Lib/Base.lean", BASE);
    library.write(
        "Lib/Left.lean",
        "prelude\nimport Lib.Base\nnoncomputable def Lib.left (A : Type) (a : A) : A := Lib.identity A a\n",
    );
    library.write(
        "Lib/Right.lean",
        "prelude\nimport Lib.Base\ntheorem Lib.right (P : Prop) (h : P) : P := h\n",
    );
    success(&library.build(&["+Lib.Left:olean", "+Lib.Right:olean"]));
    let built = |jobs: &str| {
        let consumer = Package::new("name = \"consumer\"\n[[lean_lib]]\nname = \"Consumer\"\n");
        consumer.write(
            "Consumer.lean",
            "prelude\nimport Lib.Left\nimport Lib.Right\nnoncomputable def Consumer.value (A : Type) (a : A) : A := Lib.left A a\ntheorem Consumer.proof (P : Prop) (h : P) : P := Lib.right P h\n",
        );
        let output = Command::new(env!("CARGO_BIN_EXE_lake"))
            .arg("--dir")
            .arg(&consumer.0)
            // The council's job count is this test's subject. Under the default
            // `reuse-verified` posture the second build would reuse the first one's
            // record and report it, so the posture is pinned (bead `fln-uyuz`).
            .args([
                "--json",
                "build",
                "--import-posture",
                "recheck",
                "--jobs",
                jobs,
                "+Consumer:olean",
            ])
            .env("LEAN_PATH", library.0.join(".lake/build/lib/lean"))
            .output()
            .unwrap();
        let report = success(&output).replace(&consumer.0.display().to_string(), "<package>");
        (
            report,
            std::fs::read(consumer.artifact("Consumer")).unwrap(),
        )
    };
    let serial = built("1");
    assert!(serial.0.contains("\"modules_built\":1"), "{}", serial.0);
    for jobs in ["2", "5"] {
        assert_eq!(built(jobs), serial, "--jobs {jobs}");
    }

    let refused = failure(
        &Command::new(env!("CARGO_BIN_EXE_lake"))
            .arg("--dir")
            .arg(&library.0)
            .args(["--json", "build", "--jobs", "0", "+Lib.Left:olean"])
            .output()
            .unwrap(),
    );
    assert!(
        refused.contains("--jobs takes a positive thread count"),
        "{refused}"
    );
}

/// A source module's own `protected` declarations survive into the `.olean` Lake
/// builds (bead `fln-eq4k`): the pin's `protectedExt` block, sorted by
/// `Name.quickLt` as the pin writes it and binary-searches it. Two readers then
/// agree on a consumer: FrankenLean's `check-source` and, when installed, the
/// pinned Reference `lean` itself, which refuses each tag's atomic name under
/// `open` and accepts the qualified name and the unprotected sibling.
#[test]
fn protected_declarations_survive_into_the_olean_for_both_readers() {
    let package = Package::new(CONFIG);
    package.write(
        "Lib/Guard.lean",
        "prelude\nnamespace Lib\nprotected def one (P : Prop) (h : P) : P := h\n\
         protected def two (P : Prop) (h : P) : P := h\n\
         protected theorem three (P : Prop) (h : P) : P := h\n\
         def plain (P : Prop) (h : P) : P := h\nend Lib\n",
    );
    success(&package.build(&["+Lib.Guard:olean"]));
    let bytes = std::fs::read(package.artifact("Lib.Guard")).unwrap();
    let blocks = fln_olean::region::OleanView::parse(&bytes)
        .unwrap()
        .extension_payloads(fln_olean::region::WalkBudget::default(), 1 << 20)
        .unwrap();
    let decoded = fln_olean::source_extensions::decode(
        &blocks,
        fln_olean::source_extensions::DecodeLimits::default(),
    )
    .unwrap();
    let mut expected: Vec<_> = ["Lib.one", "Lib.two", "Lib.three"]
        .map(|name| fln_core::name::Name::from_components(name.split('.')))
        .into();
    expected.sort_by(|left, right| left.quick_cmp(right));
    assert_eq!(decoded.protected, expected, "written in Name.quickLt order");

    let client = Package::new("name = \"client\"\n");
    // Inside `namespace Lib`, not under `open Lib`: the pin's resolution rule is the
    // same at the current namespace, and `open Lib` would test something else. A
    // FrankenLean-written olean records no `namespacesExt` entry, so the pin refuses
    // `open Lib` itself as an "unknown namespace", whatever the tags say.
    let consumer =
        |body: &str| format!("prelude\nimport Lib.Guard\nnamespace Lib\n{body}\nend Lib\n");
    // (program body, the pin's verdict on it)
    let cases = [
        ("theorem u (P : Prop) (h : P) : P := one P h", false),
        ("theorem u (P : Prop) (h : P) : P := two P h", false),
        ("theorem u (P : Prop) (h : P) : P := three P h", false),
        ("theorem u (P : Prop) (h : P) : P := Lib.one P h", true),
        ("theorem u (P : Prop) (h : P) : P := plain P h", true),
    ];
    let lib = package.0.join(".lake/build/lib/lean");
    let pinned = std::env::var_os("HOME")
        .map(|home| PathBuf::from(home).join(".elan/toolchains/leanprover--lean4---v4.36.0"))
        .filter(|root| root.join("bin/lean").is_file());
    assert!(
        pinned.is_some() || std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "FLN_REQUIRE_REFERENCE is set but the pinned Reference is absent"
    );
    for (index, (body, accepted)) in cases.iter().enumerate() {
        let file = format!("Use{index}.lean");
        client.write(&file, consumer(body));
        let fln = Command::new(env!("CARGO_BIN_EXE_fln"))
            .args(["check-source", "--json", "--import-posture", "recheck"])
            .arg(client.0.join(&file))
            .env("LEAN_PATH", &lib)
            .env("FLN_IMPORT_REUSE_DIR", client.0.join(".records"))
            .output()
            .unwrap();
        assert_eq!(fln.status.success(), *accepted, "fln on {body}: {fln:?}");
        let Some(root) = &pinned else {
            eprintln!("SKIP: pinned Reference absent; FrankenLean's verdict only");
            continue;
        };
        let search = std::env::join_paths([lib.clone(), root.join("lib/lean")]).unwrap();
        let lean = Command::new(root.join("bin/lean"))
            .arg(client.0.join(&file))
            .env("LEAN_PATH", search)
            .output()
            .unwrap();
        assert_eq!(
            lean.status.success(),
            *accepted,
            "the pinned lean on {body}, reading FrankenLean's olean: {lean:?}"
        );
        if !accepted {
            // Refused because the tag held the atomic name back, nothing else.
            let said = String::from_utf8_lossy(&lean.stdout);
            assert!(
                said.contains("Unknown identifier"),
                "the pinned lean refused {body} for another reason: {said}"
            );
        }
    }
}

#[test]
fn export_alias_libraries_build_and_resolve_through_physical_lake_outputs() {
    let package = Package::new(CONFIG);
    package.write("Lib/Base.lean","prelude\nnamespace Original\ninductive Token where | mk\ndef identity (x : Token) : Token := x\nend Original\nexport Original (Token identity)");
    package.write("Lib.lean","prelude\nimport Lib.Base\nnamespace Facade.Inner\nexport Original (Token identity)\nend Facade.Inner");
    success(&package.build(&["+Lib:olean"]));
    let base = std::fs::read(package.artifact("Lib.Base")).unwrap();
    let bridge = std::fs::read(package.artifact("Lib")).unwrap();
    assert_eq!(&bridge[..5], b"olean");
    success(&package.build(&["+Lib:olean"]));
    assert_eq!(std::fs::read(package.artifact("Lib.Base")).unwrap(), base);
    assert_eq!(std::fs::read(package.artifact("Lib")).unwrap(), bridge);
    let client = Package::new("name = \"aliasclient\"\n");
    client.write("Use.lean","prelude\nimport Lib\nopen Facade.Inner\ntheorem useAlias (P : Token -> Prop) (x : Token) (h : P x) : P (identity x) := h");
    let out = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["check-source", "--json", "--import-posture", "recheck"])
        .arg(client.0.join("Use.lean"))
        .env("LEAN_PATH", package.0.join(".lake/build/lib/lean"))
        .env("FLN_IMPORT_REUSE_DIR", client.0.join(".records"))
        .output()
        .unwrap();
    let report = success(&out);
    assert!(
        report.contains("\"trust\":\"recheck\",\"admission\":\"council\""),
        "{report}"
    );
}

#[test]
fn scoped_instance_libraries_build_and_keep_scope_activation_after_import() {
    let package = Package::new(CONFIG);
    package.write(
        "Lib/Base.lean",
        "prelude\ninductive Token where | left | right\nclass Pick where\n  value : Token\n\
         instance fallback : Pick := Pick.mk Token.left\nnamespace Regional\n\
         scoped instance preferred : Pick := Pick.mk Token.right\nend Regional\n",
    );
    package.write("Lib.lean", "prelude\nimport Lib.Base\n");
    success(&package.build(&["+Lib:olean"]));
    let bytes = std::fs::read(package.artifact("Lib.Base")).unwrap();
    success(&package.build(&["+Lib:olean"]));
    assert_eq!(std::fs::read(package.artifact("Lib.Base")).unwrap(), bytes);
    let client = Package::new("name = \"scopedclient\"\n");
    let library = package.0.join(".lake/build/lib/lean");
    let reference = std::env::var_os("FLN_REFERENCE_BIN")
        .map(PathBuf::from)
        .or_else(|| {
            std::env::var_os("HOME").map(|home| {
                PathBuf::from(home).join(".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean")
            })
        })
        .filter(|binary| binary.is_file());
    assert!(
        reference.is_some() || std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "FLN_REQUIRE_REFERENCE is set but the pinned Reference is absent"
    );
    let check_reference = |file: &str, accepted: bool| {
        let Some(binary) = &reference else {
            eprintln!("SKIP: pinned Reference absent; FrankenLean's verdict only");
            return;
        };
        let reference_library = std::env::var_os("FLN_REFERENCE_LIB")
            .map(PathBuf::from)
            .unwrap_or_else(|| binary.parent().unwrap().parent().unwrap().join("lib/lean"));
        let output = Command::new(binary)
            .arg(client.0.join(file))
            .env(
                "LEAN_PATH",
                std::env::join_paths([library.clone(), reference_library]).unwrap(),
            )
            .output()
            .unwrap();
        assert_eq!(
            output.status.success(),
            accepted,
            "pinned Reference on {file}, importing FrankenLean's scoped instance: {output:?}"
        );
    };
    for (index, (scope, expected)) in [("", "left"), ("open scoped Regional\n", "right")]
        .into_iter()
        .enumerate()
    {
        let file = format!("Use{index}.lean");
        client.write(
            &file,
            format!(
                "prelude\nimport Lib\n{scope}\
                 theorem choiceProof (P : Token -> Prop) (h : P Token.{expected}) : P Pick.value := h\n"
            ),
        );
        let output = Command::new(env!("CARGO_BIN_EXE_fln"))
            .args(["check-source", "--json", "--import-posture", "recheck"])
            .arg(client.0.join(&file))
            .env("LEAN_PATH", &library)
            .env("FLN_IMPORT_REUSE_DIR", client.0.join(".records"))
            .output()
            .unwrap();
        success(&output);
        check_reference(&file, true);
    }
    client.write(
        "Wrong.lean",
        "prelude\nimport Lib\nopen scoped Regional\n\
         theorem wrongProof (P : Token -> Prop) (h : P Token.left) : P Pick.value := h\n",
    );
    let output = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["check-source", "--json", "--import-posture", "recheck"])
        .arg(client.0.join("Wrong.lean"))
        .env("LEAN_PATH", &library)
        .env("FLN_IMPORT_REUSE_DIR", client.0.join(".records"))
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    check_reference("Wrong.lean", false);
}

#[test]
fn warm_module_system_builds_readmit_tripartite_records_and_recover_from_corruption() {
    let package = module_library();
    let cold = success(&package.build(&["+Lib.Top:olean"]));
    assert!(cold.contains("\"modules_built\":2"), "{cold}");
    assert!(cold.contains("\"modules_cached\":0"), "{cold}");
    assert!(cold.contains("\"module_elaborations\":2"), "{cold}");
    let cold_families: Vec<_> = ["Lib.Base", "Lib.Top"]
        .into_iter()
        .map(|name| family_bytes(&package, name))
        .collect();

    let warm = success(&package.build(&["+Lib.Top:olean"]));
    assert!(warm.contains("\"modules_built\":2"), "{warm}");
    assert!(warm.contains("\"modules_cached\":2"), "{warm}");
    assert!(warm.contains("\"module_elaborations\":0"), "{warm}");
    assert!(warm.contains("\"decision\":\"cached\""), "{warm}");
    assert!(warm.contains("\"record\":\"hit\""), "{warm}");
    for (name, expected) in ["Lib.Base", "Lib.Top"].into_iter().zip(&cold_families) {
        assert_eq!(&family_bytes(&package, name), expected);
    }

    let explain = success(
        &Command::new(env!("CARGO_BIN_EXE_fln"))
            .args(["build", "explain", "--json", "--dir"])
            .arg(&package.0)
            .env("LEAN_PATH", package.0.join("no-imports"))
            .output()
            .unwrap(),
    );
    assert!(
        explain.contains("\"reference_decision\":\"up-to-date\""),
        "{explain}"
    );
    assert!(explain.contains("\"module_records\":\"on\""), "{explain}");

    // Corrupt every persisted module record byte-file; the next build must refuse
    // the damaged records, re-elaborate cleanly, rewrite valid records, and emit
    // identical `.olean`, `.olean.server`, and `.olean.private` families.
    let mut record_files = Vec::new();
    let mut dirs = vec![package.0.join(".records")];
    while let Some(dir) = dirs.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else {
            continue;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                dirs.push(path);
            } else if path.is_file() {
                record_files.push(path);
            }
        }
    }
    assert!(
        !record_files.is_empty(),
        "expected persisted module records"
    );
    for file in &record_files {
        let mut bytes = std::fs::read(file).unwrap();
        bytes[0] ^= 0xff;
        std::fs::write(file, bytes).unwrap();
    }
    let recovered = success(&package.build(&["+Lib.Top:olean"]));
    assert!(recovered.contains("\"modules_cached\":0"), "{recovered}");
    assert!(
        recovered.contains("\"module_elaborations\":2"),
        "{recovered}"
    );
    assert!(recovered.contains("refused:"), "{recovered}");
    for (name, expected) in ["Lib.Base", "Lib.Top"].into_iter().zip(&cold_families) {
        assert_eq!(&family_bytes(&package, name), expected);
    }
    let warm_after_recovery = success(&package.build(&["+Lib.Top:olean"]));
    assert!(
        warm_after_recovery.contains("\"modules_cached\":2"),
        "{warm_after_recovery}"
    );
}

#[test]
fn executable_module_facets_build_checked_dependencies_and_reuse_their_records() {
    let package = Package::new(concat!(
        "name = \"program\"\nsrcDir = \"src\"\nbuildDir = \"products\"\n",
        "[[require]]\nname = \"shared\"\npath = \"dep\"\n",
        "[[lean_lib]]\nname = \"Library\"\nroots = [\"Lib\"]\nsrcDir = \"proofs\"\n",
        "[[lean_exe]]\nname = \"runner\"\nroot = \"App.Main\"\nsrcDir = \"app\"\n",
    ));
    package.write(
        "dep/lakefile.toml",
        concat!(
            "name = \"shared\"\nsrcDir = \"code\"\nbuildDir = \"out\"\n",
            "[[lean_lib]]\nname = \"Shared\"\n",
            "[[lean_exe]]\nname = \"shadow\"\nroot = \"App.Main\"\n",
        ),
    );
    package.write(
        "dep/code/Shared/Base.lean",
        "prelude\nnoncomputable def Shared.identity (A : Type) (a : A) : A := a\n",
    );
    package.write(
        "src/proofs/Lib/Base.lean",
        "prelude\nimport Shared.Base\nnoncomputable def Lib.identity (A : Type) (a : A) : A := Shared.identity A a\n",
    );
    package.write(
        "src/app/App/Main.lean",
        "prelude\nimport Lib.Base\nnoncomputable def App.identity (A : Type) (a : A) : A := Lib.identity A a\n",
    );
    package.write("src/app/App/Main/Child.lean", BASE);
    package.write("src/app/App/Unused.lean", "not a Lean module");
    let targets = ["+App.Main:olean"];
    let cold = success(&package.build(&targets));
    assert!(cold.contains("\"modules_built\":3"), "{cold}");
    assert!(cold.contains("\"snapshot\":\"written\""), "{cold}");
    let outputs = [
        package.0.join("products/lib/lean/App/Main.olean"),
        package.0.join("products/lib/lean/Lib/Base.olean"),
        package.0.join("dep/out/lib/lean/Shared/Base.olean"),
    ];
    assert!(inspect(&outputs[0]).contains("App.identity"));
    let bytes: Vec<_> = outputs
        .iter()
        .map(|path| std::fs::read(path).unwrap())
        .collect();
    let warm = success(&package.build(&targets));
    assert!(warm.contains("\"modules_cached\":3"), "{warm}");
    assert!(warm.contains("\"module_elaborations\":0"), "{warm}");
    for (path, previous) in outputs.iter().zip(&bytes) {
        assert_eq!(std::fs::read(path).unwrap(), *previous);
    }
    let explanation = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["build", "explain", "--json", "--dir"])
        .arg(&package.0)
        .arg("+App.Main:olean")
        .env("LEAN_PATH", package.0.join("no-imports"))
        .output()
        .unwrap();
    let explanation = success(&explanation);
    assert!(
        explanation.contains("\"reference_decision\":\"up-to-date\""),
        "{explanation}"
    );
    assert!(
        explanation.contains("\"name\":\"Shared.Base\""),
        "{explanation}"
    );
    assert!(unsupported_failure(&package.build(&["runner:olean"])).contains("select the module"));
    assert!(failure(&package.build(&["+App.Main.Child:olean"])).contains("declared lean_lib"));
    assert!(unsupported_failure(&package.build(&["runner"])).contains("unavailable"));
    assert!(!package.0.join("products/bin/runner").exists());
    assert!(
        !package
            .0
            .join("products/lib/lean/App/Unused.olean")
            .exists()
    );

    package.write(
        "src/app/App/Main.lean",
        "prelude\ntheorem impossible : False := by rfl\n",
    );
    failure(&package.build(&targets));
    for (path, previous) in outputs.iter().zip(&bytes) {
        assert_eq!(std::fs::read(path).unwrap(), *previous);
    }
}

#[test]
fn explicit_executable_roots_do_not_replace_library_import_sources() {
    let package = Package::new(concat!(
        "name = \"selection\"\n",
        "[[lean_lib]]\nname = \"Library\"\nroots = [\"App\"]\nsrcDir = \"lib\"\n",
        "[[lean_exe]]\nname = \"runner\"\nroot = \"App.Main\"\nsrcDir = \"app\"\n",
    ));
    package.write(
        "app/App/Main.lean",
        "prelude\nnoncomputable def executableOrigin (A : Type) (a : A) : A := a\n",
    );
    package.write(
        "lib/App/Main.lean",
        "prelude\nnoncomputable def libraryOrigin (A : Type) (a : A) : A := a\n",
    );
    package.write(
        "lib/App/Use.lean",
        "prelude\nimport App.Main\nnoncomputable def consumer (A : Type) (a : A) : A := libraryOrigin A a\n",
    );
    success(&package.build(&["+App.Main:olean"]));
    assert!(inspect(&package.artifact("App.Main")).contains("executableOrigin"));
    success(&package.build(&["+App.Use:olean"]));
    let imported = inspect(&package.artifact("App.Main"));
    assert!(imported.contains("libraryOrigin"), "{imported}");
    assert!(!imported.contains("executableOrigin"), "{imported}");
    // A focused explanation of an imported node retains the original import
    // selection; it does not become a new explicit executable-root target.
    let explain = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["build", "explain", "--json", "--dir"])
        .arg(&package.0)
        .arg("App.Main")
        .env("LEAN_PATH", package.0.join("no-imports"))
        .output()
        .unwrap();
    let explain = success(&explain);
    assert!(
        explain.contains("\"reference_decision\":\"up-to-date\""),
        "{explain}"
    );
    let old = std::fs::read(package.artifact("App.Main")).unwrap();
    for targets in [
        ["+App.Main:olean", "+App.Use:olean"],
        ["+App.Use:olean", "+App.Main:olean"],
    ] {
        let error = unsupported_failure(&package.build(&targets));
        assert!(
            error.contains("different build-target and library-import"),
            "{error}"
        );
        assert_eq!(std::fs::read(package.artifact("App.Main")).unwrap(), old);
    }
}

#[test]
fn selecting_executable_modules_does_not_make_them_library_imports() {
    let package = Package::new(concat!(
        "name = \"visibility\"\n",
        "[[lean_exe]]\nname = \"first\"\nroot = \"First\"\n",
        "[[lean_exe]]\nname = \"second\"\nroot = \"Second\"\n",
    ));
    package.write("First.lean", "prelude\nimport Second\n");
    package.write("Second.lean", BASE);
    for targets in [
        ["+First:olean", "+Second:olean"],
        ["+Second:olean", "+First:olean"],
    ] {
        let error = failure(&package.build(&targets));
        assert!(
            error.contains("not an importable lean_lib module"),
            "{error}"
        );
        assert!(!package.0.join(".lake").exists());
    }
}

#[test]
fn executable_module_ir_facets_execute_in_the_pinned_reference() {
    let Some(reference) = pinned_family_reference() else {
        return;
    };
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .unwrap_or_else(|| reference.parent().unwrap().join("../lib/lean"));
    let package = Package::new(
        "name = \"irProgram\"\n[[lean_exe]]\nname = \"runner\"\nroot = \"App.Main\"\n",
    );
    package.write(
        "App/Main.lean",
        concat!(
            "module\nprelude\npublic import Init.Notation\n",
            "public def entryAnswer (n : Nat) : Nat := n + 2\n",
        ),
    );
    let build = || {
        Command::new(env!("CARGO_BIN_EXE_lake"))
            .arg("--dir")
            .arg(&package.0)
            .args(["--json", "build", "+App.Main:ir"])
            .env("LEAN_PATH", &lib)
            .env("FLN_IMPORT_REUSE_DIR", package.0.join(".records"))
            .output()
            .unwrap()
    };
    let report = success(&build());
    assert!(report.contains("\"executable_modules\":1"), "{report}");
    let artifact = package.artifact("App.Main");
    let bytes = std::fs::read(artifact.with_extension("ir")).unwrap();
    let view = fln_olean::region::OleanView::parse(&bytes).unwrap();
    let blocks = view
        .extension_payloads(fln_olean::region::WalkBudget::default(), 16 << 20)
        .unwrap();
    let ir = fln_olean::ir::decode_ir(&blocks, Default::default()).unwrap();
    assert!(
        ir.decls
            .iter()
            .any(|declaration| declaration.name().to_display_string() == "entryAnswer")
    );
    package.write("Use.lean", "import App.Main\n#eval entryAnswer 40\n");
    let output = Command::new(&reference)
        .arg(package.0.join("Use.lean"))
        .env("LEAN_PATH", package.0.join(".lake/build/lib/lean"))
        .output()
        .unwrap();
    assert_eq!(success(&output), "42\n");
    let warm = success(&build());
    assert!(warm.contains("\"modules_cached\":1"), "{warm}");
    assert_eq!(std::fs::read(artifact.with_extension("ir")).unwrap(), bytes);
    assert!(!package.0.join(".lake/build/bin/runner").exists());
}

#[test]
fn olean_facet_enforces_compiler_prerequisites_like_the_pin() {
    let config = "name = \"p\"\n[[lean_lib]]\nname = \"Shared\"\n";
    let rejected_src = "prelude\ndef Shared.identity (A : Type) (a : A) : A := a\n";
    let package = Package::new(config);
    package.write("Shared.lean", rejected_src);
    let err = failure(&package.build(&["+Shared:olean"]));
    assert!(err.contains("\"class\":\"compilation\""), "{err}");
    assert!(err.contains("Unknown constant `lcAny`"), "{err}");
    assert!(!package.artifact("Shared").exists());

    if let Some(reference) = pinned_family_reference() {
        let pin_lake = reference.parent().unwrap().join("lake");
        if pin_lake.is_file() {
            let pin_pkg = Package::new(config);
            pin_pkg.write("Shared.lean", rejected_src);
            let pin_out = Command::new(&pin_lake)
                .current_dir(&pin_pkg.0)
                .args(["build", "+Shared:olean"])
                .output()
                .unwrap();
            assert_eq!(pin_out.status.code(), Some(1), "{pin_out:?}");
            let combined = format!(
                "{}{}",
                String::from_utf8_lossy(&pin_out.stdout),
                String::from_utf8_lossy(&pin_out.stderr)
            );
            assert!(combined.contains("Unknown constant `lcAny`"), "{combined}");
            assert!(!pin_pkg.artifact("Shared").exists());
        }
    }

    for accepted_src in [
        "prelude\nnoncomputable def Shared.identity (A : Type) (a : A) : A := a\n",
        "prelude\nnoncomputable section\ndef Shared.identity (A : Type) (a : A) : A := a\nend\n",
    ] {
        let ok_pkg = Package::new(config);
        ok_pkg.write("Shared.lean", accepted_src);
        let report = success(&ok_pkg.build(&["+Shared:olean"]));
        assert!(report.contains("\"modules_built\":1"), "{report}");
        assert!(ok_pkg.artifact("Shared").is_file());
    }
}
