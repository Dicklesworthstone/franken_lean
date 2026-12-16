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
fn ilean_facets_publish_resolved_references_and_repair_changed_metadata() {
    check_ilean_build_repair_and_query(BASE, TOP, None);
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
    use fln_olean::{decl::DeclDecoder, region::OleanView};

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
            (data.is_module, data.imports, declarations, blocks)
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
    assert_eq!(params.len(), 1);
    assert!(!params[0].borrow);
    let returned = params[0].x + 1;
    *body = IrBody {
        stmts: vec![
            IrStmt::Dec {
                x: params[0].x,
                n: 1,
                checked: true,
                persistent: false,
            },
            IrStmt::VDecl {
                x: returned,
                ty: result.clone(),
                expr: IrExpr::Lit(IrLit::Num(IrNat::Small(99))),
            },
        ],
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
fn refuses_incomplete_facets_unhandled_settings_and_missing_implicit_init() {
    let package = library();
    for args in [
        vec![],
        vec!["Library"],
        vec!["+Lib.Top:c"],
        vec!["+Lib.Top:olean", "--no-build"],
    ] {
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
