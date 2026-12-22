//! Logical declarations must not prevent the executable facet of their module.
#![forbid(unsafe_code)]
use super::*;
use fln::source_check::modules::imported::SourceOleanImportLimits;
use fln::source_check::modules::{SourceModuleArtifact, SourceModuleIrLimits};
use fln_olean::ir::{IrArg, IrBody, IrDecl, IrExpr, IrLit, IrModule, IrNat, IrStmt, IrTerminal};
use std::collections::BTreeSet;
use std::path::Path;
use std::process::Command;

const LOGICAL: &str = concat!(
    "module\nprelude\n",
    "public inductive Lib.Proof : Prop where | intro\n",
    "public inductive Lib.Value where | left | right\n",
    "public def Lib.proof : Lib.Proof := Lib.Proof.intro\n",
    "public def Lib.proofFunction (P : Prop) (h : P) : P := h\n",
    "public def Lib.Predicate (_A : Type) : Prop := Lib.Proof\n",
    "public def Lib.proofAlias : Lib.Predicate Lib.Value := Lib.Proof.intro\n",
    "public abbrev Lib.Alias : Type := Lib.Value\n",
    "public def Lib.identityType (A : Type) : Type := A\n",
    "public opaque Lib.opaqueProof : Lib.Proof := Lib.Proof.intro\n",
    "public opaque Lib.opaqueType : Type := Lib.Value\n",
);
const LIVE: &str = concat!(
    "public def Lib.live : Lib.Value := Lib.Value.right\n",
    "public opaque Lib.liveOpaque : Lib.Value := Lib.Value.left\n",
    "public def Lib.typeNamedButRelevant (x : Lib.Value) : Lib.Value := x\n",
);
// These fields have runtime representations in the generic structure. Only
// substitution of the concrete parameters reveals the two type formers.
const WRAPPERS: &str = r#"public axiom lcAny : Type
public axiom lcErased : Type
public structure Lib.Map (A : Type) (B : Type) where
  apply : A → B
public def Lib.predicateMap : Lib.Map Lib.Value Prop :=
  Lib.Map.mk (fun _ => Lib.Proof)
public structure Lib.Wrap (A : Type) where
  val : A
public def Lib.propWrapper : Lib.Wrap Prop := Lib.Wrap.mk Lib.Proof
public def Lib.valueWrapper : Lib.Wrap Lib.Value := Lib.Wrap.mk Lib.Value.right
public axiom lcVoid : Type
public def Lib.relay {A B : Type} (f : Lib.Map A B) : Lib.Map A B :=
  Lib.Map.mk (fun x => @Lib.Map.apply A B f x)
public def Lib.compose {A B C : Type} (g : Lib.Map B C) (f : Lib.Map A B) : Lib.Map A C :=
  Lib.Map.mk (fun x => @Lib.Map.apply B C g (@Lib.Map.apply A B f x))
public def Lib.identity {A : Type} : Lib.Map A A := Lib.Map.mk (fun x => x)
public def Lib.pack {A : Type} (a : A) : Lib.Wrap A := Lib.Wrap.mk a
public def Lib.invoke {A B : Type} (a : A) (f : Lib.Map A B) : Lib.Wrap B :=
  Lib.Wrap.mk (@Lib.Map.apply A B f a)
public def Lib.extract {A : Type} (a : Lib.Wrap A) : Lib.Wrap A :=
  Lib.Wrap.mk (@Lib.Wrap.val A a)
public def Lib.dependent {A : Sort u} {B : A → Sort v}
    (x : A) (f : (a : A) → B a) : B x := f x
public def Lib.flipped {A : Type} {B : A → Type}
    (f : (a : A) → B a) (x : A) : B x := f x
@[expose, macro_inline] public def Lib.expand {A : Type} (x _y : A) : A := x
@[expose, macro_inline, noinline] public def Lib.strict (x : Lib.Value) : Lib.Value := x
"#;

// Import the generated artifacts into the pin's interpreter, in a fresh
// environment. The functions in this driver supply real runtime closures.
const CALL_WRAPPERS: &str = r#"import Lean
private unsafe def fetch (A : Type) (env : Lean.Environment) (n : Lean.Name) : IO A :=
  match env.evalConst A {} n (checkMeta := false) with
  | .error message => throw (IO.userError message)
  | .ok value => pure value
unsafe def main : IO Unit := do
  Lean.enableInitializersExecution
  let env ← Lean.importModules #[{ module := `Main, isMeta := true }] {} (loadExts := true)
  let combine ← fetch ((Nat → Nat) → (Nat → Nat) → Nat → Nat) env `Lib.compose._redArg
  let relay ← fetch ((Nat → Nat) → Nat → Nat) env `Lib.relay._redArg
  let ident ← fetch (Unit → Nat → Nat) env `Lib.identity._redArg
  let pack ← fetch (Nat → Nat) env `Lib.pack._redArg
  let extract ← fetch (Nat → Nat) env `Lib.extract._redArg
  let invoke ← fetch (Nat → (Nat → Nat) → Nat) env `Lib.invoke._redArg
  let dependent ← fetch (Nat → (Nat → Nat) → Nat) env `Lib.dependent._redArg
  let flipped ← fetch ((Nat → Nat) → Nat → Nat) env `Lib.flipped._redArg
  let twice := fun x : Nat => 2 * x
  let succ := fun x : Nat => x + 1
  IO.println (reprStr (combine twice succ 20, combine succ twice 20,
    relay succ 7, ident () 9, extract (pack 11), invoke 6 twice,
    dependent 20 twice, flipped succ 41))
"#;
const IRRELEVANT: &[&str] = &[
    "Lib.proof",
    "Lib.proofFunction",
    "Lib.Predicate",
    "Lib.proofAlias",
    "Lib.Alias",
    "Lib.identityType",
    "Lib.opaqueProof",
    "Lib.opaqueType",
];
const RELEVANT: &[&str] = &["Lib.live", "Lib.liveOpaque", "Lib.typeNamedButRelevant"];

fn execution_limits() -> fln::EngineExecutionLimits {
    fln::EngineExecutionLimits::new(limits().source.admission.kernel)
}

fn produce(tail: &str) -> SourceModuleBuild {
    let initial = Engine::builder().build_empty();
    let built = build(
        &initial,
        &[("Main", &format!("{LOGICAL}{tail}"))],
        OleanWriteBudget::default(),
    )
    .unwrap()
    .into_complete()
    .unwrap();
    assert!(initial.environment().is_empty());
    built
}

fn decode_ir(bytes: &[u8]) -> IrModule {
    let view = fln_olean::region::OleanView::parse(bytes).unwrap();
    let blocks = view
        .extension_payloads(fln::OleanWalkBudget::default(), 16 << 20)
        .unwrap();
    fln_olean::ir::decode_ir(&blocks, Default::default()).unwrap()
}

fn decode_ir_file(path: &Path) -> IrModule {
    let ir_bytes = std::fs::read(path).unwrap();
    let sig_path = path.with_extension("ir.sig");
    let sig_bytes = sig_path.is_file().then(|| std::fs::read(sig_path).unwrap());
    fln::imported_ir::decode_ir_artifact_with_sig(&ir_bytes, sig_bytes.as_deref(), 16 << 20)
        .unwrap()
}

fn artifacts(artifact: &SourceModuleArtifact) -> (Vec<u8>, Vec<u8>, Vec<u8>) {
    let companions = artifact.companions.as_ref().unwrap();
    (
        artifact.bytes.clone(),
        companions.server.clone(),
        companions.private.clone(),
    )
}

fn assert_wrappers(module: &IrModule) {
    use fln_olean::ir::IrType;

    assert!(!module.decls.iter().any(|d| d.name() == &name("Lib.expand")));
    assert!(module.decls.iter().any(|d| d.name() == &name("Lib.strict")));
    for (owner, expected) in [
        ("Lib.predicateMap", IrType::Erased),
        ("Lib.propWrapper", IrType::Erased),
        ("Lib.valueWrapper", IrType::UInt8),
    ] {
        let entry = module.decls.iter().find(|decl| decl.name() == &name(owner));
        assert!(
            matches!(entry, Some(IrDecl::Function { params, result, body, sorry_dep: None, .. })
                if params.is_empty() && result == &expected
                    && (expected != IrType::Erased || (body.stmts.is_empty()
                        && *body.terminal == IrTerminal::Ret(IrArg::Erased)))),
            "{owner} requires a nullary {expected:?} entry, got {entry:?}"
        );
    }
}

#[test]
fn instantiated_carriers_retain_erased_entries_and_live_scalars() {
    let mut built = produce(WRAPPERS);
    let artifact = &mut built.artifacts[0];
    let constants = |bytes: &[u8]| {
        fln::decode_olean_artifact(bytes, fln::OleanDecodeLimits::new(bytes.len()))
            .unwrap()
            .constants
    };
    let before = constants(&artifact.bytes);
    assert!(before.iter().any(|decl| decl.name() == &name("Lib.expand")));
    let encoded = artifact
        .compile_ir(SourceModuleIrLimits::new(execution_limits()))
        .unwrap()
        .into_complete()
        .unwrap();
    let module = decode_ir(&encoded.bytes);
    assert_wrappers(&module);
    assert_eq!(constants(&artifact.bytes), before);
    assert_live_scalar(module, "Lib.valueWrapper");
}

#[test]
fn repeated_capture_cannot_consume_one_runtime_owner_twice() {
    let mut built = produce(&format!(
        "{WRAPPERS}public def Lib.twice {{A : Type}} (f : Lib.Map A A) : Lib.Map A A :=\n  \
         Lib.Map.mk (fun x => @Lib.Map.apply A A f (@Lib.Map.apply A A f x))\n"
    ));
    let artifact = &mut built.artifacts[0];
    let before = artifacts(artifact);
    let error = artifact
        .compile_ir(SourceModuleIrLimits::new(execution_limits()))
        .unwrap_err();
    assert_eq!(error.disposition().0, "unsupported");
    assert!(error.to_string().contains("Lib.twice"), "{error}");
    assert_eq!(artifacts(artifact), before);
}

fn assert_schedule(module: &IrModule) {
    let names: BTreeSet<_> = module.decls.iter().map(IrDecl::name).collect();
    for omitted in IRRELEVANT {
        assert!(
            !names.contains(&name(omitted)),
            "irrelevant entry {omitted}"
        );
    }
    for executable in RELEVANT {
        assert!(
            names.contains(&name(executable)),
            "missing entry {executable}"
        );
    }
}

const MATCHERS: &str = r#"@[expose] public def flip (b : Bool) : Bool := match b with
  | .false => .true
  | .true => .false
private def choose (b : Bool) : Bool := match b with
  | .false => .true
  | _ => .false
public def Ordinary.match_1 (b : Bool) : Bool := b
"#;

fn assert_matcher_schedule(ir: &IrModule) {
    let names: BTreeSet<_> = ir.decls.iter().map(IrDecl::name).collect();
    let choose = Name::num(name("_private.Main"), 0).append_core(&name("choose"));
    assert!(names.contains(&name("flip")));
    assert!(names.contains(&choose));
    assert!(names.contains(&name("Ordinary.match_1")));
    assert!(!names.contains(&name("flip.match_1")));
    assert!(!names.contains(&Name::str(choose, "match_1")));
}

#[test]
fn checked_matchers_stay_logical_while_owners_and_ordinary_names_compile() {
    let mut built = produce(&format!(
        "public axiom lcAny : Type\n\
         public axiom lcErased : Type\n\
         public inductive PUnit where | unit\n\
         public inductive Unit where | unit\n\
         public inductive Bool where | false | true\n{MATCHERS}"
    ));
    // The wildcard prevents exporting a disjoint-constructor certificate.
    // Its private matcher still has to disappear from the executable facet.
    let hidden = Name::num(name("_private.Main"), 0).append_core(&name("choose.match_1"));
    assert!(built.checked.checked.engine.environment().contains(&hidden));
    let artifact = &mut built.artifacts[0];
    let encoded = artifact
        .compile_ir(SourceModuleIrLimits::new(execution_limits()))
        .unwrap()
        .into_complete()
        .unwrap();
    assert_matcher_schedule(&decode_ir(&encoded.bytes));
    let matcher = name("flip.match_1");
    let logical = fln::decode_olean_artifact(
        &artifact.bytes,
        fln::OleanDecodeLimits::new(artifact.bytes.len()),
    )
    .unwrap();
    assert!(logical.constants.iter().any(|c| c.name() == &matcher));
}

#[test]
fn irrelevant_definitions_preserve_logical_artifacts_and_live_executable_entries() {
    let mut built = produce(LIVE);
    let artifact = &mut built.artifacts[0];
    let before = fln::decode_olean_artifact(
        &artifact.bytes,
        fln::OleanDecodeLimits::new(artifact.bytes.len()),
    )
    .unwrap()
    .constants;
    let encoded = artifact
        .compile_ir(SourceModuleIrLimits::new(execution_limits()))
        .unwrap()
        .into_complete()
        .unwrap();
    let module = decode_ir(&encoded.bytes);
    assert_schedule(&module);
    let after = fln::decode_olean_artifact(
        &artifact.bytes,
        fln::OleanDecodeLimits::new(artifact.bytes.len()),
    )
    .unwrap()
    .constants;
    assert_eq!(
        before, after,
        "code generation preserves every logical declaration"
    );
    for retained in IRRELEVANT {
        assert!(
            after
                .iter()
                .any(|constant| constant.name() == &name(retained))
        );
    }
    let companions = artifact.companions.as_ref().unwrap();
    let fresh = Engine::builder()
        .build_empty()
        .import_olean_modules_for_source(
            &[OleanModuleInput {
                name: &artifact.name,
                artifact: &artifact.bytes,
                server_artifact: Some(&companions.server),
                private_artifact: Some(&companions.private),
            }],
            std::slice::from_ref(&artifact.name),
            &KVMap::new(),
            SourceOleanImportLimits::new(OleanCheckLimits::new(
                16 << 20,
                limits().source.admission.kernel,
            )),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    fresh
        .engine
        .check_source_files(
            &[concat!(
                "def retainedProof : Lib.Predicate Lib.Value := Lib.proofAlias\n",
                "def retainedProofFunction (P : Prop) (h : P) : P := Lib.proofFunction P h\n",
                "def retainedAlias : Lib.Alias := Lib.live\n",
                "def retainedFamily : Lib.identityType Lib.Value := Lib.Value.left\n",
                "def retainedOpaqueProof : Lib.Proof := Lib.opaqueProof\n",
                "def retainedOpaqueType : Type := Lib.opaqueType\n",
            )
            .as_bytes()],
            &KVMap::new(),
            limits().source,
        )
        .unwrap()
        .into_complete()
        .unwrap();

    assert_live_scalar(module, "Lib.live");

    // Classification is work, even when a declaration produces no code. A
    // resource stop cannot replace any of the already published companions.
    let published = artifacts(artifact);
    let mut exhausted = SourceModuleIrLimits::new(execution_limits());
    exhausted.compiler.max_work = 0;
    let error = artifact.compile_ir(exhausted).unwrap_err();
    assert_eq!(error.disposition().0, "resource");
    assert_eq!(artifacts(artifact), published);
}

fn assert_live_scalar(module: IrModule, entry: &str) {
    let partition_path = std::env::var_os("FLN_BUILTIN_PARTITION")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| {
            fln_core::checked_workspace_root!().join("contracts/builtin_partition.tsv")
        });
    let partition = fln::imported_ir::VerifiedPartition::from_pinned_tsv(
        &std::fs::read_to_string(partition_path).unwrap(),
    )
    .unwrap();
    let users = module
        .decls
        .iter()
        .map(|decl| decl.name().clone())
        .collect();
    let executable = fln::imported_ir::compile(
        &[module],
        &name(entry),
        &[],
        &partition,
        &users,
        Default::default(),
    )
    .unwrap();
    let exit = executable
        .execute(execution_limits().vm, None)
        .outcome
        .into_complete()
        .unwrap();
    assert_eq!(
        fln::closed_vm_value(&exit).unwrap(),
        Some(fln::ClosedVmValue::Scalar(1))
    );
}

#[test]
fn irrelevant_headers_do_not_hide_unsupported_runtime_definitions() {
    for (source, reason) in [
        (
            "public def Lib.unsupported (_f : Lib.Value -> Lib.Value) (x : Lib.Value) : Lib.Value := x\n",
            "unused higher-order source parameter",
        ),
        // Transparent aliases do not expose an opaque type's representation.
        (
            "public axiom lcAny : Type\npublic axiom lcErased : Type\n\
             public def Lib.unsupported (x : Lib.opaqueType) : Lib.opaqueType := x\n",
            "source export carrier",
        ),
        // The result type has an erased representation, but an arbitrary
        // producer cannot be replaced by the return of a constructor.
        (
            "public axiom lcAny : Type\npublic axiom lcErased : Type\n\
             public structure Wrapper (A : Type) where\n  field : A\n\
             public opaque make : Wrapper Prop := Wrapper.mk Lib.Proof\n\
             public def Lib.unsupported : Wrapper Prop := make\n",
            "source export carrier",
        ),
    ] {
        let mut built = produce(source);
        let artifact = &mut built.artifacts[0];
        let before = artifacts(artifact);
        let error = artifact
            .compile_ir(SourceModuleIrLimits::new(execution_limits()))
            .unwrap_err();
        assert_eq!(error.disposition().0, "unsupported");
        assert!(error.to_string().contains(reason), "{error}");
        assert_eq!(artifacts(artifact), before);
    }
}

fn write_native(directory: &Path, artifact: &SourceModuleArtifact, ir: &[u8]) {
    std::fs::create_dir_all(directory).unwrap();
    std::fs::write(directory.join("Main.olean"), &artifact.bytes).unwrap();
    let companions = artifact.companions.as_ref().unwrap();
    std::fs::write(directory.join("Main.olean.server"), &companions.server).unwrap();
    std::fs::write(directory.join("Main.olean.private"), &companions.private).unwrap();
    let ir_sig = fln::source_check::modules::empty_ir_sig_bytes(&artifact.name, 1 << 20).unwrap();
    std::fs::write(directory.join("Main.ir.sig"), ir_sig).unwrap();
    std::fs::write(directory.join("Main.ir"), ir).unwrap();
}

#[test]
fn the_pin_consumes_logical_declarations_and_executes_the_remaining_native_entries() {
    let Some(lean) =
        std::env::var_os("FLN_REFERENCE_LEAN").or_else(|| std::env::var_os("FLN_REFERENCE_BIN"))
    else {
        assert_ne!(std::env::var("FLN_REQUIRE_REFERENCE").as_deref(), Ok("1"));
        eprintln!("SKIP: irrelevant-header artifact consumer requires the exact pin");
        return;
    };
    let identity = Command::new(&lean).arg("--githash").output().unwrap();
    assert!(identity.status.success(), "{identity:?}");
    assert_eq!(
        String::from_utf8(identity.stdout).unwrap().trim(),
        fln::OLEAN_PIN_COMMIT
    );
    // Reserve a fresh root atomically. A reused PID must never let old
    // companions satisfy the consumer or overwrite another invocation.
    let directory = fln_core::scratch::ScratchRoot::suite("irrelevant-artifacts").unwrap();
    // Use the pin's real Prelude for its match elaborator and the same
    // public, private and lookalike declarations as the native test.
    let matchers = directory.join("matchers");
    std::fs::create_dir(&matchers).unwrap();
    std::fs::write(
        matchers.join("Main.lean"),
        format!("module\nprelude\npublic import Init.Prelude\n{MATCHERS}"),
    )
    .unwrap();
    let output = Command::new(&lean)
        .current_dir(&matchers)
        .args(["-o", "Main.olean", "Main.lean"])
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_matcher_schedule(&decode_ir_file(&matchers.join("Main.ir")));
    let reference = directory.join("reference");
    std::fs::create_dir_all(&reference).unwrap();
    std::fs::write(reference.join("Main.lean"), format!("{LOGICAL}{LIVE}")).unwrap();
    let output = Command::new(&lean)
        .current_dir(&reference)
        .args(["-o", "Main.olean", "Main.lean"])
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    assert_schedule(&decode_ir_file(&reference.join("Main.ir")));

    // This prelude-free module defines compiler markers. Keep it separate
    // from the consumer below, which imports the real Init marker names.
    let oracle_dir = directory.join("oracle-wrappers");
    let native_dir = directory.join("native-wrappers");
    std::fs::create_dir_all(&oracle_dir).unwrap();
    std::fs::write(oracle_dir.join("Main.lean"), format!("{LOGICAL}{WRAPPERS}")).unwrap();
    let output = Command::new(&lean)
        .current_dir(&oracle_dir)
        .args(["-o", "Main.olean", "Main.lean"])
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let wrappers = decode_ir_file(&oracle_dir.join("Main.ir"));
    assert_wrappers(&wrappers);
    let mut generated = produce(WRAPPERS);
    let owner = &mut generated.artifacts[0];
    let ir = owner
        .compile_ir(SourceModuleIrLimits::new(execution_limits()))
        .unwrap()
        .into_complete()
        .unwrap();
    write_native(&native_dir, owner, &ir.bytes);
    let signatures = |module: &IrModule| {
        let mut entries = Vec::new();
        for decl in &module.decls {
            assert!(matches!(decl, IrDecl::Function { .. }), "{decl:?}");
            if let IrDecl::Function {
                name,
                params,
                result,
                ..
            } = decl
            {
                let key = name.to_display_string();
                if key.starts_with("Lib.valueWrapper._fln_") || key.starts_with("Lib.strict._fln_")
                {
                    continue;
                }
                entries.push((name.clone(), params.clone(), result.clone()));
            }
        }
        entries.sort_by(|a, b| a.0.quick_cmp(&b.0));
        entries
    };
    assert_eq!(signatures(&decode_ir(&ir.bytes)), signatures(&wrappers));
    assert_live_scalar(wrappers, "Lib.valueWrapper");
    for path in [&oracle_dir, &native_dir] {
        std::fs::write(path.join("Consumer.lean"), CALL_WRAPPERS).unwrap();
        let output = Command::new(&lean)
            .current_dir(path)
            .env("LEAN_PATH", path)
            .args(["-j", "1", "--run", "Consumer.lean"])
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        assert_eq!(
            String::from_utf8(output.stdout).unwrap(),
            "(42, 41, 8, 9, 11, 12, 40, 42)\n"
        );
    }

    let mut built = produce(LIVE);
    let artifact = &mut built.artifacts[0];
    let encoded = artifact
        .compile_ir(SourceModuleIrLimits::new(execution_limits()))
        .unwrap()
        .into_complete()
        .unwrap();
    let native = directory.join("native");
    write_native(&native, artifact, &encoded.bytes);
    let consumer = concat!(
        "import Lean\nimport Main\n",
        "example : Lib.Proof := Lib.proof\n",
        "example (P : Prop) (h : P) : P := Lib.proofFunction P h\n",
        "example : Lib.Predicate Lib.Value := Lib.proofAlias\n",
        "def retainedAlias : Lib.Alias := Lib.Value.right\n",
        "def retainedFamily : Lib.identityType Lib.Value := Lib.Value.left\n",
        "example : Lib.Proof := Lib.opaqueProof\n",
        "def retainedOpaqueType : Type := Lib.opaqueType\n",
        // The prelude-free producer has no PUnit, so neither frontend creates
        // casesOn. Observe its scalar enum representation in this unsafe
        // reference-only runtime probe; logical uses are checked above.
        "private unsafe def observe (value : Lib.Value) : Nat := unsafeCast value\n",
        "private unsafe def fetch (A : Type) (env : Lean.Environment) (n : Lean.Name) : IO A :=\n",
        "  match env.evalConst A {} n (checkMeta := false) with\n",
        "  | .error message => throw (IO.userError message)\n",
        "  | .ok value => pure value\n",
        "unsafe def main : IO Unit := do\n",
        "  Lean.enableInitializersExecution\n",
        "  let env ← Lean.importModules #[{ module := `Main, isMeta := true }] {} (loadExts := true)\n",
        "  let value ← fetch Lib.Value env `Lib.live\n",
        "  let opaqueValue ← fetch Lib.Value env `Lib.liveOpaque\n",
        "  let keep ← fetch (Lib.Value -> Lib.Value) env `Lib.typeNamedButRelevant\n",
        "  IO.println (reprStr (observe value, observe opaqueValue, observe (keep value)))\n",
    );
    let run = |directory: &Path, expected: &str| {
        std::fs::write(directory.join("Consumer.lean"), consumer).unwrap();
        let output = Command::new(&lean)
            .current_dir(directory)
            .env("LEAN_PATH", directory)
            .args(["-j", "1", "--run", "Consumer.lean"])
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        assert_eq!(String::from_utf8(output.stdout).unwrap(), expected);
    };
    run(&reference, "(1, 0, 1)\n");
    run(&native, "(1, 0, 1)\n");

    // Change executable bytes alone. The consumer must observe the changed
    // live function while the proof/type declarations and logical body stay fixed.
    let mut mutant = decode_ir(&encoded.bytes);
    let IrDecl::Function { body, result, .. } = mutant
        .decls
        .iter_mut()
        .find(|decl| decl.name() == &name("Lib.live"))
        .unwrap()
    else {
        panic!("live function");
    };
    *body = IrBody {
        stmts: vec![IrStmt::VDecl {
            x: 1,
            ty: result.clone(),
            expr: IrExpr::Lit(IrLit::Num(IrNat::Small(0))),
        }],
        terminal: Box::new(IrTerminal::Ret(IrArg::Var(1))),
    };
    let header = fln_olean::region::OleanView::parse(&encoded.bytes).unwrap();
    let names: Vec<_> = mutant
        .decls
        .iter()
        .map(|decl| decl.name().clone())
        .collect();
    let changed = fln_olean::ir::write::encode_ir(
        fln_olean::ir::write::IrWriteInput {
            module: fln::OleanModuleWriteInput {
                is_module: true,
                imports: &[],
                constants: &[],
                extra_const_names: &names,
            },
            declarations: &mutant.decls,
            initializers: &[],
            additional_extensions: &[],
        },
        fln::OleanWriteHeader {
            version: fln::OLEAN_ACCEPTED_VERSIONS[0],
            flags: 1,
            lean_version: fln::OLEAN_PIN_TAG
                .strip_prefix('v')
                .unwrap_or(fln::OLEAN_PIN_TAG),
            githash: fln::OLEAN_PIN_COMMIT,
            base_addr: header.header.base_addr,
        },
        Default::default(),
    )
    .unwrap();
    std::fs::write(native.join("Main.ir"), changed.bytes).unwrap();
    run(&native, "(0, 0, 0)\n");
}
