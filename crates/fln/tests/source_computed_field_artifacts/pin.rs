//! The actual Reference produces the same representation and consumes our
//! metadata and visibility projection. No Reference IR supplies native code.

#![forbid(unsafe_code)]

use super::*;
use fln::source_check::modules::imported::SourceOleanImport;
use std::path::{Path, PathBuf};
use std::process::Command;

const PIN_STACK: usize = 128 << 20;
const BYTES: usize = 128 << 20;
const MODULE: &str = "NativeComputedFields";
const SOURCE: &str = r#"module
prelude
public import Init.Prelude
public section
inductive NativeCache where
  | off
  | on (value : Bool)
with
  @[computed_field, inline] value : NativeCache → Bool
    | .off => Bool.false
    | .on value => value
  @[computed_field, inline] score : NativeCache → Nat
    | .off => 0
    | .on _ => 42
"#;

fn reference() -> Option<(PathBuf, PathBuf)> {
    let compiler = std::env::var_os("FLN_REFERENCE_LEAN")
        .map(PathBuf::from)
        .or_else(|| {
            let library = PathBuf::from(std::env::var_os("FLN_REFERENCE_LIB")?);
            Some(library.parent()?.parent()?.join("bin/lean"))
        })
        .filter(|path| path.is_file());
    let Some(compiler) = compiler else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "the pinned Reference is required"
        );
        eprintln!("SKIP: computed-field artifact oracle requires the pinned Reference");
        return None;
    };
    let library = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            compiler
                .parent()
                .unwrap()
                .parent()
                .unwrap()
                .join("lib/lean")
        });
    let identity = Command::new(&compiler).arg("--githash").output().unwrap();
    assert!(identity.status.success());
    assert_eq!(
        String::from_utf8(identity.stdout).unwrap().trim(),
        OLEAN_PIN_COMMIT
    );
    Some((compiler, library))
}

fn metadata(bytes: &[u8]) -> fln_olean::source_extensions::SourceExtensions {
    let blocks = fln_olean::region::OleanView::parse(bytes)
        .unwrap()
        .extension_payloads(OleanWalkBudget::default(), BYTES)
        .unwrap();
    fln_olean::source_extensions::decode(&blocks, Default::default()).unwrap()
}

fn imported_prelude(library: &Path) -> SourceOleanImport {
    let prelude = name("Init.Prelude");
    let read = |file: &str| std::fs::read(library.join(file)).unwrap();
    let public = read("Init/Prelude.olean");
    let server = read("Init/Prelude.olean.server");
    let private = read("Init/Prelude.olean.private");
    Engine::builder()
        .build_empty()
        .import_olean_modules_for_source(
            &[OleanModuleInput {
                name: &prelude,
                artifact: &public,
                server_artifact: Some(&server),
                private_artifact: Some(&private),
            }],
            std::slice::from_ref(&prelude),
            &KVMap::new(),
            SourceOleanImportLimits::new(OleanCheckLimits::new(
                BYTES,
                Budget::for_stack_bytes(PIN_STACK),
            )),
        )
        .unwrap()
        .into_complete()
        .unwrap()
}

fn replacement_headers(bytes: &[u8]) -> Vec<fln_olean::ir::IrDecl> {
    let blocks = fln_olean::region::OleanView::parse(bytes)
        .unwrap()
        .extension_payloads(OleanWalkBudget::default(), BYTES)
        .unwrap();
    let mut headers = fln_olean::ir::decode_ir(&blocks, Default::default())
        .unwrap()
        .decls;
    headers.retain(|row| row.name().to_display_string().contains("._override"));
    headers.sort_by(|a, b| a.name().quick_cmp(b.name()));
    headers
}

#[test]
fn occupied_boxed_name_withholds_just_the_colliding_replacement_pair() {
    on_stack(|| {
        let source = format!("module\nprelude\npublic section\n{PRIMITIVES}{CAST}{FLAG}");
        let headers = |text: &str| replacement_headers(&build(text).artifacts[0].bytes);
        let mut expected = headers(&source);
        let getter = name("Flag.value._override");
        let boxed = Name::str(getter.clone(), "_boxed");
        assert!(expected.iter().any(|d| d.name() == &getter));
        assert!(expected.iter().any(|d| d.name() == &boxed));
        expected.retain(|d| d.name() != &getter && d.name() != &boxed);
        assert!(!expected.is_empty());
        let occupied = format!("{source}axiom Flag.value._override._boxed : Bool\n");
        assert_eq!(headers(&occupied), expected);
    });
}

fn run_reference(compiler: &Path, library: &Path, directory: &Path, file: &str, args: &[&str]) {
    let output = Command::new(compiler)
        .current_dir(directory)
        .env(
            "LEAN_PATH",
            std::env::join_paths([directory, library]).unwrap(),
        )
        .arg("-j1")
        .args(args)
        .arg(file)
        .output()
        .unwrap();
    assert!(output.status.success(), "{file}\n{output:?}");
    assert!(
        output.stdout.is_empty() && output.stderr.is_empty(),
        "{file}\n{output:?}"
    );
}

/// The type of `data` is a definition for a word, as `Lean.Level.Data` is.
const PACKET: &str = r#"def Packet.Data := UInt64
inductive Packet where
  | leaf (word : UInt64)
  | node (left right : Packet)
  | tag (flag : Bool) (rest : Packet)
with
  @[computed_field] data : Packet → Packet.Data
    | .leaf word => word
    | .node left right => mixHash left.data right.data
    | .tag _ rest => rest.data
  @[computed_field, inline] depth : Packet → Nat
    | .leaf _ => 0
    | .node left _ => Nat.succ left.depth
    | .tag _ rest => rest.depth
"#;

#[test]
fn every_generated_declaration_is_the_pins() {
    let Some((compiler, library)) = reference() else {
        return;
    };
    std::thread::Builder::new()
        .stack_size(PIN_STACK)
        .spawn(move || {
            let workspace = fln_core::scratch::ScratchRoot::suite("computed-fields-pin").unwrap();
            std::fs::write(
                workspace.join("Packet.lean"),
                format!("prelude\nimport Init.Prelude\n{PACKET}"),
            )
            .unwrap();
            run_reference(
                &compiler,
                &library,
                workspace.path(),
                "Packet.lean",
                &["-o", "Packet.olean"],
            );
            let bytes = std::fs::read(workspace.join("Packet.olean")).unwrap();
            let pinned = decode_olean_artifact(&bytes, OleanDecodeLimits::new(BYTES)).unwrap();
            let engine = checked(&imported_prelude(&library).engine, PACKET);
            // Binder names and the declared `Packet.Data` included: an imported family is
            // recognised by making these declarations again.
            let mut compared = 0;
            for expected in &pinned.constants {
                let label = expected.name().to_display_string();
                // `ctorIdx` has an `_impl` of its own, which every such type has.
                if (label.contains("._impl") || label.contains("._override"))
                    && !label.starts_with("Packet.ctorIdx")
                {
                    assert_eq!(
                        engine.environment().find(expected.name()),
                        Some(expected),
                        "{label}"
                    );
                    compared += 1;
                }
            }
            // The family with three constructors, `rec` and `casesOn`; then the replacements
            // of the constructors, of `casesOn` and of both fields.
            assert_eq!(compared, 6 + 6);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn actual_pin_reads_native_computed_field_tags_and_matches_cache_declarations() {
    let Some((compiler, library)) = reference() else {
        return;
    };
    std::thread::Builder::new()
        .stack_size(PIN_STACK)
        .spawn(move || {
            let workspace = fln_core::scratch::ScratchRoot::suite("computed-fields-pin").unwrap();
            let pinned = workspace.join("pin");
            let native = workspace.join("native");
            std::fs::create_dir_all(&pinned).unwrap();
            std::fs::create_dir_all(&native).unwrap();
            std::fs::write(pinned.join(format!("{MODULE}.lean")), SOURCE).unwrap();
            run_reference(
                &compiler,
                &library,
                &pinned,
                &format!("{MODULE}.lean"),
                &["-o", &format!("{MODULE}.olean")],
            );

            // The native producer checks the actual Prelude and every new logical
            // declaration; neither the seed nor an assumed family substitutes for it.
            let admission = EngineAdmissionLimits::new(Budget::for_stack_bytes(PIN_STACK));
            let base = imported_prelude(&library);
            let initial = base.engine.logical_root(&KVMap::new());
            assert_recursive_computed_field_bundle(&base.engine);
            assert_mutual_computed_field_order(&base.engine);
            assert_eq!(base.engine.logical_root(&KVMap::new()), initial);
            let module = name(MODULE);
            let built = base
                .compile_source_modules(
                    &[SourceModuleInput {
                        name: &module,
                        source: SOURCE.as_bytes(),
                    }],
                    &module,
                    &KVMap::new(),
                    SourceModuleCheckLimits::new(SourceCheckLimits::new(admission)),
                    OleanWriteBudget::default(),
                )
                .unwrap()
                .into_complete()
                .unwrap();
            assert_eq!(base.engine.logical_root(&KVMap::new()), initial);
            let artifact = &built.artifacts[0];
            let pin_bytes = std::fs::read(pinned.join(format!("{MODULE}.olean"))).unwrap();
            let expected = replacement_headers(&pin_bytes);
            // Two constructor, one eliminator and two getter interfaces,
            // plus owned boxed entry points for all except the empty case.
            assert_eq!(expected.len(), 9);
            assert_eq!(replacement_headers(&artifact.bytes), expected);
            let ours = metadata(&artifact.bytes);
            let theirs = metadata(&pin_bytes);
            assert_eq!(ours.computed_fields, theirs.computed_fields);
            let edges = |rows: &[fln_olean::source_extensions::ImplementedByEntry]| {
                rows.iter()
                    .map(|row| (row.declaration.clone(), row.implementation.clone()))
                    .collect::<BTreeSet<_>>()
            };
            assert_eq!(edges(&ours.implemented_by), edges(&theirs.implemented_by));
            let inline = |rows: &[fln_olean::source_extensions::InlineEntry]| {
                rows.iter()
                    .map(|row| (row.declaration.clone(), row.kind))
                    .collect::<std::collections::BTreeMap<_, _>>()
            };
            assert_eq!(inline(&ours.inline), inline(&theirs.inline));
            assert!(
                ours.aux_recursors
                    .contains(&name("NativeCache._impl.casesOn"))
            );
            let eliminator = name("NativeCache._impl.casesOn");
            assert_eq!(
                ours.reducibility
                    .iter()
                    .find(|row| row.declaration == eliminator)
                    .unwrap(),
                theirs
                    .reducibility
                    .iter()
                    .find(|row| row.declaration == eliminator)
                    .unwrap(),
            );
            let ours =
                decode_olean_artifact(&artifact.bytes, OleanDecodeLimits::new(BYTES)).unwrap();
            let theirs = decode_olean_artifact(&pin_bytes, OleanDecodeLimits::new(BYTES)).unwrap();
            for constant in [
                "NativeCache._impl",
                "NativeCache.off._impl",
                "NativeCache.on._impl",
                "NativeCache._impl.rec",
                "NativeCache._impl.casesOn",
            ] {
                let key = name(constant);
                let native_info = ours
                    .constants
                    .iter()
                    .find(|value| value.name() == &key)
                    .unwrap();
                let pinned_info = theirs
                    .constants
                    .iter()
                    .find(|value| value.name() == &key)
                    .unwrap();
                assert_eq!(native_info, pinned_info, "cache declaration {constant}");
            }
            let companions = artifact.companions.as_ref().unwrap();
            std::fs::write(native.join(format!("{MODULE}.olean")), &artifact.bytes).unwrap();
            std::fs::write(
                native.join(format!("{MODULE}.olean.server")),
                &companions.server,
            )
            .unwrap();
            std::fs::write(
                native.join(format!("{MODULE}.olean.private")),
                &companions.private,
            )
            .unwrap();
            assert!(!native.join(format!("{MODULE}.ir")).exists());
            // A fresh compiler must be able to compile calls through the
            // logical import even though the provider has no executable IR.
            for directory in [&pinned, &native] {
                std::fs::write(
                    directory.join("Use.lean"),
                    "module\nprelude\npublic import NativeComputedFields\npublic section\n\
                     def make (b : Bool) : NativeCache := NativeCache.on b\n\
                     def read (c : NativeCache) : Nat := NativeCache.score c\n\
                     def enabled (c : NativeCache) : Bool := NativeCache.value c\n\
                     def empty : NativeCache := NativeCache.off\n",
                )
                .unwrap();
                run_reference(&compiler, &library, directory, "Use.lean", &["-o", "Use.olean"]);
            }
            let expected_ir = std::fs::read(pinned.join("Use.ir")).unwrap();
            assert!(!expected_ir.is_empty());
            assert_eq!(std::fs::read(native.join("Use.ir")).unwrap(), expected_ir);
            std::fs::write(
                native.join("Consumer.lean"),
                r#"module
import Lean
public meta import Lean.Elab.ComputedFields
public import NativeComputedFields
open Lean in
run_meta do
  let env ← getEnv
  unless Lean.TagAttribute.hasTag Lean.Elab.ComputedFields.computedFieldAttr env `NativeCache.value do
    throwError "missing computed-field tag"
  unless Lean.TagAttribute.hasTag Lean.Elab.ComputedFields.computedFieldAttr env `NativeCache.score do
    throwError "missing second computed-field tag"
  unless Lean.isAuxRecursor env `NativeCache._impl.casesOn do
    throwError "missing cached eliminator tag"
  for (source, target) in #[
      (`NativeCache.off, `NativeCache.off._override),
      (`NativeCache.on, `NativeCache.on._override),
      (`NativeCache.casesOn, `NativeCache.casesOn._override),
      (`NativeCache.value, `NativeCache.value._override),
      (`NativeCache.score, `NativeCache.score._override)] do
    unless Lean.Compiler.getImplementedBy? env source == some target do
      throwError "missing computed-field implementation: {source}"
  let some logical := env.find? `NativeCache.value | throwError "missing logical field"
  if logical.hasValue then
    throwError "the logical field body was exposed"
  for helper in [`NativeCache._impl.casesOn, `NativeCache.off._override,
      `NativeCache.on._override, `NativeCache.casesOn._override,
      `NativeCache.value._override, `NativeCache.score._override] do
    unless ((env.setExporting true).find? helper).any ConstantInfo.hasValue do
      throwError "generated helper body was hidden: {helper}"
"#,
            )
            .unwrap();
            run_reference(&compiler, &library, &native, "Consumer.lean", &[]);
        })
        .unwrap()
        .join()
        .unwrap();
}
