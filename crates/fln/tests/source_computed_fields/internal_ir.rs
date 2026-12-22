//! Private boxed caches and public cached values passed between compilers.

#![forbid(unsafe_code)]

use super::*;
use fln_olean::ir::{IrArg, IrBody, IrExpr, IrLit, IrModule, IrStmt, IrTerminal};

const FLAGS: &str = r#"
inductive FlagCell where
  | empty
  | set (flag : Bool)
with
  @[computed_field, inline] state : FlagCell → Bool
    | .empty => false
    | .set b => b
  @[computed_field] score : FlagCell → Nat
    | .empty => 0
    | .set _ => 42
"#;

const SOURCE: &str = r#"module
prelude
public import CacheProvider
public def CacheInternal.fixed : Nat := (Cache.add 37 (Cache.add 5 Cache.empty)).total
public def CacheInternal.total (n : Nat) : Nat := (Cache.add n (Cache.add 5 Cache.empty)).total
public def CacheInternal.inspect (n : Nat) : Nat :=
  let value := Cache.add n (Cache.add 5 Cache.empty)
  match value with
  | .empty => 0
  | .add head tail => Nat.add head tail.total
public def CacheInternal.capture (n : Nat) : Nat :=
  let value := Cache.add n Cache.empty
  let f := fun (m : Nat) => Nat.add value.total m
  f 5
public def CacheInternal.cross (n : Nat) : Nat := (Cross.add n (Cross.add 3 Cross.empty)).first
public def CacheInternal.word (n : Nat) : Nat :=
  Nat.add n (BitVec.toNat (UInt64.toBitVec
    (PackedCache.mk true (UInt64.ofNatLT 2 (of_decide_eq_true rfl)) 7).wide))
public def CacheInternal.flag : Bool :=
  (PackedCache.mk true (UInt64.ofNatLT 2 (of_decide_eq_true rfl)) 7).flag
public def CacheInternal.keep (v : Cache) : Cache := v
public def CacheInternal.make (n : Nat) : Cache := Cache.add n (Cache.add 5 Cache.empty)
public def CacheInternal.chain (m n : Nat) : Cache := Cache.add m (Cache.add n Cache.empty)
public def CacheInternal.read (v : Cache) : Nat := v.total
public def CacheInternal.payload (v : Cache) : Nat := match v with
  | .empty => 0
  | .add n _ => n
public def CacheInternal.mark (b : Bool) : FlagCell := FlagCell.set b
public def CacheInternal.enabled (v : FlagCell) : Bool := v.state
public def CacheInternal.score (v : FlagCell) : Nat := v.score
"#;

fn execute_ir(module: &IrModule, entry: &str, arguments: &[EntryArgument]) -> fln::ClosedVmValue {
    let partition_path = std::env::var_os("FLN_BUILTIN_PARTITION")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            fln_core::checked_workspace_root!().join("contracts/builtin_partition.tsv")
        });
    let partition =
        VerifiedPartition::from_pinned_tsv(&std::fs::read_to_string(partition_path).unwrap())
            .unwrap();
    let users = module.decls.iter().map(|row| row.name().clone()).collect();
    let executable = fln::imported_ir::compile(
        std::slice::from_ref(module),
        &name(entry),
        arguments,
        &partition,
        &users,
        Default::default(),
    )
    .unwrap_or_else(|error| panic!("{entry}: {error:?}"));
    let exit = executable
        .execute(limits().vm, None)
        .outcome
        .into_complete()
        .unwrap();
    fln::closed_vm_value(&exit).unwrap().unwrap()
}

fn encode_changed(module: &IrModule, original: &[u8]) -> Vec<u8> {
    let view = fln_olean::region::OleanView::parse(original).unwrap();
    let metadata = view.module_data(Default::default()).unwrap();
    let names: Vec<_> = module.decls.iter().map(|row| row.name().clone()).collect();
    fln_olean::ir::write::encode_ir(
        fln_olean::ir::write::IrWriteInput {
            module: fln::OleanModuleWriteInput {
                is_module: metadata.is_module,
                imports: &metadata.imports,
                constants: &[],
                extra_const_names: &names,
            },
            declarations: &module.decls,
            initializers: &module.initializers,
            additional_extensions: &[],
        },
        fln::OleanWriteHeader {
            version: view.header.version,
            flags: view.header.flags,
            lean_version: &view.header.lean_version,
            githash: &view.header.githash,
            base_addr: view.header.base_addr,
        },
        Default::default(),
    )
    .unwrap()
    .bytes
}

#[test]
fn private_cached_values_export_and_execute_without_exposing_their_layouts() {
    with_fixture(|fixture| {
        let provider_source = format!(
            "module\nprelude\npublic import Init.Prelude\npublic section\n{SINGLE}{CROSS}{PACKED}{FLAGS}"
        );
        let provider = build(&fixture.imported, "CacheProvider", &provider_source);
        let imported = fresh(fixture, &provider.artifacts[0]);
        let before_root = imported.engine.logical_root(&KVMap::new());
        let mut built = build(&imported, "CacheInternals", SOURCE);
        let constants = fln::decode_olean_artifact(
            &built.artifacts[0].bytes,
            fln::OleanDecodeLimits::new(IMPORT_STACK),
        )
        .unwrap()
        .constants;
        let mut no_execution = limits();
        no_execution.vm.max_steps = 0;
        let encoded = built.artifacts[0]
            .compile_ir(SourceModuleIrLimits::new(no_execution))
            .expect("private cached constructors and getters need no public cached ABI")
            .into_complete()
            .unwrap();
        let module = fln::decode_ir_artifact(&encoded.bytes, IMPORT_STACK).unwrap();
        assert_eq!(
            fln::decode_olean_artifact(
                &built.artifacts[0].bytes,
                fln::OleanDecodeLimits::new(IMPORT_STACK),
            )
            .unwrap()
            .constants,
            constants,
        );
        assert!(
            module
                .decls
                .iter()
                .all(|row| { row.name().to_display_string().starts_with("CacheInternal.") })
        );
        assert!(
            module.decls.iter().any(|row| {
                let IrDecl::Function { body, .. } = row else {
                    return false;
                };
                body.bodies().iter().any(|body| {
                    body.stmts.iter().any(|statement| {
                        matches!(
                            statement,
                            IrStmt::VDecl {
                                expr: IrExpr::Ctor { info, .. },
                                ..
                            } if info.size >= 3
                        )
                    })
                })
            }),
            "cached fields survive in private executable constructors"
        );
        for (entry, argument, expected) in [
            ("fixed", None, 42),
            ("total", Some(37), 42),
            ("inspect", Some(37), 42),
            ("capture", Some(37), 42),
            ("cross", Some(29), 42),
            ("word", Some(40), 42),
            ("flag", None, 0),
        ] {
            let arguments: Vec<_> = argument
                .map(|n| EntryArgument::Nat(IrNat::Small(n)))
                .into_iter()
                .collect();
            assert_eq!(
                execute_ir(&module, &format!("CacheInternal.{entry}"), &arguments),
                fln::ClosedVmValue::Scalar(expected),
                "{entry}",
            );
        }

        // The single-definition API must enforce the same interface boundary
        // and compile the same checked private representations.
        let Some(ConstantInfo::Defn(definition)) = built
            .checked
            .checked
            .engine
            .environment()
            .find(&name("CacheInternal.total"))
        else {
            panic!("checked cached-value source definition");
        };
        let direct = fln::ir::compile_source_definition(
            &imported.engine,
            fln::Declaration::Defn(definition.clone()),
            &KVMap::new(),
            no_execution,
            Default::default(),
        )
        .unwrap()
        .into_complete()
        .unwrap();
        assert_eq!(
            execute_ir(
                &direct.module,
                "CacheInternal.total",
                &[EntryArgument::Nat(IrNat::Small(37))],
            ),
            fln::ClosedVmValue::Scalar(42),
        );
        let before = logical_artifacts(&built.artifacts[0]);
        let mut exhausted = SourceModuleIrLimits::new(no_execution);
        exhausted.compiler.max_work = 0;
        let failure = built.artifacts[0].compile_ir(exhausted).unwrap_err();
        assert_eq!(failure.disposition().0, "resource");
        assert_eq!(logical_artifacts(&built.artifacts[0]), before);
        assert_eq!(imported.engine.logical_root(&KVMap::new()), before_root);

        let directory = fln_core::scratch::ScratchRoot::suite("private-computed-ir").unwrap();
        let reference = directory.join("reference");
        let native = directory.join("native");
        std::fs::create_dir_all(&reference).unwrap();
        std::fs::create_dir_all(&native).unwrap();
        let compile = |directory: &Path, module: &str| {
            let result = Command::new(&fixture.compiler)
                .current_dir(directory)
                .env(
                    "LEAN_PATH",
                    std::env::join_paths([directory, &fixture.library]).unwrap(),
                )
                .args([
                    "-j1",
                    "-o",
                    &format!("{module}.olean"),
                    &format!("{module}.lean"),
                ])
                .output()
                .unwrap();
            assert!(result.status.success(), "{module}: {result:?}");
        };
        std::fs::write(reference.join("CacheProvider.lean"), &provider_source).unwrap();
        compile(&reference, "CacheProvider");
        std::fs::write(reference.join("CacheInternals.lean"), SOURCE).unwrap();
        compile(&reference, "CacheInternals");

        // The native provider above establishes preparation authority. Its
        // own standalone IR is still unsupported; use a genuinely compiled
        // Reference provider for this separate mixed-producer ABI probe.
        for suffix in ["olean", "olean.server", "olean.private", "ir.sig", "ir"] {
            let filename = format!("CacheProvider.{suffix}");
            std::fs::copy(reference.join(&filename), native.join(filename)).unwrap();
        }
        let (public, server, private) = logical_artifacts(&built.artifacts[0]);
        let signature =
            fln::source_check::modules::empty_ir_sig_bytes(&built.artifacts[0].name, 1 << 20)
                .unwrap();
        for (suffix, bytes) in [
            ("olean", public),
            ("olean.server", server),
            ("olean.private", private),
            ("ir.sig", signature),
            ("ir", encoded.bytes.clone()),
        ] {
            std::fs::write(native.join(format!("CacheInternals.{suffix}")), bytes).unwrap();
        }
        let driver = r#"import Lean.Environment
import Lean.ImportingFlag
import CacheInternals
private unsafe def fetch (A : Type) (env : Lean.Environment) (n : Lean.Name) : IO A :=
  match env.evalConst A {} n (checkMeta := false) with
  | .error message => throw (IO.userError message)
  | .ok value => pure value
unsafe def main : IO Unit := do
  Lean.enableInitializersExecution
  let env ← Lean.importModules #[{ module := `CacheInternals, isMeta := true }] {} (loadExts := true)
  let fixed ← fetch Nat env `CacheInternal.fixed
  IO.println fixed
  for (entry, input) in [(`CacheInternal.total, 37), (`CacheInternal.inspect, 37),
      (`CacheInternal.capture, 37), (`CacheInternal.cross, 29), (`CacheInternal.word, 40)] do
    let function ← fetch (Nat → Nat) env entry
    IO.println (function input)
  let flag ← fetch Bool env `CacheInternal.flag
  IO.println flag
  let keep ← fetch (Cache → Cache) env `CacheInternal.keep
  let make ← fetch (Nat → Cache) env `CacheInternal.make
  let chain ← fetch (Nat → Nat → Cache) env `CacheInternal.chain
  let read ← fetch (Cache → Nat) env `CacheInternal.read
  let payload ← fetch (Cache → Nat) env `CacheInternal.payload
  let value := keep (.add 37 (.add 5 .empty))
  IO.println (read value)
  IO.println (payload value)
  IO.println (read .empty)
  IO.println (make 18446744073709551616).total
  IO.println (chain 31 18).total
  let mark ← fetch (Bool → FlagCell) env `CacheInternal.mark
  let enabled ← fetch (FlagCell → Bool) env `CacheInternal.enabled
  let score ← fetch (FlagCell → Nat) env `CacheInternal.score
  IO.println (enabled (.set true))
  IO.println (enabled (.set false))
  IO.println (score (.set false))
  IO.println (score .empty)
  IO.println (mark true).state
  IO.println (mark false).score
"#;
        let run = |directory: &Path, expected: &str| {
            std::fs::write(directory.join("Driver.lean"), driver).unwrap();
            let result = Command::new(&fixture.compiler)
                .current_dir(directory)
                .env(
                    "LEAN_PATH",
                    std::env::join_paths([directory, &fixture.library]).unwrap(),
                )
                .args(["-j1", "--run", "Driver.lean"])
                .output()
                .unwrap();
            assert!(result.status.success(), "{result:?}");
            assert!(result.stderr.is_empty(), "{result:?}");
            assert_eq!(String::from_utf8(result.stdout).unwrap(), expected);
        };
        let shared = "42\n37\n0\n18446744073709551621\n49\ntrue\nfalse\n42\n0\ntrue\n42\n";
        let expected = format!("42\n42\n42\n42\n42\n42\nfalse\n{shared}");
        run(&reference, &expected);
        run(&native, &expected);

        // Only native executable bytes change. The pinned loader must observe
        // this result even though the logical body and provider are unchanged.
        let mut mutant = module;
        let IrDecl::Function { params, body, .. } = mutant
            .decls
            .iter_mut()
            .find(|row| row.name() == &name("CacheInternal.fixed"))
            .unwrap()
        else {
            panic!("compiled cached-value entry");
        };
        assert!(params.is_empty());
        *body = IrBody {
            stmts: vec![IrStmt::VDecl {
                x: 1,
                ty: IrType::TObject,
                expr: IrExpr::Lit(IrLit::Num(IrNat::Small(99))),
            }],
            terminal: Box::new(IrTerminal::Ret(IrArg::Var(1))),
        };
        std::fs::write(
            native.join("CacheInternals.ir"),
            encode_changed(&mutant, &encoded.bytes),
        )
        .unwrap();
        run(&native, &format!("99\n42\n42\n42\n42\n42\nfalse\n{shared}"));
    });
}
