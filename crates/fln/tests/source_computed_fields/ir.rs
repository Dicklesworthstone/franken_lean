//! Checked cached values may cross a direct source interface. The physical
//! implementation family and unsupported cache layouts must stay private.

#![forbid(unsafe_code)]

use super::*;
use fln::imported_ir::{EntryArgument, VerifiedPartition};
use fln::ir::{CompileError, DefinitionCompileError};
use fln::source_check::modules::SourceModuleBuild;
use fln_olean::ir::{IrDecl, IrNat, IrType};
use std::collections::BTreeSet;

#[path = "internal_ir.rs"]
mod internal;

const INHERITED_BOUNDARY: &str =
    "computed-field source representation requires cached constructor and replacement ABI lowering";

const WIDE: &str = r#"
inductive WideCache where
  | empty
  | add (n : Nat) (tail : WideCache)
with
  @[computed_field] occupied : WideCache → Bool
    | .empty => false
    | .add _ _ => true
  @[computed_field] wide : WideCache → UInt64
    | .empty => UInt64.ofNatLT 18446744073709551615 (of_decide_eq_true rfl)
    | .add _ tail => mixHash tail.wide tail.wide
"#;

pub(super) fn logical_artifacts(artifact: &SourceModuleArtifact) -> (Vec<u8>, Vec<u8>, Vec<u8>) {
    let parts = artifact.companions.as_ref().unwrap();
    (
        artifact.bytes.clone(),
        parts.server.clone(),
        parts.private.clone(),
    )
}

fn assert_compile_boundary(artifact: &mut SourceModuleArtifact, declaration: &str, reason: &str) {
    let before = logical_artifacts(artifact);
    let error = artifact
        .compile_ir(SourceModuleIrLimits::new(limits()))
        .expect_err("unsupported representations cannot publish executable companions");
    let SourceModuleIrError::Compile {
        module,
        declaration: failed,
        error: inner,
    } = &error
    else {
        panic!("unexpected source IR refusal: {error:?}");
    };
    assert_eq!(module, &artifact.name, "{error:?}");
    assert_eq!(failed, &name(declaration), "{error:?}");
    assert!(
        matches!(inner.as_ref(), DefinitionCompileError::Ir(CompileError::Unsupported { what }) if *what == reason),
        "unexpected source IR boundary: {error:?}"
    );
    assert_eq!(logical_artifacts(artifact), before);
}

pub(super) fn assert_cached_entry(artifact: &mut SourceModuleArtifact, declaration: &str) {
    let mut budget = limits();
    budget.vm.max_steps = 0;
    let encoded = artifact
        .compile_ir(SourceModuleIrLimits::new(budget))
        .expect("the direct cached argument must compile without running its body")
        .into_complete()
        .unwrap();
    let module = fln::decode_ir_artifact(&encoded.bytes, IMPORT_STACK).unwrap();
    assert!(module.decls.iter().any(|row| {
        matches!(row, IrDecl::Function { name: entry, params, result: IrType::TObject, .. }
            if entry == &name(declaration) && params.len() == 1 && params[0].ty == IrType::TObject)
    }));
}

fn build(imported: &SourceOleanImport, module: &str, source: &str) -> SourceModuleBuild {
    let module = name(module);
    imported
        .compile_source_modules(
            &[SourceModuleInput {
                name: &module,
                source: source.as_bytes(),
            }],
            &module,
            &KVMap::new(),
            SourceModuleCheckLimits::new(check_limits()),
            OleanWriteBudget::default(),
        )
        .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
        .into_complete()
        .unwrap()
}

fn fresh(fixture: &Fixture, artifact: &SourceModuleArtifact) -> SourceOleanImport {
    let prelude = name("Init.Prelude");
    let parts = artifact.companions.as_ref().unwrap();
    Engine::builder()
        .build_empty()
        .import_olean_modules_for_source(
            &[
                OleanModuleInput {
                    name: &prelude,
                    artifact: &fixture.prelude[0],
                    server_artifact: Some(&fixture.prelude[1]),
                    private_artifact: Some(&fixture.prelude[2]),
                },
                OleanModuleInput {
                    name: &artifact.name,
                    artifact: &artifact.bytes,
                    server_artifact: Some(&parts.server),
                    private_artifact: Some(&parts.private),
                },
            ],
            std::slice::from_ref(&artifact.name),
            &KVMap::new(),
            SourceOleanImportLimits::new(OleanCheckLimits::new(
                IMPORT_STACK,
                Budget::for_stack_bytes(IMPORT_STACK),
            )),
        )
        .expect("physical artifacts retain checked computed provenance")
        .into_complete()
        .unwrap()
}

#[test]
fn independent_source_ir_survives_computed_prelude_import_and_physical_reimport() {
    with_fixture(|fixture| {
        let source = r#"module
prelude
public import Init.Prelude
public def Independent.next (n : Nat) : Nat := Nat.succ n
public def Independent.width (u : Unit) : Nat := (System.Platform.getNumBits u).val
public def Independent.keepText (value : String) : String := value
public def Independent.invert (value : Bool) : Bool :=
  match value with | false => true | true => false
public abbrev Independent.NameAlias := Lean.Name
public def Independent.proofOnly
    (_h : Eq Lean.Name.anonymous Lean.Name.anonymous) (n : Nat) : Nat := n
"#;
        let root = fixture.imported.engine.logical_root(&KVMap::new());
        // The imported upstream Prelude uses its pinned Name implementation;
        // it does not claim native generator provenance. Produce and reimport
        // a genuine native family to exercise the inherited-layout boundary.
        let record = r#"
structure CacheView where
  first : Cache
  wide : WideCache
  last : Cache
  scopes : List Nat
def readWide (v : CacheView) : WideCache := v.wide
def readLast : CacheView → Cache := CacheView.last
def readScopes (v : CacheView) : List Nat := v.scopes
structure CacheQueries where
  test : Cache → Bool
  resolve : Cache → List Cache
  valid : Nat → Bool
  lookup : Cache → Lean.MacroM Bool
  names : Cache → Lean.MacroM (List (Prod Cache (List String)))
"#;
        let provider_source = format!(
            "module\nprelude\npublic import Init.Prelude\npublic section\n{SINGLE}{WIDE}{record}"
        );
        let mut provider = build(&fixture.imported, "CacheProvider", &provider_source);
        let mut no_vm = limits();
        no_vm.vm.max_steps = 0;
        let provider_ir = provider.artifacts[0]
            .compile_ir(SourceModuleIrLimits::new(no_vm))
            .expect("export the generated replacements without evaluating them")
            .into_complete()
            .unwrap();
        let entries = fln::decode_ir_artifact(&provider_ir.bytes, IMPORT_STACK).unwrap();
        for (getter, caller, index) in [
            ("wide", "readWide", 1),
            ("last", "readLast", 2),
            ("scopes", "readScopes", 3),
        ] {
            let projection = name(&format!("CacheView.{getter}"));
            assert!(entries.decls.iter().all(|row| row.name() != &projection));
            let target = name(caller);
            assert!(entries.decls.iter().any(|row| matches!(row,
                IrDecl::Function { name, params, body, result: IrType::TObject, .. }
                if name == &target && params.len() == 1 && params[0].borrow
                    && params[0].ty == IrType::Object
                    && matches!(body.stmts.as_slice(), [
                        fln_olean::ir::IrStmt::VDecl { x: 2, expr: fln_olean::ir::IrExpr::Proj { x: 1, i }, .. },
                        fln_olean::ir::IrStmt::Inc { x: 2, n: 1, checked: true, .. }
                    ] if *i == index)
            )), "{caller}");
        }
        for (owner, arity) in [
            ("Cache.empty", 0),
            ("Cache.add", 2),
            ("Cache.total", 1),
            ("Cache.casesOn", 4),
            ("WideCache.empty", 0),
            ("WideCache.add", 2),
            ("WideCache.occupied", 1),
            ("WideCache.wide", 1),
            ("WideCache.casesOn", 4),
        ] {
            let target = name(&format!("{owner}._override"));
            assert!(entries.decls.iter().any(|row| matches!(row, IrDecl::Function { name, params, .. } if name == &target && params.len() == arity)), "{owner}");
            assert!(
                entries.decls.iter().all(|row| row.name() != &name(owner)),
                "{owner}"
            );
        }
        let native_base = fresh(fixture, &provider.artifacts[0]);
        let families = fln_elab::computed_fields::families(
            native_base.engine.environment(),
            Default::default(),
        )
        .unwrap();
        assert!(families.contains(&name("Cache")));
        let mut altered = build(
            &native_base,
            "AlteredQuery",
            r#"module
prelude
public import CacheProvider
public def alter (q : CacheQueries) (x : Cache) : Bool := q.test (Cache.add 1 x)
"#,
        );
        assert_compile_boundary(&mut altered.artifacts[0], "alter", "source export carrier");
        let mut queries = build(
            &native_base,
            "QueryClient",
            r#"module
prelude
public import CacheProvider
public section
def testKey (q : CacheQueries) (x : Cache) : Bool := q.test x
def resolveKey (q : CacheQueries) : Cache → List Cache := q.resolve
def validKey : CacheQueries → Nat → Bool := CacheQueries.valid
def lookupKey (q : CacheQueries) (x : Cache) : Lean.MacroM Bool := q.lookup x
def namesFor (q : CacheQueries) : Cache → Lean.MacroM (List (Prod Cache (List String))) := q.names
"#,
        );
        let mut no_vm = limits();
        no_vm.vm.max_steps = 0;
        let query_ir = queries.artifacts[0]
            .compile_ir(SourceModuleIrLimits::new(no_vm))
            .expect("a checked import supplies the projection body and the two cache layouts")
            .into_complete()
            .unwrap();
        let calls = fln::decode_ir_artifact(&query_ir.bytes, IMPORT_STACK).unwrap();
        use fln_olean::ir::{IrArg, IrExpr, IrStmt};
        for (index, (caller, expected)) in [
            ("testKey", IrType::UInt8),
            ("resolveKey", IrType::TObject),
            ("validKey", IrType::UInt8),
        ]
        .into_iter()
        .enumerate()
        {
            assert!(
                calls.decls.iter().any(|decl| matches!(decl,
                    IrDecl::Function { name: target, params, result, body, .. }
                    if target == &name(caller) && result == &expected
                        && params.len() == 2 && params.iter().all(|p| !p.borrow)
                        && matches!(body.stmts.as_slice(), [
                            IrStmt::VDecl { x: 3, expr: IrExpr::Proj { x: 1, i }, .. },
                            IrStmt::Inc { x: 3, n: 1, .. },
                            IrStmt::Dec { x: 1, n: 1, .. },
                            IrStmt::VDecl { expr: IrExpr::Ap { x: 3, args }, .. },
                            ..
                        ] if *i == index as u64 && args == &[IrArg::Var(2)])
                )),
                "{caller}"
            );
        }
        for (caller, index) in [("lookupKey", 3), ("namesFor", 4)] {
            assert!(
                calls.decls.iter().any(|decl| matches!(decl,
                    IrDecl::Function { name: target, params, result: IrType::Object, body, .. }
                    if target == &name(caller)
                        && params.iter().map(|p| p.borrow).eq([false, false, true, false])
                        && matches!(body.stmts.as_slice(), [
                            IrStmt::VDecl { x: 5, expr: IrExpr::Proj { x: 1, i }, .. },
                            IrStmt::Inc { x: 5, n: 1, .. },
                            IrStmt::Dec { x: 1, n: 1, .. },
                            IrStmt::Inc { x: 3, n: 1, .. },
                            IrStmt::VDecl { expr: IrExpr::Ap { x: 5, args }, .. },
                        ] if *i == index && args == &[IrArg::Var(2), IrArg::Var(3), IrArg::Var(4)])
                )),
                "{caller}"
            );
        }
        let native_source = source
            .replace("public import Init.Prelude", "public import CacheProvider")
            .replace("Lean.Name.anonymous", "Cache.empty")
            .replace("Lean.Name", "Cache");
        let mut native = build(&native_base, "NativeComputedIndependent", &native_source);
        let native_encoded = native.artifacts[0]
            .compile_ir(SourceModuleIrLimits::new(limits()))
            .expect("inherited native caches in erased proofs and types require no runtime layout")
            .into_complete()
            .unwrap();
        let native_module = fln::decode_ir_artifact(&native_encoded.bytes, IMPORT_STACK).unwrap();

        // Also check the pinned executable ABI using its real Prelude.
        let mut built = build(&fixture.imported, "ComputedIndependent", source);
        let artifact = &mut built.artifacts[0];
        let original_constants =
            fln::decode_olean_artifact(&artifact.bytes, fln::OleanDecodeLimits::new(IMPORT_STACK))
                .unwrap()
                .constants;
        let encoded = artifact
            .compile_ir(SourceModuleIrLimits::new(limits()))
            .expect("ordinary primitive code does not require inherited cache layouts")
            .into_complete()
            .unwrap();
        assert_eq!(
            original_constants,
            fln::decode_olean_artifact(&artifact.bytes, fln::OleanDecodeLimits::new(IMPORT_STACK),)
                .unwrap()
                .constants,
        );
        let module = fln::decode_ir_artifact(&encoded.bytes, IMPORT_STACK).unwrap();
        for module in [&native_module, &module] {
            for (declaration, parameters, result) in [
                ("Independent.next", vec![IrType::TObject], IrType::TObject),
                ("Independent.width", vec![IrType::Tagged], IrType::TObject),
                ("Independent.keepText", vec![IrType::Object], IrType::Object),
                ("Independent.invert", vec![IrType::UInt8], IrType::UInt8),
                (
                    "Independent.proofOnly",
                    vec![IrType::Erased, IrType::TObject],
                    IrType::TObject,
                ),
            ] {
                let Some(IrDecl::Function {
                    params,
                    result: actual,
                    ..
                }) = module
                    .decls
                    .iter()
                    .find(|row| row.name() == &name(declaration))
                else {
                    panic!("missing native source entry {declaration}");
                };
                assert_eq!(
                    params
                        .iter()
                        .map(|param| param.ty.clone())
                        .collect::<Vec<_>>(),
                    parameters
                );
                assert_eq!(*actual, result);
            }
            assert!(module.decls.iter().all(|row| {
                row.name() != &name("Independent.NameAlias")
                    && row.name().to_display_string().starts_with("Independent.")
            }));
            let partition_path = std::env::var_os("FLN_BUILTIN_PARTITION")
                .map(PathBuf::from)
                .unwrap_or_else(|| {
                    fln_core::checked_workspace_root!().join("contracts/builtin_partition.tsv")
                });
            let partition = VerifiedPartition::from_pinned_tsv(
                &std::fs::read_to_string(partition_path).unwrap(),
            )
            .unwrap();
            let users: BTreeSet<_> = module.decls.iter().map(|row| row.name().clone()).collect();
            for (entry, arguments, expected) in [
                (
                    "Independent.next",
                    vec![EntryArgument::Nat(IrNat::Small(41))],
                    fln::ClosedVmValue::Scalar(42),
                ),
                (
                    "Independent.width",
                    vec![EntryArgument::Nat(IrNat::Small(0))],
                    fln::ClosedVmValue::Scalar(usize::BITS as usize),
                ),
                (
                    "Independent.keepText",
                    vec![EntryArgument::String("computed imports".into())],
                    fln::ClosedVmValue::String("computed imports".into()),
                ),
                (
                    "Independent.invert",
                    vec![EntryArgument::Nat(IrNat::Small(1))],
                    fln::ClosedVmValue::Scalar(0),
                ),
                (
                    "Independent.proofOnly",
                    vec![EntryArgument::Erased, EntryArgument::Nat(IrNat::Small(42))],
                    fln::ClosedVmValue::Scalar(42),
                ),
            ] {
                let executable = fln::imported_ir::compile(
                    std::slice::from_ref(module),
                    &name(entry),
                    &arguments,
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
                assert_eq!(
                    fln::closed_vm_value(&exit).unwrap(),
                    Some(expected),
                    "{entry}"
                );
            }
        }
        let imported = fresh(fixture, artifact);
        checked(
            &imported.engine,
            "def importedAlias : Independent.NameAlias := Lean.Name.anonymous\n",
        );
        execute(
            &imported.engine,
            "#eval Independent.next 41\n#eval Independent.proofOnly (Eq.refl Lean.Name.anonymous) 42\n#eval match Independent.invert true with | false => 42 | true => 0\n",
            &["42", "42", "42"],
        );
        let directory = fln_core::scratch::ScratchRoot::suite("independent-computed-ir").unwrap();
        // The v4.36 loader opens standalone IR only after its signature part.
        for (owner, ir) in [
            (&provider.artifacts[0], provider_ir.bytes),
            (&queries.artifacts[0], query_ir.bytes),
            (&*artifact, encoded.bytes),
        ] {
            let (public, server, private) = logical_artifacts(owner);
            let signature =
                fln::source_check::modules::empty_ir_sig_bytes(&owner.name, 1 << 20).unwrap();
            let prefix = owner.name.to_display_string();
            for (suffix, bytes) in [
                ("olean", public),
                ("olean.server", server),
                ("olean.private", private),
                ("ir.sig", signature),
                ("ir", ir),
            ] {
                std::fs::write(directory.join(format!("{prefix}.{suffix}")), bytes).unwrap();
            }
        }
        let consumer = r#"import Lean
import ComputedIndependent
import CacheProvider
import QueryClient
private unsafe def fetch (A : Type) (env : Lean.Environment) (n : Lean.Name) : IO A :=
  match env.evalConst A {} n (checkMeta := false) with
  | .error message => throw (IO.userError message)
  | .ok value => pure value
unsafe def main : IO Unit := do
  Lean.enableInitializersExecution
  let env ← Lean.importModules #[{ module := `ComputedIndependent, isMeta := true }, { module := `CacheProvider, isMeta := true }, { module := `QueryClient, isMeta := true }] {} (loadExts := true)
  let next ← fetch (Nat → Nat) env `Independent.next
  let width ← fetch (Unit → Nat) env `Independent.width
  unless width () == System.Platform.numBits do
    throw (IO.userError "wrong platform width")
  let keepText ← fetch (String → String) env `Independent.keepText
  let invert ← fetch (Bool → Bool) env `Independent.invert
  let proofOnly ← fetch (Eq Lean.Name.anonymous Lean.Name.anonymous → Nat → Nat) env `Independent.proofOnly
  IO.println (next 41)
  IO.println (keepText "computed imports")
  IO.println (invert true)
  IO.println (proofOnly (Eq.refl Lean.Name.anonymous) 42)
  let base ← fetch Cache env `Cache.empty._override
  let add ← fetch (Nat → Cache → Cache) env `Cache.add._override
  let total ← fetch (Cache → Nat) env `Cache.total._override
  -- evalConst only accepts Type. Pass the boxed adapter's erased motive
  -- slot as Unit and specialize the result and both minors to Nat.
  let dispatch ← fetch (Unit → Cache → Nat → (Nat → Cache → Nat) → Nat) env `Cache.casesOn._override._boxed
  let xs := add 37 (add 5 base)
  let test ← fetch (CacheQueries → Cache → Bool) env `testKey
  let resolve ← fetch (CacheQueries → Cache → List Cache) env `resolveKey
  let valid ← fetch (CacheQueries → Nat → Bool) env `validKey
  let lookup ← fetch (CacheQueries → Cache → Lean.MacroM Bool) env `lookupKey
  let names ← fetch (CacheQueries → Cache → Lean.MacroM (List (Prod Cache (List String)))) env `namesFor._boxed
  let q : CacheQueries := {
    test := fun k => total k == total xs
    resolve := fun k => [k, xs]
    valid := fun n => n == 17
    lookup := fun k c s =>
      if total k == total xs then
        Lean.Macro.withFreshMacroScope (pure (c.quotContext == `Checks && c.currMacroScope == 41)) c s
      else .error .unsupportedSyntax s
    names := fun k _ s => .ok [(k, ["λ"]), (xs, [])] s
  }
  unless test q xs && !test q base && valid q 17 && !valid q 42 &&
      (resolve q base).map total == [0, 42] do
    throw (IO.userError "incorrect call through imported record field")
  let ctx : Lean.Macro.Context := { methods := default, quotContext := `Checks, currMacroScope := 41, ref := .missing }
  let st : Lean.Macro.State := default
  let .ok true next := lookup q xs ctx st | throw (IO.userError "borrowed context lost")
  let .error .unsupportedSyntax errSt := lookup q base ctx next | throw (IO.userError "exception lost")
  let .ok rows after := names q base ctx errSt | throw (IO.userError "boxed callback failed")
  unless rows.map (fun (k,v) => (total k, v)) == [(0, ["λ"]), (42, [])] &&
      after.macroScope == st.macroScope + 1 do
    throw (IO.userError "incorrect captured result or state")
  IO.println (total xs)
  IO.println (total (Cache.add 18446744073709551616 xs))
  IO.println (dispatch () base 11 (fun n _ => n))
  IO.println (dispatch () xs 11 (fun n t => n + total t + 1))
  IO.println (Cache.add 1 xs).total
  let zero ← fetch WideCache env `WideCache.empty._override
  let step ← fetch (Nat → WideCache → WideCache) env `WideCache.add._override
  let wide ← fetch (WideCache → UInt64) env `WideCache.wide._override
  let occupied ← fetch (WideCache → Bool) env `WideCache.occupied._override
  let cases ← fetch (Unit → WideCache → Nat → (Nat → WideCache → Nat) → Nat) env `WideCache.casesOn._override._boxed
  let max : UInt64 := 18446744073709551615
  let once := mixHash max max
  let twice := mixHash once once
  let parent := step 31 zero
  let child := WideCache.add 11 parent
  unless !occupied zero && parent.occupied && occupied child &&
      wide zero == max && parent.wide == once && wide child == twice &&
      (step 17 child).wide == mixHash twice twice do
    throw (IO.userError "computed UInt64 cache disagrees across compilers")
  IO.println (wide zero)
  IO.println (cases () child 0 (fun n t => n + cases () t 0 (fun m _ => m)))
  let getWide ← fetch (CacheView → WideCache) env `readWide
  let getLast ← fetch (CacheView → Cache) env `readLast
  let getScopes ← fetch (CacheView → List Nat) env `readScopes
  let view : CacheView := ⟨base, child, xs, [17, 31]⟩
  unless wide (getWide view) == twice && total (getLast view) == 42 &&
      getScopes view == [17, 31] && !occupied (getWide ⟨xs, zero, base, []⟩) do
    throw (IO.userError "incorrect cached record projection")
"#;
        std::fs::write(directory.join("Consumer.lean"), consumer).unwrap();
        let pin = Command::new(&fixture.compiler)
            .current_dir(&directory)
            .env(
                "LEAN_PATH",
                std::env::join_paths([directory.path(), &fixture.library]).unwrap(),
            )
            .args(["-j1", "--run", "Consumer.lean"])
            .output()
            .unwrap();
        assert!(pin.status.success(), "native IR pin consumer: {pin:?}");
        assert!(pin.stderr.is_empty(), "{pin:?}");
        assert_eq!(
            String::from_utf8(pin.stdout).unwrap(),
            "42\ncomputed imports\nfalse\n42\n42\n18446744073709551658\n11\n43\n43\n18446744073709551615\n42\n"
        );
        assert_eq!(fixture.imported.engine.logical_root(&KVMap::new()), root);
    });
}

#[test]
fn unfolded_public_fields_check_their_own_cached_carriers_before_use() {
    with_fixture(|fixture| {
        let source =
            format!("module\nprelude\npublic import Init.Prelude\npublic section\n{SINGLE}");
        // Even an owned cache cannot justify a raw logical index after Bool
        // packing, or make the private representation a public result.
        for (prefix, payload) in [
            ("Bool", "Cache"),
            ("Nat", "Cache._impl"),
            ("Bool", "Cache → Bool"),
            ("Nat", "Cache._impl → Bool"),
            ("Nat", "Cache → Cache._impl"),
        ] {
            let local = format!(
                "{source}\nstructure LocalView where\n  flag : {prefix}\n  payload : {payload}\n"
            );
            let mut unsupported = build(&fixture.imported, "LocalFields", &local);
            assert_compile_boundary(
                &mut unsupported.artifacts[0],
                "LocalView.payload",
                "source export carrier",
            );
        }
        let provider = build(&fixture.imported, "CacheProvider", &source);
        let imported = fresh(fixture, &provider.artifacts[0]);
        let root = imported.engine.logical_root(&KVMap::new());
        // No module calls a projection. A cached argument in a closure
        // signature still requires its own representation evidence.
        let record = |ty: &str| {
            format!(
                "module\nprelude\npublic import CacheProvider\n\
                 public structure PairOfFields where\n  count : Nat\n  payload : {ty}\n"
            )
        };
        for payload in ["Cache", "Cache → Bool"] {
            let mut cached = build(&imported, "CachedFields", &record(payload));
            assert_compile_boundary(
                &mut cached.artifacts[0],
                "PairOfFields.payload",
                "source export carrier",
            );
        }
        let mut ordinary = build(&imported, "OrdinaryFields", &record("Nat"));
        ordinary.artifacts[0]
            .compile_ir(SourceModuleIrLimits::new(limits()))
            .expect("the import alone cannot disqualify an ordinary record")
            .into_complete()
            .unwrap();
        assert_eq!(imported.engine.logical_root(&KVMap::new()), root);
    });
}

#[test]
fn inherited_cache_exports_check_each_slot_and_refuse_unproved_layouts_atomically() {
    with_fixture(|fixture| {
        // Unlike the recursive Cache._impl, this physical family fits the
        // ordinary Bool-field carrier classifier. Its cached representation
        // must still be found when an exported parameter is never used.
        let simple = r#"inductive CacheFlag where
  | off
  | on (value : Bool)
with
  @[computed_field] cached : CacheFlag → Bool
    | .off => false
    | .on value => value
"#;
        let digest = r#"inductive WideCache where
  | empty
  | add (n : Nat) (tail : WideCache)
with
  @[computed_field] wide : WideCache → UInt64
    | .empty => UInt64.ofNatLT 1 (of_decide_eq_true rfl)
    | .add _ tail => tail.wide
"#;
        let source = format!(
            "module\nprelude\npublic import Init.Prelude\npublic section\n{SINGLE}{simple}{CROSS}{digest}\
             structure NestedHolder where\n  value : Cache\n\
             structure PhysicalHolder where\n  value : CacheFlag._impl\n"
        );
        let mut provider = build(&fixture.imported, "CacheProvider", &source);
        assert_compile_boundary(
            &mut provider.artifacts[0],
            "NestedHolder.value",
            "source export carrier",
        );
        let imported = fresh(fixture, &provider.artifacts[0]);
        let root = imported.engine.logical_root(&KVMap::new());
        let mut identity = build(
            &imported,
            "CacheIdentity",
            "module\nprelude\npublic import CacheProvider\npublic def use (value : Cache) : Cache := value\n",
        );
        assert_cached_entry(&mut identity.artifacts[0], "use");
        let cases = [
            (
                "public def use (value : WideCache) : WideCache := value\n",
                "use",
                INHERITED_BOUNDARY,
            ),
            (
                "public def use (a : Cache) : Cross := Cross.add a.total Cross.empty\n",
                "use",
                INHERITED_BOUNDARY,
            ),
            (
                "public def use (_value : Cache) : Nat := 7\n",
                "use",
                INHERITED_BOUNDARY,
            ),
            (
                "public def use (f : Cache → Nat) (value : Cache) : Nat := f value\n",
                "use",
                INHERITED_BOUNDARY,
            ),
            (
                "public def use (_f : Nat → Cache) : Nat := 7\n",
                "use",
                INHERITED_BOUNDARY,
            ),
            (
                "public def use (value : CacheFlag._impl) : CacheFlag._impl := value\n",
                "use",
                INHERITED_BOUNDARY,
            ),
            (
                "public def use (_value : CacheFlag._impl) : Nat := 7\n",
                "use",
                INHERITED_BOUNDARY,
            ),
            (
                "public def use (_value : Cache._impl) : Nat := 7\n",
                "use",
                "source export carrier",
            ),
            (
                "public structure Holder where\n  value : Cache\npublic def use (value : Holder) : Holder := value\n",
                "Holder.value",
                "source export carrier",
            ),
            (
                "public def use (value : List Cache) : List Cache := value\n",
                "use",
                "source export carrier",
            ),
            (
                "public def use (_f : Nat → List Cache) : Nat := 7\n",
                "use",
                "source export carrier",
            ),
            (
                "public def use (_f : Nat → NestedHolder) : Nat := 7\n",
                "use",
                "source export carrier",
            ),
            (
                "public def use (value : PhysicalHolder) : PhysicalHolder := value\n",
                "use",
                "source export carrier",
            ),
        ];
        for (index, (body, declaration, reason)) in cases.iter().enumerate() {
            let source = format!("module\nprelude\npublic import CacheProvider\n{body}");
            let mut consumer = build(&imported, &format!("CacheConsumer{index}"), &source);
            assert_compile_boundary(&mut consumer.artifacts[0], declaration, reason);
            assert_eq!(imported.engine.logical_root(&KVMap::new()), root);
        }
    });
}
