//! Real Bootstrap opaque string primitives retain the generated native ABI.
#![forbid(unsafe_code)]

use fln::source_check::modules::execution::SourceProgramLimits;
use fln::source_check::modules::imported::SourceOleanImportLimits;
use fln::{
    Budget, ClosedVmValue, ConstantInfo, Declaration, DefinitionVal, Engine, EngineAdmissionLimits,
    EngineExecutionLimits, Environment, Expr, ExprNode, KVMap, Name, OleanCheckLimits,
    OleanDecodeLimits, OleanFrontierJobs, OleanModuleInput, SourceModuleInput,
};
use fln_core::expr::{BinderInfo, Literal};
use fln_env::constants::{DefinitionSafety, ReducibilityHints};
use std::collections::BTreeMap;
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};

const STACK: usize = 256 * 1024 * 1024;
const BYTES: usize = 256 * 1024 * 1024;
type Parts = (Vec<u8>, Option<Vec<u8>>, Option<Vec<u8>>);

fn name(value: &str) -> Name {
    Name::from_components(value.split('.'))
}

fn artifacts(root: &Name, lib: &Path) -> BTreeMap<Name, Parts> {
    let mut pending = vec![root.clone()];
    let mut modules = BTreeMap::new();
    while let Some(module) = pending.pop() {
        if modules.contains_key(&module) {
            continue;
        }
        let path = lib
            .join(module.to_display_string().replace('.', "/"))
            .with_extension("olean");
        let public = std::fs::read(&path).unwrap();
        pending.extend(fln::olean_module_imports(&public, OleanDecodeLimits::new(BYTES)).unwrap());
        let optional = |path| match std::fs::read(path) {
            Ok(bytes) => Some(bytes),
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => None,
            Err(error) => panic!("read companion: {error}"),
        };
        modules.insert(
            module,
            (
                public,
                optional(path.with_extension("olean.server")),
                optional(path.with_extension("olean.private")),
            ),
        );
    }
    modules
}

fn copy_extensions(
    original: &Environment,
    mut base: Environment,
    keep_externs: bool,
) -> Environment {
    for (name, state) in original.extensions() {
        if !keep_externs && name == &fln_elab::externs::journal_name() {
            continue;
        }
        base = base.register_extension(state.descriptor.clone()).unwrap();
        for entry in state.entries() {
            base = base
                .push_extension_entry(name, entry.payload.clone())
                .unwrap();
        }
    }
    base
}

fn without_externs(engine: &Engine) -> Engine {
    let original = engine.environment();
    let mut base = Environment::new();
    for (name, _) in original.constants() {
        base = base.with_entry(original.entry(name).unwrap()).unwrap();
    }
    Engine::from_environment(copy_extensions(original, base, false))
}

fn replace_checked(
    engine: &Engine,
    target: &str,
    change: impl FnOnce(ConstantInfo) -> Declaration,
) -> Engine {
    let target = name(target);
    let original = engine.environment();
    let mut base = Environment::new();
    for (name, _) in original.constants() {
        if name != &target {
            base = base.with_entry(original.entry(name).unwrap()).unwrap();
        }
    }
    Engine::from_environment(copy_extensions(original, base, true))
        .admit_declaration(
            change(original.find(&target).unwrap().clone()),
            &KVMap::new(),
            EngineAdmissionLimits::new(Budget::for_stack_bytes(STACK)),
        )
        .expect("counterfeit body is still well typed")
        .into_complete()
        .unwrap()
        .engine
}

fn query(label: &str) -> Declaration {
    let value = Expr::app(
        Expr::const_(name("String.Internal.length"), vec![]),
        Expr::lit(Literal::Str("λé".to_owned())),
    );
    Declaration::Defn(DefinitionVal {
        base: fln::ConstantVal {
            name: name(label),
            level_params: vec![],
            type_: Expr::const_(name("Nat"), vec![]),
        },
        value,
        hints: ReducibilityHints::Abbrev,
        safety: DefinitionSafety::Safe,
        all: vec![name(label)],
    })
}

fn assert_callback_refused(engine: &Engine, limits: EngineExecutionLimits) {
    let options = KVMap::new();
    let root = engine.logical_root(&options);
    for source in [
        "#eval let count := String.Internal.length; count \"λé\"",
        "#eval let count := String.Internal.length; count \"λé\" + 40",
    ] {
        let failure = engine
            .execute_source_commands_with_checks(source.as_bytes(), &options, limits)
            .expect_err("an unauthenticated opaque cannot become a callback");
        let fln::EngineExecutionError::BatchCommand { error, .. } = failure else {
            panic!("callback refusal must name its source command: {failure:?}");
        };
        assert!(
            matches!(*error, fln::EngineExecutionError::Ingress(_)),
            "{error:?}"
        );
        assert_eq!(engine.logical_root(&options), root);
    }

    // The pin erases the unused reference before code generation. Require
    // exactly the constant program, with no callback or intrinsic anywhere
    // in its function table, even in the presence of a counterfeit binding.
    let constant = |source: &[u8]| {
        let completed = engine
            .execute_source_commands_with_checks(source, &options, limits)
            .unwrap()
            .into_complete()
            .unwrap();
        let [execution] = completed.batch.executions.as_slice() else {
            panic!("expected a single evaluation");
        };
        assert_eq!(
            fln::closed_vm_value(&execution.exit).unwrap(),
            Some(ClosedVmValue::Scalar(42))
        );
        assert_eq!(engine.logical_root(&options), root);
        execution.flbc_artifact.clone()
    };
    let erased = constant(b"#eval let unused := String.Internal.length; 42");
    assert_eq!(erased, constant(b"#eval 42"));
    let decoded = fln_comp::flbc::decode_canonical(&erased, Default::default()).unwrap();
    let [function] = decoded.functions() else {
        panic!("the erased binding must not leave a closure");
    };
    use fln_comp::flbc::Instruction;
    assert!(matches!(
        function.code.as_slice(),
        [Instruction::Nat { value: 42, dst }, Instruction::Return { src }] if dst == src
    ));
}

fn assert_partial_argument_usage(engine: &Engine, limits: EngineExecutionLimits) {
    let options = KVMap::new();
    let root = engine.logical_root(&options);
    let run = |expression: &str, limits| {
        let source = format!(
            "def spend (n : Nat) : Nat := match n with | .zero => 0 | .succ k => spend k + 1\n\
             #eval {expression}"
        );
        engine.execute_source_commands_with_checks(source.as_bytes(), &options, limits)
    };
    let measure = |expression: &str, expected| {
        let completed = run(expression, limits).unwrap().into_complete().unwrap();
        let execution = completed.batch.executions.last().unwrap();
        assert_eq!(
            fln::closed_vm_value(&execution.exit).unwrap(),
            Some(ClosedVmValue::Scalar(expected))
        );
        let fln::VmExit::Returned(returned) = &execution.exit else {
            panic!("the argument program must return");
        };
        let replay =
            fln::execute_flbc_artifact(&execution.flbc_artifact, &options, Default::default())
                .unwrap()
                .into_complete()
                .unwrap();
        assert_eq!(
            fln::closed_vm_value(&replay).unwrap(),
            Some(ClosedVmValue::Scalar(expected))
        );
        returned.usage.steps
    };

    // The pinned compiler eliminates the entire unused pure let, including spend.
    let dead = |cost| {
        format!("let unused := String.Internal.append (let paid := spend {cost}; \"prefix\"); 42")
    };
    let skipped = measure(&dead(0), 42);
    assert_eq!(measure(&dead(30), 42), skipped);
    assert_eq!(measure(&dead(100_000), 42), skipped);

    // Both applications must share the evaluated prefix. Calibrate the cost of
    // one spend on this VM, independently of the partial application.
    let direct = measure("spend 30", 30) - measure("spend 0", 0);
    assert!(direct > 30);
    let live = |cost| {
        format!(
            "let append := String.Internal.append (String.Internal.pushn \"\" 'λ' (spend {cost})); \
             String.Internal.length (String.Internal.append (append \"é\") (append \"😀\"))"
        )
    };
    let cheap = measure(&live(0), 2);
    assert_eq!(
        measure(&live(30), 62) - cheap,
        direct,
        "the supplied argument must be evaluated exactly once"
    );
    let mut bounded = limits;
    bounded.vm.max_steps = cheap;
    assert!(matches!(
        run(&live(30), bounded).unwrap(),
        fln::Outcome::Inconclusive(_)
    ));
    assert_eq!(engine.logical_root(&options), root);
    assert_eq!(measure(&live(0), 2), cheap);
    assert_eq!(engine.logical_root(&options), root);
}

#[test]
fn admitted_bootstrap_strings_execute_unicode_and_refuse_changed_opaque_contracts() {
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .or_else(|| {
            std::env::var_os("HOME").map(|home| {
                PathBuf::from(home).join(".elan/toolchains/leanprover--lean4---v4.36.0/lib/lean")
            })
        })
        .filter(|lib| lib.is_dir());
    let Some(lib) = lib else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "the pinned Reference library is required"
        );
        eprintln!("SKIP: pinned Reference lib/lean absent");
        return;
    };
    std::thread::Builder::new().stack_size(STACK).spawn(move || {
        let module = name("Init.Data.String.Bootstrap");
        let artifacts = artifacts(&module, &lib);
        let inputs: Vec<_> = artifacts.iter().map(|(name, (public, server, private))| OleanModuleInput { name, artifact: public, server_artifact: server.as_deref(), private_artifact: private.as_deref() }).collect();
        let options = KVMap::new();
        let mut admission = SourceOleanImportLimits::new(OleanCheckLimits::new(BYTES, Budget::for_stack_bytes(STACK)));
        admission.jobs = OleanFrontierJobs { threads: NonZeroUsize::new(1).unwrap(), worker_stack_bytes: STACK };
        let imported = Engine::from_environment(Environment::new()).import_olean_modules_for_source(&inputs, &[module], &options, admission).unwrap().into_complete().unwrap();
        assert!(imported.modules.iter().any(|report| report.module == name("Init.Data.String.Bootstrap") && report.externs > 0));
        let externs = fln_elab::externs::ExternTable::read(imported.engine.environment()).unwrap();
        for (declaration, symbol) in [
            ("String.Internal.append", "lean_string_append"),
            ("String.Internal.length", "lean_string_length"),
            ("String.Internal.isPrefixOf", "lean_string_isprefixof"),
            ("String.utf8ByteSize", "lean_string_utf8_byte_size"),
            ("String.Internal.posOf", "lean_string_posof"),
            ("String.Internal.offsetOfPos", "lean_string_offsetofpos"),
            ("String.Internal.extract", "lean_string_utf8_extract"),
            ("String.Internal.next", "lean_string_utf8_next"),
            ("String.Internal.pushn", "lean_string_pushn"),
            ("String.Internal.foldl", "lean_string_foldl"),
            ("String.Internal.isEmpty", "lean_string_isempty"),
            ("String.Internal.any", "lean_string_any"),
            ("String.Internal.nextWhile", "lean_string_nextwhile"),
            ("String.Internal.intercalate", "lean_string_intercalate"),
            ("String.Internal.front", "lean_string_front"),
            ("String.Pos.Raw.Internal.min", "lean_string_pos_min"),
            ("String.Pos.Raw.Internal.sub", "lean_string_pos_sub"),
            ("Substring.Raw.Internal.toString", "lean_substring_tostring"),
            ("Substring.Raw.Internal.drop", "lean_substring_drop"),
            ("Substring.Raw.Internal.front", "lean_substring_front"),
            ("Substring.Raw.Internal.extract", "lean_substring_extract"),
            ("Substring.Raw.Internal.beq", "lean_substring_beq"),
            ("Substring.Raw.Internal.isEmpty", "lean_substring_isempty"),
            ("Substring.Raw.Internal.get", "lean_substring_get"),
            ("Substring.Raw.Internal.prev", "lean_substring_prev"),
            ("Substring.Raw.Internal.all", "lean_substring_all"),
            ("Substring.Raw.Internal.takeWhile", "lean_substring_takewhile"),
        ] {
            assert_eq!(externs.get(&name(declaration)), Some([fln_elab::externs::ExternEntry::Standard { backend: name("all"), symbol: symbol.to_owned() }].as_slice()), "the real artifact supplies execution metadata");
        }
        let original_root = imported.engine.logical_root(&options);
        let source = r#"prelude
import Init.Data.String.Bootstrap
#eval String.Internal.append "λ" "é😀"
#eval String.Internal.append "" ""
#eval String.Internal.append "x" ""
#eval String.Internal.append "" "é"
#eval String.Internal.length "é😀a"
#eval String.Internal.length ""
#eval Nat.add 20 22
#eval Nat.div 43 5
#eval String.utf8ByteSize "é😀a"
#eval String.Pos.Raw.byteIdx (String.Internal.posOf "aλ😀z" '😀')
#eval String.Internal.offsetOfPos "aλ😀z" (String.Internal.posOf "aλ😀z" '😀')
#eval String.Internal.extract "aλ😀z" (String.Pos.Raw.mk 1) (String.Pos.Raw.mk 7)
#eval String.Pos.Raw.byteIdx (String.Internal.next "aλ😀z" (String.Pos.Raw.mk 1))
#eval String.Internal.pushn "x" 'λ' 3
#eval let clip := String.Internal.extract "aλ😀z" (String.Pos.Raw.mk 1); clip (String.Pos.Raw.mk 3)
#eval let pad := String.Internal.pushn "x" '🦀'; pad 2
#eval let seek := String.Internal.posOf; String.Pos.Raw.byteIdx (seek "aλ😀z" 'q')
#eval String.Internal.pushn "unchanged" 'λ' 0
#eval String.Internal.foldl String.push "pre" "λ😀"
#eval let suffix := "!"; let fold := String.Internal.foldl (fun acc c => String.Internal.append (String.push acc c) suffix) "pre"; fold "aλ"
#eval String.Internal.foldl String.push "" "Aλ😀é\x00"
#eval if String.Internal.isEmpty "" then 42 else 0
#eval let isEmpty := String.Internal.isEmpty; if isEmpty "\x00" then 0 else 42
#eval let append := String.Internal.append "left"; append "right"
#eval let append := String.Internal.append; append "λ" "😀"
#eval let append := String.Internal.append "λ"; String.Internal.append (append "é") (append "😀")
#eval let count := String.Internal.length; count "λ😀"
#eval let consume (f : String -> String) : String := f "λ"; consume (String.Internal.append "pre")
#eval let measure (f : String -> Nat) : Nat := f "é😀a"; measure String.Internal.length
#eval (String.Internal.front "λ😀").toNat
#eval (String.Pos.Raw.Internal.min (String.Pos.Raw.mk 8) (String.Pos.Raw.mk 3)).byteIdx
#eval (String.Pos.Raw.Internal.sub (String.Pos.Raw.mk 3) (String.Pos.Raw.mk 8)).byteIdx
#eval Substring.Raw.Internal.toString (Substring.Raw.mk "aλ😀z" (String.Pos.Raw.mk 1) (String.Pos.Raw.mk 7))
#eval let ss := Substring.Raw.mk "aλ😀z" (String.Pos.Raw.mk 1) (String.Pos.Raw.mk 7); Substring.Raw.Internal.toString (Substring.Raw.Internal.drop ss 1)
#eval (Substring.Raw.Internal.front (Substring.Raw.mk "aλ😀z" (String.Pos.Raw.mk 3) (String.Pos.Raw.mk 3))).toNat
#eval let ss := Substring.Raw.mk "aλ😀z" (String.Pos.Raw.mk 1) (String.Pos.Raw.mk 7); Substring.Raw.Internal.toString (Substring.Raw.Internal.extract ss (String.Pos.Raw.mk 2) (String.Pos.Raw.mk 6))
#eval let ss := Substring.Raw.mk "aλ😀z" (String.Pos.Raw.mk 1) (String.Pos.Raw.mk 7); if Substring.Raw.Internal.beq ss (Substring.Raw.mk "λ😀" (String.Pos.Raw.mk 0) (String.Pos.Raw.mk 6)) then 42 else 0
#eval if Substring.Raw.Internal.isEmpty (Substring.Raw.mk "aλ😀z" (String.Pos.Raw.mk 7) (String.Pos.Raw.mk 1)) then 42 else 0
#eval (Substring.Raw.Internal.get (Substring.Raw.mk "aλ😀z" (String.Pos.Raw.mk 1) (String.Pos.Raw.mk 3)) (String.Pos.Raw.mk 6)).toNat
#eval (Substring.Raw.Internal.prev (Substring.Raw.mk "aλ😀z" (String.Pos.Raw.mk 1) (String.Pos.Raw.mk 7)) (String.Pos.Raw.mk 6)).byteIdx
#eval let ss := Substring.Raw.mk "aλ😀z" (String.Pos.Raw.mk 1) (String.Pos.Raw.mk 7); let drop := Substring.Raw.Internal.drop ss; (drop 1).str
#eval if String.Internal.isPrefixOf "" "" then 42 else 0
#eval if String.Internal.isPrefixOf "λ" "λ😀" then 42 else 0
#eval if String.Internal.isPrefixOf "λ😀" "λ" then 42 else 0
#eval if String.Internal.isPrefixOf "\x00λ" "\x00λz" then 42 else 0
#eval if String.Internal.isPrefixOf "λ" "μ" then 42 else 0
#eval let starts := String.Internal.isPrefixOf "λ"; if starts "λ😀" then 42 else 0
#eval let invoke (f : String -> Bool) : Nat := if f "λx" then 42 else 0; invoke (String.Internal.isPrefixOf "λ")
#eval if String.Internal.any "λ😀" (fun _ => true) then 1 else 0
#eval if String.Internal.any "" (fun _ => true) then 1 else 0
#eval let flag := true; let any := String.Internal.any "λ😀"; if any (fun _ => flag) then 1 else 0
#eval let flag := true; let seek := String.Internal.nextWhile "λ😀" (fun _ => flag); (seek (String.Pos.Raw.mk 0)).byteIdx
#eval if Substring.Raw.Internal.all (Substring.Raw.mk "λ😀" (String.Pos.Raw.mk 0) (String.Pos.Raw.mk 6)) (fun _ => false) then 1 else 0
#eval if Substring.Raw.Internal.all (Substring.Raw.mk "λ😀" (String.Pos.Raw.mk 0) (String.Pos.Raw.mk 0)) (fun _ => false) then 1 else 0
#eval (Substring.Raw.Internal.takeWhile (Substring.Raw.mk "λ😀z" (String.Pos.Raw.mk 0) (String.Pos.Raw.mk 6)) (fun _ => true)).stopPos.byteIdx
#eval String.Internal.intercalate "λ" ["a", "", "😀\x00", "z"]
"#;
        let entry = name("Main");
        let modules = [SourceModuleInput { name: &entry, source: source.as_bytes() }];
        let limits = SourceProgramLimits::new(EngineExecutionLimits::new(Budget::for_stack_bytes(STACK)));
        let run = || imported.execute_source_modules(&modules, &entry, &options, limits, None).unwrap().into_complete().unwrap();
        let first = run();
        let executions = &first.modules[0].commands.batch.executions;
        assert_eq!(executions.iter().map(|execution| fln::closed_vm_value(&execution.exit).unwrap()).collect::<Vec<_>>(), [Some(ClosedVmValue::String("λé😀".to_owned())), Some(ClosedVmValue::String(String::new())), Some(ClosedVmValue::String("x".to_owned())), Some(ClosedVmValue::String("é".to_owned())), Some(ClosedVmValue::Scalar(3)), Some(ClosedVmValue::Scalar(0)), Some(ClosedVmValue::Scalar(42)), Some(ClosedVmValue::Scalar(8)),
            Some(ClosedVmValue::Scalar(7)), Some(ClosedVmValue::Scalar(3)),
            Some(ClosedVmValue::Scalar(2)), Some(ClosedVmValue::String("λ😀".to_owned())),
            Some(ClosedVmValue::Scalar(3)), Some(ClosedVmValue::String("xλλλ".to_owned())),
            Some(ClosedVmValue::String("λ".to_owned())), Some(ClosedVmValue::String("x🦀🦀".to_owned())),
            Some(ClosedVmValue::Scalar(8)), Some(ClosedVmValue::String("unchanged".to_owned())),
            Some(ClosedVmValue::String("preλ😀".to_owned())),
            Some(ClosedVmValue::String("prea!λ!".to_owned())),
            Some(ClosedVmValue::String("Aλ😀é\0".to_owned())),
            Some(ClosedVmValue::Scalar(42)), Some(ClosedVmValue::Scalar(42)),
            Some(ClosedVmValue::String("leftright".to_owned())),
            Some(ClosedVmValue::String("λ😀".to_owned())),
            Some(ClosedVmValue::String("λéλ😀".to_owned())),
            Some(ClosedVmValue::Scalar(2)),
            Some(ClosedVmValue::String("preλ".to_owned())),
            Some(ClosedVmValue::Scalar(3)),
            Some(ClosedVmValue::Scalar(955)),
            Some(ClosedVmValue::Scalar(3)),
            Some(ClosedVmValue::Scalar(0)),
            Some(ClosedVmValue::String("λ😀".to_owned())),
            Some(ClosedVmValue::String("😀".to_owned())),
            Some(ClosedVmValue::Scalar(128_512)),
            Some(ClosedVmValue::String("😀".to_owned())),
            Some(ClosedVmValue::Scalar(42)),
            Some(ClosedVmValue::Scalar(42)),
            Some(ClosedVmValue::Scalar(122)),
            Some(ClosedVmValue::Scalar(2)),
            Some(ClosedVmValue::String("aλ😀z".to_owned())),
            Some(ClosedVmValue::Scalar(42)),
            Some(ClosedVmValue::Scalar(42)),
            Some(ClosedVmValue::Scalar(0)),
            Some(ClosedVmValue::Scalar(42)),
            Some(ClosedVmValue::Scalar(0)),
            Some(ClosedVmValue::Scalar(42)),
            Some(ClosedVmValue::Scalar(42)),
            Some(ClosedVmValue::Scalar(1)),
            Some(ClosedVmValue::Scalar(0)),
            Some(ClosedVmValue::Scalar(1)),
            Some(ClosedVmValue::Scalar(6)),
            Some(ClosedVmValue::Scalar(0)),
            Some(ClosedVmValue::Scalar(1)),
            Some(ClosedVmValue::Scalar(6)),
            Some(ClosedVmValue::String("aλλ😀\0λz".to_owned())),
        ]);
        assert_eq!("é😀a".len(), 7, "the native length result counts codepoints, not bytes");
        // Replay the actual bytes emitted after both imported-module and
        // source-declaration admission, without rebuilding any compiler state.
        let mut string_rows = std::collections::BTreeSet::new();
        for execution in executions {
            // #eval's auxiliary is unsafe at the pin (BuiltinEvalCommand.lean:92).
            assert_eq!(execution.checker.ground, fln::CheckerAdmissionGround::UnsafeQuarantine);
            let decoded = fln_comp::flbc::decode_canonical(&execution.flbc_artifact, Default::default()).unwrap();
            assert_eq!(fln_comp::flbc::encode_canonical(&decoded, Default::default()).unwrap(), execution.flbc_artifact);
            for instruction in decoded.functions().iter().flat_map(|function| &function.code) {
                if let fln_comp::flbc::Instruction::Intrinsic { row, .. } = instruction
                    && (row.starts_with("extern:String.") || row.starts_with("extern:Substring."))
                {
                    string_rows.insert(row.clone());
                }
            }
            let replay = fln::execute_flbc_artifact(&execution.flbc_artifact, &options, Default::default()).unwrap().into_complete().unwrap();
            assert_eq!(fln::closed_vm_value(&replay).unwrap(), fln::closed_vm_value(&execution.exit).unwrap());
        }
        for operation in ["utf8ByteSize", "Internal.posOf", "Internal.offsetOfPos", "Internal.extract", "Internal.next", "Internal.pushn", "Internal.foldl", "Internal.isEmpty", "Internal.isPrefixOf", "Internal.front", "Pos.Raw.Internal.min", "Pos.Raw.Internal.sub", "Internal.any", "Internal.nextWhile", "Internal.intercalate"] {
            assert!(string_rows.contains(&format!("extern:String.{operation}")), "the admitted source must select {operation}'s actual native row");
        }
        for operation in ["toString", "drop", "front", "extract", "beq", "isEmpty", "get", "prev", "all", "takeWhile"] {
            assert!(string_rows.contains(&format!("extern:Substring.Raw.Internal.{operation}")), "the admitted source must select {operation}'s actual native row");
        }
        let mut tight = limits;
        tight.execution.ingress.max_nodes = 1;
        assert!(imported.execute_source_modules(&modules, &entry, &options, tight, None).is_err());
        let invalid = b"prelude\nimport Init.Data.String.Bootstrap\n#eval let append := String.Internal.append \"left\"; append 42\n";
        assert!(imported.execute_source_modules(&[SourceModuleInput { name: &entry, source: invalid }], &entry, &options, limits, None).is_err(), "an ill-typed callback application cannot enter native execution");
        assert_partial_argument_usage(&imported.engine, limits.execution);
        let retry = run();
        assert_eq!(executions.iter().map(|execution| &execution.flbc_artifact).collect::<Vec<_>>(), retry.modules[0].commands.batch.executions.iter().map(|execution| &execution.flbc_artifact).collect::<Vec<_>>());
        assert_eq!(imported.engine.logical_root(&options), original_root);

        let changed_prefix = replace_checked(&imported.engine, "String.Internal.isPrefixOf", |info| {
            let ConstantInfo::Opaque(mut value) = info else { unreachable!() };
            value.value = Expr::lam(Name::anonymous(), Expr::const_(name("String"), vec![]), Expr::lam(Name::anonymous(), Expr::const_(name("String"), vec![]), Expr::const_(name("Bool.false"), vec![]), BinderInfo::Default), BinderInfo::Default);
            Declaration::Opaque(value)
        });
        let changed_bool = replace_checked(&imported.engine, "instInhabitedBool", |info| {
            let ConstantInfo::Defn(mut value) = info else { unreachable!() };
            let ExprNode::App { f, .. } = value.value.node() else { panic!("actual Bool inhabitant constructor") };
            value.value = Expr::app(f.clone(), Expr::const_(name("Bool.true"), vec![]));
            Declaration::Defn(value)
        });
        let changed_default = replace_checked(&imported.engine, "instInhabitedBool.default", |info| {
            let ConstantInfo::Defn(mut value) = info else { unreachable!() };
            value.value = Expr::const_(name("Bool.true"), vec![]);
            Declaration::Defn(value)
        });
        for engine in [changed_prefix, changed_bool, changed_default] {
            let root = engine.logical_root(&options);
            let failure = engine.execute_source_commands_with_checks(b"#eval if String.Internal.isPrefixOf \"a\" \"abc\" then 42 else 0", &options, limits.execution).expect_err("an altered prefix opaque or Boolean default cannot acquire its native row");
            let mut cause = &failure;
            while let fln::EngineExecutionError::BatchCommand { error, .. } = cause { cause = error; }
            assert!(matches!(cause, fln::EngineExecutionError::Ingress(fln::IngressError::UnsupportedNode { kind: "imported string extern does not match its complete opaque contract" })), "{failure:?}");
            assert_eq!(engine.logical_root(&options), root);
        }

        let changed_body = replace_checked(&imported.engine, "String.Internal.length", |info| {
            let ConstantInfo::Opaque(mut value) = info else { unreachable!() };
            value.value = Expr::lam(Name::anonymous(), Expr::const_(name("String"), vec![]), Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(7))), BinderInfo::Default);
            Declaration::Opaque(value)
        });
        let changed_dependency = replace_checked(&imported.engine, "String.instInhabited", |info| {
            let ConstantInfo::Defn(mut value) = info else { unreachable!() };
            let ExprNode::App { f, .. } = value.value.node() else { panic!("actual String inhabitant constructor") };
            value.value = Expr::app(f.clone(), Expr::lit(Literal::Str("different".to_owned())));
            Declaration::Defn(value)
        });
        for engine in [changed_body, changed_dependency] {
            let root = engine.logical_root(&options);
            let failure = engine.execute_definition(query("counterfeitResult"), &options, limits.execution).expect_err("an altered opaque or dictionary must not acquire native authority");
            assert!(matches!(failure, fln::EngineExecutionError::Ingress(_)), "{failure:?}");
            assert_callback_refused(&engine, limits.execution);
            assert_eq!(engine.logical_root(&options), root);
        }
        let ordinary = replace_checked(&imported.engine, "String.Internal.length", |info| {
            let ConstantInfo::Opaque(value) = info else { unreachable!() };
            Declaration::Defn(DefinitionVal {
                base: value.base,
                value: Expr::lam(Name::anonymous(), Expr::const_(name("String"), vec![]), Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(7))), BinderInfo::Default),
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
                all: value.all,
            })
        });
        let failure = ordinary.execute_definition(query("attributedDefinition"), &options, limits.execution).expect_err("retaining the explicit extern must not silently execute a changed logical definition");
        assert!(matches!(failure, fln::EngineExecutionError::Ingress(fln::IngressError::UnsupportedNode { .. })), "{failure:?}");
        let ordinary = without_externs(&ordinary);
        let root = ordinary.logical_root(&options);
        let result = ordinary.execute_definition(query("ordinaryResult"), &options, limits.execution).unwrap().into_complete().unwrap();
        assert_eq!(fln::closed_vm_value(&result.exit).unwrap(), Some(ClosedVmValue::Scalar(7)), "same-named ordinary definitions execute their own body");
        assert_eq!(ordinary.logical_root(&options), root);
        let no_attribute = without_externs(&imported.engine);
        let root = no_attribute.logical_root(&options);
        let failure = no_attribute.execute_definition(query("noAttributeResult"), &options, limits.execution).expect_err("identical opaque constants without extern metadata grant no native binding");
        assert!(matches!(failure, fln::EngineExecutionError::Ingress(_)), "{failure:?}");
        assert_callback_refused(&no_attribute, limits.execution);
        assert_eq!(no_attribute.logical_root(&options), root);
        use fln_elab::externs::ExternEntry;
        let canonical = ExternEntry::Standard { backend: name("all"), symbol: "lean_string_length".to_owned() };
        for entries in [
            vec![],
            vec![ExternEntry::Standard { backend: name("c"), symbol: "lean_string_length".to_owned() }],
            vec![ExternEntry::Standard { backend: name("all"), symbol: "other_symbol".to_owned() }],
            vec![canonical.clone(), ExternEntry::Opaque],
            vec![ExternEntry::Opaque, canonical],
        ] {
            let changed = Engine::from_environment(fln_elab::externs::register(imported.engine.environment(), &name("String.Internal.length"), entries).unwrap());
            let root = changed.logical_root(&options);
            let failure = changed.execute_definition(query("changedAttributeResult"), &options, limits.execution).expect_err("the exact supported extern entry is required");
            assert!(matches!(failure, fln::EngineExecutionError::Ingress(fln::IngressError::UnsupportedNode { .. })), "{failure:?}");
            assert_callback_refused(&changed, limits.execution);
            assert_eq!(changed.logical_root(&options), root);
        }
        let result = imported.engine.execute_definition(query("cleanResult"), &options, limits.execution).unwrap().into_complete().unwrap();
        assert_eq!(fln::closed_vm_value(&result.exit).unwrap(), Some(ClosedVmValue::Scalar(2)));
        assert_eq!(imported.engine.logical_root(&options), original_root);
    }).unwrap().join().unwrap();
}
