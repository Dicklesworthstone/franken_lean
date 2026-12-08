//! A source macro must survive physical publication and execute in a new engine.
//! The consumer receives only checked artifacts, never the producer's template.
use crate::imported_ir::VerifiedPartition;
use crate::imported_macros::registrations::{
    MacroCompilationInputs, MacroRegistryLimits, MacroTreeLimits,
};
use crate::imported_macros::{MacroContext, MacroState};
use crate::imported_parsers::ParserRegistryLimits;
use crate::source_check::modules::execution::SourceProgramLimits;
use crate::source_check::modules::imported::{SourceOleanImport, SourceOleanImportLimits};
use crate::source_check::modules::imported_macros::SourceModuleDeferredMacroInputs;
use crate::source_check::modules::{
    SourceModuleArtifact, SourceModuleCacheLimits, SourceModuleCheckLimits, SourceModuleIrLimits,
    SourceModuleSession,
};
use crate::{
    Budget, Engine, EngineAdmissionLimits, EngineExecutionLimits, EvaluationPresentation, KVMap,
    Name, OleanCheckLimits, OleanModuleInput, OleanWalkBudget, OleanWriteBudget, SourceCheckLimits,
    SourceModuleInput,
};
use fln_env::constants::ConstantInfo;
use fln_olean::ir::{IrDecl, IrModule, IrType};
use fln_olean::region::OleanView;
use fln_olean::source_extensions::{self, macros::MacroEntry};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

const STACK: usize = 128 * 1024 * 1024;
const PROVIDER: &str = r#"module
prelude
public import Init.Prelude
public meta import Init.Prelude
public section
namespace Exported
macro (name := twice) "twiceNative! " x:term : term => `(Nat.add $x $x)
macro (name := makeValue) "makeNative! " n:ident " := " x:term : command => `(abbrev $n:ident : Nat := $x)
scoped macro (name := scopedSucc) "scopedNative! " x:term : term => `(Nat.succ $x)
end Exported
"#;
const CONSUMER: &str = r#"module
prelude
public import Exported
public section
makeNative! generated := twiceNative! (6 : Nat)
theorem doubled : Eq generated 12 := Eq.refl generated
open scoped Exported
theorem scopedWorks : Eq (scopedNative! (8 : Nat)) 9 := Eq.refl 9
"#;

fn name(value: &str) -> Name {
    Name::from_components(value.split('.'))
}

fn owner(kind: &str) -> Name {
    name(&format!(
        "Exported._aux_Exported___macroRules_Exported_{kind}_1"
    ))
}

fn limits() -> SourceModuleCheckLimits {
    SourceModuleCheckLimits::new(SourceCheckLimits::new(EngineAdmissionLimits::new(
        Budget::for_stack_bytes(STACK),
    )))
}

fn load(artifacts: &[&SourceModuleArtifact], root: &Name) -> SourceOleanImport {
    let prelude = name("Init.Prelude");
    let mut inputs = vec![OleanModuleInput {
        name: &prelude,
        artifact: include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../fln-conformance/fixtures/tag_attributes/prelude.olean"
        )),
        server_artifact: Some(include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../fln-conformance/fixtures/tag_attributes/prelude.olean.server"
        ))),
        private_artifact: Some(include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../fln-conformance/fixtures/tag_attributes/prelude.olean.private"
        ))),
    }];
    inputs.extend(artifacts.iter().map(|artifact| {
        let companions = artifact.companions.as_ref().unwrap();
        OleanModuleInput {
            name: &artifact.name,
            artifact: &artifact.bytes,
            server_artifact: Some(&companions.server),
            private_artifact: Some(&companions.private),
        }
    }));
    Engine::builder()
        .build_empty()
        .import_olean_modules_for_source(
            &inputs,
            std::slice::from_ref(root),
            &KVMap::new(),
            SourceOleanImportLimits::new(OleanCheckLimits::new(
                32 << 20,
                Budget::for_stack_bytes(STACK),
            )),
        )
        .unwrap()
        .into_complete()
        .expect("both checkers admit every physical facet")
}

fn build() -> (SourceModuleArtifact, Vec<u8>, IrModule) {
    let base = load(&[], &name("Init.Prelude"));
    let mut session = SourceModuleSession::from_lean_imports(
        base,
        KVMap::new(),
        limits(),
        SourceModuleCacheLimits::default(),
    );
    let module = name("Exported");
    let built = session
        .compile(
            &[SourceModuleInput {
                name: &module,
                source: PROVIDER.as_bytes(),
            }],
            &module,
            OleanWriteBudget::default(),
        )
        .unwrap()
        .into_complete()
        .expect("source macros publish checked executable artifacts");
    assert_eq!(built.artifacts.len(), 1);
    let mut artifact = built.artifacts.into_iter().next().unwrap();
    let code = artifact
        .compile_ir(SourceModuleIrLimits::new(EngineExecutionLimits::new(
            Budget::for_stack_bytes(STACK),
        )))
        .unwrap()
        .into_complete()
        .expect("dedicated macro code reaches the standalone IR facet");
    let decoded = crate::decode_ir_artifact(&code.bytes, 32 << 20).unwrap();
    (artifact, code.bytes, decoded)
}

fn partition() -> VerifiedPartition {
    match std::env::var_os("FLN_REFERENCE_PARTITION") {
        Some(path) => {
            VerifiedPartition::from_pinned_tsv(&std::fs::read_to_string(path).unwrap()).unwrap()
        }
        None => {
            assert!(
                std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
                "pinned partition required"
            );
            // Ordinary unit runs still exercise real checked import receipts;
            // the required-reference lane additionally authenticates the census.
            VerifiedPartition::user_fixture()
        }
    }
}

fn macro_inputs(code: &IrModule) -> SourceModuleDeferredMacroInputs {
    SourceModuleDeferredMacroInputs {
        compilation: MacroCompilationInputs::new(
            vec![code.clone()],
            partition(),
            code.decls
                .iter()
                .map(|declaration| declaration.name().clone())
                .collect(),
        ),
        registry_limits: MacroRegistryLimits::default(),
        context: MacroContext {
            quotation_context: Name::anonymous(),
            current_macro_scope: 0,
            current_recursion_depth: 0,
            max_recursion_depth: 1000,
        },
        state: MacroState::default(),
        limits: MacroTreeLimits::default(),
    }
}

fn assert_metadata(artifact: &SourceModuleArtifact, code: &IrModule) {
    let expected: Vec<_> = ["twice", "makeValue", "scopedSucc"]
        .into_iter()
        .map(|kind| MacroEntry {
            key: name(&format!("Exported.{kind}")),
            declaration: owner(kind),
            scope: None,
        })
        .collect();
    let companions = artifact.companions.as_ref().unwrap();
    for bytes in [&artifact.bytes, &companions.server, &companions.private] {
        let blocks = OleanView::parse(bytes)
            .unwrap()
            .extension_payloads(OleanWalkBudget::default(), 32 << 20)
            .unwrap();
        assert_eq!(
            source_extensions::macros::decode(&blocks, Default::default()).unwrap(),
            expected
        );
        let metadata = source_extensions::decode(&blocks, Default::default()).unwrap();
        let embedded = fln_olean::ir::decode_ir(&blocks, Default::default()).unwrap();
        for row in &expected {
            assert!(metadata.meta.contains(&row.declaration));
            assert!(
                embedded
                    .decls
                    .iter()
                    .any(|decl| decl.name() == &row.declaration)
            );
        }
    }
    for row in expected {
        let declaration = code
            .decls
            .iter()
            .find(|decl| decl.name() == &row.declaration)
            .unwrap();
        let IrDecl::Function { params, result, .. } = declaration else {
            panic!("the exported macro must contain a complete body");
        };
        assert_eq!(params.len(), 3);
        assert_eq!(*result, IrType::Object);
    }
}

fn check_consumers(artifact: &SourceModuleArtifact, code: &IrModule) {
    let mut imported = load(&[artifact], &name("Exported"));
    imported
        .enable_imported_syntax(&[name("Exported")], ParserRegistryLimits::default())
        .unwrap();
    let before = imported.engine.logical_root(&KVMap::new());
    let consumer = name("Consumer");
    let checked = imported.check_source_modules_with_deferred_imported_macros(
        &[SourceModuleInput {
            name: &consumer,
            source: CONSUMER.as_bytes(),
        }],
        &consumer,
        &KVMap::new(),
        limits(),
        macro_inputs(code),
        None,
    );
    assert!(checked.states.is_some(), "{checked:?}");
    assert!(
        checked.completed_vm_usage.steps > 0,
        "physical imports must execute compiled macros"
    );
    let expected: BTreeSet<_> = [owner("twice"), owner("makeValue"), owner("scopedSucc")]
        .into_iter()
        .collect();
    assert_eq!(
        checked
            .attempts
            .iter()
            .map(|attempt| attempt.declaration.clone())
            .collect::<BTreeSet<_>>(),
        expected
    );
    assert!(
        checked
            .attempts
            .iter()
            .all(|attempt| attempt.vm_usage.is_some()),
        "no producer template snapshot can substitute for the exported code"
    );
    let checked = checked
        .outcome
        .into_complete()
        .unwrap()
        .expect("fresh imported macros prove both theorems");
    for theorem in ["doubled", "scopedWorks"] {
        assert!(matches!(
            checked.checked.engine.environment().find(&name(theorem)),
            Some(ConstantInfo::Thm(_))
        ));
    }
    let evaluation = format!("{CONSUMER}\n#eval generated\n#eval (scopedNative! (20 : Nat))\n");
    let executed = imported.execute_source_modules_with_deferred_imported_macros(
        &[SourceModuleInput {
            name: &consumer,
            source: evaluation.as_bytes(),
        }],
        &consumer,
        &KVMap::new(),
        SourceProgramLimits::new(EngineExecutionLimits::new(Budget::for_stack_bytes(STACK))),
        macro_inputs(code),
        None,
        EvaluationPresentation::Raw,
    );
    assert!(executed.states.is_some(), "{executed:?}");
    assert!(executed.completed_vm_usage.steps > 0);
    let executed = executed
        .outcome
        .into_complete()
        .unwrap()
        .expect("compiled source macros execute natively");
    let batch = &executed.modules.last().unwrap().commands.batch;
    let values: Vec<_> = batch
        .source_evaluation_indices
        .iter()
        .map(|index| crate::closed_vm_value(&batch.executions[*index].exit).unwrap())
        .collect();
    assert_eq!(
        values,
        [
            Some(crate::ClosedVmValue::Scalar(12)),
            Some(crate::ClosedVmValue::Scalar(21))
        ]
    );
    let bad =
        format!("{CONSUMER}\ntheorem falseResult : Eq (twiceNative! (6 : Nat)) 13 := Eq.refl 13\n");
    let refused = imported.check_source_modules_with_deferred_imported_macros(
        &[SourceModuleInput {
            name: &consumer,
            source: bad.as_bytes(),
        }],
        &consumer,
        &KVMap::new(),
        limits(),
        macro_inputs(code),
        None,
    );
    assert!(refused.states.is_none());
    assert!(refused.outcome.into_complete().unwrap().is_err());
    let unopened = CONSUMER.replace("open scoped Exported", "");
    let refused = imported.check_source_modules_with_deferred_imported_macros(
        &[SourceModuleInput {
            name: &consumer,
            source: unopened.as_bytes(),
        }],
        &consumer,
        &KVMap::new(),
        limits(),
        macro_inputs(code),
        None,
    );
    assert!(refused.states.is_none());
    assert!(refused.outcome.into_complete().unwrap().is_err());
    let mut exhausted = macro_inputs(code);
    exhausted.limits.dispatch.execution.vm.max_steps = 0;
    let stopped = imported.check_source_modules_with_deferred_imported_macros(
        &[SourceModuleInput {
            name: &consumer,
            source: CONSUMER.as_bytes(),
        }],
        &consumer,
        &KVMap::new(),
        limits(),
        exhausted,
        None,
    );
    assert!(stopped.states.is_none());
    assert!(
        matches!(stopped.outcome, crate::Outcome::Inconclusive(_)),
        "{stopped:?}"
    );
    assert_eq!(imported.engine.logical_root(&KVMap::new()), before);
}

#[test]
fn source_macros_publish_checked_code_and_execute_after_physical_reimport() {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            let (artifact, _, code) = build();
            assert_metadata(&artifact, &code);
            check_consumers(&artifact, &code);
        })
        .unwrap()
        .join()
        .unwrap();
}

fn reference() -> Option<PathBuf> {
    let Some(path) = std::env::var_os("FLN_REFERENCE_LEAN").map(PathBuf::from) else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "pinned Reference required"
        );
        return None;
    };
    let identity = Command::new(&path)
        .args(["--threads=1", "--githash"])
        .output()
        .unwrap();
    assert!(identity.status.success());
    assert_eq!(
        String::from_utf8_lossy(&identity.stdout).trim(),
        crate::OLEAN_PIN_COMMIT
    );
    Some(path)
}

fn run(reference: &Path, directory: &Path, file: &str, succeeds: bool) {
    let result = Command::new(reference)
        .current_dir(directory)
        .env("LEAN_PATH", directory)
        .args(["--threads=1", file])
        .output()
        .unwrap();
    std::fs::write(directory.join(format!("{file}.stdout")), &result.stdout).unwrap();
    std::fs::write(directory.join(format!("{file}.stderr")), &result.stderr).unwrap();
    assert_eq!(
        result.status.success(),
        succeeds,
        "{directory:?}: {}{}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
}

#[test]
fn live_reference_executes_native_exported_macro_artifacts() {
    let Some(reference) = reference() else {
        return;
    };
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let (artifact, ir, code) = build();
            assert_metadata(&artifact, &code);
            let unique = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos();
            let directory = std::env::var_os("FLN_IR_REFERENCE_ARTIFACTS")
                .map(PathBuf::from)
                .unwrap_or_else(std::env::temp_dir)
                .join(format!(
                    "source-macro-export-{}-{unique}",
                    std::process::id()
                ));
            std::fs::create_dir_all(&directory).unwrap();
            std::fs::write(directory.join("Exported.olean"), &artifact.bytes).unwrap();
            let companions = artifact.companions.as_ref().unwrap();
            std::fs::write(directory.join("Exported.olean.server"), &companions.server).unwrap();
            std::fs::write(
                directory.join("Exported.olean.private"),
                &companions.private,
            )
            .unwrap();
            std::fs::write(directory.join("Exported.ir"), ir).unwrap();
            std::fs::write(directory.join("NativeProvider.lean"), PROVIDER).unwrap();
            std::fs::write(directory.join("Consumer.lean"), CONSUMER).unwrap();
            run(&reference, &directory, "Consumer.lean", true);
            std::fs::write(
                directory.join("FalseConsumer.lean"),
                format!("{CONSUMER}\ntheorem falseResult : Eq (twiceNative! (6 : Nat)) 13 := Eq.refl 13\n"),
            )
            .unwrap();
            run(&reference, &directory, "FalseConsumer.lean", false);
            std::fs::write(
                directory.join("UnopenedConsumer.lean"),
                CONSUMER.replace("open scoped Exported", ""),
            )
            .unwrap();
            run(&reference, &directory, "UnopenedConsumer.lean", false);
        })
        .unwrap()
        .join()
        .unwrap();
}
