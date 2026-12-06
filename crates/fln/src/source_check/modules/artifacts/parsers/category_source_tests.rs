//! Real artifact receipts activate category syntax through the explicit source
//! macro door. The test-only execution policy authorizes no imported code: the
//! complete captured macro journals must be empty, and VM usage must stay zero.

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
    SourceModuleArtifact, SourceModuleCacheLimits, SourceModuleCheckLimits, SourceModuleSession,
};
use crate::{
    Budget, Engine, EngineAdmissionLimits, EngineExecutionLimits, EvaluationPresentation, KVMap,
    Name, OleanCheckLimits, OleanModuleInput, OleanWalkBudget, OleanWriteBudget, SourceCheckLimits,
    SourceModuleInput,
};
use fln_env::constants::ConstantInfo;
use fln_olean::region::OleanView;
use fln_olean::source_extensions::{self, parsers::ParserEntryKind};
use std::collections::BTreeSet;

const STACK: usize = 128 * 1024 * 1024;
const PRELUDE: &[u8] = include_bytes!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../fln-conformance/fixtures/tag_attributes/prelude.olean"
));
const PRELUDE_SERVER: &[u8] = include_bytes!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../fln-conformance/fixtures/tag_attributes/prelude.olean.server"
));
const PRELUDE_PRIVATE: &[u8] = include_bytes!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../fln-conformance/fixtures/tag_attributes/prelude.olean.private"
));

fn name(value: &str) -> Name {
    Name::from_components(value.split('.'))
}

fn limits() -> SourceModuleCheckLimits {
    SourceModuleCheckLimits::new(SourceCheckLimits::new(EngineAdmissionLimits::new(
        Budget::for_stack_bytes(STACK),
    )))
}

fn load(artifacts: &[SourceModuleArtifact], root: &Name) -> SourceOleanImport {
    let prelude = name("Init.Prelude");
    let mut inputs = vec![OleanModuleInput {
        name: &prelude,
        artifact: PRELUDE,
        server_artifact: Some(PRELUDE_SERVER),
        private_artifact: Some(PRELUDE_PRIVATE),
    }];
    inputs.extend(artifacts.iter().map(|artifact| {
        let parts = artifact.companions.as_ref().unwrap();
        OleanModuleInput {
            name: &artifact.name,
            artifact: &artifact.bytes,
            server_artifact: Some(&parts.server),
            private_artifact: Some(&parts.private),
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
        .expect("both seats admit the complete artifact closure")
}

fn macro_inputs() -> SourceModuleDeferredMacroInputs {
    SourceModuleDeferredMacroInputs {
        // This existing internal fixture policy avoids requiring the external
        // builtin census for a test with no imported macro registrations. The
        // SourceOleanImport APIs still prepare every captured journal; neither
        // an empty replacement registry nor unchecked owners are supplied.
        compilation: MacroCompilationInputs::new(
            Vec::new(),
            VerifiedPartition::user_fixture(),
            BTreeSet::new(),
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

#[test]
fn physical_category_receipts_check_consumers_and_publish_new_parsers() {
    std::thread::Builder::new().stack_size(STACK).spawn(|| {
        let base = load(&[], &name("Init.Prelude"));
        let mut session = SourceModuleSession::from_lean_imports(
            base, KVMap::new(), limits(), SourceModuleCacheLimits::default(),
        );
        let library = name("Library");
        let category_base = name("CategoryBase");
        let provider = [
            SourceModuleInput {
                name: &library,
                source: br#"module
prelude
public import CategoryBase
declare_syntax_cat artifactExpr
syntax (name := artifactAtom) "artifactAtom%" : artifactExpr
syntax (name := artifactWrapper) "artifactTerm% " artifactExpr : term
"#,
            },
            SourceModuleInput {
                name: &category_base,
                source: b"module\nprelude\npublic import Init.Prelude\npublic structure Lean.Parser.Category where\n",
            },
        ];
        let built = session.compile(&provider, &library, OleanWriteBudget::default())
            .unwrap().into_complete().expect("native category artifacts are complete");
        // Start from a new empty engine and only the three artifact facets.
        let mut imported = load(&built.artifacts, &library);
        let root_before = imported.engine.logical_root(&KVMap::new());
        for (_, blocks) in &imported.macro_journals {
            assert!(source_extensions::macros::decode(blocks, Default::default()).unwrap().is_empty(),
                "the fixture policy must not stand in for imported macro execution");
        }
        imported.enable_imported_syntax(&[library], ParserRegistryLimits::default()).unwrap();
        let consumer = name("FreshConsumer");
        let further = name("Further");
        let further_source = b"module\nprelude\npublic import Library\nsyntax (name := furtherAtom) \"furtherAtom%\" : artifactExpr\nsyntax (name := furtherWrapper) \"furtherCategory% \" artifactExpr : term\n";
        let init = name("Init");
        let checked = imported.check_source_modules_with_deferred_imported_macros(
            &[SourceModuleInput {
                name: &consumer,
                source: br#"module
public import Further
local macro_rules | `(furtherCategory% furtherAtom%) => `(61)
public theorem artifact_category_works : (furtherCategory% furtherAtom%) = 61 := by rfl
"#,
            }, SourceModuleInput {
                name: &further,
                source: further_source,
            }, SourceModuleInput {
                name: &init,
                source: b"prelude\nimport Init.Prelude\n",
            }],
            &consumer, &KVMap::new(), limits(), macro_inputs(), None,
        );
        assert!(checked.states.is_some(), "{checked:?}");
        assert_eq!(checked.completed_vm_usage.steps, 0);
        let checked = checked.outcome.into_complete().unwrap().expect("the imported syntax theorem is checked");
        assert!(matches!(checked.checked.engine.environment().find(&name("artifact_category_works")),
            Some(ConstantInfo::Thm(_))));
        assert!(matches!(checked.checked.engine.environment().find(&name("Lean.Parser.Category.artifactExpr")),
            Some(ConstantInfo::Axiom(_))), "the provider's marker body remains opaque");

        let evaluation = name("Evaluation");
        let executed = imported.execute_source_modules_with_deferred_imported_macros(
            &[SourceModuleInput {
                name: &evaluation,
                source: br#"module
public import Further
local macro_rules | `(furtherCategory% furtherAtom%) => `(61)
#eval (furtherCategory% furtherAtom%)
"#,
            }, SourceModuleInput {
                name: &further, source: further_source,
            }, SourceModuleInput {
                name: &init, source: b"prelude\nimport Init.Prelude\n",
            }],
            &evaluation, &KVMap::new(),
            SourceProgramLimits::new(EngineExecutionLimits::new(Budget::for_stack_bytes(STACK))),
            macro_inputs(), None, EvaluationPresentation::Raw,
        );
        assert!(executed.states.is_some(), "{executed:?}");
        assert_eq!(executed.completed_vm_usage.steps, 0);
        let executed = executed.outcome.into_complete().unwrap().expect("the mixed grammar executes through preflight and the command stream");
        let batch = &executed.modules.last().unwrap().commands.batch;
        let [index] = batch.source_evaluation_indices.as_slice() else {
            panic!("exactly one category expression is evaluated");
        };
        assert_eq!(crate::closed_vm_value(&batch.executions[*index].exit).unwrap(),
            Some(crate::ClosedVmValue::Scalar(61)));

        let publisher = name("Publisher");
        let built = imported.compile_source_modules_with_deferred_imported_macros(
            &[SourceModuleInput {
                name: &publisher,
                source: b"module\nprelude\npublic import Further\nsyntax (name := chainedWrapper) \"chainedCategory% \" artifactExpr : term\n",
            }, SourceModuleInput {
                name: &further,
                source: further_source,
            }],
            &publisher, &KVMap::new(), limits(), macro_inputs(), OleanWriteBudget::default(), None,
        );
        assert!(built.states.is_some(), "{built:?}");
        assert_eq!(built.completed_vm_usage.steps, 0);
        let built = built.outcome.into_complete().unwrap().expect("physical provenance supports new parser artifacts");
        assert_eq!(built.artifacts.len(), 2);
        for (artifact, expected_module, expected_parser) in [
            (&built.artifacts[0], &further, "furtherWrapper"),
            (&built.artifacts[1], &publisher, "chainedWrapper"),
        ] {
            assert_eq!(&artifact.name, expected_module);
            let blocks = OleanView::parse(&artifact.bytes).unwrap()
                .extension_payloads(OleanWalkBudget::default(), 16 << 20).unwrap();
            let parsers = source_extensions::parsers::decode(&blocks, Default::default()).unwrap();
            assert!(parsers.entries.iter().any(|row| matches!(&row.kind,
                ParserEntryKind::Parser { declaration, .. } if *declaration == name(expected_parser))));
            assert!(!parsers.entries.iter().any(|row| matches!(row.kind, ParserEntryKind::Category { .. })),
                "imported category registrations are not republished as owned declarations");
            assert!(source_extensions::decode_parser_attribute_entries(&blocks, Default::default()).unwrap().is_empty());
        }
        assert!(crate::source_check::grammar::SourceGrammar::for_engine(
            &built.checked.checked.engine, Some(&name("Unselected")), true,
        ).is_err(), "the same admitted interfaces cannot authorize native replay without the physical receipt");

        let private = name("PrivateCategory");
        let refused = imported.compile_source_modules_with_deferred_imported_macros(
            &[SourceModuleInput {
                name: &private,
                source: b"module\nprelude\npublic import CategoryBase\nimport Library\nsyntax (name := leakedCategory) \"leakedCategory% \" artifactExpr : term\n",
            }],
            &private, &KVMap::new(), limits(), macro_inputs(), OleanWriteBudget::default(), None,
        );
        assert!(refused.states.is_none());
        assert_eq!(refused.completed_vm_usage.steps, 0);
        let error = refused.outcome.into_complete().unwrap()
            .expect_err("private category imports cannot authorize public parser publication");
        assert_eq!(error.disposition(), ("capability", false, 5), "{error:?}");
        assert_eq!(imported.engine.logical_root(&KVMap::new()), root_before);
    }).unwrap().join().unwrap();
}
