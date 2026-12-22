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
use crate::source_check::modules::{
    SourceModuleArtifact, SourceModuleBuildError, SourceModuleCacheLimits, SourceModuleCheckError,
    SourceModuleCheckLimits, SourceModuleDeferredMacroInputs, SourceModuleIrLimits,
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

#[path = "macro_source_tests/direct_sequences.rs"]
mod direct_sequences;
#[path = "macro_source_tests/fixed_tail_sequences.rs"]
mod fixed_tail_sequences;
#[path = "macro_source_tests/mixed_kinds.rs"]
mod mixed_kinds;
#[path = "macro_source_tests/physical_keys.rs"]
mod physical_keys;

const STACK: usize = 128 * 1024 * 1024;
const PRELUDE_ONLY_QUOTATION: &str = r#"module
prelude
public import Init.Prelude
public meta import Init.Prelude
public section
macro (name := missingKindCoercion) "missingKindCoercion!" : term => `(7)
"#;
const PIN_REFUSED_LITERAL_GUARD: &str = r#"module
prelude
public import Init.Notation
public meta import Init.Notation
public section
syntax (name := quotedProbe) "quotedProbe! " term : term
macro_rules
  | `(quotedProbe! 3) => `(11)
  | `(quotedProbe! $_x:num) => `(22)
  | `(quotedProbe! $_x) => `(33)
"#;
const UNSUPPORTED_OPTIONAL_SEQUENCE: &str = r#"module
prelude
public import Init.Notation
public meta import Init.Notation
public section
syntax (name := sequenceTarget) "sequenceTarget![" term,* "]" : term
macro (name := directSequence) "directSequence![" xs:term,* "]" tag:optional("tag") : term => `(sequenceTarget![$xs,*])
"#;
const PROVIDER: &str = r#"module
prelude
public import Init.Notation
public meta import Init.Notation
public section
namespace Exported
macro (name := twice) "twiceNative! " x:term : term => `(Nat.add $x $x)
macro (name := makeValue) "makeNative! " n:ident " := " x:term : command => `(abbrev $n:ident : Nat := $x)
scoped macro (name := scopedSucc) "scopedNative! " x:term : term => `(Nat.succ $x)
syntax (name := ordered) "orderedNative! " term : term
macro_rules | `(orderedNative! $x) => `(Nat.add $x 1)
macro_rules | `(orderedNative! $x) => `(Nat.add $x 3)
macro_rules | `(orderedNative! $_x) => Lean.Macro.throwUnsupported
syntax (name := ruleScoped) "ruleScoped! " term : term
scoped macro_rules | `(ruleScoped! $x) => `(Nat.succ $x)
syntax (name := makeRule) "makeRule! " ident " := " term : command
macro_rules | `(command| makeRule! $n := $x) => `(command| abbrev $n:ident : Nat := $x)
syntax (name := guarded) "guardedNative! " term : term
macro_rules
  | `(guardedNative! $_x:num) => `(11)
  | `(guardedNative! $_x:term) => `(22)
syntax (name := skip) "skipNative! " term : term
macro_rules | `(skipNative! $_x) => `(40)
macro_rules
  | `(skipNative! $_x:num) => Lean.Macro.throwUnsupported
  | `(skipNative! $_x:term) => `(33)
syntax (name := scopedGuarded) "scopedGuarded! " term : term
scoped macro_rules
  | `(scopedGuarded! $_x:num) => `(11)
  | `(scopedGuarded! $_x:term) => `(22)
syntax (name := guardedCommand) "guardedCommand! " term:max " => " ident : command
macro_rules
  | `(command| guardedCommand! $_x:ident => $n) => `(command| abbrev $n:ident : Nat := 11)
  | `(command| guardedCommand! $_x => $n) => `(command| abbrev $n:ident : Nat := 22)
syntax (name := nested) "nestedNative! " term : term
macro_rules
  | `(nestedNative! ((3))) => `(11)
  | `(nestedNative! (($x))) => `(Nat.succ $x)
  | `(nestedNative! (Nat.zero)) => `(22)
  | `(nestedNative! ($x)) => `(Nat.succ $x)
  | `(nestedNative! $_x) => `(33)
syntax (name := nestedGuard) "nestedGuardNative! " term : term
macro_rules
  | `(nestedGuardNative! (($_x:num))) => `(77)
  | `(nestedGuardNative! $_x) => `(88)
syntax (name := literal) "literalNative! " term : term
macro_rules
  | `(literalNative! "β") => `(44)
  | `(literalNative! 'λ') => `(55)
  | `(literalNative! $_x) => `(66)
syntax (name := nullShape) "nullNative!" ("with " term)? : term
macro_rules
  | `(nullNative! with $x) => `(Nat.succ $x)
  | `(nullNative!) => `(99)
syntax (name := manyRead) "manyRead![" term:max* "]" : term
macro_rules
  | `(manyRead![$x $y]) => `(Nat.add $x $y)
  | `(manyRead![]) => `(0)
  | `(manyRead![$_xs*]) => `(7)
syntax (name := manyForward) "manyForward![" term:max* "]" : term
macro_rules | `(manyForward![$xs*]) => `(manyRead![$xs*])
syntax (name := sepRead) "sepRead![" term,* "]" : term
macro_rules
  | `(sepRead![$x, $y]) => `(Nat.add $x $y)
  | `(sepRead![]) => `(0)
  | `(sepRead![$_xs,*]) => `(7)
syntax (name := sepForward) "sepForward![" term,* "]" : term
macro_rules | `(sepForward![$xs,*]) => `(sepRead![$xs,*])
syntax (name := nestedForward) "nestedForward! " term:max : term
macro_rules
  | `(nestedForward! (sepForward![$xs,*])) => `(sepRead![$xs,*])
  | `(nestedForward! $_other) => `(99)
syntax (name := hygieneForward) "hygieneForward![" term,* "]" : term
macro_rules | `(hygieneForward![$xs,*]) => `(let x := 99; sepRead![$xs,*])
syntax (name := scopedForward) "scopedForward![" term,* "]" : term
scoped macro_rules | `(scopedForward![$xs,*]) => `(sepRead![$xs,*])
end Exported
"#;
const CONSUMER: &str = r#"module
prelude
public import Exported
public section
makeNative! generated := twiceNative! (6 : Nat)
theorem doubled : Eq generated 12 := Eq.refl generated
makeRule! generatedRule := orderedNative! (9 : Nat)
theorem registrationOrder : Eq generatedRule 12 := Eq.refl generatedRule
theorem guardedLiteral : Eq (guardedNative! 7) 11 := Eq.refl 11
theorem guardedFallback : Eq (guardedNative! Nat.zero) 22 := Eq.refl 22
theorem matchedUnsupported : Eq (skipNative! 7) 40 := Eq.refl 40
theorem mismatchedContinues : Eq (skipNative! Nat.zero) 33 := Eq.refl 33
guardedCommand! Nat.zero => guardedIdent
guardedCommand! 7 => guardedNumeral
theorem commandGuard : Eq guardedIdent 11 := Eq.refl 11
theorem commandFallback : Eq guardedNumeral 22 := Eq.refl 22
theorem nestedLiteral : Eq (nestedNative! ((3))) 11 := Eq.refl 11
theorem nestedGuard : Eq (nestedGuardNative! ((4))) 77 := Eq.refl 77
theorem nestedGuardFallback : Eq (nestedGuardNative! ((Nat.zero))) 88 := Eq.refl 88
theorem nestedCapture : Eq (nestedNative! ((Nat.zero))) 1 := Eq.refl 1
theorem nestedIdentifier : Eq (nestedNative! (Nat.zero)) 22 := Eq.refl 22
theorem nestedScalar : Eq (nestedNative! (7)) 8 := Eq.refl 8
theorem nestedFallback : Eq (nestedNative! Nat.zero) 33 := Eq.refl 33
theorem stringPattern : Eq (literalNative! "β") 44 := Eq.refl 44
theorem charPattern : Eq (literalNative! 'λ') 55 := Eq.refl 55
theorem literalFallback : Eq (literalNative! "other") 66 := Eq.refl 66
theorem nullShapePattern : Eq (nullNative! with 8) 9 := Eq.refl 9
theorem nullEmptyPattern : Eq (nullNative!) 99 := Eq.refl 99
theorem manyEmpty : Eq (manyForward![]) 0 := Eq.refl 0
theorem manyTwo : Eq (manyForward![4 2]) 6 := Eq.refl 6
theorem manyOne : Eq (manyForward![4]) 7 := Eq.refl 7
theorem sepEmpty : Eq (sepForward![]) 0 := Eq.refl 0
theorem sepTwo : Eq (sepForward![4, 2]) 6 := Eq.refl 6
theorem sepOne : Eq (sepForward![4]) 7 := Eq.refl 7
theorem nestedRepeated : Eq (nestedForward! (sepForward![4, 2])) 6 := Eq.refl 6
theorem nestedRepeatedFallback : Eq (nestedForward! (8)) 99 := Eq.refl 99
theorem repeatedCallerScope (x : Nat) : Eq (hygieneForward![x, 2]) (Nat.add x 2) := Eq.refl (Nat.add x 2)
open scoped Exported
theorem scopedWorks : Eq (scopedNative! (8 : Nat)) 9 := Eq.refl 9
theorem scopedRuleWorks : Eq (ruleScoped! (8 : Nat)) 9 := Eq.refl 9
theorem scopedGuard : Eq (scopedGuarded! 7) 11 := Eq.refl 11
theorem scopedFallback : Eq (scopedGuarded! Nat.zero) 22 := Eq.refl 22
theorem scopedRepeated : Eq (scopedForward![4, 2]) 6 := Eq.refl 6
"#;
const UNOPENED_REPEATED: &str = r#"module
prelude
public import Exported
public section
theorem unopenedRepeated : Eq (scopedForward![4, 2]) 6 := Eq.refl 6
"#;
const UNOPENED_RULE: &str = r#"module
prelude
public import Exported
public section
theorem unopenedRule : Eq (ruleScoped! (8 : Nat)) 9 := Eq.refl 9
"#;
const UNOPENED_GUARDED: &str = r#"module
prelude
public import Exported
public section
theorem unopenedGuarded : Eq (scopedGuarded! 7) 11 := Eq.refl 11
"#;

fn name(value: &str) -> Name {
    Name::from_components(value.split('.'))
}

fn owner(kind: &str) -> Name {
    owner_index(kind, 1)
}

fn owner_index(kind: &str, index: usize) -> Name {
    name(&format!(
        "Exported._aux_Exported___macroRules_Exported_{kind}_{index}"
    ))
}

fn notation_fixture() -> Option<PathBuf> {
    let library = std::env::var_os("FLN_REFERENCE_LIB").map(PathBuf::from);
    if library.is_none() {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "exact pinned Notation fixture required for quotation elaboration"
        );
        eprintln!("SKIP: set FLN_REFERENCE_LIB for physical quotation execution");
    }
    library
}

fn limits() -> SourceModuleCheckLimits {
    SourceModuleCheckLimits::new(SourceCheckLimits::new(EngineAdmissionLimits::new(
        Budget::for_stack_bytes(STACK),
    )))
}

fn load(artifacts: &[&SourceModuleArtifact], root: &Name) -> SourceOleanImport {
    let prelude = name("Init.Prelude");
    let notation_parts = if root == &prelude {
        Vec::new()
    } else {
        let library = notation_fixture().expect("quotation fixture was selected");
        ["Init.Coe", "Init.Notation"]
            .into_iter()
            .map(|module| {
                let base = library.join(module.replace('.', "/"));
                (
                    name(module),
                    [
                        std::fs::read(base.with_extension("olean")).unwrap(),
                        std::fs::read(base.with_extension("olean.server")).unwrap(),
                        std::fs::read(base.with_extension("olean.private")).unwrap(),
                    ],
                )
            })
            .collect::<Vec<_>>()
    };
    let mut inputs = vec![OleanModuleInput {
        name: &prelude,
        artifact: include_bytes!(
            "../../../../../../fln-conformance/fixtures/tag_attributes/prelude.olean"
        ),
        server_artifact: Some(include_bytes!(
            "../../../../../../fln-conformance/fixtures/tag_attributes/prelude.olean.server"
        )),
        private_artifact: Some(include_bytes!(
            "../../../../../../fln-conformance/fixtures/tag_attributes/prelude.olean.private"
        )),
    }];
    inputs.extend(
        notation_parts
            .iter()
            .map(|(module, parts)| OleanModuleInput {
                name: module,
                artifact: &parts[0],
                server_artifact: Some(&parts[1]),
                private_artifact: Some(&parts[2]),
            }),
    );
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
    build_source(PROVIDER)
}

fn build_source(source: &str) -> (SourceModuleArtifact, Vec<u8>, IrModule) {
    let base = load(&[], &name("Init.Notation"));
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
                source: source.as_bytes(),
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
            super::macro_fixture_partition()
        }
    }
}

fn macro_inputs(code: &IrModule) -> SourceModuleDeferredMacroInputs {
    macro_module_inputs(std::slice::from_ref(code))
}

fn macro_module_inputs(code: &[IrModule]) -> SourceModuleDeferredMacroInputs {
    SourceModuleDeferredMacroInputs {
        compilation: MacroCompilationInputs::new(
            code.to_vec(),
            partition(),
            code.iter()
                .flat_map(|module| &module.decls)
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
    let mut expected: Vec<_> = ["twice", "makeValue", "scopedSucc"]
        .into_iter()
        .map(|kind| MacroEntry {
            key: name(&format!("Exported.{kind}")),
            declaration: owner(kind),
            scope: None,
        })
        .collect();
    expected.extend((1..=3).map(|index| MacroEntry {
        key: name("Exported.ordered"),
        declaration: owner_index("ordered", index),
        scope: None,
    }));
    expected.push(MacroEntry {
        key: name("Exported.ruleScoped"),
        declaration: owner("ruleScoped"),
        scope: Some(name("Exported")),
    });
    expected.push(MacroEntry {
        key: name("Exported.makeRule"),
        declaration: owner("makeRule"),
        scope: None,
    });
    expected.push(MacroEntry {
        key: name("Exported.guarded"),
        declaration: owner("guarded"),
        scope: None,
    });
    expected.extend((1..=2).map(|index| MacroEntry {
        key: name("Exported.skip"),
        declaration: owner_index("skip", index),
        scope: None,
    }));
    expected.push(MacroEntry {
        key: name("Exported.scopedGuarded"),
        declaration: owner("scopedGuarded"),
        scope: Some(name("Exported")),
    });
    expected.push(MacroEntry {
        key: name("Exported.guardedCommand"),
        declaration: owner("guardedCommand"),
        scope: None,
    });
    expected.extend(
        [
            "nested",
            "nestedGuard",
            "literal",
            "nullShape",
            "manyRead",
            "manyForward",
            "sepRead",
            "sepForward",
            "nestedForward",
            "hygieneForward",
        ]
        .into_iter()
        .map(|kind| MacroEntry {
            key: name(&format!("Exported.{kind}")),
            declaration: owner(kind),
            scope: None,
        }),
    );
    expected.push(MacroEntry {
        key: name("Exported.scopedForward"),
        declaration: owner("scopedForward"),
        scope: Some(name("Exported")),
    });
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
    let expected: BTreeSet<_> = [
        owner("twice"),
        owner("makeValue"),
        owner("scopedSucc"),
        owner_index("ordered", 2),
        owner_index("ordered", 3),
        owner("ruleScoped"),
        owner("makeRule"),
        owner("guarded"),
        owner_index("skip", 1),
        owner_index("skip", 2),
        owner("scopedGuarded"),
        owner("guardedCommand"),
        owner("nested"),
        owner("nestedGuard"),
        owner("literal"),
        owner("nullShape"),
        owner("manyRead"),
        owner("manyForward"),
        owner("sepRead"),
        owner("sepForward"),
        owner("nestedForward"),
        owner("hygieneForward"),
        owner("scopedForward"),
    ]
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
        .expect("fresh imported macros prove every consumer theorem");
    for theorem in [
        "doubled",
        "registrationOrder",
        "guardedLiteral",
        "guardedFallback",
        "matchedUnsupported",
        "mismatchedContinues",
        "commandGuard",
        "commandFallback",
        "nestedLiteral",
        "nestedGuard",
        "nestedGuardFallback",
        "nestedCapture",
        "nestedIdentifier",
        "nestedScalar",
        "nestedFallback",
        "stringPattern",
        "charPattern",
        "literalFallback",
        "nullShapePattern",
        "nullEmptyPattern",
        "manyEmpty",
        "manyTwo",
        "manyOne",
        "sepEmpty",
        "sepTwo",
        "sepOne",
        "nestedRepeated",
        "nestedRepeatedFallback",
        "repeatedCallerScope",
        "scopedWorks",
        "scopedRuleWorks",
        "scopedGuard",
        "scopedFallback",
        "scopedRepeated",
    ] {
        assert!(matches!(
            checked.checked.engine.environment().find(&name(theorem)),
            Some(ConstantInfo::Thm(_))
        ));
    }
    let evaluation = format!(
        "{CONSUMER}\n#eval generated\n#eval (scopedNative! (20 : Nat))\n#eval generatedRule\n#eval (ruleScoped! (30 : Nat))\n#eval (guardedNative! 7)\n#eval (guardedNative! Nat.zero)\n#eval (skipNative! 7)\n#eval (skipNative! Nat.zero)\n#eval guardedIdent\n#eval guardedNumeral\n#eval (nestedNative! ((3)))\n#eval (nestedGuardNative! ((4)))\n#eval (nestedNative! ((Nat.zero)))\n#eval (nestedNative! (Nat.zero))\n#eval (nestedNative! (7))\n#eval (literalNative! \"β\")\n#eval (literalNative! 'λ')\n#eval (literalNative! \"other\")\n#eval (nullNative! with 8)\n#eval (manyForward![])\n#eval (manyForward![4 2])\n#eval (manyForward![4])\n#eval (sepForward![])\n#eval (sepForward![4, 2])\n#eval (sepForward![4])\n#eval (nestedForward! (sepForward![4, 2]))\n#eval (hygieneForward![4, 2])\n#eval (scopedForward![4, 2])\n"
    );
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
            Some(crate::ClosedVmValue::Scalar(21)),
            Some(crate::ClosedVmValue::Scalar(12)),
            Some(crate::ClosedVmValue::Scalar(31)),
            Some(crate::ClosedVmValue::Scalar(11)),
            Some(crate::ClosedVmValue::Scalar(22)),
            Some(crate::ClosedVmValue::Scalar(40)),
            Some(crate::ClosedVmValue::Scalar(33)),
            Some(crate::ClosedVmValue::Scalar(11)),
            Some(crate::ClosedVmValue::Scalar(22)),
            Some(crate::ClosedVmValue::Scalar(11)),
            Some(crate::ClosedVmValue::Scalar(77)),
            Some(crate::ClosedVmValue::Scalar(1)),
            Some(crate::ClosedVmValue::Scalar(22)),
            Some(crate::ClosedVmValue::Scalar(8)),
            Some(crate::ClosedVmValue::Scalar(44)),
            Some(crate::ClosedVmValue::Scalar(55)),
            Some(crate::ClosedVmValue::Scalar(66)),
            Some(crate::ClosedVmValue::Scalar(9)),
            Some(crate::ClosedVmValue::Scalar(0)),
            Some(crate::ClosedVmValue::Scalar(6)),
            Some(crate::ClosedVmValue::Scalar(7)),
            Some(crate::ClosedVmValue::Scalar(0)),
            Some(crate::ClosedVmValue::Scalar(6)),
            Some(crate::ClosedVmValue::Scalar(7)),
            Some(crate::ClosedVmValue::Scalar(6)),
            Some(crate::ClosedVmValue::Scalar(6)),
            Some(crate::ClosedVmValue::Scalar(6)),
        ]
    );
    for source in [
        format!("{CONSUMER}\ntheorem falseResult : Eq (twiceNative! (6 : Nat)) 13 := Eq.refl 13\n"),
        format!(
            "{CONSUMER}\ntheorem wrongOrder : Eq (orderedNative! (9 : Nat)) 10 := Eq.refl 10\n"
        ),
        format!("{CONSUMER}\ntheorem wrongGuard : Eq (guardedNative! Nat.zero) 11 := Eq.refl 11\n"),
        format!(
            "{CONSUMER}\ntheorem wrongClauseContinuation : Eq (skipNative! 7) 33 := Eq.refl 33\n"
        ),
        format!(
            "{CONSUMER}\ntheorem wrongNestedLiteral : Eq (nestedNative! ((4))) 11 := Eq.refl 11\n"
        ),
        format!(
            "{CONSUMER}\ntheorem wrongNestedIdentifier : Eq (nestedNative! (Nat.zero)) 1 := Eq.refl 1\n"
        ),
        format!(
            "{CONSUMER}\ntheorem wrongStringLiteral : Eq (literalNative! \"other\") 44 := Eq.refl 44\n"
        ),
        format!("{CONSUMER}\ntheorem wrongRepeated : Eq (sepForward![4, 2]) 7 := Eq.refl 7\n"),
        CONSUMER.replace("open scoped Exported", ""),
        UNOPENED_RULE.to_owned(),
        UNOPENED_GUARDED.to_owned(),
        UNOPENED_REPEATED.to_owned(),
    ] {
        let refused = imported.check_source_modules_with_deferred_imported_macros(
            &[SourceModuleInput {
                name: &consumer,
                source: source.as_bytes(),
            }],
            &consumer,
            &KVMap::new(),
            limits(),
            macro_inputs(code),
            None,
        );
        assert!(refused.states.is_none(), "{source}\n{refused:?}");
        assert!(
            refused.outcome.into_complete().unwrap().is_err(),
            "{source}"
        );
    }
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
fn source_macro_artifacts_refuse_quotation_without_the_source_kind_coercion() {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            let base = load(&[], &name("Init.Prelude"));
            let engine = base.engine.clone();
            let before = engine.logical_root(&KVMap::new());
            let mut session = SourceModuleSession::from_lean_imports(
                base,
                KVMap::new(),
                limits(),
                SourceModuleCacheLimits::default(),
            );
            let module = name("PreludeOnlyQuotation");
            let refused = session.compile(
                &[SourceModuleInput {
                    name: &module,
                    source: PRELUDE_ONLY_QUOTATION.as_bytes(),
                }],
                &module,
                OleanWriteBudget::default(),
            );
            assert!(
                matches!(
                    refused,
                    Err(SourceModuleBuildError::Check(SourceModuleCheckError::Source { .. }))
                        | Err(SourceModuleBuildError::Check(SourceModuleCheckError::Replay { .. }))
                ),
                "a quotation must elaborate its source kind conversion before publication: {refused:?}"
            );
            assert_eq!(session.retained_modules(), 0);
            assert_eq!(session.retained_source_bytes(), 0);
            assert_eq!(engine.logical_root(&KVMap::new()), before);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn module_notation_executes_after_physical_reimport() {
    if notation_fixture().is_none() {
        return;
    }
    const PROVIDER: &str = r#"module
prelude
public import Init.Notation
public meta import Init.Notation
public section
@[inherit_doc] infixr:66 (name := rightSub) " <->> " => Nat.sub
infixl:66 (name := leftSub) " <<-> " => Nat.sub
infix:50 (name := plainSub) " <--> " => Nat.sub
prefix:75 (name := before) "+++" => Nat.succ
postfix:90 (name := after) "+++" => Nat.succ
@[inherit_doc] notation:64 (name := reverseSub) a:65 " <~> " b:65 => Nat.sub b a
notation:64 (name := nextReverseSub) a:65 " <~~> " b:65 => +++ (a <~> b)
"#;
    const USE: &str = r#"module
prelude
public import Exported
public meta import Exported
public section
theorem rightOk : Eq (9 <->> 5 <->> 2) 6 := rfl
theorem leftOk : Eq (9 <<-> 5 <<-> 2) 2 := rfl
theorem plainOk : Eq (9 <--> 2) 7 := rfl
theorem nestedOk : Eq (+++ (2 +++)) 4 := rfl
theorem reverseOk : Eq (2 <~> 9) 7 := rfl
theorem composedOk : Eq (2 <~~> 9) 8 := rfl
theorem appOk : Eq (Nat.pred 0 +++) 1 := rfl
"#;
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            let (artifact, ir, code) = build_source(PROVIDER);
            let mut imported = load(&[&artifact], &name("Exported"));
            imported
                .enable_imported_syntax(&[name("Exported")], ParserRegistryLimits::default())
                .unwrap();
            let consumer = name("Consumer");
            let checked = imported.check_source_modules_with_deferred_imported_macros(
                &[SourceModuleInput {
                    name: &consumer,
                    source: USE.as_bytes(),
                }],
                &consumer,
                &KVMap::new(),
                limits(),
                macro_inputs(&code),
                None,
            );
            assert!(checked.states.is_some(), "{checked:?}");
            assert!(checked.completed_vm_usage.steps > 0);
            if let Some(lean) = reference() {
                let directory = reference_directory();
                write_artifact(&directory, &artifact, &ir);
                std::fs::write(directory.join("Consumer.lean"), USE).unwrap();
                run(&lean, &directory, "Consumer.lean", true);
                std::fs::write(
                    directory.join("Wrong.lean"),
                    format!("{USE}theorem wrong : Eq (9 <->> 5 <->> 2) 2 := rfl\n"),
                )
                .unwrap();
                run(&lean, &directory, "Wrong.lean", false);
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn scoped_quotation_executes_after_physical_reimport() {
    if notation_fixture().is_none() {
        return;
    }
    const PROVIDER: &str = r#"module
prelude
public import Init.Notation
public meta import Init.Notation
public section
@[inherit_doc Nat.succ] syntax (name := refSucc) "refSucc! " term : term
@[inherit_doc Nat.succ] macro_rules
  | `(refSucc! $x) => do
    let q ← Lean.withRef x `(Nat.succ $x)
    `(Nat.succ $q)
syntax (name := refToken) "refToken! " term : term
macro_rules
  | `(refToken!%$tk $x) => `((fun _%$tk => Nat.succ $x) (0 : Nat))
syntax (name := chooseMatch) "chooseMatch! " term " for! " term " take! " term " else! " term : term
macro_rules
  | `(chooseMatch! $pat for! $d take! $t else! $e) =>
    `(match $d:term with | $pat => $t | _ => $e)
syntax (name := ifPresent) "ifPresent! " term : term
macro_rules
  | `(ifPresent! $x) => if x.raw.isMissing then `(0) else `(Nat.succ $x)
"#;
    const USE: &str = r#"module
prelude
public import Exported
public meta import Exported
public section
theorem result : Eq (refSucc! (40 : Nat)) 42 := rfl
theorem fromToken : Eq (refToken! (40 : Nat)) 41 := rfl
theorem hit : Eq (chooseMatch! Nat.succ n for! (3 : Nat) take! n else! 10) 2 := rfl
theorem miss : Eq (chooseMatch! Nat.succ n for! (0 : Nat) take! n else! 10) 10 := rfl
theorem present : Eq (ifPresent! (41 : Nat)) 42 := rfl
"#;
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            let (artifact, ir, code) = build_source(PROVIDER);
            let mut imported = load(&[&artifact], &name("Exported"));
            imported
                .enable_imported_syntax(&[name("Exported")], ParserRegistryLimits::default())
                .unwrap();
            let consumer = name("Consumer");
            let check = |source: &str| {
                imported.check_source_modules_with_deferred_imported_macros(
                    &[SourceModuleInput {
                        name: &consumer,
                        source: source.as_bytes(),
                    }],
                    &consumer,
                    &KVMap::new(),
                    limits(),
                    macro_inputs(&code),
                    None,
                )
            };
            let checked = check(USE);
            assert!(checked.states.is_some(), "{checked:?}");
            assert!(checked.completed_vm_usage.steps > 0);
            let wrong = USE.replacen("42 :=", "41 :=", 1);
            let refused = check(&wrong);
            assert!(refused.states.is_none(), "{refused:?}");
            assert!(refused.completed_vm_usage.steps > 0);
            let wrong_branch = USE.replace("41 : Nat)) 42", "41 : Nat)) 0");
            let refused = check(&wrong_branch);
            assert!(refused.states.is_none(), "{refused:?}");
            assert!(refused.completed_vm_usage.steps > 0);
            if let Some(lean) = reference() {
                let directory = reference_directory();
                write_artifact(&directory, &artifact, &ir);
                for (file, source, accepted) in [
                    ("Provider.lean", PROVIDER, true),
                    ("Consumer.lean", USE, true),
                    ("Wrong.lean", &wrong, false),
                    ("WrongBranch.lean", &wrong_branch, false),
                ] {
                    std::fs::write(directory.join(file), source).unwrap();
                    run(&lean, &directory, file, accepted);
                }
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn source_macros_publish_checked_code_and_execute_after_physical_reimport() {
    if notation_fixture().is_none() {
        return;
    }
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

#[test]
fn legacy_source_replays_the_checked_macro_from_a_module_with_public_imports() {
    if notation_fixture().is_none() {
        return;
    }
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            let provider = name("Double");
            let consumer = name("Expanded");
            let mut session = SourceModuleSession::from_lean_imports(
                load(&[], &name("Init.Notation")),
                KVMap::new(),
                limits(),
                SourceModuleCacheLimits::default(),
            );
            let compile = |session: &mut SourceModuleSession, source: &[u8]| {
                session.compile(
                    &[
                        SourceModuleInput {
                            name: &provider,
                            source: br#"module
prelude
public import Init.Notation
public meta import Init.Notation
public section
macro (name := twice) "twiceNative! " x:term : term => `(Nat.add $x $x)
"#,
                        },
                        SourceModuleInput {
                            name: &consumer,
                            source,
                        },
                    ],
                    &consumer,
                    OleanWriteBudget::default(),
                )
            };
            // Legacy imports expose more definitions from Init.Notation than
            // the producer saw when deriving its regular reducibility hint.
            let source = b"prelude\nimport Double\ndef answer : Nat := twiceNative! 21\n\
                theorem exactAnswer : Eq answer 42 := Eq.refl answer\n";
            let first = compile(&mut session, source)
                .unwrap()
                .into_complete()
                .unwrap();
            assert_eq!(first.artifacts.len(), 2);
            assert!(first.artifacts[0].companions.is_some());
            assert_eq!(first.artifacts[1].name, consumer);
            assert!(first.artifacts[1].companions.is_none());
            let wrong =
                b"prelude\nimport Double\ntheorem wrong : Eq (twiceNative! 21) 41 := Eq.refl 41\n";
            assert!(compile(&mut session, wrong).is_err());
            let retry = compile(&mut session, source)
                .unwrap()
                .into_complete()
                .unwrap();
            assert_eq!(first.artifacts[1].bytes, retry.artifacts[1].bytes);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn cross_module_macro_rules_replay_and_execute_after_physical_reimport() {
    if notation_fixture().is_none() {
        return;
    }
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            let shared = name("Shared");
            let rules = name("Rules");
            let consumer = name("Consumer");
            let inputs = [
                SourceModuleInput {
                    name: &shared,
                    source: br#"module
prelude
public import Init.Notation
public meta import Init.Notation
public section
namespace Shared
syntax (name := choice) "sharedChoice! " term : term
macro_rules | `(sharedChoice! $_x) => `(10)
end Shared
"#,
                },
                SourceModuleInput {
                    name: &rules,
                    source: br#"module
prelude
public import Shared
public section
macro_rules | `(sharedChoice! $_x:num) => `(20)
"#,
                },
                SourceModuleInput {
                    name: &consumer,
                    source: br#"module
prelude
public import Rules
public section
theorem overrideWorks : Eq (sharedChoice! 7) 20 := Eq.refl 20
theorem inheritedFallback : Eq (sharedChoice! Nat.zero) 10 := Eq.refl 10
"#,
                },
            ];
            let [mut parser_artifact, mut rules_artifact, _] = {
                let mut session = SourceModuleSession::from_lean_imports(
                    load(&[], &name("Init.Notation")),
                    KVMap::new(),
                    limits(),
                    SourceModuleCacheLimits::default(),
                );
                let built = session
                    .compile(&inputs, &consumer, OleanWriteBudget::default())
                    .unwrap()
                    .into_complete()
                    .unwrap();
                built.artifacts.try_into().unwrap_or_else(|_: Vec<_>| {
                    panic!("expected every source module in dependency order")
                })
            };
            assert_eq!(parser_artifact.name, shared);
            assert_eq!(rules_artifact.name, rules);
            let key = name("Shared.choice");
            let producer = name("_aux_Rules___macroRules_Shared_choice_1");
            let companions = rules_artifact.companions.as_ref().unwrap();
            for bytes in [
                &rules_artifact.bytes,
                &companions.server,
                &companions.private,
            ] {
                let blocks = OleanView::parse(bytes)
                    .unwrap()
                    .extension_payloads(OleanWalkBudget::default(), 32 << 20)
                    .unwrap();
                assert!(
                    source_extensions::parsers::decode(&blocks, Default::default())
                        .unwrap()
                        .is_empty()
                );
                assert_eq!(
                    source_extensions::macros::decode(&blocks, Default::default()).unwrap(),
                    vec![MacroEntry {
                        key: key.clone(),
                        declaration: producer.clone(),
                        scope: None
                    }]
                );
            }

            let oracle = reference().map(|lean| (lean, reference_directory()));
            let code: Vec<_> = [&mut parser_artifact, &mut rules_artifact]
                .into_iter()
                .map(|artifact| {
                    let compiled = artifact
                        .compile_ir(SourceModuleIrLimits::new(EngineExecutionLimits::new(
                            Budget::for_stack_bytes(STACK),
                        )))
                        .unwrap()
                        .into_complete()
                        .unwrap();
                    if let Some((_, directory)) = &oracle {
                        write_artifact(directory, artifact, &compiled.bytes);
                    }
                    crate::decode_ir_artifact(&compiled.bytes, 32 << 20).unwrap()
                })
                .collect();
            if let Some((lean, directory)) = oracle {
                std::fs::write(directory.join("Consumer.lean"), inputs[2].source).unwrap();
                run(&lean, &directory, "Consumer.lean", true);
            }
            let mut imported = load(&[&parser_artifact, &rules_artifact], &rules);
            imported
                .enable_imported_syntax(
                    std::slice::from_ref(&shared),
                    ParserRegistryLimits::default(),
                )
                .unwrap();
            let checked = imported.check_source_modules_with_deferred_imported_macros(
                &inputs[2..],
                &consumer,
                &KVMap::new(),
                limits(),
                macro_module_inputs(&code),
                None,
            );
            assert!(checked.states.is_some(), "{checked:?}");
            assert!(checked.completed_vm_usage.steps > 0);
            assert!(
                checked
                    .attempts
                    .iter()
                    .all(|attempt| attempt.vm_usage.is_some())
            );
            assert_eq!(
                checked
                    .attempts
                    .iter()
                    .map(|attempt| attempt.declaration.clone())
                    .collect::<BTreeSet<_>>(),
                [
                    producer,
                    name("Shared._aux_Shared___macroRules_Shared_choice_1")
                ]
                .into_iter()
                .collect()
            );
            let complete = checked.outcome.into_complete().unwrap().unwrap();
            for theorem in ["overrideWorks", "inheritedFallback"] {
                assert!(matches!(
                    complete.checked.engine.environment().find(&name(theorem)),
                    Some(ConstantInfo::Thm(_))
                ));
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn source_macro_artifacts_refuse_pin_rejected_pattern_programs_atomically() {
    if notation_fixture().is_none() {
        return;
    }
    std::thread::Builder::new().stack_size(STACK).spawn(|| {
        let base = load(&[], &name("Init.Notation"));
        let engine = base.engine.clone();
        let before = engine.logical_root(&KVMap::new());
        let mut session = SourceModuleSession::from_lean_imports(base, KVMap::new(), limits(), SourceModuleCacheLimits::default());
        let module = name("RefusedPattern");
        let refused = session.compile(&[SourceModuleInput { name: &module, source: PIN_REFUSED_LITERAL_GUARD.as_bytes() }],
            &module, OleanWriteBudget::default());
        let Err(SourceModuleBuildError::Check(error)) = refused else { panic!("{refused:?}") };
        assert_eq!(error.disposition(), ("capability", false, 5));
        assert!(error.to_string().contains("an exported macro combining literal and typed capture clauses before a later fallback"), "{error:?}");
        assert_eq!(session.retained_modules(), 0);
        assert_eq!(session.retained_source_bytes(), 0);
        assert_eq!(engine.logical_root(&KVMap::new()), before);
    }).unwrap().join().unwrap();
}

#[test]
fn source_macro_artifacts_refuse_unproved_sequence_arguments_atomically() {
    if notation_fixture().is_none() {
        return;
    }
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            let base = load(&[], &name("Init.Notation"));
            let engine = base.engine.clone();
            let before = engine.logical_root(&KVMap::new());
            let mut session = SourceModuleSession::from_lean_imports(
                base,
                KVMap::new(),
                limits(),
                SourceModuleCacheLimits::default(),
            );
            let module = name("DirectSequence");
            let refused = session.compile(
                &[SourceModuleInput {
                    name: &module,
                    source: UNSUPPORTED_OPTIONAL_SEQUENCE.as_bytes(),
                }],
                &module,
                OleanWriteBudget::default(),
            );
            let Err(SourceModuleBuildError::Check(error)) = refused else {
                panic!("{refused:?}")
            };
            assert_eq!(error.disposition(), ("capability", false, 5));
            assert!(
                error
                    .to_string()
                    .contains("same capture family, separator and syntax kind"),
                "{error:?}"
            );
            assert_eq!(session.retained_modules(), 0);
            assert_eq!(session.retained_source_bytes(), 0);
            assert_eq!(engine.logical_root(&KVMap::new()), before);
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

fn reference_directory() -> PathBuf {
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
    directory
}

fn write_artifact(directory: &Path, artifact: &SourceModuleArtifact, ir: &[u8]) {
    let path = directory.join(artifact.name.to_display_string().replace('.', "/"));
    let companions = artifact.companions.as_ref().unwrap();
    for (extension, bytes) in [
        ("olean", artifact.bytes.as_slice()),
        ("olean.server", companions.server.as_slice()),
        ("olean.private", companions.private.as_slice()),
        ("ir", ir),
    ] {
        std::fs::write(path.with_extension(extension), bytes).unwrap();
    }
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
    if notation_fixture().is_none() {
        return;
    }
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let (artifact, ir, code) = build();
            assert_metadata(&artifact, &code);
            let directory = reference_directory();
            write_artifact(&directory, &artifact, &ir);
            std::fs::write(directory.join("NativeProvider.lean"), PROVIDER).unwrap();
            // Check the original source as well as the emitted artifacts. A
            // writer can otherwise emit working code for source Lean rejects.
            run(&reference, &directory, "NativeProvider.lean", true);
            std::fs::write(
                directory.join("PreludeOnlyQuotation.lean"),
                PRELUDE_ONLY_QUOTATION,
            )
            .unwrap();
            run(&reference, &directory, "PreludeOnlyQuotation.lean", false);
            std::fs::write(directory.join("RefusedPattern.lean"), PIN_REFUSED_LITERAL_GUARD).unwrap();
            run(&reference, &directory, "RefusedPattern.lean", false);
            std::fs::write(directory.join("DirectSequence.lean"), UNSUPPORTED_OPTIONAL_SEQUENCE).unwrap();
            // This source is valid Lean. Optional bindings remain a distinct
            // capture family outside the compiled whole-array program.
            run(&reference, &directory, "DirectSequence.lean", true);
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
            std::fs::write(directory.join("UnopenedRule.lean"), UNOPENED_RULE).unwrap();
            run(&reference, &directory, "UnopenedRule.lean", false);
            std::fs::write(directory.join("UnopenedGuarded.lean"), UNOPENED_GUARDED).unwrap();
            run(&reference, &directory, "UnopenedGuarded.lean", false);
            std::fs::write(directory.join("UnopenedRepeated.lean"), UNOPENED_REPEATED).unwrap();
            run(&reference, &directory, "UnopenedRepeated.lean", false);
            std::fs::write(
                directory.join("WrongOrder.lean"),
                format!("{CONSUMER}\ntheorem wrongOrder : Eq (orderedNative! (9 : Nat)) 10 := Eq.refl 10\n"),
            )
            .unwrap();
            run(&reference, &directory, "WrongOrder.lean", false);
            std::fs::write(
                directory.join("WrongGuard.lean"),
                format!("{CONSUMER}\ntheorem wrongGuard : Eq (guardedNative! Nat.zero) 11 := Eq.refl 11\n"),
            )
            .unwrap();
            run(&reference, &directory, "WrongGuard.lean", false);
            std::fs::write(
                directory.join("WrongClauseContinuation.lean"),
                format!("{CONSUMER}\ntheorem wrongClauseContinuation : Eq (skipNative! 7) 33 := Eq.refl 33\n"),
            )
            .unwrap();
            run(&reference, &directory, "WrongClauseContinuation.lean", false);
            for (file, declaration) in [
                ("WrongNestedLiteral.lean", "theorem wrongNestedLiteral : Eq (nestedNative! ((4))) 11 := Eq.refl 11"),
                ("WrongNestedIdentifier.lean", "theorem wrongNestedIdentifier : Eq (nestedNative! (Nat.zero)) 1 := Eq.refl 1"),
                ("WrongStringLiteral.lean", "theorem wrongStringLiteral : Eq (literalNative! \"other\") 44 := Eq.refl 44"),
                ("WrongRepeated.lean", "theorem wrongRepeated : Eq (sepForward![4, 2]) 7 := Eq.refl 7"),
            ] {
                std::fs::write(directory.join(file), format!("{CONSUMER}\n{declaration}\n")).unwrap();
                run(&reference, &directory, file, false);
            }
        })
        .unwrap()
        .join()
        .unwrap();
}
