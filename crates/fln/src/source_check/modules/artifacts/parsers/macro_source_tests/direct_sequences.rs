//! Direct `macro` argument types survive source journals, physical facets and
//! native execution. Keep this producer separate from the broader rule suite.
use super::*;

const PROVIDER: &str = r#"module
prelude
public import Init.Notation
public meta import Init.Notation
public section
namespace Exported
syntax (name := manyRead) "directManyRead![" term:max* "]" : term
macro_rules
  | `(directManyRead![$x $y]) => `(Nat.add $x $y)
  | `(directManyRead![]) => `(0)
  | `(directManyRead![$_xs*]) => `(7)
syntax (name := sepRead) "directSepRead![" term,* "]" : term
macro_rules
  | `(directSepRead![$x, $y]) => `(Nat.add $x $y)
  | `(directSepRead![]) => `(0)
  | `(directSepRead![$_xs,*]) => `(7)
syntax (name := semiRead) "directSemiRead![" sepBy(term:max, ";") "]" : term
macro_rules
  | `(directSemiRead![$x; $y]) => `(Nat.add $x $y)
  | `(directSemiRead![]) => `(0)
  | `(directSemiRead![$_xs;*]) => `(7)
macro (name := directMany) "directMany![" xs:term:max* "]" : term => `(directManyRead![$xs*])
macro (name := directRef) tk:"directRef![" xs:term:max* closeTk:"]" : term =>
  Lean.withRef closeTk `(directManyRead![%$tk $xs* ]%$closeTk)
macro (name := directMany1) "directMany1![" xs:many1((ppSpace term:max)) "]" : term => `(directManyRead![$xs*])
macro (name := directSep) "directSep![" xs:term,* "]" : term => `(directSepRead![$xs,*])
macro (name := directSep1) "directSep1![" xs:term,+ "]" : term => `(directSepRead![$xs,*])
macro (name := directPositioned) "directPositioned![" xs:withPosition(term,*) "]" : term => `(directSepRead![$xs,*])
macro (name := directSemi) "directSemi![" xs:sepBy1(term:max, ";") "]" : term => `(directSemiRead![$xs;*])
macro (name := directHygiene) "directHygiene![" xs:term,* "]" : term => `(let x := 99; directSepRead![$xs,*])
macro (name := directCommand) "directCommand! " n:ident "[" xs:term,* "]" : command => `(abbrev $n:ident : Nat := directSepRead![$xs,*])
scoped macro (name := directScoped) "directScoped![" xs:term,* "]" : term => `(directSepRead![$xs,*])
end Exported
"#;

const CONSUMER: &str = r#"module
prelude
public import Exported
public section
theorem directManyEmpty : Eq (directMany![]) 0 := Eq.refl 0
theorem directManyTwo : Eq (directMany![4 2]) 6 := Eq.refl 6
theorem directManyOne : Eq (directMany![4]) 7 := Eq.refl 7
theorem directRefEmpty : Eq (directRef![]) 0 := Eq.refl 0
theorem directRefTwo : Eq (directRef![40 2]) 42 := Eq.refl 42
theorem directRefLocal (x : Nat) : Eq (directRef![x 3]) (Nat.add x 3) := Eq.refl (Nat.add x 3)
theorem directManyRequired : Eq (directMany1![4 2]) 6 := Eq.refl 6
theorem directSepEmpty : Eq (directSep![]) 0 := Eq.refl 0
theorem directSepTwo : Eq (directSep![4, 2]) 6 := Eq.refl 6
theorem directSepOne : Eq (directSep![4]) 7 := Eq.refl 7
theorem directSepRequired : Eq (directSep1![4, 2]) 6 := Eq.refl 6
theorem directPosition : Eq (directPositioned![4, 2]) 6 := Eq.refl 6
theorem directSeparator : Eq (directSemi![4; 2]) 6 := Eq.refl 6
theorem directNested : Eq (directSep![directMany![4 2], 3]) 9 := Eq.refl 9
theorem directCallerScope (x : Nat) : Eq (directHygiene![x, 2]) (Nat.add x 2) := Eq.refl (Nat.add x 2)
directCommand! generatedDirect [4, 2]
theorem directCommandResult : Eq generatedDirect 6 := Eq.refl generatedDirect
open scoped Exported
theorem directScopedResult : Eq (directScoped![4, 2]) 6 := Eq.refl 6
"#;

const KINDS: &[&str] = &[
    "manyRead",
    "sepRead",
    "semiRead",
    "directMany",
    "directRef",
    "directMany1",
    "directSep",
    "directSep1",
    "directPositioned",
    "directSemi",
    "directHygiene",
    "directCommand",
    "directScoped",
];

// A successful payload contains an entire Engine. Failure diagnostics must
// describe only the outcome, never format that potentially enormous state.
fn outcome_status<T, E: std::fmt::Debug>(outcome: &crate::Outcome<Result<T, E>>) -> String {
    match outcome {
        crate::Outcome::Complete(Ok(_)) => "complete success".to_owned(),
        crate::Outcome::Complete(Err(error)) => format!("refused: {error:?}"),
        crate::Outcome::Inconclusive(reason) => format!("inconclusive: {reason:?}"),
        crate::Outcome::InternalFault(reason) => format!("internal fault: {reason:?}"),
    }
}

#[test]
fn direct_macro_sequences_execute_after_physical_reimport_and_in_the_pin() {
    if notation_fixture().is_none() {
        return;
    }
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            let (artifact, ir, code) = build_source(PROVIDER);
            let expected: Vec<_> = KINDS.iter().map(|kind| MacroEntry {
                key: name(&format!("Exported.{kind}")),
                declaration: owner(kind),
                // elabMacro scopes only the parser, including direct arrays.
                scope: None,
            }).collect();
            let companions = artifact.companions.as_ref().unwrap();
            for bytes in [&artifact.bytes, &companions.server, &companions.private] {
                let blocks = OleanView::parse(bytes).unwrap()
                    .extension_payloads(OleanWalkBudget::default(), 32 << 20).unwrap();
                assert_eq!(source_extensions::macros::decode(&blocks, Default::default()).unwrap(), expected);
                let metadata = source_extensions::decode(&blocks, Default::default()).unwrap();
                let embedded = fln_olean::ir::decode_ir(&blocks, Default::default()).unwrap();
                for row in &expected {
                    assert!(metadata.meta.contains(&row.declaration));
                    assert!(embedded.decls.iter().any(|decl| decl.name() == &row.declaration));
                }
            }

            let refusals = [
                "theorem wrongRef : Eq (directRef![40 2]) 43 := Eq.refl 43",
                "theorem wrongValue : Eq (directSep![4, 2]) 7 := Eq.refl 7",
                "theorem missingMany : Eq (directMany1![]) 0 := Eq.refl 0",
                "theorem missingSeparated : Eq (directSep1![]) 0 := Eq.refl 0",
                "theorem inactive : Eq (directScoped![4, 2]) 6 := Eq.refl 6",
            ].map(|body| format!("module\nprelude\npublic import Exported\npublic section\n{body}\n"));
            if let Some(lean) = reference() {
                let directory = reference_directory();
                write_artifact(&directory, &artifact, &ir);
                std::fs::write(directory.join("NativeDirectProvider.lean"), PROVIDER).unwrap();
                run(&lean, &directory, "NativeDirectProvider.lean", true);
                std::fs::write(directory.join("DirectConsumer.lean"), CONSUMER).unwrap();
                run(&lean, &directory, "DirectConsumer.lean", true);
                for (index, refused) in refusals.iter().enumerate() {
                    let file = format!("RefusedDirect{index}.lean");
                    std::fs::write(directory.join(&file), refused).unwrap();
                    run(&lean, &directory, &file, false);
                }
            }

            let mut imported = load(&[&artifact], &name("Exported"));
            imported.enable_imported_syntax(&[name("Exported")], ParserRegistryLimits::default()).unwrap();
            let before = imported.engine.logical_root(&KVMap::new());
            let consumer = name("DirectConsumer");
            let evaluation = format!("{CONSUMER}\n#eval (directMany![])\n#eval (directMany![4 2])\n#eval (directMany![4])\n#eval (directMany1![4 2])\n#eval (directSep![])\n#eval (directSep![4, 2])\n#eval (directSep1![4, 2])\n#eval (directPositioned![4, 2])\n#eval (directSemi![4; 2])\n#eval (directHygiene![4, 2])\n#eval generatedDirect\n#eval (directScoped![4, 2])\n");
            let executed = imported.execute_source_modules_with_deferred_imported_macros(
                &[SourceModuleInput { name: &consumer, source: evaluation.as_bytes() }],
                &consumer, &KVMap::new(),
                SourceProgramLimits::new(EngineExecutionLimits::new(Budget::for_stack_bytes(STACK))),
                macro_inputs(&code), None, EvaluationPresentation::Raw,
            );
            assert!(executed.states.is_some(), "direct sequence execution after {} attempts: {}",
                executed.attempts.len(), outcome_status(&executed.outcome));
            assert!(executed.completed_vm_usage.steps > 0);
            assert!(executed.attempts.iter().all(|attempt| attempt.vm_usage.is_some()));
            assert_eq!(executed.attempts.iter().map(|attempt| attempt.declaration.clone()).collect::<BTreeSet<_>>(),
                KINDS.iter().map(|kind| owner(kind)).collect());
            let executed = executed.outcome.into_complete().unwrap().unwrap();
            let batch = &executed.modules.last().unwrap().commands.batch;
            for theorem in ["directManyEmpty", "directManyTwo", "directManyOne", "directManyRequired",
                "directRefEmpty", "directRefTwo", "directRefLocal",
                "directSepEmpty", "directSepTwo", "directSepOne", "directSepRequired", "directPosition",
                "directSeparator", "directNested", "directCallerScope", "directCommandResult", "directScopedResult"] {
                assert!(matches!(batch.engine.environment().find(&name(theorem)), Some(ConstantInfo::Thm(_))));
            }
            assert_eq!(batch.source_evaluation_indices.iter()
                .map(|index| crate::closed_vm_value(&batch.executions[*index].exit).unwrap())
                .collect::<Vec<_>>(),
                [0, 6, 7, 6, 0, 6, 6, 6, 6, 6, 6, 6].map(|value| Some(crate::ClosedVmValue::Scalar(value))));
            for source in &refusals {
                let refused = imported.check_source_modules_with_deferred_imported_macros(
                    &[SourceModuleInput { name: &consumer, source: source.as_bytes() }],
                    &consumer, &KVMap::new(), limits(), macro_inputs(&code), None,
                );
                assert!(refused.states.is_none(), "unexpected direct sequence state for {source}: {}",
                    outcome_status(&refused.outcome));
                assert!(refused.outcome.into_complete().unwrap().is_err(), "{source}");
            }
            let mut exhausted = macro_inputs(&code);
            exhausted.limits.dispatch.execution.vm.max_steps = 0;
            let stopped = imported.check_source_modules_with_deferred_imported_macros(
                &[SourceModuleInput { name: &consumer, source: CONSUMER.as_bytes() }],
                &consumer, &KVMap::new(), limits(), exhausted, None,
            );
            assert!(stopped.states.is_none());
            assert!(matches!(stopped.outcome, crate::Outcome::Inconclusive(_)),
                "zero-step direct sequence execution: {}", outcome_status(&stopped.outcome));
            assert_eq!(imported.engine.logical_root(&KVMap::new()), before);
        })
        .unwrap().join().unwrap();
}
