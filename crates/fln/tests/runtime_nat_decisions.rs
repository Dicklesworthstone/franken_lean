//! Checked equality dictionaries reach the existing Nat row through real source.
#![forbid(unsafe_code)]

use fln::{Budget, ClosedVmValue, Engine, EngineAdmissionLimits, EngineExecutionLimits, KVMap};

#[test]
fn evaluation_decides_propositions_but_never_treats_a_proof_as_a_scalar() {
    let limits = EngineExecutionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
    let engine = Engine::with_source_seed(EngineAdmissionLimits::new(limits.kernel))
        .unwrap()
        .into_complete()
        .unwrap();
    let options = KVMap::new();
    let root = engine.logical_root(&options);
    let source = r#"
#eval 1 < 2
#eval 1 ≤ 0
#eval 3 > 1
#eval 1 >= 2
#eval (1 = 1)
#eval True
#eval False
#eval! 18446744073709551617 > 18446744073709551616
#eval if 0 == 0 then true else false
#eval if 1.0 == 2.0 then true else false
#eval (0 == 1 : Prop)
"#;
    let completed = engine
        .execute_source_definitions(&[source.as_bytes()], &options, limits)
        .unwrap()
        .into_complete()
        .unwrap();
    let expected = [1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0];
    assert_eq!(completed.executions.len(), expected.len());
    for (execution, bit) in completed.executions.iter().zip(expected) {
        assert_eq!(
            execution.runtime_type,
            fln::Expr::const_(fln::Name::from_components(["Bool"]), vec![])
        );
        assert_eq!(
            fln::closed_vm_value(&execution.exit),
            Ok(Some(ClosedVmValue::Scalar(bit)))
        );
    }
    use fln_elab::source::{SourceInferenceError, evaluation::PrintingError};
    use fln_elab::{DefinitionFrontendError, NatDefinitionElabError};
    for (source, expected) in [
        ("#eval True.intro", PrintingError::Proof),
        ("#eval Nat", PrintingError::Type),
    ] {
        let failure = engine
            .execute_source_definitions(&[source.as_bytes()], &options, limits)
            .unwrap_err();
        assert_eq!(
            fln::source_check::classify(&failure),
            ("elaboration", false, 1)
        );
        let fln::EngineExecutionError::BatchCommand { error, .. } = failure else {
            panic!("expected a command error for {source}, got {failure:?}");
        };
        assert!(matches!(
            *error,
            fln::EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
                NatDefinitionElabError::Inference(SourceInferenceError::EvaluationPrinting(reason))
            )) if reason == expected
        ));
    }
    let missing = fln::EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
        NatDefinitionElabError::Inference(SourceInferenceError::EvaluationPrinting(
            PrintingError::MissingPrinter,
        )),
    ));
    assert_eq!(
        fln::source_check::classify(&missing),
        ("capability", false, 5)
    );
    assert_eq!(engine.logical_root(&options), root);
}

#[test]
fn checked_nat_decisions_execute_large_operands_and_captured_infix_arguments() {
    let limits = EngineExecutionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
    let engine = Engine::with_source_seed(EngineAdmissionLimits::new(limits.kernel))
        .unwrap()
        .into_complete()
        .unwrap();
    let source = br#"
def same (a b : Nat) : Bool := decide (a = b)
#eval same 18446744073709551616 (18446744073709551616 + 0)
#eval same 18446744073709551616 (18446744073709551616 + 1)
#eval let bump := fun (n : Nat) => n + 1; bump 18446744073709551616 == 18446744073709551617
#eval decide (18446744073709551616 = 18446744073709551616)
#eval let a := 18446744073709551616; let b := a + 1; a == b
"#;
    let completed = engine
        .execute_source_definitions(&[source], &KVMap::new(), limits)
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(completed.executions.len(), 6);
    assert_eq!(completed.source_evaluation_indices, [1, 2, 3, 4, 5]);
    for execution in &completed.executions {
        fln_comp::flbc::decode_canonical(&execution.flbc_artifact, limits.flbc_codec)
            .expect("executed equality artifact remains canonical");
    }
    let values: Vec<_> = completed
        .source_evaluation_indices
        .iter()
        .map(|&index| {
            let execution = &completed.executions[index];
            fln::closed_vm_value(&execution.exit)
                .unwrap()
                .unwrap_or_else(|| {
                    panic!(
                        "evaluation {index} returned unsupported type {:?}",
                        execution.runtime_type
                    )
                })
        })
        .collect();
    assert_eq!(
        values,
        vec![
            ClosedVmValue::Scalar(1),
            ClosedVmValue::Scalar(0),
            ClosedVmValue::Scalar(1),
            ClosedVmValue::Scalar(1),
            ClosedVmValue::Scalar(0),
        ]
    );
}
