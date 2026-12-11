//! Executed module capture uses checked source worlds and excludes query scratch.
#![forbid(unsafe_code)]

use fln::source_check::modules::SourceModuleBuildError;
use fln::source_check::modules::execution::{
    SourceProgramArtifactError, SourceProgramArtifacts, SourceProgramExecutionError,
    SourceProgramLimits,
};
use fln::source_check::modules::imported;
use fln::{
    Declaration, Engine, EngineExecutionLimits, Environment, EvaluationPresentation, KVMap, Name,
    OleanWriteBudget, Outcome, SourceModuleInput,
};
use std::convert::Infallible;

const DECLARATIONS: &str = concat!(
    "prelude\n",
    "inductive Bool where | false | true\n",
    "inductive Unit where | unit\n",
    "def keep : Bool := Bool.true\n",
);

fn limits() -> SourceProgramLimits {
    SourceProgramLimits::new(EngineExecutionLimits::new(fln::Budget::for_stack_bytes(
        2 * 1024 * 1024,
    )))
}

fn run(
    source: &str,
    write_budget: OleanWriteBudget,
) -> Result<Outcome<SourceProgramArtifacts>, SourceProgramArtifactError<Infallible>> {
    let options = KVMap::new();
    let imports = imported::SourceOleanImport::empty(&options);
    let module = Name::from_components(["Main"]);
    imports.execute_lean_source_modules_with_artifacts(
        &[SourceModuleInput {
            name: &module,
            source: source.as_bytes(),
        }],
        &module,
        &options,
        limits(),
        None,
        EvaluationPresentation::Raw,
        &mut |_, _| {},
        &mut |_, _| Ok(()),
        write_budget,
    )
}

#[test]
fn raw_bool_and_unit_evaluations_do_not_become_module_constants() {
    let control = run(DECLARATIONS, OleanWriteBudget::default())
        .unwrap()
        .into_complete()
        .unwrap();
    let evaluated = run(
        &format!("{DECLARATIONS}#eval keep\n#eval Unit.unit\n"),
        OleanWriteBudget::default(),
    )
    .unwrap()
    .into_complete()
    .unwrap();
    assert_eq!(evaluated.artifacts.len(), 1);
    let decoded = fln::decode_olean_artifact(
        &evaluated.artifacts[0].bytes,
        fln::OleanDecodeLimits::new(4 << 20),
    )
    .unwrap();
    let expected = fln::decode_olean_artifact(
        &control.artifacts[0].bytes,
        fln::OleanDecodeLimits::new(4 << 20),
    )
    .unwrap();
    assert_eq!(decoded.constants, expected.constants);

    let batch = &evaluated.execution.modules[0].commands.batch;
    assert_eq!(batch.source_evaluation_indices.len(), 2);
    for &index in &batch.source_evaluation_indices {
        let Declaration::Defn(candidate) = &batch.executions[index].declaration else {
            panic!("a raw evaluation retains its checked candidate");
        };
        let candidate = &candidate.base.name;
        assert!(
            batch.executions[index]
                .engine
                .environment()
                .find(candidate)
                .is_some()
        );
        assert!(batch.engine.environment().find(candidate).is_none());
        assert!(
            decoded
                .constants
                .iter()
                .all(|constant| constant.name() != candidate)
        );
    }
}

#[test]
fn repeated_module_evaluations_keep_metadata_private_across_sibling_imports() {
    #[derive(Clone, Copy)]
    enum ExpectedValue {
        Bool(bool),
        Unit,
    }
    use ExpectedValue::{Bool, Unit};

    let options = KVMap::new();
    let imports = imported::SourceOleanImport::empty(&options);
    let names = ["Foundation", "Left", "Right", "Main"].map(|name| Name::from_components([name]));
    let run = |sources: [&str; 4]| {
        let modules = names
            .iter()
            .zip(sources)
            .map(|(name, source)| SourceModuleInput {
                name,
                source: source.as_bytes(),
            })
            .collect::<Vec<_>>();
        imports
            .execute_source_modules(&modules, &names[3], &options, limits(), None)
            .expect("module evaluation and import replay must succeed")
            .into_complete()
            .expect("module evaluation must answer completely")
    };
    let control = run([
        DECLARATIONS,
        "prelude\nimport Foundation\ndef left : Bool := Bool.false\n",
        "prelude\nimport Foundation\ndef right : Bool := keep\n",
        "prelude\nimport Left\nimport Right\n",
    ]);
    let foundation = format!("{DECLARATIONS}#eval keep\n#eval Unit.unit\n");
    let evaluated = run([
        &foundation,
        "prelude\nimport Foundation\n#eval keep\n#eval Unit.unit\ndef left : Bool := Bool.false\n#eval left\n",
        "prelude\nimport Foundation\n#eval Unit.unit\n#eval keep\ndef right : Bool := keep\n#eval right\n",
        "prelude\nimport Left\nimport Right\n#eval left\n#eval right\n#eval Unit.unit\n#eval keep\n",
    ]);
    assert_eq!(evaluated.modules.len(), names.len());
    let expected_values: [&[ExpectedValue]; 4] = [
        &[Bool(true), Unit],
        &[Bool(true), Unit, Bool(false)],
        &[Unit, Bool(true), Bool(true)],
        &[Bool(false), Bool(true), Unit, Bool(true)],
    ];
    for (index, (actual, expected)) in evaluated.modules.iter().zip(&control.modules).enumerate() {
        assert_eq!(actual.module, names[index]);
        let batch = &actual.commands.batch;
        assert_eq!(
            batch.result_logical_root, expected.commands.batch.result_logical_root,
            "queries must preserve the persistent declarations and metadata"
        );
        fln_elab::reducibility::table(batch.engine.environment())
            .expect("every persistent reducibility row must name an admitted declaration");
        assert_eq!(
            batch.source_evaluation_indices.len(),
            expected_values[index].len()
        );
        for (&execution_index, &value) in batch
            .source_evaluation_indices
            .iter()
            .zip(expected_values[index])
        {
            let execution = &batch.executions[execution_index];
            match value {
                Bool(value) => assert_eq!(
                    fln::closed_vm_value(&execution.exit).unwrap(),
                    Some(fln::ClosedVmValue::Scalar(usize::from(value)))
                ),
                Unit => {
                    let Some(fln_env::constants::ConstantInfo::Ctor(constructor)) = execution
                        .engine
                        .environment()
                        .find(&Name::from_components(["Unit", "unit"]))
                    else {
                        panic!("the checked Unit constructor is required");
                    };
                    assert_eq!(constructor.induct, Name::from_components(["Unit"]));
                    assert_eq!((constructor.num_params, constructor.num_fields), (0, 0));
                    assert!(!constructor.is_unsafe);
                    let fln::VmExit::Returned(returned) = &execution.exit else {
                        panic!("Unit must return its checked fieldless constructor");
                    };
                    assert!(!returned.value.is_scalar());
                    assert_eq!(u32::from(returned.value.header().tag), constructor.cidx);
                    assert_eq!(returned.value.header().other, 0);
                    assert_eq!(returned.value.byte_size(), fln_rt::abi::OBJECT_SIZE_DELTA);
                }
            }
            let Declaration::Defn(candidate) = &execution.declaration else {
                panic!("evaluations retain their actual checked definition evidence");
            };
            assert!(
                execution
                    .engine
                    .environment()
                    .contains(&candidate.base.name)
            );
            assert!(!batch.engine.environment().contains(&candidate.base.name));
            assert!(!execution.flbc_artifact.is_empty());
        }
    }
    let first_candidate = |module: usize| {
        let batch = &evaluated.modules[module].commands.batch;
        let Declaration::Defn(candidate) =
            &batch.executions[batch.source_evaluation_indices[0]].declaration
        else {
            panic!("the first query is a checked definition");
        };
        candidate.base.name.clone()
    };
    assert_eq!(
        first_candidate(1),
        first_candidate(2),
        "sibling queries reuse their private names without colliding on import"
    );
    assert_eq!(imports.engine.environment(), &Environment::new());
}

#[test]
fn validator_and_writer_refusals_return_no_partial_artifact_program() {
    let options = KVMap::new();
    let imports = imported::SourceOleanImport::empty(&options);
    let base = Name::from_components(["Base"]);
    let main = Name::from_components(["Main"]);
    let modules = [
        SourceModuleInput {
            name: &base,
            source: DECLARATIONS.as_bytes(),
        },
        SourceModuleInput {
            name: &main,
            source: b"prelude\nimport Base\n#eval keep\n",
        },
    ];
    let mut observed = Vec::new();
    let mut validated = Vec::new();
    let refused = imports.execute_lean_source_modules_with_artifacts(
        &modules,
        &main,
        &options,
        limits(),
        None,
        EvaluationPresentation::Raw,
        &mut |module, _| observed.push(module.clone()),
        &mut |module, _| {
            validated.push(module.clone());
            Err("stopped at checked module")
        },
        OleanWriteBudget::default(),
    );
    assert!(matches!(
        refused,
        Err(SourceProgramArtifactError::Execution(
            SourceProgramExecutionError::Validation { module, error }
        )) if module == base && error == "stopped at checked module"
    ));
    assert_eq!(validated, vec![base.clone()]);
    assert!(!observed.is_empty());
    assert!(observed.iter().all(|module| module == &base));
    assert_eq!(imports.engine.environment(), &Environment::new());

    let bounded = OleanWriteBudget {
        max_bytes: 0,
        ..OleanWriteBudget::default()
    };
    assert!(matches!(
        run(DECLARATIONS, bounded),
        Err(SourceProgramArtifactError::Encode(
            SourceModuleBuildError::Encode {
                error: fln::OleanWriteError::Budget { .. },
                ..
            }
        ))
    ));
    assert!(matches!(
        run(DECLARATIONS, OleanWriteBudget::default()),
        Ok(Outcome::Complete(_))
    ));
}

#[test]
fn unbound_source_seed_is_refused_before_command_observation() {
    let options = KVMap::new();
    let bounds = limits();
    let seed = Engine::with_source_seed(bounds.modules.source.admission)
        .unwrap()
        .into_complete()
        .unwrap();
    let foreign = Name::from_components(["Empty"]);
    let encoded = fln::encode_olean_module(
        fln::OleanModuleWriteInput {
            is_module: false,
            imports: &[],
            constants: &[],
            extra_const_names: &[],
        },
        fln::OleanWriteHeader {
            version: fln::OLEAN_ACCEPTED_VERSIONS[0],
            flags: 1,
            lean_version: fln::OLEAN_PIN_TAG.strip_prefix('v').unwrap(),
            githash: fln::OLEAN_PIN_COMMIT,
            base_addr: (fln::OLEAN_REGION_ALIGN * 2) as u64,
        },
        OleanWriteBudget::default(),
    )
    .unwrap();
    let imports = seed
        .import_olean_modules_for_source(
            &[fln::OleanModuleInput {
                name: &foreign,
                artifact: &encoded.bytes,
                server_artifact: None,
                private_artifact: None,
            }],
            std::slice::from_ref(&foreign),
            &options,
            imported::SourceOleanImportLimits::new(fln::OleanCheckLimits::new(
                encoded.bytes.len(),
                bounds.modules.source.admission.kernel,
            )),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    let main = Name::from_components(["Main"]);
    let mut observations = 0;
    let result = imports.execute_lean_source_modules_with_artifacts(
        &[SourceModuleInput {
            name: &main,
            source: b"prelude\nimport Empty\n#eval true\n",
        }],
        &main,
        &options,
        bounds,
        None,
        EvaluationPresentation::Raw,
        &mut |_, _| observations += 1,
        &mut |_, _| Ok::<(), Infallible>(()),
        OleanWriteBudget::default(),
    );
    assert!(matches!(
        result,
        Err(SourceProgramArtifactError::Encode(
            SourceModuleBuildError::UnboundBase
        ))
    ));
    assert_eq!(observations, 0);
}
