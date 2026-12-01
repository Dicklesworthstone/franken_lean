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
