//! Artifact capture at the same checked module boundaries as command execution.
use super::*;

/// One execution and its exact checked module artifacts. Evaluation scratch
/// declarations stay outside the module environments used for encoding.
#[derive(Debug)]
pub struct SourceProgramArtifacts {
    pub execution: SourceProgramExecution,
    pub artifacts: Vec<SourceModuleArtifact>,
}

#[derive(Debug)]
pub enum SourceProgramArtifactError<E> {
    Execution(SourceProgramExecutionError<E>),
    Encode(SourceModuleBuildError),
}

impl imported::SourceOleanImport {
    /// Execute ordinary Lean commands once and encode their checked modules.
    ///
    /// The same validator and observer govern execution with and without
    /// artifact output. Each module is captured before entering a sibling's
    /// import world, with its own public and private projections. Encoding is
    /// delayed until the entire execution succeeds and obeys an aggregate
    /// writer budget. No filesystem output or second elaboration occurs here.
    #[allow(clippy::too_many_arguments)]
    pub fn execute_lean_source_modules_with_artifacts<E>(
        &self,
        modules: &[SourceModuleInput<'_>],
        entry: &Name,
        options: &KVMap,
        limits: SourceProgramLimits,
        cancellation: Option<&dyn CancellationProbe>,
        presentation: EvaluationPresentation,
        observe: &mut dyn FnMut(&Name, crate::SourceCommandObservation<'_>),
        validate: &mut impl FnMut(&Name, &SourceCommandBatchExecution) -> Result<(), E>,
        write_budget: OleanWriteBudget,
    ) -> Result<Outcome<SourceProgramArtifacts>, SourceProgramArtifactError<E>> {
        super::super::artifacts::validate_base(&self.contexts.complete, modules)
            .map_err(SourceProgramArtifactError::Encode)?;
        let mut pending = Vec::new();
        let result = self
            .execute_source_modules_with_implicit_init(
                modules,
                entry,
                options,
                limits,
                cancellation,
                true,
                presentation,
                validate,
                None,
                Some(observe),
                Some(&mut pending),
            )
            .map_err(SourceProgramArtifactError::Execution)?;
        let execution = match result {
            Outcome::Complete(execution) => execution,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        super::super::artifacts::encode_pending(&pending, write_budget, cancellation)
            .map(|outcome| {
                outcome.map_complete(|artifacts| SourceProgramArtifacts {
                    execution,
                    artifacts,
                })
            })
            .map_err(SourceProgramArtifactError::Encode)
    }
}
