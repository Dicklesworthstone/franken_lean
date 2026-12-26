//! Carry observations alongside, never instead of, checked declaration effects.
//!
//! Attributed and noncomputable definitions use the same scoped elaborator and
//! admission path as unobserved definitions. Trace capture is not a reason to
//! compile a noncomputable body or skip any instance/attribute journal update.

use super::*;

/// A rendered raw trace at its original source location. It carries no proof authority.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceTraceMessage {
    pub command_index: usize,
    pub at: fln_parse::BytePos,
    pub message: String,
    /// Goal displays use the bounded partial pretty-printer; literal messages do not.
    pub is_goal_state: bool,
    /// An information message (`simp?`'s suggestion), not a raw trace: `info:` severity.
    pub is_info: bool,
    /// Captured by the outer command-driver `withIsolatedStreams` (`Lean/Language/Lean.lean:765`)
    /// outside `#guard_msgs`, rather than inside an async snapshot task (`Command.lean:321`).
    pub bypass_guard: bool,
    /// The outer driver logs a query's captured native output after the query's result.
    pub follows_output: bool,
}

const MAX_MESSAGES: usize = 4096;
const MAX_BYTES: usize = 16 * 1024 * 1024;

pub(crate) fn append_captured_info(
    messages: &mut Vec<SourceTraceMessage>,
    bytes: &mut usize,
    message: String,
    command_index: usize,
    offset: fln_parse::BytePos,
    bypass_guard: bool,
    follows_output: bool,
) -> Result<(), EngineExecutionError> {
    if message.is_empty() {
        return Ok(());
    }
    if messages.len() >= MAX_MESSAGES {
        return Err(EngineExecutionError::SourceScopeLimit {
            resource: "raw tactic trace messages",
            limit: MAX_MESSAGES,
        });
    }
    *bytes = bytes
        .checked_add(message.len())
        .and_then(|n| n.checked_add(1))
        .filter(|n| *n <= MAX_BYTES)
        .ok_or(EngineExecutionError::SourceScopeLimit {
            resource: "raw tactic trace bytes",
            limit: MAX_BYTES,
        })?;
    messages.push(SourceTraceMessage {
        command_index,
        at: offset,
        message,
        is_goal_state: false,
        is_info: true,
        bypass_guard,
        follows_output,
    });
    Ok(())
}

/// Freeze display in the command's environment and scope, not the final file's.
/// The batch bound also applies to messages that a later guard chooses to drop.
#[allow(clippy::too_many_arguments)]
pub(crate) fn append(
    messages: &mut Vec<SourceTraceMessage>,
    bytes: &mut usize,
    traces: Vec<fln_elab::source::trace::SourceTrace>,
    parsed: &fln_parse::ParsedSourceCommand,
    environment: &Environment,
    command_index: usize,
    offset: fln_parse::BytePos,
    notations: Option<&fln_parse::extensions::Notations>,
) -> Result<(), EngineExecutionError> {
    for trace in traces {
        if messages.len() >= MAX_MESSAGES {
            return Err(EngineExecutionError::SourceScopeLimit {
                resource: "raw tactic trace messages",
                limit: MAX_MESSAGES,
            });
        }
        let message =
            crate::pretty::goals::render_with_notations(environment, &trace, notations)
                .map_err(|problem| EngineExecutionError::NotImplemented { feature: problem.0 })?;
        *bytes = bytes
            .checked_add(message.len())
            .and_then(|n| n.checked_add(1))
            .filter(|n| *n <= MAX_BYTES)
            .ok_or(EngineExecutionError::SourceScopeLimit {
                resource: "raw tactic trace bytes",
                limit: MAX_BYTES,
            })?;
        let local = parsed
            .source_view()
            .to_original(fln_parse::BytePos(trace.at));
        let at =
            offset
                .0
                .checked_add(local.0)
                .ok_or(EngineExecutionError::UnexpectedPublication {
                    detail: "raw tactic trace source offset overflow",
                })?;
        messages.push(SourceTraceMessage {
            command_index,
            at: fln_parse::BytePos(at),
            message,
            is_goal_state: matches!(
                trace.content,
                fln_elab::source::trace::TraceContent::Goals(_)
                    | fln_elab::source::trace::TraceContent::SimpTrace(_)
            ),
            is_info: matches!(
                trace.content,
                fln_elab::source::trace::TraceContent::Info(_)
            ),
            bypass_guard: false,
            follows_output: false,
        });
    }
    Ok(())
}

pub(crate) struct ObservedSourceAdmission {
    pub(crate) admission: DeclarationBatchAdmission,
    pub(crate) traces: Vec<fln_elab::source::trace::SourceTrace>,
}

impl Engine {
    pub(crate) fn admit_observed_source_definition(
        &self,
        parsed: &fln_parse::ParsedSourceCommand,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        scope: &fln_elab::source::scope::SourceScope,
    ) -> Result<Outcome<ObservedSourceAdmission>, EngineExecutionError> {
        // These routes may synthesize several declarations in separate
        // contexts. Until their observations have a shared owner, do not drop
        // them or feed their syntax to the single-declaration elaborator.
        if parsed.kind() != fln_parse::SourceCommandKind::Definition
            || fln_elab::source::is_record(parsed.syntax())
            || fln_elab::source::is_inductive(parsed.syntax())
            || fln_elab::source::partial::is_partial(parsed.syntax())
        {
            return Err(EngineExecutionError::NotImplemented {
                feature: "raw tactic traces from inductive, record or partial declaration batches",
            });
        }
        let elaborated = match elaboration_outcome(fln_elab::source::trace::elaborate_definition(
            parsed.syntax(),
            self.environment(),
            limits.kernel,
            scope,
        ))? {
            Outcome::Complete(elaborated) => elaborated,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let traces = elaborated.traces;
        let elaborated = elaborated.candidate;
        // Admit any auxiliary declarations (e.g. `_sunfold`, lifted helpers,
        // `native_decide` axioms) before the primary declaration, then check
        // the primary with both checkers and replay its attribute/noncomputable
        // effects. No trace grants publication authority.
        Ok(
            match self.admit_scoped_elaboration(
                parsed.syntax(),
                elaborated,
                options,
                limits,
                scope,
            )? {
                Outcome::Complete(admission) => {
                    Outcome::Complete(ObservedSourceAdmission { admission, traces })
                }
                Outcome::Inconclusive(reason) => Outcome::Inconclusive(reason),
                Outcome::InternalFault(fault) => Outcome::InternalFault(fault),
            },
        )
    }

    pub(crate) fn check_observed_source_example(
        &self,
        parsed: ParsedSourceCommand,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        command_index: usize,
        scope: &fln_elab::source::scope::SourceScope,
    ) -> Result<
        Outcome<(SourceCheck, Vec<fln_elab::source::trace::SourceTrace>)>,
        EngineExecutionError,
    > {
        let mut scope = scope.clone();
        if scope.source_site.is_none() {
            scope.source_site = Some(source_check::source_site(&parsed.reconstruct_original())?);
        }
        let name = fresh_generated_command_name(self.environment(), command_index)?;
        let (observed, shown_in) =
            match elaboration_outcome(fln_elab::source::trace::elaborate_example_with_auxiliaries(
                parsed.syntax(),
                name,
                self.environment(),
                limits.kernel,
                &scope,
            ))? {
                Outcome::Complete(value) => value,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            };
        let fln_elab::source::trace::ObservedExample {
            declaration,
            auxiliary_declarations,
            traces,
        } = observed;
        let Declaration::Defn(definition) = &declaration else {
            return Err(EngineExecutionError::UnexpectedPublication {
                detail: "observed example returned a non-definition candidate",
            });
        };
        let checked_type = definition.base.type_.clone();
        let environment_root = self.deferred_root(options);
        let scratch = if auxiliary_declarations.is_empty() {
            None
        } else {
            match self.admit_source_auxiliaries(&auxiliary_declarations, options, limits)? {
                Outcome::Complete(admission) => admission.map(|batch| batch.engine),
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            }
        };
        scope.native = None;
        Ok(scratch
            .as_ref()
            .unwrap_or(self)
            .admit_declaration(declaration, options, limits)?
            .map_complete(|admission| {
                (
                    SourceCheck {
                        parsed,
                        declaration: admission.declaration,
                        checked_type,
                        environment_root: if scratch.is_some() {
                            environment_root
                        } else {
                            admission.base_logical_root
                        },
                        checker: admission.checker,
                        scope,
                        section_variables: Vec::new(),
                        query_metavariables: 0,
                        notations: Default::default(),
                        rendering_environment: Some(Box::new(shown_in)),
                    },
                    traces,
                )
            }))
    }
}
