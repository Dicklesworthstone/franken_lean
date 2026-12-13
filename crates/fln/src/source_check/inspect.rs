//! Cursor queries use the same checked import closure and command-prefix door
//! as file checking. The unfinished declaration never reaches either admission
//! engine and is never installed into a cache as a completely checked module.
use super::*;
mod completion;
mod ilean;
mod navigation;
mod symbols;
mod tokens;
pub use completion::{
    CompletionLookupLimits, SourceCompletion, SourceCompletionItem, SourceCompletionKind,
};
pub use fln_elab::source::inspect::{
    ExpressionInspector, ObservationKind, ObservedGoal, SourceObservation,
};
pub use fln_elab::source::scope::SourceScope;
pub use ilean::SourceIleanLimits;
use modules::{
    SourceModuleCheckError, SourceModuleCheckLimits, SourceModuleSession, SourceModuleSessionCheck,
};
pub use navigation::{
    DefinitionLookupLimits, SourceDeclarationLocation, SourceDefinition, SourceNavigationInspection,
};
pub use symbols::{DocumentSymbolLimits, SourceCheckedDeclarationOrigin, SourceDocumentSymbol};
pub use tokens::{SemanticTokenKind, SemanticTokenLimits, SourceSemanticToken};

/// The prefix is checked; the observation is provisional elaboration state.
/// In particular, `Goals { goals: [] }` is not a proof-checking certificate.
#[derive(Debug)]
pub struct SourceInspection {
    pub prefix: SourceModuleSessionCheck,
    pub scope: SourceScope,
    /// Original source bytes; normalized parser coordinates never escape here.
    pub observation: Option<SourceObservation>,
}

pub(super) fn module(
    session: &mut SourceModuleSession,
    modules: &[SourceModuleInput<'_>],
    entry: &Name,
    offset: usize,
    kind: ObservationKind,
    limits: SourceModuleCheckLimits,
) -> Result<Outcome<SourceInspection>, SourceModuleCheckError> {
    let mut total = 0usize;
    for module in modules {
        total = total
            .checked_add(module.source.len())
            .filter(|bytes| *bytes <= limits.source.max_bytes)
            .ok_or(SourceModuleCheckError::Limit {
                resource: "source bytes",
                limit: limits.source.max_bytes,
            })?;
    }
    let Some(index) = modules.iter().position(|module| module.name == entry) else {
        return Err(SourceModuleCheckError::MissingModule {
            importer: entry.clone(),
            module: entry.clone(),
        });
    };
    let source = modules[index].source;
    let scope_error = |message: &str| SourceModuleCheckError::Source {
        module: entry.clone(),
        error: SourceCheckError::Scope {
            file: 0,
            command: 0,
            offset,
            message: message.to_owned(),
        },
    };
    let text =
        std::str::from_utf8(source).map_err(|_| scope_error("inspection source is not UTF-8"))?;
    if offset > source.len() || !text.is_char_boundary(offset) {
        return Err(scope_error(
            "inspection position is not a source byte boundary",
        ));
    }
    let header =
        modules::parse_source_header(source).map_err(|error| SourceModuleCheckError::Header {
            module: entry.clone(),
            error,
        })?;
    let body = &source[header.body_start.0..];
    let commands = fln_parse::command_scope::partition(body).map_err(|error| {
        SourceModuleCheckError::Header {
            module: entry.clone(),
            error,
        }
    })?;
    if commands.len() > limits.source.max_commands {
        return Err(SourceModuleCheckError::Limit {
            resource: "commands",
            limit: limits.source.max_commands,
        });
    }
    let selected = commands
        .iter()
        .enumerate()
        .rev()
        .find(|(_, (start, _))| header.body_start.0 + start.0 <= offset);
    let prefix_end = selected.map_or(header.body_start.0, |(_, (start, _))| {
        header.body_start.0 + start.0
    });
    let mut inputs = modules.to_vec();
    inputs[index].source = &source[..prefix_end];
    let prefix = match session.check(&inputs, entry)? {
        Outcome::Complete(result) => result,
        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
    };
    // Replaying controls against the final environment moves every scoped
    // activation after later global registrations and loses checked variables.
    // The successful prefix (including a cache hit) owns the exact lexical state.
    let mut scope = prefix.checked.checked.scope.clone();
    let mut observation = None;
    if let Some((command_index, (_, command))) = selected {
        let control = fln_parse::command_scope::parse(command).map_err(|error| {
            SourceModuleCheckError::Header {
                module: entry.clone(),
                error,
            }
        })?;
        if control.is_none() {
            let parsed = fln_parse::parse_definition(command).map_err(|error| {
                SourceModuleCheckError::Source {
                    module: entry.clone(),
                    error: SourceCheckError::Command {
                        file: 0,
                        command: command_index,
                        offset: prefix_end + error.primary_offset().map_or(0, |at| at.0),
                        error: Box::new(EngineExecutionError::Frontend(
                            DefinitionFrontendError::Parse(error),
                        )),
                    },
                }
            })?;
            scope = scope.for_declaration(parsed.syntax()).map_err(|error| {
                SourceModuleCheckError::Source {
                    module: entry.clone(),
                    error: SourceCheckError::Command {
                        file: 0,
                        command: command_index,
                        offset: prefix_end,
                        error: Box::new(EngineExecutionError::Frontend(
                            DefinitionFrontendError::Elaborate(error),
                        )),
                    },
                }
            })?;
            let public_theorem =
                scope.exports_declaration() && fln_elab::source::is_theorem(parsed.syntax());
            let public_instance =
                scope.exports_declaration() && fln_elab::source::is_instance(parsed.syntax());
            let hidden_definition = scope.exports_declaration()
                && !scope.expose_definitions
                && fln_elab::source::is_definition_body(parsed.syntax());
            let private_scope = scope.clone();
            let environment = if scope.exports_declaration() {
                scope.instance_scopes = prefix
                    .checked
                    .public_scope
                    .as_ref()
                    .ok_or_else(|| {
                        scope_error("checked public scope prefix is unavailable for inspection")
                    })?
                    .instance_scopes
                    .clone();
                prefix.checked.public_environment.as_ref().ok_or_else(|| {
                    scope_error("checked public source prefix is unavailable for inspection")
                })?
            } else {
                prefix.checked.checked.engine.environment()
            };
            // A CR removed by CRLF normalization has no parser coordinate.
            if let Some(position) = parsed
                .source_view()
                .from_original(fln_parse::BytePos(offset - prefix_end))
            {
                let mut private_body = false;
                let observed = if public_instance {
                    fln_elab::source::inspect::public_instance(
                        parsed.syntax(),
                        &fln_elab::source::TheoremWorlds {
                            public: environment,
                            private: prefix.checked.checked.engine.environment(),
                            public_scope: &scope,
                            private_scope: &private_scope,
                        },
                        limits.source.admission.kernel,
                        position.0,
                        kind,
                    )
                    .map(|inspected| {
                        private_body = inspected.private_body;
                        inspected.observation
                    })
                } else if hidden_definition {
                    fln_elab::source::inspect::public_definition(
                        parsed.syntax(),
                        &fln_elab::source::TheoremWorlds {
                            public: environment,
                            private: prefix.checked.checked.engine.environment(),
                            public_scope: &scope,
                            private_scope: &private_scope,
                        },
                        limits.source.admission.kernel,
                        position.0,
                        kind,
                    )
                    .map(|inspected| {
                        private_body = inspected.private_body;
                        inspected.observation
                    })
                } else if public_theorem {
                    fln_elab::source::inspect::public_theorem(
                        parsed.syntax(),
                        &fln_elab::source::TheoremWorlds {
                            public: environment,
                            private: prefix.checked.checked.engine.environment(),
                            public_scope: &scope,
                            private_scope: &private_scope,
                        },
                        limits.source.admission.kernel,
                        position.0,
                        kind,
                    )
                } else {
                    fln_elab::source::inspect::declaration(
                        parsed.syntax(),
                        environment,
                        limits.source.admission.kernel,
                        &scope,
                        position.0,
                        kind,
                    )
                };
                let inspected = source_records::elaboration_outcome(observed).map_err(|error| {
                    SourceModuleCheckError::Source {
                        module: entry.clone(),
                        error: SourceCheckError::Command {
                            file: 0,
                            command: command_index,
                            offset: prefix_end,
                            error: Box::new(error),
                        },
                    }
                })?;
                observation = match inspected {
                    Outcome::Complete(observation) => observation,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
                if let Some(observation) = &mut observation {
                    let range = match observation {
                        SourceObservation::Goals { range, .. }
                        | SourceObservation::Term { range, .. }
                        | SourceObservation::Completion { range, .. } => range,
                    };
                    let view = parsed.source_view();
                    let start = view.to_original(fln_parse::BytePos(range.start)).0;
                    // A half-open endpoint follows the last INCLUDED byte. At a
                    // normalized LF, to_original(end) names the original LF,
                    // inside CRLF, rather than the end of the preceding token.
                    // Keep point observations empty and map nonempty spans via
                    // their last byte; byte maps do not require scalar boundaries.
                    let end = if range.start == range.end {
                        start
                    } else {
                        view.to_original(fln_parse::BytePos(range.end - 1)).0 + 1
                    };
                    *range = prefix_end + start..prefix_end + end;
                }
                if private_body
                    || (public_theorem
                        && fln_parse::command_scope::modifiers::theorem_body_start(command)
                            .map_err(|error| scope_error(&error.to_string()))?
                            .is_some_and(|body| offset - prefix_end >= body))
                {
                    scope.instance_scopes = private_scope.instance_scopes;
                }
            }
        }
    }
    Ok(Outcome::Complete(SourceInspection {
        prefix,
        scope,
        observation,
    }))
}
