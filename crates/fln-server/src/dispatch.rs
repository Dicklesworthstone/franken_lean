//! Bounded JSON-RPC dispatch for the LSP lifecycle and incremental document sync.
//!
//! JSON syntax, document-session authority, pending diagnostic waits, and
//! deterministic wire encoding live in dedicated submodules. The dispatcher is
//! intentionally synchronous: it owns protocol ordering and delegates source
//! checking through one callback.

use std::collections::BTreeMap;
use std::io::{self, BufRead, Write};

use crate::transport;

#[cfg(test)]
mod diagnostic_wait;
#[cfg(test)]
mod incremental;
mod watch;
mod workspace;
pub use workspace::{
    MessageSource, WorkspaceChecker, serve_workspace, serve_workspace_with_source,
};
mod documents;
pub mod semantic;
use documents::CheckSource;
pub use documents::{
    CheckOutcome, OnDocumentCheck, OpenDocumentSource, serve, serve_with_documents,
};
mod json;
mod rpc;
pub use rpc::WidgetModule;
mod session;
mod wait;
mod wire;

use json::{
    BooleanField, DecodedField, DiagnosticCount, Envelope, EnvelopeError, RawField, RequestId,
    RequestIdField, VersionField, content_changes_text, content_changes_text_from,
    diagnostic_count, direct_authority, direct_request_id, direct_uri, direct_version,
    parse_envelope, save_text, text_document_text, text_document_uri, text_document_version,
};
use session::{DocumentSession, RetentionOutcome, SessionRefusal};
use wait::{PendingDiagnosticWaits, WaitRefusal};
use wire::{
    REQUEST_CANCELLED_CODE, REQUEST_FAILED_CODE, SERVER_NOT_INITIALIZED_CODE,
    clear_diagnostics_notification, diagnostic_callback_failure_notification,
    empty_object_response, error_response, error_response_null_id, file_progress_notification,
    initialize_response, invalid_request_response, log_warning, null_response,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ServerState {
    Uninitialized,
    Initializing,
    Running,
    ShuttingDown,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ServerOutcome {
    pub clean: bool,
    pub documents_opened: u64,
    pub documents_changed: u64,
    pub documents_saved: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DiagnosticCompletion {
    Complete,
    Failed,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct DiagnosticFrontier {
    version: i64,
    completion: DiagnosticCompletion,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct CheckedVersion {
    uri: String,
    version: i64,
    completion: DiagnosticCompletion,
}

enum DocumentEventOutcome {
    Checked(CheckedVersion),
    Cancelled { uri: String },
}

/// How an incoming framed LSP message interacts with an active document check
/// for `(active_uri, active_version)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IncomingCheckAction {
    /// A newer edit (`didChange` with `version > active_version` or malformed
    /// payload on `active_uri`) or `didClose` for `active_uri`: actively cancel
    /// the in-flight region, drain it, and discard its result.
    Supersedes,
    /// An edit/notification targeting a different document: buffer in FIFO
    /// arrival order and keep watching for a superseding event on `active_uri`.
    NonBarrier,
    /// A query, wait, explicit save on `active_uri`, cancel-request, shutdown,
    /// exit, or unclassifiable frame: buffer in FIFO order and let the active
    /// check complete before serving this message.
    Barrier,
}

/// Read-only envelope classifier used by async transports (`asupersync`) to
/// decide whether a newly arrived frame supersedes an in-flight check region.
#[must_use]
pub fn classify_incoming_for_active_check(
    frame: &[u8],
    active_uri: &str,
    active_version: i64,
) -> IncomingCheckAction {
    let Ok(text) = std::str::from_utf8(frame) else {
        return IncomingCheckAction::Barrier;
    };
    let Ok(envelope) = parse_envelope(text) else {
        return IncomingCheckAction::Barrier;
    };
    // The FIFO consumer rejects an invalid envelope before handling an edit.
    // Cancelling here would leave the current version with no replacement check.
    if !is_notification(&envelope) {
        return IncomingCheckAction::Barrier;
    }
    let DecodedField::Valid(method) = &envelope.method else {
        return IncomingCheckAction::Barrier;
    };
    match method.as_str() {
        "textDocument/didChange" => match decoded_uri(envelope.params) {
            Ok(uri) if uri == active_uri => match decoded_version(envelope.params) {
                Ok(version) if version > active_version => IncomingCheckAction::Supersedes,
                // Malformed version on the active document triggers invalidation in
                // handle_change; stale non-monotone versions are ignored and never
                // cancel a newer check.
                Err(_) => IncomingCheckAction::Supersedes,
                Ok(_) => IncomingCheckAction::NonBarrier,
            },
            Ok(_) => IncomingCheckAction::NonBarrier,
            Err(_) => IncomingCheckAction::Barrier,
        },
        "textDocument/didClose" => match decoded_uri(envelope.params) {
            Ok(uri) if uri == active_uri => IncomingCheckAction::Supersedes,
            Ok(_) => IncomingCheckAction::NonBarrier,
            Err(_) => IncomingCheckAction::Barrier,
        },
        "textDocument/didOpen" | "textDocument/didSave" => match decoded_uri(envelope.params) {
            Ok(uri) if uri == active_uri => IncomingCheckAction::Barrier,
            Ok(_) => IncomingCheckAction::NonBarrier,
            Err(_) => IncomingCheckAction::Barrier,
        },
        _ => IncomingCheckAction::Barrier,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CallbackMessageClass<'a> {
    CurrentDiagnostics(&'a str),
    DiagnosticOutcome(DiagnosticCompletion),
    Auxiliary,
    Invalid,
}

pub type OnDidOpen<'a> = dyn FnMut(&str, &str) -> Vec<String> + 'a;

fn write_protocol_message(output: &mut dyn Write, message: String) -> io::Result<()> {
    transport::write_message(output, message.as_bytes())
}

fn write_warning(output: &mut dyn Write, message: &str) -> io::Result<()> {
    write_protocol_message(output, log_warning(message))
}

fn write_retention_outcome(output: &mut dyn Write, retention: RetentionOutcome) -> io::Result<()> {
    if let RetentionOutcome::NotRetained(refusal) = retention {
        write_warning(output, refusal.message())?;
    }
    Ok(())
}

fn classify_callback_message<'a>(
    message: &'a str,
    document_uri: &str,
    version: i64,
) -> CallbackMessageClass<'a> {
    let Ok(envelope) = parse_envelope(message) else {
        return CallbackMessageClass::Invalid;
    };
    if !is_notification(&envelope) {
        return CallbackMessageClass::Invalid;
    }
    let DecodedField::Valid(method) = &envelope.method else {
        return CallbackMessageClass::Invalid;
    };
    if matches!(envelope.params, RawField::Invalid) {
        return CallbackMessageClass::Invalid;
    }
    match method.as_str() {
        "$/lean/diagnosticOutcome"
            if !json::diagnostic_version_matches(envelope.params, version)
                || match direct_uri(envelope.params) {
                    DecodedField::Missing => false,
                    DecodedField::Valid(uri) => uri != document_uri,
                    DecodedField::Invalid => true,
                } =>
        {
            CallbackMessageClass::Invalid
        }
        "$/lean/diagnosticOutcome" => match direct_authority(envelope.params) {
            // Canonical zero-diagnostic success is a four-part covenant: schema,
            // outcome:"complete", authority:true, AND an exact unsigned-zero
            // diagnosticCount. A complete outcome missing that count, or carrying
            // any non-zero/non-integer/quoted/overflowing/duplicated count, is not
            // authoritative and is withheld.
            BooleanField::Valid(true)
                if diagnostic_count(envelope.params) == DiagnosticCount::ExactZero =>
            {
                CallbackMessageClass::DiagnosticOutcome(DiagnosticCompletion::Complete)
            }
            // A non-authoritative inconclusive/internal_fault terminal must OMIT
            // the complete-only count. Its details stay visible (it is a valid,
            // failing terminal), but it can never satisfy a diagnostic wait.
            BooleanField::Valid(false)
                if diagnostic_count(envelope.params) == DiagnosticCount::Absent =>
            {
                CallbackMessageClass::DiagnosticOutcome(DiagnosticCompletion::Failed)
            }
            BooleanField::Valid(_) | BooleanField::Missing | BooleanField::Invalid => {
                CallbackMessageClass::Invalid
            }
        },
        "textDocument/publishDiagnostics" => {
            let DecodedField::Valid(uri) = direct_uri(envelope.params) else {
                return CallbackMessageClass::Invalid;
            };
            let Some(array) = json::diagnostic_array(envelope.params) else {
                return CallbackMessageClass::Invalid;
            };
            if uri.is_empty() {
                CallbackMessageClass::Invalid
            } else if uri != document_uri {
                CallbackMessageClass::Auxiliary
            } else if json::diagnostic_version_matches(envelope.params, version) {
                CallbackMessageClass::CurrentDiagnostics(array)
            } else {
                CallbackMessageClass::Invalid
            }
        }
        _ => CallbackMessageClass::Auxiliary,
    }
}

/// Publication, diagnostic waits and the interactive cache must agree on
/// which terminal belongs to this check, regardless of notification order.
fn diagnostic_terminal<'a>(
    classes: impl Iterator<Item = CallbackMessageClass<'a>>,
    mut visit: impl FnMut(json::rpc::diagnostics::DiagnosticFields<'_>) -> Result<(), &'static str>,
) -> Result<(DiagnosticCompletion, bool), &'static str> {
    let mut diagnostics = None;
    let mut outcome = None;
    for class in classes {
        let duplicate = match class {
            CallbackMessageClass::Invalid => {
                return Err("FrankenLean discarded malformed diagnostic callback output");
            }
            CallbackMessageClass::Auxiliary => continue,
            CallbackMessageClass::CurrentDiagnostics(array) => diagnostics.replace(array).is_some(),
            CallbackMessageClass::DiagnosticOutcome(done) => outcome.replace(done).is_some(),
        };
        if duplicate {
            return Err(
                "FrankenLean refused ambiguous diagnostic callback output with duplicate terminal message classes",
            );
        }
    }
    if let Some(array) = diagnostics {
        json::rpc::diagnostics::visit_array(array, |fields| {
            if outcome == Some(DiagnosticCompletion::Complete) {
                return Err("zero-diagnostic outcome contradicts the diagnostic payload");
            }
            visit(fields)
        })?;
        Ok((outcome.unwrap_or(DiagnosticCompletion::Complete), true))
    } else {
        outcome
            .map(|completion| (completion, false))
            .ok_or("current diagnostic processing has no authoritative result")
    }
}

fn check_document(
    output: &mut dyn Write,
    uri: &str,
    version: i64,
    content: &str,
    on_did_open: &mut dyn CheckSource,
    session: &DocumentSession,
    allow_cancel: bool,
) -> io::Result<Option<DiagnosticCompletion>> {
    write_protocol_message(output, file_progress_notification(uri, true))?;
    output.flush()?;
    let notifications = match on_did_open.check_cancellable(
        uri,
        version,
        content,
        &session.sources(),
        allow_cancel,
    ) {
        CheckOutcome::Complete(notifications) => notifications,
        CheckOutcome::Cancelled => {
            write_protocol_message(output, file_progress_notification(uri, false))?;
            output.flush()?;
            return Ok(None);
        }
    };
    let classes = notifications
        .iter()
        .map(|message| classify_callback_message(message, uri, version))
        .collect::<Vec<_>>();
    let terminal = diagnostic_terminal(classes.iter().copied(), |_| Ok(()));
    if let Err(message) = terminal {
        write_warning(output, message)?;
    }
    for (notification, class) in notifications.iter().zip(classes) {
        if terminal.is_ok() || class == CallbackMessageClass::Auxiliary {
            transport::write_message(output, notification.as_bytes())?;
        }
    }
    let (completion, published) = terminal.unwrap_or((DiagnosticCompletion::Failed, false));
    // What was published is about this version, also if the check of it stopped somewhere.
    if !published {
        write_protocol_message(output, clear_diagnostics_notification(uri))?;
    }
    if terminal.is_err() {
        write_protocol_message(output, diagnostic_callback_failure_notification(uri))?;
    }
    write_protocol_message(output, file_progress_notification(uri, false))?;
    output.flush()?;
    Ok(Some(completion))
}

fn complete_waits(output: &mut dyn Write, ids: Vec<RequestId>) -> io::Result<()> {
    for id in ids {
        write_protocol_message(output, empty_object_response(&id))?;
    }
    Ok(())
}

fn fail_waits(output: &mut dyn Write, ids: Vec<RequestId>, message: &str) -> io::Result<()> {
    for id in ids {
        write_protocol_message(output, error_response(&id, REQUEST_FAILED_CODE, message))?;
    }
    Ok(())
}

fn settle_waits(
    output: &mut dyn Write,
    ids: Vec<RequestId>,
    completion: DiagnosticCompletion,
) -> io::Result<()> {
    match completion {
        DiagnosticCompletion::Complete => complete_waits(output, ids),
        DiagnosticCompletion::Failed => fail_waits(
            output,
            ids,
            "diagnostic processing reached a non-authoritative terminal outcome",
        ),
    }
}

fn record_frontier(frontiers: &mut BTreeMap<String, DiagnosticFrontier>, checked: &CheckedVersion) {
    frontiers.insert(
        checked.uri.clone(),
        DiagnosticFrontier {
            version: checked.version,
            completion: checked.completion,
        },
    );
}

fn fail_current_frontier(
    output: &mut dyn Write,
    session: &DocumentSession,
    waits: &mut PendingDiagnosticWaits,
    frontiers: &mut BTreeMap<String, DiagnosticFrontier>,
    uri: &str,
    message: &str,
) -> io::Result<()> {
    if let Some(version) = session.version(uri) {
        frontiers.insert(
            uri.to_string(),
            DiagnosticFrontier {
                version,
                completion: DiagnosticCompletion::Failed,
            },
        );
        fail_waits(output, waits.complete_ready(uri, version), message)?;
    } else {
        frontiers.remove(uri);
    }
    Ok(())
}

fn invalidate_source_and_clear(
    output: &mut dyn Write,
    session: &mut DocumentSession,
    waits: &mut PendingDiagnosticWaits,
    frontiers: &mut BTreeMap<String, DiagnosticFrontier>,
    uri: &str,
    rejected_version: Option<i64>,
    reason: &str,
) -> io::Result<()> {
    let invalidation = match rejected_version {
        Some(version) => session.reject_change(uri, version),
        None => session.invalidate_text(uri),
    };
    match invalidation {
        Ok(()) | Err(SessionRefusal::NotOpen) => {}
        Err(SessionRefusal::NonMonotone) => {
            return write_warning(output, SessionRefusal::NonMonotone.message());
        }
        Err(refusal) => write_warning(output, refusal.message())?,
    }
    write_protocol_message(output, clear_diagnostics_notification(uri))?;
    fail_current_frontier(
        output,
        session,
        waits,
        frontiers,
        uri,
        "diagnostics were invalidated before the requested version could remain authoritative",
    )?;
    write_warning(output, reason)
}

fn decoded_uri(params: RawField<'_>) -> Result<String, &'static str> {
    match text_document_uri(params) {
        DecodedField::Valid(uri) if !uri.is_empty() => Ok(uri),
        DecodedField::Valid(_) => Err("LSP textDocument.uri must not be empty"),
        DecodedField::Missing => Err("LSP textDocument.uri is required"),
        DecodedField::Invalid => Err("LSP textDocument.uri is malformed or ambiguous"),
    }
}

fn decoded_version(params: RawField<'_>) -> Result<i64, &'static str> {
    match text_document_version(params) {
        VersionField::Valid(version) => Ok(version),
        VersionField::Missing => Err("LSP textDocument.version is required"),
        VersionField::Invalid => Err("LSP textDocument.version must be one unambiguous integer"),
    }
}

fn decoded_open_text(params: RawField<'_>) -> Result<String, &'static str> {
    match text_document_text(params) {
        DecodedField::Valid(text) => Ok(text),
        DecodedField::Missing => Err("LSP didOpen requires the complete document text"),
        DecodedField::Invalid => Err("LSP didOpen text is malformed or ambiguous"),
    }
}

fn decoded_change_text(params: RawField<'_>, source: Option<&str>) -> Result<String, &'static str> {
    // Preserve the existing Full-replacement fast path, including the ability
    // to check a snapshot even when the session cannot retain it. Ordered
    // ranged/mixed batches use the same structural decoder and private edit
    // transaction, never a second source authority.
    match content_changes_text(params) {
        DecodedField::Valid(text) => Ok(text),
        DecodedField::Missing | DecodedField::Invalid => content_changes_text_from(params, source),
    }
}

fn decoded_wait_target(params: RawField<'_>) -> Result<(String, i64), &'static str> {
    let uri = match direct_uri(params) {
        DecodedField::Valid(uri) if !uri.is_empty() => uri,
        DecodedField::Valid(_) => return Err("waitForDiagnostics uri must not be empty"),
        DecodedField::Missing => return Err("waitForDiagnostics requires uri"),
        DecodedField::Invalid => {
            return Err("waitForDiagnostics uri is malformed or ambiguous");
        }
    };
    let version = match direct_version(params) {
        VersionField::Valid(version) if version >= 0 => version,
        VersionField::Valid(_) => {
            return Err("waitForDiagnostics version must be a nonnegative integer");
        }
        VersionField::Missing => return Err("waitForDiagnostics requires version"),
        VersionField::Invalid => {
            return Err("waitForDiagnostics version is malformed or ambiguous");
        }
    };
    Ok((uri, version))
}

fn handle_open(
    output: &mut dyn Write,
    session: &mut DocumentSession,
    params: RawField<'_>,
    on_did_open: &mut dyn CheckSource,
) -> io::Result<Option<DocumentEventOutcome>> {
    let uri = match decoded_uri(params) {
        Ok(uri) => uri,
        Err(message) => {
            write_warning(output, message)?;
            return Ok(None);
        }
    };
    let version = match decoded_version(params) {
        Ok(version) => version,
        Err(message) => {
            write_warning(output, message)?;
            return Ok(None);
        }
    };
    let text = match decoded_open_text(params) {
        Ok(text) => text,
        Err(message) => {
            write_warning(output, message)?;
            return Ok(None);
        }
    };

    match session.open(uri.clone(), version, text.clone()) {
        Ok(retention) => {
            write_retention_outcome(output, retention)?;
            match check_document(output, &uri, version, &text, on_did_open, session, true)? {
                Some(completion) => Ok(Some(DocumentEventOutcome::Checked(CheckedVersion {
                    uri,
                    version,
                    completion,
                }))),
                None => Ok(Some(DocumentEventOutcome::Cancelled { uri })),
            }
        }
        Err(refusal) => {
            write_warning(output, refusal.message())?;
            Ok(None)
        }
    }
}

fn handle_change(
    output: &mut dyn Write,
    session: &mut DocumentSession,
    waits: &mut PendingDiagnosticWaits,
    frontiers: &mut BTreeMap<String, DiagnosticFrontier>,
    params: RawField<'_>,
    on_did_open: &mut dyn CheckSource,
) -> io::Result<Option<DocumentEventOutcome>> {
    let uri = match decoded_uri(params) {
        Ok(uri) => uri,
        Err(message) => {
            write_warning(output, message)?;
            return Ok(None);
        }
    };
    if !session.is_open(&uri) {
        write_warning(output, SessionRefusal::NotOpen.message())?;
        return Ok(None);
    }
    let version = match decoded_version(params) {
        Ok(version) => version,
        Err(message) => {
            invalidate_source_and_clear(output, session, waits, frontiers, &uri, None, message)?;
            return Ok(None);
        }
    };
    // A stale event cannot invalidate newer retained source, even when its
    // payload is malformed or its ranges no longer fit the current snapshot.
    if session
        .version(&uri)
        .is_some_and(|current| version <= current)
    {
        write_warning(output, SessionRefusal::NonMonotone.message())?;
        return Ok(None);
    }
    let text = match decoded_change_text(params, session.text(&uri)) {
        Ok(text) => text,
        Err(message) => {
            invalidate_source_and_clear(
                output,
                session,
                waits,
                frontiers,
                &uri,
                Some(version),
                message,
            )?;
            return Ok(None);
        }
    };

    match session.change(&uri, version, text.clone()) {
        Ok(retention) => {
            write_retention_outcome(output, retention)?;
            match check_document(output, &uri, version, &text, on_did_open, session, true)? {
                Some(completion) => Ok(Some(DocumentEventOutcome::Checked(CheckedVersion {
                    uri,
                    version,
                    completion,
                }))),
                None => Ok(Some(DocumentEventOutcome::Cancelled { uri })),
            }
        }
        Err(SessionRefusal::AccountingInvariant) => {
            invalidate_source_and_clear(
                output,
                session,
                waits,
                frontiers,
                &uri,
                Some(version),
                SessionRefusal::AccountingInvariant.message(),
            )?;
            Ok(None)
        }
        Err(refusal) => {
            write_warning(output, refusal.message())?;
            Ok(None)
        }
    }
}

fn handle_save(
    output: &mut dyn Write,
    session: &mut DocumentSession,
    waits: &mut PendingDiagnosticWaits,
    frontiers: &mut BTreeMap<String, DiagnosticFrontier>,
    params: RawField<'_>,
    on_did_open: &mut dyn CheckSource,
) -> io::Result<Option<CheckedVersion>> {
    let uri = match decoded_uri(params) {
        Ok(uri) => uri,
        Err(message) => {
            write_warning(output, message)?;
            return Ok(None);
        }
    };
    let Some(version) = session.version(&uri) else {
        write_warning(output, SessionRefusal::NotOpen.message())?;
        return Ok(None);
    };

    match save_text(params) {
        DecodedField::Valid(text) => match session.save_with_text(&uri, text.clone()) {
            Ok(retention) => {
                write_retention_outcome(output, retention)?;
                let completion =
                    check_document(output, &uri, version, &text, on_did_open, session, false)?
                        .unwrap_or(DiagnosticCompletion::Failed);
                Ok(Some(CheckedVersion {
                    uri,
                    version,
                    completion,
                }))
            }
            Err(SessionRefusal::AccountingInvariant) => {
                write_protocol_message(output, clear_diagnostics_notification(&uri))?;
                fail_current_frontier(
                    output,
                    session,
                    waits,
                    frontiers,
                    &uri,
                    "retained-source accounting failed before diagnostic publication",
                )?;
                write_warning(output, SessionRefusal::AccountingInvariant.message())?;
                Ok(None)
            }
            Err(refusal) => {
                write_warning(output, refusal.message())?;
                Ok(None)
            }
        },
        DecodedField::Missing => {
            let Some(text) = session.text(&uri).map(str::to_owned) else {
                write_protocol_message(output, clear_diagnostics_notification(&uri))?;
                fail_current_frontier(
                    output,
                    session,
                    waits,
                    frontiers,
                    &uri,
                    "no retained source exists for the requested diagnostic version",
                )?;
                write_warning(
                    output,
                    "FrankenLean could not re-check textless didSave because no retained source exists",
                )?;
                return Ok(None);
            };
            let completion =
                check_document(output, &uri, version, &text, on_did_open, session, false)?
                    .unwrap_or(DiagnosticCompletion::Failed);
            Ok(Some(CheckedVersion {
                uri,
                version,
                completion,
            }))
        }
        DecodedField::Invalid => {
            invalidate_source_and_clear(
                output,
                session,
                waits,
                frontiers,
                &uri,
                None,
                "FrankenLean refused malformed didSave text; retained source was invalidated",
            )?;
            Ok(None)
        }
    }
}

fn handle_close(
    output: &mut dyn Write,
    session: &mut DocumentSession,
    frontiers: &mut BTreeMap<String, DiagnosticFrontier>,
    params: RawField<'_>,
) -> io::Result<Option<String>> {
    let uri = match decoded_uri(params) {
        Ok(uri) => uri,
        Err(message) => {
            write_warning(output, message)?;
            return Ok(None);
        }
    };
    match session.close(&uri) {
        Ok(true) => {}
        Ok(false) => write_warning(
            output,
            "FrankenLean received didClose for a document that was not open",
        )?,
        Err(refusal) => write_warning(output, refusal.message())?,
    }
    frontiers.remove(&uri);
    write_protocol_message(output, clear_diagnostics_notification(&uri))?;
    Ok(Some(uri))
}

fn handle_wait_for_diagnostics(
    output: &mut dyn Write,
    session: &DocumentSession,
    waits: &mut PendingDiagnosticWaits,
    frontiers: &BTreeMap<String, DiagnosticFrontier>,
    id: &RequestId,
    params: RawField<'_>,
) -> io::Result<()> {
    if waits.contains(id) {
        return write_protocol_message(
            output,
            error_response(id, -32600, WaitRefusal::DuplicateId.message()),
        );
    }
    let (uri, version) = match decoded_wait_target(params) {
        Ok(target) => target,
        Err(message) => {
            return write_protocol_message(output, error_response(id, -32602, message));
        }
    };
    if !session.is_open(&uri) {
        return write_protocol_message(
            output,
            error_response(
                id,
                REQUEST_FAILED_CODE,
                "waitForDiagnostics requires an open document",
            ),
        );
    }
    if let Some(frontier) = frontiers.get(&uri)
        && frontier.version >= version
    {
        return match frontier.completion {
            DiagnosticCompletion::Complete => {
                write_protocol_message(output, empty_object_response(id))
            }
            DiagnosticCompletion::Failed => write_protocol_message(
                output,
                error_response(
                    id,
                    REQUEST_FAILED_CODE,
                    "diagnostic processing reached a non-authoritative terminal outcome",
                ),
            ),
        };
    }
    match waits.register(id.clone(), uri, version) {
        Ok(()) => Ok(()),
        Err(WaitRefusal::DuplicateId) => write_protocol_message(
            output,
            error_response(id, -32600, WaitRefusal::DuplicateId.message()),
        ),
        Err(WaitRefusal::Capacity) => write_protocol_message(
            output,
            error_response(id, REQUEST_FAILED_CODE, WaitRefusal::Capacity.message()),
        ),
    }
}

fn handle_cancel_request(
    output: &mut dyn Write,
    waits: &mut PendingDiagnosticWaits,
    params: RawField<'_>,
) -> io::Result<()> {
    let id = match direct_request_id(params) {
        RequestIdField::Valid(RequestId::Null) => {
            return write_warning(
                output,
                "FrankenLean ignored $/cancelRequest with a null request id",
            );
        }
        RequestIdField::Valid(id) => id,
        RequestIdField::Absent => {
            return write_warning(
                output,
                "FrankenLean ignored $/cancelRequest without a request id",
            );
        }
        RequestIdField::Invalid => {
            return write_warning(
                output,
                "FrankenLean ignored $/cancelRequest with a malformed or ambiguous request id",
            );
        }
    };
    if let Some(id) = waits.cancel(&id) {
        write_protocol_message(
            output,
            error_response(&id, REQUEST_CANCELLED_CODE, "request cancelled"),
        )?;
    }
    Ok(())
}

fn request_id<'a>(envelope: &'a Envelope<'_>) -> Result<Option<&'a RequestId>, String> {
    match &envelope.id {
        RequestIdField::Absent => Ok(None),
        RequestIdField::Valid(id) => Ok(Some(id)),
        RequestIdField::Invalid => Err(error_response_null_id(
            -32600,
            "invalid or ambiguous JSON-RPC request id",
        )),
    }
}

fn method(envelope: &Envelope<'_>, id: Option<&RequestId>) -> Result<String, String> {
    match &envelope.method {
        DecodedField::Valid(method) if !method.is_empty() => Ok(method.clone()),
        DecodedField::Valid(_) => Err(invalid_request_response(
            id,
            "JSON-RPC method must not be empty",
        )),
        DecodedField::Missing => Err(invalid_request_response(id, "JSON-RPC method is required")),
        DecodedField::Invalid => Err(invalid_request_response(
            id,
            "JSON-RPC method must be one unambiguous string",
        )),
    }
}

fn is_notification(envelope: &Envelope<'_>) -> bool {
    matches!(envelope.id, RequestIdField::Absent) && validate_version(envelope, None).is_ok()
}

fn validate_version(envelope: &Envelope<'_>, id: Option<&RequestId>) -> Result<(), String> {
    match &envelope.jsonrpc {
        DecodedField::Valid(version) if version == "2.0" => Ok(()),
        DecodedField::Valid(_) => Err(invalid_request_response(
            id,
            "unsupported JSON-RPC version; expected 2.0",
        )),
        DecodedField::Missing => Err(invalid_request_response(
            id,
            "missing JSON-RPC version; expected 2.0",
        )),
        DecodedField::Invalid => Err(invalid_request_response(
            id,
            "JSON-RPC version must be one unambiguous string",
        )),
    }
}

fn is_notification_method(method: &str) -> bool {
    matches!(
        method,
        "initialized"
            | "exit"
            | "$/cancelRequest"
            | "$/lean/rpc/keepAlive"
            | "$/lean/rpc/release"
            | "textDocument/didOpen"
            | "textDocument/didChange"
            | "textDocument/didSave"
            | "textDocument/didClose"
            | "workspace/didChangeWatchedFiles"
    )
}

fn is_request_method(method: &str) -> bool {
    matches!(
        method,
        "initialize"
            | "shutdown"
            | "$/lean/plainGoal"
            | "$/lean/plainTermGoal"
            | "$/lean/rpc/connect"
            | "$/lean/rpc/call"
            | "textDocument/completion"
            | "textDocument/definition"
            | "textDocument/documentSymbol"
            | "textDocument/semanticTokens/full"
            | "textDocument/semanticTokens/range"
            | "textDocument/hover"
            | "textDocument/waitForDiagnostics"
    )
}

fn validate_method_role(
    output: &mut dyn Write,
    method: &str,
    id: Option<&RequestId>,
) -> io::Result<bool> {
    if is_notification_method(method) && id.is_some() {
        write_protocol_message(
            output,
            invalid_request_response(id, "this LSP method is a notification, not a request"),
        )?;
        return Ok(false);
    }
    if is_request_method(method) && id.is_none() {
        write_warning(
            output,
            "FrankenLean ignored a request-only LSP method sent as a notification",
        )?;
        return Ok(false);
    }
    Ok(true)
}

fn running_request(output: &mut dyn Write, state: ServerState, id: &RequestId) -> io::Result<bool> {
    match state {
        ServerState::Running => Ok(true),
        ServerState::Uninitialized | ServerState::Initializing => {
            write_protocol_message(
                output,
                error_response(id, SERVER_NOT_INITIALIZED_CODE, "server is not initialized"),
            )?;
            Ok(false)
        }
        ServerState::ShuttingDown => {
            write_protocol_message(
                output,
                error_response(id, -32600, "server is shutting down"),
            )?;
            Ok(false)
        }
    }
}

fn serve_inner(
    input: &mut dyn BufRead,
    output: &mut dyn Write,
    on_did_open: &mut dyn CheckSource,
) -> io::Result<ServerOutcome> {
    let mut source = workspace::BufReadMessageSource(input);
    serve_inner_with_source(&mut source, output, on_did_open)
}

fn serve_inner_with_source(
    input: &mut dyn MessageSource,
    output: &mut dyn Write,
    on_did_open: &mut dyn CheckSource,
) -> io::Result<ServerOutcome> {
    let mut state = ServerState::Uninitialized;
    let mut documents_opened = 0u64;
    let mut documents_changed = 0u64;
    let mut documents_saved = 0u64;
    let mut session = DocumentSession::new();
    let mut waits = PendingDiagnosticWaits::new();
    let mut frontiers = BTreeMap::new();
    let mut file_watcher = watch::Registration::default();
    let mut rpc_sessions = rpc::Sessions::default();

    loop {
        let Some(message) = input.read_message()? else {
            return Ok(ServerOutcome {
                clean: state == ServerState::ShuttingDown,
                documents_opened,
                documents_changed,
                documents_saved,
            });
        };
        let text = match String::from_utf8(message) {
            // Sessions are also checked at use, including after native queries.
            Ok(text) => {
                rpc_sessions.sweep(std::time::Instant::now());
                text
            }
            Err(_) => {
                write_protocol_message(
                    output,
                    error_response_null_id(-32700, "message body is not valid UTF-8 JSON"),
                )?;
                continue;
            }
        };
        let envelope = match parse_envelope(&text) {
            Ok(envelope) => envelope,
            Err(EnvelopeError::MalformedJson) => {
                write_protocol_message(output, error_response_null_id(-32700, "parse error"))?;
                continue;
            }
            Err(EnvelopeError::NotObject) => {
                write_protocol_message(
                    output,
                    error_response_null_id(-32600, "JSON-RPC request must be an object"),
                )?;
                continue;
            }
        };
        let id = match request_id(&envelope) {
            Ok(id) => id,
            Err(response) => {
                write_protocol_message(output, response)?;
                continue;
            }
        };
        if let Err(response) = validate_version(&envelope, id) {
            write_protocol_message(output, response)?;
            continue;
        }
        if file_watcher.consume(output, &text, &envelope)? {
            continue;
        }
        let method = match method(&envelope, id) {
            Ok(method) => method,
            Err(response) => {
                write_protocol_message(output, response)?;
                continue;
            }
        };
        if !validate_method_role(output, &method, id)? {
            continue;
        }
        if method != "textDocument/waitForDiagnostics"
            && let Some(request_id) = id
            && waits.contains(request_id)
        {
            write_protocol_message(
                output,
                error_response(
                    request_id,
                    -32600,
                    "FrankenLean refused a duplicate outstanding JSON-RPC request id",
                ),
            )?;
            continue;
        }

        let before = if on_did_open.tracks_dependencies()
            && state == ServerState::Running
            && id.is_none()
            && matches!(
                method.as_str(),
                "textDocument/didOpen"
                    | "textDocument/didChange"
                    | "textDocument/didSave"
                    | "textDocument/didClose"
            ) {
            Some(workspace::BeforeChange::capture(&session))
        } else {
            None
        };
        let mut checked_event = None;
        let mut cancelled_current = false;
        match (method.as_str(), id, state) {
            ("initialize", Some(request_id), ServerState::Uninitialized) => {
                if on_did_open.semantic_queries()
                    && let Err(problem) = rpc_sessions.configure(envelope.params)
                {
                    write_protocol_message(output, error_response(request_id, -32602, problem))?;
                    continue;
                }
                file_watcher.configure(envelope.params, on_did_open.tracks_dependencies());
                let response = if on_did_open.semantic_queries() {
                    semantic::initialize_response(request_id)
                } else {
                    initialize_response(request_id)
                };
                write_protocol_message(output, response)?;
                state = ServerState::Initializing;
            }
            ("initialize", Some(request_id), _) => {
                write_protocol_message(
                    output,
                    error_response(request_id, -32600, "server already initialized"),
                )?;
            }
            ("initialized", None, ServerState::Initializing) => {
                state = ServerState::Running;
                file_watcher.start(output)?;
            }
            ("initialized", None, _) => {
                write_warning(
                    output,
                    "FrankenLean ignored initialized outside initialization",
                )?;
            }
            ("shutdown", Some(request_id), ServerState::Running) => {
                fail_waits(
                    output,
                    waits.drain_all(),
                    "server shut down before the requested diagnostics version was published",
                )?;
                write_protocol_message(output, null_response(request_id))?;
                state = ServerState::ShuttingDown;
                file_watcher.stop();
                rpc_sessions.clear();
            }
            ("shutdown", Some(request_id), _) => {
                if !running_request(output, state, request_id)? {
                    continue;
                }
            }
            ("exit", None, _) => {
                return Ok(ServerOutcome {
                    clean: state == ServerState::ShuttingDown,
                    documents_opened,
                    documents_changed,
                    documents_saved,
                });
            }
            ("textDocument/didOpen", None, ServerState::Running) => {
                match handle_open(output, &mut session, envelope.params, on_did_open)? {
                    Some(DocumentEventOutcome::Checked(checked)) => {
                        documents_opened = documents_opened.saturating_add(1);
                        rpc_sessions.close(&checked.uri);
                        checked_event = Some(checked.uri.clone());
                        record_frontier(&mut frontiers, &checked);
                        settle_waits(
                            output,
                            waits.complete_ready(&checked.uri, checked.version),
                            checked.completion,
                        )?;
                    }
                    Some(DocumentEventOutcome::Cancelled { uri }) => {
                        documents_opened = documents_opened.saturating_add(1);
                        rpc_sessions.close(&uri);
                        cancelled_current = true;
                    }
                    None => {}
                }
            }
            ("textDocument/didChange", None, ServerState::Running) => {
                match handle_change(
                    output,
                    &mut session,
                    &mut waits,
                    &mut frontiers,
                    envelope.params,
                    on_did_open,
                )? {
                    Some(DocumentEventOutcome::Checked(checked)) => {
                        documents_changed = documents_changed.saturating_add(1);
                        checked_event = Some(checked.uri.clone());
                        record_frontier(&mut frontiers, &checked);
                        settle_waits(
                            output,
                            waits.complete_ready(&checked.uri, checked.version),
                            checked.completion,
                        )?;
                    }
                    Some(DocumentEventOutcome::Cancelled { .. }) => {
                        documents_changed = documents_changed.saturating_add(1);
                        cancelled_current = true;
                    }
                    None => {}
                }
            }
            ("textDocument/didSave", None, ServerState::Running) => {
                if let Some(checked) = handle_save(
                    output,
                    &mut session,
                    &mut waits,
                    &mut frontiers,
                    envelope.params,
                    on_did_open,
                )? {
                    documents_saved = documents_saved.saturating_add(1);
                    checked_event = Some(checked.uri.clone());
                    record_frontier(&mut frontiers, &checked);
                    settle_waits(
                        output,
                        waits.complete_ready(&checked.uri, checked.version),
                        checked.completion,
                    )?;
                }
            }
            ("textDocument/didClose", None, ServerState::Running) => {
                if let Some(uri) =
                    handle_close(output, &mut session, &mut frontiers, envelope.params)?
                {
                    rpc_sessions.close(&uri);
                    fail_waits(
                        output,
                        waits.drain_uri(&uri),
                        "document closed before the requested diagnostics version was published",
                    )?;
                }
            }
            ("workspace/didChangeWatchedFiles", None, ServerState::Running) => {
                if on_did_open.tracks_dependencies() {
                    match json::watched_file_uris(envelope.params) {
                        Ok(uris) if !uris.is_empty() => workspace::refresh(
                            output,
                            &session,
                            &mut waits,
                            &mut frontiers,
                            on_did_open,
                            &uris,
                            None,
                        )?,
                        Ok(_) => {}
                        Err(message) => write_warning(output, message)?,
                    }
                }
            }
            ("textDocument/waitForDiagnostics", Some(request_id), state) => {
                if running_request(output, state, request_id)? {
                    handle_wait_for_diagnostics(
                        output,
                        &session,
                        &mut waits,
                        &frontiers,
                        request_id,
                        envelope.params,
                    )?;
                }
            }
            ("$/cancelRequest", None, ServerState::Running) => {
                handle_cancel_request(output, &mut waits, envelope.params)?;
            }
            ("$/lean/rpc/keepAlive", None, ServerState::Running)
            | ("$/lean/rpc/release", None, ServerState::Running) => {
                if let Err((_, problem)) = rpc_sessions.notify(&method, envelope.params) {
                    write_warning(output, &problem)?;
                }
            }
            (method, None, state) if is_notification_method(method) => {
                let message = match state {
                    ServerState::Uninitialized | ServerState::Initializing => {
                        "FrankenLean ignored an LSP notification before initialization completed"
                    }
                    ServerState::ShuttingDown => {
                        "FrankenLean ignored an LSP notification after shutdown"
                    }
                    ServerState::Running => "FrankenLean ignored an unsupported LSP notification",
                };
                write_warning(output, message)?;
            }
            ("$/lean/plainGoal", Some(request_id), state)
            | ("$/lean/plainTermGoal", Some(request_id), state)
            | ("textDocument/hover", Some(request_id), state)
            | ("textDocument/definition", Some(request_id), state)
            | ("textDocument/documentSymbol", Some(request_id), state)
            | ("textDocument/semanticTokens/full", Some(request_id), state)
            | ("textDocument/semanticTokens/range", Some(request_id), state)
            | ("textDocument/completion", Some(request_id), state) => {
                if running_request(output, state, request_id)? {
                    semantic::handle(
                        output,
                        &session,
                        on_did_open,
                        request_id,
                        &method,
                        envelope.params,
                    )?;
                }
            }
            ("$/lean/rpc/connect", Some(request_id), state)
            | ("$/lean/rpc/call", Some(request_id), state) => {
                if running_request(output, state, request_id)? {
                    write_protocol_message(
                        output,
                        rpc_sessions.request(
                            &method,
                            envelope.params,
                            request_id,
                            &session,
                            on_did_open,
                        ),
                    )?;
                }
            }
            (_, Some(request_id), state) => {
                if running_request(output, state, request_id)? {
                    write_protocol_message(
                        output,
                        error_response(request_id, -32601, "method not found"),
                    )?;
                }
            }
            (_, None, _) => {}
        }
        if !cancelled_current && let Some(before) = before {
            let changed = before.changed(&session, checked_event.as_deref());
            if !changed.is_empty() {
                workspace::refresh(
                    output,
                    &session,
                    &mut waits,
                    &mut frontiers,
                    on_did_open,
                    &changed,
                    checked_event.as_deref(),
                )?;
            }
        }
        output.flush()?;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::transport::write_message;
    use std::io::BufReader;

    fn send(buffer: &mut Vec<u8>, body: &str) {
        write_message(buffer, body.as_bytes()).expect("frame test message");
    }

    fn run_session_with_callback(
        messages: &[&str],
        callback: &mut OnDidOpen<'_>,
    ) -> (ServerOutcome, String) {
        let mut input = Vec::new();
        send(
            &mut input,
            r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#,
        );
        send(
            &mut input,
            r#"{"jsonrpc":"2.0","method":"initialized","params":{}}"#,
        );
        for message in messages {
            send(&mut input, message);
        }
        send(
            &mut input,
            r#"{"jsonrpc":"2.0","id":99,"method":"shutdown"}"#,
        );
        send(&mut input, r#"{"jsonrpc":"2.0","method":"exit"}"#);

        let mut reader = BufReader::new(input.as_slice());
        let mut output = Vec::new();
        let outcome = serve(&mut reader, &mut output, callback).expect("serve test session");
        (
            outcome,
            String::from_utf8(output).expect("UTF-8 protocol output"),
        )
    }

    fn run_session(messages: &[&str]) -> (ServerOutcome, String, Vec<(String, String)>) {
        let mut seen = Vec::new();
        let (outcome, output) = run_session_with_callback(messages, &mut |uri, text| {
            seen.push((uri.to_string(), text.to_string()));
            vec![format!(
                "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/publishDiagnostics\",\"params\":{{\"uri\":{},\"diagnostics\":[]}}}}",
                crate::json_string(uri)
            )]
        });
        (outcome, output, seen)
    }

    #[test]
    fn only_dispatchable_notifications_can_supersede_an_active_check() {
        use IncomingCheckAction::{Barrier, NonBarrier, Supersedes};
        let classify = |prefix: &str, method: &str, version: &str| {
            let frame = format!(
                r#"{{{prefix}"method":"textDocument/{method}","params":{{"textDocument":{{"uri":"file:///A","version":{version}}}}}}}"#
            );
            classify_incoming_for_active_check(frame.as_bytes(), "file:///A", 3)
        };
        for method in ["didChange", "didClose"] {
            for bad in [
                "",
                r#""jsonrpc":"1.0","#,
                r#""jsonrpc":null,"#,
                r#""jsonrpc":"2.0","json\u0072pc":"2.0","#,
                r#""jsonrpc":"2.0","id":7,"#,
            ] {
                assert_eq!(classify(bad, method, "4"), Barrier, "{bad} {method}");
            }
            assert_eq!(classify(r#""jsonrpc":"2.0","#, method, "4"), Supersedes);
        }
        let valid = r#""jsonrpc":"2.0","#;
        assert_eq!(classify(valid, "didChange", "3"), NonBarrier);
        // A dispatchable change with a bad document version invalidates text.
        assert_eq!(classify(valid, "didChange", "null"), Supersedes);
    }

    #[test]
    fn clean_lifecycle_advertises_incremental_sync_and_utf16() {
        let (outcome, output, seen) = run_session(&[]);
        assert!(outcome.clean);
        assert!(seen.is_empty());
        assert!(output.contains("\"positionEncoding\":\"utf-16\""));
        assert!(output.contains("\"change\":2"));
    }

    #[test]
    fn full_document_lifecycle_rechecks_latest_source() {
        let (outcome, output, seen) = run_session(&[
            r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///x.lean","version":1,"text":"v1"}}}"#,
            r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///x.lean","version":2},"contentChanges":[{"text":"v2"}]}}"#,
            r#"{"jsonrpc":"2.0","method":"textDocument/didSave","params":{"textDocument":{"uri":"file:///x.lean"}}}"#,
            r#"{"jsonrpc":"2.0","method":"textDocument/didClose","params":{"textDocument":{"uri":"file:///x.lean"}}}"#,
        ]);
        assert!(outcome.clean);
        assert_eq!(outcome.documents_opened, 1);
        assert_eq!(outcome.documents_changed, 1);
        assert_eq!(outcome.documents_saved, 1);
        assert_eq!(
            seen,
            vec![
                ("file:///x.lean".to_string(), "v1".to_string()),
                ("file:///x.lean".to_string(), "v2".to_string()),
                ("file:///x.lean".to_string(), "v2".to_string()),
            ]
        );
        assert!(output.contains("\"uri\":\"file:///x.lean\",\"diagnostics\":[]"));
    }

    #[test]
    fn stale_change_does_not_replace_authoritative_source() {
        let (outcome, output, seen) = run_session(&[
            r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///x","version":3,"text":"v3"}}}"#,
            r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///x","version":3},"contentChanges":[{"text":"stale"}]}}"#,
            r#"{"jsonrpc":"2.0","method":"textDocument/didSave","params":{"textDocument":{"uri":"file:///x"}}}"#,
        ]);
        assert!(outcome.clean);
        assert_eq!(outcome.documents_changed, 0);
        assert_eq!(outcome.documents_saved, 1);
        assert_eq!(
            seen,
            vec![
                ("file:///x".to_string(), "v3".to_string()),
                ("file:///x".to_string(), "v3".to_string()),
            ]
        );
        assert!(output.contains("non-monotone didChange version"));
    }

    #[test]
    fn parser_errors_are_recoverable_and_use_null_id() {
        let (outcome, output, _) = run_session(&[
            r#"{"jsonrpc":"2.0","id":5,"method":"textDocument/hover","params":{"bad":tru}}"#,
            r#"{"jsonrpc":"2.0","id":6,"method":"textDocument/hover","params":{}}"#,
        ]);
        assert!(outcome.clean);
        assert!(output.contains("\"id\":null,\"error\":{\"code\":-32700"));
        assert!(output.contains("\"id\":6,\"result\":null"));
    }

    #[test]
    fn unsupported_rpc_is_a_typed_request_failure() {
        let (outcome, output, _) = run_session(&[
            r#"{"jsonrpc":"2.0","id":"rpc","method":"$/lean/rpc/connect","params":{}}"#,
        ]);
        assert!(outcome.clean);
        assert!(output.contains("\"id\":\"rpc\",\"error\":{\"code\":-32803"));
        assert!(output.contains("Lean RPC requires a native semantic query provider"));
    }

    #[test]
    fn callback_terminal_detection_is_structural_and_uri_bound() {
        let messages = [
            r#"{"jsonrpc":"2.0","method":"textDocument/publishDiagnostics","params":{"uri":"file:///other","diagnostics":[]}}"#,
            r#"{"jsonrpc":"2.0","method":"window/logMessage","params":{"message":"\"method\":\"textDocument/publishDiagnostics\""}}"#,
        ];
        let (outcome, output) = run_session_with_callback(
            &[
                r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///x","version":1,"text":"source"}}}"#,
            ],
            &mut |_, _| {
                messages
                    .iter()
                    .map(|message| (*message).to_string())
                    .collect()
            },
        );
        assert!(outcome.clean);
        assert!(output.contains("diagnostic-callback-terminal-message"));
        assert!(output.contains("\"uri\":\"file:///x\",\"diagnostics\":[]"));
    }

    #[test]
    fn malformed_callback_output_is_withheld_and_faulted() {
        let (outcome, output) = run_session_with_callback(
            &[
                r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///x","version":1,"text":"source"}}}"#,
            ],
            &mut |_, _| vec!["{malformed-callback".to_string()],
        );
        assert!(outcome.clean);
        assert!(output.contains("discarded malformed diagnostic callback output"));
        assert!(!output.contains("{malformed-callback"));
        assert!(output.contains("diagnostic-callback-terminal-message"));
    }

    #[test]
    fn canonical_complete_outcome_can_pair_with_explicit_diagnostic_clearing() {
        let (outcome, output) = run_session_with_callback(
            &[
                r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///x","version":1,"text":"source"}}}"#,
                r#"{"jsonrpc":"2.0","id":"ready","method":"textDocument/waitForDiagnostics","params":{"uri":"file:///x","version":1}}"#,
            ],
            &mut |uri, _| {
                vec![
                    format!(
                        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/publishDiagnostics\",\"params\":{{\"uri\":{},\"diagnostics\":[]}}}}",
                        crate::json_string(uri)
                    ),
                    r#"{"jsonrpc":"2.0","method":"$/lean/diagnosticOutcome","params":{"schema":"fln.diagnostic-projection/1","outcome":"complete","authority":true,"diagnosticCount":0}}"#.to_string(),
                ]
            },
        );
        assert!(outcome.clean);
        assert!(output.contains("\"id\":\"ready\",\"result\":{}"));
        assert!(!output.contains("duplicate terminal message classes"));
    }

    #[test]
    fn non_authoritative_outcome_fails_wait_even_with_an_explicit_clear() {
        let (outcome, output) = run_session_with_callback(
            &[
                r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///x","version":1,"text":"source"}}}"#,
                r#"{"jsonrpc":"2.0","id":"failed","method":"textDocument/waitForDiagnostics","params":{"uri":"file:///x","version":1}}"#,
            ],
            &mut |uri, _| {
                vec![
                    format!(
                        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/publishDiagnostics\",\"params\":{{\"uri\":{},\"diagnostics\":[]}}}}",
                        crate::json_string(uri)
                    ),
                    r#"{"jsonrpc":"2.0","method":"$/lean/diagnosticOutcome","params":{"schema":"fln.diagnostic-projection/1","outcome":"inconclusive","authority":false,"causeClass":"source-check"}}"#.to_string(),
                ]
            },
        );
        assert!(outcome.clean);
        assert!(output.contains("\"id\":\"failed\",\"error\":{\"code\":-32803"));
        assert!(output.contains("\"authority\":false"));
    }

    #[test]
    fn wait_for_diagnostics_tracks_terminal_authority_not_accepted_text() {
        let mut calls = 0usize;
        let (outcome, output) = run_session_with_callback(
            &[
                r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///x","version":1,"text":"v1"}}}"#,
                r#"{"jsonrpc":"2.0","id":"failed","method":"textDocument/waitForDiagnostics","params":{"uri":"file:///x","version":1}}"#,
                r#"{"jsonrpc":"2.0","method":"textDocument/didSave","params":{"textDocument":{"uri":"file:///x"},"text":"v1"}}"#,
                r#"{"jsonrpc":"2.0","id":"ready","method":"textDocument/waitForDiagnostics","params":{"uri":"file:///x","version":1}}"#,
            ],
            &mut |uri, _| {
                calls += 1;
                if calls == 1 {
                    Vec::new()
                } else {
                    vec![format!(
                        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/publishDiagnostics\",\"params\":{{\"uri\":{},\"diagnostics\":[]}}}}",
                        crate::json_string(uri)
                    )]
                }
            },
        );
        assert!(outcome.clean);
        assert!(output.contains("\"id\":\"failed\",\"error\":{\"code\":-32803"));
        assert!(output.contains("\"id\":\"ready\",\"result\":{}"));
    }

    #[test]
    fn future_wait_completes_only_after_matching_version_publication() {
        let (outcome, output, _) = run_session(&[
            r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///x","version":1,"text":"v1"}}}"#,
            r#"{"jsonrpc":"2.0","id":"future","method":"textDocument/waitForDiagnostics","params":{"uri":"file:///x","version":3}}"#,
            r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///x","version":2},"contentChanges":[{"text":"v2"}]}}"#,
            r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///x","version":3},"contentChanges":[{"text":"v3"}]}}"#,
        ]);
        assert!(outcome.clean);
        assert!(output.contains("\"id\":\"future\",\"result\":{}"));
        assert!(!output.contains("\"id\":\"future\",\"error\""));
    }

    #[test]
    fn pending_wait_can_be_cancelled_by_exact_lexical_id() {
        let (outcome, output, _) = run_session(&[
            r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///x","version":1,"text":"v1"}}}"#,
            r#"{"jsonrpc":"2.0","id":"cancel-me","method":"textDocument/waitForDiagnostics","params":{"uri":"file:///x","version":9}}"#,
            r#"{"jsonrpc":"2.0","method":"$/cancelRequest","params":{"id":"cancel-me"}}"#,
        ]);
        assert!(outcome.clean);
        assert!(output.contains(
            "\"id\":\"cancel-me\",\"error\":{\"code\":-32800,\"message\":\"request cancelled\"}"
        ));
        assert_eq!(output.matches("\"id\":\"cancel-me\"").count(), 1);
    }

    #[test]
    fn closing_a_document_fails_its_pending_waits() {
        let (outcome, output, _) = run_session(&[
            r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///x","version":1,"text":"v1"}}}"#,
            r#"{"jsonrpc":"2.0","id":21,"method":"textDocument/waitForDiagnostics","params":{"uri":"file:///x","version":9}}"#,
            r#"{"jsonrpc":"2.0","method":"textDocument/didClose","params":{"textDocument":{"uri":"file:///x"}}}"#,
        ]);
        assert!(outcome.clean);
        assert!(output.contains("\"id\":21,\"error\":{\"code\":-32803"));
        assert!(output.contains("document closed before the requested diagnostics version"));
    }

    #[test]
    fn requests_before_initialize_are_server_not_initialized() {
        let mut input = Vec::new();
        send(
            &mut input,
            r#"{"jsonrpc":"2.0","id":5,"method":"textDocument/hover","params":{}}"#,
        );
        send(
            &mut input,
            r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#,
        );
        send(
            &mut input,
            r#"{"jsonrpc":"2.0","method":"initialized","params":{}}"#,
        );
        send(
            &mut input,
            r#"{"jsonrpc":"2.0","id":99,"method":"shutdown"}"#,
        );
        send(&mut input, r#"{"jsonrpc":"2.0","method":"exit"}"#);
        let mut reader = BufReader::new(input.as_slice());
        let mut output = Vec::new();
        let outcome =
            serve(&mut reader, &mut output, &mut |_, _| Vec::new()).expect("serve test session");
        let output = String::from_utf8(output).expect("UTF-8 protocol output");
        assert!(outcome.clean);
        assert!(output.contains("\"id\":5,\"error\":{\"code\":-32002"));
    }

    #[test]
    fn rejected_versions_fail_waits_before_later_requests_and_cannot_replay_old_source() {
        let (outcome, output, seen) = run_session(&[
            r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///x","version":1,"text":"original"}}}"#,
            r#"{"jsonrpc":"2.0","id":"pending","method":"textDocument/waitForDiagnostics","params":{"uri":"file:///x","version":5}}"#,
            r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///x","version":5},"contentChanges":[{"text":"partial"},{"text":null}]}}"#,
            r#"{"jsonrpc":"2.0","id":"rejected","method":"textDocument/waitForDiagnostics","params":{"uri":"file:///x","version":5}}"#,
            r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///x","version":4},"contentChanges":[{"text":"stale"}]}}"#,
            r#"{"jsonrpc":"2.0","method":"textDocument/didSave","params":{"textDocument":{"uri":"file:///x"}}}"#,
            r#"{"jsonrpc":"2.0","id":"barrier","method":"textDocument/hover","params":{}}"#,
            r#"{"jsonrpc":"2.0","method":"textDocument/didSave","params":{"textDocument":{"uri":"file:///x"},"text":"recovered"}}"#,
            r#"{"jsonrpc":"2.0","id":"restored","method":"textDocument/waitForDiagnostics","params":{"uri":"file:///x","version":5}}"#,
        ]);
        assert!(outcome.clean);
        assert_eq!(outcome.documents_changed, 0);
        assert_eq!(outcome.documents_saved, 1);
        assert_eq!(
            seen,
            [
                ("file:///x".to_string(), "original".to_string()),
                ("file:///x".to_string(), "recovered".to_string()),
            ]
        );
        let barrier = output.find(r#""id":"barrier","result":null"#).unwrap();
        for id in ["pending", "rejected"] {
            let failure = format!(
                "\"id\":{},\"error\":{{\"code\":-32803",
                crate::json_string(id)
            );
            assert!(
                output.find(&failure).is_some_and(|index| index < barrier),
                "{output}"
            );
            assert_eq!(
                output
                    .matches(&format!("\"id\":{}", crate::json_string(id)))
                    .count(),
                1
            );
        }
        assert!(output.contains(r#""id":"restored","result":{}"#));
    }

    #[test]
    fn failed_edit_only_settles_waits_through_its_version_and_for_its_document() {
        let (outcome, output, seen) = run_session(&[
            r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///x","version":1,"text":"x"}}}"#,
            r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///y","version":1,"text":"y"}}}"#,
            r#"{"jsonrpc":"2.0","id":"future-x","method":"textDocument/waitForDiagnostics","params":{"uri":"file:///x","version":6}}"#,
            r#"{"jsonrpc":"2.0","id":"future-y","method":"textDocument/waitForDiagnostics","params":{"uri":"file:///y","version":2}}"#,
            r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///x","version":5},"contentChanges":null}}"#,
            r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///y","version":2},"contentChanges":[{"text":"Y"}]}}"#,
            r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///x","version":6},"contentChanges":[{"text":"X"}]}}"#,
        ]);
        assert!(outcome.clean);
        assert_eq!(outcome.documents_changed, 2);
        assert_eq!(
            seen.iter()
                .map(|(_, text)| text.as_str())
                .collect::<Vec<_>>(),
            ["x", "y", "Y", "X"]
        );
        for id in ["future-x", "future-y"] {
            assert!(
                output.contains(&format!(
                    "\"id\":{},\"result\":{{}}",
                    crate::json_string(id)
                )),
                "{output}"
            );
            assert!(!output.contains(&format!("\"id\":{},\"error\"", crate::json_string(id))));
        }
    }
}
