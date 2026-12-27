//! Native proof-library diagnostics on an `asupersync` `Cx`-region effect plane
//! (bead `fln-otk7`).
//!
//! Each document check generation opens an owned `asupersync::cx::ChildRegion`
//! on a stack-calibrated runtime worker and passes a `Cx`-backed
//! [`crate::runtime_plane::CxCancellationProbe`] into
//! the ordinary or imported-macro source checker. When a superseding `didChange` or
//! `didClose` arrives while checking, the server cancels the old generation's
//! child region, awaits full region drain and quiescence, discards stale output
//! without acquiring publication authority, and serves the newer generation in a
//! fresh child region.
//!
//! A document is run as `lean` runs a file, its `#eval`s included, and shows the same messages
//! ([`crate::lean_messages`]). What each command found is kept
//! ([`fln::source_check::modules::document`]), so that a check after an edit begins with the first
//! command that is no longer what it was.
//!
//! A document whose imports include `.olean` modules is checked against that import
//! world, resolved and obtained exactly as `fln check-source` obtains it, under the
//! `reuse-verified` posture (bead `fln-uyuz`). The world's bytes are read again unless
//! their `ClosureStamp` shows that no file changed; the worker reuses a bounded set of
//! sessions only when the corresponding closure is byte-identical. Switching between documents does
//! not discard another document's admitted world or checked source prefixes.
use super::imports::EditorWorld;
use super::imports::editor::{self, Sources};
use super::*;
use crate::lean_messages::{self, Kind, Message};
use crate::runtime_plane::{
    CxCancellationProbe, IncomingTransport, RegionCounters, RuntimeEvent, RuntimeEventSink,
    build_effect_runtime, cancel_reason, shutdown_runtime,
};
use asupersync::Cx;
use asupersync::cx::ChildRegionSpec;
use asupersync::runtime::Runtime;
use fln::source_check::modules::document::Document;
use fln::source_check::modules::execution::SourceProgramLimits;
use fln::source_check::modules::imported::SourceOleanImport;
use fln::source_check::modules::reuse::{ImportPosture, ImportPostureReport};
use fln::source_check::modules::{
    SourceModuleCacheLimits, SourceModuleCheckError, SourceModuleCheckLimits,
    SourceModuleDeferredMacroInputs, SourceModuleSession, SourceModuleSessionCheck,
};
use fln_server::dispatch::{
    CheckOutcome, IncomingCheckAction, OpenDocumentSource, classify_incoming_for_active_check,
};
use std::collections::{BTreeMap, VecDeque};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};

mod completion;
mod dependencies;
mod interactive;
mod navigation;
mod render;
mod tokens;
use fln::source_check::inspect::{ObservationKind, SourceObservation};
use fln_server::dispatch::semantic::{Answer, Query, QueryKind};

enum CheckRunOutcome {
    Completed {
        messages: Vec<String>,
        cache_hit: Option<bool>,
        authoritative: bool,
    },
    Cancelled,
}

pub(crate) struct Checker {
    runtime: Option<Arc<Runtime>>,
    sessions: Arc<Mutex<Sessions>>,
    transport: Option<Arc<Mutex<IncomingTransport>>>,
    counters: Arc<RegionCounters>,
    sink: RuntimeEventSink,
    generations: BTreeMap<String, u64>,
    dependencies: dependencies::Dependencies,
    /// Live per-URI lossless Rope + GrammarEpoch incremental parser state (plan §9.1–§9.3).
    incremental_docs: BTreeMap<String, fln_syntax::incremental::IncrementalDocument>,
    last_edit_reports: BTreeMap<String, fln_syntax::incremental::EditReport>,
}

impl Drop for Checker {
    fn drop(&mut self) {
        if let Some(runtime) = self.runtime.take()
            && let Ok(owned) = Arc::try_unwrap(runtime)
        {
            shutdown_runtime(owned);
        }
    }
}

impl Checker {
    pub(crate) fn new() -> Self {
        Self {
            runtime: None,
            sessions: Arc::new(Mutex::new(Sessions::default())),
            transport: None,
            counters: Arc::new(RegionCounters::new()),
            sink: RuntimeEventSink::from_env(),
            generations: BTreeMap::new(),
            dependencies: dependencies::Dependencies::default(),
            incremental_docs: BTreeMap::new(),
            last_edit_reports: BTreeMap::new(),
        }
    }

    pub(crate) fn with_runtime(
        runtime: Arc<Runtime>,
        transport: Option<Arc<Mutex<IncomingTransport>>>,
        counters: Arc<RegionCounters>,
        sink: RuntimeEventSink,
    ) -> Self {
        Self {
            runtime: Some(runtime),
            sessions: Arc::new(Mutex::new(Sessions::default())),
            transport,
            counters,
            sink,
            generations: BTreeMap::new(),
            dependencies: dependencies::Dependencies::default(),
            incremental_docs: BTreeMap::new(),
            last_edit_reports: BTreeMap::new(),
        }
    }

    /// Update the live per-URI lossless Rope + `GrammarEpoch` incremental document
    /// by diffing the minimal UTF-8 byte replacement window against the prior state.
    fn sync_incremental_document(&mut self, uri: &str, text: &str) {
        use fln_syntax::incremental::{IncrementalConfig, IncrementalDocument};
        use fln_syntax::source::{BytePos, ByteSpan};

        let config = IncrementalConfig::default();
        if let Some(doc) = self.incremental_docs.get_mut(uri) {
            let old = doc.to_string_lossless();
            if old == text {
                return;
            }
            let old_bytes = old.as_bytes();
            let new_bytes = text.as_bytes();
            let min_len = old_bytes.len().min(new_bytes.len());
            let mut prefix = 0usize;
            while prefix < min_len && old_bytes[prefix] == new_bytes[prefix] {
                prefix += 1;
            }
            while prefix > 0 && (!old.is_char_boundary(prefix) || !text.is_char_boundary(prefix)) {
                prefix -= 1;
            }
            let mut suffix = 0usize;
            let max_suffix = min_len - prefix;
            while suffix < max_suffix
                && old_bytes[old_bytes.len() - 1 - suffix]
                    == new_bytes[new_bytes.len() - 1 - suffix]
            {
                suffix += 1;
            }
            let mut old_end = old_bytes.len() - suffix;
            let mut new_end = new_bytes.len() - suffix;
            while old_end < old_bytes.len() && !old.is_char_boundary(old_end) {
                old_end += 1;
            }
            while new_end < new_bytes.len() && !text.is_char_boundary(new_end) {
                new_end += 1;
            }
            if prefix <= old_end
                && prefix <= new_end
                && let Some(span) = ByteSpan::new(BytePos(prefix), BytePos(old_end))
                && let Ok(report) = doc.apply_edit(span, &text[prefix..new_end])
            {
                self.last_edit_reports.insert(uri.to_owned(), report);
                return;
            }
        }
        if let Ok(fresh) = IncrementalDocument::from_utf8(text.as_bytes(), config) {
            self.incremental_docs.insert(uri.to_owned(), fresh);
            self.last_edit_reports.remove(uri);
        }
    }

    fn ensure_runtime(&mut self) -> Result<Arc<Runtime>, String> {
        if let Some(runtime) = &self.runtime {
            return Ok(Arc::clone(runtime));
        }
        // `.olean` worlds are admitted, or their records re-proved, on the
        // calibrated runtime worker under the `.olean` depth budget, as
        // `lake build`'s worker does. Source checking keeps its own budget.
        let stack_bytes = OLEAN_CHECK_KERNEL_STACK_BYTES.max(SOURCE_RUN_KERNEL_STACK_BYTES);
        let runtime = Arc::new(build_effect_runtime("fln-lsp-asupersync", 2, stack_bytes)?);
        self.runtime = Some(Arc::clone(&runtime));
        Ok(runtime)
    }

    fn next_generation(&mut self, uri: &str) -> u64 {
        let entry = self.generations.entry(uri.to_owned()).or_insert(0);
        *entry = entry.saturating_add(1);
        *entry
    }

    pub(crate) fn check(
        &mut self,
        uri: &str,
        text: &str,
        documents: &[OpenDocumentSource<'_>],
    ) -> Vec<String> {
        match self.check_cancellable_inner(uri, None, text, documents, false) {
            CheckOutcome::Complete(messages) => messages,
            CheckOutcome::Cancelled => Vec::new(),
        }
    }

    fn check_cancellable_inner(
        &mut self,
        uri: &str,
        document_version: Option<i64>,
        text: &str,
        documents: &[OpenDocumentSource<'_>],
        allow_cancel: bool,
    ) -> CheckOutcome {
        let version = document_version.unwrap_or(0);
        self.sync_incremental_document(uri, text);
        self.dependencies.begin(uri, documents);
        if text.len() > SOURCE_RUN_DEFAULT_MAX_BYTES {
            return CheckOutcome::Complete(project(
                uri,
                text,
                document_version,
                &nonanswer("resource", "editor source exceeds its byte limit"),
            ));
        }
        // Header parsing uses the complete lexical source view. Keep its exact
        // error offset instead of flattening a syntax error into an I/O failure.
        match fln::source_check::modules::parse_source_header(text.as_bytes()) {
            Ok(header) if header.imports.is_empty() && header.prelude => {
                self.dependencies.no_imports(uri)
            }
            Ok(_) => {}
            Err(error) => {
                return CheckOutcome::Complete(project(
                    uri,
                    text,
                    document_version,
                    &header_failure(uri, text.as_bytes(), &error),
                ));
            }
        }
        let sources = match editor::load(uri, text, documents, SOURCE_RUN_DEFAULT_MAX_BYTES) {
            Ok(sources) => sources,
            Err(error) => {
                let snapshot = failure(uri, text.as_bytes(), 0, None, error.class, &error.detail);
                return CheckOutcome::Complete(project(uri, text, document_version, &snapshot));
            }
        };
        self.dependencies
            .loaded(uri, &sources.uris, &sources.absent_sources);

        let runtime = match self.ensure_runtime() {
            Ok(runtime) => runtime,
            Err(error) => {
                return CheckOutcome::Complete(project(
                    uri,
                    text,
                    document_version,
                    &nonanswer("resource", &error),
                ));
            }
        };

        let request_id = self.counters.next_request_id();
        let generation = self.next_generation(uri);
        let sessions = Arc::clone(&self.sessions);
        let transport = self.transport.clone();
        let counters = Arc::clone(&self.counters);
        let sink = self.sink.clone();
        let uri_owned = uri.to_owned();

        let outcome = runtime.block_on(async move {
            let root_cx = Cx::current().expect("asupersync runtime Cx");
            let child = match root_cx.open_child_region(ChildRegionSpec::inherit()).await {
                Ok(child) => child,
                Err(error) => {
                    return Ok(CheckOutcome::Complete(project(
                        &uri_owned,
                        text,
                        document_version,
                        &nonanswer(
                            "resource",
                            &format!("could not open proof-check region: {error:?}"),
                        ),
                    )));
                }
            };
            let region_id = format!("{:?}", child.region_id());
            let (active_regions, live_tasks_before) = counters.on_region_opened();

            // Check any already-buffered FIFO frames before starting work.
            let mut pre_superseded = false;
            let mut watch_incoming = allow_cancel && transport.is_some();
            if watch_incoming
                && let Some(transport_arc) = &transport
                && let Ok(mut guard) = transport_arc.lock()
            {
                let mut inspected = VecDeque::new();
                while let Some(frame) = guard.pop_deferred() {
                    if let Ok(Some(ref bytes)) = frame {
                        match classify_incoming_for_active_check(bytes, &uri_owned, version) {
                            IncomingCheckAction::Supersedes => {
                                pre_superseded = true;
                            }
                            IncomingCheckAction::Barrier => {
                                watch_incoming = false;
                            }
                            IncomingCheckAction::NonBarrier => {}
                        }
                    } else {
                        watch_incoming = false;
                    }
                    inspected.push_back(frame);
                    if pre_superseded || !watch_incoming {
                        break;
                    }
                }
                while let Some(frame) = guard.pop_deferred() {
                    inspected.push_back(frame);
                }
                for frame in inspected {
                    guard.push_deferred(frame);
                }
            }

            if pre_superseded {
                sink.record(RuntimeEvent {
                    subsystem: "lsp",
                    event: "region_opened",
                    request_id,
                    target: uri_owned.clone(),
                    version: Some(version),
                    generation,
                    region_id: region_id.clone(),
                    cancellation_outcome: "none",
                    cache_hit: None,
                    active_regions,
                    live_tasks: live_tasks_before,
                    authoritative_publication: false,
                    detail: None,
                });
                let _ = child.cancel(cancel_reason("superseded before check start"));
                let _ = child.close().await;
                let (active_regions, live_tasks) = counters.on_region_drained(true);
                sink.record(RuntimeEvent {
                    subsystem: "lsp",
                    event: "region_cancelled_and_drained",
                    request_id,
                    target: uri_owned,
                    version: Some(version),
                    generation,
                    region_id,
                    cancellation_outcome: "cancelled_before_start",
                    cache_hit: None,
                    active_regions,
                    live_tasks,
                    authoritative_publication: false,
                    detail: None,
                });
                return Ok(CheckOutcome::Cancelled);
            }

            let cancel_flag = Arc::new(AtomicBool::new(false));
            let task_cancel = Arc::clone(&cancel_flag);
            let started_flag = Arc::new(AtomicBool::new(false));
            let task_started = Arc::clone(&started_flag);
            let live_tasks = counters.on_task_spawned();
            sink.record(RuntimeEvent {
                subsystem: "lsp",
                event: "region_opened",
                request_id,
                target: uri_owned.clone(),
                version: Some(version),
                generation,
                region_id: region_id.clone(),
                cancellation_outcome: "none",
                cache_hit: None,
                active_regions,
                live_tasks,
                authoritative_publication: false,
                detail: None,
            });

            let mut task = match child.cx().spawn(move |task_cx| async move {
                task_started.store(true, Ordering::SeqCst);
                let probe = CxCancellationProbe::new(task_cx, task_cancel);
                let Ok(mut guard) = sessions.lock() else {
                    return Err("proof worker session lock poisoned".to_owned());
                };
                Ok(check_sources_with_cancel(
                    &mut guard,
                    &sources,
                    document_version,
                    Some(&probe),
                ))
            }) {
                Ok(task) => task,
                Err(error) => {
                    let _ = counters.on_task_drained();
                    let _ = child.close().await;
                    let (active_regions, live_tasks) = counters.on_region_drained(false);
                    sink.record(RuntimeEvent {
                        subsystem: "lsp",
                        event: "region_failed",
                        request_id,
                        target: uri_owned.clone(),
                        version: Some(version),
                        generation,
                        region_id,
                        cancellation_outcome: "none",
                        cache_hit: None,
                        active_regions,
                        live_tasks,
                        authoritative_publication: false,
                        detail: Some(format!("spawn failed: {error:?}")),
                    });
                    return Ok(CheckOutcome::Complete(project(
                        &uri_owned,
                        text,
                        document_version,
                        &nonanswer(
                            "resource",
                            &format!("could not spawn proof-check task: {error:?}"),
                        ),
                    )));
                }
            };

            let mut superseded = false;
            let join_outcome = if watch_incoming {
                let mut join_fut = std::pin::pin!(task.join(&root_cx));
                let raced = std::future::poll_fn(|poll_cx| {
                    use std::future::Future;
                    use std::task::Poll;
                    if let Poll::Ready(res) = join_fut.as_mut().poll(poll_cx) {
                        return Poll::Ready(Some(res));
                    }
                    if watch_incoming
                        && let Some(transport_arc) = &transport
                        && let Ok(mut guard) = transport_arc.lock()
                    {
                        loop {
                            match guard.receiver_mut().poll_recv(&root_cx, poll_cx) {
                                Poll::Ready(Ok(frame)) => {
                                    let action = match &frame {
                                        Ok(Some(bytes)) => classify_incoming_for_active_check(
                                            bytes, &uri_owned, version,
                                        ),
                                        _ => IncomingCheckAction::Barrier,
                                    };
                                    guard.push_deferred(frame);
                                    match action {
                                        IncomingCheckAction::Supersedes => {
                                            return Poll::Ready(None);
                                        }
                                        IncomingCheckAction::NonBarrier => continue,
                                        IncomingCheckAction::Barrier => {
                                            watch_incoming = false;
                                            break;
                                        }
                                    }
                                }
                                Poll::Ready(Err(_)) => {
                                    guard.push_deferred(Ok(None));
                                    watch_incoming = false;
                                    break;
                                }
                                Poll::Pending => break,
                            }
                        }
                    }
                    Poll::Pending
                })
                .await;
                match raced {
                    Some(res) => res,
                    None => {
                        superseded = true;
                        cancel_flag.store(true, Ordering::SeqCst);
                        let _ =
                            child.cancel(cancel_reason("superseded by newer document generation"));
                        join_fut.await
                    }
                }
            } else {
                task.join(&root_cx).await
            };

            let _ = counters.on_task_drained();
            let _ = child.close().await;
            let (active_regions, live_tasks) = counters.on_region_drained(superseded);

            if superseded {
                let (cancellation_outcome, cache_hit) = match &join_outcome {
                    Ok(Ok(CheckRunOutcome::Cancelled)) => (
                        if started_flag.load(Ordering::Acquire) {
                            "cancelled_active"
                        } else {
                            "cancelled_before_start"
                        },
                        None,
                    ),
                    Ok(Ok(CheckRunOutcome::Completed {
                        cache_hit: Some(true),
                        ..
                    })) => ("cancelled_after_cache_hit", Some(true)),
                    Ok(Ok(CheckRunOutcome::Completed { cache_hit, .. })) => {
                        ("raced_with_completion_discarded", *cache_hit)
                    }
                    _ => ("cancelled_active", None),
                };
                sink.record(RuntimeEvent {
                    subsystem: "lsp",
                    event: "region_cancelled_and_drained",
                    request_id,
                    target: uri_owned,
                    version: Some(version),
                    generation,
                    region_id,
                    cancellation_outcome,
                    cache_hit,
                    active_regions,
                    live_tasks,
                    authoritative_publication: false,
                    detail: None,
                });
                return Ok(CheckOutcome::Cancelled);
            }

            match join_outcome {
                Ok(Ok(CheckRunOutcome::Completed {
                    messages,
                    cache_hit,
                    authoritative,
                })) => {
                    sink.record(RuntimeEvent {
                        subsystem: "lsp",
                        event: "region_completed",
                        request_id,
                        target: uri_owned,
                        version: Some(version),
                        generation,
                        region_id,
                        cancellation_outcome: "none",
                        cache_hit,
                        active_regions,
                        live_tasks,
                        authoritative_publication: authoritative,
                        detail: None,
                    });
                    Ok(CheckOutcome::Complete(messages))
                }
                Ok(Ok(CheckRunOutcome::Cancelled)) => {
                    sink.record(RuntimeEvent {
                        subsystem: "lsp",
                        event: "region_cancelled_and_drained",
                        request_id,
                        target: uri_owned,
                        version: Some(version),
                        generation,
                        region_id,
                        cancellation_outcome: "cancelled_active",
                        cache_hit: None,
                        active_regions,
                        live_tasks,
                        authoritative_publication: false,
                        detail: None,
                    });
                    Ok(CheckOutcome::Cancelled)
                }
                Ok(Err(detail)) => {
                    sink.record(RuntimeEvent {
                        subsystem: "lsp",
                        event: "region_failed",
                        request_id,
                        target: uri_owned,
                        version: Some(version),
                        generation,
                        region_id,
                        cancellation_outcome: "none",
                        cache_hit: None,
                        active_regions,
                        live_tasks,
                        authoritative_publication: false,
                        detail: Some(detail.clone()),
                    });
                    Err(detail)
                }
                Err(error) => {
                    let detail = format!("proof worker stopped without a result: {error:?}");
                    sink.record(RuntimeEvent {
                        subsystem: "lsp",
                        event: "region_failed",
                        request_id,
                        target: uri_owned,
                        version: Some(version),
                        generation,
                        region_id,
                        cancellation_outcome: "none",
                        cache_hit: None,
                        active_regions,
                        live_tasks,
                        authoritative_publication: false,
                        detail: Some(detail.clone()),
                    });
                    Err(detail)
                }
            }
        });

        match outcome {
            Ok(outcome) => outcome,
            Err(_) => {
                // A faulted worker never leaves a previous success authoritative.
                // Reset sessions so a later check starts from a fresh import world.
                self.sessions = Arc::new(Mutex::new(Sessions::default()));
                CheckOutcome::Complete(project(
                    uri,
                    text,
                    document_version,
                    &fault("lsp-proof-worker", "proof worker stopped without a result"),
                ))
            }
        }
    }
}

/// The notifications for one check of a document. A message has the text that `lean` prints. What is
/// more is said beside it, in its `data`.
fn project(
    uri: &str,
    text: &str,
    version: Option<i64>,
    snapshot: &ProjectionSnapshot,
) -> Vec<String> {
    let request = ProjectionRequest {
        epoch: fln_core::diag::DiagnosticEpoch::V4_32_0,
        mode: match snapshot {
            ProjectionSnapshot::Complete { .. } => Mode::Faithful,
            _ => Mode::Sound,
        },
        frontend: DiagnosticFrontend::Lsp,
        format: DiagnosticFormat::Lsp,
        channel: DiagnosticChannel::Protocol,
        color: DiagnosticColorPolicy::Never,
        path: DiagnosticPathPolicy::Preserve,
        ordering: fln_core::diag::DiagnosticOrderPolicy::SourcePositionV1,
    };
    let source = fln_server::LspSource::new(uri, text).at_version(version);
    fln_server::project_with_sources(request, snapshot, &[source])
        .map(|projection| projection.messages)
        .unwrap_or_default()
}
fn nonanswer(class: &'static str, detail: &str) -> ProjectionSnapshot {
    ProjectionSnapshot::Inconclusive(StructuredInconclusive {
        cause_class: class,
        detail: BoundedText::new(detail.to_owned()),
        diagnostic: None,
        progress: None,
    })
}
fn fault(invariant: &'static str, detail: &str) -> ProjectionSnapshot {
    ProjectionSnapshot::InternalFault(StructuredInternalFault {
        invariant,
        detail: BoundedText::new(detail.to_owned()),
        evidence: None,
    })
}
/// What an editor shows at one place of a document.
struct Shown {
    at: usize,
    end: Option<usize>,
    severity: Severity,
    /// The name that the pin gives an error.
    name: Option<&'static str>,
    cause: &'static str,
    text: String,
}

impl Shown {
    fn error(at: usize, end: Option<usize>, text: String) -> Self {
        Self {
            at,
            end,
            severity: Severity::Error,
            name: None,
            cause: "engine-error",
            text,
        }
    }
}

fn diagnostics(uri: &str, source: &[u8], shown: Vec<Shown>) -> ProjectionSnapshot {
    // Source bytes came from validated UTF-8 editor text.
    let text = std::str::from_utf8(source).unwrap_or_default();
    let file = fln_core::pos::FileMap::of_string(text);
    let position = |at: usize| {
        text.is_char_boundary(at)
            .then(|| file.to_position(fln_core::pos::RawPos::new(at)))
    };
    ProjectionSnapshot::Complete {
        diagnostics: shown
            .into_iter()
            .map(|shown| StructuredDiagnostic {
                // Preserve the entire URI; re-encoding an already escaped path
                // would disconnect this publication from its open document.
                file_name: BoundedText::new(uri.to_owned()),
                pos: position(shown.at).unwrap_or(fln_core::pos::Position { line: 1, column: 0 }),
                end_pos: shown.end.and_then(position),
                severity: shown.severity,
                error_name: shown.name.map(str::to_owned),
                caption: BoundedText::new(String::new()),
                body: BoundedText::new(shown.text),
                cause_class: shown.cause,
                related: Vec::new(),
                evidence: Vec::new(),
                omitted_related: 0,
                omitted_evidence: 0,
            })
            .collect(),
    }
}

fn header_failure(
    uri: &str,
    source: &[u8],
    error: &fln_parse::NatDefinitionParseError,
) -> ProjectionSnapshot {
    let (class, _, _) = fln::source_check::classify_parse_error(error);
    let offset = error.primary_offset().map_or(0, |p| p.0);
    let end_offset = error.primary_end_offset().map(|p| p.0);
    let text = fln::lean_parse_diagnostic(error)
        .map_or_else(|| error.to_string(), |(_, _, message)| message);
    failure(uri, source, offset, end_offset, class, &text)
}

fn failure(
    uri: &str,
    source: &[u8],
    offset: usize,
    end_offset: Option<usize>,
    class: &'static str,
    detail: &str,
) -> ProjectionSnapshot {
    match class {
        "internal-fault" => fault("source-check", detail),
        "resource" | "inconclusive" | "cancelled" => nonanswer(class, detail),
        "capability" => {
            let detail = match source_position_at(source, offset) {
                Some(pos) => format!("{uri}:{}:{}: {detail}", pos.line, pos.column),
                None => detail.to_owned(),
            };
            nonanswer(class, &detail)
        }
        _ => diagnostics(
            uri,
            source,
            vec![Shown::error(offset, end_offset, detail.to_owned())],
        ),
    }
}

/// The worker's sessions: the empty world of `prelude` documents and a bounded LRU of
/// admitted `.olean` closures. These are process-local checked objects, never
/// producer-trusted serialized environments.
#[derive(Default)]
struct Sessions {
    prelude: Option<Box<(SourceModuleSession, Documents)>>,
    worlds: VecDeque<World>,
    partition: imports::macros::PartitionCache,
}

// Bound both the number of independent source caches and their import input
// weight. Encoded bytes are an admission-input bound, not an RSS estimate:
// decoded terms and source-module caches have their own existing limits.
const MAX_RETAINED_WORLDS: usize = 4;
const MAX_RETAINED_ARTIFACT_BYTES: usize = 1 << 30;

/// An `.olean` world's session, reusable only for the exact captured closure.
struct World {
    identity: fln_hash::domain::Digest,
    /// The files it was read from, when a later check can tell that they did not change.
    stamp: Option<editor::ClosureStamp>,
    artifact_bytes: usize,
    report: ImportPostureReport,
    /// Admitted with per-module data, so it also serves `module` files and local imports.
    module_views: bool,
    session: RetainedSession,
}

/// The documents that a world has run, the last one at the end. Each belongs to its session.
#[derive(Default)]
struct Documents(VecDeque<Opened>);

struct Opened {
    uri: String,
    document: Document,
    /// Of its commands, in their order.
    messages: Vec<Message>,
}

impl Documents {
    const MOST: usize = 8;

    fn open(&mut self, uri: &str) -> &mut Opened {
        let known = self.0.iter().position(|opened| opened.uri == uri);
        let opened = known
            .and_then(|index| self.0.remove(index))
            .unwrap_or_else(|| Opened {
                uri: uri.to_owned(),
                document: Document::default(),
                messages: Vec::new(),
            });
        if self.0.len() == Self::MOST {
            self.0.pop_front();
        }
        self.0.push_back(opened);
        self.0.back_mut().expect("just put there")
    }
}

/// An ordinary session consumes the receipt's contexts and discards its
/// journals. Keep the receipt itself when those journals drive elaboration.
enum RetainedSession {
    Ordinary(Box<(SourceModuleSession, Documents)>),
    Macros(Box<SourceOleanImport>),
}

enum Selected<'a> {
    Ordinary(&'a mut SourceModuleSession, &'a mut Documents),
    Macros(&'a SourceOleanImport, Box<SourceModuleDeferredMacroInputs>),
}

/// A document whose imports bring macros is checked as a whole each time, and not run.
fn check_with_macros(
    receipt: &SourceOleanImport,
    input: SourceModuleDeferredMacroInputs,
    inputs: &[fln::SourceModuleInput<'_>],
    entry: &fln::Name,
    cancellation: Option<&dyn fln::CancellationProbe>,
) -> Result<fln::Outcome<SourceModuleSessionCheck>, SourceModuleCheckError> {
    let run = receipt.check_source_modules_with_deferred_imported_macros(
        inputs,
        entry,
        &fln::KVMap::new(),
        check_limits(),
        input,
        Some(&|| cancellation.is_some_and(fln::CancellationProbe::is_cancelled)),
    );
    // No source result survives a change in companion code or policy.
    imports::macros::result(run.outcome).map(|outcome| {
        outcome.map_complete(|checked| SourceModuleSessionCheck {
            elaborated_modules: checked.module_order.len(),
            reused_modules: 0,
            checked,
        })
    })
}

/// How a check's `.olean` world was obtained, for `$/frankenLean/sourceCheck`.
struct WorldUse {
    /// The posture fields of the admission or reuse that produced the world.
    imports: String,
    /// Kept from an earlier check of this server, rather than obtained by this one.
    retained: bool,
}

enum Unavailable {
    Snapshot(Box<ProjectionSnapshot>),
    Failure(super::imports::Failure),
}

fn check_limits() -> SourceModuleCheckLimits {
    let admission = fln::EngineAdmissionLimits::new(fln::Budget::for_stack_bytes(
        SOURCE_RUN_KERNEL_STACK_BYTES,
    ));
    let mut limits = fln::SourceCheckLimits::new(admission);
    limits.max_bytes = SOURCE_RUN_DEFAULT_MAX_BYTES;
    SourceModuleCheckLimits::new(limits)
}

/// The threads that an editor's check has, its own included.
fn check_jobs() -> std::num::NonZeroUsize {
    std::thread::available_parallelism()
        .ok()
        .and_then(|n| std::num::NonZeroUsize::new(n.get().min(8)))
        .unwrap_or(std::num::NonZeroUsize::MIN)
}

/// The limits that `lean` has, but for the size of the text.
fn program_limits() -> SourceProgramLimits {
    let mut limits = SourceProgramLimits::new(fln::EngineExecutionLimits::for_user_program(
        fln::Budget::for_stack_bytes(OLEAN_CHECK_KERNEL_STACK_BYTES),
    ));
    limits.execution.proof_workers = check_jobs().get() - 1;
    limits.execution.kept_printers = true;
    limits.modules.source.max_bytes = SOURCE_RUN_DEFAULT_MAX_BYTES;
    // A command takes at least a byte.
    limits.modules.source.max_commands = SOURCE_RUN_DEFAULT_MAX_BYTES;
    limits
}

/// The session a document is checked in. Every lookup first reads and hashes
/// the current complete artifact closure: by its unchanged files, or by the digest
/// of their bytes. A changed artifact cannot select a cached world by its path,
/// module name, modification time, or a prior success.
/// Misses evict least recently used worlds before admitting a new one.
fn select<'a>(
    sessions: &'a mut Sessions,
    sources: &Sources,
) -> Result<(Selected<'a>, Option<WorldUse>), Unavailable> {
    // Only a `prelude` closure imports nothing; every other document imports `Init`.
    if sources.olean_roots.is_empty() {
        let (session, documents) = &mut **sessions.prelude.get_or_insert_with(|| {
            let options = fln::KVMap::new();
            let session = SourceModuleSession::from_lean_imports(
                SourceOleanImport::empty(&options),
                options,
                check_limits(),
                SourceModuleCacheLimits::default(),
            );
            Box::new((session, Documents::default()))
        });
        return Ok((Selected::Ordinary(session, documents), None));
    }
    // Between edits the import files normally stay as they are, and then the world admitted from
    // them is still the right one. A world with imported user macros resolves its code afresh.
    let module_views = imports::Consumer::of_sources(&sources.sources).needs_module_views();
    if !imports::macros::may_apply(&sources.olean_roots).map_err(Unavailable::Failure)?
        && let Some(position) = sessions.worlds.iter().position(|kept| {
            matches!(kept.session, RetainedSession::Ordinary(_))
                && (kept.module_views || !module_views)
                && kept
                    .stamp
                    .as_ref()
                    .is_some_and(|stamp| stamp.is_current(&sources.olean_roots))
        })
    {
        let kept = sessions
            .worlds
            .remove(position)
            .expect("matched retained world");
        sessions.worlds.push_back(kept);
        let kept = sessions.worlds.back_mut().expect("retained world");
        let RetainedSession::Ordinary(session) = &mut kept.session else {
            unreachable!("retained world selection includes the session kind");
        };
        let (session, documents) = &mut **session;
        return Ok((
            Selected::Ordinary(session, documents),
            Some(WorldUse {
                imports: format!("{{{}}}", posture_json(&kept.report)),
                retained: true,
            }),
        ));
    }
    let mut world = EditorWorld::read(&sources.olean_roots, &sources.root, &sources.sources)
        .map_err(Unavailable::Failure)?;
    let stamp = world.stamp.take();
    let prepared = world
        .macros(&mut sessions.partition)
        .map_err(Unavailable::Failure)?;
    // Imported macros are read from per-module views, whatever the document is.
    let module_views = module_views || prepared.is_some();
    let position = sessions.worlds.iter().position(|kept| {
        kept.identity == world.identity
            && matches!(kept.session, RetainedSession::Macros(_)) == prepared.is_some()
            && (kept.module_views || !module_views)
    });
    let retained = position.is_some();
    if let Some(position) = position {
        let mut kept = sessions
            .worlds
            .remove(position)
            .expect("matched retained world");
        kept.stamp = stamp;
        sessions.worlds.push_back(kept);
    } else {
        let artifact_bytes = world.artifact_bytes();
        let Some(remaining) = MAX_RETAINED_ARTIFACT_BYTES.checked_sub(artifact_bytes) else {
            return Err(Unavailable::Snapshot(Box::new(nonanswer(
                "resource",
                "editor import world exceeds its retained artifact byte limit",
            ))));
        };
        while sessions.worlds.len() >= MAX_RETAINED_WORLDS
            || sessions
                .worlds
                .iter()
                .map(|kept| kept.artifact_bytes)
                .sum::<usize>()
                > remaining
        {
            sessions.worlds.pop_front();
        }
        let (receipt, report) = world
            .admit(
                check_jobs(),
                ImportPosture::ReuseVerified,
                prepared.as_ref(),
            )
            .map_err(Unavailable::Failure)?;
        let session = if prepared.is_some() {
            RetainedSession::Macros(Box::new(receipt))
        } else {
            let session = SourceModuleSession::from_lean_imports(
                receipt,
                fln::KVMap::new(),
                check_limits(),
                SourceModuleCacheLimits::default(),
            );
            RetainedSession::Ordinary(Box::new((session, Documents::default())))
        };
        sessions.worlds.push_back(World {
            identity: world.identity,
            stamp,
            artifact_bytes,
            report,
            module_views,
            session,
        });
    }
    let kept = sessions.worlds.back_mut().expect("admitted world");
    let imports = format!("{{{}}}", posture_json(&kept.report));
    let session = match (&mut kept.session, prepared) {
        (RetainedSession::Ordinary(session), None) => {
            let (session, documents) = &mut **session;
            Selected::Ordinary(session, documents)
        }
        (RetainedSession::Macros(receipt), Some(prepared)) => {
            prepared
                .enable_syntax(receipt)
                .map_err(Unavailable::Failure)?;
            let (input, _) = prepared
                .into_inputs(receipt, None)
                .map_err(Unavailable::Failure)?;
            Selected::Macros(receipt, Box::new(input))
        }
        _ => unreachable!("retained world selection includes the session kind"),
    };
    Ok((session, Some(WorldUse { imports, retained })))
}

/// That a document has no error and that nothing of it was left out.
struct Receipt {
    files: usize,
    commands: usize,
    theorems: usize,
    reused_modules: usize,
    elaborated_modules: usize,
    replayed_declarations: usize,
    executed: bool,
}

impl Receipt {
    fn message(&self, uri: &str, world: &str) -> String {
        format!(
            "{{\"jsonrpc\":\"2.0\",\"method\":\"$/frankenLean/sourceCheck\",\"params\":{{\"uri\":{},\"files\":{},\"commands\":{},\"theorems\":{},\"reusedModules\":{},\"elaboratedModules\":{},\"replayedDeclarations\":{},\"executed\":{}{world}}}}}",
            json_string(uri),
            self.files,
            self.commands,
            self.theorems,
            self.reused_modules,
            self.elaborated_modules,
            self.replayed_declarations,
            self.executed,
        )
    }

    fn is_cache_hit(&self) -> bool {
        self.reused_modules > 0 && self.elaborated_modules == 0
    }
}

/// An error of a whole check: its class, where it is in the document and its text.
fn locate(
    error: &SourceModuleCheckError,
    entry: &fln::Name,
    source: &str,
) -> (&'static str, usize, Option<&'static str>, String) {
    if let Some((at, fallback, tag, text)) =
        imports::execution::lean_module_error(error, entry, source.as_bytes())
    {
        let at = if source.is_char_boundary(at) {
            at
        } else {
            fallback
        };
        return ("elaboration", at, lean_messages::error_name(tag), text);
    }
    let at = match error {
        SourceModuleCheckError::Header { module, error } if module == entry => {
            error.primary_offset().map_or(0, |at| at.0)
        }
        SourceModuleCheckError::Source {
            module,
            error:
                fln::SourceCheckError::Command { offset, .. }
                | fln::SourceCheckError::Scope { offset, .. },
        } if module == entry => *offset,
        SourceModuleCheckError::NonModuleImport { module, at, .. } if module == entry => at.0,
        _ => 0,
    };
    (error.disposition().0, at, None, error.to_string())
}

/// Run what is new of a document, and show everything that is known of it.
fn run_document(
    session: &SourceModuleSession,
    documents: &mut Documents,
    sources: &Sources,
    version: Option<i64>,
    world: &str,
    cancellation: Option<&dyn fln::CancellationProbe>,
) -> CheckRunOutcome {
    let uri = &sources.uris[0];
    let text = std::str::from_utf8(&sources.sources[0]).expect("editor source is UTF-8");
    let opened = documents.open(uri);
    let mut seen = Vec::new();
    let run = session.execute_document(
        &mut opened.document,
        &inputs(sources),
        &sources.names[0],
        program_limits(),
        cancellation,
        &mut |commands| seen = lean_messages::of_commands(commands),
    );
    let still_hold = opened
        .messages
        .partition_point(|message| message.command < run.first_command);
    opened.messages.truncate(still_hold);
    opened.messages.append(&mut seen);

    let mut shown = Vec::with_capacity(opened.messages.len() + 1);
    // The first one is what the check as a whole says.
    let mut non_answer = None;
    for message in &opened.messages {
        let at = message
            .at
            .or_else(|| opened.document.command_at(message.command))
            .unwrap_or(0);
        let (severity, name, cause) = match message.kind {
            Kind::Information => (Severity::Information, None, "source-output"),
            Kind::Warning => (Severity::Warning, None, "source-warning"),
            Kind::Error(name) => (Severity::Error, name, "engine-error"),
            Kind::NoAnswer(class) => (Severity::Warning, None, class),
            Kind::Fault => (Severity::Warning, None, "internal-fault"),
        };
        let mut text = message.text.clone();
        if let Kind::NoAnswer(_) | Kind::Fault = message.kind {
            non_answer.get_or_insert((cause, at, text.clone()));
            text.insert_str(0, "FrankenLean has no answer for this command: ");
        }
        shown.push(Shown {
            at,
            end: None,
            severity,
            name,
            cause,
            text,
        });
    }
    let stopped = match &run.result {
        Ok(fln::Outcome::Complete(())) => None,
        Ok(fln::Outcome::Inconclusive(reason))
            if matches!(
                reason.cause,
                fln_core::outcome::InconclusiveCause::Cancelled { .. }
            ) =>
        {
            return CheckRunOutcome::Cancelled;
        }
        Ok(fln::Outcome::Inconclusive(reason)) => Some((
            "inconclusive",
            run.stopped_at.unwrap_or(0),
            None,
            format!("{reason:?}"),
        )),
        Ok(fln::Outcome::InternalFault(reason)) => Some((
            "internal-fault",
            run.stopped_at.unwrap_or(0),
            None,
            format!("{reason:?}"),
        )),
        Err(error) => Some(locate(error, &sources.names[0], text)),
    };
    if let Some((class, at, name, detail)) = stopped {
        let is_answer = !matches!(
            class,
            "internal-fault" | "resource" | "inconclusive" | "cancelled" | "capability"
        );
        shown.push(if is_answer {
            Shown {
                name,
                ..Shown::error(at, None, detail)
            }
        } else {
            let text = format!("FrankenLean stopped here, and has not checked the rest: {detail}");
            non_answer.get_or_insert((class, at, detail));
            Shown {
                severity: Severity::Warning,
                cause: class,
                ..Shown::error(at, None, text)
            }
        });
    }
    for shown in &mut shown {
        shown.end = Some(lean_messages::end_of_token(text, shown.at));
    }

    let has_error = shown.iter().any(|shown| shown.severity == Severity::Error);
    let receipt = Receipt {
        files: run.files,
        commands: run.commands,
        theorems: run.theorems,
        reused_modules: run.reused_modules,
        elaborated_modules: run.elaborated_modules,
        replayed_declarations: run.replayed_declarations,
        executed: true,
    };
    let is_success = !has_error && non_answer.is_none();
    let mut messages = Vec::new();
    if is_success {
        messages.push(receipt.message(uri, world));
    }
    messages.extend(project(
        uri,
        text,
        version,
        &diagnostics(uri, text.as_bytes(), shown),
    ));
    let authoritative = non_answer.is_none();
    if let Some((class, at, detail)) = non_answer {
        let snapshot = failure(uri, text.as_bytes(), at, None, class, &detail);
        messages.extend(project(uri, text, version, &snapshot));
    }
    CheckRunOutcome::Completed {
        messages,
        cache_hit: is_success.then(|| receipt.is_cache_hit()),
        authoritative,
    }
}

fn inputs(sources: &Sources) -> Vec<fln::SourceModuleInput<'_>> {
    sources
        .names
        .iter()
        .zip(&sources.sources)
        .map(|(name, source)| fln::SourceModuleInput { name, source })
        .collect()
}

fn check_sources_with_cancel(
    sessions: &mut Sessions,
    sources: &Sources,
    version: Option<i64>,
    cancellation: Option<&dyn fln::CancellationProbe>,
) -> CheckRunOutcome {
    if cancellation.is_some_and(fln::CancellationProbe::is_cancelled) {
        return CheckRunOutcome::Cancelled;
    }
    let uri = &sources.uris[0];
    // Source bytes came from validated UTF-8 editor text or the native lexer.
    let text = std::str::from_utf8(&sources.sources[0]).expect("editor source is UTF-8");
    let (session, world) = match select(sessions, sources) {
        Ok(selected) => selected,
        Err(Unavailable::Snapshot(snapshot)) => {
            return CheckRunOutcome::Completed {
                messages: project(uri, text, version, &snapshot),
                cache_hit: None,
                authoritative: false,
            };
        }
        Err(Unavailable::Failure(failure)) => {
            return CheckRunOutcome::Completed {
                messages: project(
                    uri,
                    text,
                    version,
                    &self::failure(
                        uri,
                        text.as_bytes(),
                        0,
                        None,
                        failure.class,
                        &failure.detail,
                    ),
                ),
                cache_hit: None,
                authoritative: false,
            };
        }
    };
    if cancellation.is_some_and(fln::CancellationProbe::is_cancelled) {
        return CheckRunOutcome::Cancelled;
    }
    let world = match world {
        Some(world) => format!(
            ",\"importWorld\":{},\"imports\":[{}]",
            json_string(if world.retained {
                "retained"
            } else {
                "obtained"
            }),
            world.imports
        ),
        None => ",\"imports\":[]".to_owned(),
    };
    let (receipt, input) = match session {
        Selected::Ordinary(session, documents) => {
            return run_document(session, documents, sources, version, &world, cancellation);
        }
        Selected::Macros(receipt, input) => (receipt, input),
    };
    let entry = &sources.names[0];
    match check_with_macros(receipt, *input, &inputs(sources), entry, cancellation) {
        Ok(fln::Outcome::Complete(result)) => {
            let receipt = Receipt {
                files: result.checked.checked.files,
                commands: result.checked.checked.commands,
                theorems: result.checked.checked.theorems,
                reused_modules: result.reused_modules,
                elaborated_modules: result.elaborated_modules,
                replayed_declarations: result.checked.replayed_declarations,
                executed: false,
            };
            let mut messages = vec![receipt.message(uri, &world)];
            messages.extend(project(
                uri,
                text,
                version,
                &ProjectionSnapshot::Complete {
                    diagnostics: Vec::new(),
                },
            ));
            CheckRunOutcome::Completed {
                messages,
                cache_hit: Some(receipt.is_cache_hit()),
                authoritative: true,
            }
        }
        Ok(fln::Outcome::Inconclusive(reason))
            if matches!(
                reason.cause,
                fln_core::outcome::InconclusiveCause::Cancelled { .. }
            ) =>
        {
            CheckRunOutcome::Cancelled
        }
        Ok(fln::Outcome::Inconclusive(reason)) => CheckRunOutcome::Completed {
            messages: project(
                uri,
                text,
                version,
                &nonanswer("source-check", &format!("{reason:?}")),
            ),
            cache_hit: None,
            authoritative: false,
        },
        Ok(fln::Outcome::InternalFault(reason)) => CheckRunOutcome::Completed {
            messages: project(
                uri,
                text,
                version,
                &fault("source-check", &format!("{reason:?}")),
            ),
            cache_hit: None,
            authoritative: false,
        },
        Err(error) => {
            let (class, at, _, detail) = locate(&error, entry, text);
            let end = lean_messages::end_of_token(text, at);
            CheckRunOutcome::Completed {
                messages: project(
                    uri,
                    text,
                    version,
                    &failure(uri, text.as_bytes(), at, Some(end), class, &detail),
                ),
                cache_hit: None,
                authoritative: !matches!(
                    class,
                    "internal-fault" | "resource" | "inconclusive" | "cancelled" | "capability"
                ),
            }
        }
    }
}

/// Both projections come from one native inspection. Only the prefix was
/// checked. The observed proof state itself is always provisional.
pub(super) struct GoalSnapshot {
    pub(super) displayed: Vec<String>,
    pub(super) views: Vec<fln_tui::GoalView>,
    pub(super) prefix_root: [u8; 32],
}

enum QueryResponse {
    Editor(Option<Answer>),
    Goals(GoalSnapshot),
}

impl Checker {
    pub(super) fn goals(
        &mut self,
        uri: &str,
        text: &str,
        offset: usize,
    ) -> Result<Option<GoalSnapshot>, String> {
        let query = Query {
            kind: QueryKind::Goals,
            uri,
            version: 1,
            text,
            offset,
        };
        match self.query_native(query, &[])? {
            QueryResponse::Goals(snapshot) => Ok(Some(snapshot)),
            QueryResponse::Editor(None) => Ok(None),
            QueryResponse::Editor(Some(_)) => Err("unexpected semantic answer for goals".into()),
        }
    }

    fn query_native(
        &mut self,
        query: Query<'_>,
        documents: &[OpenDocumentSource<'_>],
    ) -> Result<QueryResponse, String> {
        if query.text.len() > SOURCE_RUN_DEFAULT_MAX_BYTES {
            return Err("editor source exceeds its byte limit".to_owned());
        }
        let sources = editor::load(
            query.uri,
            query.text,
            documents,
            SOURCE_RUN_DEFAULT_MAX_BYTES,
        )
        .map_err(|error| error.detail)?;
        let runtime = self.ensure_runtime()?;
        let sessions = Arc::clone(&self.sessions);
        let offset = query.offset;
        let kind = query.kind;
        let counters = Arc::clone(&self.counters);
        let result = runtime.block_on(async move {
            let root_cx = Cx::current().expect("asupersync runtime Cx");
            let child = root_cx
                .open_child_region(ChildRegionSpec::inherit())
                .await
                .map_err(|error| format!("could not open query region: {error:?}"))?;
            let _ = counters.on_region_opened();
            let _ = counters.on_task_spawned();
            let mut task = child
                .cx()
                .spawn(move |_task_cx| async move {
                    let Ok(mut guard) = sessions.lock() else {
                        return Err("proof worker session lock poisoned".to_owned());
                    };
                    inspect_sources(&mut guard, &sources, offset, kind)
                })
                .map_err(|error| format!("could not spawn query task: {error:?}"))?;
            let joined = task.join(&root_cx).await;
            let _ = counters.on_task_drained();
            let _ = child.close().await;
            let _ = counters.on_region_drained(false);
            match joined {
                Ok(answer) => answer,
                Err(_) => Err("proof worker stopped without a semantic result".to_owned()),
            }
        });
        if result
            .as_ref()
            .is_err_and(|msg| msg == "proof worker stopped without a semantic result")
        {
            self.sessions = Arc::new(Mutex::new(Sessions::default()));
        }
        result
    }
}

impl fln_server::dispatch::WorkspaceChecker for Checker {
    fn semantic_queries(&self) -> bool {
        true
    }

    fn query(
        &mut self,
        query: Query<'_>,
        documents: &[OpenDocumentSource<'_>],
    ) -> Result<Option<Answer>, String> {
        Ok(match self.query_native(query, documents)? {
            QueryResponse::Editor(answer) => answer,
            QueryResponse::Goals(snapshot) => Some(Answer::Goals {
                goals: snapshot.displayed,
            }),
        })
    }

    fn check(
        &mut self,
        uri: &str,
        text: &str,
        documents: &[OpenDocumentSource<'_>],
    ) -> Vec<String> {
        Checker::check(self, uri, text, documents)
    }

    fn check_cancellable(
        &mut self,
        uri: &str,
        version: i64,
        text: &str,
        documents: &[OpenDocumentSource<'_>],
        allow_cancel: bool,
    ) -> CheckOutcome {
        self.check_cancellable_inner(uri, Some(version), text, documents, allow_cancel)
    }

    fn affected(
        &mut self,
        changed: &[String],
        documents: &[OpenDocumentSource<'_>],
    ) -> Vec<String> {
        self.dependencies.affected(changed, documents)
    }
}

fn inspect_sources(
    sessions: &mut Sessions,
    sources: &Sources,
    offset: usize,
    kind: QueryKind,
) -> Result<QueryResponse, String> {
    let session = match select(sessions, sources) {
        Ok((Selected::Ordinary(session, _), _)) => session,
        Ok((Selected::Macros(..), _)) => {
            return Err("editor observations with imported macros are unsupported".to_owned());
        }
        Err(Unavailable::Snapshot(_)) => {
            return Err("the import world is too large to retain".to_owned());
        }
        Err(Unavailable::Failure(failure)) => return Err(failure.detail),
    };
    let inputs = inputs(sources);
    let wanted = match kind {
        QueryKind::Goals | QueryKind::InteractiveGoals => ObservationKind::Goals,
        QueryKind::TermGoal | QueryKind::InteractiveTermGoal => ObservationKind::TermGoal,
        QueryKind::Hover => ObservationKind::Term,
        QueryKind::Definition => {
            return navigation::definition(session, sources, &inputs, offset)
                .map(QueryResponse::Editor);
        }
        QueryKind::DocumentSymbols => {
            return navigation::document_symbols(session, sources, &inputs)
                .map(QueryResponse::Editor);
        }
        QueryKind::SemanticTokens => {
            return tokens::collect(session, sources, &inputs).map(QueryResponse::Editor);
        }
        QueryKind::Completion => {
            return completion::complete(session, sources, &inputs, offset)
                .map(QueryResponse::Editor);
        }
    };
    let mut locations = None;
    let result = if matches!(
        kind,
        QueryKind::InteractiveGoals | QueryKind::InteractiveTermGoal
    ) {
        session
            .inspect_with_navigation(&inputs, &sources.names[0], offset, wanted)
            .map_err(|error| error.to_string())?
            .map_complete(|navigation| {
                // Failure of the independent origin pass is represented by
                // unavailable navigation, not an invented empty destination or
                // the loss of an otherwise valid native goal/hover response.
                if let Ok(fln::Outcome::Complete(origins)) = navigation.locations {
                    locations = navigation::locations(sources, origins).ok();
                }
                navigation.inspection
            })
    } else {
        session
            .inspect(&inputs, &sources.names[0], offset, wanted)
            .map_err(|error| error.to_string())?
    };
    let inspected = match result {
        fln::Outcome::Complete(result) => result,
        fln::Outcome::Inconclusive(reason) => {
            return Err(format!("native inspection was inconclusive: {reason:?}"));
        }
        fln::Outcome::InternalFault(reason) => {
            return Err(format!("native inspection fault: {reason:?}"));
        }
    };
    let answer = match inspected.observation {
        None => None,
        Some(SourceObservation::Completion { .. }) => {
            return Err("completion context reached a different editor query".to_owned());
        }
        Some(SourceObservation::Goals { range, goals })
            if matches!(
                kind,
                QueryKind::InteractiveGoals | QueryKind::InteractiveTermGoal
            ) =>
        {
            Some(interactive::observe(
                goals,
                range,
                kind,
                fln::Budget::for_stack_bytes(SOURCE_RUN_KERNEL_STACK_BYTES),
                locations.as_ref(),
            )?)
        }
        Some(SourceObservation::Goals { range, goals }) => {
            if goals.len() > 256 {
                return Err("too many goals for one editor response".to_owned());
            }
            if kind == QueryKind::TermGoal && goals.len() != 1 {
                return Err("term inspection did not return exactly one goal".to_owned());
            }
            let mut displayed = Vec::new();
            let mut views = Vec::new();
            let mut total = 0usize;
            for goal in goals {
                let mut renderer = render::Renderer::new();
                let mut names = Vec::new();
                for local in goal.locals.decls() {
                    names.push(renderer.local(&local.id, &local.user_name)?);
                }
                let mut lines = Vec::new();
                let mut hypotheses = Vec::new();
                for (local, name) in goal.locals.decls().iter().zip(names) {
                    let ty_text = renderer.expr(&local.type_)?;
                    let value_text = local.value.as_ref().map(|v| renderer.expr(v)).transpose()?;
                    let mut line = format!("{name} : {ty_text}");
                    if let Some(value) = &value_text {
                        line.push_str(" := ");
                        line.push_str(value);
                    }
                    lines.push(line);
                    hypotheses.push(fln_tui::HypothesisView {
                        // A display name is one local, even if it contains whitespace,
                        // punctuation, or a literal dagger. Keep freshened names intact.
                        name: fln::Name::str(fln::Name::anonymous(), name),
                        ty_text,
                        value_text,
                        inaccessible: local.user_name.has_macro_scopes(),
                    });
                }
                let target_text = renderer.expr(&goal.target)?;
                lines.push(format!("⊢ {target_text}"));
                let text = lines.join("\n");
                total = total
                    .checked_add(text.len())
                    .filter(|bytes| *bytes <= 64 * 1024)
                    .ok_or("goal display exceeded its byte limit")?;
                displayed.push(text);
                views.push(fln_tui::GoalView {
                    index: views.len() as u32,
                    tag: goal.user_name.as_ref().map(fln::Name::to_display_string),
                    target_text,
                    target: goal.target,
                    hypotheses,
                });
            }
            if kind == QueryKind::TermGoal {
                let goal = displayed.pop().ok_or("term goal display is missing")?;
                Some(Answer::TermGoal { goal, range })
            } else {
                let root = inspected.prefix.checked.checked.result_logical_root;
                return Ok(QueryResponse::Goals(GoalSnapshot {
                    displayed,
                    views,
                    prefix_root: root.0.0,
                }));
            }
        }
        Some(SourceObservation::Term {
            range,
            expression,
            type_,
            locals,
        }) => {
            let mut renderer = render::Renderer::new();
            for local in locals.decls() {
                renderer.local(&local.id, &local.user_name)?;
            }
            Some(Answer::Hover {
                contents: format!(
                    "{} : {}",
                    renderer.expr(&expression)?,
                    renderer.expr(&type_)?
                ),
                range,
            })
        }
    };
    Ok(QueryResponse::Editor(answer))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn failure_routes_capability_to_inconclusive_with_position_and_keeps_rejections_as_errors() {
        let uri = "file:///tmp/Cap.lean";
        let source = b"def a : Nat := 1\nset_option foo true\n";
        let offset = 17; // start of line 2, col 0

        let cap = failure(
            uri,
            source,
            offset,
            None,
            "capability",
            "unknown option `foo`",
        );
        match cap {
            ProjectionSnapshot::Inconclusive(value) => {
                assert_eq!(value.cause_class, "capability");
                assert_eq!(
                    value.detail.text(),
                    "file:///tmp/Cap.lean:2:0: unknown option `foo`"
                );
            }
            other => panic!("capability must project as Inconclusive, got {other:?}"),
        }

        for rejection in ["input", "elaboration"] {
            let err = failure(uri, source, offset, None, rejection, "bad term");
            match err {
                ProjectionSnapshot::Complete { diagnostics } => {
                    assert_eq!(diagnostics.len(), 1);
                    assert_eq!(diagnostics[0].severity, Severity::Error);
                    assert_eq!(diagnostics[0].pos.line, 2);
                    assert_eq!(diagnostics[0].pos.column, 0);
                    assert_eq!(diagnostics[0].end_pos, None);
                }
                other => panic!("{rejection} must project as Error diagnostic, got {other:?}"),
            }
        }

        let ranged = failure(
            uri,
            b"prelude\n#check (1   ]\n",
            17,
            Some(21),
            "input",
            "unexpected token ']'",
        );
        match ranged {
            ProjectionSnapshot::Complete { diagnostics } => {
                assert_eq!(diagnostics.len(), 1);
                assert_eq!(
                    diagnostics[0].pos,
                    fln_core::pos::Position { line: 2, column: 9 }
                );
                assert_eq!(
                    diagnostics[0].end_pos,
                    Some(fln_core::pos::Position {
                        line: 2,
                        column: 13
                    })
                );
            }
            other => panic!("ranged parse failure must project end_pos, got {other:?}"),
        }
    }

    #[test]
    fn header_failure_classifies_parse_errors_before_projecting() {
        let uri = "file:///tmp/Header.lean";
        let source = b"module\npublic import all Foo\n";

        let rejection = fln::source_check::modules::parse_source_header(source).unwrap_err();
        assert!(matches!(
            header_failure(uri, source, &rejection),
            ProjectionSnapshot::Complete { diagnostics }
                if diagnostics.len() == 1 && diagnostics[0].severity == Severity::Error
        ));

        let capability = fln_parse::NatDefinitionParseError::GeneratedParser {
            at: fln_parse::BytePos(7),
            error: fln_parse::builtin_interpreter::ParserFailure::Description(
                fln_parse::builtin_interpreter::CompileError::UnresolvedDecl(
                    "Test.unsupported".to_owned(),
                ),
            ),
        };
        match header_failure(uri, source, &capability) {
            ProjectionSnapshot::Inconclusive(value) => {
                assert_eq!(value.cause_class, "capability");
                assert!(
                    value
                        .detail
                        .text()
                        .starts_with("file:///tmp/Header.lean:2:0:"),
                    "{}",
                    value.detail.text()
                );
            }
            other => panic!("header capability stop must project as Inconclusive, got {other:?}"),
        }

        let resource = fln_parse::NatDefinitionParseError::GeneratedParser {
            at: fln_parse::BytePos(7),
            error: fln_parse::builtin_interpreter::ParserFailure::Description(
                fln_parse::builtin_interpreter::CompileError::DepthExceeded("Test.deep".to_owned()),
            ),
        };
        assert!(matches!(
            header_failure(uri, source, &resource),
            ProjectionSnapshot::Inconclusive(value) if value.cause_class == "resource"
        ));
    }
}
