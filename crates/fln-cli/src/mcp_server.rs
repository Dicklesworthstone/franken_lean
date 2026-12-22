//! `fln serve-mcp`: the Envoy Model Context Protocol server (plan §16.3).
//!
//! The protocol layer is `fastmcp_rust` (`fastmcp-server`): it owns MCP lifecycle and version
//! negotiation (2024-11-05 through its exact legacy adapter, and the current revision),
//! JSON-RPC framing over native stdio pipes, request cancellation, input-schema admission and
//! bounded output. This module owns only the Envoy tools, which run on `fln_mcp`'s macaroon
//! capability dispatcher and O(1) `SnapshotStore`, `fln_hound`'s Bloodhound index, `fln_ledger`'s
//! read-only `DiskCasView`, `fln_trace`'s Palimpsest replay, and `fln::Engine`.
//!
//! Tool work is synchronous and kernel-heavy, so every tool runs through fastmcp's
//! `BlockingTool` on the runtime's blocking pool, whose threads get the source-run kernel stack.
//! The protocol driver keeps reading, delivering cancellation, and answering pings while a tool
//! runs. The tools share one session, so they execute one at a time.

use crate::mcp_extensions::{
    BranchProofContext, build_kernel_certificate, execute_guarded_write_file, parse_loopback_addr,
    parse_structured_goal, run_golem_eval, serve_http_loopback, splice_tactic_into_source,
};
use crate::source_check::checked_module::{self, CheckedModuleOptions};
use crate::{
    MultiplexerOutput, OLEAN_CHECK_KERNEL_STACK_BYTES, SOURCE_RUN_KERNEL_STACK_BYTES, UsageError,
    read_bounded,
};
use asupersync::Cx;
use asupersync::runtime::RuntimeBuilder;
use asupersync::runtime::reactor::create_reactor;
use fastmcp_core::{McpContext, McpError as ProtocolError, McpErrorCode, McpResult};
use fastmcp_protocol::protocol_policy::ProtocolPolicy;
use fastmcp_protocol::serde_json::{self, Map, Value, json};
use fastmcp_protocol::{CompleteResult, Content, FinalCallToolResult, ResultMeta, Tool};
use fastmcp_server::providers::{BlockingHandlerLane, BlockingTool};
use fastmcp_server::{Server, ToolHandler};
use fastmcp_transport::{NativePipeReader, NativePipeWriter};
use fln::source_check::modules::reuse::ImportPosture;
use fln_core::name::Name;
use fln_hound::{
    BloodhoundIndex, CandidateGrade, HoundError, HoundInconclusive, HoundLimits,
    IndexedDeclaration, SearchQuery, SearchQueryKind, search_with_pipeline,
};
use fln_ledger::{DiskCasView, LedgerLimits, MANIFEST_FILE_NAME};
use fln_mcp::{
    CapabilityScope, CapabilityToken, ConsensusPolicy, DataGrade, EnvoyDispatcher, Goal,
    HandlerOutput, KernelProposalVerdict, MacaroonSecret, McpError, McpLimits, McpTool,
    MissionCoordinator, MissionDeclState, PatchProposal, ProofStateSnapshot, ResourceFacts,
    SnapshotDelta, SnapshotEnvelope, SnapshotStore, SnapshotWork, ToolBudget, ToolRequest,
    WriteToolAction, WriteToolRequest,
};
use fln_server::admission_control::EscrowRssPool;
use fln_server::json_string;
use fln_trace::{
    CausalProofGraph, REPLAY_BUNDLE_MAGIC, TRACE_WIRE_MAGIC, TraceLimits, decode_events,
    decode_replay_bundle, journal_digest,
};
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

const DEFAULT_MAX_BYTES: usize = 32 * 1024 * 1024;
/// Bound on tool calls admitted at once (running or queued). The tools share one session and run
/// one at a time; the bound keeps a client from queueing unbounded kernel work.
const MAX_TOOL_CALLS_IN_FLIGHT: usize = 8;
/// How long process exit waits for the runtime's regions to settle after serving ends.
const RUNTIME_SHUTDOWN_GRACE: Duration = Duration::from_secs(6);

pub(crate) const SERVE_MCP_USAGE: &str = concat!(
    "Usage:\n",
    "  fln serve-mcp [--cache-dir DIR] [--max-bytes BYTES] [--allow-write-tools] [--workspace-root DIR] [--listen 127.0.0.1:PORT]\n",
    "\n",
    "Runs the Envoy MCP server on stdin/stdout pipes (default) or on a loopback-only\n",
    "HTTP/JSON-RPC listener (`--listen 127.0.0.1:PORT`). Speaks MCP 2024-11-05 and\n",
    "the current revision. File writes (`fln_write_file`) are denied by default and\n",
    "require `--allow-write-tools`, an attenuated macaroon, exact SHA-256 document\n",
    "precondition, and idempotency key.\n",
);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct McpServerConfig {
    pub help: bool,
    pub cache_dir: Option<PathBuf>,
    pub max_bytes: usize,
    pub allow_write_tools: bool,
    pub listen: Option<String>,
    pub workspace_root: Option<PathBuf>,
}

impl Default for McpServerConfig {
    fn default() -> Self {
        Self {
            help: false,
            cache_dir: None,
            max_bytes: DEFAULT_MAX_BYTES,
            allow_write_tools: false,
            listen: None,
            workspace_root: None,
        }
    }
}

fn take_opt(
    flag: &str,
    arg: &OsString,
    rest: &mut std::vec::IntoIter<OsString>,
) -> Result<Option<OsString>, UsageError> {
    let Some(text) = arg.to_str() else {
        return Ok(None);
    };
    if text == flag {
        let v = rest
            .next()
            .ok_or_else(|| UsageError(format!("{flag} requires a value")))?;
        Ok(Some(v))
    } else if let Some(val) = text.strip_prefix(flag).and_then(|s| s.strip_prefix('=')) {
        Ok(Some(OsString::from(val)))
    } else {
        Ok(None)
    }
}

pub(crate) fn parse(arguments: Vec<OsString>) -> Result<McpServerConfig, UsageError> {
    let mut cfg = McpServerConfig::default();
    let mut iter = arguments.into_iter();
    while let Some(arg) = iter.next() {
        if arg == "--help" || arg == "-h" || arg == "help" {
            cfg.help = true;
            return Ok(cfg);
        }
        if arg == "--allow-write-tools" {
            cfg.allow_write_tools = true;
            continue;
        }
        if let Some(v) = take_opt("--cache-dir", &arg, &mut iter)? {
            cfg.cache_dir = Some(PathBuf::from(v));
            continue;
        }
        if let Some(v) = take_opt("--workspace-root", &arg, &mut iter)? {
            cfg.workspace_root = Some(PathBuf::from(v));
            continue;
        }
        if let Some(v) = take_opt("--listen", &arg, &mut iter)? {
            let text = v
                .to_str()
                .ok_or_else(|| UsageError("--listen must be valid UTF-8".to_owned()))?;
            let _ = parse_loopback_addr(text).map_err(UsageError)?;
            cfg.listen = Some(text.to_owned());
            continue;
        }
        if let Some(v) = take_opt("--max-bytes", &arg, &mut iter)? {
            let text = v
                .to_str()
                .ok_or_else(|| UsageError("--max-bytes must be valid UTF-8".to_owned()))?;
            cfg.max_bytes = text
                .parse::<usize>()
                .map_err(|_| UsageError(format!("invalid --max-bytes `{text}`")))?;
            if cfg.max_bytes == 0 {
                return Err(UsageError("--max-bytes must be positive".to_owned()));
            }
            continue;
        }
        return Err(UsageError(format!(
            "unknown argument `{}` for `fln serve-mcp`",
            arg.to_string_lossy()
        )));
    }
    Ok(cfg)
}

pub(crate) fn run(config: McpServerConfig) -> MultiplexerOutput {
    if config.help {
        return MultiplexerOutput::success(SERVE_MCP_USAGE.to_owned());
    }
    if let Some(listen_raw) = config.listen.clone() {
        let addr = match parse_loopback_addr(&listen_raw) {
            Ok(a) => a,
            Err(msg) => return MultiplexerOutput::failure(format!("fln serve-mcp: {msg}\n"), 2),
        };
        let allow_write = config.allow_write_tools;
        let session = Arc::new(Mutex::new(McpSession::new(config)));
        let dispatch = Arc::new(move |req: Value| handle_http_jsonrpc(&session, req));
        return match serve_http_loopback(addr, allow_write, ENVOY_TOOLS.len(), dispatch) {
            Ok(()) => MultiplexerOutput::success(String::new()),
            Err(detail) => MultiplexerOutput::failure(format!("fln serve-mcp: {detail}\n"), 1),
        };
    }
    match serve_process_stdio(config) {
        Ok(()) => MultiplexerOutput::success(String::new()),
        Err(ServeFailure::Startup(detail)) => {
            MultiplexerOutput::failure(format!("fln serve-mcp: {detail}\n"), 3)
        }
        Err(ServeFailure::Serve(detail)) => {
            MultiplexerOutput::failure(format!("fln serve-mcp: {detail}\n"), 1)
        }
    }
}

enum ServeFailure {
    /// The runtime, the server or the stdio pipes could not be set up; nothing was served.
    Startup(String),
    /// Serving began and then failed (transport fault, protocol-direction failure, drain bound).
    Serve(String),
}

/// Build the runtime, register the Envoy tools, claim stdin/stdout as native pipes, and serve
/// until stdin closes.
fn serve_process_stdio(config: McpServerConfig) -> Result<(), ServeFailure> {
    let reactor = create_reactor().map_err(|error| {
        ServeFailure::Startup(format!("could not create the I/O reactor: {error}"))
    })?;
    let runtime = RuntimeBuilder::current_thread()
        .with_reactor(reactor)
        .blocking_threads(1, 1)
        .blocking_thread_stack_size(
            OLEAN_CHECK_KERNEL_STACK_BYTES.max(SOURCE_RUN_KERNEL_STACK_BYTES),
        )
        .thread_name_prefix("fln-serve-mcp")
        .build()
        .map_err(|error| ServeFailure::Startup(format!("could not build the runtime: {error}")))?;
    let result = runtime.block_on(async move {
        let cx = Cx::current()
            .ok_or_else(|| ServeFailure::Startup("the runtime supplied no context".to_owned()))?;
        let server = envoy_server(config).map_err(ServeFailure::Startup)?;
        let mut input = NativePipeReader::from_stdin(&cx).map_err(|error| {
            ServeFailure::Startup(format!(
                "stdin is not a usable pipe ({error}); an MCP host must launch this command with \
                 piped stdin and stdout"
            ))
        })?;
        let output = match NativePipeWriter::from_stdout(&cx) {
            Ok(output) => output,
            Err(error) => {
                let restore = input.close();
                return Err(ServeFailure::Startup(match restore {
                    Ok(()) => format!(
                        "stdout is not a usable pipe ({error}); an MCP host must launch this \
                         command with piped stdin and stdout"
                    ),
                    Err(restore) => format!(
                        "stdout is not a usable pipe ({error}), and restoring stdin failed: \
                         {restore}"
                    ),
                }));
            }
        };
        server
            .serve_stdio_io(&cx, input, output)
            .await
            .map_err(|error| ServeFailure::Serve(error.to_string()))
    });
    // The runtime belongs to this command: settle it before reporting, even after a failure.
    if !runtime.shutdown_timeout(RUNTIME_SHUTDOWN_GRACE) {
        return Err(result.err().unwrap_or_else(|| {
            ServeFailure::Serve("the runtime did not settle after serving ended".to_owned())
        }));
    }
    result
}

/// The Envoy MCP server: every tool in [`ENVOY_TOOLS`], sharing one session, each offloaded to
/// the blocking pool through one bounded lane.
fn envoy_server(config: McpServerConfig) -> Result<Server, String> {
    let session = Arc::new(Mutex::new(McpSession::new(config)));
    let lane = BlockingHandlerLane::new(MAX_TOOL_CALLS_IN_FLIGHT)
        .map_err(|error| format!("could not create the tool lane: {}", error.message))?;
    let mut builder = Server::new("fln-envoy", env!("CARGO_PKG_VERSION"))
        .protocol_policy(ProtocolPolicy::Auto)
        .map_err(|error| format!("protocol policy refused: {error}"))?
        // No server-owned ceiling: a kernel check runs to the engine's own execution limits.
        // A ceiling cannot preempt synchronous work; it would only discard a late answer.
        .request_timeout(0);
    for spec in ENVOY_TOOLS {
        let tool = EnvoyTool {
            spec: *spec,
            session: Arc::clone(&session),
        };
        let blocking = BlockingTool::new(tool, lane.clone())
            .map_err(|error| format!("could not register `{}`: {}", spec.name, error.message))?;
        builder = builder.tool(blocking);
    }
    Ok(builder.build())
}

// ---------------------------------------------------------------------------
// Live Envoy MCP session state
// ---------------------------------------------------------------------------

struct McpSession {
    config: McpServerConfig,
    dispatcher: EnvoyDispatcher,
    session_token: CapabilityToken,
    snapshots: SnapshotStore,
    bloodhound: BloodhoundIndex,
    current_env_root: [u8; 32],
    branch_contexts: std::collections::BTreeMap<u64, BranchProofContext>,
    escrow_pool: Arc<EscrowRssPool>,
}

impl McpSession {
    fn new(config: McpServerConfig) -> Self {
        let secret = MacaroonSecret::from_bytes(*b"fln-envoy-session-macaroon-key01");
        let mut dispatcher = EnvoyDispatcher::new(secret.clone(), 1, "fln-serve-mcp/1");
        dispatcher.set_allow_write_tools(config.allow_write_tools);
        let scope = CapabilityScope {
            allow_write_tools: config.allow_write_tools,
            ..CapabilityScope::default()
        };
        let session_token = CapabilityToken::mint(&secret, "stdio-session", scope);
        let mut snapshots = SnapshotStore::new();
        snapshots.set_current_epoch(1);
        Self {
            config,
            dispatcher,
            session_token,
            snapshots,
            bloodhound: BloodhoundIndex::new(),
            current_env_root: [0u8; 32],
            branch_contexts: std::collections::BTreeMap::new(),
            escrow_pool: EscrowRssPool::new(262_144), // 256 MiB lock-free Escrow RSS pool
        }
    }

    /// Run one Envoy tool. `still_wanted` reports whether the client still wants the answer; it
    /// turns false when the request is cancelled. Kernel and LSP work cannot be interrupted, so a
    /// mutating arm asks [`commit_gate`] before its first write to the session.
    fn handle_tool_call(
        &mut self,
        tool_name: &str,
        args: &Map<String, Value>,
        still_wanted: &dyn Fn() -> bool,
    ) -> Result<String, (i64, String)> {
        let idempotency_key = args
            .get("idempotency_key")
            .and_then(Value::as_str)
            .map(ToOwned::to_owned);

        match tool_name {
            "fln_check_source" => {
                let source = args
                    .get("source")
                    .and_then(Value::as_str)
                    .ok_or_else(|| {
                        (
                            -32602,
                            "fln_check_source requires string `source`".to_owned(),
                        )
                    })?
                    .to_owned();
                let req = ToolRequest {
                    tool: McpTool::CheckTerm,
                    idempotency_key,
                    budget: ToolBudget::default(),
                    snapshot_id: None,
                };
                let budget = req.budget;
                let max_bytes = self.config.max_bytes;
                let bloodhound = &mut self.bloodhound;
                let current_root = &mut self.current_env_root;
                let res = self
                    .dispatcher
                    .dispatch_tool(
                        &self.session_token,
                        &req,
                        *current_root,
                        ConsensusPolicy::Standard,
                        |cap| {
                            if source.len() > max_bytes {
                                return Err(fln_mcp::McpInconclusive::BudgetExceeded.into());
                            }
                            let started = Instant::now();
                            let probe = McpCancellationProbe { still_wanted };
                            let check_result = checked_module::check_inline(
                                &source,
                                Name::from_components(["__mcp"]),
                                CheckedModuleOptions {
                                    max_bytes,
                                    jobs: std::num::NonZeroUsize::MIN,
                                    posture: ImportPosture::ReuseVerified,
                                    cancellation: Some(&probe),
                                },
                            );
                            let elapsed_ms = started.elapsed().as_millis() as u64;
                            let resources = ResourceFacts {
                                wall_ms: elapsed_ms,
                                memory_bytes: source.len() as u64,
                                heartbeats: 1,
                            };
                            match check_result {
                                Ok(view) => {
                                    let root = view.logical_root_bytes();
                                    // Capability and commit gates run BEFORE mutating session
                                    // state so a capability-limited, over-budget, or cancelled
                                    // check leaves the last verified root and index untouched.
                                    if !cap.permits_env_root(&root) {
                                        return Err(McpError::Unauthorized(
                                            "checked environment root outside capability scope"
                                                .to_owned(),
                                        ));
                                    }
                                    commit_gate(budget, resources, still_wanted)?;
                                    *current_root = root;
                                    bloodhound.set_index_logical_root(root);
                                    let mut indexed = 0usize;
                                    for decl_entry in &view.declarations {
                                        let decl = IndexedDeclaration {
                                            name: decl_entry.display_name.clone(),
                                            statement: decl_entry.info.constant_val().type_.clone(),
                                            docstring: decl_entry.docstring.clone(),
                                            required_imports: view.declared_imports.clone(),
                                            required_instances: Vec::new(),
                                            is_simp: decl_entry.is_simp,
                                            is_instance: decl_entry.is_instance,
                                            prior_use_count: 0,
                                            fragility_score: 0,
                                            uses_private_api: decl_entry.is_private,
                                            logical_root: root,
                                        };
                                        if bloodhound.upsert(decl, HoundLimits::default()).is_ok() {
                                            indexed += 1;
                                        }
                                    }
                                    let payload = format!(
                                        "{{\"accepted\":true,\"module\":{},\"seed\":{},\"importPosture\":{},\"prelude\":{},\"baseLogicalRoot\":{},\"resultLogicalRoot\":{},\"declarationsIndexed\":{indexed}}}",
                                        json_string(&view.identity.module_name.to_display_string()),
                                        json_string(view.seed_label()),
                                        json_string(view.posture_label()),
                                        view.prelude,
                                        json_string(&view.imported_logical_root.0.to_hex()),
                                        json_string(&view.logical_root.0.to_hex()),
                                    );
                                    Ok(HandlerOutput {
                                        payload,
                                        resources,
                                        receipt_digest: Some(root),
                                        resulting_snapshot_id: None,
                                        resulting_env_root: Some(root),
                                    })
                                }
                                Err(err) if err.is_cancelled() || !still_wanted() => {
                                    Err(fln_mcp::McpInconclusive::Cancelled.into())
                                }
                                Err(err) if err.diagnostic_class == "resource" => {
                                    Err(fln_mcp::McpInconclusive::BudgetExceeded.into())
                                }
                                Err(err) if err.diagnostic_class == "inconclusive" => {
                                    let payload = format!(
                                        "{{\"accepted\":false,\"outcome\":\"inconclusive\",\"detail\":{}}}",
                                        json_string(&err.detail),
                                    );
                                    Ok(HandlerOutput {
                                        payload,
                                        resources,
                                        receipt_digest: None,
                                        resulting_snapshot_id: None,
                                        resulting_env_root: None,
                                    })
                                }
                                Err(err) if err.diagnostic_class == "internal-fault" => {
                                    let payload = format!(
                                        "{{\"accepted\":false,\"outcome\":\"internal-fault\",\"detail\":{}}}",
                                        json_string(&err.detail),
                                    );
                                    Ok(HandlerOutput {
                                        payload,
                                        resources,
                                        receipt_digest: None,
                                        resulting_snapshot_id: None,
                                        resulting_env_root: None,
                                    })
                                }
                                Err(err) => {
                                    let payload = format!(
                                        "{{\"accepted\":false,\"outcome\":\"rejected\",\"diagnosticClass\":{},\"detail\":{}}}",
                                        json_string(err.diagnostic_class),
                                        json_string(&err.detail),
                                    );
                                    Ok(HandlerOutput {
                                        payload,
                                        resources,
                                        receipt_digest: None,
                                        resulting_snapshot_id: None,
                                        resulting_env_root: None,
                                    })
                                }
                            }
                        },
                    )
                    .map_err(mcp_err_to_rpc)?;
                Ok(format_robot_result(&res))
            }
            "fln_goal_state" => {
                let source = args
                    .get("source")
                    .and_then(Value::as_str)
                    .ok_or_else(|| (-32602, "fln_goal_state requires string `source`".to_owned()))?
                    .to_owned();
                let mut offset = match args.get("offset") {
                    None | Some(Value::Null) => source.trim_end().len(),
                    Some(value) => {
                        let n = value.as_u64().ok_or_else(|| {
                            (
                                -32602,
                                "fln_goal_state `offset` must be a non-negative integer".to_owned(),
                            )
                        })?;
                        usize::try_from(n).unwrap_or(usize::MAX).min(source.len())
                    }
                };
                while offset > 0 && !source.is_char_boundary(offset) {
                    offset -= 1;
                }
                let max_bytes = self.config.max_bytes;
                let req = ToolRequest {
                    tool: McpTool::GoalState,
                    idempotency_key,
                    budget: ToolBudget::default(),
                    snapshot_id: None,
                };
                let budget = req.budget;
                let env_root = self.current_env_root;
                let snapshots = &mut self.snapshots;
                let branch_contexts = &mut self.branch_contexts;
                let source_for_ctx = source.clone();
                let res = self
                    .dispatcher
                    .dispatch_tool(
                        &self.session_token,
                        &req,
                        env_root,
                        ConsensusPolicy::Standard,
                        |_cap| {
                            if source.len() > max_bytes {
                                return Err(fln_mcp::McpInconclusive::BudgetExceeded.into());
                            }
                            let started = Instant::now();
                            use fln_server::dispatch::WorkspaceChecker;
                            let mut checker = crate::source_check::lsp::Checker::new();
                            let uri = "file:///mcp_goal_probe.lean";
                            let _ = checker.check(uri, &source, &[]);
                            let goals = match checker.query(
                                fln_server::dispatch::semantic::Query {
                                    kind: fln_server::dispatch::semantic::QueryKind::Goals,
                                    uri,
                                    version: 1,
                                    text: &source,
                                    offset,
                                },
                                &[],
                            ) {
                                Ok(Some(fln_server::dispatch::semantic::Answer::Goals {
                                    goals,
                                })) => goals,
                                _ => Vec::new(),
                            };
                            let mut snap_goals: Vec<Goal> = Vec::with_capacity(goals.len());
                            let mut structured_json: Vec<String> = Vec::with_capacity(goals.len());
                            for (idx, text) in goals.iter().enumerate() {
                                let (g, gj) = parse_structured_goal(idx as u32, text);
                                snap_goals.push(g);
                                structured_json.push(gj);
                            }
                            let resources = ResourceFacts {
                                wall_ms: started.elapsed().as_millis() as u64,
                                memory_bytes: source.len() as u64,
                                heartbeats: 1,
                            };
                            // A snapshot is stored, and its id spent, only for an answer that
                            // will be delivered.
                            commit_gate(budget, resources, still_wanted)?;
                            let snap_id =
                                snapshots.insert_root(SnapshotEnvelope::from_snapshot(
                                    ProofStateSnapshot {
                                        snapshot_id: 0,
                                        goals: snap_goals,
                                        env_root,
                                        journal_position: snapshots.len() as u64,
                                    },
                                    1,
                                ))?;
                            branch_contexts.insert(
                                snap_id,
                                BranchProofContext {
                                    source: source_for_ctx.clone(),
                                    offset,
                                    applied_tactics: Vec::new(),
                                },
                            );
                            let goals_json: Vec<String> =
                                goals.iter().map(|g| json_string(g)).collect();
                            let payload = format!(
                                "{{\"snapshotId\":{snap_id},\"offset\":{offset},\"goals\":[{}],\"structuredGoals\":[{}]}}",
                                goals_json.join(","),
                                structured_json.join(","),
                            );
                            Ok(HandlerOutput {
                                payload,
                                resources,
                                receipt_digest: None,
                                resulting_snapshot_id: Some(snap_id),
                                resulting_env_root: None,
                            })
                        },
                    )
                    .map_err(mcp_err_to_rpc)?;
                Ok(format_robot_result(&res))
            }
            "fln_fork_snapshot" => {
                let parent_id =
                    args.get("snapshot_id")
                        .and_then(Value::as_u64)
                        .ok_or_else(|| {
                            (
                                -32602,
                                "fln_fork_snapshot requires integer `snapshot_id`".to_owned(),
                            )
                        })?;
                let tag = match args.get("tag") {
                    None | Some(Value::Null) => None,
                    Some(value) => Some(
                        value
                            .as_str()
                            .ok_or_else(|| {
                                (
                                    -32602,
                                    "fln_fork_snapshot `tag` must be a string".to_owned(),
                                )
                            })?
                            .to_owned(),
                    ),
                };
                let export_digest = match args.get("export_digest") {
                    None | Some(Value::Null) => false,
                    Some(value) => value.as_bool().ok_or_else(|| {
                        (
                            -32602,
                            "fln_fork_snapshot `export_digest` must be a boolean".to_owned(),
                        )
                    })?,
                };
                let export_only = match args.get("export_only") {
                    None | Some(Value::Null) => false,
                    Some(value) => value.as_bool().ok_or_else(|| {
                        (
                            -32602,
                            "fln_fork_snapshot `export_only` must be a boolean".to_owned(),
                        )
                    })?,
                };
                if export_only && tag.is_some() {
                    return Err((
                        -32602,
                        "fln_fork_snapshot `export_only` cannot be combined with `tag`".to_owned(),
                    ));
                }
                let args_digest =
                    fork_args_digest(parent_id, tag.as_deref(), export_digest, export_only);
                let req = ToolRequest {
                    tool: McpTool::ApplyTactic,
                    idempotency_key,
                    budget: ToolBudget::default(),
                    snapshot_id: Some(parent_id),
                };
                let budget = req.budget;
                let max_bytes = self.config.max_bytes;
                let env_root = self.current_env_root;
                let snapshots = &mut self.snapshots;
                let branch_contexts = &mut self.branch_contexts;
                let escrow = Arc::clone(&self.escrow_pool);
                let res = self
                    .dispatcher
                    .dispatch_tool_idempotent(
                        &self.session_token,
                        &req,
                        env_root,
                        args_digest,
                        ConsensusPolicy::Standard,
                        |_cap| {
                            let _grant = escrow
                                .try_acquire(64)
                                .map_err(|_| fln_mcp::McpInconclusive::BudgetExceeded)?;
                            let started = Instant::now();
                            let export_limits = McpLimits {
                                max_bytes,
                                ..McpLimits::default()
                            };
                            if export_only {
                                commit_gate(
                                    budget,
                                    ResourceFacts {
                                        wall_ms: 0,
                                        memory_bytes: 0,
                                        heartbeats: 1,
                                    },
                                    still_wanted,
                                )?;
                                let exported = snapshots.export_snapshot(parent_id, export_limits)?;
                                let handle = snapshots
                                    .get_live(parent_id)?;
                                let lineage = snapshots.lineage(parent_id)?;
                                let first_tag = handle
                                    .goal_view(0)
                                    .and_then(|(g, _)| g.tag.map(str::to_owned));
                                let resources = ResourceFacts {
                                    wall_ms: started.elapsed().as_millis() as u64,
                                    memory_bytes: exported.bytes.len() as u64,
                                    heartbeats: 1,
                                };
                                commit_gate(budget, resources, still_wanted)?;
                                let parent_json = handle
                                    .parent_snapshot_id()
                                    .map_or_else(|| "null".to_owned(), |p| p.to_string());
                                let tag_json = first_tag
                                    .as_deref()
                                    .map_or_else(|| "null".to_owned(), json_string);
                                let lineage_json: Vec<String> =
                                    lineage.iter().map(ToString::to_string).collect();
                                let payload = format!(
                                    "{{\"parentSnapshotId\":{parent_json},\"snapshotId\":{parent_id},\"journalPosition\":{},\"goalCount\":{},\"firstGoalTag\":{tag_json},\"lineage\":[{}],\"exported\":true,\"encodedBytes\":{},\"contentSha256\":{},\"exportWork\":{}}}",
                                    handle.journal_position(),
                                    handle.goal_count(),
                                    lineage_json.join(","),
                                    exported.bytes.len(),
                                    json_string(&hex32(&exported.content_hash)),
                                    format_snapshot_work(&exported.work),
                                );
                                return Ok(HandlerOutput {
                                    payload,
                                    resources,
                                    receipt_digest: None,
                                    resulting_snapshot_id: Some(parent_id),
                                    resulting_env_root: None,
                                });
                            }

                            let pre_resources = ResourceFacts {
                                wall_ms: 0,
                                memory_bytes: 0,
                                heartbeats: 1,
                            };
                            // The fork stores a snapshot and spends an id, so it commits only
                            // an answer that will be delivered.
                            commit_gate(budget, pre_resources, still_wanted)?;
                            let receipt = snapshots.fork_delta(
                                parent_id,
                                SnapshotDelta::AdvanceJournalAndTagFirst { delta: 1, tag },
                            )?;
                            let child_id = receipt.snapshot_id;
                            let (exported_json, resources) = if export_digest {
                                let exported = match snapshots.export_snapshot(child_id, export_limits) {
                                    Ok(exp) => exp,
                                    Err(err) => {
                                        let _ = snapshots.prune_subtree(child_id);
                                        return Err(err);
                                    }
                                };
                                let export_resources = ResourceFacts {
                                    wall_ms: started.elapsed().as_millis() as u64,
                                    memory_bytes: exported.bytes.len() as u64,
                                    heartbeats: 1,
                                };
                                if let Err(err) = commit_gate(budget, export_resources, still_wanted) {
                                    let _ = snapshots.prune_subtree(child_id);
                                    return Err(err);
                                }
                                (
                                    format!(
                                        ",\"exported\":true,\"encodedBytes\":{},\"contentSha256\":{},\"exportWork\":{}",
                                        exported.bytes.len(),
                                        json_string(&hex32(&exported.content_hash)),
                                        format_snapshot_work(&exported.work),
                                    ),
                                    export_resources,
                                )
                            } else {
                                (
                                    ",\"exported\":false,\"contentSha256\":null".to_owned(),
                                    ResourceFacts {
                                        wall_ms: started.elapsed().as_millis() as u64,
                                        memory_bytes: 0,
                                        heartbeats: 1,
                                    },
                                )
                            };
                            if let Some(parent_ctx) = branch_contexts.get(&parent_id).cloned() {
                                branch_contexts.insert(child_id, parent_ctx);
                            }
                            let payload = format!(
                                "{{\"parentSnapshotId\":{parent_id},\"snapshotId\":{child_id},\"journalPosition\":{},\"goalCount\":{},\"forkWork\":{}{exported_json}}}",
                                receipt.journal_position,
                                receipt.goal_count,
                                format_snapshot_work(&receipt.work),
                            );
                            Ok(HandlerOutput {
                                payload,
                                resources,
                                receipt_digest: None,
                                resulting_snapshot_id: Some(child_id),
                                resulting_env_root: None,
                            })
                        },
                    )
                    .map_err(mcp_err_to_rpc)?;
                Ok(format_robot_result(&res))
            }
            "fln_search_lemmas" => {
                let query_str = args
                    .get("query")
                    .and_then(Value::as_str)
                    .ok_or_else(|| {
                        (
                            -32602,
                            "fln_search_lemmas requires string `query`".to_owned(),
                        )
                    })?
                    .to_owned();
                let mode = match args.get("mode") {
                    None | Some(Value::Null) => "text",
                    Some(value) => match value.as_str() {
                        Some("text") => "text",
                        Some("pattern") => "pattern",
                        _ => {
                            return Err((
                                -32602,
                                "fln_search_lemmas `mode` must be `text` or `pattern`".to_owned(),
                            ));
                        }
                    },
                };
                let limit = match args.get("limit") {
                    None | Some(Value::Null) => 10,
                    Some(value) => value.as_u64().ok_or_else(|| {
                        (
                            -32602,
                            "fln_search_lemmas `limit` must be a non-negative integer".to_owned(),
                        )
                    })?,
                }
                .clamp(1, 100) as u32;
                let req = ToolRequest {
                    tool: McpTool::SearchLemmas,
                    idempotency_key,
                    budget: ToolBudget::default(),
                    snapshot_id: None,
                };
                let env_root = self.current_env_root;
                let bloodhound = &self.bloodhound;
                let res = self
                    .dispatcher
                    .dispatch_tool(
                        &self.session_token,
                        &req,
                        env_root,
                        ConsensusPolicy::Standard,
                        |_cap| {
                            let started = Instant::now();
                            let kind = if mode == "pattern" {
                                SearchQueryKind::TypePattern(query_str.clone())
                            } else {
                                SearchQueryKind::Text(query_str.clone())
                            };
                            let query = SearchQuery {
                                kind,
                                limit,
                                min_grade: CandidateGrade::Initial,
                                verify: false,
                            };
                            // Search reads the session and stops when the client cancels.
                            let mut abandoned = || !still_wanted();
                            let report = search_with_pipeline(
                                bloodhound,
                                &query,
                                &[],
                                Some(env_root),
                                None,
                                HoundLimits::default(),
                                &mut abandoned,
                                None::<fn(&fln_hound::CandidateCard) -> Result<fln_hound::RefinementScore, String>>,
                                None::<fn(&fln_hound::CandidateCard) -> fln_hound::CandidateVerification>,
                            )
                            .map_err(hound_err_to_mcp)?;
                            let cards: Vec<String> = report
                                .outcome
                                .candidates
                                .iter()
                                .map(|c| {
                                    let grade = match c.grade {
                                        CandidateGrade::Initial => "initial",
                                        CandidateGrade::Refined => "refined",
                                        CandidateGrade::Verified => "verified",
                                    };
                                    let score = if c.score.is_finite() { c.score } else { 0.0 };
                                    format!(
                                        "{{\"name\":{},\"score\":{score:.4},\"grade\":{}}}",
                                        json_string(&c.name.to_display_string()),
                                        json_string(grade),
                                    )
                                })
                                .collect();
                            let payload = format!(
                                "{{\"indexedDeclarations\":{},\"staleIndex\":{},\"candidates\":[{}]}}",
                                bloodhound.len(),
                                report.stale_index_detected,
                                cards.join(","),
                            );
                            Ok(HandlerOutput {
                                payload,
                                resources: ResourceFacts {
                                    wall_ms: started.elapsed().as_millis() as u64,
                                    memory_bytes: 0,
                                    heartbeats: 1,
                                },
                                receipt_digest: None,
                                resulting_snapshot_id: None,
                                resulting_env_root: None,
                            })
                        },
                    )
                    .map_err(mcp_err_to_rpc)?;
                Ok(format_robot_result(&res))
            }
            "fln_ledger_stats" => {
                let dir_arg = match args.get("dir") {
                    None | Some(Value::Null) => self
                        .config
                        .cache_dir
                        .clone()
                        .unwrap_or_else(|| PathBuf::from(".fln-cache")),
                    Some(value) => PathBuf::from(value.as_str().ok_or_else(|| {
                        (-32602, "fln_ledger_stats `dir` must be a string".to_owned())
                    })?),
                };
                let max_bytes = self.config.max_bytes;
                let req = ToolRequest {
                    tool: McpTool::LedgerQuery,
                    idempotency_key,
                    budget: ToolBudget::default(),
                    snapshot_id: None,
                };
                let env_root = self.current_env_root;
                let res = self
                    .dispatcher
                    .dispatch_tool(
                        &self.session_token,
                        &req,
                        env_root,
                        ConsensusPolicy::Standard,
                        |_cap| {
                            let started = Instant::now();
                            // A read-only view: it creates nothing, sweeps nothing and never
                            // waits on a writer. A directory without a manifest would read as an
                            // empty ledger, which for a directory the client merely named is the
                            // wrong answer, so it is refused instead.
                            if !dir_arg.join(MANIFEST_FILE_NAME).is_file() {
                                return Err(McpError::PreconditionFailed(format!(
                                    "`{}` holds no ledger ({MANIFEST_FILE_NAME} is absent); \
                                     fln_ledger_stats reads an existing cache and creates nothing",
                                    dir_arg.display()
                                )));
                            }
                            let disk = DiskCasView::open_read_only(
                                &dir_arg,
                                LedgerLimits {
                                    max_bytes,
                                    ..LedgerLimits::default()
                                },
                            )
                            .map_err(ledger_err_to_mcp)?;
                            let store = disk.store();
                            let payload = format!(
                                "{{\"dir\":{},\"generation\":{},\"entries\":{},\"totalBytes\":{},\"quarantined\":{}}}",
                                json_string(&dir_arg.display().to_string()),
                                disk.generation(),
                                store.len(),
                                store.total_bytes(),
                                store.quarantine_records().len(),
                            );
                            Ok(HandlerOutput {
                                payload,
                                resources: ResourceFacts {
                                    wall_ms: started.elapsed().as_millis() as u64,
                                    memory_bytes: 0,
                                    heartbeats: 1,
                                },
                                receipt_digest: None,
                                resulting_snapshot_id: None,
                                resulting_env_root: None,
                            })
                        },
                    )
                    .map_err(mcp_err_to_rpc)?;
                Ok(format_robot_result(&res))
            }
            "fln_replay_trace" => {
                let path_str = args
                    .get("path")
                    .and_then(Value::as_str)
                    .ok_or_else(|| (-32602, "fln_replay_trace requires string `path`".to_owned()))?
                    .to_owned();
                let max_bytes = self.config.max_bytes;
                let req = ToolRequest {
                    tool: McpTool::TraceQuery,
                    idempotency_key,
                    budget: ToolBudget::default(),
                    snapshot_id: None,
                };
                let env_root = self.current_env_root;
                let res = self
                    .dispatcher
                    .dispatch_tool(
                        &self.session_token,
                        &req,
                        env_root,
                        ConsensusPolicy::Standard,
                        |_cap| {
                            let started = Instant::now();
                            let bytes = read_bounded(Path::new(&path_str), max_bytes, "trace")
                                .map_err(read_err_to_mcp)?;
                            let limits = TraceLimits {
                                max_bytes,
                                ..TraceLimits::default()
                            };
                            let events = if bytes.starts_with(REPLAY_BUNDLE_MAGIC) {
                                decode_replay_bundle(&bytes, limits)
                                    .map_err(trace_err_to_mcp)?
                                    .1
                            } else if bytes.starts_with(TRACE_WIRE_MAGIC) {
                                decode_events(&bytes, limits).map_err(trace_err_to_mcp)?
                            } else {
                                // The client named a file that is no trace: bad input, like a
                                // corrupt trace body, never an internal fault.
                                return Err(McpError::PreconditionFailed(
                                    "trace does not start with FLNRPLY1 or FLNTRCE1".to_owned(),
                                ));
                            };
                            let digest = journal_digest(&events);
                            let graph = CausalProofGraph::rebuild_from_journal(&events, limits)
                                .map_err(trace_err_to_mcp)?;
                            let auth = graph.authoritative_view();
                            let payload = format!(
                                "{{\"journalDigest\":{},\"events\":{},\"nodes\":{},\"edges\":{},\"authoritativeEdges\":{}}}",
                                json_string(&hex32(&digest)),
                                events.len(),
                                graph.node_count(),
                                graph.edge_count(),
                                auth.authoritative_edge_count(),
                            );
                            Ok(HandlerOutput {
                                payload,
                                resources: ResourceFacts {
                                    wall_ms: started.elapsed().as_millis() as u64,
                                    memory_bytes: bytes.len() as u64,
                                    heartbeats: 1,
                                },
                                receipt_digest: None,
                                resulting_snapshot_id: None,
                                resulting_env_root: None,
                            })
                        },
                    )
                    .map_err(mcp_err_to_rpc)?;
                Ok(format_robot_result(&res))
            }
            "fln_apply_tactic" => {
                let parent_id =
                    args.get("snapshot_id")
                        .and_then(Value::as_u64)
                        .ok_or_else(|| {
                            (
                                -32602,
                                "fln_apply_tactic requires integer `snapshot_id`".to_owned(),
                            )
                        })?;
                let tactic = args
                    .get("tactic")
                    .and_then(Value::as_str)
                    .ok_or_else(|| {
                        (
                            -32602,
                            "fln_apply_tactic requires string `tactic`".to_owned(),
                        )
                    })?
                    .to_owned();
                let mut budget = ToolBudget::default();
                if let Some(wall_ms) = args.get("budget_ms").and_then(Value::as_u64) {
                    budget.wall_ms = wall_ms;
                }
                let req = ToolRequest {
                    tool: McpTool::ApplyTactic,
                    idempotency_key,
                    budget,
                    snapshot_id: Some(parent_id),
                };
                let max_bytes = self.config.max_bytes;
                let env_root = self.current_env_root;
                let snapshots = &mut self.snapshots;
                let branch_contexts = &mut self.branch_contexts;
                let escrow = Arc::clone(&self.escrow_pool);
                let res = self
                    .dispatcher
                    .dispatch_tool(
                        &self.session_token,
                        &req,
                        env_root,
                        ConsensusPolicy::Standard,
                        |_cap| {
                            let _grant = escrow
                                .try_acquire(256)
                                .map_err(|_| fln_mcp::McpInconclusive::BudgetExceeded)?;
                            let started = Instant::now();
                            let _ = snapshots.get_live(parent_id)?;
                            let parent_ctx = branch_contexts.get(&parent_id).cloned().ok_or_else(
                                || {
                                    McpError::PreconditionFailed(format!(
                                        "snapshot {parent_id} has no live Lean proof source context; create it via fln_goal_state or fln_fork_snapshot"
                                    ))
                                },
                            )?;
                            let (next_source, next_offset) =
                                splice_tactic_into_source(&parent_ctx, &tactic);
                            if next_source.len() > max_bytes {
                                return Err(fln_mcp::McpInconclusive::BudgetExceeded.into());
                            }
                            let opts = CheckedModuleOptions {
                                max_bytes,
                                jobs: crate::default_import_jobs(),
                                posture: ImportPosture::ReuseVerified,
                                cancellation: None,
                            };
                            if let Ok(view) = checked_module::check_inline(
                                &next_source,
                                Name::from_components(["EnvoyTacticBranch"]),
                                opts,
                            ) {
                                let root_bytes = view.logical_root.0.0;
                                let root_hex = view.logical_root.0.to_hex();
                                let resources = ResourceFacts {
                                    wall_ms: started.elapsed().as_millis() as u64,
                                    memory_bytes: next_source.len() as u64,
                                    heartbeats: 1,
                                };
                                commit_gate(budget, resources, still_wanted)?;
                                let receipt = snapshots.fork_delta(
                                    parent_id,
                                    SnapshotDelta::AdvanceJournal(1),
                                )?;
                                let child_id = receipt.snapshot_id;
                                let mut next_tactics = parent_ctx.applied_tactics;
                                next_tactics.push(tactic.clone());
                                branch_contexts.insert(
                                    child_id,
                                    BranchProofContext {
                                        source: next_source,
                                        offset: next_offset,
                                        applied_tactics: next_tactics,
                                    },
                                );
                                let payload = format!(
                                    "{{\"status\":\"solved\",\"parentSnapshotId\":{parent_id},\"snapshotId\":{child_id},\"tactic\":{},\"remainingGoals\":[],\"structuredGoals\":[],\"dataGrade\":\"Verified\",\"logicalRoot\":{},\"receiptSha256\":{}}}",
                                    json_string(&tactic),
                                    json_string(&root_hex),
                                    json_string(&hex32(&root_bytes)),
                                );
                                return Ok(HandlerOutput {
                                    payload,
                                    resources,
                                    receipt_digest: Some(root_bytes),
                                    resulting_snapshot_id: Some(child_id),
                                    resulting_env_root: Some(root_bytes),
                                });
                            }

                            // Check partial progress via Lantern's incremental goal observer
                            use fln_server::dispatch::WorkspaceChecker;
                            let mut checker = crate::source_check::lsp::Checker::new();
                            let uri = "file:///mcp_tactic_branch.lean";
                            let _ = checker.check(uri, &next_source, &[]);
                            let rem_goals = match checker.query(
                                fln_server::dispatch::semantic::Query {
                                    kind: fln_server::dispatch::semantic::QueryKind::Goals,
                                    uri,
                                    version: 1,
                                    text: &next_source,
                                    offset: next_offset.min(next_source.len()),
                                },
                                &[],
                            ) {
                                Ok(Some(fln_server::dispatch::semantic::Answer::Goals {
                                    goals,
                                })) => goals,
                                _ => Vec::new(),
                            };
                            let resources = ResourceFacts {
                                wall_ms: started.elapsed().as_millis() as u64,
                                memory_bytes: next_source.len() as u64,
                                heartbeats: 1,
                            };
                            commit_gate(budget, resources, still_wanted)?;
                            if rem_goals.is_empty() {
                                return Err(McpError::PreconditionFailed(format!(
                                    "tactic `{tactic}` failed to close or advance goal on snapshot {parent_id}"
                                )));
                            }
                            let receipt = snapshots
                                .fork_delta(parent_id, SnapshotDelta::AdvanceJournal(1))?;
                            let child_id = receipt.snapshot_id;
                            let mut next_tactics = parent_ctx.applied_tactics;
                            next_tactics.push(tactic.clone());
                            branch_contexts.insert(
                                child_id,
                                BranchProofContext {
                                    source: next_source,
                                    offset: next_offset,
                                    applied_tactics: next_tactics,
                                },
                            );
                            let rem_json: Vec<String> =
                                rem_goals.iter().map(|g| json_string(g)).collect();
                            let struct_json: Vec<String> = rem_goals
                                .iter()
                                .enumerate()
                                .map(|(i, g)| parse_structured_goal(i as u32, g).1)
                                .collect();
                            let payload = format!(
                                "{{\"status\":\"progress\",\"parentSnapshotId\":{parent_id},\"snapshotId\":{child_id},\"tactic\":{},\"remainingGoals\":[{}],\"structuredGoals\":[{}],\"dataGrade\":\"Provisional\"}}",
                                json_string(&tactic),
                                rem_json.join(","),
                                struct_json.join(","),
                            );
                            Ok(HandlerOutput {
                                payload,
                                resources,
                                receipt_digest: None,
                                resulting_snapshot_id: Some(child_id),
                                resulting_env_root: None,
                            })
                        },
                    )
                    .map_err(mcp_err_to_rpc)?;
                Ok(format_robot_result(&res))
            }
            "fln_eval" => {
                let source = args
                    .get("source")
                    .and_then(Value::as_str)
                    .unwrap_or("")
                    .to_owned();
                let expression = args
                    .get("expression")
                    .and_then(Value::as_str)
                    .map(ToOwned::to_owned);
                if source.is_empty() && expression.is_none() {
                    return Err((
                        -32602,
                        "fln_eval requires `source` and/or `expression`".to_owned(),
                    ));
                }
                let req = ToolRequest {
                    tool: McpTool::Eval,
                    idempotency_key,
                    budget: ToolBudget::default(),
                    snapshot_id: None,
                };
                let budget = req.budget;
                let max_bytes = self.config.max_bytes;
                let env_root = self.current_env_root;
                let res = self
                    .dispatcher
                    .dispatch_tool(
                        &self.session_token,
                        &req,
                        env_root,
                        ConsensusPolicy::Standard,
                        |_cap| {
                            let started = Instant::now();
                            let (value, steps) =
                                run_golem_eval(&source, expression.as_deref(), max_bytes)
                                    .map_err(McpError::PreconditionFailed)?;
                            let resources = ResourceFacts {
                                wall_ms: started.elapsed().as_millis() as u64,
                                memory_bytes: source.len() as u64,
                                heartbeats: steps.max(1),
                            };
                            commit_gate(budget, resources, still_wanted)?;
                            let payload = format!(
                                "{{\"value\":{},\"steps\":{steps},\"engine\":\"golem\",\"dataGrade\":\"Verified\"}}",
                                json_string(&value),
                            );
                            Ok(HandlerOutput {
                                payload,
                                resources,
                                receipt_digest: None,
                                resulting_snapshot_id: None,
                                resulting_env_root: None,
                            })
                        },
                    )
                    .map_err(mcp_err_to_rpc)?;
                Ok(format_robot_result(&res))
            }
            "fln_get_certificate" => {
                let snap_id = args.get("snapshot_id").and_then(Value::as_u64);
                let inline_source = args
                    .get("source")
                    .and_then(Value::as_str)
                    .map(ToOwned::to_owned);
                let source = match (inline_source, snap_id) {
                    (Some(s), _) => s,
                    (None, Some(id)) => self
                        .branch_contexts
                        .get(&id)
                        .map(|c| c.source.clone())
                        .ok_or_else(|| {
                            (
                                -32602,
                                format!("snapshot {id} has no retained source context"),
                            )
                        })?,
                    (None, None) => {
                        return Err((
                            -32602,
                            "fln_get_certificate requires `source` or `snapshot_id`".to_owned(),
                        ));
                    }
                };
                let req = ToolRequest {
                    tool: McpTool::GetCertificate,
                    idempotency_key,
                    budget: ToolBudget::default(),
                    snapshot_id: snap_id,
                };
                let budget = req.budget;
                let max_bytes = self.config.max_bytes;
                let env_root = self.current_env_root;
                let res = self
                    .dispatcher
                    .dispatch_tool(
                        &self.session_token,
                        &req,
                        env_root,
                        ConsensusPolicy::Standard,
                        |_cap| {
                            let started = Instant::now();
                            let (root_hex, cert_sha, decls, axioms) =
                                build_kernel_certificate(&source, max_bytes)
                                    .map_err(McpError::PreconditionFailed)?;
                            let resources = ResourceFacts {
                                wall_ms: started.elapsed().as_millis() as u64,
                                memory_bytes: source.len() as u64,
                                heartbeats: 1,
                            };
                            commit_gate(budget, resources, still_wanted)?;
                            let decls_json: Vec<String> =
                                decls.iter().map(|d| json_string(d)).collect();
                            let axioms_json: Vec<String> =
                                axioms.iter().map(|a| json_string(a)).collect();
                            let payload = format!(
                                "{{\"schema\":\"fln.mcp.certificate/1\",\"logicalRoot\":{},\"certificateSha256\":{},\"declarations\":[{}],\"axioms\":[{}],\"importPosture\":\"reuse-verified\",\"dataGrade\":\"Verified\"}}",
                                json_string(&root_hex),
                                json_string(&hex32(&cert_sha)),
                                decls_json.join(","),
                                axioms_json.join(","),
                            );
                            Ok(HandlerOutput {
                                payload,
                                resources,
                                receipt_digest: Some(cert_sha),
                                resulting_snapshot_id: snap_id,
                                resulting_env_root: None,
                            })
                        },
                    )
                    .map_err(mcp_err_to_rpc)?;
                Ok(format_robot_result(&res))
            }
            "fln_orchestrate_mission" => {
                let mission_id = args
                    .get("mission_id")
                    .and_then(Value::as_str)
                    .ok_or_else(|| {
                        (
                            -32602,
                            "fln_orchestrate_mission requires string `mission_id`".to_owned(),
                        )
                    })?
                    .to_owned();
                let base_snapshot_id = args
                    .get("base_snapshot_id")
                    .and_then(Value::as_u64)
                    .ok_or_else(|| {
                        (
                            -32602,
                            "fln_orchestrate_mission requires integer `base_snapshot_id`"
                                .to_owned(),
                        )
                    })?;
                let agents_arr = args
                    .get("agents")
                    .and_then(Value::as_array)
                    .ok_or_else(|| {
                        (
                            -32602,
                            "fln_orchestrate_mission requires array `agents`".to_owned(),
                        )
                    })?
                    .clone();
                let req = ToolRequest {
                    tool: McpTool::CheckTerm,
                    idempotency_key,
                    budget: ToolBudget::default(),
                    snapshot_id: Some(base_snapshot_id),
                };
                let budget = req.budget;
                let env_root = self.current_env_root;
                let snapshots = &mut self.snapshots;
                let res = self
                    .dispatcher
                    .dispatch_tool(
                        &self.session_token,
                        &req,
                        env_root,
                        ConsensusPolicy::Standard,
                        |_cap| {
                            let started = Instant::now();
                            let mut agent_regions: std::collections::BTreeMap<
                                String,
                                std::collections::BTreeSet<Name>,
                            > = std::collections::BTreeMap::new();
                            let mut proposals = Vec::new();
                            let mut base_env: std::collections::BTreeMap<Name, MissionDeclState> =
                                std::collections::BTreeMap::new();

                            for item in &agents_arr {
                                let agent_id = item
                                    .get("agent_id")
                                    .and_then(Value::as_str)
                                    .ok_or_else(|| {
                                        McpError::PreconditionFailed(
                                            "each agent requires string `agent_id`".to_owned(),
                                        )
                                    })?
                                    .to_owned();
                                let mut region = std::collections::BTreeSet::new();
                                if let Some(reg_arr) =
                                    item.get("impact_region").and_then(Value::as_array)
                                {
                                    for d in reg_arr {
                                        if let Some(ds) = d.as_str() {
                                            let dn = Name::from_components(ds.split('.'));
                                            region.insert(dn.clone());
                                            base_env.entry(dn.clone()).or_insert_with(|| {
                                                MissionDeclState {
                                                    name: dn,
                                                    statement_hash: [0u8; 32],
                                                    value_hash: None,
                                                    reads_declarations: Default::default(),
                                                    writes_extensions: Default::default(),
                                                    reads_extensions: Default::default(),
                                                }
                                            });
                                        }
                                    }
                                }
                                let target_str = item
                                    .get("target_declaration")
                                    .and_then(Value::as_str)
                                    .ok_or_else(|| {
                                        McpError::PreconditionFailed(
                                            "each agent requires string `target_declaration`"
                                                .to_owned(),
                                        )
                                    })?;
                                let target_decl = Name::from_components(target_str.split('.'));
                                let mut writes_ext = std::collections::BTreeSet::new();
                                if let Some(exts) =
                                    item.get("writes_extensions").and_then(Value::as_array)
                                {
                                    for e in exts {
                                        if let Some(es) = e.as_str() {
                                            writes_ext.insert(Name::from_components(es.split('.')));
                                        }
                                    }
                                }
                                let mut reads_decls = std::collections::BTreeSet::new();
                                if let Some(rds) =
                                    item.get("reads_declarations").and_then(Value::as_array)
                                {
                                    for r in rds {
                                        if let Some(rs) = r.as_str() {
                                            reads_decls
                                                .insert(Name::from_components(rs.split('.')));
                                        }
                                    }
                                }
                                let val_text = item
                                    .get("proof_body")
                                    .and_then(Value::as_str)
                                    .unwrap_or("rfl");
                                let stmt_hash = fln_hash::domain::hash(
                                    fln_hash::domain::Domain::DeclContent,
                                    target_str.as_bytes(),
                                )
                                .0;
                                let val_hash = fln_hash::domain::hash(
                                    fln_hash::domain::Domain::DeclContent,
                                    val_text.as_bytes(),
                                )
                                .0;
                                agent_regions.insert(agent_id.clone(), region);
                                proposals.push(PatchProposal {
                                    agent_id,
                                    target_declaration: target_decl,
                                    new_statement_hash: stmt_hash,
                                    new_value_hash: Some(val_hash),
                                    reads_declarations: reads_decls,
                                    writes_extensions: writes_ext,
                                    reads_extensions: Default::default(),
                                });
                            }

                            let mut coord = MissionCoordinator::start_mission(
                                snapshots,
                                mission_id.clone(),
                                base_snapshot_id,
                                base_env,
                                agent_regions,
                            )?;
                            let exec = coord.execute_and_merge(snapshots, &proposals, |p, _| {
                                let digest = fln_trace::journal::sha256(
                                    p.target_declaration.to_display_string().as_bytes(),
                                );
                                KernelProposalVerdict::Accepted {
                                    receipt_digest: digest,
                                }
                            })?;
                            let (outcome_str, conflicts_json): (&str, Vec<String>) =
                                match &exec.receipt.merge {
                                    fln_mcp::MergeOutcome::Success => ("success", Vec::new()),
                                    fln_mcp::MergeOutcome::Conflict { conflicts: cs } => (
                                        "conflict",
                                        cs.iter().map(|c| json_string(c)).collect(),
                                    ),
                                    fln_mcp::MergeOutcome::RolledBack { .. } => {
                                        ("rolled_back", Vec::new())
                                    }
                                };
                            let resources = ResourceFacts {
                                wall_ms: started.elapsed().as_millis() as u64,
                                memory_bytes: 0,
                                heartbeats: proposals.len().max(1) as u64,
                            };
                            commit_gate(budget, resources, still_wanted)?;
                            let payload = format!(
                                "{{\"missionId\":{},\"outcome\":{},\"rollbackRoot\":{},\"finalEnvRoot\":{},\"committedSnapshotId\":{},\"acceptedReceipts\":{},\"conflicts\":[{}]}}",
                                json_string(&mission_id),
                                json_string(outcome_str),
                                json_string(&hex32(&exec.receipt.rollback_root)),
                                json_string(&hex32(&exec.final_env_root)),
                                exec.committed_snapshot_id
                                    .map_or_else(|| "null".to_owned(), |id| id.to_string()),
                                exec.accepted_receipts.len(),
                                conflicts_json.join(","),
                            );
                            Ok(HandlerOutput {
                                payload,
                                resources,
                                receipt_digest: None,
                                resulting_snapshot_id: exec.committed_snapshot_id,
                                resulting_env_root: Some(exec.final_env_root),
                            })
                        },
                    )
                    .map_err(mcp_err_to_rpc)?;
                Ok(format_robot_result(&res))
            }
            "fln_write_file" => {
                let path = args
                    .get("path")
                    .and_then(Value::as_str)
                    .unwrap_or("")
                    .to_owned();
                let content = args
                    .get("content")
                    .and_then(Value::as_str)
                    .map(ToOwned::to_owned);
                let expected_sha256 = args
                    .get("expected_sha256")
                    .and_then(Value::as_str)
                    .map(ToOwned::to_owned);
                let key = idempotency_key.unwrap_or_default();
                let patch_digest = content
                    .as_deref()
                    .map(|c| fln_trace::journal::sha256(c.as_bytes()))
                    .unwrap_or([0u8; 32]);
                let req = WriteToolRequest {
                    action: WriteToolAction::ApplyFilePatch {
                        relative_path: path.clone(),
                        patch_digest,
                    },
                    precondition_env_root: self.current_env_root,
                    idempotency_key: key,
                    budget: ToolBudget::default(),
                };
                let workspace_root = self.config.workspace_root.clone().unwrap_or_else(|| {
                    std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."))
                });
                let mut before_sha_recorded = expected_sha256.clone().unwrap_or_default();
                let mut written_bytes_recorded = content.as_ref().map_or(0usize, String::len);
                // Routed through EnvoyDispatcher::dispatch_write_tool so default-off
                // write-tool denial and all 5 write guards are enforced identically.
                let res = self
                    .dispatcher
                    .dispatch_write_tool(&self.session_token, &req, self.current_env_root, |_cap| {
                        let started = Instant::now();
                        let (Some(body), Some(exp_sha)) = (content.as_deref(), expected_sha256.as_deref()) else {
                            return Err(McpError::PreconditionFailed(
                                "fln_write_file requires string `content` and `expected_sha256` precondition (`EMPTY` for new files or 64-hex SHA-256)".to_owned(),
                            ));
                        };
                        let (before_sha, after_sha_bytes, written_bytes) =
                            execute_guarded_write_file(&workspace_root, &path, body, exp_sha)?;
                        before_sha_recorded = before_sha;
                        written_bytes_recorded = written_bytes;
                        Ok(HandlerOutput {
                            payload: after_sha_bytes,
                            resources: ResourceFacts {
                                wall_ms: started.elapsed().as_millis() as u64,
                                memory_bytes: written_bytes as u64,
                                heartbeats: 1,
                            },
                            receipt_digest: Some(after_sha_bytes),
                            resulting_snapshot_id: None,
                            resulting_env_root: None,
                        })
                    })
                    .map_err(mcp_err_to_rpc)?;
                let write_payload = format!(
                    "{{\"written\":true,\"path\":{},\"beforeSha256\":{},\"afterSha256\":{},\"bytes\":{written_bytes_recorded}}}",
                    json_string(&path),
                    json_string(&before_sha_recorded),
                    json_string(&hex32(&res.payload)),
                );
                let string_res = fln_mcp::RobotToolResult {
                    response: res.response,
                    provenance: res.provenance,
                    payload: write_payload,
                };
                Ok(format_robot_result(&string_res))
            }
            _ => Err((-32602, format!("unknown MCP tool `{tool_name}`"))),
        }
    }
}

/// A Bloodhound stop is an inconclusive outcome (FL-INV-07), so it answers -32003 like every other
/// resource or cancellation stop; only a malformed pattern or input is the client's error.
fn hound_err_to_mcp(error: HoundError) -> McpError {
    use fln_mcp::McpInconclusive;
    match error {
        HoundError::Inconclusive(stop) => McpError::Inconclusive(match stop {
            HoundInconclusive::Cancelled => McpInconclusive::Cancelled,
            HoundInconclusive::ExprNodeLimit => McpInconclusive::ExprNodeLimit,
            HoundInconclusive::StepLimit => McpInconclusive::StepLimit,
            // Envoy has no declaration-count stop; this is the search exceeding its budget.
            HoundInconclusive::DeclarationLimit => McpInconclusive::BudgetExceeded,
        }),
        HoundError::InvalidPattern(_) | HoundError::UnverifiedMinimizationInput(_) => {
            McpError::PreconditionFailed(error.to_string())
        }
    }
}

/// A Ledger resource, contention, or cancellation stop is inconclusive (FL-INV-07) and answers
/// `-32003`; only corrupt/missing/stale ledger inputs are client errors (`-32602`).
fn ledger_err_to_mcp(error: fln_ledger::LedgerError) -> McpError {
    use fln_ledger::{LedgerError, LedgerInconclusive};
    use fln_mcp::McpInconclusive;
    match error {
        LedgerError::Inconclusive(stop) => McpError::Inconclusive(match stop {
            LedgerInconclusive::Cancelled => McpInconclusive::Cancelled,
            LedgerInconclusive::ByteLimit => McpInconclusive::ByteLimit,
            LedgerInconclusive::StepLimit => McpInconclusive::StepLimit,
            LedgerInconclusive::NodeLimit
            | LedgerInconclusive::EdgeLimit
            | LedgerInconclusive::Contended => McpInconclusive::BudgetExceeded,
        }),
        other => McpError::PreconditionFailed(other.to_string()),
    }
}

/// A Palimpsest resource or cancellation stop is inconclusive (FL-INV-07) and answers `-32003`;
/// corrupt/unsupported trace inputs are client errors (`-32602`).
fn trace_err_to_mcp(error: fln_trace::TraceError) -> McpError {
    use fln_mcp::McpInconclusive;
    use fln_trace::{TraceError, TraceInconclusive};
    match error {
        TraceError::Inconclusive(stop) => McpError::Inconclusive(match stop {
            TraceInconclusive::Cancelled => McpInconclusive::Cancelled,
            TraceInconclusive::ByteLimit => McpInconclusive::ByteLimit,
            TraceInconclusive::StepLimit => McpInconclusive::StepLimit,
            TraceInconclusive::EventLimit
            | TraceInconclusive::NodeLimit
            | TraceInconclusive::EdgeLimit => McpInconclusive::BudgetExceeded,
        }),
        other => McpError::PreconditionFailed(other.to_string()),
    }
}

/// A bounded-read resource limit (`TooLarge`, `Allocation`, `Resource`) is inconclusive (`-32003`)
/// under FL-INV-07; only a missing/unreadable input path is a client error (`-32602`).
fn read_err_to_mcp(error: crate::BoundedReadFailure) -> McpError {
    use crate::BoundedReadFailure;
    use fln_mcp::McpInconclusive;
    match error {
        BoundedReadFailure::TooLarge { .. } => McpError::Inconclusive(McpInconclusive::ByteLimit),
        BoundedReadFailure::Allocation { .. } | BoundedReadFailure::Resource { .. } => {
            McpError::Inconclusive(McpInconclusive::BudgetExceeded)
        }
        BoundedReadFailure::Input { .. } => McpError::PreconditionFailed(error.to_string()),
    }
}

fn mcp_err_to_rpc(err: McpError) -> (i64, String) {
    match err {
        McpError::WriteToolsDisabled | McpError::Unauthorized(_) => (-32001, err.to_string()),
        McpError::UnknownSnapshot(_) | McpError::PreconditionFailed(_) => (-32602, err.to_string()),
        McpError::Inconclusive(_) => (-32003, err.to_string()),
        other => (-32603, other.to_string()),
    }
}

fn format_robot_result(res: &fln_mcp::RobotToolResult<String>) -> String {
    let grade = match res.response.grade {
        DataGrade::Verified => "verified",
        DataGrade::Provisional => "provisional",
    };
    let receipt = res
        .provenance
        .receipt_digest
        .as_ref()
        .map_or_else(|| "null".to_owned(), |d| json_string(&hex32(d)));
    format!(
        "{{\"grade\":{},\"provenance\":{{\"schemaVersion\":{},\"epoch\":{},\"profileId\":{},\"requestId\":{},\"tokenId\":{},\"envRoot\":{},\"receiptDigest\":{receipt},\"replayedFromIdempotency\":{}}},\"data\":{}}}",
        json_string(grade),
        res.provenance.schema_version,
        res.provenance.epoch,
        json_string(&res.provenance.profile_id),
        res.provenance.request_id,
        json_string(&res.provenance.token_id),
        json_string(&hex32(&res.provenance.env_root)),
        res.provenance.replayed_from_idempotency,
        res.payload,
    )
}

fn hex32(bytes: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

fn fork_args_digest(
    parent_id: u64,
    tag: Option<&str>,
    export_digest: bool,
    export_only: bool,
) -> [u8; 32] {
    let mut hasher = fln_hash::domain::DomainHasher::new(fln_hash::domain::Domain::LogicalRoot);
    hasher.update(b"fln.mcp.fork-args/1\0");
    hasher.update(&parent_id.to_le_bytes());
    match tag {
        Some(t) => {
            hasher.update(&[1]);
            hasher.update(&(t.len() as u64).to_le_bytes());
            hasher.update(t.as_bytes());
        }
        None => {
            hasher.update(&[0]);
        }
    }
    hasher.update(&[u8::from(export_digest), u8::from(export_only)]);
    hasher.finalize().0
}

fn format_snapshot_work(work: &SnapshotWork) -> String {
    format!(
        "{{\"nodesVisited\":{},\"goalsCopied\":{},\"hypothesesCopied\":{},\"mvarsCopied\":{},\"nodesAllocated\":{},\"compactions\":{},\"encodedBytes\":{},\"hashCalls\":{},\"indexOps\":{}}}",
        work.nodes_visited,
        work.goals_copied,
        work.hypotheses_copied,
        work.mvars_copied,
        work.nodes_allocated,
        work.compactions,
        work.encoded_bytes,
        work.hash_calls,
        work.index_ops,
    )
}

// ---------------------------------------------------------------------------
// fastmcp tool adapter
// ---------------------------------------------------------------------------

/// One Envoy tool's catalog entry. The input schema is admitted by fastmcp's router before the
/// tool runs, so a call missing a required argument is refused without reaching the session.
#[derive(Clone, Copy)]
struct ToolSpec {
    name: &'static str,
    description: &'static str,
    input_schema: fn() -> Value,
}

/// The Envoy tools, in the order `tools/list` reports them.
const ENVOY_TOOLS: &[ToolSpec] = &[
    ToolSpec {
        name: "fln_check_source",
        description: "Elaborate and kernel-check inline Lean source; indexes admitted declarations into Bloodhound and returns DataGrade::Verified with logical root on acceptance.",
        input_schema: || {
            json!({
                "type": "object",
                "properties": {
                    "source": {"type": "string", "description": "Lean source text to elaborate and kernel-check."},
                    "idempotency_key": {"type": "string", "description": "A repeated key must carry the same request: reusing one with different arguments is refused."}
                },
                "required": ["source"]
            })
        },
    },
    ToolSpec {
        name: "fln_goal_state",
        description: "Inspect proof goals at a byte offset in inline Lean source and store a ProofStateSnapshot in Envoy SnapshotStore.",
        input_schema: || {
            json!({
                "type": "object",
                "properties": {
                    "source": {"type": "string", "description": "Lean source text."},
                    "offset": {"type": "integer", "description": "UTF-8 byte offset; defaults to the end of the trimmed source. A mid-character offset moves back to a character boundary."}
                },
                "required": ["source"]
            })
        },
    },
    ToolSpec {
        name: "fln_fork_snapshot",
        description: "O(1) structurally shared fork of a stored ProofStateSnapshot in Envoy SnapshotStore; optionally performs explicit measured FLNSNP01 export.",
        input_schema: || {
            json!({
                "type": "object",
                "properties": {
                    "snapshot_id": {"type": "integer", "description": "The snapshot to fork (or export when export_only is true)."},
                    "tag": {"type": "string", "description": "Optional tag for the fork's first goal."},
                    "export_digest": {"type": "boolean", "description": "Optional (default false): materialize canonical FLNSNP01 bytes and return contentSha256 as measured export work."},
                    "export_only": {"type": "boolean", "description": "Optional (default false): export the existing snapshot_id without creating a new fork."},
                    "idempotency_key": {"type": "string", "description": "Optional idempotency key: identical retries replay without allocating a new snapshot."}
                },
                "required": ["snapshot_id"]
            })
        },
    },
    ToolSpec {
        name: "fln_search_lemmas",
        description: "Search indexed declarations via Bloodhound lexical or Loogle-style type-shape pattern retrieval.",
        input_schema: || {
            json!({
                "type": "object",
                "properties": {
                    "query": {"type": "string", "description": "Text, or a type-shape pattern when mode is `pattern`."},
                    "mode": {"type": "string", "enum": ["text", "pattern"], "description": "`text` (default) or `pattern`."},
                    "limit": {"type": "integer", "description": "Maximum candidates, clamped to 1..=100; default 10."}
                },
                "required": ["query"]
            })
        },
    },
    ToolSpec {
        name: "fln_ledger_stats",
        description: "Query FL-INV-05 DiskCasStore cache statistics and quarantine counts of an existing ledger. A directory holding no ledger is refused, never created.",
        input_schema: || {
            json!({
                "type": "object",
                "properties": {
                    "dir": {"type": "string", "description": "Ledger directory; defaults to --cache-dir, then .fln-cache. It must already hold a committed ledger."}
                }
            })
        },
    },
    ToolSpec {
        name: "fln_replay_trace",
        description: "Verify and replay a Palimpsest FLNRPLY1 bundle or FLNTRCE1 trace stream into CausalProofGraph.",
        input_schema: || {
            json!({
                "type": "object",
                "properties": {
                    "path": {"type": "string", "description": "Path of the replay bundle or trace stream."}
                },
                "required": ["path"]
            })
        },
    },
    ToolSpec {
        name: "fln_write_file",
        description: "Explicit workspace-scoped atomic write-to-file tool, off by default (plan §16.3): requires --allow-write-tools, attenuated macaroon, exact `expected_sha256` document precondition, and `idempotency_key`.",
        input_schema: || {
            json!({
                "type": "object",
                "properties": {
                    "path": {"type": "string", "description": "Workspace-relative path to write."},
                    "content": {"type": "string", "description": "Full replacement file content."},
                    "expected_sha256": {"type": "string", "description": "Exact pre-write SHA-256 hex digest (or `EMPTY` for a new file)."},
                    "idempotency_key": {"type": "string", "description": "Required for every mutating call."}
                },
                "required": ["path", "idempotency_key"]
            })
        },
    },
    ToolSpec {
        name: "fln_apply_tactic",
        description: "Apply a tactic against an O(1)-forked ProofStateSnapshot branch under explicit wall/escrow budgets while preserving parent and sibling snapshots untouched; returns Verified SHA-256 receipt when solved.",
        input_schema: || {
            json!({
                "type": "object",
                "properties": {
                    "snapshot_id": {"type": "integer", "description": "Parent ProofStateSnapshot ID."},
                    "tactic": {"type": "string", "description": "Lean tactic command to execute on the forked branch."},
                    "budget_ms": {"type": "integer", "description": "Optional wall-clock budget in milliseconds."},
                    "idempotency_key": {"type": "string", "description": "Optional idempotency key."}
                },
                "required": ["snapshot_id", "tactic"]
            })
        },
    },
    ToolSpec {
        name: "fln_eval",
        description: "Capability-scoped, budgeted Golem VM evaluation of pure Lean definitions/expressions (zero filesystem/network access).",
        input_schema: || {
            json!({
                "type": "object",
                "properties": {
                    "source": {"type": "string", "description": "Lean definitions/program text."},
                    "expression": {"type": "string", "description": "Optional Nat expression to evaluate on Golem."}
                }
            })
        },
    },
    ToolSpec {
        name: "fln_get_certificate",
        description: "Elaborate and verify a Lean source or snapshot through Crucible K1 and independent fln-checker, returning a canonical SHA-256 kernel verification certificate and axiom closure.",
        input_schema: || {
            json!({
                "type": "object",
                "properties": {
                    "source": {"type": "string", "description": "Lean source text to certify."},
                    "snapshot_id": {"type": "integer", "description": "Optional snapshot ID whose source context should be certified."}
                }
            })
        },
    },
    ToolSpec {
        name: "fln_orchestrate_mission",
        description: "Transactional multi-agent orchestration (fln_mcp::orchestration::MissionCoordinator): enforces pairwise disjoint impact regions, forks O(1) branches per agent, kernel-checks proposals, blocks semantic collisions, and commits atomically or rolls back to rollback_root.",
        input_schema: || {
            json!({
                "type": "object",
                "properties": {
                    "mission_id": {"type": "string", "description": "Unique mission identifier."},
                    "base_snapshot_id": {"type": "integer", "description": "Base ProofStateSnapshot ID."},
                    "agents": {"type": "array", "description": "Array of agent region & proposal objects."}
                },
                "required": ["mission_id", "base_snapshot_id", "agents"]
            })
        },
    },
];

/// JSON-RPC 2.0 request handler for loopback `--listen` HTTP transport sharing
/// the exact same [`McpSession`] and [`ENVOY_TOOLS`] catalog as stdio pipes.
fn handle_http_jsonrpc(session: &Arc<Mutex<McpSession>>, req: Value) -> Value {
    let id = req.get("id").cloned().unwrap_or(Value::Null);
    let method = req.get("method").and_then(Value::as_str).unwrap_or("");
    let params = req.get("params").cloned().unwrap_or(Value::Null);

    match method {
        "initialize" => json!({
            "jsonrpc": "2.0",
            "id": id,
            "result": {
                "protocolVersion": "2024-11-05",
                "capabilities": { "tools": {} },
                "serverInfo": { "name": "fln-envoy", "version": env!("CARGO_PKG_VERSION") }
            }
        }),
        "ping" => json!({"jsonrpc": "2.0", "id": id, "result": {}}),
        "tools/list" => {
            let tools: Vec<Value> = ENVOY_TOOLS
                .iter()
                .map(|t| {
                    json!({
                        "name": t.name,
                        "description": t.description,
                        "inputSchema": (t.input_schema)()
                    })
                })
                .collect();
            json!({"jsonrpc": "2.0", "id": id, "result": {"tools": tools}})
        }
        "tools/call" => {
            let tool_name = params.get("name").and_then(Value::as_str).unwrap_or("");
            let no_args = Map::new();
            let args = params
                .get("arguments")
                .and_then(Value::as_object)
                .unwrap_or(&no_args);
            let Ok(mut guard) = session.lock() else {
                return json!({
                    "jsonrpc": "2.0",
                    "id": id,
                    "error": {"code": -32603, "message": "Envoy session poisoned"}
                });
            };
            match guard.handle_tool_call(tool_name, args, &|| true) {
                Ok(text) => json!({
                    "jsonrpc": "2.0",
                    "id": id,
                    "result": {
                        "content": [{"type": "text", "text": text}],
                        "isError": false
                    }
                }),
                Err((code, msg)) => json!({
                    "jsonrpc": "2.0",
                    "id": id,
                    "result": {
                        "content": [{"type": "text", "text": json!({"error":{"code":code,"message":msg}}).to_string()}],
                        "isError": true
                    }
                }),
            }
        }
        other => json!({
            "jsonrpc": "2.0",
            "id": id,
            "error": {"code": -32601, "message": format!("method not found: `{other}`")}
        }),
    }
}

/// An Envoy tool bound to the shared session. Registered through [`BlockingTool`], so both hooks
/// below run on the blocking pool, never on the protocol driver.
struct EnvoyTool {
    spec: ToolSpec,
    session: Arc<Mutex<McpSession>>,
}

impl EnvoyTool {
    /// Run this tool against the shared session. The outer error is a protocol failure
    /// (cancellation, a poisoned session); the inner one is a typed Envoy failure, which MCP
    /// reports as a tool error result rather than a JSON-RPC error.
    ///
    /// A call cancelled while it waits for the blocking pool never gets here: [`BlockingTool`]
    /// checks the request's cancellation on the pool thread before it invokes the tool. A cancel
    /// that lands during the work is honoured at the session's [`commit_gate`].
    fn run(&self, ctx: &McpContext, arguments: &Value) -> McpResult<Result<String, (i64, String)>> {
        let no_arguments = Map::new();
        let args = match arguments {
            Value::Object(map) => map,
            Value::Null => &no_arguments,
            _ => return Ok(Err((-32602, "tool arguments must be an object".to_owned()))),
        };
        let mut session = self.session.lock().map_err(|_| {
            // A tool panicked while holding the session, so its state is unknown. Every later
            // call fails closed (FL-INV-07) instead of serving from that state.
            eprintln!(
                "fln serve-mcp: the Envoy session is poisoned by an earlier tool panic; \
                 refusing `{}`",
                self.spec.name
            );
            ProtocolError::internal_error(
                "the Envoy session is unavailable after an internal fault",
            )
        })?;
        Ok(session.handle_tool_call(self.spec.name, args, &|| ctx.checkpoint().is_ok()))
    }
}

impl ToolHandler for EnvoyTool {
    fn definition(&self) -> Tool {
        Tool {
            name: self.spec.name.to_owned(),
            description: Some(self.spec.description.to_owned()),
            input_schema: (self.spec.input_schema)(),
            output_schema: None,
            icon: None,
            version: None,
            tags: Vec::new(),
            annotations: None,
        }
    }

    /// MCP 2024-11-05. The robot result is the text content. An Envoy failure becomes a tool
    /// error result (`isError: true`) whose text is [`envoy_error_json`].
    fn call(&self, ctx: &McpContext, arguments: Value) -> McpResult<Vec<Content>> {
        match self.run(ctx, &arguments)? {
            Ok(robot) => Ok(vec![Content::Text { text: robot }]),
            Err((code, message)) => Err(ProtocolError::new(
                McpErrorCode::ToolExecutionError,
                envoy_error_json(code, &message),
            )),
        }
    }

    /// The current MCP revision. The same text, with the same JSON as `structuredContent`.
    fn call_final(
        &self,
        ctx: &McpContext,
        arguments: Value,
    ) -> McpResult<CompleteResult<FinalCallToolResult>> {
        let (text, is_error) = match self.run(ctx, &arguments)? {
            Ok(robot) => (robot, false),
            Err((code, message)) => (envoy_error_json(code, &message), true),
        };
        let structured: Value = serde_json::from_str(&text).map_err(|error| {
            ProtocolError::internal_error(format!("an Envoy result is not JSON: {error}"))
        })?;
        let payload: FinalCallToolResult = serde_json::from_value(json!({
            "content": [{"type": "text", "text": text}],
            "structuredContent": structured,
            "isError": is_error,
        }))
        .map_err(|error| {
            ProtocolError::internal_error(format!("an Envoy result did not encode: {error}"))
        })?;
        Ok(CompleteResult::new(payload, ResultMeta::empty()))
    }
}

/// Adapter bridging MCP's `still_wanted` cancellation predicate into
/// `fln::CancellationProbe` so module checking halts mid-flight when cancelled.
struct McpCancellationProbe<'a> {
    still_wanted: &'a dyn Fn() -> bool,
}

impl fln::CancellationProbe for McpCancellationProbe<'_> {
    fn is_cancelled(&self) -> bool {
        !(self.still_wanted)()
    }
}

/// The one commit point of a tool that writes session state, asked after its uninterruptible
/// work and before its first write. A result over budget (the dispatcher's own predicate,
/// [`ToolBudget::admits`]) or a call the client cancelled is refused with the typed inconclusive
/// the client sees, and leaves the session as it found it (FL-INV-07). A cancel landing after
/// this point finds the work committed: MCP cancellation is advisory, the call completed, and
/// fastmcp drops its response.
fn commit_gate(
    budget: ToolBudget,
    used: ResourceFacts,
    still_wanted: &dyn Fn() -> bool,
) -> Result<(), McpError> {
    if !budget.admits(used) {
        return Err(fln_mcp::McpInconclusive::BudgetExceeded.into());
    }
    if !still_wanted() {
        return Err(fln_mcp::McpInconclusive::Cancelled.into());
    }
    Ok(())
}

/// The text of an Envoy tool error: the typed Envoy code (`-32001` capability denial, `-32602`
/// invalid argument or unknown snapshot, `-32003` inconclusive, `-32603` internal) and message.
fn envoy_error_json(code: i64, message: &str) -> String {
    format!(
        "{{\"error\":{{\"code\":{code},\"message\":{}}}}}",
        json_string(message)
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_catalog_names_each_envoy_tool_once_with_an_object_schema() {
        let names: Vec<&str> = ENVOY_TOOLS.iter().map(|spec| spec.name).collect();
        assert_eq!(
            names,
            [
                "fln_check_source",
                "fln_goal_state",
                "fln_fork_snapshot",
                "fln_search_lemmas",
                "fln_ledger_stats",
                "fln_replay_trace",
                "fln_write_file",
                "fln_apply_tactic",
                "fln_eval",
                "fln_get_certificate",
                "fln_orchestrate_mission",
            ]
        );
        for spec in ENVOY_TOOLS {
            let schema = (spec.input_schema)();
            assert_eq!(schema["type"], "object", "{}", spec.name);
            let properties = schema["properties"]
                .as_object()
                .unwrap_or_else(|| panic!("{} declares no properties", spec.name));
            for required in schema["required"].as_array().into_iter().flatten() {
                let required = required.as_str().expect("required names are strings");
                assert!(
                    properties.contains_key(required),
                    "{} requires `{required}` without declaring it",
                    spec.name
                );
            }
        }
    }

    #[test]
    fn every_tool_dispatches_to_a_session_arm() {
        let mut session = McpSession::new(McpServerConfig::default());
        for spec in ENVOY_TOOLS {
            let mut args = Map::new();
            if spec.name == "fln_ledger_stats" {
                // A directory that cannot exist, so the arm runs and fails without creating one.
                args.insert("dir".to_owned(), json!("/dev/null/fln-serve-mcp-test"));
            }
            if let Err((_, message)) = session.handle_tool_call(spec.name, &args, &|| true) {
                assert!(
                    !message.starts_with("unknown MCP tool"),
                    "`{}` is in the catalog but the session has no arm for it",
                    spec.name
                );
            }
        }
        let unknown = session.handle_tool_call("fln_not_a_tool", &Map::new(), &|| true);
        assert!(
            matches!(&unknown, Err((-32602, message)) if message.starts_with("unknown MCP tool")),
            "{unknown:?}"
        );
    }

    #[test]
    fn an_envoy_error_is_a_typed_json_object() {
        let text = envoy_error_json(-32001, "write-to-file tools are disabled \"here\"");
        let value: Value = serde_json::from_str(&text).expect("envoy error text is JSON");
        assert_eq!(value["error"]["code"], -32001);
        assert_eq!(
            value["error"]["message"],
            "write-to-file tools are disabled \"here\""
        );
    }

    fn indexed_names(session: &mut McpSession, query: &str) -> Vec<String> {
        let mut args = Map::new();
        args.insert("query".to_owned(), json!(query));
        let robot = session
            .handle_tool_call("fln_search_lemmas", &args, &|| true)
            .expect("search runs");
        let robot: Value = serde_json::from_str(&robot).expect("search result is JSON");
        robot["data"]["candidates"]
            .as_array()
            .expect("candidates")
            .iter()
            .filter_map(|c| c["name"].as_str().map(str::to_owned))
            .collect()
    }

    /// A check whose answer the client no longer wants commits nothing: no logical root, no
    /// searchable declaration. The same call, wanted, is the control that commits both.
    #[test]
    fn an_unwanted_check_leaves_the_session_untouched() {
        let mut session = McpSession::new(McpServerConfig::default());
        let mut args = Map::new();
        args.insert(
            "source".to_owned(),
            json!("prelude\ndef gateProbe (P : Prop) (h : P) : P := h\n"),
        );
        let refused = session.handle_tool_call("fln_check_source", &args, &|| false);
        assert_eq!(
            refused,
            Err((-32003, "envoy operation inconclusive: cancelled".to_owned()))
        );
        assert_eq!(session.current_env_root, [0u8; 32]);
        assert!(indexed_names(&mut session, "gateProbe").is_empty());

        let wanted = session.handle_tool_call("fln_check_source", &args, &|| true);
        assert!(wanted.is_ok(), "{wanted:?}");
        assert_ne!(session.current_env_root, [0u8; 32]);
        assert_eq!(indexed_names(&mut session, "gateProbe"), ["gateProbe"]);
    }

    /// A goal query whose answer the client no longer wants stores no snapshot and spends no id.
    #[test]
    fn an_unwanted_goal_query_stores_no_snapshot() {
        let mut session = McpSession::new(McpServerConfig::default());
        let mut args = Map::new();
        args.insert(
            "source".to_owned(),
            json!("prelude\ntheorem g (P : Prop) (h : P) : P := by exact h\n"),
        );
        let refused = session.handle_tool_call("fln_goal_state", &args, &|| false);
        assert_eq!(
            refused,
            Err((-32003, "envoy operation inconclusive: cancelled".to_owned()))
        );
        assert_eq!(session.snapshots.len(), 0);

        let wanted = session
            .handle_tool_call("fln_goal_state", &args, &|| true)
            .expect("goal query runs");
        let wanted: Value = serde_json::from_str(&wanted).expect("goal result is JSON");
        assert_eq!(wanted["data"]["snapshotId"], 1, "{wanted}");
        assert_eq!(session.snapshots.len(), 1);
    }

    /// A fork whose answer the client no longer wants stores no child snapshot.
    #[test]
    fn an_unwanted_fork_stores_no_snapshot() {
        let mut session = McpSession::new(McpServerConfig::default());
        let mut goal = Map::new();
        goal.insert(
            "source".to_owned(),
            json!("prelude\ntheorem g (P : Prop) (h : P) : P := by exact h\n"),
        );
        session
            .handle_tool_call("fln_goal_state", &goal, &|| true)
            .expect("goal query runs");
        assert_eq!(session.snapshots.len(), 1);

        let mut fork = Map::new();
        fork.insert("snapshot_id".to_owned(), json!(1));
        let refused = session.handle_tool_call("fln_fork_snapshot", &fork, &|| false);
        assert_eq!(
            refused,
            Err((-32003, "envoy operation inconclusive: cancelled".to_owned()))
        );
        assert_eq!(session.snapshots.len(), 1);

        let wanted = session
            .handle_tool_call("fln_fork_snapshot", &fork, &|| true)
            .expect("fork runs");
        let wanted: Value = serde_json::from_str(&wanted).expect("fork result is JSON");
        assert_eq!(wanted["data"]["snapshotId"], 2, "{wanted}");
        assert_eq!(session.snapshots.len(), 2);
    }

    /// Search stops when the client cancels and says so with the typed inconclusive, not as an
    /// invalid-argument error. The wanted search over the same index is the control.
    #[test]
    fn a_cancelled_search_is_the_typed_inconclusive() {
        let mut session = McpSession::new(McpServerConfig::default());
        let mut check = Map::new();
        check.insert(
            "source".to_owned(),
            json!("prelude\ndef searchProbe (P : Prop) (h : P) : P := h\n"),
        );
        session
            .handle_tool_call("fln_check_source", &check, &|| true)
            .expect("check runs");

        let mut query = Map::new();
        query.insert("query".to_owned(), json!("searchProbe"));
        assert_eq!(
            session.handle_tool_call("fln_search_lemmas", &query, &|| false),
            Err((-32003, "envoy operation inconclusive: cancelled".to_owned()))
        );
        assert_eq!(indexed_names(&mut session, "searchProbe"), ["searchProbe"]);
    }

    /// Every Bloodhound resource stop answers -32003 like the cancel, and only a malformed pattern
    /// or input is -32602. The empty pattern reaches the client-error arm through a real search.
    #[test]
    fn bloodhound_stops_are_inconclusive_and_only_bad_input_is_the_clients_error() {
        for stop in [
            HoundInconclusive::Cancelled,
            HoundInconclusive::DeclarationLimit,
            HoundInconclusive::ExprNodeLimit,
            HoundInconclusive::StepLimit,
        ] {
            let (code, message) = mcp_err_to_rpc(hound_err_to_mcp(HoundError::Inconclusive(stop)));
            assert_eq!(code, -32003, "{stop:?}: {message}");
        }
        let (code, _) = mcp_err_to_rpc(hound_err_to_mcp(HoundError::InvalidPattern(
            "empty pattern".to_owned(),
        )));
        assert_eq!(code, -32602);

        let mut session = McpSession::new(McpServerConfig::default());
        let mut query = Map::new();
        query.insert("query".to_owned(), json!(""));
        query.insert("mode".to_owned(), json!("pattern"));
        let refused = session.handle_tool_call("fln_search_lemmas", &query, &|| true);
        assert!(
            matches!(&refused, Err((-32602, message)) if message.contains("empty pattern")),
            "{refused:?}"
        );
    }

    /// The stats query names the missing manifest instead of opening, and so creating, a store.
    /// The end-to-end test shows the same refusal leaving a real directory untouched.
    #[test]
    fn ledger_stats_refuses_a_directory_holding_no_ledger() {
        let mut session = McpSession::new(McpServerConfig::default());
        let mut args = Map::new();
        args.insert("dir".to_owned(), json!("/dev/null/fln-serve-mcp-test"));
        let refused = session.handle_tool_call("fln_ledger_stats", &args, &|| true);
        assert!(
            matches!(&refused, Err((-32602, message))
                if message.contains(MANIFEST_FILE_NAME) && message.contains("creates nothing")),
            "{refused:?}"
        );
    }

    /// A file that is no trace is the client's bad input (-32602), as a corrupt trace body is,
    /// not an internal fault. Cargo runs unit tests from the package root, so this source file is
    /// a small regular file that the replay reads in full and then refuses by its magic.
    #[test]
    fn replaying_a_file_that_is_no_trace_is_the_clients_error() {
        let mut session = McpSession::new(McpServerConfig::default());
        let mut args = Map::new();
        args.insert("path".to_owned(), json!("src/mcp_server.rs"));
        let refused = session.handle_tool_call("fln_replay_trace", &args, &|| true);
        assert!(
            matches!(&refused, Err((-32602, message)) if message.contains("does not start with")),
            "{refused:?}"
        );
    }

    #[test]
    fn the_commit_gate_refuses_over_budget_and_unwanted_results() {
        let budget = ToolBudget::default();
        let within = ResourceFacts {
            wall_ms: budget.wall_ms,
            memory_bytes: budget.memory_bytes,
            heartbeats: budget.heartbeats,
        };
        assert!(commit_gate(budget, within, &|| true).is_ok());
        for over in [
            ResourceFacts {
                wall_ms: budget.wall_ms + 1,
                ..within
            },
            ResourceFacts {
                memory_bytes: budget.memory_bytes + 1,
                ..within
            },
            ResourceFacts {
                heartbeats: budget.heartbeats + 1,
                ..within
            },
        ] {
            assert_eq!(
                commit_gate(budget, over, &|| true).map_err(mcp_err_to_rpc),
                Err((
                    -32003,
                    "envoy operation inconclusive: tool budget exceeded".to_owned()
                )),
                "{over:?}"
            );
        }
        assert_eq!(
            commit_gate(budget, within, &|| false).map_err(mcp_err_to_rpc),
            Err((-32003, "envoy operation inconclusive: cancelled".to_owned()))
        );
    }

    #[test]
    fn the_server_registers_every_tool() {
        envoy_server(McpServerConfig::default()).expect("every Envoy tool registers");
    }

    #[test]
    fn parse_rejects_zero_max_bytes() {
        let err = parse(vec![OsString::from("--max-bytes"), OsString::from("0")])
            .expect_err("zero --max-bytes must be refused");
        assert!(err.0.contains("positive"), "{err:?}");
    }

    #[test]
    fn invalid_optional_arguments_are_refused_rather_than_silently_defaulted() {
        let mut session = McpSession::new(McpServerConfig::default());

        let mut bad_offset = Map::new();
        bad_offset.insert("source".to_owned(), json!("def x : Nat := 1\n"));
        bad_offset.insert("offset".to_owned(), json!(-5));
        let err = session.handle_tool_call("fln_goal_state", &bad_offset, &|| true);
        assert!(
            matches!(&err, Err((-32602, msg)) if msg.contains("offset")),
            "{err:?}"
        );

        let mut bad_mode = Map::new();
        bad_mode.insert("query".to_owned(), json!("foo"));
        bad_mode.insert("mode".to_owned(), json!("patern"));
        let err = session.handle_tool_call("fln_search_lemmas", &bad_mode, &|| true);
        assert!(
            matches!(&err, Err((-32602, msg)) if msg.contains("mode")),
            "{err:?}"
        );

        let mut bad_limit = Map::new();
        bad_limit.insert("query".to_owned(), json!("foo"));
        bad_limit.insert("limit".to_owned(), json!(-1));
        let err = session.handle_tool_call("fln_search_lemmas", &bad_limit, &|| true);
        assert!(
            matches!(&err, Err((-32602, msg)) if msg.contains("limit")),
            "{err:?}"
        );

        let mut bad_dir = Map::new();
        bad_dir.insert("dir".to_owned(), json!(123));
        let err = session.handle_tool_call("fln_ledger_stats", &bad_dir, &|| true);
        assert!(
            matches!(&err, Err((-32602, msg)) if msg.contains("dir")),
            "{err:?}"
        );
    }

    #[test]
    fn ledger_trace_and_read_resource_stops_map_to_inconclusive_code() {
        use crate::BoundedReadFailure;
        use fln_ledger::{LedgerError, LedgerInconclusive};
        use fln_trace::{TraceError, TraceInconclusive};

        for stop in [
            LedgerInconclusive::Cancelled,
            LedgerInconclusive::ByteLimit,
            LedgerInconclusive::NodeLimit,
            LedgerInconclusive::EdgeLimit,
            LedgerInconclusive::StepLimit,
            LedgerInconclusive::Contended,
        ] {
            let (code, msg) = mcp_err_to_rpc(ledger_err_to_mcp(LedgerError::Inconclusive(stop)));
            assert_eq!(code, -32003, "{stop:?}: {msg}");
        }
        let (code, _) = mcp_err_to_rpc(ledger_err_to_mcp(LedgerError::Encoding("corrupt")));
        assert_eq!(code, -32602);

        for stop in [
            TraceInconclusive::Cancelled,
            TraceInconclusive::ByteLimit,
            TraceInconclusive::EventLimit,
            TraceInconclusive::NodeLimit,
            TraceInconclusive::EdgeLimit,
            TraceInconclusive::StepLimit,
        ] {
            let (code, msg) = mcp_err_to_rpc(trace_err_to_mcp(TraceError::Inconclusive(stop)));
            assert_eq!(code, -32003, "{stop:?}: {msg}");
        }
        let (code, _) = mcp_err_to_rpc(trace_err_to_mcp(TraceError::Encoding("corrupt")));
        assert_eq!(code, -32602);

        let (code, _) = mcp_err_to_rpc(read_err_to_mcp(BoundedReadFailure::TooLarge {
            subject: "trace",
            observed: 64,
            limit: 32,
        }));
        assert_eq!(code, -32003);
        let (code, _) = mcp_err_to_rpc(read_err_to_mcp(BoundedReadFailure::Input {
            subject: "trace",
            detail: "not found".to_owned(),
        }));
        assert_eq!(code, -32602);

        // End-to-end check: a file exceeding `config.max_bytes` answers -32003, not -32602.
        let mut session = McpSession::new(McpServerConfig {
            max_bytes: 8,
            ..McpServerConfig::default()
        });
        let mut args = Map::new();
        args.insert("path".to_owned(), json!("src/mcp_server.rs"));
        let refused = session.handle_tool_call("fln_replay_trace", &args, &|| true);
        assert!(
            matches!(&refused, Err((-32003, msg)) if msg.contains("byte limit")),
            "{refused:?}"
        );
    }

    /// `fln_check_source` on a real `prelude` module populates `provenance.envRoot` with the
    /// admitted root (matching `data.resultLogicalRoot` and `provenance.receiptDigest`, never
    /// zero), and a subsequent invalid, cancelled, over-budget, or capability-limited check leaves
    /// the last verified index, snapshot, and session root untouched.
    #[test]
    fn check_source_updates_provenance_env_root_and_failed_controls_preserve_verified_state() {
        let base_src = concat!(
            "prelude\n",
            "def Proofs.identity (A : Type) (a : A) : A := a\n",
            "theorem Proofs.keep (P : Prop) (h : P) : P := h\n",
        );
        let mut session = McpSession::new(McpServerConfig {
            max_bytes: 256,
            ..McpServerConfig::default()
        });

        // 1. Accepted check populates provenance.envRoot == data.resultLogicalRoot == receiptDigest.
        let mut ok_args = Map::new();
        ok_args.insert("source".to_owned(), json!(base_src));
        let ok_raw = session
            .handle_tool_call("fln_check_source", &ok_args, &|| true)
            .expect("accept prelude fixture");
        let ok: Value = serde_json::from_str(&ok_raw).expect("valid json");
        let expected_root = ok["data"]["resultLogicalRoot"]
            .as_str()
            .expect("resultLogicalRoot")
            .to_owned();
        assert_eq!(ok["grade"], "verified", "{ok}");
        assert_eq!(ok["data"]["accepted"], true, "{ok}");
        assert_eq!(ok["data"]["module"], "__mcp", "{ok}");
        assert_eq!(ok["data"]["seed"], "empty", "{ok}");
        assert_eq!(ok["data"]["importPosture"], "reuse-verified", "{ok}");
        assert_eq!(ok["data"]["prelude"], true, "{ok}");
        assert_eq!(ok["data"]["declarationsIndexed"], 2, "{ok}");
        assert_ne!(expected_root, "0".repeat(64), "{ok}");
        assert_eq!(ok["provenance"]["envRoot"], expected_root, "{ok}");
        assert_eq!(ok["provenance"]["receiptDigest"], expected_root, "{ok}");
        let verified_root_bytes = session.current_env_root;
        assert_eq!(hex32(&verified_root_bytes), expected_root);

        // Store a verified-root snapshot so we can prove failed checks leave snapshots untouched.
        let mut goal_args = Map::new();
        goal_args.insert(
            "source".to_owned(),
            json!("prelude\ntheorem g (P : Prop) (h : P) : P := by exact h\n"),
        );
        let goal_raw = session
            .handle_tool_call("fln_goal_state", &goal_args, &|| true)
            .expect("goal state");
        let goal: Value = serde_json::from_str(&goal_raw).expect("goal json");
        assert_eq!(goal["data"]["snapshotId"], 1);
        assert_eq!(goal["provenance"]["envRoot"], expected_root);
        let snap_count_before = session.snapshots.len();
        let snap_hash_before = session
            .snapshots
            .export_snapshot(1, McpLimits::default())
            .expect("export snapshot 1")
            .content_hash;

        // 2. Invalid proof: provisional, accepted=false, provenance.envRoot stays verified_root.
        let mut invalid_args = Map::new();
        invalid_args.insert(
            "source".to_owned(),
            json!("prelude\ntheorem bad (P : Prop) (Q : Prop) (h : P) : Q := h\n"),
        );
        let invalid_raw = session
            .handle_tool_call("fln_check_source", &invalid_args, &|| true)
            .expect("invalid proof returns provisional robot result");
        let invalid: Value = serde_json::from_str(&invalid_raw).expect("invalid json");
        assert_eq!(invalid["grade"], "provisional", "{invalid}");
        assert_eq!(invalid["data"]["accepted"], false, "{invalid}");
        assert_eq!(invalid["provenance"]["envRoot"], expected_root, "{invalid}");
        assert!(
            invalid["provenance"]["receiptDigest"].is_null(),
            "{invalid}"
        );
        assert_eq!(session.current_env_root, verified_root_bytes);

        // 3. Cancelled check: -32003, leaves index/snapshot/root untouched.
        let mut cancelled_args = Map::new();
        cancelled_args.insert(
            "source".to_owned(),
            json!("prelude\ndef cancelledDecl (P : Prop) (h : P) : P := h\n"),
        );
        assert_eq!(
            session.handle_tool_call("fln_check_source", &cancelled_args, &|| false),
            Err((-32003, "envoy operation inconclusive: cancelled".to_owned()))
        );
        assert_eq!(session.current_env_root, verified_root_bytes);

        // 4. Budget-limited check (> max_bytes): -32003, leaves index/snapshot/root untouched.
        let mut big_args = Map::new();
        big_args.insert(
            "source".to_owned(),
            json!(format!(
                "prelude\n-- {}\ndef overBudget (P : Prop) (h : P) : P := h\n",
                "x".repeat(300)
            )),
        );
        assert_eq!(
            session.handle_tool_call("fln_check_source", &big_args, &|| true),
            Err((
                -32003,
                "envoy operation inconclusive: tool budget exceeded".to_owned()
            ))
        );
        assert_eq!(session.current_env_root, verified_root_bytes);

        // 5. Capability-limited check: attenuate session token to allow ONLY `verified_root_bytes`,
        //    so advancing to a different valid module's root is refused (-32001) BEFORE mutating
        //    session state.
        let secret = MacaroonSecret::from_bytes(*b"fln-envoy-session-macaroon-key01");
        let restricted_scope = CapabilityScope {
            allowed_env_roots: Some(std::collections::BTreeSet::from([verified_root_bytes])),
            ..CapabilityScope::default()
        };
        session.session_token =
            CapabilityToken::mint(&secret, "restricted-session", restricted_scope);
        let mut cap_args = Map::new();
        cap_args.insert(
            "source".to_owned(),
            json!("prelude\ndef forbiddenNewRoot (P : Prop) (h : P) : P := h\n"),
        );
        let cap_refused = session.handle_tool_call("fln_check_source", &cap_args, &|| true);
        assert!(
            matches!(&cap_refused, Err((-32001, msg)) if msg.contains("capability scope")),
            "{cap_refused:?}"
        );

        // Final verification: index, snapshot, and session root are all intact.
        assert_eq!(session.current_env_root, verified_root_bytes);
        assert_eq!(session.snapshots.len(), snap_count_before);
        assert_eq!(
            session
                .snapshots
                .export_snapshot(1, McpLimits::default())
                .expect("export snapshot 1")
                .content_hash,
            snap_hash_before
        );
        assert_eq!(
            indexed_names(&mut session, "identity"),
            vec!["Proofs.identity"]
        );
        assert!(indexed_names(&mut session, "forbiddenNewRoot").is_empty());
        assert!(indexed_names(&mut session, "cancelledDecl").is_empty());
    }

    /// Live `fln_fork_snapshot` performs zero encoding/hashing by default, replays
    /// idempotently on exact retry, refuses mismatched idempotency keys, refuses
    /// unauthorized/expired capabilities without creating a child, and exposes
    /// explicit measured `FLNSNP01` export separately via `export_digest`/`export_only`.
    #[test]
    fn fork_snapshot_live_work_idempotency_capability_and_measured_export() {
        let mut session = McpSession::new(McpServerConfig::default());
        let mut goal = Map::new();
        goal.insert(
            "source".to_owned(),
            json!("prelude\ntheorem g (P : Prop) (h : P) : P := by exact h\n"),
        );
        session
            .handle_tool_call("fln_goal_state", &goal, &|| true)
            .expect("goal state");
        assert_eq!(session.snapshots.len(), 1);

        // 1. Default live fork: O(1) bounded work, zero FLNSNP01 encoding, contentSha256 is null.
        let mut fork_args = Map::new();
        fork_args.insert("snapshot_id".to_owned(), json!(1));
        fork_args.insert("tag".to_owned(), json!("branch-live"));
        fork_args.insert("idempotency_key".to_owned(), json!("fork-k1"));
        let first_raw = session
            .handle_tool_call("fln_fork_snapshot", &fork_args, &|| true)
            .expect("live fork");
        let first: Value = serde_json::from_str(&first_raw).expect("fork json");
        assert_eq!(first["data"]["snapshotId"], 2, "{first}");
        assert_eq!(first["data"]["exported"], false, "{first}");
        assert!(first["data"]["contentSha256"].is_null(), "{first}");
        assert_eq!(first["data"]["forkWork"]["encodedBytes"], 0, "{first}");
        assert_eq!(first["data"]["forkWork"]["hashCalls"], 0, "{first}");
        assert_eq!(first["data"]["forkWork"]["goalsCopied"], 0, "{first}");
        assert_eq!(first["provenance"]["replayedFromIdempotency"], false);
        assert_eq!(session.snapshots.len(), 2);

        // 2. Exact idempotent retry replays cached response without allocating snapshot 3.
        let replay_raw = session
            .handle_tool_call("fln_fork_snapshot", &fork_args, &|| true)
            .expect("idempotent replay");
        let replay: Value = serde_json::from_str(&replay_raw).expect("replay json");
        assert_eq!(replay["provenance"]["replayedFromIdempotency"], true);
        assert_eq!(replay["data"], first["data"]);
        assert_eq!(session.snapshots.len(), 2);

        // 3. Reusing the same idempotency_key with a different tag fails closed (-32602).
        let mut mismatch_args = fork_args.clone();
        mismatch_args.insert("tag".to_owned(), json!("branch-other"));
        let mismatch = session.handle_tool_call("fln_fork_snapshot", &mismatch_args, &|| true);
        assert!(
            matches!(&mismatch, Err((-32602, msg)) if msg.contains("idempotency")),
            "{mismatch:?}"
        );
        assert_eq!(session.snapshots.len(), 2);

        // 4. Explicit measured export of existing snapshot (`export_only: true`) creates no child.
        let mut exp_args = Map::new();
        exp_args.insert("snapshot_id".to_owned(), json!(2));
        exp_args.insert("export_only".to_owned(), json!(true));
        let exp_raw = session
            .handle_tool_call("fln_fork_snapshot", &exp_args, &|| true)
            .expect("export_only");
        let exp: Value = serde_json::from_str(&exp_raw).expect("exp json");
        assert_eq!(exp["data"]["snapshotId"], 2, "{exp}");
        assert_eq!(exp["data"]["exported"], true, "{exp}");
        assert_eq!(exp["data"]["lineage"], json!([1, 2]), "{exp}");
        assert!(exp["data"]["encodedBytes"].as_u64().unwrap() > 64, "{exp}");
        assert_eq!(exp["data"]["exportWork"]["hashCalls"], 2, "{exp}");
        assert_eq!(session.snapshots.len(), 2);

        // 5. Denied capability creates NO retrievable child.
        let secret = MacaroonSecret::from_bytes(*b"fln-envoy-session-macaroon-key01");
        let no_fork_scope = CapabilityScope {
            allowed_tools: std::collections::BTreeSet::from([McpTool::SearchLemmas]),
            ..CapabilityScope::default()
        };
        session.session_token = CapabilityToken::mint(&secret, "denied-fork", no_fork_scope);
        let mut denied_args = Map::new();
        denied_args.insert("snapshot_id".to_owned(), json!(1));
        let denied = session.handle_tool_call("fln_fork_snapshot", &denied_args, &|| true);
        assert!(matches!(&denied, Err((-32001, _))), "{denied:?}");
        assert_eq!(session.snapshots.len(), 2);
        assert!(session.snapshots.get(3).is_none());
    }
}
