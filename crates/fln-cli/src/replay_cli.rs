//! Real `fln replay` CLI backed by `fln_trace` (`FLNRPLY1` replay bundles,
//! `FLNTRCE1` trace streams, and Welding-Law `CausalProofGraph`, plan §15).

use crate::source_check::checked_module::{self, CheckedModuleOptions};
use crate::{
    MultiplexerOutput, SOURCE_RUN_KERNEL_STACK_BYTES, UsageError, default_import_jobs,
    parse_path_line_col, read_bounded,
};
use fastmcp_protocol::serde_json;
use fln::source_check::modules::reuse::ImportPosture;
use fln_core::name::Name;
use fln_core::trace_port::{
    BoundedRingTraceSink, TaintLevel, TraceCompleteness, TraceEventKind, TracePhaseTag,
    TraceRecord, TraceSink, TraceSinkHandle,
};
use fln_server::json_string;
use fln_syntax::source::{BytePos, SourceText};
use fln_syntax::token::{TokenKind, TokenTable, lex_token};
use fln_trace::journal::sha256;
use fln_trace::{
    CausalProofGraph, HINDSIGHT_BUNDLE_MAGIC, ImpactConeKind, REPLAY_BUNDLE_MAGIC,
    TRACE_WIRE_MAGIC, TraceError, TraceId, TraceLimits, decode_events, decode_hindsight_bundle,
    decode_replay_bundle, journal_digest, pack_ifc_repro_bundle, replay_hindsight_bundle,
};
use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};
use std::sync::Arc;

const REPLAY_SCHEMA: &str = "fln.replay/1";
const SOURCE_REPLAY_SCHEMA: &str = "fln.replay.source/1";
const PACK_REPRO_SCHEMA: &str = "fln.replay.pack-repro/1";
const HINDSIGHT_REPLAY_SCHEMA: &str = "fln.replay.hindsight/1";
const SERVER_SESSION_REPLAY_SCHEMA: &str = "fln.replay.server-session/1";
const DEFAULT_MAX_BYTES: usize = 32 * 1024 * 1024;

pub(crate) const REPLAY_USAGE: &str = concat!(
    "Usage:\n",
    "  fln replay [--json] [--hindsight] [--max-bytes BYTES] [--max-events N] [--blame NODE_ID] [--impact NODE_ID [--impact-kind interface|definitional|instance-search|syntax]] [--trust-cone DECL] PATH\n",
    "  fln replay [--json] [--steps] [--expect-source-sha256 HEX] FILE.lean[:LINE[:COL]]\n",
    "  fln replay [--json] --pack-repro OUT.flnrepro [--pseudonymize] FILE.lean[:LINE[:COL]]\n",
    "  fln replay [--json] --server-session PATH\n",
    "\n",
    "Verifies SHA-256 integrity of a Palimpsest replay bundle (FLNRPLY1), decodes a\n",
    "canonical trace stream (FLNTRCE1), deterministically replays a source position\n",
    "(FILE.lean:LINE[:COL]) with live tactic/kernel step scrubbing, packs an IFC-redacted\n",
    "SHA-256 repro bundle (--pack-repro), replays a recorded LSP server session\n",
    "(--server-session), or with --hindsight replays a FLNHIND1 ring.\n",
    "Use Lean quotes for a component containing a dot, e.g. --trust-cone 'Demo.«a.b»'.\n",
    "A numeric component is written as A.1, a string of digits as A.«1».\n",
);

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ReplayCommand {
    pub(crate) help: bool,
    pub(crate) hindsight: bool,
    pub(crate) server_session: bool,
    pub(crate) path: PathBuf,
    pub(crate) max_bytes: usize,
    pub(crate) max_events: usize,
    pub(crate) blame_node: Option<u64>,
    pub(crate) impact_node: Option<u64>,
    pub(crate) impact_kind: ImpactConeKind,
    pub(crate) trust_cone_decl: Option<Name>,
    pub(crate) steps: bool,
    pub(crate) pack_repro: Option<PathBuf>,
    pub(crate) pseudonymize: bool,
    pub(crate) expect_source_sha256: Option<String>,
    pub(crate) json: bool,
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

fn parse_u64_opt(v: &OsString, flag: &str) -> Result<u64, UsageError> {
    let text = v
        .to_str()
        .ok_or_else(|| UsageError(format!("{flag} must be valid UTF-8")))?;
    text.parse::<u64>()
        .map_err(|_| UsageError(format!("{flag} requires an unsigned integer, got `{text}`")))
}

fn parse_usize_opt(v: &OsString, flag: &str) -> Result<usize, UsageError> {
    let text = v
        .to_str()
        .ok_or_else(|| UsageError(format!("{flag} must be valid UTF-8")))?;
    text.parse::<usize>()
        .map_err(|_| UsageError(format!("{flag} requires an unsigned integer, got `{text}`")))
}

pub(crate) fn declaration_name(value: &OsStr, option: &str) -> Result<Name, UsageError> {
    let raw = value
        .to_str()
        .ok_or_else(|| UsageError(format!("{option} names must be valid UTF-8")))?;
    let invalid = || UsageError(format!("{option} requires a declaration name, got `{raw}`"));
    // The source lexer stops before numeric projections. Replay names also
    // contain numeric components, which must stay distinct from quoted digits.
    let text = SourceText::from_utf8(raw.as_bytes()).map_err(|_| invalid())?;
    let tokens = TokenTable::new();
    let mut at = 0;
    let mut name = Name::anonymous();
    loop {
        let rest = &raw[at..];
        if rest.starts_with('«') {
            let token = lex_token(&text, &tokens, BytePos(at)).map_err(|_| invalid())?;
            let TokenKind::Ident(part) = token.kind else {
                return Err(invalid());
            };
            name = name.append_core(&part);
            at = token.extent.end().0;
        } else {
            let part = rest.split_once('.').map_or(rest, |(part, _)| part);
            if part.is_empty() || part.contains(['«', '»']) {
                return Err(invalid());
            }
            name = if part.bytes().all(|b| b.is_ascii_digit()) {
                Name::num(name, part.parse().map_err(|_| invalid())?)
            } else {
                Name::str(name, part)
            };
            at += part.len();
        }
        match raw.as_bytes().get(at) {
            None => return Ok(name),
            Some(b'.') => at += 1,
            _ => return Err(invalid()),
        }
    }
}

fn display_name(name: &Name) -> String {
    fln_core::name::identifier::to_identifier_string(name, usize::MAX)
        .unwrap_or_else(|_| name.to_display_string())
}

fn parse_impact_kind(raw: &str) -> Result<ImpactConeKind, UsageError> {
    match raw {
        "interface" => Ok(ImpactConeKind::Interface),
        "definitional" => Ok(ImpactConeKind::Definitional),
        "instance-search" => Ok(ImpactConeKind::InstanceSearch),
        "syntax" => Ok(ImpactConeKind::Syntax),
        _ => Err(UsageError(format!(
            "unknown --impact-kind `{raw}`; expected interface, definitional, instance-search, or syntax"
        ))),
    }
}

pub(crate) fn parse(arguments: Vec<OsString>) -> Result<ReplayCommand, UsageError> {
    let mut iter = arguments.into_iter();
    let mut max_bytes = DEFAULT_MAX_BYTES;
    let mut max_events = TraceLimits::default().max_events;
    let mut blame_node = None;
    let mut impact_node = None;
    let mut impact_kind = None;
    let mut trust_cone_decl = None;
    let mut hindsight = false;
    let mut server_session = false;
    let mut steps = false;
    let mut pack_repro = None;
    let mut pseudonymize = false;
    let mut expect_source_sha256 = None;
    let mut json = false;
    let mut positional: Vec<PathBuf> = Vec::new();
    let mut options = true;

    while let Some(arg) = iter.next() {
        if options && arg == "--" {
            options = false;
            continue;
        }
        if options && (arg == "--help" || arg == "-h") {
            return Ok(ReplayCommand {
                help: true,
                hindsight,
                server_session,
                path: PathBuf::new(),
                max_bytes,
                max_events,
                blame_node,
                impact_node,
                impact_kind: impact_kind.unwrap_or(ImpactConeKind::Definitional),
                trust_cone_decl,
                steps,
                pack_repro,
                pseudonymize,
                expect_source_sha256,
                json,
            });
        }
        if options && arg == "--json" {
            json = true;
            continue;
        }
        if options && arg == "--hindsight" {
            hindsight = true;
            continue;
        }
        if options && arg == "--server-session" {
            server_session = true;
            continue;
        }
        if options
            && let Some(val) = arg
                .to_str()
                .and_then(|s| s.strip_prefix("--server-session="))
        {
            server_session = true;
            positional.push(PathBuf::from(val));
            continue;
        }
        if options && arg == "--steps" {
            steps = true;
            continue;
        }
        if options && arg == "--pseudonymize" {
            pseudonymize = true;
            continue;
        }
        if options {
            if let Some(v) = take_opt("--pack-repro", &arg, &mut iter)? {
                pack_repro = Some(PathBuf::from(v));
                continue;
            }
            if let Some(v) = take_opt("--expect-source-sha256", &arg, &mut iter)? {
                let s = v.to_str().ok_or_else(|| {
                    UsageError("--expect-source-sha256 must be valid UTF-8".to_owned())
                })?;
                expect_source_sha256 = Some(s.to_ascii_lowercase());
                continue;
            }
            if let Some(v) = take_opt("--max-bytes", &arg, &mut iter)? {
                max_bytes = parse_usize_opt(&v, "--max-bytes")?;
                if max_bytes == 0 {
                    return Err(UsageError("--max-bytes must be positive".to_owned()));
                }
                continue;
            }
            if let Some(v) = take_opt("--max-events", &arg, &mut iter)? {
                max_events = parse_usize_opt(&v, "--max-events")?;
                continue;
            }
            if let Some(v) = take_opt("--blame", &arg, &mut iter)? {
                blame_node = Some(parse_u64_opt(&v, "--blame")?);
                continue;
            }
            if let Some(v) = take_opt("--impact", &arg, &mut iter)? {
                impact_node = Some(parse_u64_opt(&v, "--impact")?);
                continue;
            }
            if let Some(v) = take_opt("--impact-kind", &arg, &mut iter)? {
                impact_kind = Some(parse_impact_kind(&v.to_string_lossy())?);
                continue;
            }
            if let Some(v) = take_opt("--trust-cone", &arg, &mut iter)? {
                trust_cone_decl = Some(declaration_name(&v, "--trust-cone")?);
                continue;
            }
            if arg.as_encoded_bytes().first() == Some(&b'-') {
                return Err(UsageError(format!(
                    "unknown option `{}` for `fln replay`",
                    arg.to_string_lossy()
                )));
            }
        }
        positional.push(PathBuf::from(arg));
    }

    if positional.len() != 1 {
        return Err(UsageError(
            "fln replay requires exactly one replay bundle or trace PATH".to_owned(),
        ));
    }

    if impact_kind.is_some() && impact_node.is_none() {
        return Err(UsageError(
            "--impact-kind requires --impact NODE_ID".to_owned(),
        ));
    }
    Ok(ReplayCommand {
        help: false,
        hindsight,
        server_session,
        path: positional.remove(0),
        max_bytes,
        max_events,
        blame_node,
        impact_node,
        impact_kind: impact_kind.unwrap_or(ImpactConeKind::Definitional),
        trust_cone_decl,
        steps,
        pack_repro,
        pseudonymize,
        expect_source_sha256,
        json,
    })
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

fn replay_error(class: &str, detail: &str, code: u8, json: bool) -> MultiplexerOutput {
    if json {
        let out = format!(
            "{{\"schema\":{},\"outcome\":\"failed\",\"class\":{},\"detail\":{}}}\n",
            json_string(REPLAY_SCHEMA),
            json_string(class),
            json_string(detail),
        );
        MultiplexerOutput {
            stdout: out,
            stderr: String::new(),
            exit_code: code,
        }
    } else {
        MultiplexerOutput::failure(format!("fln replay: {class}: {detail}\n"), code)
    }
}

fn trace_err_to_output(err: TraceError, json: bool) -> MultiplexerOutput {
    let (class, code) = match err {
        TraceError::Inconclusive(_) => ("inconclusive", 3),
        TraceError::HashMismatch { .. } => ("hash-mismatch", 1),
        TraceError::UnsupportedVersion(_) => ("unsupported-version", 1),
        TraceError::Encoding(_) => ("malformed-trace", 1),
        TraceError::UnknownNode(_) => ("unknown-node", 1),
        TraceError::UnknownDeclaration(_) => ("unknown-declaration", 1),
    };
    replay_error(class, &err.to_string(), code, json)
}

fn resolve_source_target(path: &Path) -> Option<(PathBuf, Option<usize>, Option<usize>)> {
    if let Some(raw) = path.to_str()
        && !path.exists()
        && let Some((file_part, line, col)) = parse_path_line_col(raw)
    {
        let p = PathBuf::from(file_part);
        if p.extension().is_some_and(|e| e == "lean") || p.exists() {
            return Some((p, Some(line), col));
        }
    }
    if path.extension().is_some_and(|e| e == "lean") {
        return Some((path.to_path_buf(), None, None));
    }
    None
}

fn run_source_replay(
    cmd: &ReplayCommand,
    file_path: PathBuf,
    target_line: Option<usize>,
    target_col: Option<usize>,
) -> MultiplexerOutput {
    let source_bytes = match read_bounded(&file_path, cmd.max_bytes, "Lean source") {
        Ok(b) => b,
        Err(e) => return replay_error(e.class(), &e.to_string(), e.exit_code(), cmd.json),
    };
    let source_sha_hex = hex32(&sha256(&source_bytes));
    if let Some(expected) = &cmd.expect_source_sha256
        && expected != &source_sha_hex
    {
        return replay_error(
            "source-digest-mismatch",
            &format!(
                "{}: source SHA-256 mismatch (expected {}, got {})",
                file_path.display(),
                expected,
                source_sha_hex
            ),
            1,
            cmd.json,
        );
    }

    let sink = Arc::new(BoundedRingTraceSink::with_defaults());
    // Record real workspace file-read provenance and any secret-tainted env markers
    // so `--pack-repro` exercises real IFC non-interference scrubbing in production.
    sink.emit(
        TraceRecord::new(
            TracePhaseTag::Parse,
            TraceEventKind::ParseCommand,
            TraceCompleteness::Observed,
            file_path.display().to_string(),
        )
        .with_taint(TaintLevel::Workspace),
    );
    for (k, v) in std::env::vars() {
        let ku = k.to_ascii_uppercase();
        if ku.contains("SECRET") || ku.contains("TOKEN") || ku.contains("API_KEY") {
            sink.emit(
                TraceRecord::new(
                    TracePhaseTag::Serve,
                    TraceEventKind::CapabilityBoundary,
                    TraceCompleteness::Observed,
                    format!("{k}={v}"),
                )
                .with_taint(TaintLevel::Secret),
            );
        }
    }

    let sink_handle = TraceSinkHandle::new(sink.clone());
    let max_bytes = cmd.max_bytes;
    let file_for_thread = file_path.clone();
    let check_res = std::thread::Builder::new()
        .name("fln-replay-source".to_owned())
        .stack_size(SOURCE_RUN_KERNEL_STACK_BYTES)
        .spawn(move || {
            let opts = CheckedModuleOptions {
                max_bytes,
                jobs: default_import_jobs(),
                posture: ImportPosture::ReuseVerified,
                cancellation: None,
            };
            checked_module::check_file_with_trace(&file_for_thread, opts, Some(sink_handle))
        })
        .map_err(|e| format!("failed to start source replay worker: {e}"))
        .and_then(|h| {
            h.join()
                .map_err(|_| "source replay worker panicked".to_owned())
        });

    let view = match check_res {
        Ok(Ok(v)) => v,
        Ok(Err(err)) => {
            return replay_error(err.consumer_class, &err.detail, err.exit_code, cmd.json);
        }
        Err(msg) => return replay_error("internal-fault", &msg, 4, cmd.json),
    };

    let records = sink.snapshot();
    let dropped = sink.dropped_events();

    if let Ok(trace_dir) = std::env::var("FLN_TRACE_DIR")
        && std::env::var("FLN_TRACE").as_deref() != Ok("off")
    {
        crate::doctor_sql_cli::persist_trace_records(Path::new(&trace_dir), &records);
    }

    let matched_decl = target_line.and_then(|line_1based| {
        view.declarations
            .iter()
            .find(|d| {
                d.origin.as_ref().is_some_and(|o| {
                    let s = o.start_pos.line;
                    let e = o.end_pos.line;
                    line_1based >= s && line_1based <= e
                })
            })
            .or_else(|| {
                view.declarations.iter().rev().find(|d| {
                    d.origin
                        .as_ref()
                        .is_some_and(|o| o.start_pos.line <= line_1based)
                })
            })
            .or_else(|| view.declarations.first())
    });

    if let Some(out_path) = &cmd.pack_repro {
        let decl_names: Vec<Name> = view
            .declarations
            .iter()
            .map(|d| d.display_name.clone())
            .collect();
        let bundle_bytes = pack_ifc_repro_bundle(&records, &decl_names, cmd.pseudonymize);
        let bundle_sha = hex32(&sha256(&bundle_bytes));
        if let Some(parent) = out_path.parent()
            && !parent.as_os_str().is_empty()
            && let Err(e) = std::fs::create_dir_all(parent)
        {
            return replay_error("io", &format!("{}: {e}", out_path.display()), 2, cmd.json);
        }
        if let Err(e) = std::fs::write(out_path, &bundle_bytes) {
            return replay_error("io", &format!("{}: {e}", out_path.display()), 2, cmd.json);
        }
        if cmd.json {
            let out = format!(
                "{{\"schema\":{},\"outcome\":\"packed\",\"source\":{},\"output\":{},\"sourceSha256\":{},\"bundleBytes\":{},\"bundleSha256\":{},\"declarations\":{},\"ifcRedacted\":true,\"traceDroppedEvents\":{dropped}}}\n",
                json_string(PACK_REPRO_SCHEMA),
                json_string(&file_path.display().to_string()),
                json_string(&out_path.display().to_string()),
                json_string(&source_sha_hex),
                bundle_bytes.len(),
                json_string(&bundle_sha),
                decl_names.len(),
            );
            return MultiplexerOutput::success(out);
        }
        return MultiplexerOutput::success(format!(
            "fln replay --pack-repro: wrote {} ({} bytes, IFC-redacted FLNRPLY1, source sha256 {})\n",
            out_path.display(),
            bundle_bytes.len(),
            source_sha_hex
        ));
    }

    let step_records: Vec<&TraceRecord> = records
        .iter()
        .filter(|r| {
            matches!(
                r.kind,
                TraceEventKind::TacticStep
                    | TraceEventKind::KernelVerdict
                    | TraceEventKind::SimpFiring
            )
        })
        .collect();
    let decl_label = matched_decl
        .map(|d| d.display_name.to_display_string())
        .unwrap_or_else(|| {
            view.declarations.first().map_or_else(
                || "<none>".to_owned(),
                |d| d.display_name.to_display_string(),
            )
        });
    let logical_root_hex = view.logical_root.0.to_hex();

    if cmd.json {
        let steps_json: Vec<String> = step_records
            .iter()
            .map(|r| {
                format!(
                    "{{\"seq\":{},\"phase\":{},\"kind\":{},\"decl\":{},\"detail\":{},\"line\":{},\"col\":{},\"accepted\":{}}}",
                    r.seq,
                    json_string(r.phase.as_str()),
                    json_string(r.kind.as_str()),
                    r.decl
                        .as_ref()
                        .map_or_else(|| "null".to_owned(), |n| json_string(&n.to_display_string())),
                    json_string(&r.detail),
                    r.line.map_or_else(|| "null".to_owned(), |v| v.to_string()),
                    r.col.map_or_else(|| "null".to_owned(), |v| v.to_string()),
                    match r.accepted {
                        Some(true) => "true",
                        Some(false) => "false",
                        None => "null",
                    },
                )
            })
            .collect();
        let out = format!(
            "{{\"schema\":{},\"outcome\":\"replayed\",\"format\":\"source-position\",\"path\":{},\"line\":{},\"col\":{},\"declaration\":{},\"sourceSha256\":{},\"logicalRoot\":{},\"stepCount\":{},\"traceDroppedEvents\":{dropped},\"steps\":[{}]}}\n",
            json_string(SOURCE_REPLAY_SCHEMA),
            json_string(&file_path.display().to_string()),
            target_line.map_or_else(|| "null".to_owned(), |v| v.to_string()),
            target_col.map_or_else(|| "null".to_owned(), |v| v.to_string()),
            json_string(&decl_label),
            json_string(&source_sha_hex),
            json_string(&logical_root_hex),
            step_records.len(),
            steps_json.join(","),
        );
        return MultiplexerOutput::success(out);
    }

    let mut out = format!(
        "fln replay: source {} (line={:?}, decl={})\n  source sha256: {}\n  logical root:  {}\n  steps: {}\n",
        file_path.display(),
        target_line,
        decl_label,
        source_sha_hex,
        logical_root_hex,
        step_records.len(),
    );
    if cmd.steps {
        for r in &step_records {
            out.push_str(&format!(
                "  [#{}] {} {} {}\n",
                r.seq,
                r.phase.as_str(),
                r.kind.as_str(),
                r.detail
            ));
        }
    }
    MultiplexerOutput::success(out)
}

fn parse_lsp_output_frames(bytes: &[u8]) -> Vec<String> {
    let mut cursor = std::io::Cursor::new(bytes);
    let mut frames = Vec::new();
    while let Ok(Some(body)) = fln_server::transport::read_message(&mut cursor) {
        frames.push(String::from_utf8_lossy(&body).into_owned());
    }
    frames
}

fn run_server_session_replay(cmd: &ReplayCommand) -> MultiplexerOutput {
    let bytes = match read_bounded(&cmd.path, cmd.max_bytes, "LSP server session recording") {
        Ok(b) => b,
        Err(e) => return replay_error(e.class(), &e.to_string(), e.exit_code(), cmd.json),
    };
    let session_sha = hex32(&sha256(&bytes));
    let mut out_bytes = Vec::new();
    let counters = Arc::new(crate::runtime_plane::RegionCounters::new());
    let sink = crate::runtime_plane::RuntimeEventSink::from_env();
    let outcome = match crate::serve_lsp_with_streams(
        std::io::Cursor::new(bytes),
        &mut out_bytes,
        counters,
        sink,
    ) {
        Ok(o) => o,
        Err(err) => {
            return replay_error(
                "server-session-replay",
                &format!("LSP replay failed: {err}"),
                1,
                cmd.json,
            );
        }
    };

    let frames = parse_lsp_output_frames(&out_bytes);
    let mut diagnostics_published = 0usize;
    let mut stale_diagnostics = 0usize;
    let mut max_version_by_uri: std::collections::BTreeMap<String, i64> =
        std::collections::BTreeMap::new();
    for frame in &frames {
        if let Ok(val) = serde_json::from_str::<serde_json::Value>(frame)
            && val.get("method").and_then(|v| v.as_str()) == Some("textDocument/publishDiagnostics")
        {
            diagnostics_published += 1;
            if let Some(params) = val.get("params")
                && let Some(uri) = params.get("uri").and_then(|v| v.as_str())
                && let Some(ver) = params.get("version").and_then(|v| v.as_i64())
            {
                let entry = max_version_by_uri.entry(uri.to_owned()).or_insert(ver);
                if ver < *entry {
                    stale_diagnostics += 1;
                } else {
                    *entry = ver;
                }
            }
        }
    }

    let ok = stale_diagnostics == 0;
    if cmd.json {
        let out = format!(
            "{{\"schema\":{},\"outcome\":{},\"format\":\"server-session\",\"path\":{},\"sessionSha256\":{},\"clean\":{},\"framesOut\":{},\"diagnosticsPublished\":{},\"staleDiagnostics\":{}}}\n",
            json_string(SERVER_SESSION_REPLAY_SCHEMA),
            json_string(if ok { "replayed" } else { "stale-diagnostics" }),
            json_string(&cmd.path.display().to_string()),
            json_string(&session_sha),
            if outcome.clean { "true" } else { "false" },
            frames.len(),
            diagnostics_published,
            stale_diagnostics,
        );
        return MultiplexerOutput {
            stdout: out,
            stderr: String::new(),
            exit_code: if ok { 0 } else { 1 },
        };
    }
    let text = format!(
        "fln replay --server-session: {}\n  session sha256: {}\n  clean shutdown: {}\n  frames out: {}\n  diagnostics published: {}\n  stale diagnostics: {}\n",
        cmd.path.display(),
        session_sha,
        outcome.clean,
        frames.len(),
        diagnostics_published,
        stale_diagnostics,
    );
    if ok {
        MultiplexerOutput::success(text)
    } else {
        MultiplexerOutput::failure(text, 1)
    }
}

pub(crate) fn run(cmd: ReplayCommand) -> MultiplexerOutput {
    if cmd.help {
        return MultiplexerOutput::success(REPLAY_USAGE.to_owned());
    }
    if cmd.server_session {
        return run_server_session_replay(&cmd);
    }
    if !cmd.hindsight
        && let Some((src_path, line, col)) = resolve_source_target(&cmd.path)
    {
        return run_source_replay(&cmd, src_path, line, col);
    }
    if cmd.pack_repro.is_some() {
        return replay_error(
            "usage",
            "--pack-repro requires a Lean source target FILE.lean[:LINE[:COL]]",
            2,
            cmd.json,
        );
    }
    let bytes = match read_bounded(&cmd.path, cmd.max_bytes, "Palimpsest replay bundle") {
        Ok(b) => b,
        Err(e) => return replay_error(e.class(), &e.to_string(), e.exit_code(), cmd.json),
    };
    let limits = TraceLimits {
        max_bytes: cmd.max_bytes,
        max_events: cmd.max_events,
        ..TraceLimits::default()
    };

    if cmd.hindsight || bytes.starts_with(HINDSIGHT_BUNDLE_MAGIC) {
        let verified = match decode_hindsight_bundle(&bytes, limits) {
            Ok(v) => v,
            Err(e) => return trace_err_to_output(e, cmd.json),
        };
        let report = replay_hindsight_bundle(&verified);
        let bundle_hex = hex32(&report.bundle_sha256);
        let fault_hex = hex32(&report.replay_fault_hash);
        if cmd.json {
            let out = format!(
                "{{\"schema\":{},\"outcome\":\"verified\",\"format\":\"hindsight-ring\",\"version\":{},\"fault_code\":{},\"event_count\":{},\"first_tick\":{},\"last_tick\":{},\"bundle_sha256\":{},\"replay_fault_hash\":{}}}\n",
                json_string(HINDSIGHT_REPLAY_SCHEMA),
                verified.version,
                report.fault_code,
                report.event_count,
                report.first_tick,
                report.last_tick,
                json_string(&bundle_hex),
                json_string(&fault_hex),
            );
            return MultiplexerOutput::success(out);
        }
        let out = format!(
            "format: hindsight-ring (FLNHIND1 v{})\nfault_code: {}\nevents: {} (ticks {}..={})\nbundle_sha256: {}\nreplay_fault_hash: {}\n",
            verified.version,
            report.fault_code,
            report.event_count,
            report.first_tick,
            report.last_tick,
            bundle_hex,
            fault_hex,
        );
        return MultiplexerOutput::success(out);
    }

    let (format_kind, bundle_hash, bundle_decls, events) = if bytes.starts_with(REPLAY_BUNDLE_MAGIC)
    {
        match decode_replay_bundle(&bytes, limits) {
            Ok((bundle, evs)) => (
                "replay-bundle",
                Some(bundle.hash),
                bundle
                    .declarations
                    .iter()
                    .map(display_name)
                    .collect::<Vec<_>>(),
                evs,
            ),
            Err(e) => return trace_err_to_output(e, cmd.json),
        }
    } else if bytes.starts_with(TRACE_WIRE_MAGIC) {
        match decode_events(&bytes, limits) {
            Ok(evs) => ("trace-stream", None, Vec::new(), evs),
            Err(e) => return trace_err_to_output(e, cmd.json),
        }
    } else {
        return replay_error(
            "malformed-trace",
            "input does not start with FLNRPLY1 (replay bundle) or FLNTRCE1 (trace stream)",
            1,
            cmd.json,
        );
    };

    let digest = journal_digest(&events);
    let graph = match CausalProofGraph::rebuild_from_journal(&events, limits) {
        Ok(g) => g,
        Err(e) => return trace_err_to_output(e, cmd.json),
    };
    let auth = graph.authoritative_view();

    let mut never_cancel = || false;
    let blame = match cmd.blame_node {
        Some(id) => match graph.compute_blame_slice(TraceId(id), limits, &mut never_cancel) {
            Ok(slice) => Some(slice),
            Err(e) => return trace_err_to_output(e, cmd.json),
        },
        None => None,
    };
    let impact = match cmd.impact_node {
        Some(id) => {
            match auth.compute_impact_cone(TraceId(id), cmd.impact_kind, limits, &mut never_cancel)
            {
                Ok(cone) => Some(cone),
                Err(e) => return trace_err_to_output(e, cmd.json),
            }
        }
        None => None,
    };
    let trust_cone = match &cmd.trust_cone_decl {
        Some(decl) => match auth.compute_trust_cone(decl, limits, &mut never_cancel) {
            Ok(cone) => Some(cone),
            Err(e) => return trace_err_to_output(e, cmd.json),
        },
        None => None,
    };

    if cmd.json {
        let bundle_hash_json = bundle_hash
            .as_ref()
            .map_or_else(|| "null".to_owned(), |h| json_string(&hex32(h)));
        let decls_json: Vec<String> = bundle_decls.iter().map(|d| json_string(d)).collect();
        let blame_json = match &blame {
            Some(b) => {
                let ids: Vec<String> = b.nodes.iter().map(|n| n.id.0.to_string()).collect();
                format!(
                    "{{\"target\":{},\"nodeCount\":{},\"edgeCount\":{},\"nodeIds\":[{}]}}",
                    b.target.0,
                    b.nodes.len(),
                    b.edges.len(),
                    ids.join(","),
                )
            }
            None => "null".to_owned(),
        };
        let impact_json = match &impact {
            Some(c) => {
                let names: Vec<String> = c
                    .affected
                    .iter()
                    .map(|n| json_string(&display_name(n)))
                    .collect();
                format!(
                    "{{\"root\":{},\"kind\":{},\"affected\":[{}]}}",
                    c.root.0,
                    json_string(&c.kind.to_string()),
                    names.join(","),
                )
            }
            None => "null".to_owned(),
        };
        let trust_json = match &trust_cone {
            Some(t) => {
                let entries: Vec<String> = t
                    .path
                    .iter()
                    .map(|e| {
                        format!(
                            "{{\"name\":{},\"edge\":{},\"completeness\":{}}}",
                            json_string(&display_name(&e.name)),
                            json_string(&e.edge.to_string()),
                            json_string(&e.completeness.to_string()),
                        )
                    })
                    .collect();
                format!(
                    "{{\"root\":{},\"entries\":[{}]}}",
                    json_string(&display_name(&t.root)),
                    entries.join(","),
                )
            }
            None => "null".to_owned(),
        };
        let out = format!(
            "{{\"schema\":{},\"outcome\":\"replayed\",\"path\":{},\"format\":{},\"bundleSha256\":{bundle_hash_json},\"journalDigest\":{},\"events\":{},\"nodes\":{},\"edges\":{},\"authoritativeEdges\":{},\"declarations\":[{}],\"blame\":{blame_json},\"impact\":{impact_json},\"trustCone\":{trust_json}}}\n",
            json_string(REPLAY_SCHEMA),
            json_string(&cmd.path.display().to_string()),
            json_string(format_kind),
            json_string(&hex32(&digest)),
            events.len(),
            graph.node_count(),
            graph.edge_count(),
            auth.authoritative_edge_count(),
            decls_json.join(","),
        );
        MultiplexerOutput::success(out)
    } else {
        let mut out = format!(
            "fln replay: replayed {} ({format_kind})\n  journal digest: {}\n  events: {}\n  graph: {} nodes, {} edges ({} authoritative)\n",
            cmd.path.display(),
            hex32(&digest),
            events.len(),
            graph.node_count(),
            graph.edge_count(),
            auth.authoritative_edge_count(),
        );
        if let Some(h) = &bundle_hash {
            out.push_str(&format!("  bundle sha256: {} (verified)\n", hex32(h)));
        }
        if let Some(b) = &blame {
            out.push_str(&format!(
                "  blame(trace:{}): {} nodes, {} edges\n",
                b.target.0,
                b.nodes.len(),
                b.edges.len(),
            ));
        }
        if let Some(c) = &impact {
            let names: Vec<String> = c.affected.iter().map(display_name).collect();
            out.push_str(&format!(
                "  impact(trace:{}, {}): [{}]\n",
                c.root.0,
                c.kind,
                names.join(", "),
            ));
        }
        if let Some(t) = &trust_cone {
            out.push_str(&format!(
                "  trust-cone({}): {} authoritative entries\n",
                display_name(&t.root),
                t.path.len(),
            ));
        }
        MultiplexerOutput::success(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn trust_names_preserve_quoted_components_and_consume_the_entire_option() {
        assert_eq!(
            declaration_name(&OsString::from("Demo.«x..y».z"), "--trust-cone").unwrap(),
            Name::from_components(["Demo", "x..y", "z"])
        );
        for name in [
            Name::num(Name::from_components(["Demo", "x.y"]), 42),
            Name::from_components(["Demo", "42"]),
            Name::str(Name::num(Name::anonymous(), u64::MAX), "x.y"),
        ] {
            assert_eq!(
                declaration_name(OsStr::new(&display_name(&name)), "--trust-cone").unwrap(),
                name
            );
        }
        for invalid in [
            "",
            ".A",
            "A..B",
            "A.",
            "«open",
            "A.«x»extra",
            "A.«x».",
            "A»",
            "A.18446744073709551616",
        ] {
            assert!(
                declaration_name(&OsString::from(invalid), "--trust-cone").is_err(),
                "{invalid}"
            );
        }
    }

    #[test]
    fn impact_kind_requires_an_impact_query_in_either_option_order() {
        assert!(parse(vec!["--impact-kind=syntax".into(), "trace".into()]).is_err());
        for opts in [
            ["--impact-kind=syntax", "--impact=4", "trace"],
            ["--impact=4", "--impact-kind=syntax", "trace"],
        ] {
            let command = parse(opts.into_iter().map(OsString::from).collect()).unwrap();
            assert_eq!(command.impact_kind, ImpactConeKind::Syntax);
            assert_eq!(command.impact_node, Some(4));
        }
    }

    #[test]
    fn parse_rejects_zero_max_bytes_and_allows_file_named_help() {
        let err = parse(vec![
            OsString::from("--max-bytes"),
            OsString::from("0"),
            OsString::from("bundle.flnrply"),
        ])
        .expect_err("zero --max-bytes must be refused");
        assert!(err.0.contains("positive"), "{err:?}");

        let cmd = parse(vec![OsString::from("help")]).expect("bare `help` is a path");
        assert!(!cmd.help);
        assert_eq!(cmd.path, PathBuf::from("help"));
    }
}
