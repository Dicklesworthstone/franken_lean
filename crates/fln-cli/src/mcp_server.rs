//! Real `fln serve-mcp` stdio JSON-RPC 2.0 Model Context Protocol server
//! backed by `fln_mcp` (Envoy macaroon capability dispatcher + O(1) SnapshotStore),
//! `fln_hound` (Bloodhound lexical/type-shape lemma index), `fln_ledger` (DiskCasStore),
//! `fln_trace` (Palimpsest replay bundles), and `fln::Engine` (plan §16.3).

use crate::{MultiplexerOutput, SOURCE_RUN_KERNEL_STACK_BYTES, UsageError, read_bounded};
use fln::{Engine, EngineExecutionLimits, Environment, KVMap, Outcome};
use fln_core::expr::Expr;
use fln_core::level::Level;
use fln_hound::{
    BloodhoundIndex, CandidateGrade, HoundLimits, IndexedDeclaration, SearchQuery, SearchQueryKind,
    search_with_pipeline,
};
use fln_ledger::{DiskCasStore, LedgerLimits};
use fln_mcp::{
    CapabilityScope, CapabilityToken, ConsensusPolicy, DataGrade, EnvoyDispatcher, Goal,
    HandlerOutput, MacaroonSecret, McpError, McpTool, ProofStateSnapshot, ResourceFacts,
    SnapshotEnvelope, SnapshotStore, ToolBudget, ToolRequest, WriteToolAction, WriteToolRequest,
};
use fln_server::json_string;
use fln_trace::{
    CausalProofGraph, REPLAY_BUNDLE_MAGIC, TRACE_WIRE_MAGIC, TraceLimits, decode_events,
    decode_replay_bundle, journal_digest,
};
use std::collections::BTreeMap;
use std::ffi::OsString;
use std::io::{BufRead, BufReader, BufWriter, Read, Write};
use std::path::{Path, PathBuf};
use std::time::Instant;

const MCP_PROTOCOL_VERSION: &str = "2024-11-05";
const DEFAULT_MAX_BYTES: usize = 32 * 1024 * 1024;
const MAX_FRAME_BYTES: usize = 8 * 1024 * 1024;
const MAX_HEADER_LINE_BYTES: usize = 8 * 1024;
const MAX_HEADER_COUNT: usize = 64;

pub(crate) const SERVE_MCP_USAGE: &str = concat!(
    "Usage:\n",
    "  fln serve-mcp [--cache-dir DIR] [--max-bytes BYTES] [--allow-write-tools]\n",
    "\n",
    "Runs the Envoy MCP JSON-RPC 2.0 server on stdin/stdout (supporting both\n",
    "newline-delimited JSON-RPC and Content-Length framed messages).\n",
    "Write-to-file tools are disabled by default (§16.3).\n",
);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct McpServerConfig {
    pub help: bool,
    pub cache_dir: Option<PathBuf>,
    pub max_bytes: usize,
    pub allow_write_tools: bool,
}

impl Default for McpServerConfig {
    fn default() -> Self {
        Self {
            help: false,
            cache_dir: None,
            max_bytes: DEFAULT_MAX_BYTES,
            allow_write_tools: false,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct McpServerOutcome {
    pub requests_handled: u64,
    pub clean_shutdown: bool,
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
        if let Some(v) = take_opt("--max-bytes", &arg, &mut iter)? {
            let text = v
                .to_str()
                .ok_or_else(|| UsageError("--max-bytes must be valid UTF-8".to_owned()))?;
            cfg.max_bytes = text
                .parse::<usize>()
                .map_err(|_| UsageError(format!("invalid --max-bytes `{text}`")))?;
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
    let worker = std::thread::Builder::new()
        .name("fln-serve-mcp".to_owned())
        .stack_size(SOURCE_RUN_KERNEL_STACK_BYTES)
        .spawn(move || {
            let reader = BufReader::new(std::io::stdin());
            let stdout = std::io::stdout();
            let mut writer = BufWriter::new(stdout.lock());
            let res = serve_mcp_with_streams(reader, &mut writer, config);
            let _ = writer.flush();
            res
        });
    match worker {
        Ok(handle) => match handle.join() {
            Ok(Ok(_)) => MultiplexerOutput::success(String::new()),
            Ok(Err(e)) => MultiplexerOutput::failure(format!("fln serve-mcp: {e}\n"), 1),
            Err(_) => {
                MultiplexerOutput::failure("fln serve-mcp: server worker panicked\n".to_owned(), 4)
            }
        },
        Err(e) => MultiplexerOutput::failure(
            format!("fln serve-mcp: could not start server thread: {e}\n"),
            3,
        ),
    }
}

// ---------------------------------------------------------------------------
// Minimal bounded D1-clean JSON value parser (max depth 32, zero external deps)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq)]
enum JsonVal {
    Null,
    Bool(bool),
    Num(i64),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(BTreeMap<String, JsonVal>),
}

impl JsonVal {
    fn as_str(&self) -> Option<&str> {
        match self {
            Self::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    fn as_u64(&self) -> Option<u64> {
        match self {
            Self::Num(n) if *n >= 0 => Some(*n as u64),
            _ => None,
        }
    }

    fn as_obj(&self) -> Option<&BTreeMap<String, JsonVal>> {
        match self {
            Self::Obj(m) => Some(m),
            _ => None,
        }
    }

    fn to_raw_id(&self) -> String {
        match self {
            Self::Null => "null".to_owned(),
            Self::Bool(b) => b.to_string(),
            Self::Num(n) => n.to_string(),
            Self::Str(s) => json_string(s),
            _ => "null".to_owned(),
        }
    }
}

struct JsonParser<'a> {
    text: &'a str,
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn parse(text: &'a str) -> Result<JsonVal, String> {
        let mut p = Self {
            text,
            bytes: text.as_bytes(),
            pos: 0,
        };
        let v = p.parse_val(0)?;
        p.skip_ws();
        if p.pos != p.bytes.len() {
            return Err("trailing characters after JSON value".to_owned());
        }
        Ok(v)
    }

    fn skip_ws(&mut self) {
        while let Some(&b) = self.bytes.get(self.pos) {
            if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.bytes.get(self.pos).copied()
    }

    fn parse_val(&mut self, depth: usize) -> Result<JsonVal, String> {
        if depth > 32 {
            return Err("JSON nesting depth exceeded".to_owned());
        }
        match self.peek() {
            Some(b'"') => self.parse_str().map(JsonVal::Str),
            Some(b'{') => self.parse_obj(depth + 1),
            Some(b'[') => self.parse_arr(depth + 1),
            Some(b't') if self.bytes[self.pos..].starts_with(b"true") => {
                self.pos += 4;
                Ok(JsonVal::Bool(true))
            }
            Some(b'f') if self.bytes[self.pos..].starts_with(b"false") => {
                self.pos += 5;
                Ok(JsonVal::Bool(false))
            }
            Some(b'n') if self.bytes[self.pos..].starts_with(b"null") => {
                self.pos += 4;
                Ok(JsonVal::Null)
            }
            Some(b'-' | b'0'..=b'9') => self.parse_num(),
            _ => Err(format!("unexpected JSON token at byte {}", self.pos)),
        }
    }

    fn parse_str(&mut self) -> Result<String, String> {
        self.skip_ws();
        if self.bytes.get(self.pos) != Some(&b'"') {
            return Err(format!("expected '\"' at byte {}", self.pos));
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            // Fast O(N) scan of unescaped UTF-8 runs (self.text is already valid UTF-8).
            let run_start = self.pos;
            while let Some(&b) = self.bytes.get(self.pos) {
                if b == b'"' || b == b'\\' || b < 0x20 {
                    break;
                }
                self.pos += 1;
            }
            if self.pos > run_start {
                out.push_str(&self.text[run_start..self.pos]);
            }
            let Some(&b) = self.bytes.get(self.pos) else {
                break;
            };
            self.pos += 1;
            match b {
                b'"' => return Ok(out),
                b'\\' => {
                    let esc = *self
                        .bytes
                        .get(self.pos)
                        .ok_or_else(|| "unterminated escape".to_owned())?;
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\x08'),
                        b'f' => out.push('\x0c'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let code = self.parse_u16_hex()?;
                            if (0xD800..=0xDBFF).contains(&code) {
                                // UTF-16 high surrogate: must be followed by \uDC00..\uDFFF.
                                if self.bytes.get(self.pos..self.pos + 2) != Some(b"\\u") {
                                    return Err("unpaired high surrogate \\uXXXX".to_owned());
                                }
                                self.pos += 2;
                                let low = self.parse_u16_hex()?;
                                if !(0xDC00..=0xDFFF).contains(&low) {
                                    return Err("invalid low surrogate \\uXXXX".to_owned());
                                }
                                let cp = 0x10000
                                    + (((u32::from(code) - 0xD800) << 10)
                                        | (u32::from(low) - 0xDC00));
                                let ch = char::from_u32(cp)
                                    .ok_or_else(|| "invalid surrogate scalar".to_owned())?;
                                out.push(ch);
                            } else {
                                let ch = char::from_u32(u32::from(code))
                                    .ok_or_else(|| "unpaired low surrogate \\uXXXX".to_owned())?;
                                out.push(ch);
                            }
                        }
                        _ => return Err("unsupported JSON escape".to_owned()),
                    }
                }
                _ => return Err("unescaped control character in string".to_owned()),
            }
        }
        Err("unterminated JSON string".to_owned())
    }

    fn parse_u16_hex(&mut self) -> Result<u16, String> {
        let hex = self
            .bytes
            .get(self.pos..self.pos + 4)
            .and_then(|s| std::str::from_utf8(s).ok())
            .ok_or_else(|| "truncated \\uXXXX escape".to_owned())?;
        let code = u16::from_str_radix(hex, 16).map_err(|_| "invalid \\uXXXX escape".to_owned())?;
        self.pos += 4;
        Ok(code)
    }

    fn parse_num(&mut self) -> Result<JsonVal, String> {
        let start = self.pos;
        while let Some(&b) = self.bytes.get(self.pos) {
            if matches!(b, b'-' | b'+' | b'.' | b'e' | b'E' | b'0'..=b'9') {
                self.pos += 1;
            } else {
                break;
            }
        }
        let slice = &self.text[start..self.pos];
        if let Ok(n) = slice.parse::<i64>() {
            Ok(JsonVal::Num(n))
        } else if let Ok(f) = slice.parse::<f64>()
            && f.is_finite()
        {
            Ok(JsonVal::Num(f as i64))
        } else {
            Err(format!("invalid JSON number `{slice}`"))
        }
    }

    fn parse_arr(&mut self, depth: usize) -> Result<JsonVal, String> {
        self.pos += 1;
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonVal::Arr(items));
        }
        loop {
            items.push(self.parse_val(depth)?);
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonVal::Arr(items));
                }
                _ => return Err(format!("malformed JSON array at byte {}", self.pos)),
            }
        }
    }

    fn parse_obj(&mut self, depth: usize) -> Result<JsonVal, String> {
        self.pos += 1;
        let mut map = BTreeMap::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonVal::Obj(map));
        }
        loop {
            let key = self.parse_str()?;
            self.skip_ws();
            if self.bytes.get(self.pos) != Some(&b':') {
                return Err(format!("expected ':' at byte {}", self.pos));
            }
            self.pos += 1;
            let val = self.parse_val(depth)?;
            map.insert(key, val);
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonVal::Obj(map));
                }
                _ => return Err(format!("malformed JSON object at byte {}", self.pos)),
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Framing: supports BOTH newline-delimited JSON-RPC (MCP stdio) & Content-Length
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FramingMode {
    Newline,
    ContentLength,
}

fn read_bounded_line<R: BufRead>(
    reader: &mut R,
    line: &mut String,
    max_bytes: usize,
    err_msg: &'static str,
) -> std::io::Result<usize> {
    line.clear();
    let n = reader
        .by_ref()
        .take((max_bytes + 1) as u64)
        .read_line(line)?;
    if n > max_bytes {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            err_msg,
        ));
    }
    Ok(n)
}

fn read_frame<R: BufRead>(reader: &mut R) -> std::io::Result<Option<(String, FramingMode)>> {
    let mut line = String::new();
    loop {
        let n = read_bounded_line(
            reader,
            &mut line,
            MAX_FRAME_BYTES,
            "MCP JSON-RPC line exceeds maximum frame size",
        )?;
        if n == 0 {
            return Ok(None);
        }
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if trimmed.starts_with('{') || trimmed.starts_with('[') {
            return Ok(Some((trimmed.to_owned(), FramingMode::Newline)));
        }
        // Header-framed (`Content-Length: N\r\n...\r\n\r\n<payload>`).
        let mut content_len: Option<usize> = parse_content_length(trimmed);
        let mut header_count = 1usize;
        loop {
            let h = read_bounded_line(
                reader,
                &mut line,
                MAX_HEADER_LINE_BYTES,
                "MCP header line exceeds maximum size",
            )?;
            if h == 0 {
                return Ok(None);
            }
            let htrim = line.trim();
            if htrim.is_empty() {
                break;
            }
            header_count += 1;
            if header_count > MAX_HEADER_COUNT {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::InvalidData,
                    "MCP message exceeds maximum header count",
                ));
            }
            if let Some(len) = parse_content_length(htrim) {
                content_len = Some(len);
            }
        }
        let Some(len) = content_len else {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                "missing Content-Length header in framed MCP message",
            ));
        };
        if len > MAX_FRAME_BYTES {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                "MCP Content-Length exceeds maximum frame size",
            ));
        }
        let mut buf = vec![0u8; len];
        reader.read_exact(&mut buf)?;
        let body = String::from_utf8(buf)
            .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))?;
        return Ok(Some((body, FramingMode::ContentLength)));
    }
}

fn parse_content_length(header_line: &str) -> Option<usize> {
    let (k, v) = header_line.split_once(':')?;
    if k.trim().eq_ignore_ascii_case("content-length") {
        v.trim().parse::<usize>().ok()
    } else {
        None
    }
}

fn write_frame<W: Write>(writer: &mut W, payload: &str, mode: FramingMode) -> std::io::Result<()> {
    match mode {
        FramingMode::Newline => {
            writer.write_all(payload.as_bytes())?;
            writer.write_all(b"\n")?;
        }
        FramingMode::ContentLength => {
            write!(writer, "Content-Length: {}\r\n\r\n", payload.len())?;
            writer.write_all(payload.as_bytes())?;
        }
    }
    writer.flush()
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
        Self {
            config,
            dispatcher,
            session_token,
            snapshots: SnapshotStore::new(),
            bloodhound: BloodhoundIndex::new(),
            current_env_root: [0u8; 32],
        }
    }

    fn handle_tool_call(
        &mut self,
        tool_name: &str,
        args: &BTreeMap<String, JsonVal>,
    ) -> Result<String, (i64, String)> {
        let idempotency_key = args
            .get("idempotency_key")
            .and_then(JsonVal::as_str)
            .map(ToOwned::to_owned);

        match tool_name {
            "fln_check_source" => {
                let source = args
                    .get("source")
                    .and_then(JsonVal::as_str)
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
                        |_cap| {
                            if source.len() > max_bytes {
                                return Err(fln_mcp::McpInconclusive::BudgetExceeded.into());
                            }
                            let started = Instant::now();
                            let limits = EngineExecutionLimits::for_stack_bytes(
                                SOURCE_RUN_KERNEL_STACK_BYTES,
                            );
                            let check_outcome = Engine::from_environment(Environment::new())
                                .execute_source_commands_with_checks(
                                    source.as_bytes(),
                                    &KVMap::new(),
                                    limits,
                                );
                            let elapsed_ms = started.elapsed().as_millis() as u64;
                            match check_outcome {
                                Ok(Outcome::Complete(exec)) => {
                                    let root = exec.batch.result_logical_root.0.0;
                                    *current_root = root;
                                    bloodhound.set_index_logical_root(root);
                                    let env = exec.batch.engine.environment();
                                    let mut indexed = 0usize;
                                    for (name, info) in env.constants() {
                                        let decl = IndexedDeclaration {
                                            name: name.clone(),
                                            statement: info.constant_val().type_.clone(),
                                            docstring: None,
                                            required_imports: Vec::new(),
                                            required_instances: Vec::new(),
                                            is_simp: false,
                                            is_instance: false,
                                            prior_use_count: 0,
                                            fragility_score: 0,
                                            uses_private_api: false,
                                            logical_root: root,
                                        };
                                        if bloodhound.upsert(decl, HoundLimits::default()).is_ok() {
                                            indexed += 1;
                                        }
                                    }
                                    let payload = format!(
                                        "{{\"accepted\":true,\"resultLogicalRoot\":{},\"declarationsIndexed\":{indexed}}}",
                                        json_string(&exec.batch.result_logical_root.0.to_hex()),
                                    );
                                    Ok(HandlerOutput {
                                        payload,
                                        resources: ResourceFacts {
                                            wall_ms: elapsed_ms,
                                            memory_bytes: source.len() as u64,
                                            heartbeats: 1,
                                        },
                                        receipt_digest: Some(root),
                                        resulting_snapshot_id: None,
                                    })
                                }
                                Ok(Outcome::Inconclusive(inc)) => {
                                    let payload = format!(
                                        "{{\"accepted\":false,\"outcome\":\"inconclusive\",\"detail\":{}}}",
                                        json_string(&format!("{inc:?}")),
                                    );
                                    Ok(HandlerOutput {
                                        payload,
                                        resources: ResourceFacts {
                                            wall_ms: elapsed_ms,
                                            memory_bytes: source.len() as u64,
                                            heartbeats: 1,
                                        },
                                        receipt_digest: None,
                                        resulting_snapshot_id: None,
                                    })
                                }
                                Ok(Outcome::InternalFault(fault)) => {
                                    let payload = format!(
                                        "{{\"accepted\":false,\"outcome\":\"internal-fault\",\"detail\":{}}}",
                                        json_string(&format!("{fault:?}")),
                                    );
                                    Ok(HandlerOutput {
                                        payload,
                                        resources: ResourceFacts {
                                            wall_ms: elapsed_ms,
                                            memory_bytes: source.len() as u64,
                                            heartbeats: 1,
                                        },
                                        receipt_digest: None,
                                        resulting_snapshot_id: None,
                                    })
                                }
                                Err(err) => {
                                    let payload = format!(
                                        "{{\"accepted\":false,\"outcome\":\"rejected\",\"detail\":{}}}",
                                        json_string(&err.to_string()),
                                    );
                                    Ok(HandlerOutput {
                                        payload,
                                        resources: ResourceFacts {
                                            wall_ms: elapsed_ms,
                                            memory_bytes: source.len() as u64,
                                            heartbeats: 1,
                                        },
                                        receipt_digest: None,
                                        resulting_snapshot_id: None,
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
                    .and_then(JsonVal::as_str)
                    .ok_or_else(|| (-32602, "fln_goal_state requires string `source`".to_owned()))?
                    .to_owned();
                let mut offset = args
                    .get("offset")
                    .and_then(JsonVal::as_u64)
                    .map(|n| (n as usize).min(source.len()))
                    .unwrap_or_else(|| source.trim_end().len());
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
                            let snap_goals: Vec<Goal> = goals
                                .iter()
                                .enumerate()
                                .map(|(idx, text)| Goal {
                                    index: idx as u32,
                                    target: Expr::sort(Level::zero()),
                                    hypotheses: Vec::new(),
                                    tag: Some(text.clone()),
                                })
                                .collect();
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
                            let goals_json: Vec<String> =
                                goals.iter().map(|g| json_string(g)).collect();
                            let payload = format!(
                                "{{\"snapshotId\":{snap_id},\"offset\":{offset},\"goals\":[{}]}}",
                                goals_json.join(","),
                            );
                            Ok(HandlerOutput {
                                payload,
                                resources: ResourceFacts {
                                    wall_ms: started.elapsed().as_millis() as u64,
                                    memory_bytes: source.len() as u64,
                                    heartbeats: 1,
                                },
                                receipt_digest: None,
                                resulting_snapshot_id: Some(snap_id),
                            })
                        },
                    )
                    .map_err(mcp_err_to_rpc)?;
                Ok(format_robot_result(&res))
            }
            "fln_fork_snapshot" => {
                let parent_id = args
                    .get("snapshot_id")
                    .and_then(JsonVal::as_u64)
                    .ok_or_else(|| {
                        (
                            -32602,
                            "fln_fork_snapshot requires integer `snapshot_id`".to_owned(),
                        )
                    })?;
                let tag = args
                    .get("tag")
                    .and_then(JsonVal::as_str)
                    .map(ToOwned::to_owned);
                let req = ToolRequest {
                    tool: McpTool::ApplyTactic,
                    idempotency_key,
                    budget: ToolBudget::default(),
                    snapshot_id: Some(parent_id),
                };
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
                            let child_id = snapshots.fork(parent_id, |env| {
                                env.snapshot.journal_position =
                                    env.snapshot.journal_position.saturating_add(1);
                                if let (Some(t), Some(first)) =
                                    (&tag, env.snapshot.goals.first_mut())
                                {
                                    first.tag = Some(t.clone());
                                }
                            })?;
                            let hash_hex = snapshots
                                .get(child_id)
                                .map(|s| hex32(&s.content_hash))
                                .unwrap_or_default();
                            let payload = format!(
                                "{{\"parentSnapshotId\":{parent_id},\"snapshotId\":{child_id},\"contentSha256\":{}}}",
                                json_string(&hash_hex),
                            );
                            Ok(HandlerOutput {
                                payload,
                                resources: ResourceFacts {
                                    wall_ms: 0,
                                    memory_bytes: 0,
                                    heartbeats: 1,
                                },
                                receipt_digest: None,
                                resulting_snapshot_id: Some(child_id),
                            })
                        },
                    )
                    .map_err(mcp_err_to_rpc)?;
                Ok(format_robot_result(&res))
            }
            "fln_search_lemmas" => {
                let query_str = args
                    .get("query")
                    .and_then(JsonVal::as_str)
                    .ok_or_else(|| {
                        (
                            -32602,
                            "fln_search_lemmas requires string `query`".to_owned(),
                        )
                    })?
                    .to_owned();
                let mode = args
                    .get("mode")
                    .and_then(JsonVal::as_str)
                    .unwrap_or("text")
                    .to_owned();
                let limit = args
                    .get("limit")
                    .and_then(JsonVal::as_u64)
                    .unwrap_or(10)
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
                            let mut never_cancel = || false;
                            let report = search_with_pipeline(
                                bloodhound,
                                &query,
                                &[],
                                Some(env_root),
                                None,
                                HoundLimits::default(),
                                &mut never_cancel,
                                None::<fn(&fln_hound::CandidateCard) -> Result<fln_hound::RefinementScore, String>>,
                                None::<fn(&fln_hound::CandidateCard) -> fln_hound::CandidateVerification>,
                            )
                            .map_err(|e| McpError::PreconditionFailed(e.to_string()))?;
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
                            })
                        },
                    )
                    .map_err(mcp_err_to_rpc)?;
                Ok(format_robot_result(&res))
            }
            "fln_ledger_stats" => {
                let dir_arg = args
                    .get("dir")
                    .and_then(JsonVal::as_str)
                    .map(PathBuf::from)
                    .or_else(|| self.config.cache_dir.clone())
                    .unwrap_or_else(|| PathBuf::from(".fln-cache"));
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
                            let disk = DiskCasStore::open_and_recover(
                                &dir_arg,
                                LedgerLimits {
                                    max_bytes,
                                    ..LedgerLimits::default()
                                },
                            )
                            .map_err(|e| McpError::PreconditionFailed(e.to_string()))?;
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
                            })
                        },
                    )
                    .map_err(mcp_err_to_rpc)?;
                Ok(format_robot_result(&res))
            }
            "fln_replay_trace" => {
                let path_str = args
                    .get("path")
                    .and_then(JsonVal::as_str)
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
                                .map_err(|e| McpError::PreconditionFailed(e.to_string()))?;
                            let limits = TraceLimits {
                                max_bytes,
                                ..TraceLimits::default()
                            };
                            let events = if bytes.starts_with(REPLAY_BUNDLE_MAGIC) {
                                decode_replay_bundle(&bytes, limits)
                                    .map_err(|e| McpError::PreconditionFailed(e.to_string()))?
                                    .1
                            } else if bytes.starts_with(TRACE_WIRE_MAGIC) {
                                decode_events(&bytes, limits)
                                    .map_err(|e| McpError::PreconditionFailed(e.to_string()))?
                            } else {
                                return Err(McpError::Encoding(
                                    "trace does not start with FLNRPLY1 or FLNTRCE1",
                                ));
                            };
                            let digest = journal_digest(&events);
                            let graph = CausalProofGraph::rebuild_from_journal(&events, limits)
                                .map_err(|e| McpError::PreconditionFailed(e.to_string()))?;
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
                            })
                        },
                    )
                    .map_err(mcp_err_to_rpc)?;
                Ok(format_robot_result(&res))
            }
            "fln_write_file" => {
                let path = args
                    .get("path")
                    .and_then(JsonVal::as_str)
                    .unwrap_or("")
                    .to_owned();
                let key = idempotency_key.unwrap_or_default();
                let req = WriteToolRequest {
                    action: WriteToolAction::ApplyFilePatch {
                        relative_path: path,
                        patch_digest: [0u8; 32],
                    },
                    precondition_env_root: self.current_env_root,
                    idempotency_key: key,
                    budget: ToolBudget::default(),
                };
                // Routed through EnvoyDispatcher::dispatch_write_tool so default-off
                // write-tool denial and all 5 write guards are enforced identically.
                let _ = self
                    .dispatcher
                    .dispatch_write_tool(&self.session_token, &req, self.current_env_root, |_cap| {
                        Err(McpError::PreconditionFailed(
                            "interactive filesystem writes require an explicit patch transport"
                                .to_owned(),
                        ))
                    })
                    .map_err(mcp_err_to_rpc)?;
                Err((-32603, "unexpected write completion".to_owned()))
            }
            _ => Err((-32602, format!("unknown MCP tool `{tool_name}`"))),
        }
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

fn tools_list_json() -> String {
    concat!(
        "{\"tools\":[",
        "{\"name\":\"fln_check_source\",\"description\":\"Elaborate and kernel-check inline Lean source; indexes admitted declarations into Bloodhound and returns DataGrade::Verified with logical root on acceptance.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"source\":{\"type\":\"string\"},\"idempotency_key\":{\"type\":\"string\"}},\"required\":[\"source\"]}},",
        "{\"name\":\"fln_goal_state\",\"description\":\"Inspect proof goals at a byte offset in inline Lean source and store a ProofStateSnapshot in Envoy SnapshotStore.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"source\":{\"type\":\"string\"},\"offset\":{\"type\":\"integer\"}},\"required\":[\"source\"]}},",
        "{\"name\":\"fln_fork_snapshot\",\"description\":\"O(1) fork a stored ProofStateSnapshot in Envoy SnapshotStore.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"snapshot_id\":{\"type\":\"integer\"},\"tag\":{\"type\":\"string\"}},\"required\":[\"snapshot_id\"]}},",
        "{\"name\":\"fln_search_lemmas\",\"description\":\"Search indexed declarations via Bloodhound lexical or Loogle-style type-shape pattern retrieval.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"query\":{\"type\":\"string\"},\"mode\":{\"type\":\"string\"},\"limit\":{\"type\":\"integer\"}},\"required\":[\"query\"]}},",
        "{\"name\":\"fln_ledger_stats\",\"description\":\"Query FL-INV-05 DiskCasStore cache statistics and quarantine counts.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"dir\":{\"type\":\"string\"}}}},",
        "{\"name\":\"fln_replay_trace\",\"description\":\"Verify and replay a Palimpsest FLNRPLY1 bundle or FLNTRCE1 trace stream into CausalProofGraph.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"path\":{\"type\":\"string\"}},\"required\":[\"path\"]}},",
        "{\"name\":\"fln_write_file\",\"description\":\"Explicit write-to-file tool (default-off per plan §16.3).\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"path\":{\"type\":\"string\"},\"idempotency_key\":{\"type\":\"string\"}},\"required\":[\"path\",\"idempotency_key\"]}}",
        "]}"
    )
    .to_owned()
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

fn rpc_result(id_raw: &str, result_json: &str) -> String {
    format!("{{\"jsonrpc\":\"2.0\",\"id\":{id_raw},\"result\":{result_json}}}")
}

fn rpc_error(id_raw: &str, code: i64, message: &str) -> String {
    format!(
        "{{\"jsonrpc\":\"2.0\",\"id\":{id_raw},\"error\":{{\"code\":{code},\"message\":{}}}}}",
        json_string(message),
    )
}

/// Serve Envoy MCP JSON-RPC 2.0 requests over arbitrary `BufRead`/`Write` streams.
pub fn serve_mcp_with_streams<R: BufRead, W: Write>(
    mut reader: R,
    writer: &mut W,
    config: McpServerConfig,
) -> std::io::Result<McpServerOutcome> {
    let mut session = McpSession::new(config);
    let mut requests_handled = 0u64;
    let mut clean_shutdown = false;

    while let Some((raw, framing)) = read_frame(&mut reader)? {
        let parsed = match JsonParser::parse(&raw) {
            Ok(v) => v,
            Err(e) => {
                let err = rpc_error("null", -32700, &format!("parse error: {e}"));
                write_frame(writer, &err, framing)?;
                continue;
            }
        };
        let Some(obj) = parsed.as_obj() else {
            let err = rpc_error("null", -32600, "JSON-RPC request must be an object");
            write_frame(writer, &err, framing)?;
            continue;
        };
        let id_opt = obj.get("id");
        let id_raw = id_opt.map(JsonVal::to_raw_id);
        let Some(method) = obj.get("method").and_then(JsonVal::as_str) else {
            if let Some(id) = id_raw {
                let err = rpc_error(&id, -32600, "missing string `method`");
                write_frame(writer, &err, framing)?;
            }
            continue;
        };
        requests_handled = requests_handled.saturating_add(1);

        // Notifications have no `id` and receive no response.
        if id_opt.is_none() {
            if method == "exit" {
                clean_shutdown = true;
                break;
            }
            continue;
        }
        let id = id_raw.unwrap_or_else(|| "null".to_owned());

        let reply = match method {
            "initialize" => {
                let result = format!(
                    "{{\"protocolVersion\":{},\"capabilities\":{{\"tools\":{{\"listChanged\":false}}}},\"serverInfo\":{{\"name\":\"fln-envoy\",\"version\":{}}}}}",
                    json_string(MCP_PROTOCOL_VERSION),
                    json_string(env!("CARGO_PKG_VERSION")),
                );
                rpc_result(&id, &result)
            }
            "ping" => rpc_result(&id, "{}"),
            "shutdown" => {
                clean_shutdown = true;
                rpc_result(&id, "null")
            }
            "tools/list" => rpc_result(&id, &tools_list_json()),
            "tools/call" => {
                let params = obj.get("params").and_then(JsonVal::as_obj);
                let tool_name = params.and_then(|p| p.get("name")).and_then(JsonVal::as_str);
                let empty_args = BTreeMap::new();
                let args = params
                    .and_then(|p| p.get("arguments"))
                    .and_then(JsonVal::as_obj)
                    .unwrap_or(&empty_args);
                match tool_name {
                    Some(name) => match session.handle_tool_call(name, args) {
                        Ok(structured) => {
                            let result = format!(
                                "{{\"content\":[{{\"type\":\"text\",\"text\":{}}}],\"structuredContent\":{structured},\"isError\":false}}",
                                json_string(&structured),
                            );
                            rpc_result(&id, &result)
                        }
                        Err((code, msg)) => rpc_error(&id, code, &msg),
                    },
                    None => rpc_error(&id, -32602, "tools/call requires params.name"),
                }
            }
            _ => rpc_error(&id, -32601, &format!("method not found: `{method}`")),
        };
        write_frame(writer, &reply, framing)?;
        if method == "shutdown" {
            break;
        }
    }

    Ok(McpServerOutcome {
        requests_handled,
        clean_shutdown,
    })
}
