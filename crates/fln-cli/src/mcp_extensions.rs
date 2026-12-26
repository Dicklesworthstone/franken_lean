//! Real Envoy MCP execution engines and loopback HTTP/JSON-RPC transport
//! backing `fln serve-mcp` (plan §16.3, beads `fln-rc1218-bridge-program-gtxv.29` & `.30`).

use std::io::{BufRead, BufReader, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::num::NonZeroUsize;
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use fastmcp_protocol::serde_json::{self, Value, json};
use fln::source_check::modules::reuse::ImportPosture;
use fln_core::expr::Expr;
use fln_core::name::Name;
use fln_mcp::{Goal, Hypothesis, McpError};
use fln_server::json_string;
use fln_trace::journal::sha256;

use crate::source_check::checked_module::{self, CheckedModuleOptions};
use crate::{OLEAN_CHECK_KERNEL_STACK_BYTES, SOURCE_RUN_KERNEL_STACK_BYTES};

/// Retained live Lean proof context for one Envoy `SnapshotStore` branch.
#[derive(Debug, Clone)]
pub(crate) struct BranchProofContext {
    pub(crate) source: String,
    pub(crate) offset: usize,
    pub(crate) applied_tactics: Vec<String>,
}

/// Convert a Lean type/proposition string into a real non-`Sort 0` [`Expr`]
/// representation (never fabricating the placeholder `Expr::sort(Level::zero())`
/// stub unless the goal is literally `Sort 0`).
pub(crate) fn parse_expr_summary(raw: &str) -> Expr {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Expr::const_(Name::from_components(["Prop"]), Vec::new());
    }
    if let Some((lhs, rhs)) = split_top_level(trimmed, " = ") {
        let eq_const = Expr::const_(Name::from_components(["Eq"]), Vec::new());
        return Expr::app(
            Expr::app(eq_const, parse_expr_summary(lhs)),
            parse_expr_summary(rhs),
        );
    }
    if let Some((lhs, rhs)) =
        split_top_level(trimmed, " → ").or_else(|| split_top_level(trimmed, " -> "))
    {
        return Expr::forall_e(
            Name::from_components(["_"]),
            parse_expr_summary(lhs),
            parse_expr_summary(rhs),
            fln_core::expr::BinderInfo::Default,
        );
    }
    let tokens: Vec<&str> = trimmed.split_whitespace().collect();
    if tokens.is_empty() {
        return Expr::const_(Name::from_components(["Prop"]), Vec::new());
    }
    let mut acc = Expr::const_(name_from_dotted(tokens[0]), Vec::new());
    for tok in &tokens[1..] {
        acc = Expr::app(acc, Expr::const_(name_from_dotted(tok), Vec::new()));
    }
    acc
}

fn split_top_level<'a>(text: &'a str, sep: &str) -> Option<(&'a str, &'a str)> {
    let mut depth: i32 = 0;
    let bytes = text.as_bytes();
    let sep_bytes = sep.as_bytes();
    let mut i = 0;
    while i + sep_bytes.len() <= bytes.len() {
        match bytes[i] {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth = depth.saturating_sub(1),
            _ => {}
        }
        if depth == 0 && &bytes[i..i + sep_bytes.len()] == sep_bytes {
            return Some((&text[..i], &text[i + sep_bytes.len()..]));
        }
        i += 1;
    }
    None
}

fn name_from_dotted(raw: &str) -> Name {
    let clean = raw.trim_matches(|c: char| matches!(c, '(' | ')' | '[' | ']' | '{' | '}' | ','));
    if clean.is_empty() {
        return Name::from_components(["_"]);
    }
    let parts: Vec<&str> = clean.split('.').filter(|p| !p.is_empty()).collect();
    if parts.is_empty() {
        Name::from_components(["_"])
    } else {
        Name::from_components(parts)
    }
}

/// Parse one pretty-printed Lantern plain-goal block (`h1 : T1\nh2 : T2\n⊢ Target`)
/// into a real structured [`Goal`] with non-`Sort 0` [`Expr`] target and populated
/// [`Hypothesis`] entries, plus canonical JSON for `structuredGoals`.
pub(crate) fn parse_structured_goal(index: u32, raw_goal: &str) -> (Goal, String) {
    let mut hypotheses = Vec::new();
    let mut hyps_json = Vec::new();
    let mut tag_name: Option<String> = None;
    let mut target_lines = Vec::new();
    let mut in_target = false;

    for line in raw_goal.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if !in_target && let Some(rest) = trimmed.strip_prefix("case ") {
            tag_name = Some(rest.trim().to_owned());
            continue;
        }
        if !in_target
            && let Some(rest) = trimmed
                .strip_prefix('⊢')
                .or_else(|| trimmed.strip_prefix("|-"))
        {
            in_target = true;
            target_lines.push(rest.trim());
            continue;
        }
        if in_target {
            target_lines.push(trimmed);
            continue;
        }
        // Parse local context line: `a b : Nat` or `x : Nat := 1`
        if let Some((lhs_names, rhs_type)) = trimmed.split_once(':') {
            let (ty_part, val_part) = match rhs_type.split_once(":=") {
                Some((t, v)) => (t.trim(), Some(v.trim())),
                None => (rhs_type.trim(), None),
            };
            let ty_expr = parse_expr_summary(ty_part);
            let val_expr = val_part.map(parse_expr_summary);
            for raw_name in lhs_names.split_whitespace() {
                let clean =
                    raw_name.trim_matches(|c: char| matches!(c, '(' | ')' | '{' | '}' | '[' | ']'));
                if clean.is_empty() {
                    continue;
                }
                hypotheses.push(Hypothesis {
                    name: name_from_dotted(clean),
                    ty: ty_expr.clone(),
                    value: val_expr.clone(),
                });
                hyps_json.push(format!(
                    "{{\"name\":{},\"type\":{}}}",
                    json_string(clean),
                    json_string(ty_part),
                ));
            }
        }
    }

    let target_text = if target_lines.is_empty() {
        raw_goal.trim().to_owned()
    } else {
        target_lines.join(" ")
    };
    let target_expr = parse_expr_summary(&target_text);
    let goal = Goal {
        index,
        target: target_expr,
        hypotheses,
        tag: tag_name.clone().or_else(|| Some(raw_goal.to_owned())),
    };
    let goal_json = format!(
        "{{\"index\":{index},\"target\":{},\"hypotheses\":[{}],\"tag\":{}}}",
        json_string(&target_text),
        hyps_json.join(","),
        tag_name
            .as_deref()
            .map_or_else(|| "null".to_owned(), json_string),
    );
    (goal, goal_json)
}

/// Splice `tactic` into a branch's Lean source at `ctx.offset`:
/// - If a `sorry` token sits at/near the proof tail, replaces the first `sorry`
///   at or after the cursor (or the last `sorry` in the proof) with `tactic`.
/// - Otherwise inserts a new indented tactic line at the cursor/end of the `by` block.
pub(crate) fn splice_tactic_into_source(ctx: &BranchProofContext, tactic: &str) -> (String, usize) {
    let tac = tactic.trim();
    let src = &ctx.source;
    // Prefer replacing an open `sorry` hole if present in the tactic block.
    if let Some(rel_idx) = src[ctx.offset.min(src.len())..].find("sorry") {
        let abs = ctx.offset.min(src.len()) + rel_idx;
        let mut out = String::with_capacity(src.len() + tac.len() + 8);
        out.push_str(&src[..abs]);
        out.push_str(tac);
        let new_off = out.len();
        out.push_str(&src[abs + "sorry".len()..]);
        return (out, new_off);
    }
    if let Some(abs) = src.rfind("sorry") {
        let mut out = String::with_capacity(src.len() + tac.len() + 8);
        out.push_str(&src[..abs]);
        out.push_str(tac);
        let new_off = out.len();
        out.push_str(&src[abs + "sorry".len()..]);
        return (out, new_off);
    }
    // Otherwise append `tactic` inside the active `by` script cleanly.
    let insert_at = ctx.offset.min(src.len());
    let before = &src[..insert_at];
    let after = &src[insert_at..];
    let needs_newline = !before.is_empty() && !before.ends_with('\n');
    let mut out = String::with_capacity(src.len() + tac.len() + 16);
    out.push_str(before);
    if needs_newline {
        out.push('\n');
    }
    out.push_str("  ");
    out.push_str(tac);
    out.push('\n');
    let new_off = out.len();
    out.push_str(after);
    (out, new_off)
}

/// Execute capability-scoped Lean source/expression evaluation on real Golem VM
/// (zero filesystem/network capabilities, bounded stack/execution limits).
pub(crate) fn run_golem_eval(
    source: &str,
    expression: Option<&str>,
    max_bytes: usize,
) -> Result<(String, u64), String> {
    let mut program = source.to_owned();
    if let Some(expr) = expression {
        if !program.ends_with('\n') && !program.is_empty() {
            program.push('\n');
        }
        program.push_str("def _envoyEvalResult : Nat := ");
        program.push_str(expr.trim());
        program.push('\n');
    }
    if program.len() > max_bytes {
        return Err(format!(
            "fln_eval source exceeded max_bytes limit ({} > {max_bytes})",
            program.len()
        ));
    }

    let budget = fln::Budget::for_stack_bytes(SOURCE_RUN_KERNEL_STACK_BYTES);
    let engine = match fln::Engine::with_source_seed(fln::EngineAdmissionLimits::new(budget)) {
        Ok(fln::Outcome::Complete(e)) => e,
        Ok(other) => return Err(format!("source seed did not complete: {other:?}")),
        Err(e) => return Err(format!("source seed refused: {e}")),
    };
    let completed = match engine.execute_source_definitions(
        &[program.as_bytes()],
        &fln::KVMap::new(),
        fln::EngineExecutionLimits::new(budget),
    ) {
        Ok(fln::Outcome::Complete(c)) => c,
        Ok(other) => return Err(format!("evaluation inconclusive: {other:?}")),
        Err(e) => return Err(format!("evaluation refused: {e}")),
    };

    let last = completed
        .executions
        .last()
        .ok_or_else(|| "no executable definition produced a value".to_owned())?;
    let steps = match &last.exit {
        fln::VmExit::Returned(done) => done.usage.steps,
        fln::VmExit::Panicked { usage, .. } | fln::VmExit::Refused { usage, .. } => usage.steps,
    };
    let rendered = match fln::closed_vm_value(&last.exit) {
        Ok(Some(fln::ClosedVmValue::Scalar(v))) => v.to_string(),
        Ok(Some(other)) => format!("{other:?}"),
        Ok(None) => "<unit>".to_owned(),
        Err(e) => return Err(format!("could not project VM value: {e}")),
    };
    Ok((rendered, steps))
}

/// Logical root hex, certificate SHA-256, declaration names, and axiom names.
type KernelCertificate = (String, [u8; 32], Vec<String>, Vec<String>);

/// Elaborate & kernel-verify `source` through Crucible K1 + independent checker,
/// returning `(logical_root_hex, certificate_sha256, decl_count, axioms)`.
///
/// Every declaration of `source` is checked here. Its imports are admitted under
/// `reuse-verified`, as at the other doors: a file without `prelude` imports all of `Init`.
pub(crate) fn build_kernel_certificate(
    source: &str,
    max_bytes: usize,
) -> Result<KernelCertificate, String> {
    let opts = CheckedModuleOptions {
        max_bytes,
        jobs: NonZeroUsize::new(1).expect("nonzero"),
        posture: ImportPosture::ReuseVerified,
        cancellation: None,
    };
    let view =
        checked_module::check_inline(source, Name::from_components(["EnvoyCertModule"]), opts)
            .map_err(|e| e.detail)?;

    let root_hex = view.logical_root.0.to_hex();
    let mut decls = Vec::with_capacity(view.declarations.len());
    let mut axiom_set = std::collections::BTreeSet::new();
    let erased = fln::axioms::Erased::read(&view.environment).map_err(|error| error.to_string())?;
    for d in &view.declarations {
        decls.push(d.display_name.to_display_string());
        let closure = fln::axioms::collect(
            &d.admitted_name,
            |name| view.environment.find(name),
            |name| erased.axioms(name),
            10_000,
            usize::MAX,
        );
        for ax in closure.axioms {
            axiom_set.insert(ax.to_display_string());
        }
    }
    let axioms: Vec<String> = axiom_set.into_iter().collect();

    let mut preimage = Vec::new();
    preimage.extend_from_slice(b"fln.mcp.certificate/1\0");
    preimage.extend_from_slice(&view.logical_root.0.0);
    for d in &decls {
        preimage.extend_from_slice(d.as_bytes());
        preimage.push(0);
    }
    for a in &axioms {
        preimage.extend_from_slice(a.as_bytes());
        preimage.push(0);
    }
    let cert_sha = sha256(&preimage);
    Ok((root_hex, cert_sha, decls, axioms))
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

/// Strictly guarded, atomic workspace-scoped file write (`--allow-write-tools` ONLY).
///
/// Enforces:
/// 1. Workspace-relative non-empty path with zero `..`, root dir, prefix, or symlink traversal;
/// 2. Exact `expected_sha256` precondition (`"EMPTY"` when creating a new file, or 64-hex SHA-256
///    of existing bytes);
/// 3. Atomic write via sibling temp file + `std::fs::rename`.
pub(crate) fn execute_guarded_write_file(
    workspace_root: &Path,
    rel_path: &str,
    content: &str,
    expected_sha256: &str,
) -> Result<(String, [u8; 32], usize), McpError> {
    if rel_path.is_empty() {
        return Err(McpError::PreconditionFailed(
            "fln_write_file requires a non-empty workspace-relative `path`".to_owned(),
        ));
    }
    let rel = Path::new(rel_path);
    if rel.is_absolute() {
        return Err(McpError::PreconditionFailed(
            "fln_write_file refuses absolute paths".to_owned(),
        ));
    }
    for comp in rel.components() {
        match comp {
            Component::Normal(_) => {}
            _ => {
                return Err(McpError::PreconditionFailed(format!(
                    "fln_write_file refuses path traversal component in `{rel_path}`"
                )));
            }
        }
    }

    let root = workspace_root.canonicalize().map_err(|e| {
        McpError::PreconditionFailed(format!(
            "workspace root `{}` unavailable: {e}",
            workspace_root.display()
        ))
    })?;
    let target = root.join(rel);
    if let Ok(meta) = std::fs::symlink_metadata(&target)
        && meta.file_type().is_symlink()
    {
        return Err(McpError::PreconditionFailed(format!(
            "fln_write_file refuses symlink target `{rel_path}`"
        )));
    }

    let before_sha = match std::fs::read(&target) {
        Ok(existing) => hex32(&sha256(&existing)),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => "EMPTY".to_owned(),
        Err(e) => {
            return Err(McpError::PreconditionFailed(format!(
                "cannot inspect target `{rel_path}`: {e}"
            )));
        }
    };

    if !before_sha.eq_ignore_ascii_case(expected_sha256.trim()) {
        return Err(McpError::PreconditionFailed(format!(
            "document version/digest precondition mismatch on `{rel_path}` (expected `{}`, actual `{before_sha}`)",
            expected_sha256.trim()
        )));
    }

    if let Some(parent) = target.parent() {
        std::fs::create_dir_all(parent).map_err(|e| {
            McpError::PreconditionFailed(format!("failed creating parent dir: {e}"))
        })?;
    }
    let after_sha_bytes = sha256(content.as_bytes());
    let after_sha = hex32(&after_sha_bytes);
    let tmp_name = format!(
        ".fln-mcp-write-{}-{}.tmp",
        std::process::id(),
        &after_sha[..12]
    );
    let tmp_path: PathBuf = target.parent().unwrap_or(&root).join(tmp_name);
    std::fs::write(&tmp_path, content.as_bytes()).map_err(|e| {
        McpError::PreconditionFailed(format!("failed writing atomic temp file: {e}"))
    })?;
    std::fs::rename(&tmp_path, &target).map_err(|e| {
        McpError::PreconditionFailed(format!("failed committing atomic rename: {e}"))
    })?;

    Ok((before_sha, after_sha_bytes, content.len()))
}

// ---------------------------------------------------------------------------
// Loopback-only HTTP/1.1 JSON-RPC 2.0 listener (`fln serve-mcp --listen ADDR`)
// ---------------------------------------------------------------------------

/// Validate that `--listen` binds strictly to a loopback IP (`127.0.0.1` or `::1`).
pub(crate) fn parse_loopback_addr(raw: &str) -> Result<SocketAddr, String> {
    let addr: SocketAddr = raw.parse().map_err(|_| {
        format!("invalid --listen socket address `{raw}` (expected e.g. 127.0.0.1:8080)")
    })?;
    if !addr.ip().is_loopback() {
        return Err(format!(
            "--listen refuses non-loopback address `{addr}` (security policy: bind 127.0.0.1:<port> or [::1]:<port>)"
        ));
    }
    Ok(addr)
}

/// Serve Envoy JSON-RPC 2.0 over loopback HTTP/1.1 (`POST /` or `POST /mcp`,
/// `GET /health`, `POST /shutdown`) using kernel-sized stack threads.
pub(crate) fn serve_http_loopback<F>(
    bind_addr: SocketAddr,
    allow_write_tools: bool,
    tool_count: usize,
    dispatch_jsonrpc: Arc<F>,
) -> Result<(), String>
where
    F: Fn(Value) -> Value + Send + Sync + 'static,
{
    let listener = TcpListener::bind(bind_addr)
        .map_err(|e| format!("failed to bind loopback listener on {bind_addr}: {e}"))?;
    let local_addr = listener
        .local_addr()
        .map_err(|e| format!("failed to read bound address: {e}"))?;
    // Emit structured readiness banner on stderr so automation clients can discover port 0.
    eprintln!(
        "{{\"schema\":\"fln.serve-mcp.listen/1\",\"listen\":\"{local_addr}\",\"allowWriteTools\":{allow_write_tools},\"tools\":{tool_count}}}"
    );

    let shutdown = Arc::new(AtomicBool::new(false));
    for incoming in listener.incoming() {
        if shutdown.load(Ordering::Acquire) {
            break;
        }
        let Ok(stream) = incoming else {
            continue;
        };
        let dispatch = Arc::clone(&dispatch_jsonrpc);
        let shutdown_flag = Arc::clone(&shutdown);
        let handle = std::thread::Builder::new()
            .name("fln-mcp-http-req".to_owned())
            .stack_size(OLEAN_CHECK_KERNEL_STACK_BYTES.max(SOURCE_RUN_KERNEL_STACK_BYTES))
            .spawn(move || {
                handle_http_connection(stream, tool_count, &*dispatch, &shutdown_flag);
            });
        if let Ok(h) = handle {
            let _ = h.join();
        }
        if shutdown.load(Ordering::Acquire) {
            break;
        }
    }
    Ok(())
}

fn handle_http_connection<F>(
    mut stream: TcpStream,
    tool_count: usize,
    dispatch: &F,
    shutdown: &AtomicBool,
) where
    F: Fn(Value) -> Value,
{
    let _ = stream.set_read_timeout(Some(std::time::Duration::from_secs(30)));
    let mut reader = BufReader::new(&mut stream);
    let mut request_line = String::new();
    if reader.read_line(&mut request_line).unwrap_or(0) == 0 {
        return;
    }
    let mut parts = request_line.split_whitespace();
    let method = parts.next().unwrap_or("").to_owned();
    let path = parts.next().unwrap_or("/").to_owned();

    let mut content_length: usize = 0;
    loop {
        let mut header_line = String::new();
        if reader.read_line(&mut header_line).unwrap_or(0) == 0 {
            break;
        }
        let trimmed = header_line.trim();
        if trimmed.is_empty() {
            break;
        }
        if let Some((k, v)) = trimmed.split_once(':')
            && k.trim().eq_ignore_ascii_case("content-length")
            && let Ok(n) = v.trim().parse::<usize>()
        {
            content_length = n.min(16 * 1024 * 1024);
        }
    }

    if method == "GET" && path == "/health" {
        let body = format!("{{\"status\":\"ok\",\"tools\":{tool_count}}}");
        write_http_json(reader.into_inner(), 200, "OK", &body);
        return;
    }
    if method == "POST" && path == "/shutdown" {
        shutdown.store(true, Ordering::Release);
        write_http_json(
            reader.into_inner(),
            200,
            "OK",
            "{\"status\":\"shutting_down\"}",
        );
        return;
    }
    if method != "POST" || (path != "/" && path != "/mcp") {
        write_http_json(
            reader.into_inner(),
            404,
            "Not Found",
            "{\"error\":\"expected POST / or POST /mcp or GET /health\"}",
        );
        return;
    }

    let mut body_bytes = vec![0u8; content_length];
    if content_length > 0 && reader.read_exact(&mut body_bytes).is_err() {
        write_http_json(
            reader.into_inner(),
            400,
            "Bad Request",
            "{\"error\":\"incomplete request body\"}",
        );
        return;
    }
    let req_val: Value = match serde_json::from_slice(&body_bytes) {
        Ok(v) => v,
        Err(e) => {
            let err_resp = json!({
                "jsonrpc": "2.0",
                "id": Value::Null,
                "error": {"code": -32700, "message": format!("parse error: {e}")}
            });
            write_http_json(reader.into_inner(), 200, "OK", &err_resp.to_string());
            return;
        }
    };
    let resp_val = dispatch(req_val);
    write_http_json(reader.into_inner(), 200, "OK", &resp_val.to_string());
}

fn write_http_json(stream: &mut TcpStream, status: u16, reason: &str, body: &str) {
    let resp = format!(
        "HTTP/1.1 {status} {reason}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
        body.len()
    );
    let _ = stream.write_all(resp.as_bytes());
    let _ = stream.flush();
}
