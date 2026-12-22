#![forbid(unsafe_code)]
//! End-to-end no-mock integration & adversarial-mutant tests for the wired
//! `fln cache`, `fln replay`, and `fln serve-mcp` CLI verbs.

// The JSON type of fastmcp's own wire values, through fastmcp-protocol's re-export: no fln-*
// manifest declares serde_json (D1).
use fastmcp_protocol::serde_json::{self, Value};
use fln_core::name::Name;
use fln_trace::{
    CompletenessClass, EdgeFamily, EdgeMetadata, JournalEvent, JournalEventPayload, ProofGraphEdge,
    ProofGraphNode, ProofGraphNodeKind, TraceId, TracePhase, encode_events, encode_replay_bundle,
    pack_replay_bundle,
};
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc;
use std::time::{Duration, Instant};

#[path = "support/tiny_init.rs"]
mod tiny_init;

struct ScratchDir(PathBuf);

impl ScratchDir {
    fn new(tag: &str) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        loop {
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let dir = std::env::temp_dir().join(format!(
                "fln-cache-replay-mcp-{tag}-{}-{id}",
                std::process::id()
            ));
            match fs::create_dir(&dir) {
                Ok(()) => return Self(dir),
                Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(err) => panic!("create scratch directory {dir:?}: {err}"),
            }
        }
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn build_sample_trace_events() -> (Vec<Name>, Vec<JournalEvent>) {
    let a = Name::from_components(["Demo", "A"]);
    let b = Name::from_components(["Demo", "B"]);
    let c = Name::from_components(["Demo", "C"]);
    let meta = |phase: TracePhase| EdgeMetadata {
        span: None,
        phase,
        policy_id: 1,
        epoch: 1,
        receipt_id: None,
    };
    let events = vec![
        JournalEvent {
            seq: 1,
            secret_tainted: false,
            payload: JournalEventPayload::Node(ProofGraphNode {
                id: TraceId(1),
                kind: ProofGraphNodeKind::Declaration { name: a.clone() },
                completeness: CompletenessClass::Complete,
                timestamp_ns: 100,
            }),
        },
        JournalEvent {
            seq: 2,
            secret_tainted: false,
            payload: JournalEventPayload::Node(ProofGraphNode {
                id: TraceId(2),
                kind: ProofGraphNodeKind::Declaration { name: b.clone() },
                completeness: CompletenessClass::Complete,
                timestamp_ns: 200,
            }),
        },
        JournalEvent {
            seq: 3,
            secret_tainted: false,
            payload: JournalEventPayload::Node(ProofGraphNode {
                id: TraceId(3),
                kind: ProofGraphNodeKind::Declaration { name: c.clone() },
                completeness: CompletenessClass::Observed,
                timestamp_ns: 300,
            }),
        },
        JournalEvent {
            seq: 4,
            secret_tainted: false,
            payload: JournalEventPayload::Node(ProofGraphNode {
                id: TraceId(4),
                kind: ProofGraphNodeKind::KernelVerdict {
                    declaration: b.clone(),
                    accepted: true,
                },
                completeness: CompletenessClass::Complete,
                timestamp_ns: 400,
            }),
        },
        // Authoritative edge A -> B.
        JournalEvent {
            seq: 5,
            secret_tainted: false,
            payload: JournalEventPayload::Edge {
                edge: ProofGraphEdge {
                    from: TraceId(1),
                    to: TraceId(2),
                    family: EdgeFamily::ReadsValue,
                    completeness: CompletenessClass::Complete,
                },
                meta: meta(TracePhase::Elaborate),
            },
        },
        // Non-authoritative Observed edge B -> C (Welding Law must exclude C from impact cone).
        JournalEvent {
            seq: 6,
            secret_tainted: false,
            payload: JournalEventPayload::Edge {
                edge: ProofGraphEdge {
                    from: TraceId(2),
                    to: TraceId(3),
                    family: EdgeFamily::ReadsValue,
                    completeness: CompletenessClass::Observed,
                },
                meta: meta(TracePhase::Elaborate),
            },
        },
        // Authoritative CheckedBy edge B -> KernelVerdict(B).
        JournalEvent {
            seq: 7,
            secret_tainted: false,
            payload: JournalEventPayload::Edge {
                edge: ProofGraphEdge {
                    from: TraceId(2),
                    to: TraceId(4),
                    family: EdgeFamily::CheckedBy,
                    completeness: CompletenessClass::Complete,
                },
                meta: meta(TracePhase::KernelCheck),
            },
        },
    ];
    (vec![a, b, c], events)
}

#[test]
fn fln_cache_put_stats_inspect_verify_corrupt_quarantine_and_t0_protected_clear() {
    let scratch = ScratchDir::new("cache");
    let cache_dir = scratch.path().join("cas");
    let t0_file = scratch.path().join("trusted_root.bin");
    let t4_file = scratch.path().join("telemetry.bin");
    fs::write(&t0_file, b"trusted-root-artifact-payload").expect("write t0");
    fs::write(&t4_file, b"evictable-telemetry-payload-1234567890").expect("write t4");

    // 1. Trust-plane put without --receipt-digest MUST be rejected (FL-INV-05).
    let bad_trust = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args([
            "cache",
            "put",
            "--dir",
            cache_dir.to_str().expect("utf8"),
            "--plane",
            "trust",
            "--tier",
            "t0",
            "--json",
        ])
        .arg(&t0_file)
        .output()
        .expect("run bad trust put");
    assert_eq!(bad_trust.status.code(), Some(1), "{bad_trust:?}");
    let bad_trust_out = String::from_utf8_lossy(&bad_trust.stdout);
    assert!(
        bad_trust_out.contains("\"class\":\"validation-rejected\""),
        "{bad_trust_out}"
    );

    // 2. Store T0 trusted root WITH a receipt digest + T4 observational blob.
    let receipt_hex = "a".repeat(64);
    let put_t0 = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args([
            "cache",
            "put",
            "--dir",
            cache_dir.to_str().expect("utf8"),
            "--plane",
            "trust",
            "--tier",
            "t0",
            "--receipt-digest",
            &receipt_hex,
            "--json",
        ])
        .arg(&t0_file)
        .output()
        .expect("run t0 put");
    assert_eq!(put_t0.status.code(), Some(0), "{put_t0:?}");
    let put_t0_out = String::from_utf8(put_t0.stdout).expect("utf8");
    assert!(put_t0_out.contains("\"tier\":\"T0\""), "{put_t0_out}");

    let put_t4 = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args([
            "cache",
            "put",
            "--dir",
            cache_dir.to_str().expect("utf8"),
            "--plane",
            "service",
            "--tier",
            "t4",
            "--json",
        ])
        .arg(&t4_file)
        .output()
        .expect("run t4 put");
    assert_eq!(put_t4.status.code(), Some(0), "{put_t4:?}");
    let put_t4_out = String::from_utf8(put_t4.stdout).expect("utf8");
    let t4_hash = extract_json_str(&put_t4_out, "\"hash\":\"");

    // 3. Stats + inspect + verify all succeed cleanly.
    let stats = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["cache", "stats", "--dir"])
        .arg(&cache_dir)
        .arg("--json")
        .output()
        .expect("stats");
    assert_eq!(stats.status.code(), Some(0), "{stats:?}");
    let stats_out = String::from_utf8(stats.stdout).expect("utf8");
    assert!(stats_out.contains("\"entries\":2"), "{stats_out}");
    assert!(stats_out.contains("\"quarantined\":0"), "{stats_out}");

    // 3a. The read verbs change nothing on disk: a leftover of an interrupted write (or a live
    // writer's in-flight file) in `staging/` is counted and left for the next writer, and a
    // directory that holds no cache reads as empty without being created.
    let leftover = cache_dir.join("staging").join("blob-interrupted.tmp");
    fs::write(&leftover, b"half-written").expect("plant staging leftover");
    for verb in ["stats", "verify"] {
        let out = Command::new(env!("CARGO_BIN_EXE_fln"))
            .args(["cache", verb, "--dir"])
            .arg(&cache_dir)
            .arg("--json")
            .output()
            .expect("read verb");
        assert_eq!(out.status.code(), Some(0), "{verb}: {out:?}");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(stdout.contains("\"stagingFiles\":1"), "{verb}: {stdout}");
        assert!(
            stdout.contains("\"schema\":\"fln.cache/2\""),
            "{verb}: {stdout}"
        );
        assert_eq!(
            fs::read(&leftover).expect("the staging leftover survives a read verb"),
            b"half-written",
            "{verb}"
        );
    }
    let absent = scratch.path().join("no-cache-here");
    let absent_stats = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["cache", "stats", "--dir"])
        .arg(&absent)
        .arg("--json")
        .output()
        .expect("stats of an absent cache");
    assert_eq!(absent_stats.status.code(), Some(0), "{absent_stats:?}");
    assert!(
        String::from_utf8_lossy(&absent_stats.stdout).contains("\"entries\":0"),
        "{absent_stats:?}"
    );
    assert!(!absent.exists(), "a read verb created the cache directory");

    let inspect = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["cache", "inspect", "--dir"])
        .arg(&cache_dir)
        .args(["--hash", &t4_hash, "--json"])
        .output()
        .expect("inspect");
    assert_eq!(inspect.status.code(), Some(0), "{inspect:?}");
    let inspect_out = String::from_utf8(inspect.stdout).expect("utf8");
    assert!(
        inspect_out.contains("\"plane\":\"service\""),
        "{inspect_out}"
    );

    let verify_ok = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["cache", "verify", "--dir"])
        .arg(&cache_dir)
        .arg("--json")
        .output()
        .expect("verify ok");
    assert_eq!(verify_ok.status.code(), Some(0), "{verify_ok:?}");
    assert!(
        String::from_utf8_lossy(&verify_ok.stdout).contains("\"outcome\":\"verified\""),
        "{verify_ok:?}"
    );

    // 4. Mutant: clear with --budget 0 evicts T4 but MUST preserve T0 trusted root!
    let clear = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["cache", "clear", "--dir"])
        .arg(&cache_dir)
        .args(["--budget", "0", "--json"])
        .output()
        .expect("clear");
    assert_eq!(clear.status.code(), Some(0), "{clear:?}");
    let clear_out = String::from_utf8(clear.stdout).expect("utf8");
    assert!(clear_out.contains("\"evictedEntries\":1"), "{clear_out}");
    assert!(clear_out.contains("\"retainedEntries\":1"), "{clear_out}");
    // Eviction frees the disk: the evicted T4 blob file is deleted, the T0 blob is not, and the
    // writer swept the staging leftover the read verbs left alone.
    assert!(
        clear_out.contains("\"reclaimedBlobFiles\":1"),
        "{clear_out}"
    );
    let blob_file = |hash: &str| {
        cache_dir
            .join("blobs")
            .join(&hash[..2])
            .join(format!("{hash}.blob"))
    };
    assert!(
        !blob_file(&t4_hash).exists(),
        "the evicted blob is still on disk"
    );
    assert!(
        blob_file(&extract_json_str(&put_t0_out, "\"hash\":\"")).exists(),
        "the protected T0 blob was deleted"
    );
    assert!(!leftover.exists(), "the writer did not sweep staging");

    // 5. Mutant: corrupt the remaining T0 blob on disk -> verify MUST fail closed & quarantine!
    let t0_hash = extract_json_str(&put_t0_out, "\"hash\":\"");
    let blob_path = cache_dir
        .join("blobs")
        .join(&t0_hash[..2])
        .join(format!("{t0_hash}.blob"));
    let mut raw = fs::read(&blob_path).expect("read blob");
    raw[0] ^= 0xff;
    fs::write(&blob_path, &raw).expect("corrupt blob");

    let verify_bad = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["cache", "verify", "--dir"])
        .arg(&cache_dir)
        .arg("--json")
        .output()
        .expect("verify bad");
    assert_eq!(verify_bad.status.code(), Some(1), "{verify_bad:?}");
    let verify_bad_out = String::from_utf8(verify_bad.stdout).expect("utf8");
    assert!(
        verify_bad_out.contains("\"outcome\":\"corrupted\""),
        "{verify_bad_out}"
    );
    assert!(
        verify_bad_out.contains("\"quarantined\":1"),
        "{verify_bad_out}"
    );
}

#[test]
fn fln_replay_resolves_quoted_trust_roots_and_refuses_unknown_declarations() {
    let scratch = ScratchDir::new("replay-names");
    let path = scratch.path().join("quoted.flnrply");
    let (mut decls, mut events) = build_sample_trace_events();
    let dotted = Name::from_components(["Demo.A"]);
    decls[1] = dotted.clone();
    for event in &mut events {
        if let JournalEventPayload::Node(node) = &mut event.payload {
            match &mut node.kind {
                ProofGraphNodeKind::Declaration { name } if node.id == TraceId(2) => {
                    *name = dotted.clone()
                }
                ProofGraphNodeKind::KernelVerdict { declaration, .. } => {
                    *declaration = dotted.clone()
                }
                _ => {}
            }
        }
    }
    fs::File::create_new(&path)
        .unwrap()
        .write_all(&encode_replay_bundle(&pack_replay_bundle(
            &decls, &events, None,
        )))
        .unwrap();
    let replay = |root: &str, expected| {
        let output = Command::new(env!("CARGO_BIN_EXE_fln"))
            .args(["replay", "--json", "--impact", "1", "--trust-cone", root])
            .arg(&path)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(expected), "{output:?}");
        serde_json::from_slice::<Value>(&output.stdout).unwrap()
    };
    let plain = replay("Demo.A", 0);
    assert_eq!(plain["trustCone"]["entries"], serde_json::json!([]));
    let quoted = replay("«Demo.A»", 0);
    assert_eq!(
        quoted["declarations"],
        serde_json::json!(["Demo.A", "«Demo.A»", "Demo.C"])
    );
    assert_eq!(
        quoted["impact"]["affected"],
        serde_json::json!(["Demo.A", "«Demo.A»"])
    );
    let cone = &quoted["trustCone"];
    assert_eq!(cone["root"], "«Demo.A»");
    assert_eq!(cone["entries"][0]["name"], "Demo.A");
    assert_eq!(cone["entries"][1]["name"], "«Demo.A»");
    let missing = replay("Missing", 1);
    assert_eq!(missing["class"], "unknown-declaration");
    assert!(missing.get("trustCone").is_none());
}

#[test]
fn fln_replay_verifies_bundles_enforces_welding_law_and_kills_tamper_mutant() {
    let scratch = ScratchDir::new("replay");
    let (decls, events) = build_sample_trace_events();
    let bundle = pack_replay_bundle(&decls, &events, None);
    let bundle_bytes = encode_replay_bundle(&bundle);
    let bundle_path = scratch.path().join("sample.flnrply");
    fs::write(&bundle_path, &bundle_bytes).expect("write bundle");

    // 1. Valid replay bundle with --impact, --blame, and --trust-cone.
    let ok = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args([
            "replay",
            "--json",
            "--impact",
            "1",
            "--blame",
            "3",
            "--trust-cone",
            "Demo.B",
        ])
        .arg(&bundle_path)
        .output()
        .expect("run replay");
    assert_eq!(ok.status.code(), Some(0), "{ok:?}");
    let ok_out = String::from_utf8(ok.stdout).expect("utf8");
    assert!(ok_out.contains("\"outcome\":\"replayed\""), "{ok_out}");
    assert!(ok_out.contains("\"nodes\":4"), "{ok_out}");
    assert!(ok_out.contains("\"edges\":3"), "{ok_out}");
    assert!(ok_out.contains("\"authoritativeEdges\":2"), "{ok_out}");
    // Welding Law: authoritative impact from trace:1 includes Demo.A and Demo.B,
    // NEVER Demo.C (reached only via Observed edge).
    assert!(
        ok_out.contains("\"affected\":[\"Demo.A\",\"Demo.B\"]"),
        "Welding Law violated in impact cone: {ok_out}"
    );
    // Blame slice (explanatory) from trace:3 reaches all 3 upstream nodes {1, 2, 3}.
    assert!(ok_out.contains("\"nodeIds\":[1,2,3]"), "{ok_out}");

    // 2. Raw FLNTRCE1 stream also replays cleanly.
    let stream_path = scratch.path().join("sample.flntrace");
    fs::write(&stream_path, encode_events(&events)).expect("write stream");
    let stream_ok = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["replay", "--json"])
        .arg(&stream_path)
        .output()
        .expect("run stream replay");
    assert_eq!(stream_ok.status.code(), Some(0), "{stream_ok:?}");
    assert!(
        String::from_utf8_lossy(&stream_ok.stdout).contains("\"format\":\"trace-stream\""),
        "{stream_ok:?}"
    );

    // 3. Tamper mutant: flip 1 bit in trace payload -> SHA-256 mismatch MUST exit 1!
    let mut tampered = bundle_bytes;
    let last = tampered.len() - 1;
    tampered[last] ^= 0x01;
    let tamper_path = scratch.path().join("tampered.flnrply");
    fs::write(&tamper_path, &tampered).expect("write tampered");
    let bad = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["replay", "--json"])
        .arg(&tamper_path)
        .output()
        .expect("run tampered replay");
    assert_eq!(bad.status.code(), Some(1), "{bad:?}");
    assert!(
        String::from_utf8_lossy(&bad.stdout).contains("\"class\":\"hash-mismatch\""),
        "{bad:?}"
    );
}

/// A live `fln serve-mcp` child, driven over its real stdio pipes one NDJSON line at a time.
/// stdout is read on its own thread so a response deadline can be enforced, and stderr is
/// collected on another so a chatty server can never block on a full pipe.
struct McpChild {
    child: std::process::Child,
    stdin: Option<std::process::ChildStdin>,
    lines: mpsc::Receiver<String>,
    stderr: Option<std::thread::JoinHandle<String>>,
    /// Responses read while waiting for another id, kept for a later `response` call.
    early: Vec<Value>,
}

/// Generous: an unoptimised build elaborating and kernel-checking a source can take seconds.
const RESPONSE_DEADLINE: Duration = Duration::from_secs(300);
/// stdin EOF permits fastmcp a bounded response drain; the process must exit soon after.
const EXIT_DEADLINE: Duration = Duration::from_secs(60);

impl McpChild {
    fn spawn(extra: &[&std::ffi::OsStr]) -> Self {
        let mut child = Command::new(env!("CARGO_BIN_EXE_fln"))
            .arg("serve-mcp")
            .args(extra)
            .envs(tiny_init::environment())
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn fln serve-mcp");
        let stdout = child.stdout.take().expect("child stdout");
        let (send, lines) = mpsc::channel();
        std::thread::spawn(move || {
            for line in BufReader::new(stdout).lines() {
                let Ok(line) = line else { break };
                if send.send(line).is_err() {
                    break;
                }
            }
        });
        let mut stderr_pipe = child.stderr.take().expect("child stderr");
        let stderr = std::thread::spawn(move || {
            let mut text = String::new();
            let _ = stderr_pipe.read_to_string(&mut text);
            text
        });
        Self {
            stdin: child.stdin.take(),
            child,
            lines,
            stderr: Some(stderr),
            early: Vec::new(),
        }
    }

    fn send(&mut self, line: &str) {
        let stdin = self.stdin.as_mut().expect("stdin is open");
        writeln!(stdin, "{line}").expect("write MCP line");
        stdin.flush().expect("flush MCP line");
    }

    /// The next response carrying `id`, skipping notifications. Responses to other ids that
    /// arrive first are kept, so a caller can also check the order in which they arrived.
    fn response(&mut self, id: u64) -> Value {
        if let Some(at) = self.early.iter().position(|m| m["id"] == id) {
            return self.early.remove(at);
        }
        loop {
            let raw = match self.lines.recv_timeout(RESPONSE_DEADLINE) {
                Ok(raw) => raw,
                Err(mpsc::RecvTimeoutError::Timeout) => {
                    panic!("no response to request {id} within {RESPONSE_DEADLINE:?}")
                }
                Err(mpsc::RecvTimeoutError::Disconnected) => {
                    panic!("fln serve-mcp closed stdout before answering request {id}")
                }
            };
            let message: Value = serde_json::from_str(&raw)
                .unwrap_or_else(|error| panic!("stdout line is not JSON ({error}): {raw}"));
            assert_eq!(message["jsonrpc"], "2.0", "{raw}");
            match message.get("id") {
                None => continue,
                Some(found) if *found == id => return message,
                Some(_) => self.early.push(message),
            }
        }
    }

    fn request(&mut self, id: u64, line: &str) -> Value {
        self.send(line);
        self.response(id)
    }

    /// End the session the way MCP stdio does, by closing stdin, and wait for the exit.
    /// Returns the exit code, stderr, and every response that was never asked for.
    fn finish(mut self) -> (Option<i32>, String, Vec<Value>) {
        drop(self.stdin.take());
        let started = Instant::now();
        let status = loop {
            if let Some(status) = self.child.try_wait().expect("poll fln serve-mcp") {
                break status;
            }
            if started.elapsed() > EXIT_DEADLINE {
                let _ = self.child.kill();
                panic!("fln serve-mcp did not exit within {EXIT_DEADLINE:?} of stdin closing");
            }
            std::thread::sleep(Duration::from_millis(20));
        };
        let stderr = self
            .stderr
            .take()
            .expect("stderr reader")
            .join()
            .expect("stderr reader thread");
        let mut unclaimed = std::mem::take(&mut self.early);
        // Read stdout to its end: the reader thread disconnects the channel at EOF, so a line
        // still in flight after the exit is collected rather than missed.
        loop {
            let raw = match self.lines.recv_timeout(EXIT_DEADLINE) {
                Ok(raw) => raw,
                Err(mpsc::RecvTimeoutError::Disconnected) => break,
                Err(mpsc::RecvTimeoutError::Timeout) => {
                    panic!("fln serve-mcp's stdout stayed open after it exited")
                }
            };
            // stdout carries JSON-RPC only, to the last line.
            let message: Value = serde_json::from_str(&raw)
                .unwrap_or_else(|error| panic!("stdout line is not JSON ({error}): {raw}"));
            if message.get("id").is_some() {
                unclaimed.push(message);
            }
        }
        (status.code(), stderr, unclaimed)
    }
}

/// A tool result's text content, parsed: the Envoy robot result, or its typed error object.
fn tool_payload(response: &Value) -> (bool, Value) {
    let result = &response["result"];
    assert!(result.is_object(), "not a tool result: {response}");
    let is_error = result["isError"].as_bool().unwrap_or(false);
    let text = result["content"][0]["text"]
        .as_str()
        .unwrap_or_else(|| panic!("tool result has no text content: {response}"));
    let payload = serde_json::from_str(text)
        .unwrap_or_else(|error| panic!("tool text is not JSON ({error}): {text}"));
    (is_error, payload)
}

fn tool_names(response: &Value) -> Vec<String> {
    response["result"]["tools"]
        .as_array()
        .unwrap_or_else(|| panic!("tools/list returned no tools: {response}"))
        .iter()
        .map(|tool| tool["name"].as_str().expect("tool name").to_owned())
        .collect()
}

const ENVOY_TOOLS: [&str; 11] = [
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
];

/// MCP 2024-11-05, the revision current clients open with: the full lifecycle, every Envoy tool,
/// and the negative controls, against the real binary over its real pipes.
#[test]
fn fln_serve_mcp_e2e_stdio_jsonrpc_and_security_controls() {
    let scratch = ScratchDir::new("mcp");
    let cache_dir = scratch.path().join("cas");
    let (decls, events) = build_sample_trace_events();
    let bundle_path = scratch.path().join("mcp.flnrply");
    fs::write(
        &bundle_path,
        encode_replay_bundle(&pack_replay_bundle(&decls, &events, None)),
    )
    .expect("write mcp bundle");

    // A committed ledger for fln_ledger_stats to read, written by the real `fln cache put`.
    let blob = scratch.path().join("blob.bin");
    fs::write(&blob, b"mcp-ledger-stats-blob").expect("write ledger blob");
    let put = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["cache", "put", "--dir"])
        .arg(&cache_dir)
        .args(["--plane", "service", "--tier", "t4", "--json"])
        .arg(&blob)
        .output()
        .expect("run cache put");
    assert_eq!(put.status.code(), Some(0), "{put:?}");
    // A directory that holds no ledger but does hold a `staging/` file, which opening a store
    // would sweep. The stats query must leave it exactly as it found it.
    let not_a_ledger = scratch.path().join("project");
    let draft = not_a_ledger.join("staging").join("draft.txt");
    fs::create_dir_all(not_a_ledger.join("staging")).expect("create project staging");
    fs::write(&draft, b"keep me").expect("write project draft");

    let mut mcp = McpChild::spawn(&["--cache-dir".as_ref(), cache_dir.as_os_str()]);

    let init = mcp.request(
        1,
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2024-11-05","capabilities":{},"clientInfo":{"name":"fln-e2e","version":"0"}}}"#,
    );
    assert_eq!(init["result"]["protocolVersion"], "2024-11-05", "{init}");
    assert_eq!(init["result"]["serverInfo"]["name"], "fln-envoy", "{init}");
    assert!(
        init["result"]["capabilities"]["tools"].is_object(),
        "{init}"
    );
    mcp.send(r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#);

    let list = mcp.request(
        2,
        r#"{"jsonrpc":"2.0","id":2,"method":"tools/list","params":{}}"#,
    );
    assert_eq!(tool_names(&list), ENVOY_TOOLS, "{list}");

    // An admitted source: DataGrade::Verified, and its declarations indexed into Bloodhound.
    let accepted = mcp.request(
        3,
        r#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"fln_check_source","arguments":{"source":"def mcpAnswer (P : Prop) (h : P) : P := h\ntheorem mcpProof (P : Prop) (h : P) : P := mcpAnswer P h\n"}}}"#,
    );
    let (is_error, robot) = tool_payload(&accepted);
    assert!(!is_error, "{accepted}");
    assert_eq!(robot["grade"], "verified", "{robot}");
    assert_eq!(robot["data"]["accepted"], true, "{robot}");
    assert_eq!(robot["provenance"]["schemaVersion"], 1, "{robot}");

    // A rejected source is a provisional answer, never laundered into a verified one.
    let rejected = mcp.request(
        4,
        r#"{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"fln_check_source","arguments":{"source":"def broken (P : Prop) (Q : Prop) (h : P) : Q := h\n"}}}"#,
    );
    let (is_error, robot) = tool_payload(&rejected);
    assert!(!is_error, "{rejected}");
    assert_eq!(robot["grade"], "provisional", "{robot}");
    assert_eq!(robot["data"]["accepted"], false, "{robot}");

    let search = mcp.request(
        5,
        r#"{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{"name":"fln_search_lemmas","arguments":{"query":"mcpAnswer"}}}"#,
    );
    let (is_error, robot) = tool_payload(&search);
    assert!(!is_error, "{search}");
    let candidates = robot["data"]["candidates"].as_array().expect("candidates");
    assert!(
        candidates.iter().any(|c| c["name"] == "mcpAnswer"),
        "{robot}"
    );

    let goal = mcp.request(
        6,
        r#"{"jsonrpc":"2.0","id":6,"method":"tools/call","params":{"name":"fln_goal_state","arguments":{"source":"theorem g (P : Prop) (h : P) : P := by exact h\n"}}}"#,
    );
    let (is_error, robot) = tool_payload(&goal);
    assert!(!is_error, "{goal}");
    assert_eq!(robot["data"]["snapshotId"], 1, "{robot}");

    let fork = mcp.request(
        7,
        r#"{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"fln_fork_snapshot","arguments":{"snapshot_id":1,"tag":"branch-a"}}}"#,
    );
    let (is_error, robot) = tool_payload(&fork);
    assert!(!is_error, "{fork}");
    assert_eq!(robot["data"]["parentSnapshotId"], 1, "{robot}");
    assert_eq!(robot["data"]["snapshotId"], 2, "{robot}");

    // The site (web/src/data.ts) reads this file: a negative control's comment must sit on the
    // line directly above its request, or the site counts the call as a working tool.
    let unknown_snapshot = mcp.request(
        8,
        // Negative control: an unknown snapshot is a tool error carrying the typed Envoy code.
        r#"{"jsonrpc":"2.0","id":8,"method":"tools/call","params":{"name":"fln_fork_snapshot","arguments":{"snapshot_id":999}}}"#,
    );
    let (is_error, payload) = tool_payload(&unknown_snapshot);
    assert!(is_error, "{unknown_snapshot}");
    assert_eq!(payload["error"]["code"], -32602, "{payload}");

    let ledger = mcp.request(
        9,
        r#"{"jsonrpc":"2.0","id":9,"method":"tools/call","params":{"name":"fln_ledger_stats","arguments":{}}}"#,
    );
    let (is_error, robot) = tool_payload(&ledger);
    assert!(!is_error, "{ledger}");
    assert_eq!(robot["data"]["entries"], 1, "{robot}");

    let project_escaped = not_a_ledger.display().to_string().replace('\\', "\\\\");
    let refused_ledger = mcp.request(
        14,
        &format!(
            // Negative control: a directory holding no ledger is refused, and nothing in it moves.
            r#"{{"jsonrpc":"2.0","id":14,"method":"tools/call","params":{{"name":"fln_ledger_stats","arguments":{{"dir":"{project_escaped}"}}}}}}"#
        ),
    );
    let (is_error, payload) = tool_payload(&refused_ledger);
    assert!(is_error, "{refused_ledger}");
    assert_eq!(payload["error"]["code"], -32602, "{payload}");
    assert!(
        payload["error"]["message"]
            .as_str()
            .is_some_and(|m| m.contains("holds no ledger")),
        "{payload}"
    );
    assert_eq!(
        fs::read(&draft).expect("the staging file survives"),
        b"keep me"
    );
    assert!(!not_a_ledger.join("blobs").exists(), "a store was created");

    let bundle_escaped = bundle_path.display().to_string().replace('\\', "\\\\");
    let replay = mcp.request(
        10,
        &format!(
            r#"{{"jsonrpc":"2.0","id":10,"method":"tools/call","params":{{"name":"fln_replay_trace","arguments":{{"path":"{bundle_escaped}"}}}}}}"#
        ),
    );
    let (is_error, robot) = tool_payload(&replay);
    assert!(!is_error, "{replay}");
    assert_eq!(robot["data"]["authoritativeEdges"], 2, "{robot}");

    // A valid checksum cannot disambiguate two events with the same sequence.
    let mut tied = events.clone();
    tied[1].seq = tied[0].seq;
    let tied_path = scratch.path().join("tied.flnrply");
    fs::File::create_new(&tied_path)
        .unwrap()
        .write_all(&encode_replay_bundle(&pack_replay_bundle(
            &decls, &tied, None,
        )))
        .unwrap();
    let refused = mcp.request(
        101,
        &serde_json::json!({
            "jsonrpc": "2.0", "id": 101, "method": "tools/call",
            "params": {"name": "fln_replay_trace", "arguments": {"path": tied_path}}
        })
        .to_string(),
    );
    let (is_error, payload) = tool_payload(&refused);
    assert!(is_error, "{refused}");
    assert_eq!(payload["error"]["code"], -32602, "{payload}");
    assert!(
        payload["error"]["message"]
            .as_str()
            .unwrap()
            .contains("sequence"),
        "{payload}"
    );

    let write = mcp.request(
        11,
        // Negative control: the default-off write tool must answer that it is disabled.
        r#"{"jsonrpc":"2.0","id":11,"method":"tools/call","params":{"name":"fln_write_file","arguments":{"path":"Foo.lean","idempotency_key":"k1"}}}"#,
    );
    let (is_error, payload) = tool_payload(&write);
    assert!(is_error, "{write}");
    assert_eq!(payload["error"]["code"], -32001, "{payload}");
    assert!(
        payload["error"]["message"]
            .as_str()
            .is_some_and(|m| m.contains("disabled")),
        "{payload}"
    );

    // Negative control: a tool the server does not have is a JSON-RPC error, not a tool result.
    let unknown_tool = mcp.request(
        12,
        r#"{"jsonrpc":"2.0","id":12,"method":"tools/call","params":{"name":"no_such_tool","arguments":{}}}"#,
    );
    assert!(unknown_tool.get("result").is_none(), "{unknown_tool}");
    assert!(unknown_tool["error"]["code"].is_i64(), "{unknown_tool}");

    // Negative control: a call missing a required argument is refused by the input schema
    // before the session runs, so it neither checks anything nor indexes anything.
    let missing = mcp.request(
        13,
        r#"{"jsonrpc":"2.0","id":13,"method":"tools/call","params":{"name":"fln_check_source","arguments":{}}}"#,
    );
    assert_eq!(missing["error"]["code"], -32602, "{missing}");

    let (code, stderr, unclaimed) = mcp.finish();
    assert_eq!(code, Some(0), "stderr={stderr}");
    assert!(!stderr.contains("panicked"), "stderr={stderr}");
    assert!(unclaimed.is_empty(), "unexpected responses: {unclaimed:?}");

    // Negative control: --trust-cone with empty dot-separated component must exit 2 (usage error).
    let bad_cone = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["replay", "--trust-cone", "Demo..B"])
        .arg(&bundle_path)
        .output()
        .expect("run bad trust-cone");
    assert_eq!(bad_cone.status.code(), Some(2), "{bad_cone:?}");
}

/// The current MCP revision: no initialize, a per-request protocol `_meta`, and tool results that
/// carry the robot JSON as `structuredContent` as well as text. The goal call keeps the old
/// framing test's inputs: a non-BMP surrogate escape (𝕏) in the source and a byte
/// offset (20) that lands inside the 3-byte `∀`.
#[test]
fn fln_serve_mcp_modern_revision_structured_content_surrogates_and_mid_utf8_offset() {
    let mut mcp = McpChild::spawn(&[]);

    let discover = mcp.request(
        1,
        r#"{"jsonrpc":"2.0","id":1,"method":"server/discover","params":{"_meta":{"io.modelcontextprotocol/protocolVersion":"2026-07-28","io.modelcontextprotocol/clientCapabilities":{}}}}"#,
    );
    assert_eq!(discover["result"]["resultType"], "complete", "{discover}");

    let list = mcp.request(
        2,
        r#"{"jsonrpc":"2.0","id":2,"method":"tools/list","params":{"_meta":{"io.modelcontextprotocol/protocolVersion":"2026-07-28","io.modelcontextprotocol/clientCapabilities":{}}}}"#,
    );
    assert_eq!(tool_names(&list), ENVOY_TOOLS, "{list}");

    let goal = mcp.request(
        3,
        r#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"fln_goal_state","arguments":{"source":"-- 𝕏\ntheorem u : ∀ (P : Prop), P -> P := fun _ h => h\n","offset":20},"_meta":{"io.modelcontextprotocol/protocolVersion":"2026-07-28","io.modelcontextprotocol/clientCapabilities":{}}}}"#,
    );
    assert_eq!(goal["result"]["resultType"], "complete", "{goal}");
    let (is_error, robot) = tool_payload(&goal);
    assert!(!is_error, "{goal}");
    assert_eq!(robot["data"]["snapshotId"], 1, "{robot}");
    // The offset moved back to a character boundary at or before byte 20.
    assert!(
        robot["data"]["offset"].as_u64().is_some_and(|o| o <= 20),
        "{robot}"
    );
    assert_eq!(goal["result"]["structuredContent"], robot, "{goal}");

    let write = mcp.request(
        4,
        // Negative control: the default-off write tool is disabled, structurally as well as in text.
        r#"{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"fln_write_file","arguments":{"path":"Foo.lean","idempotency_key":"k1"},"_meta":{"io.modelcontextprotocol/protocolVersion":"2026-07-28","io.modelcontextprotocol/clientCapabilities":{}}}}"#,
    );
    let (is_error, payload) = tool_payload(&write);
    assert!(is_error, "{write}");
    assert_eq!(write["result"]["structuredContent"], payload, "{write}");
    assert_eq!(payload["error"]["code"], -32001, "{payload}");
    assert!(
        payload["error"]["message"]
            .as_str()
            .is_some_and(|m| m.contains("disabled")),
        "{payload}"
    );

    let (code, stderr, unclaimed) = mcp.finish();
    assert_eq!(code, Some(0), "stderr={stderr}");
    assert!(unclaimed.is_empty(), "unexpected responses: {unclaimed:?}");
}

/// Kernel work runs on the blocking pool, so the protocol driver keeps answering while a check
/// runs, and a call cancelled while it waits for the pool never runs and never produces a
/// response. A check that ran indexes its declarations, so "never runs" is observable: the
/// cancelled call's `cancelled` is absent from search while a later call's `ranAfter` is present.
#[test]
fn fln_serve_mcp_answers_during_a_check_and_drops_a_cancelled_call() {
    // Seconds of kernel work in a debug build: long against a catalog round trip, short against
    // the 30 s tool budget on an idle host. A loaded host may still cross that budget, so the
    // check's outcome is either accepted or exactly the typed budget inconclusive (FL-INV-07).
    let mut source = String::new();
    for i in 0..300 {
        source.push_str(&format!("theorem slow{i} (P : Prop) (h : P) : P := h\\n"));
    }
    let meta = r#""_meta":{"io.modelcontextprotocol/protocolVersion":"2026-07-28","io.modelcontextprotocol/clientCapabilities":{}}"#;
    let mut mcp = McpChild::spawn(&[]);
    let discover = mcp.request(
        1,
        &format!(r#"{{"jsonrpc":"2.0","id":1,"method":"server/discover","params":{{{meta}}}}}"#),
    );
    assert_eq!(discover["result"]["resultType"], "complete", "{discover}");

    // 2: a check of three hundred theorems holds the blocking pool. 3: a second call queued
    // behind it, then cancelled. 4: a catalog request the driver answers without the pool.
    mcp.send(&format!(
        r#"{{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{{"name":"fln_check_source","arguments":{{"source":"{source}"}},{meta}}}}}"#
    ));
    mcp.send(&format!(
        r#"{{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{{"name":"fln_check_source","arguments":{{"source":"def cancelled (P : Prop) (h : P) : P := h\n"}},{meta}}}}}"#
    ));
    mcp.send(r#"{"jsonrpc":"2.0","method":"notifications/cancelled","params":{"requestId":3}}"#);
    mcp.send(&format!(
        r#"{{"jsonrpc":"2.0","id":4,"method":"tools/list","params":{{{meta}}}}}"#
    ));

    let list = mcp.response(4);
    assert_eq!(tool_names(&list), ENVOY_TOOLS, "{list}");
    // The catalog answer did not wait for the check: the check's response had not arrived yet.
    assert!(
        mcp.early.iter().all(|m| m["id"] != 2),
        "the check answered before the catalog: the driver waited on the blocking pool"
    );
    let check = mcp.response(2);
    let (is_error, payload) = tool_payload(&check);
    if is_error {
        assert_eq!(payload["error"]["code"], -32003, "{check}");
        assert_eq!(
            payload["error"]["message"], "envoy operation inconclusive: tool budget exceeded",
            "{check}"
        );
    } else {
        assert_eq!(payload["data"]["accepted"], true, "{check}");
    }

    // The positive control: a call that does run indexes its declaration.
    let ran = mcp.request(
        5,
        &format!(
            r#"{{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{{"name":"fln_check_source","arguments":{{"source":"def ranAfter (P : Prop) (h : P) : P := h\n"}},{meta}}}}}"#
        ),
    );
    let (is_error, robot) = tool_payload(&ran);
    assert!(!is_error, "{ran}");
    assert_eq!(robot["data"]["accepted"], true, "{robot}");
    let names = |id: u64, query: &str, mcp: &mut McpChild| -> Vec<String> {
        let found = mcp.request(
            id,
            &format!(
                r#"{{"jsonrpc":"2.0","id":{id},"method":"tools/call","params":{{"name":"fln_search_lemmas","arguments":{{"query":"{query}"}},{meta}}}}}"#
            ),
        );
        let (is_error, robot) = tool_payload(&found);
        assert!(!is_error, "{found}");
        robot["data"]["candidates"]
            .as_array()
            .unwrap_or_else(|| panic!("no candidates array: {found}"))
            .iter()
            .filter_map(|c| c["name"].as_str().map(str::to_owned))
            .collect()
    };
    let after = names(6, "ranAfter", &mut mcp);
    assert!(after.iter().any(|n| n == "ranAfter"), "{after:?}");
    let cancelled = names(7, "cancelled", &mut mcp);
    assert!(
        cancelled.iter().all(|n| n != "cancelled"),
        "the cancelled call ran and indexed its declaration: {cancelled:?}"
    );

    let (code, stderr, unclaimed) = mcp.finish();
    assert_eq!(code, Some(0), "stderr={stderr}");
    assert!(
        unclaimed.iter().all(|m| m["id"] != 3),
        "the cancelled call produced a response: {unclaimed:?}"
    );
    assert!(unclaimed.is_empty(), "unexpected responses: {unclaimed:?}");
}

/// The kernel cannot be interrupted, so a check cancelled while it runs completes on the pool;
/// what it must not do is commit. Its declarations never become searchable and it produces no
/// response. The pool has one thread, so a later call answers only after the check has finished,
/// which is what makes the absence below an observation rather than a race.
///
/// Where the cancel lands is a matter of timing. A build fast enough to finish the check before
/// the cancel arrives makes that attempt prove nothing, but it is visible: the check is answered.
/// Such an attempt is retried with a check four times longer, so a fast build neither fails this
/// test nor passes it without placing a cancel inside a running check.
#[test]
fn fln_serve_mcp_a_check_cancelled_mid_flight_commits_nothing() {
    let meta = r#""_meta":{"io.modelcontextprotocol/protocolVersion":"2026-07-28","io.modelcontextprotocol/clientCapabilities":{}}"#;
    let mut mcp = McpChild::spawn(&[]);
    let discover = mcp.request(
        1,
        &format!(r#"{{"jsonrpc":"2.0","id":1,"method":"server/discover","params":{{{meta}}}}}"#),
    );
    assert_eq!(discover["result"]["resultType"], "complete", "{discover}");

    let mut next_id = 2u64;
    let mut ids = || {
        next_id += 1;
        next_id - 1
    };
    for (attempt, theorems) in [300usize, 1_200, 4_800].into_iter().enumerate() {
        let prefix = format!("midflight{attempt}t");
        let mut source = String::new();
        for i in 0..theorems {
            source.push_str(&format!(
                "theorem {prefix}{i} (P : Prop) (h : P) : P := h\\n"
            ));
        }
        let check_id = ids();
        mcp.send(&format!(
            r#"{{"jsonrpc":"2.0","id":{check_id},"method":"tools/call","params":{{"name":"fln_check_source","arguments":{{"source":"{source}"}},{meta}}}}}"#
        ));
        // The driver has read the call once it answers the next request; the pause puts the
        // cancel inside a check that takes seconds in a debug build.
        let list_id = ids();
        let list = mcp.request(
            list_id,
            &format!(
                r#"{{"jsonrpc":"2.0","id":{list_id},"method":"tools/list","params":{{{meta}}}}}"#
            ),
        );
        assert_eq!(tool_names(&list), ENVOY_TOOLS, "{list}");
        std::thread::sleep(Duration::from_millis(300));
        mcp.send(&format!(
            r#"{{"jsonrpc":"2.0","method":"notifications/cancelled","params":{{"requestId":{check_id}}}}}"#
        ));

        let ran_name = format!("ranAfter{attempt}");
        let ran_id = ids();
        let ran = mcp.request(
            ran_id,
            &format!(
                r#"{{"jsonrpc":"2.0","id":{ran_id},"method":"tools/call","params":{{"name":"fln_check_source","arguments":{{"source":"def {ran_name} (P : Prop) (h : P) : P := h\n"}},{meta}}}}}"#
            ),
        );
        let (is_error, robot) = tool_payload(&ran);
        assert!(!is_error, "{ran}");
        assert_eq!(robot["data"]["accepted"], true, "{robot}");

        // One pool thread: the check finished before that call ran, so an answer to the check
        // has arrived by now if there is one. If there is, the cancel came too late.
        if let Some(at) = mcp.early.iter().position(|m| m["id"] == check_id) {
            mcp.early.remove(at);
            continue;
        }

        for (query, expect_present) in [(ran_name.clone(), true), (format!("{prefix}0"), false)] {
            let id = ids();
            let found = mcp.request(
                id,
                &format!(
                    r#"{{"jsonrpc":"2.0","id":{id},"method":"tools/call","params":{{"name":"fln_search_lemmas","arguments":{{"query":"{query}"}},{meta}}}}}"#
                ),
            );
            let (is_error, robot) = tool_payload(&found);
            assert!(!is_error, "{found}");
            let present = robot["data"]["candidates"]
                .as_array()
                .unwrap_or_else(|| panic!("no candidates array: {found}"))
                .iter()
                .any(|c| c["name"] == query.as_str());
            assert_eq!(
                present, expect_present,
                "`{query}` searchable={present}: a check cancelled mid-flight must commit nothing ({found})"
            );
        }

        let (code, stderr, unclaimed) = mcp.finish();
        assert_eq!(code, Some(0), "stderr={stderr}");
        assert!(
            unclaimed.iter().all(|m| m["id"] != check_id),
            "the cancelled check produced a response: {unclaimed:?}"
        );
        assert!(unclaimed.is_empty(), "unexpected responses: {unclaimed:?}");
        return;
    }
    panic!("every check finished before its cancel arrived, even at 4,800 theorems");
}

/// stdin that is a regular file is refused at startup with exit 3, naming the requirement, and
/// nothing is written to stdout.
#[test]
fn fln_serve_mcp_refuses_stdin_that_is_not_a_pipe() {
    let scratch = ScratchDir::new("mcp-file-stdin");
    let input = scratch.path().join("requests.jsonl");
    fs::write(
        &input,
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"tools/list\",\"params\":{}}\n",
    )
    .expect("write request file");
    let output = Command::new(env!("CARGO_BIN_EXE_fln"))
        .arg("serve-mcp")
        .stdin(fs::File::open(&input).expect("open request file"))
        .output()
        .expect("run fln serve-mcp");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(3), "stderr={stderr}");
    assert!(
        stderr.contains("stdin is not a usable pipe"),
        "stderr={stderr}"
    );
    assert!(output.stdout.is_empty(), "{output:?}");
}

/// Real-pipe MCP module-source controls (`fln-module-consumers-test-wkop`), with a fresh stdio
/// session per variant across both 2024-11-05 and the negotiated modern revision:
/// 1. Unmodified `docs/NATIVE_LAKE.md` `Proofs/Base.lean` (with `prelude`) returns `verified`,
///    `accepted=true`, `declarationsIndexed=2`, non-zero `provenance.envRoot == resultLogicalRoot`.
/// 2. Fresh header-free control imports `Init`: it is verified too, with `prelude: false` and a
///    logical root of its own.
/// 3. Invalid, budget/capability-limited (`--max-bytes`), and cancelled checks leave the last
///    verified index, snapshot, and session root untouched.
#[test]
fn fln_serve_mcp_module_source_controls_both_protocol_revisions() {
    let proofs_base = concat!(
        "prelude\n",
        "def Proofs.identity (A : Type) (a : A) : A := a\n",
        "theorem Proofs.keep (P : Prop) (h : P) : P := h\n",
    );
    let header_free = proofs_base
        .strip_prefix("prelude\n")
        .expect("prelude header");
    let invalid_src = "prelude\ntheorem broken (P : Prop) (Q : Prop) (h : P) : Q := h\n";

    // --- Variant 1: Fresh 2024-11-05 stdio session with unchanged `Proofs/Base.lean` ---
    let mut legacy_base = McpChild::spawn(&[]);
    let init = legacy_base.request(
        1,
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2024-11-05","capabilities":{},"clientInfo":{"name":"fln-module-e2e","version":"0"}}}"#,
    );
    assert_eq!(init["result"]["protocolVersion"], "2024-11-05", "{init}");
    legacy_base.send(r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#);
    let list = legacy_base.request(
        2,
        r#"{"jsonrpc":"2.0","id":2,"method":"tools/list","params":{}}"#,
    );
    assert_eq!(tool_names(&list), ENVOY_TOOLS, "{list}");

    let check_base_req = serde_json::json!({
        "jsonrpc": "2.0",
        "id": 3,
        "method": "tools/call",
        "params": {
            "name": "fln_check_source",
            "arguments": { "source": proofs_base }
        }
    });
    let base_resp = legacy_base.request(3, &check_base_req.to_string());
    let (is_error, base_robot) = tool_payload(&base_resp);
    assert!(!is_error, "{base_resp}");
    assert_eq!(base_robot["grade"], "verified", "{base_robot}");
    assert_eq!(base_robot["data"]["accepted"], true, "{base_robot}");
    assert_eq!(base_robot["data"]["declarationsIndexed"], 2, "{base_robot}");
    assert_eq!(base_robot["data"]["seed"], "empty", "{base_robot}");
    assert_eq!(base_robot["data"]["module"], "__mcp", "{base_robot}");
    assert_eq!(
        base_robot["data"]["importPosture"], "reuse-verified",
        "{base_robot}"
    );
    assert_eq!(base_robot["data"]["prelude"], true, "{base_robot}");
    let verified_root = base_robot["data"]["resultLogicalRoot"]
        .as_str()
        .expect("resultLogicalRoot")
        .to_owned();
    assert_ne!(verified_root, "0".repeat(64), "{base_robot}");
    assert_eq!(
        base_robot["provenance"]["envRoot"], verified_root,
        "provenance.envRoot must reflect admitted root: {base_robot}"
    );
    assert_eq!(
        base_robot["provenance"]["receiptDigest"], verified_root,
        "{base_robot}"
    );

    // Establish snapshot 1 under the verified root.
    let goal_resp = legacy_base.request(
        4,
        r#"{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"fln_goal_state","arguments":{"source":"theorem g (P : Prop) (h : P) : P := by exact h\n"}}}"#,
    );
    let (is_error, goal_robot) = tool_payload(&goal_resp);
    assert!(!is_error, "{goal_resp}");
    assert_eq!(goal_robot["data"]["snapshotId"], 1, "{goal_robot}");
    assert_eq!(
        goal_robot["provenance"]["envRoot"], verified_root,
        "{goal_robot}"
    );

    // Negative control: invalid proof stays provisional and preserves last verified index, snapshot, and root.
    let invalid_req = serde_json::json!({
        "jsonrpc": "2.0",
        "id": 5,
        "method": "tools/call",
        "params": {
            "name": "fln_check_source",
            "arguments": { "source": invalid_src }
        }
    });
    let invalid_resp = legacy_base.request(5, &invalid_req.to_string());
    let (is_error, invalid_robot) = tool_payload(&invalid_resp);
    assert!(!is_error, "{invalid_resp}");
    assert_eq!(invalid_robot["grade"], "provisional", "{invalid_robot}");
    assert_eq!(invalid_robot["data"]["accepted"], false, "{invalid_robot}");
    assert_eq!(
        invalid_robot["provenance"]["envRoot"], verified_root,
        "{invalid_robot}"
    );
    assert!(
        invalid_robot["provenance"]["receiptDigest"].is_null(),
        "{invalid_robot}"
    );

    let search_after_invalid = legacy_base.request(
        6,
        r#"{"jsonrpc":"2.0","id":6,"method":"tools/call","params":{"name":"fln_search_lemmas","arguments":{"query":"identity"}}}"#,
    );
    let (is_error, search_robot) = tool_payload(&search_after_invalid);
    assert!(!is_error, "{search_after_invalid}");
    assert_eq!(search_robot["data"]["staleIndex"], false, "{search_robot}");
    assert_eq!(
        search_robot["provenance"]["envRoot"], verified_root,
        "{search_robot}"
    );
    assert!(
        search_robot["data"]["candidates"]
            .as_array()
            .expect("candidates")
            .iter()
            .any(|c| c["name"] == "Proofs.identity"),
        "{search_robot}"
    );
    let fork_after_invalid = legacy_base.request(
        7,
        r#"{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"fln_fork_snapshot","arguments":{"snapshot_id":1,"tag":"intact"}}}"#,
    );
    let (is_error, fork_robot) = tool_payload(&fork_after_invalid);
    assert!(!is_error, "{fork_after_invalid}");
    assert_eq!(fork_robot["data"]["parentSnapshotId"], 1, "{fork_robot}");
    assert_eq!(fork_robot["data"]["snapshotId"], 2, "{fork_robot}");
    assert_eq!(
        fork_robot["provenance"]["envRoot"], verified_root,
        "{fork_robot}"
    );
    let (code, stderr, unclaimed) = legacy_base.finish();
    assert_eq!(code, Some(0), "stderr={stderr}");
    assert!(unclaimed.is_empty(), "{unclaimed:?}");

    // --- Variant 2: Fresh 2024-11-05 stdio session with header-free positive control ---
    let mut legacy_hf = McpChild::spawn(&[]);
    let init_hf = legacy_hf.request(
        1,
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2024-11-05","capabilities":{},"clientInfo":{"name":"fln-module-e2e-hf","version":"0"}}}"#,
    );
    assert_eq!(
        init_hf["result"]["protocolVersion"], "2024-11-05",
        "{init_hf}"
    );
    legacy_hf.send(r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#);
    let hf_req = serde_json::json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "tools/call",
        "params": {
            "name": "fln_check_source",
            "arguments": { "source": header_free }
        }
    });
    let hf_resp = legacy_hf.request(2, &hf_req.to_string());
    let (is_error, hf_robot) = tool_payload(&hf_resp);
    assert!(!is_error, "{hf_resp}");
    assert_eq!(hf_robot["grade"], "verified", "{hf_robot}");
    assert_eq!(hf_robot["data"]["accepted"], true, "{hf_robot}");
    assert_eq!(hf_robot["data"]["declarationsIndexed"], 2, "{hf_robot}");
    assert_eq!(hf_robot["data"]["prelude"], false, "{hf_robot}");
    assert_ne!(
        hf_robot["data"]["resultLogicalRoot"], verified_root,
        "a file without `prelude` imports `Init`, so its root covers that closure too"
    );
    assert_eq!(
        hf_robot["provenance"]["envRoot"], hf_robot["data"]["resultLogicalRoot"],
        "{hf_robot}"
    );
    let (code, stderr, unclaimed) = legacy_hf.finish();
    assert_eq!(code, Some(0), "stderr={stderr}");
    assert!(unclaimed.is_empty(), "{unclaimed:?}");

    // --- Variant 3: Fresh budget/capability-limited stdio session (`--max-bytes 120`) ---
    let mut limited = McpChild::spawn(&["--max-bytes".as_ref(), "120".as_ref()]);
    let init_lim = limited.request(
        1,
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2024-11-05","capabilities":{},"clientInfo":{"name":"fln-module-e2e-lim","version":"0"}}}"#,
    );
    assert_eq!(
        init_lim["result"]["protocolVersion"], "2024-11-05",
        "{init_lim}"
    );
    limited.send(r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#);
    let lim_ok = limited.request(
        2,
        &serde_json::json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "tools/call",
            "params": { "name": "fln_check_source", "arguments": { "source": proofs_base } }
        })
        .to_string(),
    );
    let (is_error, lim_ok_robot) = tool_payload(&lim_ok);
    assert!(!is_error, "{lim_ok}");
    assert_eq!(lim_ok_robot["provenance"]["envRoot"], verified_root);

    let lim_goal = limited.request(
        3,
        r#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"fln_goal_state","arguments":{"source":"theorem g (P : Prop) (h : P) : P := by exact h\n"}}}"#,
    );
    let (is_error, lim_goal_robot) = tool_payload(&lim_goal);
    assert!(!is_error, "{lim_goal}");
    assert_eq!(lim_goal_robot["data"]["snapshotId"], 1);

    // Negative control: source exceeding `--max-bytes` returns -32003 and preserves verified index, snapshot, and root.
    let over_budget_src = format!(
        "prelude\n-- {}\ndef overLimit (P : Prop) (h : P) : P := h\n",
        "z".repeat(200)
    );
    let lim_over = limited.request(
        4,
        &serde_json::json!({
            "jsonrpc": "2.0",
            "id": 4,
            "method": "tools/call",
            "params": { "name": "fln_check_source", "arguments": { "source": over_budget_src } }
        })
        .to_string(),
    );
    let (is_error, lim_over_payload) = tool_payload(&lim_over);
    assert!(is_error, "{lim_over}");
    assert_eq!(
        lim_over_payload["error"]["code"], -32003,
        "{lim_over_payload}"
    );

    let lim_search = limited.request(
        5,
        r#"{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{"name":"fln_search_lemmas","arguments":{"query":"identity"}}}"#,
    );
    let (is_error, lim_search_robot) = tool_payload(&lim_search);
    assert!(!is_error, "{lim_search}");
    assert_eq!(lim_search_robot["provenance"]["envRoot"], verified_root);
    assert_eq!(lim_search_robot["data"]["staleIndex"], false);
    assert!(
        lim_search_robot["data"]["candidates"]
            .as_array()
            .expect("candidates")
            .iter()
            .any(|c| c["name"] == "Proofs.identity"),
        "{lim_search_robot}"
    );
    let lim_fork = limited.request(
        6,
        r#"{"jsonrpc":"2.0","id":6,"method":"tools/call","params":{"name":"fln_fork_snapshot","arguments":{"snapshot_id":1}}}"#,
    );
    let (is_error, lim_fork_robot) = tool_payload(&lim_fork);
    assert!(!is_error, "{lim_fork}");
    assert_eq!(lim_fork_robot["data"]["snapshotId"], 2);
    let (code, stderr, unclaimed) = limited.finish();
    assert_eq!(code, Some(0), "stderr={stderr}");
    assert!(unclaimed.is_empty(), "{unclaimed:?}");

    // --- Variant 4: Fresh negotiated modern revision (2026-07-28) stdio session ---
    let meta = r#""_meta":{"io.modelcontextprotocol/protocolVersion":"2026-07-28","io.modelcontextprotocol/clientCapabilities":{}}"#;
    let mut modern = McpChild::spawn(&[]);
    let discover = modern.request(
        1,
        &format!(r#"{{"jsonrpc":"2.0","id":1,"method":"server/discover","params":{{{meta}}}}}"#),
    );
    assert_eq!(discover["result"]["resultType"], "complete", "{discover}");
    let mod_list = modern.request(
        2,
        &format!(r#"{{"jsonrpc":"2.0","id":2,"method":"tools/list","params":{{{meta}}}}}"#),
    );
    assert_eq!(tool_names(&mod_list), ENVOY_TOOLS, "{mod_list}");

    let mod_base_req = serde_json::json!({
        "jsonrpc": "2.0",
        "id": 3,
        "method": "tools/call",
        "params": {
            "name": "fln_check_source",
            "arguments": { "source": proofs_base },
            "_meta": {
                "io.modelcontextprotocol/protocolVersion": "2026-07-28",
                "io.modelcontextprotocol/clientCapabilities": {}
            }
        }
    });
    let mod_base = modern.request(3, &mod_base_req.to_string());
    assert_eq!(mod_base["result"]["resultType"], "complete", "{mod_base}");
    let (is_error, mod_robot) = tool_payload(&mod_base);
    assert!(!is_error, "{mod_base}");
    assert_eq!(mod_base["result"]["structuredContent"], mod_robot);
    assert_eq!(mod_robot["grade"], "verified", "{mod_robot}");
    assert_eq!(mod_robot["data"]["accepted"], true, "{mod_robot}");
    assert_eq!(mod_robot["data"]["declarationsIndexed"], 2, "{mod_robot}");
    assert_eq!(
        mod_robot["data"]["resultLogicalRoot"], verified_root,
        "{mod_robot}"
    );
    assert_eq!(
        mod_robot["provenance"]["envRoot"], verified_root,
        "{mod_robot}"
    );

    // Store snapshot 1 under the modern session's verified root.
    let mod_goal = modern.request(
        4,
        &format!(
            r#"{{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{{"name":"fln_goal_state","arguments":{{"source":"theorem g (P : Prop) (h : P) : P := by exact h\n"}},{meta}}}}}"#
        ),
    );
    let (is_error, mod_goal_robot) = tool_payload(&mod_goal);
    assert!(!is_error, "{mod_goal}");
    assert_eq!(mod_goal_robot["data"]["snapshotId"], 1, "{mod_goal_robot}");

    // Hold the blocking pool with a slow check that ends in a rejected theorem (so it commits
    // nothing), queue a valid check behind it, and cancel the queued check before it runs.
    let mut slow_reject = String::from("prelude\\n");
    for i in 0..250 {
        slow_reject.push_str(&format!("theorem hold{i} (P : Prop) (h : P) : P := h\\n"));
    }
    slow_reject.push_str("theorem holdBad (P : Prop) (Q : Prop) (h : P) : Q := h\\n");
    modern.send(&format!(
        // Negative control: slow rejected check holds the pool and commits nothing.
        r#"{{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{{"name":"fln_check_source","arguments":{{"source":"{slow_reject}"}},{meta}}}}}"#
    ));
    modern.send(&format!(
        // Negative control: queued valid check is cancelled before execution and commits nothing.
        r#"{{"jsonrpc":"2.0","id":6,"method":"tools/call","params":{{"name":"fln_check_source","arguments":{{"source":"prelude\ndef cancelledModern (P : Prop) (h : P) : P := h\n"}},{meta}}}}}"#
    ));
    modern.send(r#"{"jsonrpc":"2.0","method":"notifications/cancelled","params":{"requestId":6}}"#);

    let slow_resp = modern.response(5);
    let (is_error, slow_payload) = tool_payload(&slow_resp);
    if is_error {
        assert_eq!(slow_payload["error"]["code"], -32003, "{slow_resp}");
    } else {
        assert_eq!(slow_payload["grade"], "provisional", "{slow_resp}");
        assert_eq!(slow_payload["data"]["accepted"], false, "{slow_resp}");
        assert_eq!(
            slow_payload["provenance"]["envRoot"], verified_root,
            "{slow_resp}"
        );
    }

    // Verified index, snapshot 1, and session envRoot remain untouched after both controls.
    let mod_search_ok = modern.request(
        7,
        &format!(
            r#"{{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{{"name":"fln_search_lemmas","arguments":{{"query":"identity"}},{meta}}}}}"#
        ),
    );
    let (is_error, mod_search_robot) = tool_payload(&mod_search_ok);
    assert!(!is_error, "{mod_search_ok}");
    assert_eq!(mod_search_robot["provenance"]["envRoot"], verified_root);
    assert_eq!(mod_search_robot["data"]["staleIndex"], false);
    assert!(
        mod_search_robot["data"]["candidates"]
            .as_array()
            .expect("candidates")
            .iter()
            .any(|c| c["name"] == "Proofs.identity"),
        "{mod_search_robot}"
    );
    let mod_search_cancelled = modern.request(
        8,
        &format!(
            r#"{{"jsonrpc":"2.0","id":8,"method":"tools/call","params":{{"name":"fln_search_lemmas","arguments":{{"query":"cancelledModern"}},{meta}}}}}"#
        ),
    );
    let (is_error, mod_cancel_robot) = tool_payload(&mod_search_cancelled);
    assert!(!is_error, "{mod_search_cancelled}");
    assert!(
        mod_cancel_robot["data"]["candidates"]
            .as_array()
            .expect("candidates")
            .iter()
            .all(|c| c["name"] != "cancelledModern"),
        "{mod_cancel_robot}"
    );
    let mod_fork = modern.request(
        9,
        &format!(
            r#"{{"jsonrpc":"2.0","id":9,"method":"tools/call","params":{{"name":"fln_fork_snapshot","arguments":{{"snapshot_id":1,"tag":"modern-intact"}},{meta}}}}}"#
        ),
    );
    let (is_error, mod_fork_robot) = tool_payload(&mod_fork);
    assert!(!is_error, "{mod_fork}");
    assert_eq!(mod_fork_robot["data"]["snapshotId"], 2, "{mod_fork_robot}");
    assert_eq!(mod_fork_robot["provenance"]["envRoot"], verified_root);

    let (code, stderr, unclaimed) = modern.finish();
    assert_eq!(code, Some(0), "stderr={stderr}");
    assert!(
        unclaimed.iter().all(|m| m["id"] != 6),
        "cancelled call produced a response: {unclaimed:?}"
    );
    assert!(unclaimed.is_empty(), "{unclaimed:?}");
}

/// Real-stdio Envoy live-fork end-to-end test (`fln-live-fork-d5ii` / `fln-live-fork-test-wyby`):
/// obtains a root snapshot, exports the parent, forks siblings with zero live encoding,
/// repeats an idempotent fork without spending a duplicate ID, rejects a mismatched
/// idempotency key, forks with explicit measured `export_digest: true`, cancels a queued
/// fork cleanly, and verifies surviving goal state, lineage, and parent/sibling digests.
#[test]
fn fln_serve_mcp_live_fork_siblings_idempotency_export_and_cancellation() {
    let meta = r#""_meta":{"io.modelcontextprotocol/protocolVersion":"2026-07-28","io.modelcontextprotocol/clientCapabilities":{}}"#;
    let mut mcp = McpChild::spawn(&[]);
    let discover = mcp.request(
        1,
        &format!(r#"{{"jsonrpc":"2.0","id":1,"method":"server/discover","params":{{{meta}}}}}"#),
    );
    assert_eq!(discover["result"]["resultType"], "complete", "{discover}");

    // 1. Obtain root snapshot 1 via `fln_goal_state`.
    let goal = mcp.request(
        2,
        &format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{{"name":"fln_goal_state","arguments":{{"source":"theorem g (P : Prop) (h : P) : P := by\n  exact h\n","offset":41}},{meta}}}}}"#
        ),
    );
    let (is_error, goal_robot) = tool_payload(&goal);
    assert!(!is_error, "{goal}");
    assert_eq!(goal_robot["data"]["snapshotId"], 1, "{goal_robot}");

    // 2. Explicitly export parent snapshot 1 before any forks.
    let exp_parent_before = mcp.request(
        3,
        &format!(
            r#"{{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{{"name":"fln_fork_snapshot","arguments":{{"snapshot_id":1,"export_only":true}},{meta}}}}}"#
        ),
    );
    let (is_error, parent_exp_before) = tool_payload(&exp_parent_before);
    assert!(!is_error, "{exp_parent_before}");
    assert_eq!(parent_exp_before["data"]["snapshotId"], 1);
    assert_eq!(parent_exp_before["data"]["exported"], true);
    assert_eq!(parent_exp_before["data"]["lineage"], serde_json::json!([1]));
    let parent_sha = parent_exp_before["data"]["contentSha256"]
        .as_str()
        .expect("parent sha")
        .to_owned();
    assert_eq!(parent_sha.len(), 64);

    // 3. Fork sibling A (default O(1) live fork: zero encoding, zero hashing, contentSha256=null).
    let sib_a = mcp.request(
        4,
        &format!(
            r#"{{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{{"name":"fln_fork_snapshot","arguments":{{"snapshot_id":1,"tag":"sib-a","idempotency_key":"fork-sib-a"}},{meta}}}}}"#
        ),
    );
    let (is_error, sib_a_robot) = tool_payload(&sib_a);
    assert!(!is_error, "{sib_a}");
    assert_eq!(sib_a_robot["data"]["parentSnapshotId"], 1);
    assert_eq!(sib_a_robot["data"]["snapshotId"], 2);
    assert_eq!(sib_a_robot["data"]["exported"], false);
    assert!(sib_a_robot["data"]["contentSha256"].is_null());
    assert_eq!(sib_a_robot["data"]["forkWork"]["encodedBytes"], 0);
    assert_eq!(sib_a_robot["data"]["forkWork"]["hashCalls"], 0);
    assert_eq!(sib_a_robot["data"]["forkWork"]["goalsCopied"], 0);
    assert_eq!(sib_a_robot["data"]["forkWork"]["hypothesesCopied"], 0);
    assert_eq!(sib_a_robot["provenance"]["replayedFromIdempotency"], false);

    // 4. Repeat the exact idempotent fork request -> replays snapshot 2, no duplicate ID spent.
    let sib_a_replay = mcp.request(
        5,
        &format!(
            r#"{{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{{"name":"fln_fork_snapshot","arguments":{{"snapshot_id":1,"tag":"sib-a","idempotency_key":"fork-sib-a"}},{meta}}}}}"#
        ),
    );
    let (is_error, sib_a_replay_robot) = tool_payload(&sib_a_replay);
    assert!(!is_error, "{sib_a_replay}");
    assert_eq!(
        sib_a_replay_robot["provenance"]["replayedFromIdempotency"], true,
        "{sib_a_replay_robot}"
    );
    assert_eq!(sib_a_replay_robot["data"]["snapshotId"], 2);

    // Negative control: reusing idempotency_key with a different tag fails closed (-32602) and spends no ID.
    let mismatch = mcp.request(
        6,
        &format!(
            // Negative control: mismatched idempotency_key must be refused.
            r#"{{"jsonrpc":"2.0","id":6,"method":"tools/call","params":{{"name":"fln_fork_snapshot","arguments":{{"snapshot_id":1,"tag":"sib-wrong","idempotency_key":"fork-sib-a"}},{meta}}}}}"#
        ),
    );
    let (is_error, mismatch_payload) = tool_payload(&mismatch);
    assert!(is_error, "{mismatch}");
    assert_eq!(mismatch_payload["error"]["code"], -32602, "{mismatch}");

    // 5. Fork sibling B with explicit measured export (`export_digest: true`) -> snapshot 3!
    let sib_b = mcp.request(
        7,
        &format!(
            r#"{{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{{"name":"fln_fork_snapshot","arguments":{{"snapshot_id":1,"tag":"sib-b","export_digest":true}},{meta}}}}}"#
        ),
    );
    let (is_error, sib_b_robot) = tool_payload(&sib_b);
    assert!(!is_error, "{sib_b}");
    assert_eq!(sib_b_robot["data"]["snapshotId"], 3, "{sib_b_robot}");
    assert_eq!(sib_b_robot["data"]["exported"], true, "{sib_b_robot}");
    assert_eq!(sib_b_robot["data"]["forkWork"]["encodedBytes"], 0);
    assert_eq!(sib_b_robot["data"]["forkWork"]["hashCalls"], 0);
    assert!(
        sib_b_robot["data"]["exportWork"]["encodedBytes"]
            .as_u64()
            .unwrap()
            > 64
    );
    assert_eq!(sib_b_robot["data"]["exportWork"]["hashCalls"], 2);
    let sib_b_sha = sib_b_robot["data"]["contentSha256"]
        .as_str()
        .expect("sib_b sha")
        .to_owned();
    assert_ne!(sib_b_sha, parent_sha);

    // 6. Queue a fork behind a slow rejected check and cancel the queued fork; it must spend no ID.
    let mut slow_reject = String::from("prelude\\n");
    for i in 0..250 {
        slow_reject.push_str(&format!("theorem holdf{i} (P : Prop) (h : P) : P := h\\n"));
    }
    slow_reject.push_str("theorem holdfBad (P : Prop) (Q : Prop) (h : P) : Q := h\\n");
    mcp.send(&format!(
        // Negative control: slow rejected check holds the blocking lane without mutating state.
        r#"{{"jsonrpc":"2.0","id":8,"method":"tools/call","params":{{"name":"fln_check_source","arguments":{{"source":"{slow_reject}"}},{meta}}}}}"#
    ));
    mcp.send(&format!(
        // Negative control: queued fork cancelled before execution must spend no snapshot ID.
        r#"{{"jsonrpc":"2.0","id":9,"method":"tools/call","params":{{"name":"fln_fork_snapshot","arguments":{{"snapshot_id":2,"tag":"cancelled-child"}},{meta}}}}}"#
    ));
    mcp.send(r#"{"jsonrpc":"2.0","method":"notifications/cancelled","params":{"requestId":9}}"#);
    let _slow_done = mcp.response(8);

    // Next real fork from sibling A gets snapshotId 4 (confirming cancelled call 9 spent no ID!).
    let child_of_a = mcp.request(
        10,
        &format!(
            r#"{{"jsonrpc":"2.0","id":10,"method":"tools/call","params":{{"name":"fln_fork_snapshot","arguments":{{"snapshot_id":2,"tag":"child-of-a"}},{meta}}}}}"#
        ),
    );
    let (is_error, child_a_robot) = tool_payload(&child_of_a);
    assert!(!is_error, "{child_of_a}");
    assert_eq!(child_a_robot["data"]["snapshotId"], 4, "{child_a_robot}");

    // 7. Re-export parent 1, sibling A (2), and child-of-A (4) and verify lineage & digests.
    let exp_parent_after = mcp.request(
        11,
        &format!(
            r#"{{"jsonrpc":"2.0","id":11,"method":"tools/call","params":{{"name":"fln_fork_snapshot","arguments":{{"snapshot_id":1,"export_only":true}},{meta}}}}}"#
        ),
    );
    let (_, parent_after_robot) = tool_payload(&exp_parent_after);
    assert_eq!(
        parent_after_robot["data"]["contentSha256"], parent_sha,
        "parent snapshot digest must stay identical after sibling forks"
    );

    let exp_sib_a = mcp.request(
        12,
        &format!(
            r#"{{"jsonrpc":"2.0","id":12,"method":"tools/call","params":{{"name":"fln_fork_snapshot","arguments":{{"snapshot_id":2,"export_only":true}},{meta}}}}}"#
        ),
    );
    let (_, sib_a_exp) = tool_payload(&exp_sib_a);
    assert_eq!(sib_a_exp["data"]["lineage"], serde_json::json!([1, 2]));
    let sib_a_sha = sib_a_exp["data"]["contentSha256"]
        .as_str()
        .expect("sib_a sha")
        .to_owned();
    assert_ne!(sib_a_sha, parent_sha);
    assert_ne!(sib_a_sha, sib_b_sha);

    let exp_child_a = mcp.request(
        13,
        &format!(
            r#"{{"jsonrpc":"2.0","id":13,"method":"tools/call","params":{{"name":"fln_fork_snapshot","arguments":{{"snapshot_id":4,"export_only":true}},{meta}}}}}"#
        ),
    );
    let (_, child_a_exp) = tool_payload(&exp_child_a);
    assert_eq!(child_a_exp["data"]["lineage"], serde_json::json!([1, 2, 4]));

    let (code, stderr, unclaimed) = mcp.finish();
    assert_eq!(code, Some(0), "stderr={stderr}");
    assert!(
        unclaimed.iter().all(|m| m["id"] != 9),
        "cancelled fork produced a response: {unclaimed:?}"
    );
    assert!(unclaimed.is_empty(), "{unclaimed:?}");
}

fn extract_json_str(haystack: &str, needle: &str) -> String {
    let start = haystack
        .find(needle)
        .unwrap_or_else(|| panic!("missing `{needle}` in `{haystack}`"))
        + needle.len();
    let end = haystack[start..]
        .find('"')
        .unwrap_or_else(|| panic!("unterminated `{needle}` in `{haystack}`"));
    haystack[start..start + end].to_owned()
}
