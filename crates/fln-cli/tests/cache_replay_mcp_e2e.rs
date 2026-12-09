#![forbid(unsafe_code)]
//! End-to-end no-mock integration & adversarial-mutant tests for the wired
//! `fln cache`, `fln replay`, and `fln serve-mcp` CLI verbs.

use fln_core::name::Name;
use fln_trace::{
    CompletenessClass, EdgeFamily, EdgeMetadata, JournalEvent, JournalEventPayload, ProofGraphEdge,
    ProofGraphNode, ProofGraphNodeKind, TraceId, TracePhase, encode_events, encode_replay_bundle,
    pack_replay_bundle,
};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

struct ScratchDir(PathBuf);

impl ScratchDir {
    fn new(tag: &str) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "fln-cache-replay-mcp-{tag}-{}-{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create scratch dir");
        Self(dir)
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

    let mut child = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["serve-mcp", "--cache-dir"])
        .arg(&cache_dir)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn fln serve-mcp");

    let mut stdin = child.stdin.take().expect("child stdin");
    let bundle_escaped = bundle_path.display().to_string().replace('\\', "\\\\");
    let requests = [
        // 1. initialize
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#.to_owned(),
        // 2. tools/list
        r#"{"jsonrpc":"2.0","id":2,"method":"tools/list","params":{}}"#.to_owned(),
        // 3. valid fln_check_source -> DataGrade::Verified + Bloodhound indexed
        r#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"fln_check_source","arguments":{"source":"def mcpAnswer (P : Prop) (h : P) : P := h\ntheorem mcpProof (P : Prop) (h : P) : P := mcpAnswer P h\n"}}}"#.to_owned(),
        // 4. invalid fln_check_source -> anti-laundering DataGrade::Provisional, accepted:false
        r#"{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"fln_check_source","arguments":{"source":"def broken (P : Prop) (Q : Prop) (h : P) : Q := h\n"}}}"#.to_owned(),
        // 5. Bloodhound lemma search finds mcpAnswer indexed in step 3
        r#"{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{"name":"fln_search_lemmas","arguments":{"query":"mcpAnswer"}}}"#.to_owned(),
        // 6. Goal state inspection + SnapshotStore root creation
        r#"{"jsonrpc":"2.0","id":6,"method":"tools/call","params":{"name":"fln_goal_state","arguments":{"source":"theorem g (P : Prop) (h : P) : P := by exact h\n"}}}"#.to_owned(),
        // 7. O(1) SnapshotStore fork from snapshot 1 -> snapshot 2
        r#"{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"fln_fork_snapshot","arguments":{"snapshot_id":1,"tag":"branch-a"}}}"#.to_owned(),
        // 8. Negative control: fork unknown snapshot 999 -> error -32602
        r#"{"jsonrpc":"2.0","id":8,"method":"tools/call","params":{"name":"fln_fork_snapshot","arguments":{"snapshot_id":999}}}"#.to_owned(),
        // 9. Ledger CAS stats query
        r#"{"jsonrpc":"2.0","id":9,"method":"tools/call","params":{"name":"fln_ledger_stats","arguments":{}}}"#.to_owned(),
        // 10. Trace replay query
        format!(
            r#"{{"jsonrpc":"2.0","id":10,"method":"tools/call","params":{{"name":"fln_replay_trace","arguments":{{"path":"{bundle_escaped}"}}}}}}"#
        ),
        // 11. Default-off write-tool negative control -> error -32001
        r#"{"jsonrpc":"2.0","id":11,"method":"tools/call","params":{"name":"fln_write_file","arguments":{"path":"Foo.lean","idempotency_key":"k1"}}}"#.to_owned(),
        // 12. Clean shutdown
        r#"{"jsonrpc":"2.0","id":12,"method":"shutdown","params":{}}"#.to_owned(),
    ];

    for req in &requests {
        writeln!(stdin, "{req}").expect("write mcp req");
    }
    drop(stdin);

    let output = child.wait_with_output().expect("wait fln serve-mcp");
    assert_eq!(
        output.status.code(),
        Some(0),
        "stderr={}",
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8(output.stdout).expect("utf8 stdout");
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(lines.len(), requests.len(), "stdout:\n{stdout}");

    assert!(
        lines[0].contains("\"protocolVersion\":\"2024-11-05\""),
        "{}",
        lines[0]
    );
    assert!(lines[1].contains("\"fln_search_lemmas\""), "{}", lines[1]);
    assert!(lines[2].contains("\"grade\":\"verified\""), "{}", lines[2]);
    assert!(lines[2].contains("\"accepted\":true"), "{}", lines[2]);
    assert!(
        lines[3].contains("\"grade\":\"provisional\""),
        "{}",
        lines[3]
    );
    assert!(lines[3].contains("\"accepted\":false"), "{}", lines[3]);
    assert!(lines[4].contains("\"name\":\"mcpAnswer\""), "{}", lines[4]);
    assert!(lines[5].contains("\"snapshotId\":1"), "{}", lines[5]);
    assert!(lines[6].contains("\"parentSnapshotId\":1"), "{}", lines[6]);
    assert!(lines[6].contains("\"snapshotId\":2"), "{}", lines[6]);
    assert!(lines[7].contains("\"code\":-32602"), "{}", lines[7]);
    assert!(lines[8].contains("\"entries\":0"), "{}", lines[8]);
    assert!(
        lines[9].contains("\"authoritativeEdges\":2"),
        "{}",
        lines[9]
    );
    assert!(lines[10].contains("\"code\":-32001"), "{}", lines[10]);
    assert!(lines[10].contains("disabled"), "{}", lines[10]);
    assert!(lines[11].contains("\"result\":null"), "{}", lines[11]);

    // 13. Negative control: --trust-cone with empty dot-separated component must exit 2 (usage error).
    let bad_cone = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["replay", "--trust-cone", "Demo..B"])
        .arg(&bundle_path)
        .output()
        .expect("run bad trust-cone");
    assert_eq!(bad_cone.status.code(), Some(2), "{bad_cone:?}");
}

#[test]
fn fln_serve_mcp_content_length_framing_surrogates_and_mid_utf8_offset() {
    use fln_cli::mcp_server::{McpServerConfig, serve_mcp_with_streams};
    use std::io::Cursor;

    // 1. Content-Length framed request with non-BMP surrogate escape (\uD835\uDD4F = 𝕏)
    //    and mid-UTF-8 byte offset inside `∀` (3 bytes).
    let init = r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#;
    let goal = r#"{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"fln_goal_state","arguments":{"source":"-- \uD835\uDD4F\ntheorem u : \u2200 (P : Prop), P -> P := fun _ h => h\n","offset":20}}}"#;
    let shutdown = r#"{"jsonrpc":"2.0","id":3,"method":"shutdown","params":{}}"#;

    let mut wire = String::new();
    for msg in [init, goal, shutdown] {
        wire.push_str(&format!("Content-Length: {}\r\n\r\n{msg}", msg.len()));
    }
    let mut out = Vec::new();
    let outcome = serve_mcp_with_streams(
        Cursor::new(wire.as_bytes()),
        &mut out,
        McpServerConfig::default(),
    )
    .expect("serve Content-Length framed MCP");
    assert_eq!(outcome.requests_handled, 3);
    assert!(outcome.clean_shutdown);
    let out_str = String::from_utf8(out).expect("utf8 response");
    assert!(out_str.contains("Content-Length:"), "{out_str}");
    assert!(out_str.contains("\"snapshotId\":1"), "{out_str}");
    assert!(out_str.contains("\"result\":null"), "{out_str}");

    // 2. Adversarial framing: >MAX_HEADER_COUNT headers must fail closed with InvalidData.
    let mut spam_headers = String::new();
    for i in 0..70 {
        spam_headers.push_str(&format!("X-Spam-{i}: 1\r\n"));
    }
    spam_headers.push_str("\r\n");
    let mut out2 = Vec::new();
    let err = serve_mcp_with_streams(
        Cursor::new(spam_headers.as_bytes()),
        &mut out2,
        McpServerConfig::default(),
    )
    .expect_err("header flood must be rejected");
    assert_eq!(err.kind(), std::io::ErrorKind::InvalidData);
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
