#!/usr/bin/env -S python3 -I -S
"""Zero-mock live E2E verification for Lantern LSP + Envoy MCP (beads gtxv.29 / gtxv.30).

Exercises compiled release binaries directly (no mocks, no stubs):
  1. `lantern-verify`: 1,000-burst DPOR cancellation storm, all 10 $/lean/rpc
     procedures, all 24 semantic token kinds, Tropical (min,+) PG-L envelope,
     Lyapunov admission shedding, <10ms crash-only microreboot, lock-free Escrow
     RSS tokens, and compile-time LSP session typestates.
  2. Live `fln serve-lsp --record-session` + `fln replay --server-session --json`.
  3. Live `fln serve-mcp --listen 127.0.0.1:0` (read-only default):
     - 11-tool inventory, non-stubbed `fln_goal_state` with real hypotheses,
       100-branch `fln_fork_snapshot` + `fln_apply_tactic` proof search with
       sibling isolation, `fln_eval` on Golem, `fln_get_certificate`,
       `fln_orchestrate_mission` (disjoint commit + colliding rollback),
       and default-off `fln_write_file` refusal.
  4. Live `fln serve-mcp --listen 127.0.0.1:0 --allow-write-tools`:
     - Path traversal refusal, wrong SHA-256 precondition refusal, and atomic
       create/update writes with idempotency keys.
  5. Live `fln serve-mcp` over stdio pipes (regression check).
  6. Live `structure-guard --root . --as-of 2026-12-20T00:00:00Z`.

Emits structured NDJSON to `/data/ssd/tmp/lantern_envoy_e2e.ndjson` (or
`FLN_E2E_LOG_PATH`) with all required gtxv.30 fields.
"""

from __future__ import annotations

import hashlib
import http.client
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any


REPO_ROOT = Path(__file__).resolve().parents[2]
TARGET_DIR = Path(os.environ.get("CARGO_TARGET_DIR", "/data/ssd/build/fln-u-target"))
RELEASE_DIR = TARGET_DIR / "release"
FLN_BIN = RELEASE_DIR / "fln"
LANTERN_VERIFY_BIN = RELEASE_DIR / "lantern-verify"
STRUCTURE_GUARD_BIN = RELEASE_DIR / "structure-guard"
LOG_PATH = Path(
    os.environ.get("FLN_E2E_LOG_PATH", "/data/ssd/tmp/lantern_envoy_e2e.ndjson")
)


def read_rss_kib(pid: int) -> int:
    try:
        for line in Path(f"/proc/{pid}/status").read_text(encoding="utf-8").splitlines():
            if line.startswith("VmRSS:"):
                parts = line.split()
                if len(parts) >= 2:
                    return int(parts[1])
    except OSError:
        pass
    return 0


def percentile(values: list[float], pct: float) -> float:
    if not values:
        return 0.0
    ordered = sorted(values)
    idx = min(len(ordered) - 1, max(0, int(round((pct / 100.0) * (len(ordered) - 1)))))
    return round(ordered[idx], 3)


def lsp_frame(payload: dict[str, Any]) -> bytes:
    body = json.dumps(payload, separators=(",", ":")).encode("utf-8")
    return f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body


def parse_lsp_frames(raw: bytes) -> list[dict[str, Any]]:
    frames: list[dict[str, Any]] = []
    pos = 0
    while pos < len(raw):
        sep = raw.find(b"\r\n\r\n", pos)
        if sep < 0:
            break
        headers = raw[pos:sep].decode("ascii", errors="replace")
        m = re.search(r"Content-Length:\s*(\d+)", headers, re.IGNORECASE)
        if not m:
            break
        length = int(m.group(1))
        body_start = sep + 4
        body_end = body_start + length
        if body_end > len(raw):
            break
        try:
            frames.append(json.loads(raw[body_start:body_end].decode("utf-8")))
        except json.JSONDecodeError:
            pass
        pos = body_end
    return frames


class HttpMcpClient:
    def __init__(
        self,
        workspace_root: Path,
        allow_write_tools: bool = False,
    ) -> None:
        cmd = [
            str(FLN_BIN),
            "serve-mcp",
            "--listen",
            "127.0.0.1:0",
            "--workspace-root",
            str(workspace_root),
        ]
        if allow_write_tools:
            cmd.append("--allow-write-tools")
        self.proc = subprocess.Popen(
            cmd,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        assert self.proc.stderr is not None
        banner_line = self.proc.stderr.readline().strip()
        if not banner_line:
            rc = self.proc.poll()
            raise RuntimeError(f"fln serve-mcp --listen failed to start (rc={rc})")
        banner = json.loads(banner_line)
        listen_addr = banner["listen"]
        host, port_s = listen_addr.rsplit(":", 1)
        self.host = host
        self.port = int(port_s)
        self.banner = banner
        self._req_id = 0

    def health(self) -> tuple[int, dict[str, Any]]:
        conn = http.client.HTTPConnection(self.host, self.port, timeout=15)
        try:
            conn.request("GET", "/health")
            resp = conn.getresponse()
            body = resp.read().decode("utf-8")
            return resp.status, json.loads(body)
        finally:
            conn.close()

    def rpc(self, method: str, params: dict[str, Any] | None = None) -> tuple[dict[str, Any], float]:
        self._req_id += 1
        req: dict[str, Any] = {
            "jsonrpc": "2.0",
            "id": self._req_id,
            "method": method,
        }
        if params is not None:
            req["params"] = params
        body = json.dumps(req, separators=(",", ":")).encode("utf-8")
        t0 = time.perf_counter()
        conn = http.client.HTTPConnection(self.host, self.port, timeout=30)
        try:
            conn.request(
                "POST",
                "/mcp",
                body=body,
                headers={"Content-Type": "application/json"},
            )
            resp = conn.getresponse()
            raw = resp.read().decode("utf-8")
            elapsed_ms = (time.perf_counter() - t0) * 1000.0
            if resp.status != 200:
                raise RuntimeError(f"HTTP {resp.status} from /mcp: {raw}")
            return json.loads(raw), elapsed_ms
        finally:
            conn.close()

    def tool_call(self, name: str, arguments: dict[str, Any]) -> tuple[dict[str, Any], float]:
        return self.rpc("tools/call", {"name": name, "arguments": arguments})

    def shutdown(self) -> int:
        try:
            conn = http.client.HTTPConnection(self.host, self.port, timeout=10)
            conn.request("POST", "/shutdown", body=b"")
            resp = conn.getresponse()
            resp.read()
            conn.close()
        except OSError:
            pass
        try:
            return self.proc.wait(timeout=10)
        except subprocess.TimeoutExpired:
            self.proc.kill()
            return self.proc.wait(timeout=5)


def tool_error_obj(resp: dict[str, Any]) -> dict[str, Any] | None:
    if "error" in resp:
        return resp["error"]
    res = resp.get("result") or {}
    if res.get("isError"):
        content = res.get("content") or []
        if content and content[0].get("type") == "text":
            parsed = json.loads(content[0]["text"])
            if "error" in parsed:
                return parsed["error"]
            return parsed
        return {"message": "tool error"}
    return None


def unwrap_tool_envelope(resp: dict[str, Any]) -> dict[str, Any]:
    err = tool_error_obj(resp)
    if err is not None:
        raise AssertionError(f"unexpected tool error: {err}")
    content = resp["result"]["content"]
    assert content and content[0]["type"] == "text", f"bad tool content: {resp}"
    env = json.loads(content[0]["text"])
    if "data" in env and "payload" not in env:
        env["payload"] = env["data"]
    return env


def main() -> int:
    for bin_path in (FLN_BIN, LANTERN_VERIFY_BIN, STRUCTURE_GUARD_BIN):
        if not bin_path.exists():
            print(f"MISSING binary: {bin_path}", file=sys.stderr)
            return 2

    records: list[dict[str, Any]] = []
    checks: list[dict[str, Any]] = []
    lantern_metrics: dict[str, Any] = {}

    def emit(
        *,
        client: str,
        op: str,
        snapshot_id: int | None = None,
        branch_depth: int = 0,
        latencies_ms: list[float] | None = None,
        rss_kib: int = 0,
        verdict: str = "PASS",
        detail: dict[str, Any] | None = None,
    ) -> None:
        lats = latencies_ms or []
        row: dict[str, Any] = {
            "client": client,
            "op": op,
            "snapshot_id": snapshot_id,
            "branch_depth": branch_depth,
            "p50_ms": percentile(lats, 50.0),
            "p95_ms": percentile(lats, 95.0),
            "p99_ms": percentile(lats, 99.0),
            "rss_kib": rss_kib,
            "envelope_bound_ms": lantern_metrics.get("envelope_bound_ms", 0.0),
            "lyapunov_shed_count": lantern_metrics.get("lyapunov_shed_count", 0),
            "microreboot_ms": lantern_metrics.get("microreboot_ms", 0.0),
            "escrow_denials": lantern_metrics.get("escrow_denials", 0),
            "session_typestate_checked": lantern_metrics.get(
                "session_typestate_checked", False
            ),
            "verdict": verdict,
        }
        if detail:
            row["detail"] = detail
        records.append(row)
        checks.append({"op": op, "verdict": verdict})

    # ------------------------------------------------------------------
    # 1. Compiled Lantern self-verifier (1,000-burst DPOR + 10 RPCs + 24 tokens
    #    + Tropical PG-L + Lyapunov + Microreboot + Escrow + Typestates)
    # ------------------------------------------------------------------
    t0 = time.perf_counter()
    lv = subprocess.run(
        [str(LANTERN_VERIFY_BIN)],
        capture_output=True,
        text=True,
        check=False,
    )
    lv_ms = (time.perf_counter() - t0) * 1000.0
    assert lv.returncode == 0, f"lantern-verify failed rc={lv.returncode}: {lv.stderr}\n{lv.stdout}"
    lv_json = json.loads(lv.stdout.strip())
    assert lv_json["verdict"] == "PASS", lv_json
    assert lv_json["burst_frames"] == 1000, lv_json
    assert lv_json["stale_diagnostics"] == 0, lv_json
    assert lv_json["rpc_procedures_verified"] == 10, lv_json
    assert lv_json["semantic_token_kinds"] == 24, lv_json
    assert lv_json["envelope_bound_ms"] <= 400.0, lv_json
    assert lv_json["lyapunov_shed_count"] > 0, lv_json
    assert lv_json["microreboot_ms"] < 10.0, lv_json
    assert lv_json["escrow_denials"] >= 1, lv_json
    assert lv_json["session_typestate_checked"] is True, lv_json
    lantern_metrics = lv_json
    emit(
        client="lantern-verify",
        op="dpor_1000_burst_and_10_rpc_and_24_tokens_and_controls",
        latencies_ms=[lv_ms],
        verdict="PASS",
        detail=lv_json,
    )

    # ------------------------------------------------------------------
    # 2. Live `fln serve-lsp --record-session` -> `fln replay --server-session --json`
    # ------------------------------------------------------------------
    with tempfile.TemporaryDirectory(prefix="fln_g5_lsp_") as td:
        rec_path = Path(td) / "session.lsp"
        uri = f"file://{td}/Demo.lean"
        v1_src = "theorem demo (P : Prop) (h : P) : P := by\n  sorry\n"
        v2_src = "theorem demo (P : Prop) (h : P) : P := by\n  exact h\n"
        frames_in = b"".join(
            [
                lsp_frame(
                    {
                        "jsonrpc": "2.0",
                        "id": 1,
                        "method": "initialize",
                        "params": {"processId": None, "rootUri": None, "capabilities": {}},
                    }
                ),
                lsp_frame({"jsonrpc": "2.0", "method": "initialized", "params": {}}),
                lsp_frame(
                    {
                        "jsonrpc": "2.0",
                        "method": "textDocument/didOpen",
                        "params": {
                            "textDocument": {
                                "uri": uri,
                                "languageId": "lean4",
                                "version": 1,
                                "text": v1_src,
                            }
                        },
                    }
                ),
                lsp_frame(
                    {
                        "jsonrpc": "2.0",
                        "id": 2,
                        "method": "$/lean/plainGoal",
                        "params": {
                            "textDocument": {"uri": uri},
                            "position": {"line": 1, "character": 2},
                        },
                    }
                ),
                lsp_frame(
                    {
                        "jsonrpc": "2.0",
                        "method": "textDocument/didChange",
                        "params": {
                            "textDocument": {"uri": uri, "version": 2},
                            "contentChanges": [{"text": v2_src}],
                        },
                    }
                ),
                lsp_frame(
                    {
                        "jsonrpc": "2.0",
                        "id": 3,
                        "method": "textDocument/semanticTokens/full",
                        "params": {"textDocument": {"uri": uri}},
                    }
                ),
                lsp_frame({"jsonrpc": "2.0", "id": 4, "method": "shutdown", "params": None}),
                lsp_frame({"jsonrpc": "2.0", "method": "exit", "params": None}),
            ]
        )
        t0 = time.perf_counter()
        lsp_run = subprocess.run(
            [str(FLN_BIN), "serve-lsp", "--record-session", str(rec_path)],
            input=frames_in,
            capture_output=True,
            check=False,
        )
        lsp_ms = (time.perf_counter() - t0) * 1000.0
        assert lsp_run.returncode == 0, f"serve-lsp failed rc={lsp_run.returncode}: {lsp_run.stderr!r}"
        assert rec_path.exists() and rec_path.stat().st_size == len(frames_in), (
            f"session recording mismatch: {rec_path.stat().st_size if rec_path.exists() else 'missing'} vs {len(frames_in)}"
        )
        out_frames = parse_lsp_frames(lsp_run.stdout)
        init_resp = next((f for f in out_frames if f.get("id") == 1), None)
        assert init_resp is not None and "result" in init_resp, out_frames
        tok_types = (
            init_resp["result"]["capabilities"]["semanticTokensProvider"]["legend"][
                "tokenTypes"
            ]
        )
        assert len(tok_types) == 24, f"expected 24 semantic token kinds, got {len(tok_types)}"

        t1 = time.perf_counter()
        rep = subprocess.run(
            [str(FLN_BIN), "replay", "--server-session", str(rec_path), "--json"],
            capture_output=True,
            text=True,
            check=False,
        )
        rep_ms = (time.perf_counter() - t1) * 1000.0
        assert rep.returncode == 0, f"replay --server-session failed: {rep.stderr}\n{rep.stdout}"
        rep_json = json.loads(rep.stdout.strip())
        assert rep_json["schema"] == "fln.replay.server-session/1", rep_json
        assert rep_json["outcome"] == "replayed", rep_json
        assert rep_json["clean"] is True, rep_json
        assert rep_json["staleDiagnostics"] == 0, rep_json
        assert rep_json["framesOut"] >= 4, rep_json
        emit(
            client="fln-serve-lsp",
            op="record_and_replay_server_session",
            latencies_ms=[lsp_ms, rep_ms],
            verdict="PASS",
            detail={
                "recordedBytes": len(frames_in),
                "semanticTokenKindsAdvertised": len(tok_types),
                "replay": rep_json,
            },
        )

    # ------------------------------------------------------------------
    # 3. Live `fln serve-mcp --listen 127.0.0.1:0` (Read-Only Default):
    #    11 tools, non-stubbed fln_goal_state, 100-branch proof search,
    #    fln_eval, fln_get_certificate, fln_orchestrate_mission, write refusal
    # ------------------------------------------------------------------
    with tempfile.TemporaryDirectory(prefix="fln_g5_mcp_ro_") as td:
        ws = Path(td)
        client = HttpMcpClient(ws, allow_write_tools=False)
        try:
            status, health = client.health()
            assert status == 200 and health["status"] == "ok" and health["tools"] == 11, (
                status,
                health,
            )

            tools_resp, tools_ms = client.rpc("tools/list", {})
            tool_names = [t["name"] for t in tools_resp["result"]["tools"]]
            expected_tools = {
                "fln_check_source",
                "fln_goal_state",
                "fln_fork_snapshot",
                "fln_apply_tactic",
                "fln_eval",
                "fln_get_certificate",
                "fln_search_lemmas",
                "fln_ledger_stats",
                "fln_replay_trace",
                "fln_orchestrate_mission",
                "fln_write_file",
            }
            assert set(tool_names) == expected_tools, f"tool mismatch: {tool_names}"
            emit(
                client="envoy-http-ro",
                op="tools_list_11",
                latencies_ms=[tools_ms],
                rss_kib=read_rss_kib(client.proc.pid),
                verdict="PASS",
                detail={"tools": tool_names},
            )

            # 3a. Non-stubbed fln_goal_state (real non-Sort 0 target + hypotheses!)
            proof_src = "theorem envoyGoal (P : Prop) (h : P) : P := by\n  sorry\n"
            sorry_offset = proof_src.index("sorry")
            gs_resp, gs_ms = client.tool_call(
                "fln_goal_state",
                {"source": proof_src, "offset": sorry_offset},
            )
            gs_env = unwrap_tool_envelope(gs_resp)
            gs_payload = gs_env["payload"]
            root_snap_id = gs_payload["snapshotId"]
            assert gs_payload["goals"], f"expected live goal at sorry: {gs_payload}"
            sgoals = gs_payload["structuredGoals"]
            assert sgoals, f"expected structuredGoals: {gs_payload}"
            assert sgoals[0]["target"] == "P", f"expected target P, got {sgoals[0]}"
            hyp_names = [h["name"] for h in sgoals[0]["hypotheses"]]
            assert "P" in hyp_names and "h" in hyp_names, (
                f"expected hypotheses P and h (non-stub guard!), got {sgoals[0]}"
            )
            emit(
                client="envoy-http-ro",
                op="fln_goal_state_non_stubbed",
                snapshot_id=root_snap_id,
                branch_depth=0,
                latencies_ms=[gs_ms],
                rss_kib=read_rss_kib(client.proc.pid),
                verdict="PASS",
                detail={"structuredGoals": sgoals},
            )

            # 3b. 100-branch O(1) proof search via fln_fork_snapshot
            fork_lats: list[float] = []
            branch_ids: list[int] = []
            for idx in range(100):
                fk_resp, fk_ms = client.tool_call(
                    "fln_fork_snapshot",
                    {
                        "snapshot_id": root_snap_id,
                        "tag": f"branch-{idx}",
                        "idempotency_key": f"fork-100-{idx}",
                    },
                )
                fk_env = unwrap_tool_envelope(fk_resp)
                branch_ids.append(fk_env["payload"]["snapshotId"])
                fork_lats.append(fk_ms)
            assert len(set(branch_ids)) == 100, "expected 100 distinct snapshot IDs"
            rss_after_100 = read_rss_kib(client.proc.pid)
            emit(
                client="envoy-http-ro",
                op="fln_fork_snapshot_100_branches",
                snapshot_id=branch_ids[-1],
                branch_depth=1,
                latencies_ms=fork_lats,
                rss_kib=rss_after_100,
                verdict="PASS",
                detail={"branches": 100, "firstId": branch_ids[0], "lastId": branch_ids[-1]},
            )

            # 3c. Negative tactic on branch #41 (must refuse cleanly, zero sibling damage)
            bad_resp, bad_ms = client.tool_call(
                "fln_apply_tactic",
                {
                    "snapshot_id": branch_ids[41],
                    "tactic": "exact nonexistent_proof_term",
                    "idempotency_key": "tactic-bad-41",
                },
            )
            bad_err = tool_error_obj(bad_resp)
            assert bad_err is not None, f"expected bad tactic refusal, got {bad_resp}"

            # 3d. Solving tactic on branch #42 -> Verified kernel receipt!
            solve_resp, solve_ms = client.tool_call(
                "fln_apply_tactic",
                {
                    "snapshot_id": branch_ids[42],
                    "tactic": "exact h",
                    "idempotency_key": "tactic-solve-42",
                },
            )
            solve_env = unwrap_tool_envelope(solve_resp)
            solve_payload = solve_env["payload"]
            assert solve_payload["status"] == "solved", solve_payload
            assert solve_payload["dataGrade"] == "Verified", solve_payload
            assert len(solve_payload["receiptSha256"]) == 64, solve_payload
            solved_snap_id = solve_payload["snapshotId"]

            # 3e. Sibling branch #43 remains untouched and solves independently!
            sib_resp, sib_ms = client.tool_call(
                "fln_apply_tactic",
                {
                    "snapshot_id": branch_ids[43],
                    "tactic": "exact h",
                    "idempotency_key": "tactic-solve-43",
                },
            )
            sib_payload = unwrap_tool_envelope(sib_resp)["payload"]
            assert sib_payload["status"] == "solved", sib_payload
            emit(
                client="envoy-http-ro",
                op="fln_apply_tactic_solve_and_sibling_isolation",
                snapshot_id=solved_snap_id,
                branch_depth=2,
                latencies_ms=[bad_ms, solve_ms, sib_ms],
                rss_kib=read_rss_kib(client.proc.pid),
                verdict="PASS",
                detail={
                    "solvedBranch42": solved_snap_id,
                    "receiptSha256": solve_payload["receiptSha256"],
                    "siblingBranch43Solved": sib_payload["snapshotId"],
                },
            )

            # 3f. Real fln_eval on Golem VM
            eval_resp, eval_ms = client.tool_call(
                "fln_eval",
                {
                    "source": "def answer : Nat := 6 * 7\n",
                    "expression": "answer",
                },
            )
            eval_payload = unwrap_tool_envelope(eval_resp)["payload"]
            assert eval_payload["value"] == "42", eval_payload
            assert eval_payload["engine"] == "golem", eval_payload
            assert eval_payload["dataGrade"] == "Verified", eval_payload
            emit(
                client="envoy-http-ro",
                op="fln_eval_golem",
                latencies_ms=[eval_ms],
                rss_kib=read_rss_kib(client.proc.pid),
                verdict="PASS",
                detail=eval_payload,
            )

            # 3g. Real fln_get_certificate on solved snapshot #42
            cert_resp, cert_ms = client.tool_call(
                "fln_get_certificate",
                {"snapshot_id": solved_snap_id},
            )
            cert_payload = unwrap_tool_envelope(cert_resp)["payload"]
            assert cert_payload["dataGrade"] == "Verified", cert_payload
            assert len(cert_payload["certificateSha256"]) == 64, cert_payload
            assert "envoyGoal" in cert_payload["declarations"], cert_payload
            emit(
                client="envoy-http-ro",
                op="fln_get_certificate",
                snapshot_id=solved_snap_id,
                branch_depth=2,
                latencies_ms=[cert_ms],
                rss_kib=read_rss_kib(client.proc.pid),
                verdict="PASS",
                detail=cert_payload,
            )

            # 3h. Multi-agent MissionCoordinator orchestration (disjoint commit + conflict rollback)
            ok_mission_resp, m_ok_ms = client.tool_call(
                "fln_orchestrate_mission",
                {
                    "mission_id": "mission-disjoint-1",
                    "base_snapshot_id": root_snap_id,
                    "agents": [
                        {
                            "agent_id": "agent-alpha",
                            "impact_region": ["Demo.lemmaA"],
                            "target_declaration": "Demo.lemmaA",
                            "proof_body": "rfl",
                        },
                        {
                            "agent_id": "agent-beta",
                            "impact_region": ["Demo.lemmaB"],
                            "target_declaration": "Demo.lemmaB",
                            "proof_body": "rfl",
                        },
                    ],
                },
            )
            m_ok = unwrap_tool_envelope(ok_mission_resp)["payload"]
            assert m_ok["outcome"] == "success", m_ok
            assert m_ok["acceptedReceipts"] == 2, m_ok
            assert m_ok["committedSnapshotId"] is not None, m_ok

            bad_mission_resp, m_bad_ms = client.tool_call(
                "fln_orchestrate_mission",
                {
                    "mission_id": "mission-conflict-1",
                    "base_snapshot_id": root_snap_id,
                    "agents": [
                        {
                            "agent_id": "agent-alpha",
                            "impact_region": ["Demo.shared", "Demo.a"],
                            "target_declaration": "Demo.a",
                            "writes_extensions": ["simp"],
                            "proof_body": "rfl",
                        },
                        {
                            "agent_id": "agent-beta",
                            "impact_region": ["Demo.shared", "Demo.b"],
                            "target_declaration": "Demo.b",
                            "writes_extensions": ["simp"],
                            "proof_body": "rfl",
                        },
                    ],
                },
            )
            m_bad_err = tool_error_obj(bad_mission_resp)
            assert m_bad_err is not None and "conflict" in m_bad_err.get("message", "").lower(), (
                f"expected overlapping-region conflict refusal: {bad_mission_resp}"
            )
            # Also exercise disjoint-region colliding-extension rollback inside execute_and_merge
            ext_conflict_resp, m_ext_ms = client.tool_call(
                "fln_orchestrate_mission",
                {
                    "mission_id": "mission-ext-conflict-1",
                    "base_snapshot_id": root_snap_id,
                    "agents": [
                        {
                            "agent_id": "agent-alpha",
                            "impact_region": ["Demo.extA"],
                            "target_declaration": "Demo.extA",
                            "writes_extensions": ["simp"],
                            "proof_body": "rfl",
                        },
                        {
                            "agent_id": "agent-beta",
                            "impact_region": ["Demo.extB"],
                            "target_declaration": "Demo.extB",
                            "writes_extensions": ["simp"],
                            "proof_body": "rfl",
                        },
                    ],
                },
            )
            m_ext = unwrap_tool_envelope(ext_conflict_resp)["payload"]
            assert m_ext["outcome"] == "conflict", m_ext
            assert m_ext["committedSnapshotId"] is None, m_ext
            assert m_ext["finalEnvRoot"] == m_ext["rollbackRoot"], m_ext
            emit(
                client="envoy-http-ro",
                op="fln_orchestrate_mission_commit_and_rollback",
                snapshot_id=m_ok["committedSnapshotId"],
                branch_depth=1,
                latencies_ms=[m_ok_ms, m_bad_ms, m_ext_ms],
                rss_kib=read_rss_kib(client.proc.pid),
                verdict="PASS",
                detail={"disjoint": m_ok, "regionConflict": m_bad_err, "extensionConflict": m_ext},
            )

            # 3i. Default read-only write refusal (-32001)
            ro_write_resp, ro_w_ms = client.tool_call(
                "fln_write_file",
                {
                    "path": "ShouldNotExist.lean",
                    "content": "def nope : Nat := 1\n",
                    "expected_sha256": "EMPTY",
                    "idempotency_key": "ro-refuse-1",
                },
            )
            ro_err = tool_error_obj(ro_write_resp)
            assert ro_err is not None and ro_err.get("code") == -32001, ro_write_resp
            assert not (ws / "ShouldNotExist.lean").exists()
            emit(
                client="envoy-http-ro",
                op="fln_write_file_default_off_refusal",
                latencies_ms=[ro_w_ms],
                rss_kib=read_rss_kib(client.proc.pid),
                verdict="PASS",
                detail={"error": ro_err},
            )
        finally:
            rc = client.shutdown()
            assert rc == 0, f"HTTP RO server did not exit cleanly: rc={rc}"

    # ------------------------------------------------------------------
    # 4. Live `fln serve-mcp --listen 127.0.0.1:0 --allow-write-tools`:
    #    traversal refusal, wrong SHA-256 refusal, atomic create + update
    # ------------------------------------------------------------------
    with tempfile.TemporaryDirectory(prefix="fln_g5_mcp_rw_") as td:
        ws = Path(td)
        client = HttpMcpClient(ws, allow_write_tools=True)
        try:
            # 4a. Traversal refused
            trav_resp, t_ms = client.tool_call(
                "fln_write_file",
                {
                    "path": "../escaped.lean",
                    "content": "def bad : Nat := 0\n",
                    "expected_sha256": "EMPTY",
                    "idempotency_key": "rw-trav-1",
                },
            )
            assert tool_error_obj(trav_resp) is not None, f"expected traversal refusal: {trav_resp}"
            assert not (ws.parent / "escaped.lean").exists()

            # 4b. Atomic create with EMPTY precondition
            v1_body = "def guardedVal : Nat := 100\n"
            create_resp, c_ms = client.tool_call(
                "fln_write_file",
                {
                    "path": "Guarded.lean",
                    "content": v1_body,
                    "expected_sha256": "EMPTY",
                    "idempotency_key": "rw-create-1",
                },
            )
            c_payload = unwrap_tool_envelope(create_resp)["payload"]
            expected_v1_sha = hashlib.sha256(v1_body.encode("utf-8")).hexdigest()
            assert c_payload["written"] is True, c_payload
            assert c_payload["afterSha256"] == expected_v1_sha, c_payload
            assert (ws / "Guarded.lean").read_text(encoding="utf-8") == v1_body

            # 4c. Wrong SHA-256 precondition refused (file untouched!)
            stale_resp, s_ms = client.tool_call(
                "fln_write_file",
                {
                    "path": "Guarded.lean",
                    "content": "def clobber : Nat := 999\n",
                    "expected_sha256": "0" * 64,
                    "idempotency_key": "rw-stale-1",
                },
            )
            assert tool_error_obj(stale_resp) is not None, f"expected wrong-sha refusal: {stale_resp}"
            assert (ws / "Guarded.lean").read_text(encoding="utf-8") == v1_body

            # 4d. Atomic update with exact prior SHA-256 precondition
            v2_body = "def guardedVal : Nat := 200\n"
            upd_resp, u_ms = client.tool_call(
                "fln_write_file",
                {
                    "path": "Guarded.lean",
                    "content": v2_body,
                    "expected_sha256": expected_v1_sha,
                    "idempotency_key": "rw-update-1",
                },
            )
            u_payload = unwrap_tool_envelope(upd_resp)["payload"]
            assert u_payload["written"] is True, u_payload
            assert u_payload["beforeSha256"] == expected_v1_sha, u_payload
            assert (ws / "Guarded.lean").read_text(encoding="utf-8") == v2_body
            emit(
                client="envoy-http-rw",
                op="fln_write_file_guarded_atomic_and_negatives",
                latencies_ms=[t_ms, c_ms, s_ms, u_ms],
                rss_kib=read_rss_kib(client.proc.pid),
                verdict="PASS",
                detail={"created": c_payload, "updated": u_payload},
            )
        finally:
            rc = client.shutdown()
            assert rc == 0, f"HTTP RW server did not exit cleanly: rc={rc}"

    # ------------------------------------------------------------------
    # 5. Live `fln serve-mcp` over stdio pipes (regression check)
    # ------------------------------------------------------------------
    stdio_in = (
        json.dumps(
            {
                "jsonrpc": "2.0",
                "id": 1,
                "method": "initialize",
                "params": {
                    "protocolVersion": "2024-11-05",
                    "capabilities": {},
                    "clientInfo": {"name": "qualify-g5", "version": "1"},
                },
            }
        )
        + "\n"
        + json.dumps({"jsonrpc": "2.0", "method": "notifications/initialized"})
        + "\n"
        + json.dumps({"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}})
        + "\n"
        + json.dumps(
            {
                "jsonrpc": "2.0",
                "id": 3,
                "method": "tools/call",
                "params": {
                    "name": "fln_eval",
                    "arguments": {
                        "source": "def stdioVal : Nat := 19 + 23\n",
                        "expression": "stdioVal",
                    },
                },
            }
        )
        + "\n"
    )
    t0 = time.perf_counter()
    stdio_run = subprocess.run(
        [str(FLN_BIN), "serve-mcp"],
        input=stdio_in,
        capture_output=True,
        text=True,
        check=False,
    )
    stdio_ms = (time.perf_counter() - t0) * 1000.0
    assert stdio_run.returncode == 0, f"stdio serve-mcp failed: {stdio_run.stderr}"
    stdio_lines = [
        json.loads(line)
        for line in stdio_run.stdout.splitlines()
        if line.strip().startswith("{")
    ]
    stdio_tools = next(r for r in stdio_lines if r.get("id") == 2)
    assert len(stdio_tools["result"]["tools"]) == 11, stdio_tools
    stdio_eval = unwrap_tool_envelope(next(r for r in stdio_lines if r.get("id") == 3))
    assert stdio_eval["payload"]["value"] == "42", stdio_eval
    emit(
        client="envoy-stdio",
        op="stdio_11_tools_and_golem_eval",
        latencies_ms=[stdio_ms],
        verdict="PASS",
        detail={"toolCount": 11, "eval": stdio_eval["payload"]},
    )

    # ------------------------------------------------------------------
    # 6. Live `structure-guard --root . --as-of 2026-12-20T00:00:00Z`
    # ------------------------------------------------------------------
    t0 = time.perf_counter()
    sg = subprocess.run(
        [
            str(STRUCTURE_GUARD_BIN),
            "--root",
            str(REPO_ROOT),
            "--as-of",
            "2026-12-20T00:00:00Z",
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    sg_ms = (time.perf_counter() - t0) * 1000.0
    assert sg.returncode == 0 and "PASS — 0 finding(s)" in sg.stdout, (
        f"structure-guard failed: rc={sg.returncode}\n{sg.stdout}\n{sg.stderr}"
    )
    emit(
        client="structure-guard",
        op="workspace_invariants_and_rank_law",
        latencies_ms=[sg_ms],
        verdict="PASS",
        detail={"stdout": sg.stdout.strip().splitlines()[-1]},
    )

    # Write structured NDJSON log
    LOG_PATH.parent.mkdir(parents=True, exist_ok=True)
    with LOG_PATH.open("w", encoding="utf-8") as fh:
        for row in records:
            fh.write(json.dumps(row, separators=(",", ":")) + "\n")

    summary = {
        "schema": "fln.qualify-g5-daemon-envoy-e2e/1",
        "all_ok": all(c["verdict"] == "PASS" for c in checks),
        "checks_passed": sum(1 for c in checks if c["verdict"] == "PASS"),
        "checks_total": len(checks),
        "ndjson_log": str(LOG_PATH),
        "lantern_verify": lantern_metrics,
    }
    print(json.dumps(summary, indent=2))
    return 0 if summary["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
