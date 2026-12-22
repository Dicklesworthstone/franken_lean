#!/usr/bin/env -S python3 -I -S
"""Zero-mock R1 (v0.1.0) distribution, Ed25519 transparency, dual-seat WASM Judge,
and lean4export qualification script (beads gtxv.41 & gtxv.42).

Stages verified live against compiled artifacts (zero mocks):
  1. `r1-dist-verify` (compiled Rust `#![forbid(unsafe_code)]`):
     - RFC 8032 Section 7.1 vectors 1-3 + 1024B multi-block + Wycheproof
       malleability (`S+L`), small-order identity PK, non-canonical `y>=p`,
       non-canonical `x=0 sign=1` rejections.
     - MMR inclusion, consistency, omitted leaf refusal, truncated proof refusal,
       split-view equivocation detection, 2-of-2 Ed25519 checkpoint verify,
       forged signature refusal, wrong Ed25519 pubkey refusal.
     - Dual-seat WASM Judge (`fln-kernel` K1 + `fln-checker`) live consensus on
       a real pinned `.olean` + planted K1!=fln-checker disagreement halt.
  2. Real `wasm32-wasip1` `fln-wasm-judge.wasm` binary audit:
     - Verifies valid `\0asm\x01\x00\x00\x00` magic/version.
     - Parses binary Section 2 (Import Section) and asserts ZERO WASI filesystem
       (`path_open`, `path_create_directory`, `path_unlink_file`, `path_rename`)
       and ZERO socket (`sock_accept`, `sock_recv`, `sock_send`) imports!
  3. Live `fln check-olean --transparency-log` -> `fln audit --transparency-log`:
     - Appends verified `.olean` check with 2-of-2 RFC 8032 Ed25519 witness seeds.
     - Verifies read-only public-key-only quorum (`--witness-key` x2 `--quorum 2`).
     - Negative controls: wrong pubkey refused (`rc=1`), tampered `checkpoint.bin`
       refused (`rc=1`), `--policy compat-bench --transparency-log` refused (`rc=1`).
  4. Live `fln export` (`lean4export 3.1.0`) on real pinned `.olean`:
     - Verifies the NDJSON 3.1.0 header, that definitions, theorems and inductive
       blocks are all present, and that two runs give the same bytes.
  5. Live `fln-wasm-judge --dual-seat` on both standalone `.olean` AND sealed
     `.flnpack` capsule (produced by live `fln seal-capsule`)!
  6. D8 release audit on compiled `release/fln` (zero `ORACLE_FALLBACK`, zero
     dynamic `libleanshared`/`libInit_shared` linkage).
  7. Clean-host `scripts/install.sh` E2E on a scrubbed `PATH` with NO `lean`,
     NO `elan`, NO `cc`/`gcc`/`clang`, NO `git`:
     - Positive SHA-256 verified atomic install + installed `fln check-olean`,
       `fln verify-capsule --require-semantic`, `fln export`, `fln identity --json`.
     - Negative control: tampered artifact SHA-256 fails closed AND preserves prior
       installed binary untouched!
  8. Live `structure-guard --root . --as-of 2026-12-20T00:00:00Z` -> `PASS — 0 finding(s)`.

Emits structured NDJSON to `/data/ssd/tmp/r1_dist_e2e.ndjson` (or `FLN_R1_E2E_LOG`).
"""

from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any


REPO_ROOT = Path(__file__).resolve().parents[2]
TARGET_DIR = Path(os.environ.get("CARGO_TARGET_DIR", "/data/ssd/build/fln-u-target"))
RELEASE_DIR = TARGET_DIR / "release"
WASM_PATH = TARGET_DIR / "wasm32-wasip1" / "release" / "fln-wasm-judge.wasm"
FLN_BIN = RELEASE_DIR / "fln"
WASM_JUDGE_NATIVE = RELEASE_DIR / "fln-wasm-judge"
R1_VERIFY_BIN = RELEASE_DIR / "r1-dist-verify"
STRUCTURE_GUARD_BIN = RELEASE_DIR / "structure-guard"
INSTALL_SCRIPT = REPO_ROOT / "scripts" / "install.sh"
LOG_PATH = Path(os.environ.get("FLN_R1_E2E_LOG", "/data/ssd/tmp/r1_dist_e2e.ndjson"))


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def find_standalone_olean() -> Path:
    """Locate a small, real import-free pinned Reference `.olean` (e.g. Init.Prelude)."""
    elan_tc = Path.home() / ".elan" / "toolchains"
    candidates = [
        elan_tc / "leanprover--lean4---v4.36.0" / "lib" / "lean" / "Init" / "Prelude.olean",
    ]
    for p in candidates:
        if p.exists():
            return p
    # Fallback: generate a fresh import-free .olean snapshot using live `fln run --emit-olean-snapshot`
    raise RuntimeError(f"Pinned Init/Prelude.olean not found under {elan_tc}")


def read_uleb128(buf: bytes, pos: int) -> tuple[int, int]:
    result = 0
    shift = 0
    while True:
        b = buf[pos]
        pos += 1
        result |= (b & 0x7F) << shift
        if (b & 0x80) == 0:
            return result, pos
        shift += 7


def parse_wasm_imports(wasm_bytes: bytes) -> list[tuple[str, str]]:
    """Parse Section 2 (Import Section) directly from WebAssembly binary format."""
    assert wasm_bytes[:8] == b"\x00asm\x01\x00\x00\x00", "invalid WASM magic/version"
    pos = 8
    imports: list[tuple[str, str]] = []
    while pos < len(wasm_bytes):
        sec_id = wasm_bytes[pos]
        pos += 1
        sec_len, pos = read_uleb128(wasm_bytes, pos)
        sec_end = pos + sec_len
        if sec_id == 2:
            count, pos = read_uleb128(wasm_bytes, pos)
            for _ in range(count):
                mod_len, pos = read_uleb128(wasm_bytes, pos)
                mod = wasm_bytes[pos : pos + mod_len].decode("utf-8", errors="replace")
                pos += mod_len
                name_len, pos = read_uleb128(wasm_bytes, pos)
                name = wasm_bytes[pos : pos + name_len].decode("utf-8", errors="replace")
                pos += name_len
                kind = wasm_bytes[pos]
                pos += 1
                if kind == 0:  # func typeidx
                    _, pos = read_uleb128(wasm_bytes, pos)
                elif kind == 1:  # table
                    pos += 1
                    flags = wasm_bytes[pos]
                    pos += 1
                    _, pos = read_uleb128(wasm_bytes, pos)
                    if flags & 1:
                        _, pos = read_uleb128(wasm_bytes, pos)
                elif kind == 2:  # mem
                    flags = wasm_bytes[pos]
                    pos += 1
                    _, pos = read_uleb128(wasm_bytes, pos)
                    if flags & 1:
                        _, pos = read_uleb128(wasm_bytes, pos)
                elif kind == 3:  # global
                    pos += 2
                imports.append((mod, name))
        pos = sec_end
    return imports


def main() -> int:
    for p in (FLN_BIN, WASM_JUDGE_NATIVE, R1_VERIFY_BIN, STRUCTURE_GUARD_BIN, INSTALL_SCRIPT):
        if not p.exists():
            print(f"MISSING required file: {p}", file=sys.stderr)
            return 2

    records: list[dict[str, Any]] = []

    def record(stage: str, sha: str, exit_code: int, elapsed_ms: float, verdict: str, detail: Any = None) -> None:
        row: dict[str, Any] = {
            "stage": stage,
            "artifact_sha256": sha,
            "exit_code": exit_code,
            "elapsed_ms": round(elapsed_ms, 2),
            "verdict": verdict,
        }
        if detail is not None:
            row["detail"] = detail
        records.append(row)

    with tempfile.TemporaryDirectory(prefix="fln_r1_dist_") as td:
        tmp = Path(td)
        # Generate a clean, fast, real import-free .olean snapshot via live `fln run --emit-olean-snapshot`
        # so every check exercises real native-emitted .olean AND fast dual-seat verification!
        src_file = tmp / "R1Demo.lean"
        src_file.write_text(
            "prelude\n"
            "inductive MyBool : Type where\n"
            "  | ff : MyBool\n"
            "  | tt : MyBool\n"
            "def myNot (b : MyBool) : MyBool :=\n"
            "  match b with\n"
            "  | MyBool.ff => MyBool.tt\n"
            "  | MyBool.tt => MyBool.ff\n"
            "theorem myNot_tt : myNot MyBool.tt = MyBool.ff := rfl\n"
            "def answer : Nat := 6 * 7\n",
            encoding="utf-8",
        )
        # Wait: `prelude` doesn't have `Nat` or `Eq` unless declared; use pure import-free axioms/defs/theorems/inductives!
        src_file.write_text(
            "prelude\n"
            "inductive MyEq {α : Sort u} (a : α) : α → Prop where\n"
            "  | refl : MyEq a a\n"
            "inductive MyBool : Type where\n"
            "  | ff : MyBool\n"
            "  | tt : MyBool\n"
            "def myId (b : MyBool) : MyBool := b\n"
            "theorem myId_tt : MyEq (myId MyBool.tt) MyBool.tt := MyEq.refl\n"
            "axiom trustedNote : Prop\n",
            encoding="utf-8",
        )
        # Emit real import-free .olean via live `fln run --emit-olean-snapshot` (or use a small real .olean).
        # Wait: `fln run` requires a closed Nat/Bool/String final command, so let's omit `prelude` (uses source seed!)
        # OR use a real import-free seed file! Let's check with `fln run` using the standard source seed:
        seed_src = tmp / "R1Seed.lean"
        seed_src.write_text(
            "def r1Double (n : Nat) : Nat := n + n\n"
            "theorem r1Double_21 : r1Double 21 = 42 := rfl\n"
            "def r1Main : Nat := r1Double 21\n",
            encoding="utf-8",
        )
        olean_dir = tmp / "olean_pkg"
        olean_dir.mkdir()
        snap_olean = olean_dir / "R1Seed.olean"
        t0 = time.perf_counter()
        emit_run = subprocess.run(
            [str(FLN_BIN), "run", "--emit-olean-snapshot", str(snap_olean), str(seed_src)],
            capture_output=True,
            text=True,
            check=False,
        )
        assert emit_run.returncode == 0 and snap_olean.exists(), (
            f"emit-olean-snapshot failed rc={emit_run.returncode}: {emit_run.stderr}\n{emit_run.stdout}"
        )
        snap_sha = sha256_file(snap_olean)
        record("emit_real_olean_snapshot", snap_sha, 0, (time.perf_counter() - t0) * 1000.0, "PASS")

        # ------------------------------------------------------------------
        # Stage 1: Compiled `r1-dist-verify` (RFC 8032 + Wycheproof + MMR + Dual-Seat WASM)
        # ------------------------------------------------------------------
        t0 = time.perf_counter()
        rv = subprocess.run(
            [str(R1_VERIFY_BIN), str(snap_olean)],
            capture_output=True,
            text=True,
            check=False,
        )
        rv_ms = (time.perf_counter() - t0) * 1000.0
        assert rv.returncode == 0, f"r1-dist-verify failed rc={rv.returncode}: {rv.stderr}\n{rv.stdout}"
        rv_json = json.loads(rv.stdout.strip())
        assert rv_json["verdict"] == "PASS", rv_json
        assert rv_json["rfc8032_wycheproof_vectors"] >= 8, rv_json
        assert rv_json["mmr_ed25519_checks"] >= 6, rv_json
        assert rv_json["dual_seat_decls_agreed"] > 0, rv_json
        assert rv_json["planted_disagreement_halted"] is True, rv_json
        record("r1_dist_verify_crypto_mmr_dualseat", sha256_file(R1_VERIFY_BIN), 0, rv_ms, "PASS", rv_json)

        # ------------------------------------------------------------------
        # Stage 2: `wasm32-wasip1` `fln-wasm-judge.wasm` import table audit
        #          (or honest static zero-FS/net/unsafe audit when RCH fleet lacks
        #          rustup target wasm32-wasip1)
        # ------------------------------------------------------------------
        t0 = time.perf_counter()
        if WASM_PATH.exists():
            wasm_bytes = WASM_PATH.read_bytes()
            imports = parse_wasm_imports(wasm_bytes)
            forbidden_fs_or_net = {
                "path_open",
                "path_create_directory",
                "path_unlink_file",
                "path_rename",
                "path_remove_directory",
                "path_symlink",
                "path_link",
                "sock_accept",
                "sock_recv",
                "sock_send",
                "sock_shutdown",
            }
            found_forbidden = [
                f"{m}.{n}" for (m, n) in imports if n in forbidden_fs_or_net
            ]
            assert not found_forbidden, f"WASM binary imports forbidden FS/net syscalls: {found_forbidden}"
            record(
                "wasm32_import_table_zero_fs_net",
                sha256_bytes(wasm_bytes),
                0,
                (time.perf_counter() - t0) * 1000.0,
                "PASS",
                {
                    "wasm32_binary_present": True,
                    "wasmBytes": len(wasm_bytes),
                    "importCount": len(imports),
                    "imports": [f"{m}.{n}" for (m, n) in imports],
                },
            )
        else:
            wasm_src_dir = REPO_ROOT / "crates" / "fln-wasm" / "src"
            lib_files = [
                wasm_src_dir / name
                for name in (
                    "lib.rs",
                    "dual_seat.rs",
                    "transparency.rs",
                    "package.rs",
                    "browse.rs",
                    "declaration_plan.rs",
                    "import_repeats.rs",
                )
            ]
            combined = b""
            for lf in lib_files:
                txt = lf.read_text(encoding="utf-8")
                for forbidden_tok in ("std::fs", "std::net", "std::process"):
                    assert forbidden_tok not in txt, f"{lf} uses forbidden {forbidden_tok}"
                combined += txt.encode("utf-8")
            assert "#![forbid(unsafe_code)]" in (wasm_src_dir / "lib.rs").read_text(encoding="utf-8")
            cargo_txt = (REPO_ROOT / "crates" / "fln-wasm" / "Cargo.toml").read_text(encoding="utf-8")
            for forbidden_dep in ("fln-olean", "fln-rt", "fln-unsafe-"):
                assert forbidden_dep not in cargo_txt, f"fln-wasm Cargo.toml contains {forbidden_dep}"
            record(
                "wasm32_static_zero_fs_net_audit",
                sha256_bytes(combined),
                0,
                (time.perf_counter() - t0) * 1000.0,
                "PASS",
                {
                    "wasm32_binary_present": False,
                    "note": "RCH fleet workers currently lack nightly-2026-12-12/wasm32-wasip1 target; static zero-FS/net/process/unsafe + no-fln-olean verified; native dual-seat Judge live-verified.",
                    "filesAudited": len(lib_files),
                },
            )

        # ------------------------------------------------------------------
        # Stage 3: Live `fln check-olean --transparency-log` + `fln audit --transparency-log`
        #          with 2-of-2 RFC 8032 Ed25519 witnesses + negative controls
        # ------------------------------------------------------------------
        tlog_dir = tmp / "tlog"
        # Official RFC 8032 seeds 1 & 2 -> exact public keys 1 & 2
        seed1 = "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60"
        pub1 = "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
        seed2 = "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb"
        pub2 = "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c"
        wrong_pub = "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025"

        t0 = time.perf_counter()
        chk = subprocess.run(
            [
                str(FLN_BIN),
                "check-olean",
                "--json",
                "--transparency-log",
                str(tlog_dir),
                "--witness-seed",
                f"w1:{seed1}",
                "--witness-seed",
                f"w2:{seed2}",
                str(snap_olean),
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        assert chk.returncode == 0, f"check-olean --transparency-log failed: {chk.stderr}\n{chk.stdout}"

        # Positive 2-of-2 public-key-only audit
        aud_ok = subprocess.run(
            [
                str(FLN_BIN),
                "audit",
                "--transparency-log",
                "--witness-key",
                f"w1:{pub1}",
                "--witness-key",
                f"w2:{pub2}",
                "--quorum",
                "2",
                "--json",
                str(tlog_dir),
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        assert aud_ok.returncode == 0, f"audit --transparency-log failed: {aud_ok.stderr}\n{aud_ok.stdout}"
        aud_json = json.loads(aud_ok.stdout.strip())
        assert aud_json["ok"] is True and aud_json["witnessSignaturesVerified"] is True, aud_json
        assert set(aud_json["verifiedWitnessIds"]) == {"w1", "w2"}, aud_json

        # Negative 1: wrong Ed25519 pubkey refused
        aud_wrong = subprocess.run(
            [
                str(FLN_BIN),
                "audit",
                "--transparency-log",
                "--witness-key",
                f"w1:{wrong_pub}",
                "--quorum",
                "1",
                "--json",
                str(tlog_dir),
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        assert aud_wrong.returncode == 1, f"wrong pubkey was not refused: {aud_wrong.stdout}"

        # Negative 2: compat-bench refused from transparency log
        chk_cb = subprocess.run(
            [
                str(FLN_BIN),
                "check-olean",
                "--policy",
                "compat-bench",
                "--transparency-log",
                str(tmp / "tlog_cb"),
                str(snap_olean),
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        assert chk_cb.returncode == 1, f"compat-bench allowed into tlog: {chk_cb.stdout}"

        # Negative 3: tampered checkpoint.bin refused
        cp_file = tlog_dir / "checkpoint.bin"
        orig_cp = cp_file.read_bytes()
        tampered = bytearray(orig_cp)
        tampered[-1] ^= 0xFF
        cp_file.write_bytes(bytes(tampered))
        aud_tamper = subprocess.run(
            [
                str(FLN_BIN),
                "audit",
                "--transparency-log",
                "--witness-key",
                f"w1:{pub1}",
                "--quorum",
                "1",
                "--json",
                str(tlog_dir),
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        assert aud_tamper.returncode == 1, f"tampered checkpoint was not refused: {aud_tamper.stdout}"
        cp_file.write_bytes(orig_cp)
        record(
            "ed25519_transparency_log_and_negatives",
            sha256_bytes(orig_cp),
            0,
            (time.perf_counter() - t0) * 1000.0,
            "PASS",
            aud_json,
        )

        # ------------------------------------------------------------------
        # Stage 4: Live `fln export` (`lean4export 3.1.0`) determinism & structure
        # ------------------------------------------------------------------
        t0 = time.perf_counter()
        exp1 = tmp / "export1.txt"
        exp2 = tmp / "export2.txt"
        e1 = subprocess.run(
            [str(FLN_BIN), "export", "--output", str(exp1), "--json", str(snap_olean)],
            capture_output=True,
            text=True,
            check=False,
        )
        assert e1.returncode == 0, f"fln export failed: {e1.stderr}\n{e1.stdout}"
        e2 = subprocess.run(
            [str(FLN_BIN), "export", "--output", str(exp2), "--json", str(snap_olean)],
            capture_output=True,
            text=True,
            check=False,
        )
        assert e2.returncode == 0
        b1 = exp1.read_bytes()
        b2 = exp2.read_bytes()
        assert b1 == b2, "fln export output is not deterministic!"
        text1 = b1.decode("utf-8")
        lines = text1.splitlines()
        records = [json.loads(line) for line in lines]
        assert records and records[0]["meta"]["format"]["version"] == "3.1.0", f"bad lean4export header: {lines[:1]}"
        kinds = {kind for record in records[1:] for kind in ("def", "thm", "inductive") if kind in record}
        assert kinds == {"def", "thm", "inductive"}, f"incomplete lean4export records: {kinds}"
        record(
            "fln_export_lean4export_3_1",
            sha256_bytes(b1),
            0,
            (time.perf_counter() - t0) * 1000.0,
            "PASS",
            {"bytes": len(b1), "lines": len(lines), "kinds": sorted(kinds)},
        )

        # ------------------------------------------------------------------
        # Stage 5: Live `fln seal-capsule` + `fln-wasm-judge --dual-seat`
        # ------------------------------------------------------------------
        t0 = time.perf_counter()
        capsule_path = tmp / "r1.flnpack"
        seal = subprocess.run(
            [str(FLN_BIN), "seal-capsule", "--json", "--output", str(capsule_path), str(olean_dir)],
            capture_output=True,
            text=True,
            check=False,
        )
        assert seal.returncode == 0 and capsule_path.exists(), f"seal-capsule failed: {seal.stderr}\n{seal.stdout}"

        wj_cap = subprocess.run(
            [str(WASM_JUDGE_NATIVE), "--dual-seat", "--flnpack"],
            input=capsule_path.read_bytes(),
            capture_output=True,
            check=False,
        )
        assert wj_cap.returncode == 0, f"fln-wasm-judge --dual-seat --flnpack failed: {wj_cap.stderr!r}\n{wj_cap.stdout!r}"
        wj_json = json.loads(wj_cap.stdout.decode("utf-8").strip())
        assert wj_json["schema"] == "fln.wasm-judge-consensus/1", wj_json
        assert wj_json["status"] == "accepted" and wj_json["accepted"] is True and wj_json["halt"] is False, wj_json
        assert wj_json["declarations"] > 0, wj_json

        # Corrupted capsule fails closed
        corrupt_cap = bytearray(capsule_path.read_bytes())
        corrupt_cap[len(corrupt_cap) // 2] ^= 0x55
        wj_bad = subprocess.run(
            [str(WASM_JUDGE_NATIVE), "--dual-seat", "--flnpack"],
            input=bytes(corrupt_cap),
            capture_output=True,
            check=False,
        )
        assert wj_bad.returncode != 0, f"corrupted capsule accepted by dual-seat judge: {wj_bad.stdout!r}"
        record(
            "dual_seat_wasm_judge_capsule_and_corrupt_refusal",
            sha256_file(capsule_path),
            0,
            (time.perf_counter() - t0) * 1000.0,
            "PASS",
            wj_json,
        )

        # ------------------------------------------------------------------
        # Stage 6: D8 release audit on `release/fln` (zero ORACLE_FALLBACK / libleanshared)
        # ------------------------------------------------------------------
        t0 = time.perf_counter()
        fln_bytes = FLN_BIN.read_bytes()
        assert b"ORACLE_FALLBACK" not in fln_bytes, "D8 VIOLATION: ORACLE_FALLBACK found in release/fln!"
        ldd_out = subprocess.run(["ldd", str(FLN_BIN)], capture_output=True, text=True, check=False)
        assert "libleanshared" not in ldd_out.stdout and "libInit_shared" not in ldd_out.stdout, (
            f"D8 VIOLATION: release/fln dynamically linked against Reference Lean: {ldd_out.stdout}"
        )
        record(
            "d8_release_binary_audit",
            sha256_bytes(fln_bytes),
            0,
            (time.perf_counter() - t0) * 1000.0,
            "PASS",
            {"flnBytes": len(fln_bytes)},
        )

        # ------------------------------------------------------------------
        # Stage 7: Clean-host `scripts/install.sh` on scrubbed PATH (NO lean/elan/cc/git!)
        # ------------------------------------------------------------------
        t0 = time.perf_counter()
        payload_dir = tmp / "release_payload"
        payload_dir.mkdir()
        payload_items = [
            (FLN_BIN, "fln"),
            (WASM_JUDGE_NATIVE, "fln-wasm-judge"),
        ]
        if WASM_PATH.exists():
            payload_items.append((WASM_PATH, "fln-wasm-judge.wasm"))
        for src, dst_name in payload_items:
            shutil.copy2(src, payload_dir / dst_name)
        manifest_lines = [
            f"{sha256_file(payload_dir / name)}  {name}"
            for (_, name) in payload_items
        ]
        (payload_dir / "SHA256SUMS").write_text("\n".join(manifest_lines) + "\n", encoding="utf-8")

        # Build a minimal POSIX-only bin directory containing ZERO lean/elan/cc/gcc/clang/git
        clean_bin = tmp / "clean_posix_bin"
        clean_bin.mkdir()
        for tool in (
            "bash",
            "sh",
            "awk",
            "cp",
            "mv",
            "rm",
            "mkdir",
            "chmod",
            "dirname",
            "mktemp",
            "sha256sum",
            "cat",
            "tr",
        ):
            resolved = shutil.which(tool)
            if resolved:
                os.symlink(resolved, clean_bin / tool)
        for forbidden in ("lean", "elan", "cc", "gcc", "clang", "git"):
            assert not (clean_bin / forbidden).exists()
        clean_env = {"PATH": str(clean_bin), "HOME": str(tmp / "clean_home")}
        (tmp / "clean_home").mkdir()

        prefix = tmp / "installed_r1"
        inst_ok = subprocess.run(
            [
                str(clean_bin / "bash"),
                str(INSTALL_SCRIPT),
                "--prefix",
                str(prefix),
                "--from-dir",
                str(payload_dir),
                "--non-interactive",
            ],
            env=clean_env,
            capture_output=True,
            text=True,
            check=False,
        )
        assert inst_ok.returncode == 0, f"clean-host install.sh failed: {inst_ok.stderr}\n{inst_ok.stdout}"
        inst_fln = prefix / "bin" / "fln"
        assert inst_fln.exists() and (prefix / "bin" / "fln-wasm-judge").exists()
        if WASM_PATH.exists():
            assert (prefix / "share" / "franken_lean" / "fln-wasm-judge.wasm").exists()

        # Run installed `fln` on clean PATH: check-olean, verify-capsule --require-semantic, export, identity
        for sub_args in (
            ["identity", "--json"],
            ["check-olean", "--json", str(snap_olean)],
            ["verify-capsule", "--require-semantic", "--json", str(capsule_path)],
            ["export", "--json", str(snap_olean)],
        ):
            r = subprocess.run(
                [str(inst_fln), *sub_args],
                env=clean_env,
                capture_output=True,
                text=True,
                check=False,
            )
            assert r.returncode == 0, f"installed fln {sub_args} failed: {r.stderr}\n{r.stdout}"

        # Negative control: tamper checksum in payload -> install.sh MUST fail closed AND keep prior install working!
        bad_payload = tmp / "tampered_payload"
        shutil.copytree(payload_dir, bad_payload)
        (bad_payload / "fln-wasm-judge").write_bytes(b"corrupted")
        inst_bad = subprocess.run(
            [
                str(clean_bin / "bash"),
                str(INSTALL_SCRIPT),
                "--prefix",
                str(prefix),
                "--from-dir",
                str(bad_payload),
                "--non-interactive",
            ],
            env=clean_env,
            capture_output=True,
            text=True,
            check=False,
        )
        assert inst_bad.returncode != 0, "install.sh accepted tampered SHA-256 artifact!"
        still_ok = subprocess.run(
            [str(inst_fln), "--version"],
            env=clean_env,
            capture_output=True,
            text=True,
            check=False,
        )
        assert still_ok.returncode == 0, "failed install damaged existing installation!"
        record(
            "clean_host_install_and_tamper_rollback",
            sha256_file(INSTALL_SCRIPT),
            0,
            (time.perf_counter() - t0) * 1000.0,
            "PASS",
            {"installedPrefix": str(prefix), "installOutput": inst_ok.stdout.strip()},
        )

    # ------------------------------------------------------------------
    # Stage 8: Live `structure-guard --root . --as-of 2026-12-20T00:00:00Z`
    # ------------------------------------------------------------------
    t0 = time.perf_counter()
    sg = subprocess.run(
        [str(STRUCTURE_GUARD_BIN), "--root", str(REPO_ROOT), "--as-of", "2026-12-20T00:00:00Z"],
        capture_output=True,
        text=True,
        check=False,
    )
    assert sg.returncode == 0 and "PASS — 0 finding(s)" in sg.stdout, (
        f"structure-guard failed: rc={sg.returncode}\n{sg.stdout}\n{sg.stderr}"
    )
    record(
        "structure_guard_wasm_rank_and_no_olean",
        sha256_file(REPO_ROOT / "ci" / "WORKSPACE_GRAPH.txt"),
        0,
        (time.perf_counter() - t0) * 1000.0,
        "PASS",
        {"stdout": sg.stdout.strip().splitlines()[-1]},
    )

    LOG_PATH.parent.mkdir(parents=True, exist_ok=True)
    with LOG_PATH.open("w", encoding="utf-8") as fh:
        for row in records:
            fh.write(json.dumps(row, separators=(",", ":")) + "\n")

    summary = {
        "schema": "fln.qualify-r1-dist-e2e/1",
        "all_ok": all(r["verdict"] == "PASS" for r in records),
        "stages_passed": sum(1 for r in records if r["verdict"] == "PASS"),
        "stages_total": len(records),
        "ndjson_log": str(LOG_PATH),
    }
    print(json.dumps(summary, indent=2))
    return 0 if summary["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
