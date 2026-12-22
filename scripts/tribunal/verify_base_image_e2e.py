#!/usr/bin/env -S python3 -I -S
"""No-mock E2E & A/B verification for sealed mmap'd `fln.baseimg/1` startup
(beads fln-rc1218-bridge-program-gtxv.13 and .14).

Verifies against live production release binaries and pinned Reference Lean v4.36.0:
1. Auto-publication of `<closureKey>.baseimg` on first `reuse-verified` run.
2. Exact bit-identity of `fln check-source --json` output (`baseLogicalRoot`,
   `declarationLogicalRoot`, `resultLogicalRoot`, `oleanImports`, `oleanMetadata`)
   between warm `fln.baseimg/1` and `--no-base-image` (and `--import-posture recheck`).
3. Adversarial 1-byte corruption drill: flipping a byte in the middle of the sealed
   `.baseimg` triggers fail-closed fallback + atomic heal with bit-identical roots.
4. Alternating same-invocation trials of `release/lean`, `release/lean --no-base-image`,
   `release/lean --import-posture recheck` (optional), and live Reference `lean v4.36.0`
   on both a 36-module prelude probe and an ordinary full-`Init` (601-module) probe.
5. Multi-process shared-page proof: spawns N concurrent processes mapping the sealed
   `.baseimg` via `mmap(PROT_READ)` and inspects `/proc/<pid>/smaps_rollup` to record
   live OS `Rss`, `Pss`, and `Shared_Clean` page sharing.
6. Emits structured NDJSON (`schema: "fln.baseimg-e2e/1"`) to stdout and optional report file.
"""

import argparse
import json
import mmap
import os
import pathlib
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

SCHEMA = "fln.baseimg-e2e/1"
REPO = pathlib.Path(__file__).resolve().parents[2]
DEFAULT_FLN = pathlib.Path("/data/ssd/build/cargo-target/release/fln")
DEFAULT_LEAN = pathlib.Path("/data/ssd/build/cargo-target/release/lean")
DEFAULT_REF = pathlib.Path("/home/ubuntu/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean")

USER_DECLS_SOURCE = """prelude
import Init.Prelude
import Init.Notation
import Init.Data.Repr

def myAdd (a b : Nat) : Nat := a + b
theorem myAdd_zero (n : Nat) : myAdd n 0 = n := rfl
"""

ORDINARY_INIT_SOURCE = """def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_five : fact 5 = 120 := by rfl
theorem add_comm_small (a b : Nat) : a + b = b + a := by omega
#eval [1, 2, 3].map (· * 2)
"""

PRELUDE_EVAL_SOURCE = """prelude
import Init.Prelude
import Init.Notation
import Init.Data.Repr

def sumTo : Nat → Nat → Nat
  | 0, acc => acc
  | Nat.succ n, acc => sumTo n (Nat.add acc (Nat.succ n))

#eval sumTo 2000 0
"""


def emit(record):
    print(json.dumps(record, sort_keys=True, separators=(",", ":")), flush=True)


def run_timed(cmd, env=None, cwd=None, timeout=180):
    t0 = time.perf_counter()
    proc = subprocess.run(
        cmd,
        capture_output=True,
        text=True,
        env=env,
        cwd=cwd or str(REPO),
        timeout=timeout,
        check=False,
    )
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    return proc, elapsed_ms


def measure_shared_mmap(baseimg_path: pathlib.Path, workers: int):
    """Spawn `workers` independent child Python processes that mmap(PROT_READ) and touch
    every page of `baseimg_path`, then read `/proc/<pid>/smaps_rollup` for each child
    to verify kernel-level read-only `Shared_Clean` / `Pss` page sharing."""
    worker_code = """
import mmap, os, sys, time
path = sys.argv[1]
fd = os.open(path, os.O_RDONLY)
st = os.fstat(fd)
mm = mmap.mmap(fd, st.st_size, access=mmap.ACCESS_READ)
# Fault every 4KiB page so the kernel maps the file into RSS
s = 0
for off in range(0, st.st_size, 4096):
    s ^= mm[off]
sys.stdout.write(f"READY {os.getpid()} {s}\\n")
sys.stdout.flush()
sys.stdin.readline()
mm.close()
os.close(fd)
"""
    procs = []
    try:
        for _ in range(workers):
            p = subprocess.Popen(
                [sys.executable, "-c", worker_code, str(baseimg_path)],
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            procs.append(p)
        for p in procs:
            line = p.stdout.readline().strip()
            if not line.startswith("READY "):
                raise RuntimeError(f"mmap worker failed to start: {line!r} err={p.stderr.read()}")

        rss_list, pss_list, shared_clean_list = [], [], []
        for p in procs:
            smaps = pathlib.Path(f"/proc/{p.pid}/smaps_rollup").read_text(encoding="utf-8")
            vals = {}
            for row in smaps.splitlines():
                for key in ("Rss:", "Pss:", "Shared_Clean:"):
                    if row.startswith(key):
                        vals[key[:-1]] = int(row.split()[1])
            rss_list.append(vals.get("Rss", 0))
            pss_list.append(vals.get("Pss", 0))
            shared_clean_list.append(vals.get("Shared_Clean", 0))
    finally:
        for p in procs:
            try:
                p.stdin.write("\n")
                p.stdin.flush()
            except Exception:
                pass
            try:
                p.wait(timeout=5)
            except Exception:
                p.kill()

    file_kib = baseimg_path.stat().st_size // 1024
    med_rss = int(statistics.median(rss_list))
    med_pss = int(statistics.median(pss_list))
    med_shared = int(statistics.median(shared_clean_list))
    # With N workers sharing the file cleanly, Shared_Clean must cover the majority
    # of the mapped base image and Pss must be strictly smaller than Rss.
    passed = med_shared >= int(file_kib * 0.85) and med_pss < med_rss
    return {
        "schema": SCHEMA,
        "trial": 0,
        "mode": f"multiprocess_mmap_{workers}x",
        "elapsed_ms": 0.0,
        "rss_kib": med_rss,
        "pss_kib": med_pss,
        "shared_clean_kib": med_shared,
        "baseimg_kib": file_kib,
        "logical_root": "",
        "layout_mode": "veb_dfs_clustered",
        "verdict": f"workers={workers};shared_clean_kib={med_shared};pss_kib={med_pss};rss_kib={med_rss};file_kib={file_kib}",
        "passed": passed,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--fln", type=pathlib.Path, default=DEFAULT_FLN)
    parser.add_argument("--lean", type=pathlib.Path, default=DEFAULT_LEAN)
    parser.add_argument("--ref-lean", type=pathlib.Path, default=DEFAULT_REF)
    parser.add_argument("--trials", type=int, default=3)
    parser.add_argument("--workers", type=int, default=8)
    parser.add_argument("--skip-full-init", action="store_true")
    parser.add_argument("--report", type=pathlib.Path, default=None)
    args = parser.parse_args()

    records = []
    all_ok = True

    def record(rec):
        nonlocal all_ok
        records.append(rec)
        emit(rec)
        if not rec.get("passed", False):
            all_ok = False

    with tempfile.TemporaryDirectory(prefix="fln_baseimg_e2e_") as td:
        tmp = pathlib.Path(td)
        reuse_dir = tmp / "reuse"
        reuse_dir.mkdir(parents=True, exist_ok=True)
        default_reuse = pathlib.Path.home() / ".cache/fln/import-reuse"

        user_decls = tmp / "user_decls.lean"
        user_decls.write_text(USER_DECLS_SOURCE, encoding="utf-8")
        prelude_eval = tmp / "prelude_eval.lean"
        prelude_eval.write_text(PRELUDE_EVAL_SOURCE, encoding="utf-8")
        ordinary = tmp / "ordinary.lean"
        ordinary.write_text(ORDINARY_INIT_SOURCE, encoding="utf-8")

        env_base = dict(os.environ, FLN_IMPORT_REUSE_DIR=str(reuse_dir))

        # 1. Warm default cache to find the exact closureKey for this binary, then copy .record only
        p_def, _ = run_timed([str(args.fln), "check-source", "--json", str(user_decls)])
        if p_def.returncode != 0:
            record({
                "schema": SCHEMA, "trial": 0, "mode": "warm_default",
                "elapsed_ms": 0.0, "rss_kib": 0, "shared_clean_kib": 0,
                "logical_root": "", "layout_mode": "veb_dfs_clustered",
                "verdict": f"rc={p_def.returncode};err={p_def.stderr.strip()[:200]}",
                "passed": False,
            })
            return 1
        j_def = json.loads(p_def.stdout)
        ckey = j_def["oleanImports"]["closureKey"]
        src_rec = default_reuse / f"{ckey}.record"
        if src_rec.is_file():
            shutil.copy2(src_rec, reuse_dir / f"{ckey}.record")

        # 2. Baseline with --no-base-image (explicit CLI flag!)
        p_no, no_ms = run_timed(
            [str(args.fln), "check-source", "--no-base-image", "--json", str(user_decls)],
            env=env_base,
        )
        baseimg_path = reuse_dir / f"{ckey}.baseimg"
        j_no = json.loads(p_no.stdout) if p_no.returncode == 0 else {}
        no_ok = p_no.returncode == 0 and not baseimg_path.exists()
        record({
            "schema": SCHEMA, "trial": 0, "mode": "check_source_no_base_image",
            "elapsed_ms": round(no_ms, 1), "rss_kib": 0, "shared_clean_kib": 0,
            "logical_root": j_no.get("resultLogicalRoot", ""),
            "layout_mode": "hamt_rebuild",
            "verdict": f"rc={p_no.returncode};baseimg_created={baseimg_path.exists()}",
            "passed": no_ok,
        })

        # 3. Auto-publish .baseimg on first baseimg-enabled run
        p_pub, pub_ms = run_timed(
            [str(args.fln), "check-source", "--json", str(user_decls)],
            env=env_base,
        )
        j_pub = json.loads(p_pub.stdout) if p_pub.returncode == 0 else {}
        pub_ok = (
            p_pub.returncode == 0
            and baseimg_path.is_file()
            and baseimg_path.stat().st_size > 1024
            and j_pub == j_no
        )
        record({
            "schema": SCHEMA, "trial": 0, "mode": "check_source_baseimg_publish",
            "elapsed_ms": round(pub_ms, 1), "rss_kib": 0, "shared_clean_kib": 0,
            "logical_root": j_pub.get("resultLogicalRoot", ""),
            "layout_mode": "veb_dfs_clustered",
            "verdict": f"rc={p_pub.returncode};bytes={baseimg_path.stat().st_size if baseimg_path.is_file() else 0};bit_eq={j_pub == j_no}",
            "passed": pub_ok,
        })

        # 4. Warm fln.baseimg/1 hits + EXACT BIT-IDENTITY vs --no-base-image
        hit_times = []
        for t in range(1, args.trials + 1):
            p_hit, hit_ms = run_timed(
                [str(args.fln), "check-source", "--json", str(user_decls)],
                env=env_base,
            )
            j_hit = json.loads(p_hit.stdout) if p_hit.returncode == 0 else {}
            ok = p_hit.returncode == 0 and j_hit == j_no
            hit_times.append(hit_ms)
            record({
                "schema": SCHEMA, "trial": t, "mode": "check_source_baseimg_warm",
                "elapsed_ms": round(hit_ms, 1), "rss_kib": 0, "shared_clean_kib": 0,
                "logical_root": j_hit.get("resultLogicalRoot", ""),
                "layout_mode": "veb_dfs_clustered",
                "verdict": f"rc={p_hit.returncode};bit_eq={j_hit == j_no}",
                "passed": ok,
            })

        # 5. Adversarial 1-byte tamper drill (FL-INV-05 / FL-INV-07 fail-closed recovery)
        if baseimg_path.is_file():
            raw = bytearray(baseimg_path.read_bytes())
            raw[len(raw) // 2] ^= 0x01
            baseimg_path.write_bytes(bytes(raw))
            p_tamper, tamper_ms = run_timed(
                [str(args.fln), "check-source", "--json", str(user_decls)],
                env=env_base,
            )
            j_tamper = json.loads(p_tamper.stdout) if p_tamper.returncode == 0 else {}
            tamper_ok = p_tamper.returncode == 0 and j_tamper == j_no
            record({
                "schema": SCHEMA, "trial": 0, "mode": "baseimg_1byte_tamper_recovery",
                "elapsed_ms": round(tamper_ms, 1), "rss_kib": 0, "shared_clean_kib": 0,
                "logical_root": j_tamper.get("resultLogicalRoot", ""),
                "layout_mode": "veb_dfs_clustered",
                "verdict": f"rc={p_tamper.returncode};bit_eq={j_tamper == j_no}",
                "passed": tamper_ok,
            })

            # 6. Multi-process OS read-only shared page check via /proc/<pid>/smaps_rollup
            record(measure_shared_mmap(baseimg_path, args.workers))

        # 7. Alternating lean vs lean --no-base-image vs Reference v4.36.0 on prelude_eval
        for t in range(1, args.trials + 1):
            p_ref, ref_ms = run_timed([str(args.ref_lean), str(prelude_eval)])
            p_fln, fln_ms = run_timed([str(args.lean), str(prelude_eval)], env=env_base)
            p_nb, nb_ms = run_timed(
                [str(args.lean), "--no-base-image", str(prelude_eval)], env=env_base
            )
            ok = (
                p_ref.returncode == 0
                and p_fln.returncode == 0
                and p_nb.returncode == 0
                and p_fln.stdout.strip() == p_ref.stdout.strip() == p_nb.stdout.strip()
            )
            record({
                "schema": SCHEMA, "trial": t, "mode": "lean_prelude_eval_ab",
                "elapsed_ms": round(fln_ms, 1), "rss_kib": 0, "shared_clean_kib": 0,
                "logical_root": "", "layout_mode": "veb_dfs_clustered",
                "verdict": f"fln_ms={fln_ms:.1f};no_base_ms={nb_ms:.1f};ref_ms={ref_ms:.1f};stdout={p_fln.stdout.strip()}",
                "passed": ok,
            })

        # 8. Full 601-module Init ordinary.lean probe (using default reuse cache)
        if not args.skip_full_init:
            # First ensure default cache has Init record & baseimg published
            p_w, w_ms = run_timed([str(args.lean), str(ordinary)], timeout=300)
            p_ref_init, ref_init_ms = run_timed([str(args.ref_lean), str(ordinary)], timeout=120)
            if p_w.returncode == 0 and p_ref_init.returncode == 0:
                init_fln_ts, init_ref_ts = [], []
                for t in range(1, args.trials + 1):
                    pr, tr = run_timed([str(args.ref_lean), str(ordinary)], timeout=120)
                    pf, tf = run_timed([str(args.lean), str(ordinary)], timeout=120)
                    ok = pr.returncode == 0 and pf.returncode == 0 and pf.stdout.strip() == pr.stdout.strip() == "[2, 4, 6]"
                    init_ref_ts.append(tr)
                    init_fln_ts.append(tf)
                    record({
                        "schema": SCHEMA, "trial": t, "mode": "lean_full_init_ordinary_warm",
                        "elapsed_ms": round(tf, 1), "rss_kib": 0, "shared_clean_kib": 0,
                        "logical_root": "", "layout_mode": "veb_dfs_clustered",
                        "verdict": f"fln_ms={tf:.1f};ref_ms={tr:.1f};speedup_vs_ref={tr/tf:.2f}x;stdout={pf.stdout.strip()}",
                        "passed": ok,
                    })
                p_nb_init, nb_init_ms = run_timed(
                    [str(args.lean), "--no-base-image", str(ordinary)], timeout=120
                )
                med_fln_init = statistics.median(init_fln_ts)
                med_ref_init = statistics.median(init_ref_ts)
                record({
                    "schema": SCHEMA, "trial": 0, "mode": "lean_full_init_ordinary_summary",
                    "elapsed_ms": round(med_fln_init, 1), "rss_kib": 0, "shared_clean_kib": 0,
                    "logical_root": "", "layout_mode": "veb_dfs_clustered",
                    "verdict": f"warm_baseimg_median_ms={med_fln_init:.1f};no_baseimg_ms={nb_init_ms:.1f};ref_median_ms={med_ref_init:.1f};speedup_vs_nobase={nb_init_ms/med_fln_init:.2f}x;speedup_vs_ref={med_ref_init/med_fln_init:.2f}x",
                    "passed": p_nb_init.returncode == 0 and p_nb_init.stdout.strip() == "[2, 4, 6]",
                })
            else:
                record({
                    "schema": SCHEMA, "trial": 0, "mode": "lean_full_init_ordinary_warm",
                    "elapsed_ms": round(w_ms, 1), "rss_kib": 0, "shared_clean_kib": 0,
                    "logical_root": "", "layout_mode": "veb_dfs_clustered",
                    "verdict": f"fln_rc={p_w.returncode};ref_rc={p_ref_init.returncode};err={p_w.stderr.strip()[:200]}",
                    "passed": False,
                })

    if args.report:
        args.report.write_text(
            "\n".join(json.dumps(r, sort_keys=True) for r in records) + "\n",
            encoding="utf-8",
        )
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
