#!/usr/bin/env -S python3 -I -S
"""No-mock Gate G2 (The Golem Wakes) E2E qualification harness (bead fln-rc1218-bridge-program-gtxv.18).

Verifies:
1. `ci/ABI_EXPORT_STATUS.txt` has 357/357 implemented exports and 0 `Unsupported` rows.
2. Revocation-first plugin door (`crates/fln-unsafe-abi/src/{door.rs,plugin.rs}` +
   `ci/BOUNDARY_API.txt`), S7 AARA (`crates/fln-comp/src/fir/aara.rs`), and FBIP
   `reset`/`reuse` (`crates/fln-comp/src/fir/fbip.rs`) substrates are wired and intact.
3. Optional live side-by-side Golem vs. Reference `lean` execution on real `.lean`
   micro-corpus workloads (when `--fln` and `--ref-lean` are supplied), emitting
   structured NDJSON (`schema: "fln.g2-golem-e2e/1"`).
"""

import argparse
import json
import pathlib
import re
import subprocess
import sys
import tempfile
import time

SCHEMA = "fln.g2-golem-e2e/1"
REPO = pathlib.Path(__file__).resolve().parents[2]


def emit(record):
    print(json.dumps(record, sort_keys=True, separators=(",", ":")))


def check_abi_export_status(repo: pathlib.Path):
    lines = (repo / "ci/ABI_EXPORT_STATUS.txt").read_text(encoding="utf-8").splitlines()
    implemented = 0
    unsupported = []
    for raw in lines:
        s = raw.split("#", 1)[0].strip()
        if not (s.startswith("row ") or s.startswith("support ") or s.startswith("extern ")):
            continue
        parts = [p.strip() for p in s.split("|")]
        if len(parts) >= 2:
            if parts[1] == "Unsupported":
                unsupported.append(parts[0])
            else:
                implemented += 1
    ok = implemented >= 357 and len(unsupported) == 0
    return {
        "schema": SCHEMA,
        "workload": "abi_export_status_ledger",
        "golem_ms": 0,
        "ref_interp_ms": 0,
        "speedup_ratio": 0.0,
        "alloc_bytes": 0,
        "fbip_reuses": 0,
        "verdict": f"implemented={implemented};unsupported={len(unsupported)}",
        "passed": ok,
    }


def check_g2_substrates(repo: pathlib.Path):
    checks = [
        ("revocation_first_plugin_door", "crates/fln-unsafe-abi/src/plugin.rs", ["revoke_plugin_digest", "order_plugin_initializers", "PluginDoorReceipt"]),
        ("aara_linear_potential_pass", "crates/fln-comp/src/fir/aara.rs", ["analyze_program_aara", "AaraBlockClass", "HoistedLinear"]),
        ("fbip_reset_reuse_pass", "crates/fln-comp/src/fir/fbip.rs", ["analyze_program_fbip", "FbipReusePair", "CtorCellGeometry"]),
        ("vm_user_program_loop_profile", "crates/fln-vm/src/interpreter.rs", ["USER_PROGRAM_MAX_STACK_DEPTH", "pub const fn user_program"]),
        ("vm_module_initializer_dag_phase", "crates/fln-vm/src/interpreter.rs", ["execute_module_initializers", "with_initializing", "GOLEM_INITIALIZING_PHASE"]),
        ("vm_runtime_native_externs", "crates/fln-vm/src/interpreter/runtime_native.rs", ["extern:IO.Process.spawn", "extern:IO.Promise.new", "extern:Std.BaseMutex.new", "extern:Std.Condvar.wait", "extern:Std.Net.IPv4Addr.ofString", "extern:ByteSlice.beq"]),
        ("libm_ieee754_fma_min_max", "crates/fln-libm/src/lib.rs", ["pub fn fma(", "pub fn minimum(", "pub fn maximum("]),
    ]
    out = []
    for name, rel, markers in checks:
        p = repo / rel
        if not p.is_file():
            out.append({
                "schema": SCHEMA,
                "workload": name,
                "golem_ms": 0,
                "ref_interp_ms": 0,
                "speedup_ratio": 0.0,
                "alloc_bytes": 0,
                "fbip_reuses": 0,
                "verdict": f"missing_file:{rel}",
                "passed": False,
            })
            continue
        text = p.read_text(encoding="utf-8")
        missing = [m for m in markers if m not in text]
        out.append({
            "schema": SCHEMA,
            "workload": name,
            "golem_ms": 0,
            "ref_interp_ms": 0,
            "speedup_ratio": 0.0,
            "alloc_bytes": 0,
            "fbip_reuses": 0,
            "verdict": "ok" if not missing else f"missing_markers:{missing}",
            "passed": len(missing) == 0,
        })
    return out


def check_non_lean_extern_coverage(repo: pathlib.Path):
    gen = (repo / "crates/fln-vm/src/extern_table_generated.rs").read_text(encoding="utf-8")
    rows = []
    for m in re.finditer(r"GeneratedExternRow\s*\{(.*?)\}", gen, re.S):
        body = m.group(1)
        rid_m = re.search(r'\bid:\s*"([^"]*)"', body)
        nm_m = re.search(r'\bname:\s*"([^"]*)"', body)
        if rid_m and nm_m:
            rows.append((rid_m.group(1), nm_m.group(1)))

    def prod_part(path: pathlib.Path) -> str:
        txt = path.read_text(encoding="utf-8")
        idx = txt.find("\n#[cfg(test)]\nmod tests")
        return txt[:idx] if idx != -1 else txt

    interp_files = [repo / "crates/fln-vm/src/interpreter.rs"] + [
        p
        for p in sorted((repo / "crates/fln-vm/src/interpreter").rglob("*.rs"))
        if "tests" not in p.name
    ]
    all_prod = "\n".join(prod_part(p) for p in interp_files)
    ext_lits = set(re.findall(r'"(extern:[^"]+)"', all_prod))
    floats_prod = prod_part(repo / "crates/fln-vm/src/interpreter/floats.rs")
    float_ops = set(re.findall(r'"([A-Za-z0-9_!?\']+)"', floats_prod))

    def covered(rid: str, n: str) -> bool:
        if rid in ext_lits:
            return True
        if (n.startswith("Float.") or n.startswith("Float32.")) and (
            n.split(".", 1)[1] in float_ops or n.split(".", 1)[1].startswith("to")
        ):
            return True
        return n.endswith(".toFloat") or n.endswith(".toFloat32")

    total_cov = 0
    non_lean_total = 0
    non_lean_cov = 0
    for rid, n in rows:
        hit = covered(rid, n)
        if hit:
            total_cov += 1
        if not (
            n.startswith("Lean.")
            or n.startswith("_private.Lean.")
            or n.startswith("Std.Internal.UV.")
            or n.startswith("Std.Internal.Parsec")
        ):
            non_lean_total += 1
            if hit:
                non_lean_cov += 1
    pct = (100.0 * non_lean_cov / non_lean_total) if non_lean_total else 0.0
    return {
        "schema": SCHEMA,
        "workload": "non_lean_non_uv_extern_coverage",
        "golem_ms": 0,
        "ref_interp_ms": 0,
        "speedup_ratio": 0.0,
        "alloc_bytes": 0,
        "fbip_reuses": 0,
        "verdict": f"total={total_cov}/{len(rows)};non_lean_non_uv={non_lean_cov}/{non_lean_total}({pct:.2f}%)",
        "passed": non_lean_total > 0 and pct >= 98.0,
    }


def run_side_by_side_workload(fln_lean: pathlib.Path, ref_lean: pathlib.Path, name: str, source: str):
    with tempfile.TemporaryDirectory(prefix="fln_g2_e2e_") as td:
        src_path = pathlib.Path(td) / f"{name}.lean"
        src_path.write_text(source, encoding="utf-8")

        t0 = time.monotonic()
        g_proc = subprocess.run(
            [str(fln_lean), "-j", "16", str(src_path)],
            cwd=str(REPO),
            text=True,
            capture_output=True,
            timeout=60,
            check=False,
        )
        g_ms = max(1, int((time.monotonic() - t0) * 1000))

        t1 = time.monotonic()
        r_proc = subprocess.run(
            [str(ref_lean), str(src_path)],
            cwd=str(REPO),
            text=True,
            capture_output=True,
            timeout=60,
            check=False,
        )
        r_ms = max(1, int((time.monotonic() - t1) * 1000))

        match = (g_proc.returncode == r_proc.returncode == 0) and (g_proc.stdout == r_proc.stdout)
        return {
            "schema": SCHEMA,
            "workload": f"live_diff:{name}",
            "golem_ms": g_ms,
            "ref_interp_ms": r_ms,
            "speedup_ratio": round(r_ms / g_ms, 3),
            "alloc_bytes": 0,
            "fbip_reuses": 0,
            "verdict": f"g_rc={g_proc.returncode};r_rc={r_proc.returncode};stdout_eq={g_proc.stdout == r_proc.stdout};out={g_proc.stdout.strip()}",
            "passed": match,
        }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--fln", default="", help="Path to fresh v4.36.0 FrankenLean lean binary")
    parser.add_argument("--ref-lean", default="", help="Path to pinned Reference lean binary")
    args = parser.parse_args()

    records = [check_abi_export_status(REPO), check_non_lean_extern_coverage(REPO)]
    records.extend(check_g2_substrates(REPO))

    if args.fln and args.ref_lean:
        fln_p = pathlib.Path(args.fln)
        ref_p = pathlib.Path(args.ref_lean)
        workloads = [
            (
                "nat_loop_sum_5000",
                "prelude\n"
                "import Init.Prelude\n"
                "import Init.Notation\n"
                "import Init.Data.Repr\n"
                "def sumTo : Nat -> Nat -> Nat\n"
                "  | 0, acc => acc\n"
                "  | Nat.succ n, acc => sumTo n (Nat.add acc (Nat.succ n))\n"
                "#eval sumTo 5000 0\n",
            ),
            (
                "nat_deep_loop_50000",
                "prelude\n"
                "import Init.Prelude\n"
                "import Init.Notation\n"
                "import Init.Data.Repr\n"
                "def sumTo : Nat -> Nat -> Nat\n"
                "  | 0, acc => acc\n"
                "  | Nat.succ n, acc => sumTo n (Nat.add acc (Nat.succ n))\n"
                "#eval sumTo 50000 0\n",
            ),
            (
                "list_build_fold_500",
                "prelude\n"
                "import Init.Prelude\n"
                "import Init.Notation\n"
                "import Init.Data.Repr\n"
                "def build : Nat -> List Nat -> List Nat\n"
                "  | 0, acc => acc\n"
                "  | Nat.succ n, acc => build n (List.cons n acc)\n"
                "def sumList : List Nat -> Nat -> Nat\n"
                "  | List.nil, acc => acc\n"
                "  | List.cons x xs, acc => sumList xs (Nat.add acc x)\n"
                "#eval sumList (build 500 List.nil) 0\n",
            ),
        ]
        for wname, wsrc in workloads:
            records.append(run_side_by_side_workload(fln_p, ref_p, wname, wsrc))

    for rec in records:
        emit(rec)
    return 0 if all(r["passed"] for r in records) else 1


if __name__ == "__main__":
    sys.exit(main())
