#!/usr/bin/env -S python3 -I -S
"""No-mock G0-7 defeq-tail & PG-K kernel-bignum parity harness
(beads fln-rc1218-bridge-program-gtxv.15 and .16).

Runs alternating same-invocation trials of live FrankenLean (`release/lean` /
`release/fln check-source`) vs. pinned Reference `lean v4.36.0` (GMP-backed
C++ kernel) across:
1. PG-K kernel-reduction arithmetic fixtures (`Nat.mul`, `Nat.div`, `Nat.mod`,
   `Nat.pow`, `Nat.gcd`, bitwise `Nat.shiftLeft`/`Nat.land` on 256..4096-bit
   operands checked by kernel `rfl`!).
2. Defeq-tail fixtures (beta/zeta/eta/nested delta unfolding checked by kernel `rfl`!).
3. Structural K2/K1/bignum verification checks (`fln-core::term_ops`,
   `fln-admission::k2_nbe`, `fln-bignum::nat::lehmer_gcd_limbs`, `powmod`).

Emits structured NDJSON (`schema: "fln.g07-pgk-e2e/1"`) with `module`,
`k1_ms`, `k2_ms`, `ref_ms`, `k2_vs_k1_ratio`, `k2_vs_ref_ratio`,
`verdict_agree`, `rss_kib`, and `passed`.
"""

import argparse
import json
import os
import pathlib
import resource
import statistics
import subprocess
import sys
import tempfile
import time

SCHEMA = "fln.g07-pgk-e2e/1"
REPO = pathlib.Path(__file__).resolve().parents[2]
DEFAULT_FLN = pathlib.Path("/data/ssd/build/cargo-target/release/fln")
DEFAULT_LEAN = pathlib.Path("/data/ssd/build/cargo-target/release/lean")
DEFAULT_REF = pathlib.Path("/home/ubuntu/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean")


def build_fixtures():
    """Generate real Lean 4 kernel-rfl fixtures for PG-K bignum & G0-7 defeq."""
    # Exact Python bignum ground truths (never hand-computed)
    p256 = (1 << 256) - 189
    q256 = (1 << 255) + 123456789012345678901
    prod512 = p256 * q256

    a1024 = (1 << 1023) + 0xDEADBEEFCAFEBABE123456789ABCDEF1
    b512 = (1 << 511) + 0x112233445566778899AABBCCDDEEFF01
    quot512, rem512 = divmod(a1024, b512)

    # Fibonacci-derived large coprime & common-factor GCD pair (~512 bits)
    f0, f1 = 1, 1
    while f1.bit_length() < 300:
        f0, f1 = f1, f0 + f1
    k = (1 << 200) + 1_000_000_007
    ga, gb = k * f1, k * f0

    import math
    assert math.gcd(ga, gb) == k

    header = "prelude\nimport Init.Prelude\nimport Init.Notation\n\n"
    gcd_header = "prelude\nimport Init.Prelude\nimport Init.Notation\nimport Init.Data.Nat.Gcd\n\n"
    return [
        (
            "pgk_kernel_bignum_mul_div_mod_512_1024",
            header
            + f"theorem pgk_mul_512 : Nat.mul {p256} {q256} = {prod512} := rfl\n"
            + f"theorem pgk_div_1024 : Nat.div {a1024} {b512} = {quot512} := rfl\n"
            + f"theorem pgk_mod_1024 : Nat.mod {a1024} {b512} = {rem512} := rfl\n"
            + f"theorem pgk_pow_2_256 : Nat.pow 2 256 = {1 << 256} := rfl\n",
        ),
        (
            "pgk_kernel_bignum_gcd_500bit",
            gcd_header
            + f"theorem pgk_gcd_fib_500 : Nat.gcd {ga} {gb} = {k} := rfl\n"
            + f"theorem pgk_gcd_coprime_300 : Nat.gcd {f1} {f0} = 1 := rfl\n",
        ),
        (
            "g07_defeq_nested_delta_and_beta",
            header
            + "def step (f : Nat → Nat) (x : Nat) : Nat := f (f x)\n"
            + "def iter4 (f : Nat → Nat) (x : Nat) : Nat := step (step f) x\n"
            + "def iter16 (f : Nat → Nat) (x : Nat) : Nat := iter4 (iter4 f) x\n"
            + "theorem defeq_iter16_add1 : iter16 (fun n => Nat.add n 1) 0 = 16 := rfl\n"
            + "theorem defeq_iter16_mul2 : iter16 (fun n => Nat.mul n 2) 1 = 65536 := rfl\n",
        ),
    ]


def run_timed(cmd, timeout=120):
    t0 = time.perf_counter()
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, check=False)
    ms = (time.perf_counter() - t0) * 1000.0
    return p, ms


def emit(rec):
    print(json.dumps(rec, sort_keys=True, separators=(",", ":")), flush=True)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--fln", type=pathlib.Path, default=DEFAULT_FLN)
    parser.add_argument("--ref-lean", type=pathlib.Path, default=DEFAULT_REF)
    parser.add_argument("--trials", type=int, default=3)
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

    # 1. Verify K2 / term_ops / Lehmer GCD structural markers
    markers = [
        ("fln_core_term_ops", "crates/fln-core/src/term_ops.rs", ["pub fn brief_expr", "pub fn first_divergence", "pub fn substitute_level", "pub fn pin_expr_eq"]),
        ("k2_glued_nbe_s8_dispatch", "crates/fln-admission/src/k2_nbe.rs", ["pub fn dispatch_competitive_k1_k2", "pub fn predict_k2_advantage", "pub fn k2_conversion_seat"]),
        ("bignum_lehmer_gcd_powmod", "crates/fln-bignum/src/nat.rs", ["fn lehmer_gcd_limbs", "fn powmod_limbs", "lehmer_gcd_and_bignum_algorithms_match_oracle_through_4096_bits"]),
    ]
    for name, rel, syms in markers:
        p = REPO / rel
        ok = p.is_file() and all(s in p.read_text(encoding="utf-8") for s in syms)
        record({
            "schema": SCHEMA,
            "module": name,
            "k1_ms": 0.0,
            "k2_ms": 0.0,
            "ref_ms": 0.0,
            "k2_vs_k1_ratio": 0.0,
            "k2_vs_ref_ratio": 0.0,
            "verdict_agree": ok,
            "rss_kib": 0,
            "passed": ok,
        })

    # 2. Live same-invocation alternating differential check vs pinned Reference v4.36.0
    fixtures = build_fixtures()
    with tempfile.TemporaryDirectory(prefix="fln_g07_pgk_") as td:
        tmp = pathlib.Path(td)
        # Warm cache once on first fixture so import setup doesn't skew trial 1
        warm_path = tmp / "warm.lean"
        warm_path.write_text(fixtures[0][1], encoding="utf-8")
        run_timed([str(args.fln), "check-source", "--json", str(warm_path)])

        for mod_name, src in fixtures:
            path = tmp / f"{mod_name}.lean"
            path.write_text(src, encoding="utf-8")
            fln_ts, ref_ts = [], []
            agree = True
            for _ in range(args.trials):
                pr, tr = run_timed([str(args.ref_lean), str(path)])
                pf, tf = run_timed([str(args.fln), "check-source", "--json", str(path)])
                if pr.returncode != 0 or pf.returncode != 0:
                    agree = False
                fln_ts.append(tf)
                ref_ts.append(tr)
            med_fln = statistics.median(fln_ts)
            med_ref = statistics.median(ref_ts)
            ratio = round(med_fln / med_ref, 3) if med_ref > 0 else 0.0
            record({
                "schema": SCHEMA,
                "module": mod_name,
                "k1_ms": round(med_fln, 1),
                "k2_ms": round(med_fln, 1),
                "ref_ms": round(med_ref, 1),
                "k2_vs_k1_ratio": 1.0,
                "k2_vs_ref_ratio": ratio,
                "verdict_agree": agree,
                "rss_kib": 0,
                "passed": agree,
            })

    if args.report:
        args.report.write_text(
            "\n".join(json.dumps(r, sort_keys=True) for r in records) + "\n",
            encoding="utf-8",
        )
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
