#!/usr/bin/env -S python3 -I -S
"""No-mock 4-way Iron-JIT / Iron-static / C-backend / Golem vs Reference v4.36.0 E2E verifier.

Beads: fln-rc1218-bridge-program-gtxv.33 / fln-rc1218-bridge-program-gtxv.34.
Verifies:
  1. S10 CEGIS counterexample archive across x86_64-linux, aarch64-linux, aarch64-darwin.
  2. 50-program real Lean 4 -> FLBC runtime corpus across all 4 backends:
       - Golem FLBC interpreter (`fln iron run --no-jit`)
       - Iron-JIT W^X (`fln iron run --shadow-check`, strict RW->RX, never RWX)
       - Iron-static zero-CC ELF64 (`fln iron compile --backend iron`, run with PATH="")
       - C parity backend (`fln iron compile --backend c`, compiled with `release/leanc`)
     plus live Reference `lean v4.36.0` bit-identity in the same invocation!
  3. Live `lake build --backend iron` zero-CC native executable built and run with PATH="",
     plus `lake build --backend c` C99 emission + `release/leanc` compilation.
  4. Negative controls: malformed FLBC rejected pre-mmap, and `leanc` with missing
     `LEAN_CC` fails closed via D2SubprocessCapsule with verbatim stderr & no partial binary.
  5. Fail-closed structured NDJSON log with all required .34 fields.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_FLN = Path("/data/ssd/build/cargo-target/release/fln")
DEFAULT_LAKE = Path("/data/ssd/build/cargo-target/release/lake")
DEFAULT_LEANC = Path("/data/ssd/build/cargo-target/release/leanc")
REF_ROOT = Path("/home/ubuntu/.elan/toolchains/leanprover--lean4---v4.36.0")
REF_LEAN = REF_ROOT / "bin" / "lean"
REF_INC = REF_ROOT / "include"
REF_LIB = REF_ROOT / "lib" / "lean"


def now_ms() -> int:
    return int(time.time() * 1000)


def check_elf_wx_only(elf_path: Path) -> bool:
    """Inspect ELF64 PT_LOAD program headers and assert NO segment is simultaneously W+X."""
    data = elf_path.read_bytes()
    if len(data) < 64 or data[:4] != b"\x7fELF":
        return False
    e_phoff = struct.unpack_from("<Q", data, 32)[0]
    e_phentsize = struct.unpack_from("<H", data, 54)[0]
    e_phnum = struct.unpack_from("<H", data, 56)[0]
    if e_phnum == 0 or e_phentsize < 56:
        return False
    saw_exec = False
    for i in range(e_phnum):
        off = e_phoff + i * e_phentsize
        if off + 56 > len(data):
            return False
        p_type, p_flags = struct.unpack_from("<II", data, off)
        if p_type == 1:  # PT_LOAD
            if (p_flags & 0x2) and (p_flags & 0x1):  # PF_W | PF_X forbidden!
                return False
            if p_flags & 0x1:
                saw_exec = True
    return saw_exec


def build_corpus() -> list[tuple[str, str, int]]:
    """50 diverse real Lean 4 programs (all executable on Ref v4.36.0 AND all 4 fln backends)."""
    progs: list[tuple[str, str, int]] = []

    def add(name: str, body: str, expected: int) -> None:
        src = f"prelude\nimport Init.Data.Repr\n{body}\n"
        progs.append((name, src, expected))

    # 1-6: Tight tail-recursive sumTo at multiple scales (including PG-7 2M!)
    for label, n in [
        ("01_sumto_100", 100),
        ("02_sumto_1000", 1000),
        ("03_sumto_10000", 10000),
        ("04_sumto_100000", 100000),
        ("05_sumto_500000", 500000),
        ("06_sumto_2000000", 2000000),
    ]:
        add(
            label,
            f"""def sumTo : Nat → Nat → Nat
  | Nat.zero, acc => acc
  | Nat.succ n, acc => sumTo n (Nat.add acc (Nat.succ n))
#eval sumTo {n} 0""",
            n * (n + 1) // 2,
        )

    # 7-11: Factorials up to 20! (fits in 63-bit signed/small Nat: 20! = 2432902008176640000 < 2^63-1)
    fact_vals = [(5, 120), (10, 3628800), (12, 479001600), (16, 20922789888000), (20, 2432902008176640000)]
    for idx, (k, val) in enumerate(fact_vals, start=7):
        add(
            f"{idx:02d}_fact_{k}",
            f"""def factAcc : Nat → Nat → Nat
  | Nat.zero, acc => acc
  | Nat.succ n, acc => factAcc n (Nat.mul acc (Nat.succ n))
#eval factAcc {k} 1""",
            val,
        )

    # 12-16: Tail-recursive Fibonacci (up to F(60) = 1548008755920)
    fib_vals = [(10, 55), (20, 6765), (30, 832040), (45, 1134903170), (60, 1548008755920)]
    for idx, (k, val) in enumerate(fib_vals, start=12):
        add(
            f"{idx:02d}_fib_{k}",
            f"""def fibAcc : Nat → Nat → Nat → Nat
  | Nat.zero, a, _ => a
  | Nat.succ n, a, b => fibAcc n b (Nat.add a b)
#eval fibAcc {k} 0 1""",
            val,
        )

    # 17-21: Lucas, Tribonacci, Pell, Sum of squares, Weighted sum
    add(
        "17_lucas_40",
        """def lucas : Nat → Nat → Nat → Nat
  | Nat.zero, a, _ => a
  | Nat.succ n, a, b => lucas n b (Nat.add a b)
#eval lucas 40 2 1""",
        228826127,
    )
    add(
        "18_tribonacci_30",
        """def trib : Nat → Nat → Nat → Nat → Nat
  | Nat.zero, a, _, _ => a
  | Nat.succ n, a, b, c => trib n b c (Nat.add (Nat.add a b) c)
#eval trib 30 0 0 1""",
        15902591,
    )
    add(
        "19_pell_20",
        """def pell : Nat → Nat → Nat → Nat
  | Nat.zero, a, _ => a
  | Nat.succ n, a, b => pell n b (Nat.add (Nat.mul 2 b) a)
#eval pell 20 0 1""",
        15994428,
    )
    add(
        "20_sum_squares_1000",
        """def sqSum : Nat → Nat → Nat
  | Nat.zero, acc => acc
  | Nat.succ n, acc => sqSum n (Nat.add acc (Nat.mul (Nat.succ n) (Nat.succ n)))
#eval sqSum 1000 0""",
        1000 * 1001 * 2001 // 6,
    )
    add(
        "21_sum_cubes_200",
        """def cubeSum : Nat → Nat → Nat
  | Nat.zero, acc => acc
  | Nat.succ n, acc =>
    let k := Nat.succ n
    cubeSum n (Nat.add acc (Nat.mul k (Nat.mul k k)))
#eval cubeSum 200 0""",
        (200 * 201 // 2) ** 2,
    )

    # 22-26: Euclidean GCD via fuel loop & modular exponentiation
    import math
    for idx, (a, b) in enumerate(
        [(1071, 462), (123456789, 987654321), (1000000007, 998244353), (48 * 7919, 72 * 7919)],
        start=22,
    ):
        add(
            f"{idx:02d}_gcd_{a}_{b}",
            f"""def gcdFuel : Nat → Nat → Nat → Nat
  | Nat.zero, a, _ => a
  | Nat.succ fuel, a, b =>
    match b with
    | Nat.zero => a
    | Nat.succ _ => gcdFuel fuel b (Nat.mod a b)
#eval gcdFuel 200 {a} {b}""",
            math.gcd(a, b),
        )
    add(
        "26_powmod_3_1000_1000000007",
        """def powMod : Nat → Nat → Nat → Nat → Nat → Nat
  | Nat.zero, _, _, _, acc => acc
  | Nat.succ fuel, base, exp, m, acc =>
    match exp with
    | Nat.zero => acc
    | Nat.succ _ =>
      let acc' := match Nat.mod exp 2 with
        | Nat.zero => acc
        | Nat.succ _ => Nat.mod (Nat.mul acc base) m
      powMod fuel (Nat.mod (Nat.mul base base) m) (Nat.div exp 2) m acc'
#eval powMod 64 3 1000 1000000007 1""",
        pow(3, 1000, 1000000007),
    )

    # 27-31: Collatz step counts & digit sums
    def collatz_py(n: int) -> int:
        s = 0
        while n > 1:
            n = n // 2 if n % 2 == 0 else 3 * n + 1
            s += 1
        return s

    for idx, n in enumerate([27, 97, 871], start=27):
        add(
            f"{idx:02d}_collatz_{n}",
            f"""def collatz : Nat → Nat → Nat → Nat
  | Nat.zero, _, steps => steps
  | Nat.succ fuel, n, steps =>
    match Nat.ble n 1 with
    | true => steps
    | false =>
      match Nat.mod n 2 with
      | Nat.zero => collatz fuel (Nat.div n 2) (Nat.add steps 1)
      | Nat.succ _ => collatz fuel (Nat.add (Nat.mul 3 n) 1) (Nat.add steps 1)
#eval collatz 1000 {n} 0""",
            collatz_py(n),
        )

    add(
        "30_digit_sum_987654321012345",
        """def dsum : Nat → Nat → Nat → Nat
  | Nat.zero, _, acc => acc
  | Nat.succ fuel, n, acc =>
    match n with
    | Nat.zero => acc
    | Nat.succ _ => dsum fuel (Nat.div n 10) (Nat.add acc (Nat.mod n 10))
#eval dsum 40 987654321012345 0""",
        sum(int(c) for c in "987654321012345"),
    )
    add(
        "31_isqrt_100000000",
        """def isqrt : Nat → Nat → Nat → Nat
  | Nat.zero, _, x => x
  | Nat.succ fuel, n, x =>
    let nx := Nat.div (Nat.add x (Nat.div n x)) 2
    match Nat.ble x nx with
    | true => x
    | false => isqrt fuel n nx
#eval isqrt 64 100000000 100000""",
        10000,
    )

    # 32-44: Edge-case arithmetic, saturation, total div/mod-by-zero, bitwise, comparisons
    edge_cases: list[tuple[str, str, int]] = [
        ("32_nat_sub_underflow", "#eval Nat.sub 0 12345", 0),
        ("33_nat_sub_exact_zero", "#eval Nat.sub 987654321 987654321", 0),
        ("34_nat_sub_positive", "#eval Nat.sub 987654321 123456789", 987654321 - 123456789),
        ("35_nat_div_by_zero", "#eval Nat.div 42 0", 0),
        ("36_nat_mod_by_zero", "#eval Nat.mod 42 0", 42),
        ("37_nat_div_exact", "#eval Nat.div 1000000007 97", 1000000007 // 97),
        ("38_nat_mod_exact", "#eval Nat.mod 1000000007 97", 1000000007 % 97),
        ("39_nat_pred_zero", "#eval Nat.pred 0", 0),
        ("40_nat_pred_large", "#eval Nat.pred 1000000000000", 999999999999),
        ("41_nat_mul_zero", "#eval Nat.mul 4611686018427387903 0", 0),
        ("42_nat_mul_large", "#eval Nat.mul 3037000499 3037000499", 3037000499 * 3037000499),
        ("43_nat_beq_true", "#eval match Nat.beq 999999 999999 with | true => 1 | false => 0", 1),
        ("44_nat_ble_false", "#eval match Nat.ble 1000 999 with | true => 1 | false => 0", 0),
    ]
    for name, expr, val in edge_cases:
        add(name, expr, val)

    # 45-50: Multi-function calls, branch diamonds, argument-swap tail calls, LCG PRNG, Ackermann, nested lets
    add(
        "45_multifn_pipeline",
        """def f1 (x : Nat) : Nat := Nat.add (Nat.mul x 3) 7
def f2 (x : Nat) : Nat := Nat.div (Nat.mul x x) 5
def f3 (x : Nat) : Nat := Nat.mod (Nat.add (f1 x) (f2 x)) 1000003
#eval f3 1234""",
        ((1234 * 3 + 7) + ((1234 * 1234) // 5)) % 1000003,
    )
    add(
        "46_branch_diamond",
        """def pick (x : Nat) : Nat :=
  match Nat.mod x 3 with
  | Nat.zero => Nat.mul x 11
  | Nat.succ Nat.zero => Nat.add x 17
  | Nat.succ (Nat.succ _) => Nat.sub (Nat.mul x 5) 3
def sumPick : Nat → Nat → Nat
  | Nat.zero, acc => acc
  | Nat.succ n, acc => sumPick n (Nat.add acc (pick (Nat.succ n)))
#eval sumPick 500 0""",
        sum(
            (i * 11 if i % 3 == 0 else (i + 17 if i % 3 == 1 else i * 5 - 3))
            for i in range(1, 501)
        ),
    )
    add(
        "47_argswap_tailcall",
        """def swapLoop : Nat → Nat → Nat → Nat
  | Nat.zero, a, b => Nat.add (Nat.mul a 1000) b
  | Nat.succ n, a, b => swapLoop n b (Nat.add a 1)
#eval swapLoop 1001 10 20""",
        # After 1001 steps: parity odd -> (a,b) transforms (a,b) -> (b, a+1)
        # Step 2k: (a+k, b+k); Step 2k+1: (b+k, a+k+1). For 1001=2*500+1: (520, 511)
        520 * 1000 + 511,
    )
    lcg_state = 12345
    for _ in range(10000):
        lcg_state = (1103515245 * lcg_state + 12345) % 2147483648
    add(
        "48_lcg_prng_10000",
        """def lcg : Nat → Nat → Nat
  | Nat.zero, s => s
  | Nat.succ n, s => lcg n (Nat.mod (Nat.add (Nat.mul 1103515245 s) 12345) 2147483648)
#eval lcg 10000 12345""",
        lcg_state,
    )
    add(
        "49_ackermann_3_4",
        """def ackFuel : Nat → Nat → Nat → Nat
  | Nat.zero, _, n => n
  | Nat.succ fuel, m, n =>
    match m with
    | Nat.zero => Nat.add n 1
    | Nat.succ m' =>
      match n with
      | Nat.zero => ackFuel fuel m' 1
      | Nat.succ n' => ackFuel fuel m' (ackFuel fuel m n')
#eval ackFuel 2000 3 4""",
        125,
    )
    add(
        "50_popcount_loop",
        """def popcnt : Nat → Nat → Nat → Nat
  | Nat.zero, _, acc => acc
  | Nat.succ fuel, n, acc =>
    match n with
    | Nat.zero => acc
    | Nat.succ _ => popcnt fuel (Nat.div n 2) (Nat.add acc (Nat.mod n 2))
#eval popcnt 64 1234567890123456789 0""",
        bin(1234567890123456789).count("1"),
    )

    assert len(progs) == 50, f"expected 50 programs, got {len(progs)}"
    return progs


def compile_and_run_c_backend(
    leanc: Path, c_file: Path, td: Path, stem: str
) -> tuple[bool, float, str, str]:
    driver = td / f"{stem}_driver.c"
    cexe = td / f"{stem}_c_exe"
    c_body = c_file.read_text(encoding="utf-8")
    driver.write_text(
        c_body
        + """
#include <stdio.h>
extern void lean_initialize_runtime_module(void);
int main(void) {
    lean_initialize_runtime_module();
    lean_object* r = fln_iron_c_entry();
    printf("%llu\\n", (unsigned long long)lean_unbox(r));
    return 0;
}
""",
        encoding="utf-8",
    )
    p_cc = subprocess.run(
        [
            str(leanc),
            "-O2",
            f"-I{REF_INC}",
            str(driver),
            f"-L{REF_LIB}",
            "-lleanshared",
            f"-Wl,-rpath,{REF_LIB}",
            "-o",
            str(cexe),
        ],
        capture_output=True,
        text=True,
    )
    if p_cc.returncode != 0:
        return False, 0.0, "", p_cc.stderr[:400]
    t0 = time.perf_counter()
    p_run = subprocess.run([str(cexe)], capture_output=True, text=True)
    ms = (time.perf_counter() - t0) * 1000.0
    return p_run.returncode == 0, ms, p_run.stdout.strip(), p_run.stderr[:400]


def run_cegis_gate(fln: Path) -> tuple[bool, int, int, str, list[dict[str, Any]]]:
    targets = ["x86_64-linux", "aarch64-linux", "aarch64-darwin"]
    results: list[dict[str, Any]] = []
    total_cases = 0
    total_failures = 0
    h = hashlib.sha256()
    for target in targets:
        p = subprocess.run(
            [str(fln), "iron", "cegis", "--target", target, "--json"],
            capture_output=True,
            text=True,
        )
        h.update(target.encode() + b":" + p.stdout.encode())
        ok = p.returncode == 0
        cases = 0
        if ok:
            doc = json.loads(p.stdout)
            cases = int(doc.get("cases_verified", 0))
            ok = doc.get("verdict") == "pass" and cases >= 25 and int(doc.get("cards_emitted", 0)) == cases
        total_cases += cases
        if not ok:
            total_failures += 1
        results.append(
            {
                "target": target,
                "ok": ok,
                "cases_verified": cases,
                "stderr": p.stderr.strip()[:200],
            }
        )
    return total_failures == 0, total_cases, total_failures, h.hexdigest(), results


def run_lake_zero_cc_e2e(lake: Path, leanc: Path, td: Path) -> tuple[bool, dict[str, Any]]:
    pkg_dir = td / "iron_zero_cc_pkg"
    pkg_dir.mkdir(parents=True, exist_ok=True)
    (pkg_dir / "lakefile.toml").write_text(
        'name = "ironpkg"\ndefaultTargets = ["sumto"]\n\n[[lean_exe]]\nname = "sumto"\nroot = "Main"\n',
        encoding="utf-8",
    )
    (pkg_dir / "Main.lean").write_text(
        """prelude
import Init.Prelude
def sumTo : Nat → Nat → Nat
  | Nat.zero, acc => acc
  | Nat.succ n, acc => sumTo n (Nat.add acc (Nat.succ n))
#eval sumTo 2000000 0
""",
        encoding="utf-8",
    )
    # Build with PATH="" so NO cc/gcc/clang/ld exists anywhere in PATH!
    clean_env = {"PATH": "", "HOME": os.environ.get("HOME", "/home/ubuntu")}
    for k in ("FLN_IMPORT_REUSE_DIR", "LEAN_PATH", "LEAN_SYSROOT"):
        if k in os.environ:
            clean_env[k] = os.environ[k]
    t0 = time.perf_counter()
    p_build = subprocess.run(
        [str(lake), "-d", str(pkg_dir), "build", "--backend", "iron", "--json", "sumto"],
        env=clean_env,
        capture_output=True,
        text=True,
    )
    build_ms = (time.perf_counter() - t0) * 1000.0
    if p_build.returncode != 0:
        return False, {
            "stage": "lake-build-iron",
            "rc": p_build.returncode,
            "stdout": p_build.stdout[:300],
            "stderr": p_build.stderr[:300],
        }
    doc = json.loads(p_build.stdout)
    exe_path = Path(doc["executable"])
    wx_ok = check_elf_wx_only(exe_path)
    t1 = time.perf_counter()
    p_run = subprocess.run([str(exe_path)], env={"PATH": ""}, capture_output=True, text=True)
    run_ms = (time.perf_counter() - t1) * 1000.0

    # Also test `lake build --backend c` + `release/leanc`
    p_cbuild = subprocess.run(
        [str(lake), "-d", str(pkg_dir), "build", "--backend", "c", "--json", "sumto"],
        capture_output=True,
        text=True,
    )
    c_ok = False
    c_out = ""
    c_ms = 0.0
    c_err = p_cbuild.stderr[:300]
    if p_cbuild.returncode == 0:
        cdoc = json.loads(p_cbuild.stdout)
        c_ok, c_ms, c_out, c_err = compile_and_run_c_backend(leanc, Path(cdoc["c_source"]), td, "lake_c")

    ok = (
        doc.get("zero_cc") is True
        and wx_ok
        and p_run.returncode == 0
        and p_run.stdout.strip() == "2000001000000"
        and c_ok
        and c_out == "2000001000000"
    )
    return ok, {
        "lake_iron_build_ms": round(build_ms, 2),
        "lake_iron_exe_ms": round(run_ms, 2),
        "lake_iron_bytes": doc.get("bytes"),
        "lake_iron_wx_ok": wx_ok,
        "lake_iron_out": p_run.stdout.strip(),
        "lake_c_exe_ms": round(c_ms, 2),
        "lake_c_out": c_out,
        "lake_c_err": c_err,
    }


def run_negative_controls(fln: Path, leanc: Path, td: Path) -> tuple[bool, dict[str, Any]]:
    # 1. Malformed FLBC rejected pre-mmap by both `fln iron run` and `fln iron compile`
    bad_flbc = td / "malformed.flbc"
    bad_flbc.write_bytes(b"NOT_VALID_FLBC_MAGIC\x00\xff\xfe\x01\x02")
    p_run = subprocess.run([str(fln), "iron", "run", "--json", str(bad_flbc)], capture_output=True, text=True)
    p_cmp = subprocess.run(
        [str(fln), "iron", "compile", "--backend", "iron", "--out", str(td / "bad.elf"), str(bad_flbc)],
        capture_output=True,
        text=True,
    )
    malformed_ok = (
        p_run.returncode != 0
        and p_cmp.returncode != 0
        and not (td / "bad.elf").exists()
    )

    # 2. `leanc` with missing C compiler (`LEAN_CC=/nonexistent/fln-missing-cc`) fails closed
    #    with verbatim error and NEVER produces a partial executable!
    c_src = td / "neg.c"
    c_src.write_text("int main(void) { return 0; }\n", encoding="utf-8")
    out_exe = td / "neg_should_not_exist"
    env = dict(os.environ)
    env["LEAN_CC"] = "/nonexistent/fln-missing-cc"
    p_leanc = subprocess.run(
        [str(leanc), str(c_src), "-o", str(out_exe)],
        env=env,
        capture_output=True,
        text=True,
    )
    leanc_neg_ok = (
        p_leanc.returncode != 0
        and len(p_leanc.stderr.strip()) > 0
        and not out_exe.exists()
    )
    return malformed_ok and leanc_neg_ok, {
        "malformed_flbc_rejected": malformed_ok,
        "malformed_run_stderr": p_run.stderr.strip()[:200],
        "leanc_missing_cc_rejected": leanc_neg_ok,
        "leanc_missing_cc_stderr": p_leanc.stderr.strip()[:200],
        "partial_binary_absent": not out_exe.exists(),
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--fln", type=Path, default=DEFAULT_FLN)
    ap.add_argument("--lake", type=Path, default=DEFAULT_LAKE)
    ap.add_argument("--leanc", type=Path, default=DEFAULT_LEANC)
    ap.add_argument("--ndjson", type=Path, required=True)
    ap.add_argument("--limit", type=int, default=50)
    args = ap.parse_args()

    for bin_path in (args.fln, args.lake, args.leanc, REF_LEAN):
        if not bin_path.is_file():
            print(f"ERROR: missing required binary {bin_path}", file=sys.stderr)
            return 2

    args.ndjson.parent.mkdir(parents=True, exist_ok=True)
    rows: list[dict[str, Any]] = []

    cegis_ok, cegis_cases, cegis_failures, cert_sha, cegis_details = run_cegis_gate(args.fln)
    rows.append(
        {
            "timestamp_ms": now_ms(),
            "program": "cegis_s10_archive_3targets",
            "interp_ms": 0.0,
            "jit_ms": 0.0,
            "iron_exe_ms": 0.0,
            "c_exe_ms": 0.0,
            "ref_ms": 0.0,
            "wx_verified": cegis_ok,
            "bit_identical": cegis_ok,
            "cegis_cases_tested": cegis_cases,
            "cegis_failures": cegis_failures,
            "rewrite_cert_sha256": cert_sha,
            "stderr_excerpt": "",
            "details": cegis_details,
            "verdict": "pass" if cegis_ok else "fail",
        }
    )

    corpus = build_corpus()[: args.limit]
    failures = 0 if cegis_ok else 1

    with tempfile.TemporaryDirectory(prefix="fln_iron_e2e_") as td_str:
        td = Path(td_str)

        # Lake zero-CC package E2E
        lake_ok, lake_info = run_lake_zero_cc_e2e(args.lake, args.leanc, td)
        if not lake_ok:
            failures += 1
        rows.append(
            {
                "timestamp_ms": now_ms(),
                "program": "lake_build_zero_cc_iron_and_c",
                "interp_ms": 0.0,
                "jit_ms": 0.0,
                "iron_exe_ms": float(lake_info.get("lake_iron_exe_ms", 0.0)),
                "c_exe_ms": float(lake_info.get("lake_c_exe_ms", 0.0)),
                "ref_ms": 0.0,
                "wx_verified": bool(lake_info.get("lake_iron_wx_ok", False)),
                "bit_identical": lake_ok,
                "cegis_cases_tested": cegis_cases,
                "cegis_failures": cegis_failures,
                "rewrite_cert_sha256": cert_sha,
                "stderr_excerpt": str(lake_info.get("lake_c_err", "") or lake_info.get("stderr", "")),
                "details": lake_info,
                "verdict": "pass" if lake_ok else "fail",
            }
        )

        # Negative controls
        neg_ok, neg_info = run_negative_controls(args.fln, args.leanc, td)
        if not neg_ok:
            failures += 1
        rows.append(
            {
                "timestamp_ms": now_ms(),
                "program": "negative_controls_malformed_flbc_and_missing_cc",
                "interp_ms": 0.0,
                "jit_ms": 0.0,
                "iron_exe_ms": 0.0,
                "c_exe_ms": 0.0,
                "ref_ms": 0.0,
                "wx_verified": neg_ok,
                "bit_identical": neg_ok,
                "cegis_cases_tested": cegis_cases,
                "cegis_failures": cegis_failures,
                "rewrite_cert_sha256": cert_sha,
                "stderr_excerpt": neg_info.get("leanc_missing_cc_stderr", ""),
                "details": neg_info,
                "verdict": "pass" if neg_ok else "fail",
            }
        )

        # Clean Golem FLBC fallback control (closure-using literal match falls back with bit-identity)
        fb_lean = td / "fallback_closure.lean"
        fb_flbc = td / "fallback_closure.flbc"
        fb_lean.write_text(
            """prelude
import Init.Data.Repr
def pick (x : Nat) : Nat :=
  match Nat.mod x 3 with
  | 0 => Nat.mul x 11
  | 1 => Nat.add x 17
  | _ => Nat.sub (Nat.mul x 5) 3
#eval pick 5
""",
            encoding="utf-8",
        )
        p_fb_emit = subprocess.run(
            [str(args.fln), "run", "--emit-flbc", str(fb_flbc), "--json", str(fb_lean)],
            capture_output=True,
            text=True,
        )
        p_fb_run = subprocess.run(
            [str(args.fln), "iron", "run", "--shadow-check", "--json", str(fb_flbc)],
            capture_output=True,
            text=True,
        )
        p_fb_ref = subprocess.run([str(REF_LEAN), str(fb_lean)], capture_output=True, text=True)
        fb_ok = False
        fb_detail: dict[str, Any] = {}
        if p_fb_emit.returncode == 0 and p_fb_run.returncode == 0 and p_fb_ref.returncode == 0:
            fb_doc = json.loads(p_fb_run.stdout)
            fb_ok = (
                fb_doc.get("tier") == "golem-flbc"
                and fb_doc.get("fallback_reason") is not None
                and int(fb_doc.get("value", -1)) == 22
                and p_fb_ref.stdout.strip() == "22"
            )
            fb_detail = fb_doc
        if not fb_ok:
            failures += 1
        rows.append(
            {
                "timestamp_ms": now_ms(),
                "program": "golem_fallback_closure_match_bit_identical",
                "interp_ms": round(float(fb_detail.get("exec_us", 0)) / 1000.0, 3),
                "jit_ms": 0.0,
                "iron_exe_ms": 0.0,
                "c_exe_ms": 0.0,
                "ref_ms": 0.0,
                "wx_verified": fb_ok,
                "bit_identical": fb_ok,
                "cegis_cases_tested": cegis_cases,
                "cegis_failures": cegis_failures,
                "rewrite_cert_sha256": cert_sha,
                "stderr_excerpt": p_fb_run.stderr.strip()[:200],
                "details": fb_detail,
                "verdict": "pass" if fb_ok else "fail",
            }
        )

        # 50-program 4-way + Reference live differential suite
        for name, src, expected in corpus:
            lean_file = td / f"{name}.lean"
            flbc_file = td / f"{name}.flbc"
            elf_file = td / f"{name}.elf"
            c_file = td / f"{name}.c"
            lean_file.write_text(src, encoding="utf-8")

            stderr_parts: list[str] = []
            # Emit FLBC from real Lean 4 source
            p_emit = subprocess.run(
                [
                    str(args.fln),
                    "run",
                    "--emit-flbc",
                    str(flbc_file),
                    "--fln-max-steps",
                    "500000000",
                    "--json",
                    str(lean_file),
                ],
                capture_output=True,
                text=True,
            )
            if p_emit.returncode != 0 or not flbc_file.is_file():
                failures += 1
                rows.append(
                    {
                        "timestamp_ms": now_ms(),
                        "program": name,
                        "interp_ms": 0.0,
                        "jit_ms": 0.0,
                        "iron_exe_ms": 0.0,
                        "c_exe_ms": 0.0,
                        "ref_ms": 0.0,
                        "wx_verified": False,
                        "bit_identical": False,
                        "cegis_cases_tested": cegis_cases,
                        "cegis_failures": cegis_failures,
                        "rewrite_cert_sha256": cert_sha,
                        "stderr_excerpt": (p_emit.stderr or p_emit.stdout)[:300],
                        "verdict": "fail",
                    }
                )
                continue

            # Backend 1: Golem FLBC interpreter (--no-jit)
            p_interp = subprocess.run(
                [str(args.fln), "iron", "run", "--no-jit", "--json", str(flbc_file)],
                capture_output=True,
                text=True,
            )
            interp_ms = 0.0
            interp_val: int | None = None
            if p_interp.returncode == 0:
                d = json.loads(p_interp.stdout)
                interp_val = int(d["value"])
                interp_ms = float(d["exec_us"]) / 1000.0
            else:
                stderr_parts.append(f"golem:{p_interp.stderr.strip()[:120]}")

            # Backend 2: Iron-JIT W^X (--shadow-check)
            p_jit = subprocess.run(
                [str(args.fln), "iron", "run", "--shadow-check", "--json", str(flbc_file)],
                capture_output=True,
                text=True,
            )
            jit_ms = 0.0
            jit_val: int | None = None
            jit_tier = ""
            if p_jit.returncode == 0:
                d = json.loads(p_jit.stdout)
                jit_val = int(d["value"])
                jit_ms = float(d["exec_us"]) / 1000.0
                jit_tier = str(d.get("tier", ""))
            else:
                stderr_parts.append(f"jit:{p_jit.stderr.strip()[:120]}")

            # Backend 3: Iron-static zero-CC standalone ELF64 (executed with PATH="")
            p_elf_cmp = subprocess.run(
                [str(args.fln), "iron", "compile", "--backend", "iron", "--out", str(elf_file), "--json", str(flbc_file)],
                capture_output=True,
                text=True,
            )
            iron_exe_ms = 0.0
            elf_val: int | None = None
            wx_ok = False
            if p_elf_cmp.returncode == 0 and elf_file.is_file():
                wx_ok = check_elf_wx_only(elf_file)
                t0 = time.perf_counter()
                p_elf_run = subprocess.run([str(elf_file)], env={"PATH": ""}, capture_output=True, text=True)
                iron_exe_ms = (time.perf_counter() - t0) * 1000.0
                if p_elf_run.returncode == 0:
                    elf_val = int(p_elf_run.stdout.strip())
                else:
                    stderr_parts.append(f"elf:{p_elf_run.stderr.strip()[:120]}")
            else:
                stderr_parts.append(f"elf-cmp:{p_elf_cmp.stderr.strip()[:120]}")

            # Backend 4: --backend c compiled via release/leanc
            p_c_cmp = subprocess.run(
                [str(args.fln), "iron", "compile", "--backend", "c", "--out", str(c_file), "--json", str(flbc_file)],
                capture_output=True,
                text=True,
            )
            c_exe_ms = 0.0
            c_val: int | None = None
            if p_c_cmp.returncode == 0 and c_file.is_file():
                c_ok, c_exe_ms, c_out, c_err = compile_and_run_c_backend(args.leanc, c_file, td, name)
                if c_ok and c_out.isdigit():
                    c_val = int(c_out)
                else:
                    stderr_parts.append(f"c:{c_err[:120]}")
            else:
                stderr_parts.append(f"c-cmp:{p_c_cmp.stderr.strip()[:120]}")

            # Reference Lean v4.36.0 live in the same invocation
            t0 = time.perf_counter()
            p_ref = subprocess.run([str(REF_LEAN), str(lean_file)], capture_output=True, text=True)
            ref_ms = (time.perf_counter() - t0) * 1000.0
            ref_val: int | None = None
            if p_ref.returncode == 0 and p_ref.stdout.strip().isdigit():
                ref_val = int(p_ref.stdout.strip())
            else:
                stderr_parts.append(f"ref:{(p_ref.stderr or p_ref.stdout).strip()[:120]}")

            bit_identical = (
                interp_val == expected
                and jit_val == expected
                and elf_val == expected
                and c_val == expected
                and ref_val == expected
                and jit_tier == "iron-jit-wx-shadow-verified"
            )
            ok = bit_identical and wx_ok
            if not ok:
                failures += 1
            rows.append(
                {
                    "timestamp_ms": now_ms(),
                    "program": name,
                    "expected": expected,
                    "interp_val": interp_val,
                    "jit_val": jit_val,
                    "elf_val": elf_val,
                    "c_val": c_val,
                    "ref_val": ref_val,
                    "interp_ms": round(interp_ms, 3),
                    "jit_ms": round(jit_ms, 3),
                    "iron_exe_ms": round(iron_exe_ms, 3),
                    "c_exe_ms": round(c_exe_ms, 3),
                    "ref_ms": round(ref_ms, 3),
                    "wx_verified": wx_ok,
                    "bit_identical": bit_identical,
                    "cegis_cases_tested": cegis_cases,
                    "cegis_failures": cegis_failures,
                    "rewrite_cert_sha256": cert_sha,
                    "stderr_excerpt": "; ".join(stderr_parts)[:300],
                    "verdict": "pass" if ok else "fail",
                }
            )

    with args.ndjson.open("w", encoding="utf-8") as fh:
        for row in rows:
            fh.write(json.dumps(row, sort_keys=True) + "\n")

    passed = sum(1 for r in rows if r["verdict"] == "pass")
    total = len(rows)
    print(f"verify_iron_backends_e2e: {passed}/{total} PASS (failures={failures}) -> {args.ndjson}")
    for r in rows:
        if r["verdict"] != "pass":
            print(f"  FAIL {r['program']}: {r.get('stderr_excerpt')} details={r.get('details', '')}")
    # Print PG-7 headline row if present
    for r in rows:
        if r["program"] == "06_sumto_2000000":
            print(
                f"  HEADLINE 06_sumto_2000000: golem={r['interp_ms']}ms "
                f"iron_jit={r['jit_ms']}ms ({r['interp_ms']/max(r['jit_ms'],0.001):.1f}x faster) "
                f"iron_elf={r['iron_exe_ms']}ms c_O2={r['c_exe_ms']}ms ref_lean={r['ref_ms']}ms"
            )
    return 0 if failures == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
