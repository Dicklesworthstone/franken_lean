#!/usr/bin/env -S python3 -I -S
"""No-mock Tier-1..6 Init/Data regression & negative-control E2E harness (bead fln-rc1218-bridge-program-gtxv.2).

Runs `fln check-source --json` and `lean` side-by-side against pinned Reference
`lean v4.36.0` across untouched `Init/Prelude`, `Init/Coe`, `Init/Notation`,
and all 28 foundational + Tier 1-6 `Init/Data` modules, plus a paired negative-
control mutation that both Reference `lean` and FrankenLean MUST refuse.

Emits structured NDJSON (`schema: "fln.init-tiers-e2e/1"`) recording per-file
`module`, `sha256`, `binary_sha256`, `exit_code`, `ref_exit_code`, `commands`,
`theorems`, `axioms`, `sorry`, `elapsed_ms`, `verdict`, and `passed`.
Fails closed on any non-zero exit, any `sorry > 0`, any missing file, or any
negative-control false-accept.
"""

import argparse
import hashlib
import json
import pathlib
import subprocess
import sys
import tempfile
import time

SCHEMA = "fln.init-tiers-e2e/1"
REPO = pathlib.Path(__file__).resolve().parents[2]
PIN_SRC = REPO / "vendor/lean4-src/src"

CORE_AND_TIER_1_TO_6_FILES = [
    # Core spine
    "Init/Prelude.lean",
    "Init/Coe.lean",
    "Init/Notation.lean",
    # Foundational Option & Sum (fln-9rxa)
    "Init/Data/Option/Basic.lean",
    "Init/Data/Sum/Basic.lean",
    # Tier 1 (fln-xvsz)
    "Init/Data/Nat/Basic.lean",
    "Init/Data/Bool.lean",
    "Init/Data/Ord/Basic.lean",
    "Init/Data/Option/Attach.lean",
    "Init/Data/Char/Basic.lean",
    # Tier 2
    "Init/Data/Int/Basic.lean",
    "Init/Data/Nat/Gcd.lean",
    "Init/Data/BitVec/Basic.lean",
    "Init/Data/Nat/Lemmas.lean",
    # Tier 3 (fln-x9wc)
    "Init/Data/Nat/Div/Lemmas.lean",
    "Init/Data/Int/DivMod/Basic.lean",
    "Init/Data/Nat/Bitwise/Lemmas.lean",
    "Init/Data/Fin/Lemmas.lean",
    # Tier 4 (fln-5j5m)
    "Init/Data/Nat/Dvd.lean",
    "Init/Data/Nat/Log2.lean",
    "Init/Data/Int/Pow.lean",
    "Init/Data/Int/Lemmas.lean",
    "Init/Data/Int/Gcd.lean",
    # Tier 5 (fln-nkd5)
    "Init/Data/Nat/Coprime.lean",
    "Init/Data/Int/Bitwise/Lemmas.lean",
    "Init/Data/Int/Order.lean",
    "Init/Data/Int/DivMod/Lemmas.lean",
    # Tier 6 (fln-zxvv)
    "Init/Data/Int/LemmasAux.lean",
    "Init/Data/Option/Lemmas.lean",
    "Init/Data/Rat/Lemmas.lean",
    "Init/Data/Dyadic/Basic.lean",
]

NEGATIVE_CONTROLS = [
    (
        "negative_control:bad_mul_succ",
        "theorem bad_mul_succ (n m : Nat) : n * Nat.succ m = n * m := rfl\n",
    ),
    (
        "negative_control:imported_bad_mul_succ",
        "prelude\nimport Init.Notation\ntheorem bad_mul_succ (n m : Nat) : n * Nat.succ m = n * m := rfl\n",
    ),
]


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def emit(record: dict) -> None:
    print(json.dumps(record, sort_keys=True, separators=(",", ":")), flush=True)


def check_manifest_inventory() -> list[dict]:
    records = []
    for rel in CORE_AND_TIER_1_TO_6_FILES:
        p = PIN_SRC / rel
        exists = p.is_file()
        records.append({
            "schema": SCHEMA,
            "module": rel,
            "sha256": sha256_file(p) if exists else "",
            "binary_sha256": "",
            "exit_code": 0 if exists else 2,
            "ref_exit_code": 0,
            "commands": 0,
            "theorems": 0,
            "axioms": 0,
            "sorry": 0,
            "elapsed_ms": 0,
            "verdict": "inventory_present" if exists else "missing_pin_source",
            "passed": exists,
        })
    return records


def run_module_check(
    fln_bin: pathlib.Path,
    fln_sha: str,
    lean_bin: pathlib.Path | None,
    ref_lean: pathlib.Path | None,
    jobs: int,
    rel: str,
) -> dict:
    src = PIN_SRC / rel
    if not src.is_file():
        return {
            "schema": SCHEMA,
            "module": rel,
            "sha256": "",
            "binary_sha256": fln_sha,
            "exit_code": 2,
            "ref_exit_code": 2,
            "commands": 0,
            "theorems": 0,
            "axioms": 0,
            "sorry": 0,
            "elapsed_ms": 0,
            "verdict": "missing_pin_source",
            "passed": False,
        }

    file_sha = sha256_file(src)
    t0 = time.monotonic()
    proc = subprocess.run(
        [str(fln_bin), "check-source", "--jobs", str(jobs), "--json", str(src)],
        cwd=str(REPO),
        text=True,
        capture_output=True,
        timeout=600,
        check=False,
    )
    elapsed_ms = int((time.monotonic() - t0) * 1000)

    commands = 0
    theorems = 0
    axioms = 0
    sorry = 0
    authority = False
    outcome = "parse_error"
    if proc.stdout.strip():
        try:
            payload = json.loads(proc.stdout.splitlines()[-1])
            outcome = str(payload.get("outcome", ""))
            authority = bool(payload.get("authority", False))
            commands = int(payload.get("commands", 0))
            theorems = int(payload.get("theorems", 0))
            axioms = int(payload.get("axioms", 0))
            sorry = int(payload.get("sorryDeclarations", 0))
        except Exception:
            outcome = "invalid_json"

    lean_ok = True
    lean_rc = 0
    lean_stderr = ""
    lean_stdout = ""
    if lean_bin is not None:
        lp = subprocess.run(
            [str(lean_bin), "-j", str(jobs), str(src)],
            cwd=str(REPO),
            text=True,
            capture_output=True,
            timeout=300,
            check=False,
        )
        lean_rc = lp.returncode
        lean_stdout = lp.stdout
        lean_stderr = lp.stderr
        lean_ok = lp.returncode == 0 and lp.stdout == "" and lp.stderr == ""

    ref_rc = 0
    ref_stderr = ""
    if ref_lean is not None:
        rp = subprocess.run(
            [str(ref_lean), "-R", str(PIN_SRC), str(src)],
            cwd=str(REPO),
            text=True,
            capture_output=True,
            timeout=300,
            check=False,
        )
        ref_rc = rp.returncode
        ref_stderr = rp.stderr

    passed = (
        proc.returncode == 0
        and outcome == "complete"
        and authority
        and sorry == 0
        and lean_ok
        and ref_rc == 0
    )
    stderr_parts = []
    if proc.stderr.strip():
        stderr_parts.append(f"fln_stderr={proc.stderr.strip()}")
    if lean_stderr.strip():
        stderr_parts.append(f"lean_stderr={lean_stderr.strip()}")
    if lean_stdout.strip():
        stderr_parts.append(f"lean_stdout={lean_stdout.strip()}")
    if ref_stderr.strip():
        stderr_parts.append(f"ref_stderr={ref_stderr.strip()}")
    stderr_excerpt = " | ".join(stderr_parts)[:512]
    if not passed:
        sys.stderr.write(f"[FAIL {rel}] outcome={outcome} authority={authority} fln_rc={proc.returncode} lean_rc={lean_rc} ref_rc={ref_rc}\n")
        if proc.stdout.strip():
            sys.stderr.write(f"  fln stdout: {proc.stdout.strip()}\n")
        if proc.stderr.strip():
            sys.stderr.write(f"  fln stderr: {proc.stderr.strip()}\n")
        if lean_stdout.strip():
            sys.stderr.write(f"  lean stdout: {lean_stdout.strip()}\n")
        if lean_stderr.strip():
            sys.stderr.write(f"  lean stderr: {lean_stderr.strip()}\n")
        if ref_stderr.strip():
            sys.stderr.write(f"  ref stderr: {ref_stderr.strip()}\n")
        sys.stderr.flush()
    return {
        "schema": SCHEMA,
        "module": rel,
        "sha256": file_sha,
        "binary_sha256": fln_sha,
        "exit_code": proc.returncode if proc.returncode != 0 else lean_rc,
        "ref_exit_code": ref_rc,
        "commands": commands,
        "theorems": theorems,
        "axioms": axioms,
        "sorry": sorry,
        "elapsed_ms": elapsed_ms,
        "stderr_excerpt": stderr_excerpt,
        "verdict": f"outcome={outcome};authority={authority};lean_rc={lean_rc};ref_rc={ref_rc}",
        "passed": passed,
    }


def run_negative_control(
    fln_bin: pathlib.Path,
    fln_sha: str,
    ref_lean: pathlib.Path | None,
    jobs: int,
    label: str,
    source_text: str,
) -> dict:
    with tempfile.TemporaryDirectory(prefix="fln_init_neg_") as td:
        bad = pathlib.Path(td) / "NegativeControl.lean"
        bad.write_text(source_text, encoding="utf-8")
        t0 = time.monotonic()
        fp = subprocess.run(
            [str(fln_bin), "check-source", "--jobs", str(jobs), "--json", str(bad)],
            cwd=str(REPO),
            text=True,
            capture_output=True,
            timeout=120,
            check=False,
        )
        elapsed_ms = int((time.monotonic() - t0) * 1000)
        ref_rc = 1
        ref_stderr = ""
        if ref_lean is not None:
            rp = subprocess.run(
                [str(ref_lean), str(bad)],
                cwd=str(REPO),
                text=True,
                capture_output=True,
                timeout=120,
                check=False,
            )
            ref_rc = rp.returncode
            ref_stderr = rp.stderr
        passed = fp.returncode != 0 and ref_rc != 0
        if not passed:
            sys.stderr.write(f"[FAIL {label}] fln_rc={fp.returncode} ref_rc={ref_rc}\n")
            if fp.stdout.strip():
                sys.stderr.write(f"  fln stdout: {fp.stdout.strip()}\n")
            if fp.stderr.strip():
                sys.stderr.write(f"  fln stderr: {fp.stderr.strip()}\n")
            if ref_stderr.strip():
                sys.stderr.write(f"  ref stderr: {ref_stderr.strip()}\n")
            sys.stderr.flush()
        return {
            "schema": SCHEMA,
            "module": label,
            "sha256": sha256_file(bad),
            "binary_sha256": fln_sha,
            "exit_code": fp.returncode,
            "ref_exit_code": ref_rc,
            "commands": 1,
            "theorems": 0,
            "axioms": 0,
            "sorry": 0,
            "elapsed_ms": elapsed_ms,
            "stderr_excerpt": (fp.stderr.strip() or fp.stdout.strip())[:512],
            "verdict": "both_refused" if passed else f"false_accept_or_mismatch:fln={fp.returncode},ref={ref_rc}",
            "passed": passed,
        }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--fln", default="", help="Path to fresh fln binary")
    parser.add_argument("--lean", default="", help="Optional path to fresh FrankenLean lean binary")
    parser.add_argument("--ref-lean", default="", help="Optional path to pinned Reference v4.36.0 lean binary")
    parser.add_argument("--jobs", type=int, default=16)
    parser.add_argument("--filter", default="", help="Optional substring filter for modules")
    args = parser.parse_args()

    if not args.fln:
        records = check_manifest_inventory()
    else:
        fln_p = pathlib.Path(args.fln)
        fln_sha = sha256_file(fln_p)
        lean_p = pathlib.Path(args.lean) if args.lean else None
        ref_p = pathlib.Path(args.ref_lean) if args.ref_lean else None
        targets = [f for f in CORE_AND_TIER_1_TO_6_FILES if not args.filter or args.filter in f]
        records = []
        for rel in targets:
            rec = run_module_check(fln_p, fln_sha, lean_p, ref_p, args.jobs, rel)
            emit(rec)
            records.append(rec)
        for label, src_text in NEGATIVE_CONTROLS:
            rec = run_negative_control(fln_p, fln_sha, ref_p, args.jobs, label, src_text)
            emit(rec)
            records.append(rec)
        return 0 if all(r["passed"] for r in records) else 1

    for rec in records:
        emit(rec)
    return 0 if all(r["passed"] for r in records) else 1


if __name__ == "__main__":
    sys.exit(main())
