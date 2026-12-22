#!/usr/bin/env -S python3 -I -S
"""Differential verification matrix for `cases_eliminator`, `induction_eliminator`
and `elab_as_elim` against the pinned Lean v4.36.0 oracle and both native
FrankenLean frontends (`fln check-source --json` and `lean`).

Beads: fln-custom-eliminator-attributes-bvun, fln-custom-eliminator-attributes-test-lw3j.
"""
import argparse
import datetime
import hashlib
import json
import os
import pathlib
import resource
import subprocess
import time

REPO_ROOT = pathlib.Path("/data/projects/franken_lean")
PRELUDE_PATH = REPO_ROOT / "vendor/lean4-src/src/Init/Prelude.lean"
DOC_AND_DECL = (
    "/--\n"
    "The default eliminator for `Decidable`, using `isFalse` and `isTrue`.\n"
    "-/\n"
    "@[cases_eliminator, induction_eliminator, elab_as_elim]\n"
    "abbrev Decidable.falseTrueCases {p : Prop} {motive : Decidable p → Sort u}\n"
    "    (isFalse : ∀ h, motive (isFalse h)) (isTrue : ∀ h, motive (isTrue h))\n"
    "    (t : Decidable p) : motive t :=\n"
    "  t.casesOn fun x => x.casesOn isFalse isTrue"
)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def run_cmd(cmd: list[str], cwd: pathlib.Path | None = None, env: dict | None = None):
    t0 = time.monotonic()
    proc = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True)
    dt_ms = round((time.monotonic() - t0) * 1000.0, 2)
    return proc.returncode, proc.stdout, proc.stderr, dt_ms


def git_info():
    _, head_out, _, _ = run_cmd(["git", "rev-parse", "HEAD"], cwd=REPO_ROOT)
    _, status_out, _, _ = run_cmd(["git", "status", "--porcelain"], cwd=REPO_ROOT)
    dirty = [line.decode("utf-8", "replace") for line in status_out.splitlines() if line]
    return head_out.decode().strip(), dirty


def host_limits():
    as_soft, as_hard = resource.getrlimit(resource.RLIMIT_AS)
    nofile_soft, nofile_hard = resource.getrlimit(resource.RLIMIT_NOFILE)
    stack_soft, stack_hard = resource.getrlimit(resource.RLIMIT_STACK)
    return {
        "cpu_count": os.cpu_count(),
        "rlimit_as": [as_soft, as_hard],
        "rlimit_nofile": [nofile_soft, nofile_hard],
        "rlimit_stack": [stack_soft, stack_hard],
    }


def build_cases(inputs_dir: pathlib.Path):
    prelude_text = PRELUDE_PATH.read_text(encoding="utf-8")
    start = prelude_text.index(DOC_AND_DECL)
    end = start + len(DOC_AND_DECL)
    prefix = prelude_text[:start]
    body_only = DOC_AND_DECL.split(
        "@[cases_eliminator, induction_eliminator, elab_as_elim]\n", 1
    )[1]

    def write_case(name: str, text: str) -> pathlib.Path:
        p = inputs_dir / f"{name}.lean"
        p.write_text(text, encoding="utf-8")
        return p

    cases = []

    # 1..6: The six observed Prelude cases (differential against pin).
    cases.append((
        "01_prelude_prefix_47808",
        write_case("01_prelude_prefix_47808", prefix),
        True,
        "prelude",
    ))
    cases.append((
        "02_prelude_all_three_tags",
        write_case("02_prelude_all_three_tags", prelude_text[:end] + "\n"),
        True,
        "prelude",
    ))
    cases.append((
        "03_prelude_cases_only",
        write_case("03_prelude_cases_only", prefix + "@[cases_eliminator]\n" + body_only + "\n"),
        True,
        "prelude",
    ))
    cases.append((
        "04_prelude_induction_only",
        write_case(
            "04_prelude_induction_only",
            prefix + "@[induction_eliminator]\n" + body_only + "\n",
        ),
        True,
        "prelude",
    ))
    cases.append((
        "05_prelude_elab_as_elim_only",
        write_case(
            "05_prelude_elab_as_elim_only",
            prefix + "@[elab_as_elim]\n" + body_only + "\n",
        ),
        True,
        "prelude",
    ))
    cases.append((
        "06_prelude_untagged_body",
        write_case("06_prelude_untagged_body", prefix + body_only + "\n"),
        True,
        "prelude",
    ))

    # 7a: Dependent application (`elab_as_elim`) on Decidable.falseTrueCases directly atop Prelude prefix.
    decidable_dep_prelude = (
        prelude_text[:end]
        + "\n"
        + "set_option linter.missingDocs false in\n"
        + "def useDep (p : Prop) (d : Decidable p) : (match d with | .isFalse _ => Bool | .isTrue _ => PUnit) :=\n"
        + "  Decidable.falseTrueCases (fun _ => false) (fun _ => PUnit.unit) d\n"
    )
    cases.append((
        "07a_prelude_decidable_dep_app",
        write_case("07a_prelude_decidable_dep_app", decidable_dep_prelude),
        True,
        "prelude",
    ))

    # 7b: Exact Decidable-like structure with all three tags exercising cases, induction,
    # disabled-option control and dependent application identically on pin, fln and native lean.
    decidable_like = """structure MyDec (p : Prop) : Type where
  decide : Bool
  reflects : match decide with | false => ¬ p | true => p

abbrev MyDec.mkFalse {p : Prop} (h : ¬ p) : MyDec p := ⟨false, h⟩
abbrev MyDec.mkTrue {p : Prop} (h : p) : MyDec p := ⟨true, h⟩

@[cases_eliminator, induction_eliminator, elab_as_elim]
abbrev MyDec.falseTrueCases {p : Prop} {motive : MyDec p → Sort u}
    (isFalse : ∀ h, motive (MyDec.mkFalse h)) (isTrue : ∀ h, motive (MyDec.mkTrue h))
    (t : MyDec p) : motive t :=
  t.casesOn fun b => match b with | false => isFalse | true => isTrue

def useCases (p : Prop) (d : MyDec p) : Bool := by
  cases d with
  | isFalse _ => exact false
  | isTrue _ => exact true

def useInd (p : Prop) (d : MyDec p) : Bool := by
  induction d with
  | isFalse _ => exact false
  | isTrue _ => exact true

set_option tactic.customEliminators false in
def useDefaultCases (p : Prop) (d : MyDec p) : Bool := by
  cases d with
  | mk b _ => exact b

theorem useDepEq (p : Prop) (d : MyDec p) : d = d :=
  MyDec.falseTrueCases (fun _ => rfl) (fun _ => rfl) d
"""
    cases.append((
        "07b_structure_three_tags_tactics_option_dep_app",
        write_case("07b_structure_three_tags_tactics_option_dep_app", decidable_like),
        True,
        "seed",
    ))

    # 8: Second type with nonstandard eliminator, custom branch order, option control, local/scoped overrides.
    second_type = """inductive Tri where | first | second | third
def Tri.revCases {motive : Tri → Sort u}
    (gamma : motive .third) (alpha : motive .first) (beta : motive .second)
    (t : Tri) : motive t := t.casesOn alpha beta gamma
def Tri.altInd {motive : Tri → Sort u}
    (mid : motive .second) (end_ : motive .third) (start : motive .first)
    (t : Tri) : motive t := t.casesOn start mid end_
attribute [cases_eliminator] Tri.revCases
attribute [induction_eliminator] Tri.altInd
def customCasesUnscoped (t : Tri) : Nat := by
  cases t
  · exact 300
  · exact 100
  · exact 200
theorem ok_third : customCasesUnscoped .third = 300 := by rfl
theorem ok_first : customCasesUnscoped .first = 100 := by rfl
theorem ok_second : customCasesUnscoped .second = 200 := by rfl
def customIndUnscoped (t : Tri) : Nat := by
  induction t
  · exact 22
  · exact 33
  · exact 11
theorem ok_ind_second : customIndUnscoped .second = 22 := by rfl
theorem ok_ind_third : customIndUnscoped .third = 33 := by rfl
theorem ok_ind_first : customIndUnscoped .first = 11 := by rfl
set_option tactic.customEliminators false in
def disabledCases (t : Tri) : Nat := by
  cases t with | first => exact 1 | second => exact 2 | third => exact 3
set_option tactic.customEliminators false in
theorem disabledInd (t : Tri) : t = t := by
  induction t with | first => rfl | second => rfl | third => rfl
namespace S
  @[scoped cases_eliminator]
  def scopedElim {m : Tri → Sort u} (a : m .first) (b : m .second) (c : m .third) (t : Tri) : m t :=
    t.casesOn a b c
end S
section
  open scoped S
  def useScoped (t : Tri) : Nat := by
    cases t with | a => exact 1 | b => exact 2 | c => exact 3
end
def afterScoped (t : Tri) : Nat := by
  cases t with | gamma => exact 3 | alpha => exact 1 | beta => exact 2
"""
    cases.append((
        "08_second_type_branch_order_option_scoped",
        write_case("08_second_type_branch_order_option_scoped", second_type),
        True,
        "seed",
    ))

    # 9 & 10: Dependent motive inferred ONLY with elab_as_elim (negative + positive control).
    dep_without = """inductive Switch where | off | on
def Switch.elim {motive : Switch → Sort u}
    (onCase : motive .on) (offCase : motive .off) (s : Switch) : motive s :=
  s.casesOn offCase onCase
theorem depSelfEq (s : Switch) : s = s := Switch.elim rfl rfl s
"""
    dep_with = dep_without.replace("def Switch.elim", "@[elab_as_elim]\ndef Switch.elim")
    cases.append((
        "09_dependent_motive_without_elab_as_elim_refused",
        write_case("09_dependent_motive_without_elab_as_elim_refused", dep_without),
        False,
        "seed",
    ))
    cases.append((
        "10_dependent_motive_with_elab_as_elim_accepted",
        write_case("10_dependent_motive_with_elab_as_elim_accepted", dep_with),
        True,
        "seed",
    ))

    # 11..15: Negative differential controls (must be refused by pin AND both native frontends).
    negatives = {
        "11_neg_invalid_return_shape": (
            "inductive Bit where | zero | one\n"
            "@[cases_eliminator] def bad (b : Bit) : Bit := b\n"
        ),
        "12_neg_non_const_target_type": (
            "@[cases_eliminator] def badVar {α : Type} {m : α → Sort u} (a : ∀ x, m x) (x : α) : m x := a x\n"
        ),
        "13_neg_local_elab_as_elim": (
            "inductive Bit where | zero | one\n"
            "@[local elab_as_elim] def e {m : Bit → Sort u} (a : m .zero) (b : m .one) (x : Bit) : m x := x.casesOn a b\n"
        ),
        "14_neg_erase_cases_eliminator": (
            "inductive Bit where | zero | one\n"
            "@[cases_eliminator] def e {m : Bit → Sort u} (a : m .zero) (b : m .one) (x : Bit) : m x := x.casesOn a b\n"
            "attribute [-cases_eliminator] e\n"
        ),
        "15_neg_disabled_option_rejects_custom_alt": (
            "inductive Bit where | zero | one\n"
            "@[cases_eliminator] def e {m : Bit → Sort u} (hi : m .one) (lo : m .zero) (x : Bit) : m x := x.casesOn lo hi\n"
            "set_option tactic.customEliminators false in\n"
            "def bad (x : Bit) : Bit := by cases x with | hi => exact .one | lo => exact .zero\n"
        ),
    }
    for name, text in negatives.items():
        cases.append((name, write_case(name, text), False, "seed"))

    return cases


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--fln", required=True)
    parser.add_argument("--native-lean", required=True)
    parser.add_argument("--pin-lean", required=True)
    parser.add_argument("--out-dir", required=True)
    args = parser.parse_args()

    fln_bin = pathlib.Path(args.fln)
    native_lean_bin = pathlib.Path(args.native_lean)
    pin_lean_bin = pathlib.Path(args.pin_lean)
    run_id = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    out_dir = pathlib.Path(args.out_dir) / run_id
    inputs_dir = out_dir / "inputs"
    streams_dir = out_dir / "streams"
    inputs_dir.mkdir(parents=True, exist_ok=True)
    streams_dir.mkdir(parents=True, exist_ok=True)

    commit, dirty_paths = git_info()
    _, pin_ver_out, _, _ = run_cmd([str(pin_lean_bin), "--version"])
    meta = {
        "schema": "fln.w6.custom-eliminators-matrix/1",
        "run_id": run_id,
        "commit": commit,
        "dirty_paths": dirty_paths,
        "pin_lean_path": str(pin_lean_bin),
        "pin_lean_version": pin_ver_out.decode("utf-8", "replace").strip(),
        "pin_lean_sha256": sha256_file(pin_lean_bin),
        "fln_bin": str(fln_bin),
        "fln_sha256": sha256_file(fln_bin),
        "native_lean_bin": str(native_lean_bin),
        "native_lean_sha256": sha256_file(native_lean_bin),
        "prelude_path": str(PRELUDE_PATH),
        "prelude_sha256": sha256_file(PRELUDE_PATH),
        "host_limits": host_limits(),
    }

    events = []
    first_discrepancy = None

    def save_stream(prefix: str, out: bytes, err: bytes):
        out_p = streams_dir / f"{prefix}.stdout"
        err_p = streams_dir / f"{prefix}.stderr"
        out_p.write_bytes(out)
        err_p.write_bytes(err)
        return str(out_p), str(err_p)

    # Run differential matrix cases.
    cases = build_cases(inputs_dir)
    for case_name, path, expect_ok, mode in cases:
        input_hash = sha256_file(path)
        pin_cmd = [str(pin_lean_bin), str(path)]
        fln_cmd = [str(fln_bin), "check-source", "--json", str(path)]
        nlean_cmd = [str(native_lean_bin), str(path)]

        pin_rc, pin_out, pin_err, pin_ms = run_cmd(pin_cmd)
        fln_rc, fln_out, fln_err, fln_ms = run_cmd(fln_cmd)
        nl_rc, nl_out, nl_err, nl_ms = run_cmd(nlean_cmd)

        pin_s = save_stream(f"{case_name}.pin", pin_out, pin_err)
        fln_s = save_stream(f"{case_name}.fln", fln_out, fln_err)
        nl_s = save_stream(f"{case_name}.native_lean", nl_out, nl_err)

        pin_ok = pin_rc == 0
        fln_ok = fln_rc == 0
        nl_ok = nl_rc == 0
        passed = (pin_ok == expect_ok) and (fln_ok == expect_ok) and (nl_ok == expect_ok)
        discrepancy = None
        if not passed:
            discrepancy = (
                f"expected_ok={expect_ok}, pin_rc={pin_rc}, fln_rc={fln_rc}, native_lean_rc={nl_rc}"
            )
            if first_discrepancy is None:
                first_discrepancy = {"case": case_name, "detail": discrepancy}

        events.append({
            "case": case_name,
            "mode": mode,
            "input_path": str(path),
            "input_sha256": input_hash,
            "expected_ok": expect_ok,
            "pin": {"cmd": pin_cmd, "rc": pin_rc, "ms": pin_ms, "streams": pin_s},
            "fln": {"cmd": fln_cmd, "rc": fln_rc, "ms": fln_ms, "streams": fln_s},
            "native_lean": {"cmd": nlean_cmd, "rc": nl_rc, "ms": nl_ms, "streams": nl_s},
            "status": "pass" if passed else "fail",
            "discrepancy": discrepancy,
        })

    # Untouched full vendor/lean4-src/src/Init/Prelude.lean frontier check on both native frontends
    # plus fresh-process repeat after stop.
    prelude_hash = sha256_file(PRELUDE_PATH)
    for rep in [1, 2]:
        case_name = f"16_untouched_prelude_frontier_run{rep}"
        fln_cmd = [str(fln_bin), "check-source", "--json", str(PRELUDE_PATH)]
        nlean_cmd = [str(native_lean_bin), str(PRELUDE_PATH)]
        fln_rc, fln_out, fln_err, fln_ms = run_cmd(fln_cmd)
        nl_rc, nl_out, nl_err, nl_ms = run_cmd(nlean_cmd)
        fln_s = save_stream(f"{case_name}.fln", fln_out, fln_err)
        nl_s = save_stream(f"{case_name}.native_lean", nl_out, nl_err)
        fln_text = (fln_out + fln_err).decode("utf-8", "replace").strip()
        nl_text = (nl_out + nl_err).decode("utf-8", "replace").strip()
        advanced = (
            fln_rc != 0
            and nl_rc != 0
            and "command 130, byte 49479" in fln_text
            and "Init/Prelude.lean:1224:0:" in nl_text
        )
        discrepancy = None if advanced else f"fln={fln_text!r} native_lean={nl_text!r}"
        if not advanced and first_discrepancy is None:
            first_discrepancy = {"case": case_name, "detail": discrepancy}
        events.append({
            "case": case_name,
            "mode": "prelude_full_frontier",
            "input_path": str(PRELUDE_PATH),
            "input_sha256": prelude_hash,
            "expected": "advance past cmd 122 byte 47808 to cmd 130 byte 49479 / line 1224",
            "fln": {
                "cmd": fln_cmd,
                "rc": fln_rc,
                "ms": fln_ms,
                "stdout_preview": fln_text[:400],
                "streams": fln_s,
            },
            "native_lean": {
                "cmd": nlean_cmd,
                "rc": nl_rc,
                "ms": nl_ms,
                "output_preview": nl_text[:400],
                "streams": nl_s,
            },
            "status": "pass" if advanced else "fail",
            "discrepancy": discrepancy,
        })

    ndjson_path = out_dir / "events.ndjson"
    with ndjson_path.open("w", encoding="utf-8") as f:
        f.write(json.dumps({"type": "meta", **meta}) + "\n")
        for ev in events:
            f.write(json.dumps({"type": "case", **ev}) + "\n")

    passed_count = sum(1 for e in events if e["status"] == "pass")
    total_count = len(events)
    summary_lines = [
        f"# W6 Custom Eliminators Differential Matrix ({run_id})",
        "",
        f"- Commit: `{commit}`",
        f"- Pin: `{meta['pin_lean_version']}` (`{meta['pin_lean_sha256'][:16]}...`)",
        f"- `fln`: `{meta['fln_sha256'][:16]}...`",
        f"- native `lean`: `{meta['native_lean_sha256'][:16]}...`",
        f"- Untouched `Init/Prelude.lean`: `{prelude_hash[:16]}...`",
        f"- Result: **{passed_count}/{total_count} PASS**, first discrepancy: `{first_discrepancy}`",
        "",
        "| Case | Status | Pin rc (ms) | fln rc (ms) | native lean rc (ms) |",
        "| --- | --- | --- | --- | --- |",
    ]
    for ev in events:
        pin_cell = (
            f"{ev['pin']['rc']} ({ev['pin']['ms']})" if "pin" in ev else "n/a (frontier)"
        )
        summary_lines.append(
            f"| `{ev['case']}` | {ev['status']} | {pin_cell} | "
            f"{ev['fln']['rc']} ({ev['fln']['ms']}) | "
            f"{ev['native_lean']['rc']} ({ev['native_lean']['ms']}) |"
        )
    summary_path = out_dir / "summary.md"
    summary_path.write_text("\n".join(summary_lines) + "\n", encoding="utf-8")

    print(f"OUT_DIR={out_dir}")
    print(f"RESULT={passed_count}/{total_count} FIRST_DISCREPANCY={first_discrepancy}")
    if passed_count != total_count:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
