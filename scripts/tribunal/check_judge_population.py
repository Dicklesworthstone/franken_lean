#!/usr/bin/env -S python3 -I -S
"""Recheck a pinned library, independently of the receipt writer's discovery.

python3 -I -S scripts/tribunal/check_judge_population.py --fln target/release/fln \
    --toolchain ~/.elan/toolchains/leanprover--lean4---v4.36.0 \
    --mathlib /path/to/pinned/mathlib4 --run-dir /path/to/new-run --jobs 16

Omit --mathlib to measure only the toolchain. Each module is checked against
its own imports, since unrelated executables can each declare main. Select
--scope merged to require one environment. Neither mode measures parity
with leanchecker. Use a trusted local build as --fln.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import resource
import shutil
import subprocess
import sys
import time


REPO = Path(__file__).resolve().parents[2]
LIB = Path(".lake/build/lib/lean")
LOCK = REPO / "SUITE.lock"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(file):
    with file.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def capture_binary(source, out):
    require(source.is_file(), "expected a built fln executable")
    digest = sha(source)
    binary = out / "fln"
    with source.open("rb") as original, binary.open("xb") as copy:
        shutil.copyfileobj(original, copy)
    require(sha(binary) == digest, "candidate changed during capture")
    binary.chmod(0o500)
    return binary, digest


def git(root, *args):
    return subprocess.check_output(["git", "-C", root, *args], text=True).strip()


def source_snapshot():
    # Bind the checkout observed at launch separately from the binary. This
    # does not claim that a caller-supplied executable was built from it.
    paths = subprocess.check_output([
        "git", "-C", REPO, "ls-files", "-z", "--cached", "--others", "--exclude-standard",
        "--", "Cargo.toml", "Cargo.lock", "rust-toolchain.toml", "crates", "contracts",
        "scripts/tribunal/check_judge_population.py",
    ]).decode().split("\0")
    return {name: sha(REPO / name) for name in sorted(set(paths))
            if name.endswith((".rs", ".toml", ".lock", ".py", ".tsv"))}


def pin(kind):
    row, = [line for line in LOCK.read_text().splitlines() if line.startswith(kind + " ")]
    fields = dict(field.split("=", 1) for field in row.split()[2:])
    return {key: fields[key] for key in ("tag", "commit")}


def roots_for(toolchain, mathlib, reference, corpus):
    evidence = REPO / "crates/fln-conformance/evidence/mathlib_corpus"
    census = json.loads((evidence / (corpus["tag"] + ".json")).read_bytes())
    require(census["corpus_commit"] == corpus["commit"], "stale corpus census")
    require(census["reference_tag"] == reference["tag"], "stale reference census")
    require(sha(toolchain / "bin/lean") == census["lean_sha256"], "wrong Reference image")
    roots = {"toolchain": toolchain / "lib/lean"}
    excluded = {}
    if mathlib:
        require(git(mathlib, "rev-parse", "HEAD") == corpus["commit"], "wrong Mathlib revision")
        manifest = mathlib / "lake-manifest.json"
        committed = subprocess.check_output(["git", "-C", mathlib, "show", "HEAD:lake-manifest.json"])
        require(manifest.read_bytes() == committed, "modified Mathlib package manifest")
        packages = json.loads(committed)["packages"]
        revisions = {p["name"]: p["rev"] for p in packages}
        require(len(packages) == len(revisions) and revisions == census["packages"],
                "dependency set differs from the pinned census")
        # The enclosing root also contains Mathlib.olean and Cache/*.olean.
        roots["mathlib"] = mathlib / LIB
        if not (roots["mathlib"] / "Cache/Test.olean").exists():
            excluded["Cache.Test"] = "unbuilt cache-test executable in the pinned lakefile"
        for name, revision in sorted(revisions.items()):
            package = mathlib / ".lake/packages" / name
            require(git(package, "rev-parse", "HEAD") == revision, f"wrong {name} revision")
            library = package / LIB
            if not library.exists() and census["package_oleans"][name] == 0:
                excluded[name] = "no built library in the reviewed corpus census"
            else:
                roots[name] = library
    return roots, excluded, census


def canonical_name(parts):
    # fln.canon.name/1 string components. A.B and A/B are distinct.
    def length(n):
        return n.to_bytes(8, "little")

    def field(text):
        data = text.encode("utf-8")
        return length(len(data)) + data

    return (field("fln.canon.name") + b"\x01\x00" + length(len(parts))
            + b"".join(b"\x01" + field(part) for part in parts)).hex()


def inventory(roots, census):
    modules = {}
    reviewed = hashlib.sha256()
    # Reproduce materialize_mathlib_corpus.sh's ordered public path/size hash.
    # The census covers only the Mathlib subtree and its packages. Independently
    # include the enclosing umbrella and Cache objects in the required set.
    for label in sorted(roots, key=lambda key: (key != "mathlib", key)):
        root = roots[label]
        require(root.is_dir() and not root.is_symlink(), f"missing or linked library {root}")
        public = set()
        parts = {}
        pending = [root]
        while pending:
            for file in pending.pop().iterdir():
                require(not file.is_symlink(), f"linked input {file}")
                if file.is_dir():
                    pending.append(file)
                    continue
                for role, suffix in (("public", ".olean"), ("server", ".olean.server"),
                                     ("private", ".olean.private")):
                    if file.name.endswith(suffix):
                        require(file.is_file(), f"irregular input {file}")
                        name = file.relative_to(root).parts[:-1] + (file.name[:-len(suffix)],)
                        require(all(name), f"empty module component {file}")
                        if role == "public":
                            public.add(name)
                        parts.setdefault(name, {})[role] = [file.stat().st_size, sha(file)]
                        break
        if label == "mathlib":
            require(("Mathlib",) in public, "missing Mathlib.olean")
            tracked = git(root.parents[3], "ls-tree", "-r", "--name-only", "HEAD", "--",
                          "Mathlib", "Cache").splitlines()
            sources = {Path(p).with_suffix("").parts for p in tracked if p.endswith(".lean")}
            require(sum(p[0] == "Mathlib" for p in sources) == census["source_modules"]
                    and sources - {("Cache", "Test")} <= public,
                    "Mathlib source modules lack artifacts")
        else:
            expected = census["toolchain_oleans"] if label == "toolchain" else census["package_oleans"][label]
            require(len(public) == expected and public, f"unexpected module count in {root}")
        if label == "toolchain":
            require(sum(parts[name]["public"][0] for name in public) == census["toolchain_olean_bytes"],
                    "toolchain public byte count differs from the census")
        else:
            reviewed_paths = {}
            for name in public:
                if label == "mathlib" and (name[0] != "Mathlib" or len(name) == 1):
                    continue
                path = Path(*name[:-1], name[-1] + ".olean")
                reviewed_paths[path] = parts[name]["public"][0]
            prefix = "" if label == "mathlib" else f"pkg:{label}/"
            for path, size in sorted(reviewed_paths.items()):
                reviewed.update(f"{prefix}{path.as_posix()}\t{size}\n".encode())
        for name, files in parts.items():
            require(set(files) in ({"public"}, {"public", "server", "private"}),
                    f"incomplete companion set for {name}")
            key = canonical_name(name)
            require(key not in modules, f"duplicate module {name} in {root}")
            modules[key] = {"root": label, "name": name, "parts": files}
    if "mathlib" in roots:
        require(reviewed.hexdigest() == census["corpus_inventory_sha256"],
                "corpus path/size inventory differs from the pinned census")
    return modules


def reconcile(path, expected, result, *, scope):
    if scope == "closures":
        schema = "fln.check-olean.frontier-receipt/1"
        terminal, verified = "per-module-import-closure", "supplied-import-closures"
    else:
        require(scope == "merged", "unknown coverage scope")
        schema = "fln.check-olean.run-receipt/3"
        terminal, verified = "combined-environment", "supplied-roots"
    with path.open("rb") as stream:
        rows = [json.loads(line) for line in stream]
    require(result["schema"] == schema and rows
            and all(row["schema"] == schema and row["policy"] == "release" for row in rows),
            "wrong receipt scope or policy")
    summary = rows.pop()
    require(summary["kind"] == "summary" and summary["scope"] == terminal
            and summary["moduleRows"] == len(rows) and summary["chain"] == result["chain"],
            "missing or inconsistent terminal row")
    actual = {}
    for row in rows:
        require(row["kind"] == "module", "unexpected intermediate row")
        key = row["moduleNameCanonicalHex"]
        require(key not in actual, f"duplicate receipt key {key}")
        actual[key] = row
    for key in sorted(expected.keys() ^ actual.keys()):
        raise ValueError(f"population difference at {key}: expected={key in expected}")
    coverage = result["coverage"]
    require(coverage["schema"] == "fln.check-olean.receipt-coverage/1"
            and coverage["scope"] == verified and coverage["verified"] is True
            and len(coverage["importRows"]) == len(rows),
            "missing verified import graph")
    for index, edges in enumerate(coverage["importRows"]):
        require(all(type(edge) is int and 0 <= edge < len(rows) and edge != index for edge in edges),
                f"invalid import index for {rows[index]['module']}")
    reused = {key: 0 for key in actual}
    indices = {key: i for i, key in enumerate(actual)}
    identities = set()
    for entry in coverage["prior"]:
        module, origin = entry["moduleHex"], entry["originHex"]
        require(module in actual and origin in actual and module != origin, "unattributed repeat")
        if scope == "closures":
            pending = [indices[module]]
            seen = set()
            while pending:
                index = pending.pop()
                if index not in seen:
                    seen.add(index)
                    pending.extend(coverage["importRows"][index])
            require(indices[origin] in seen, "prior owner outside the import closure")
        identity = (module, entry["declarationHex"])
        require(identity not in identities, "duplicate prior attribution")
        identities.add(identity)
        reused[module] += 1
    fresh = 0
    for key, row in actual.items():
        policy = row["checkerPolicy"]
        require(policy["skipped"] == 0 and policy["checkerSelected"] == policy["fullPolicy"]
                and policy["fullPolicy"] + reused[key] == row["declarationsChecked"],
                f"unaccounted declaration in {row['module']}")
        fresh += policy["fullPolicy"]
    require(fresh == coverage["freshDecisions"] == summary["checkerPolicy"]["checkerSelected"]
            and len(identities) == coverage["identicalPriorAdmissions"]
            and fresh + len(identities) == summary["declarationsChecked"] == result["declarationsChecked"]
            and result["moduleRows"] == len(rows),
            "run totals disagree with decisions")
    return len(rows), fresh, len(coverage["prior"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("fln", "toolchain", "mathlib", "run-dir"):
        parser.add_argument("--" + key, type=Path, required=key != "mathlib")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--scope", choices=("closures", "merged"), default="closures")
    args = parser.parse_args()
    require(args.jobs > 0, "jobs must be positive")
    out = args.run_dir.resolve()
    out.mkdir(parents=True, exist_ok=False)
    binary, digest = capture_binary(args.fln.resolve(strict=True), out)
    reference, corpus = pin("reference"), pin("corpus")
    identity = json.loads(subprocess.check_output([binary, "identity", "--json"]))
    require(identity["reference"] == reference and identity["corpus"] == corpus, "binary pin drift")
    roots, excluded, census = roots_for(args.toolchain, args.mathlib, reference, corpus)
    expected = inventory(roots, census)
    budget = sum(n for module in expected.values() for n, _ in module["parts"].values())
    receipt = out / "release.jsonl"
    command = [str(binary), "check-olean", "--json", "--policy", "release",
               "--jobs", str(args.jobs), "--max-bytes", str(budget)]
    if args.scope == "closures":
        command += ["--continue", "--progress"]
    inputs = {"schema": "fln.judge-inputs/1", "roots": {k: str(p.resolve()) for k, p in roots.items()},
              "excluded": excluded, "binary": digest, "lock": sha(LOCK),
              "source": git(REPO, "rev-parse", "HEAD"), "dirty": git(REPO, "status", "--short"),
              "checkoutSha256": source_snapshot(), "seed": None, "policy": "release",
              "frontierMemoryBytes": os.environ.get("FLN_FRONTIER_MAX_MEMORY_BYTES"),
              "limits": {name: resource.getrlimit(getattr(resource, name))
                         for name in ("RLIMIT_AS", "RLIMIT_CPU", "RLIMIT_STACK", "RLIMIT_NOFILE")},
              "command": command, "host": platform.node(), "modules": expected, "scope": args.scope}
    with (out / "inputs.json").open("x") as stream:
        json.dump(inputs, stream, sort_keys=True)
    print(f"Expected {len(expected)} modules, {budget} bytes under {len(roots)} roots", flush=True)
    for stage, option in (("acceptance", "--receipts"), ("coverage", "--verify-receipts")):
        require(sha(binary) == digest and sha(LOCK) == inputs["lock"], "binary or lock drift")
        argv = command + [option, str(receipt), *map(str, roots.values())]
        stdout, stderr = out / (stage + ".json"), out / (stage + ".stderr")
        start = time.monotonic()
        with stdout.open("xb") as response, stderr.open("xb") as errors:
            code = subprocess.run(argv, stdout=response, stderr=errors).returncode
        event = {"schema": "fln.judge-stage/1", "stage": stage, "argv": argv, "exit": code,
                 "expected": "complete", "case": "combined" if args.mathlib else "toolchain",
                 "scope": args.scope,
                 "seconds": time.monotonic() - start, "stdout": sha(stdout), "stderr": sha(stderr),
                 "receipt": sha(receipt) if receipt.is_file() else None, "inputs": sha(out / "inputs.json")}
        try:
            if code:
                event["observed"] = {1: "failed", 2: "usage", 3: "inconclusive",
                                     4: "internal-fault", 5: "unsupported"}.get(code, "interrupted")
                with stderr.open(errors="replace") as errors:
                    detail = errors.read(2048)
                event["firstDifference"] = detail or f"process exit {code}"
                report = {}
                if args.scope == "closures" and stdout.stat().st_size:
                    try:
                        report = json.loads(stdout.read_bytes())
                    except ValueError:
                        event["firstDifference"] = "interrupted JSON response"
                if "rows" in report:
                    event["outcomes"] = {key: report[key] for key in
                                         ("accepted", "failed", "inconclusive", "internalFault", "blocked")}
                    event["firstDifference"] = next((row for row in report["rows"]
                                                     if row["verdict"] != "accepted"), detail)
                print(f"{stage} {event['observed']} (exit {code}). See {stderr}", file=sys.stderr)
                return code if code > 0 else 4
            require(sha(binary) == inputs["binary"] and sha(LOCK) == inputs["lock"], "binary or lock drift")
            result = json.loads(stdout.read_bytes())
            require(result["authority"] is True and result["outcome"] == "complete"
                    and result["policy"] == "release" and event["receipt"], "non-authoritative result")
            if stage == "acceptance":
                original = event["receipt"]
                print("Release check accepted. Verifying coverage.", flush=True)
            else:
                require(event["receipt"] == original, "receipt changed during replay")
                counts = reconcile(receipt, expected, result["receipts"], scope=args.scope)
                if args.scope == "closures":
                    require(result["accepted"] == result["modules"] == counts[0]
                            and result["acceptedDeclarations"] == counts[1] + counts[2],
                            "frontier totals disagree with recheck")
                else:
                    require(sum(map(len, result["receipts"]["coverage"]["importRows"])) == result["importsResolved"],
                            "import edge count disagrees with recheck")
                require(inventory(roots, census) == expected, "materialized inputs changed during replay")
            event.update(observed="complete", firstDifference=None)
        except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
            event.update(observed="unverified", firstDifference=str(error))
            raise
        finally:
            with (out / "events.jsonl").open("a") as log:
                print(json.dumps(event, sort_keys=True), file=log)
    print("Coverage verified for %d modules, %d fresh decisions and %d identical prior admissions" % counts)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
        sys.exit(f"Judge population unavailable: {error}")
