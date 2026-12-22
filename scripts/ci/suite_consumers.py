#!/usr/bin/env -S python3 -I -S
"""Test-only witness for the host fln-cli build. Run with python3 -I -S.

The graph can establish a selected dependency and the presence of its
consumer. Only the corresponding process tests establish exercised behavior.
"""
from pathlib import Path
import json
import subprocess


ROOT = Path(__file__).resolve().parents[2]
CLI = ROOT / "crates/fln-cli"
REQUIRED = {
    "asupersync": {"slim-runtime-profile", "full-runtime"},
    "fastmcp-core": set(),
    "fastmcp-protocol": set(),
    "fastmcp-server": {"legacy-2024-11-05"},
    "fastmcp-transport": set(),
    "franken-decision": set(),
    "franken-evidence": set(),
    "franken-kernel": set(),
}
CONSUMER_CALLS = {
    "asupersync": ("src/mcp_server.rs", "RuntimeBuilder::current_thread()"),
    "fastmcp-core": ("src/mcp_server.rs", "ctx: &McpContext"),
    "fastmcp-protocol": ("src/mcp_server.rs", ".protocol_policy(ProtocolPolicy::Auto)"),
    "fastmcp-server": ("src/mcp_server.rs", 'Server::new("fln-envoy"'),
    "fastmcp-transport": ("src/mcp_server.rs", "NativePipeReader::from_stdin("),
    "franken-decision": ("src/cache_cli.rs", "franken_decision::Posterior::new("),
    "franken-evidence": ("src/cache_cli.rs", "franken_evidence::EvidenceLedger"),
    "franken-kernel": ("src/cache_cli.rs", "franken_kernel::DecisionId::from_raw("),
}


def run(*argv):
    return subprocess.check_output(argv, cwd=ROOT, text=True, timeout=90).strip()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def bindings(kind):
    result = {}
    for line in (ROOT / "SUITE.lock").read_text().splitlines():
        if line.startswith(kind + " "):
            _, key, *fields = line.split()
            require(key not in result, f"duplicate {kind} {key}")
            result[key] = dict(field.split("=", 1) for field in fields)
    return result


def classify(name, declaration, active, revision, expected, source):
    if declaration is None:
        return "no direct edge"
    if declaration["kind"] is not None:
        return declaration["kind"] + "-only"
    if active is None:
        return "disabled optional" if declaration["optional"] else "unresolved"
    if revision != expected:
        return "wrong revision"
    if not REQUIRED[name] <= set(declaration["features"]) & active:
        return "feature disabled"
    if CONSUMER_CALLS[name][1] not in source:
        return "linked without consumer"
    return "linked with consumer"


def check_controls(edge, features, revision, mcp):
    # Vary one input from the real edge. All controls leave Cargo.lock intact.
    def observed(declaration=edge, active=features, actual=revision, source=mcp):
        return classify("asupersync", declaration, active, actual, revision, source)

    require(observed() == "linked with consumer", "missing positive control")
    cases = {
        "no direct edge": observed(declaration=None),
        "dev-only": observed(declaration=dict(edge, kind="dev")),
        "disabled optional": observed(declaration=dict(edge, optional=True), active=None),
        "feature disabled": observed(active=features - {"full-runtime"}),
        "wrong revision": observed(actual=("1" if revision[0] == "0" else "0") + revision[1:]),
        "linked without consumer": observed(source=mcp.replace(CONSUMER_CALLS["asupersync"][1], "")),
    }
    for expected, result in cases.items():
        require(expected == result, f"expected {expected}, observed {result}")
    return cases


def inspect():
    target, = [line.split()[1] for line in run("rustc", "-vV").splitlines()
               if line.startswith("host:")]
    meta = json.loads(run("cargo", "metadata", "--format-version", "1", "--locked",
                          "--offline", "--filter-platform", target))
    packages = {pkg["id"]: pkg for pkg in meta["packages"]}
    cli, = [pkg for pkg in packages.values() if pkg["name"] == "fln-cli"
            and Path(pkg["manifest_path"]) == CLI / "Cargo.toml"]
    nodes = {node["id"]: node for node in meta["resolve"]["nodes"]}
    pins, crates = bindings("suite"), bindings("crate")

    # Metadata can unify features from other workspace members. Query the
    # selected normal edges of this package alone as a second, narrower view.
    tree = run("cargo", "tree", "--locked", "--offline", "--target", target,
               "--package", "fln-cli", "--edges", "normal",
               "--prefix", "depth", "--format", "{p}|{f}")
    features, linked = {}, set()
    for row in tree.splitlines():
        package, flags = row.removesuffix(" (*)").rsplit("|", 1)
        label = package.lstrip("0123456789")
        name = label.split()[0]
        if name not in crates:
            continue
        linked.add(name)
        if package == "1" + label:
            require(name not in features, f"ambiguous {name} in CLI tree")
            features[name] = set(flags.split(",")) - {""}
    require(features.keys() == REQUIRED.keys(), f"unexpected CLI suite edges: {sorted(features)}")

    def children(key):
        return {dep["pkg"] for dep in nodes[key]["deps"]
                if any(kind["kind"] is None for kind in dep["dep_kinds"])}

    direct = children(cli["id"])
    pending, seen = list(direct), set()
    while pending:
        key = pending.pop()
        if key not in seen:
            seen.add(key)
            pending.extend(children(key) - seen)
    selected = {}
    for key in seen:
        name = packages[key]["name"]
        if name in linked:
            require(name not in selected, f"multiple resolved packages named {name}")
            selected[name] = packages[key]
    require(selected.keys() == linked, "normal suite packages missing from metadata")
    require({packages[key]["name"] for key in direct} & crates.keys() == REQUIRED.keys(),
            "normal manifest and selected tree disagree")

    revisions = {}
    ledger = (ROOT / "UPSTREAM_LEDGER.md").read_text().splitlines()
    for name, package in sorted(selected.items()):
        owner = crates[name]["repo"]
        root = ROOT.parent / "franken_lean-suite" / owner
        pin = pins[owner]
        require(Path(pin["path"]).parts[-2:] == ("franken_lean-suite", owner),
                f"unexpected suite checkout for {owner}")
        manifest = Path(package["manifest_path"]).resolve()
        require(package["source"] is None and manifest.is_relative_to(root.resolve()),
                f"{name} is outside the pinned checkout")
        if owner not in revisions:
            revision = run("git", "-C", root, "rev-parse", "HEAD")
            require(revision == pin["commit"], f"wrong revision for {owner}")
            require(not run("git", "-C", root, "status", "--porcelain", "--untracked-files=no"),
                    f"tracked changes in {owner}")
            require(any(f"|repository={owner}|" in line and "|state=pinned-in-SUITE.lock|" in line
                        and revision in line for line in ledger), f"stale ledger pin for {owner}")
            revisions[owner] = revision

    require(revisions.keys() == {"asupersync", "fastmcp_rust"},
            f"review the CLI backend list in README.md and AGENTS.md: {sorted(revisions)}")
    unlinked = sorted(pins.keys() - revisions.keys())
    readme = " ".join((ROOT / "README.md").read_text().split())
    require(unlinked and ("no normal dependency on " + ", ".join(unlinked[:-1])
                          + " or " + unlinked[-1] + ".") in readme,
            "stale unlinked repository list in README.md")

    # These anchors identify the consumers, not evidence that a call ran.
    consumer_sources = {
        rel: (CLI / rel).read_text()
        for rel in sorted({rel for rel, _ in CONSUMER_CALLS.values()})
    }
    mcp = consumer_sources["src/mcp_server.rs"]
    for path, anchor in [
        ("lake_build.rs", ".open_child_region(asupersync::cx::ChildRegionSpec::inherit())"),
        ("source_check/lsp.rs", "root_cx.open_child_region(ChildRegionSpec::inherit())"),
    ]:
        require(anchor in (CLI / "src" / path).read_text(), f"missing region consumer in {path}")
    declarations = {}
    for name in REQUIRED:
        edge, = [dep for dep in cli["dependencies"] if dep["name"] == name and dep["kind"] is None]
        declarations[name] = edge
        owner = crates[name]["repo"]
        src_rel, _ = CONSUMER_CALLS[name]
        result = classify(name, edge, features[name], revisions[owner],
                          pins[owner]["commit"], consumer_sources[src_rel])
        require(result == "linked with consumer", f"{name}: {result}")
    controls = check_controls(declarations["asupersync"], features["asupersync"],
                              revisions["asupersync"], mcp)
    return {"target": target, "revisions": revisions, "controls": controls,
            "selectedFeatures": {name: sorted(flags) for name, flags in features.items()},
            "transitiveSuite": sorted(selected.keys() - features.keys()),
            "unlinkedRepositories": unlinked}


if __name__ == "__main__":
    try:
        print(json.dumps(inspect(), sort_keys=True))
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
        raise SystemExit(f"CLI suite graph unavailable: {error}") from error
