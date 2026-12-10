//! Seeded-violation tests for the dependency-closure audit (bead franken_lean-xwf):
//! Cargo.lock ⇄ CLOSURE_ALLOWLIST ⇄ SUITE.lock ⇄ rust-toolchain.toml, exercised through
//! the full `checks::run` gate exactly as CI runs it.

#![forbid(unsafe_code)]

use std::fs::{self, OpenOptions};
use std::io::Write;
use std::ops::Deref;

use structure_guard::checks::{self, RunOutcome};
use structure_guard::contract_handoff::{
    REQUIRED_OUTPUTS, SCHEMA_DEFINITION as HANDOFF_SCHEMA_DEFINITION,
};
use structure_guard::contract_inventory::{SCHEMA_DEFINITION, canonical_inventory_text};
use structure_guard::scratch::{CLOSURE_PREFIX, ScratchRoot};
use structure_guard::{
    ABI_TARGET_LAYOUT_FILE, CONTRACT_HANDOFF_FILE, CONTRACT_HANDOFF_POLICY_FILE,
    CONTRACT_HANDOFF_SCHEMA_FILE, CONTRACT_INVENTORY_FILE, CONTRACT_INVENTORY_POLICY_FILE,
    CONTRACT_INVENTORY_SCHEMA_FILE, EXTERN_BUILTIN_ENVIRONMENT_FILE, OLEAN_ILEAN_FORMAT_FILE,
};

/// A fixture root that reclaims itself when its test passes and is retained when the test fails
/// (bead `franken_lean-s2sn`). The fence, the `Drop` body and the retention message live once in
/// `structure_guard::scratch`; this file holds no second copy of them.
///
/// This was the largest unrepaired producer in the workspace: **3,776 directories / 2,486.9 MiB
/// allocated** on 2026-07-28, still growing that afternoon. It is larger than the
/// `contract-handoff-` pile by allocated bytes despite being a fortieth of it by *apparent*
/// bytes, which is the whole reason `st_blocks` is the measure and `st_size` is not.
fn materialize(tag: &str, files: &[(String, String)]) -> ScratchRoot {
    let root = ScratchRoot::create(CLOSURE_PREFIX, "closure", tag).expect("create fixture root");
    let mut rendered_files: Vec<(String, String)> = files
        .iter()
        .map(|(rel, content)| {
            (
                rel.clone(),
                content.replace(
                    "@FIXTURE_ROOT@",
                    root.to_str().expect("temporary fixture root is UTF-8"),
                ),
            )
        })
        .collect();
    if !rendered_files
        .iter()
        .any(|(path, _)| path == CONTRACT_INVENTORY_FILE)
    {
        let source = |path: &str| {
            rendered_files
                .iter()
                .find(|(candidate, _)| candidate == path)
                .map(|(_, content)| content.as_str())
        };
        if let (
            Some(suite_lock),
            Some(schema),
            Some(policy),
            Some(abi_target_layout),
            Some(olean_ilean_format),
            Some(extern_builtin_environment),
        ) = (
            source("SUITE.lock"),
            source(CONTRACT_INVENTORY_SCHEMA_FILE),
            source(CONTRACT_INVENTORY_POLICY_FILE),
            source(ABI_TARGET_LAYOUT_FILE),
            source(OLEAN_ILEAN_FORMAT_FILE),
            source(EXTERN_BUILTIN_ENVIRONMENT_FILE),
        ) && let Ok(inventory) = canonical_inventory_text(
            suite_lock,
            schema,
            policy,
            abi_target_layout,
            olean_ilean_format,
            extern_builtin_environment,
        ) {
            rendered_files.push((CONTRACT_INVENTORY_FILE.to_string(), inventory));
        }
    }
    for (rel, rendered) in &rendered_files {
        let path = root.join(rel);
        fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
        let mut f = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&path)
            .expect("create fixture file without overwrite");
        f.write_all(rendered.as_bytes()).expect("write");
    }
    if !rendered_files
        .iter()
        .any(|(path, _)| path == CONTRACT_HANDOFF_FILE)
    {
        let _ = structure_guard::contract_handoff::publish(&root);
    }
    root
}

const GRAPH: &str = "\
	schema fln-workspace-graph/1
	crate fln-core rank=0 kind=ordinary
	crate fln-hash rank=1 kind=ordinary
	crate fln-bignum rank=1 kind=ordinary
	crate fln-libm rank=1 kind=ordinary
	crate fln-bench rank=2 kind=ordinary
	crate fln-unsafe-abi rank=2 kind=unsafe-boundary
	crate fln-unsafe-region rank=2 kind=unsafe-boundary
	crate fln-rt rank=3 kind=ordinary
	crate fln-env rank=4 kind=ordinary
	crate fln-olean rank=5 kind=ordinary
	crate fln-kernel rank=6 kind=ordinary
	crate fln-checker rank=6 kind=ordinary
	crate fln-syntax rank=7 kind=ordinary
	crate fln-parse rank=8 kind=ordinary
	crate fln-elab rank=9 kind=ordinary
	crate fln-comp rank=10 kind=ordinary
	crate fln-vm rank=11 kind=ordinary
	crate fln-unsafe-jit rank=12 kind=unsafe-boundary
	crate fln-verdict rank=13 kind=ordinary
	crate fln-anvil rank=14 kind=ordinary
	crate fln-ledger rank=15 kind=ordinary
	crate fln-lake rank=16 kind=ordinary
	crate fln-server rank=17 kind=ordinary
	crate fln-trace rank=18 kind=ordinary
	crate fln rank=19 kind=ordinary
	crate fln-hound rank=20 kind=ordinary
	crate fln-doc rank=20 kind=ordinary
	crate fln-mcp rank=20 kind=ordinary
	crate fln-tui rank=20 kind=ordinary
	crate fln-cli rank=21 kind=ordinary
	crate fln-wasm rank=21 kind=ordinary
	crate fln-conformance rank=22 kind=ordinary
	prohibit fln-unsafe-* ->* fln-kernel
	prohibit fln-unsafe-* ->* fln-checker
	prohibit fln-kernel ->* fln-checker
	prohibit fln-checker ->* fln-kernel
	prohibit fln-checker ->* fln-olean
	prohibit fln-checker ->* fln-rt
	prohibit fln-checker ->* fln-unsafe-*
	allow-direct fln-kernel = fln-core, fln-hash, fln-bignum, fln-env
	allow-direct fln-checker = fln-core, fln-hash
	covenant fln-kernel max-loc=12000
	suite-dep asupersync
	";

const LEDGER: &str = "schema fln-unsafe-ledger/1\n";

const LIB: &str = "//! stub\n#![forbid(unsafe_code)]\n";
// Carries the SAFETY-note lint because FLN-STRUCT-040 requires every boundary root to
// enforce it or declare that it does not; a baseline fixture must satisfy every rule.
const BOUNDARY_LIB: &str =
    "//! boundary stub\n#![deny(unsafe_code)]\n#![deny(clippy::undocumented_unsafe_blocks)]\n";

const SUITE_LOCK: &str = "\
schema fln-suite-lock/1
rust-nightly nightly-2026-08-31
rust-release 1.100.0-nightly
rust-commit 90850177249efe0321573c569aec5d12b257f8d6
target x86_64-unknown-linux-gnu
suite asupersync commit=e464a484cb65c1a55be0d9c925e6e9c20318edcb path=/dp/asupersync
crate asupersync repo=asupersync
reference leanprover/lean4 tag=v4.32.0 commit=8c9756b28d64dab099da31a4c09229a9e6a2ef35 tree=ba16913719a2f6a15a826918fbe6ba9dd5413e91
corpus leanprover-community/mathlib4 tag=v4.32.0 commit=81a5d257c8e410db227a6665ed08f64fea08e997
";

const CONTRACT_INVENTORY_POLICY: &str = "\
schema fln-contract-inventory-policy/1
row abi-layout:target:0001 kind=abi-layout support=required target-class=certified abi-class=lp64-le
row artifact-format:ilean kind=artifact-format support=required target-class=none abi-class=none
row artifact-format:olean:target:0001 kind=artifact-format support=required target-class=certified abi-class=lp64-le
row corpus kind=corpus support=required target-class=none abi-class=none
row environment-census:builtin kind=environment-census support=required target-class=none abi-class=none
row environment-census:extern kind=environment-census support=required target-class=none abi-class=none
row reference kind=reference support=required target-class=none abi-class=none
row suite:asupersync kind=suite support=required target-class=none abi-class=none
row target:0001 kind=target support=required target-class=certified abi-class=none
row toolchain kind=toolchain support=required target-class=none abi-class=none
";

const ABI_TARGET_LAYOUT: &str = include_str!("../../../contracts/ABI_TARGET_LAYOUT.txt");
const OLEAN_ILEAN_FORMAT: &str = include_str!("../../../contracts/OLEAN_ILEAN_FORMAT.txt");
const EXTERN_BUILTIN_ENVIRONMENT: &str =
    include_str!("../../../contracts/EXTERN_BUILTIN_ENVIRONMENT.txt");

const TOOLCHAIN: &str =
    "[toolchain]\nchannel = \"nightly-2026-08-31\"\ncomponents = [\"rustfmt\", \"clippy\"]\n";

fn base_files() -> Vec<(String, String)> {
    let crates = [
        ("fln-core", false),
        ("fln-hash", false),
        ("fln-bignum", false),
        ("fln-libm", false),
        ("fln-bench", false),
        ("fln-unsafe-abi", true),
        ("fln-unsafe-region", true),
        ("fln-rt", false),
        ("fln-env", false),
        ("fln-olean", false),
        ("fln-kernel", false),
        ("fln-checker", false),
        ("fln-syntax", false),
        ("fln-parse", false),
        ("fln-elab", false),
        ("fln-comp", false),
        ("fln-vm", false),
        ("fln-unsafe-jit", true),
        ("fln-verdict", false),
        ("fln-anvil", false),
        ("fln-ledger", false),
        ("fln-lake", false),
        ("fln-server", false),
        ("fln-trace", false),
        ("fln", false),
        ("fln-hound", false),
        ("fln-doc", false),
        ("fln-mcp", false),
        ("fln-tui", false),
        ("fln-cli", false),
        ("fln-wasm", false),
        ("fln-conformance", false),
    ];
    let mut files = vec![
        (
            "Cargo.toml".to_string(),
            "[workspace]\nresolver = \"3\"\nmembers = [\"crates/*\", \"tools/*\"]\n".to_string(),
        ),
        ("ci/WORKSPACE_GRAPH.txt".to_string(), GRAPH.to_string()),
        ("ci/UNSAFE_LEDGER.txt".to_string(), LEDGER.to_string()),
        (
            CONTRACT_INVENTORY_SCHEMA_FILE.to_string(),
            SCHEMA_DEFINITION.to_string(),
        ),
        (
            CONTRACT_INVENTORY_POLICY_FILE.to_string(),
            CONTRACT_INVENTORY_POLICY.to_string(),
        ),
        (
            CONTRACT_HANDOFF_SCHEMA_FILE.to_string(),
            HANDOFF_SCHEMA_DEFINITION.to_string(),
        ),
        (
            CONTRACT_HANDOFF_POLICY_FILE.to_string(),
            include_str!("../../../ci/CONTRACT_HANDOFF_POLICY.txt").to_string(),
        ),
        (
            ABI_TARGET_LAYOUT_FILE.to_string(),
            ABI_TARGET_LAYOUT.to_string(),
        ),
        (
            OLEAN_ILEAN_FORMAT_FILE.to_string(),
            OLEAN_ILEAN_FORMAT.to_string(),
        ),
        (
            EXTERN_BUILTIN_ENVIRONMENT_FILE.to_string(),
            EXTERN_BUILTIN_ENVIRONMENT.to_string(),
        ),
        ("SUITE.lock".to_string(), SUITE_LOCK.to_string()),
        ("rust-toolchain.toml".to_string(), TOOLCHAIN.to_string()),
    ];
    for output in REQUIRED_OUTPUTS {
        if output.path == CONTRACT_INVENTORY_FILE {
            // `materialize` derives the canonical prerequisite after applying
            // fixture substitutions; never shadow it with a dummy output.
            continue;
        }
        if !files.iter().any(|(path, _)| path == output.path) {
            files.push((
                output.path.to_string(),
                format!("@generated fixture {}\n", output.key),
            ));
        }
    }
    let mut cargo_lock = "version = 4\n".to_string();
    let mut allowlist = "schema fln-closure-allowlist/1\n".to_string();
    for (name, boundary) in crates {
        files.push((
            format!("crates/{name}/Cargo.toml"),
            format!(
                "[package]\nname = \"{name}\"\nversion = \"0.0.0\"\nedition = \"2024\"\nlicense = \"MIT\"\npublish = false\n\n[dependencies]\n"
            ),
        ));
        files.push((
            format!("crates/{name}/src/lib.rs"),
            if boundary { BOUNDARY_LIB } else { LIB }.to_string(),
        ));
        cargo_lock.push_str(&format!(
            "\n[[package]]\nname = \"{name}\"\nversion = \"0.0.0\"\n"
        ));
        allowlist.push_str(&format!(
            "package {name} version=0.0.0 source=workspace checksum=- license=MIT build-script=no proc-macro=no native-link=no unsafe-audit={} policy=runtime owner=franken_lean upgrade=workspace reason=fixture\n",
            if boundary { "deny-ledgered" } else { "forbid" }
        ));
    }
    files.push(("Cargo.lock".to_string(), cargo_lock));
    files.push(("ci/CLOSURE_ALLOWLIST.txt".to_string(), allowlist));
    // FLN-STRUCT-042 requires the independent checker's reading-path guard wherever
    // fln-checker exists; the fixture carries the repository's own.
    for (rel, text) in [
        (
            "crates/fln-conformance/tests/checker_reader_closure.rs",
            include_str!("../../../crates/fln-conformance/tests/checker_reader_closure.rs"),
        ),
        (
            "crates/fln-conformance/src/bin/checker-reader-probe.rs",
            include_str!("../../../crates/fln-conformance/src/bin/checker-reader-probe.rs"),
        ),
    ] {
        files.push((rel.to_string(), text.to_string()));
    }
    files
}

/// A guard run together with the fixture it ran against.
///
/// The fixture must outlive the *assertions*, not merely the guard invocation: a closure test
/// asserts on the outcome after `run_with` returns, so binding the root inside `run_with` would
/// reclaim it before the assertion that fails — losing exactly the workspace a failing run wants
/// inspected. Deref-transparent to [`RunOutcome`], so `codes(&out)` and `out.findings` at the
/// eighteen call sites are unchanged.
struct FixtureRun {
    outcome: RunOutcome,
    _root: ScratchRoot,
}

impl Deref for FixtureRun {
    type Target = RunOutcome;

    fn deref(&self) -> &RunOutcome {
        &self.outcome
    }
}

fn run_with(tag: &str, mutate: impl FnOnce(&mut Vec<(String, String)>)) -> FixtureRun {
    let mut files = base_files();
    mutate(&mut files);
    let root = materialize(tag, &files);
    let outcome = checks::run(&root).expect("guard runs");
    FixtureRun {
        outcome,
        _root: root,
    }
}

fn codes(outcome: &RunOutcome) -> Vec<&'static str> {
    outcome.findings.iter().map(|f| f.code).collect()
}

fn replace(files: &mut Vec<(String, String)>, rel: &str, content: &str) {
    files.retain(|(path, _)| path != rel);
    files.push((rel.to_string(), content.to_string()));
}

fn append(files: &mut [(String, String)], rel: &str, content: &str) {
    files
        .iter_mut()
        .find(|(path, _)| path == rel)
        .expect("fixture file exists")
        .1
        .push_str(content);
}

fn replace_fragment(files: &mut [(String, String)], rel: &str, before: &str, after: &str) {
    let content = &mut files
        .iter_mut()
        .find(|(path, _)| path == rel)
        .expect("fixture file exists")
        .1;
    assert!(content.contains(before), "fixture fragment exists");
    *content = content.replacen(before, after, 1);
}

fn add_asupersync_dependency(files: &mut Vec<(String, String)>, declared_path: &str) {
    replace_fragment(
        files,
        "SUITE.lock",
        "path=/dp/asupersync",
        "path=@FIXTURE_ROOT@/suite/asupersync",
    );
    replace_fragment(
        files,
        "crates/fln-core/Cargo.toml",
        "\n[dependencies]\n",
        &format!("\n[dependencies]\nasupersync = {{ path = \"{declared_path}\" }}\n"),
    );
    replace_fragment(
        files,
        "Cargo.lock",
        "name = \"fln-core\"\nversion = \"0.0.0\"\n",
        "name = \"fln-core\"\nversion = \"0.0.0\"\ndependencies = [\n \"asupersync\",\n]\n",
    );
    append(
        files,
        "Cargo.lock",
        "\n[[package]]\nname = \"asupersync\"\nversion = \"0.1.0\"\n",
    );
    append(
        files,
        "ci/CLOSURE_ALLOWLIST.txt",
        "package asupersync version=0.1.0 source=suite checksum=- license=MIT build-script=no proc-macro=no native-link=no unsafe-audit=external policy=runtime owner=asupersync upgrade=suite-lock reason=pinned fixture\n",
    );
    files.push((
        "suite/asupersync/Cargo.toml".to_string(),
        "[package]\nname = \"asupersync\"\nversion = \"0.1.0\"\nedition = \"2024\"\nlicense = \"MIT\"\npublish = false\n\n[dependencies]\n".to_string(),
    ));
    files.push((
        "suite/asupersync/.git/HEAD".to_string(),
        "e464a484cb65c1a55be0d9c925e6e9c20318edcb\n".to_string(),
    ));
}

#[test]
fn clean_closure_passes() {
    let out = run_with("clean", |_| {});
    assert!(out.findings.is_empty(), "unexpected: {:?}", out.findings);
}

#[test]
fn unlisted_lock_package_is_flagged_and_recovers_when_allowlisted() {
    let out = run_with("unlisted", |files| {
        append(
            files,
            "Cargo.lock",
            "\n[[package]]\nname = \"rogue\"\nversion = \"0.1.0\"\n",
        );
    });
    assert_eq!(codes(&out), vec!["FLN-STRUCT-018"]);
    assert!(out.findings[0].detail.contains("rogue"));

    // Recovery: the same closure with a reviewed allowlist row goes green. The rogue
    // package must also be a declared workspace crate for source=workspace to hold.
    let out = run_with("unlisted-recovery", |files| {
        append(
            files,
            "Cargo.lock",
            "\n[[package]]\nname = \"rogue\"\nversion = \"0.1.0\"\n",
        );
        append(
            files,
            "ci/CLOSURE_ALLOWLIST.txt",
            "package rogue version=0.1.0 source=workspace checksum=- license=MIT build-script=no proc-macro=no native-link=no unsafe-audit=forbid policy=runtime owner=franken_lean upgrade=workspace reason=fixture\n",
        );
        let graph = GRAPH.replace(
            "suite-dep asupersync\n",
            "crate rogue rank=1 kind=ordinary\nsuite-dep asupersync\n",
        );
        replace(files, "ci/WORKSPACE_GRAPH.txt", &graph);
        files.push((
            "crates/rogue/Cargo.toml".to_string(),
            "[package]\nname = \"rogue\"\nversion = \"0.1.0\"\nedition = \"2024\"\nlicense = \"MIT\"\npublish = false\n\n[dependencies]\n".to_string(),
        ));
        files.push(("crates/rogue/src/lib.rs".to_string(), LIB.to_string()));
    });
    assert!(out.findings.is_empty(), "unexpected: {:?}", out.findings);
}

#[test]
fn registry_sourced_package_is_prohibited_outright() {
    let out = run_with("registry", |files| {
        append(
            files,
            "Cargo.lock",
            "\n[[package]]\nname = \"serde\"\nversion = \"1.0.219\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"5f0e2c6ed6606019b4e29e69dbaba95b11854410e5347d525002456dbbb786b6\"\n",
        );
    });
    assert_eq!(codes(&out), vec!["FLN-STRUCT-018"]);
    assert!(out.findings[0].detail.contains("registry"));
}

#[test]
fn malformed_cargo_lock_v4_is_a_typed_shape_finding() {
    for (tag, mutation) in [
        ("lock-missing-version", "missing"),
        ("lock-wrong-version", "wrong"),
        ("lock-duplicate-key", "duplicate"),
        ("lock-unterminated-array", "unterminated"),
    ] {
        let out = run_with(tag, |files| match mutation {
            "missing" => replace_fragment(files, "Cargo.lock", "version = 4\n", ""),
            "wrong" => replace_fragment(files, "Cargo.lock", "version = 4", "version = 3"),
            "duplicate" => replace_fragment(
                files,
                "Cargo.lock",
                "name = \"fln-core\"\nversion = \"0.0.0\"",
                "name = \"fln-core\"\nname = \"fln-core\"\nversion = \"0.0.0\"",
            ),
            "unterminated" => append(
                files,
                "Cargo.lock",
                "\n[[package]]\nname = \"partial\"\nversion = \"0.1.0\"\ndependencies = [\n \"fln-core\",\n",
            ),
            _ => unreachable!("closed mutation inventory"),
        });
        assert_eq!(
            codes(&out),
            vec!["FLN-STRUCT-016"],
            "{tag} did not fail as a typed lock shape: {:?}",
            out.findings
        );
    }
}

#[test]
fn stale_allowlist_row_is_flagged() {
    let out = run_with("stale-row", |files| {
        append(
            files,
            "ci/CLOSURE_ALLOWLIST.txt",
            "package ghost version=0.0.0 source=workspace checksum=- license=MIT build-script=no proc-macro=no native-link=no unsafe-audit=forbid policy=runtime owner=franken_lean upgrade=workspace reason=fixture\n",
        );
    });
    assert_eq!(codes(&out), vec!["FLN-STRUCT-019"]);
}

#[test]
fn version_mismatch_is_flagged() {
    let out = run_with("version-mismatch", |files| {
        replace_fragment(
            files,
            "Cargo.lock",
            "name = \"fln-core\"\nversion = \"0.0.0\"",
            "name = \"fln-core\"\nversion = \"0.0.1\"",
        );
    });
    assert_eq!(codes(&out), vec!["FLN-STRUCT-018"]);
    assert!(out.findings[0].detail.contains("0.0.1"));
}

#[test]
fn checksum_and_every_allowlist_policy_field_are_semantic() {
    let zero_checksum = "0".repeat(64);
    let checksum_after = format!("checksum={zero_checksum}");
    let mutations = [
        ("checksum", "checksum=-", checksum_after.as_str()),
        ("license", "license=MIT", "license=Apache-2.0"),
        ("build-script", "build-script=no", "build-script=yes"),
        ("proc-macro", "proc-macro=no", "proc-macro=yes"),
        ("native-link", "native-link=no", "native-link=yes"),
        (
            "unsafe-audit",
            "unsafe-audit=forbid",
            "unsafe-audit=external",
        ),
        ("policy", "policy=runtime", "policy=dev"),
        ("owner", "owner=franken_lean", "owner=another_team"),
        ("upgrade", "upgrade=workspace", "upgrade=suite-lock"),
    ];
    for (tag, before, after) in mutations {
        let out = run_with(tag, |files| {
            replace_fragment(files, "ci/CLOSURE_ALLOWLIST.txt", before, after);
        });
        assert_eq!(
            codes(&out),
            vec!["FLN-STRUCT-018"],
            "{tag} drift was not a single typed policy finding: {:?}",
            out.findings
        );
    }
}

#[test]
fn nightly_pin_mismatch_is_flagged() {
    let out = run_with("nightly-mismatch", |files| {
        replace(
            files,
            "rust-toolchain.toml",
            "[toolchain]\nchannel = \"nightly-2026-01-01\"\n",
        );
    });
    assert_eq!(codes(&out), vec!["FLN-STRUCT-020"]);
}

#[test]
fn suite_dependency_path_and_checkout_commit_are_authoritative() {
    let clean = run_with("suite-path-clean", |files| {
        add_asupersync_dependency(files, "@FIXTURE_ROOT@/suite/asupersync");
    });
    assert!(
        clean.findings.is_empty(),
        "exact suite binding must recover: {:?}",
        clean.findings
    );

    let wrong_path = run_with("suite-path-drift", |files| {
        add_asupersync_dependency(files, "@FIXTURE_ROOT@/suite/not-pinned");
        files.push((
            "suite/not-pinned/Cargo.toml".to_string(),
            "[package]\nname = \"asupersync\"\nversion = \"0.1.0\"\nedition = \"2024\"\nlicense = \"MIT\"\npublish = false\n\n[dependencies]\n"
                .to_string(),
        ));
    });
    assert_eq!(codes(&wrong_path), vec!["FLN-STRUCT-020"]);
    assert!(
        wrong_path.findings[0]
            .detail
            .contains("package→repo→SUITE.lock")
    );

    let wrong_commit = run_with("suite-commit-drift", |files| {
        add_asupersync_dependency(files, "@FIXTURE_ROOT@/suite/asupersync");
        replace(
            files,
            "suite/asupersync/.git/HEAD",
            "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\n",
        );
    });
    assert_eq!(codes(&wrong_commit), vec!["FLN-STRUCT-020"]);
    assert!(wrong_commit.findings[0].detail.contains("checkout HEAD"));
}

#[test]
fn suite_dep_and_suite_lock_must_agree_bidirectionally() {
    // Graph allows atp but SUITE.lock has no crate row for it.
    let out = run_with("graph-without-lock", |files| {
        let graph = format!("{GRAPH}suite-dep atp\n");
        replace(files, "ci/WORKSPACE_GRAPH.txt", &graph);
    });
    assert_eq!(codes(&out), vec!["FLN-STRUCT-020"]);

    // SUITE.lock pins a crate row the graph does not allow.
    let out = run_with("lock-without-graph", |files| {
        let graph = GRAPH.replace("suite-dep asupersync\n", "");
        replace(files, "ci/WORKSPACE_GRAPH.txt", &graph);
    });
    assert_eq!(codes(&out), vec!["FLN-STRUCT-020"]);
}

#[test]
fn missing_governance_files_degrade_to_findings_not_silence() {
    let out = run_with("missing-suite-lock", |files| {
        files.retain(|(rel, _)| rel != "SUITE.lock");
    });
    assert_eq!(codes(&out), vec!["FLN-STRUCT-016"]);
    assert!(out.findings[0].path.contains("SUITE.lock"));

    let out = run_with("missing-allowlist", |files| {
        files.retain(|(rel, _)| rel != "ci/CLOSURE_ALLOWLIST.txt");
    });
    assert_eq!(codes(&out), vec!["FLN-STRUCT-016"]);
}

#[test]
fn undeclared_build_script_is_flagged() {
    let out = run_with("build-script", |files| {
        files.push((
            "crates/fln-core/build.rs".to_string(),
            "#![forbid(unsafe_code)]\nfn main() {}\n".to_string(),
        ));
    });
    assert!(
        codes(&out).contains(&"FLN-STRUCT-018"),
        "expected build-script finding, got {:?}",
        out.findings
    );
}

const SERDE_CHECKSUM: &str = "5f0e2c6ed6606019b4e29e69dbaba95b11854410e5347d525002456dbbb786b6";
const BB_10_CHECKSUM: &str = "3078c7629b62d3f0439d1892204acaf4722ef9a126640836a75b38ce6fc36318";
const BB_12_CHECKSUM: &str = "d2f6c7dbe95a6ed650284924c8c9012b2048b99f08531b6d3955a3763055d860";

/// Add a SUITE.lock-pinned `asupersync` crate together with a reviewed, checksum-pinned
/// transitive crates.io closure (including two simultaneous versions of `block-buffer`)
/// and governed offline vendor metadata under `vendor/cargo` (no `.cargo/config.toml`).
fn add_allowlisted_suite_registry_closure(files: &mut Vec<(String, String)>) {
    add_asupersync_dependency(files, "@FIXTURE_ROOT@/suite/asupersync");
    replace_fragment(
        files,
        "Cargo.lock",
        "name = \"asupersync\"\nversion = \"0.1.0\"\n",
        "name = \"asupersync\"\nversion = \"0.1.0\"\ndependencies = [\n \"serde\",\n \"block-buffer 0.10.4\",\n \"block-buffer 0.12.1\",\n]\n",
    );
    append(
        files,
        "Cargo.lock",
        &format!(
            "\n[[package]]\nname = \"serde\"\nversion = \"1.0.219\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"{SERDE_CHECKSUM}\"\n\n[[package]]\nname = \"block-buffer\"\nversion = \"0.10.4\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"{BB_10_CHECKSUM}\"\n\n[[package]]\nname = \"block-buffer\"\nversion = \"0.12.1\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"{BB_12_CHECKSUM}\"\n"
        ),
    );
    append(
        files,
        "ci/CLOSURE_ALLOWLIST.txt",
        &format!(
            "package serde version=1.0.219 source=registry checksum={SERDE_CHECKSUM} license=MIT_OR_Apache-2.0 build-script=yes proc-macro=no native-link=no unsafe-audit=external policy=runtime owner=serde-rs upgrade=suite-lock reason=transitive dep of asupersync (fln-883f)\npackage block-buffer version=0.10.4 source=registry checksum={BB_10_CHECKSUM} license=MIT_OR_Apache-2.0 build-script=no proc-macro=no native-link=no unsafe-audit=external policy=runtime owner=RustCrypto upgrade=suite-lock reason=transitive dep of asupersync (fln-883f)\npackage block-buffer version=0.12.1 source=registry checksum={BB_12_CHECKSUM} license=MIT_OR_Apache-2.0 build-script=no proc-macro=no native-link=no unsafe-audit=external policy=runtime owner=RustCrypto upgrade=suite-lock reason=transitive dep of asupersync (fln-883f)\n"
        ),
    );
    files.push((
        "vendor/cargo/serde/.cargo-checksum.json".to_string(),
        format!("{{\"files\":{{}},\"package\":\"{SERDE_CHECKSUM}\"}}"),
    ));
    files.push((
        "vendor/cargo/block-buffer-0.10.4/.cargo-checksum.json".to_string(),
        format!("{{\"files\":{{}},\"package\":\"{BB_10_CHECKSUM}\"}}"),
    ));
    files.push((
        "vendor/cargo/block-buffer-0.12.1/.cargo-checksum.json".to_string(),
        format!("{{\"files\":{{}},\"package\":\"{BB_12_CHECKSUM}\"}}"),
    ));
}

#[test]
fn reviewed_checksum_pinned_suite_registry_closure_passes() {
    let out = run_with(
        "suite-registry-clean",
        add_allowlisted_suite_registry_closure,
    );
    assert!(
        out.findings.is_empty(),
        "expected reviewed checksum-pinned suite closure to pass, got {:?}",
        out.findings
    );
}

#[test]
fn registry_closure_rejects_unlisted_crate_version_drift_and_checksum_mismatch() {
    // 1. Unlisted transitive registry crate fails with FLN-STRUCT-018.
    let unlisted = run_with("registry-unlisted", |files| {
        add_allowlisted_suite_registry_closure(files);
        replace_fragment(
            files,
            "Cargo.lock",
            " \"block-buffer 0.12.1\",\n",
            " \"block-buffer 0.12.1\",\n \"sneaky\",\n",
        );
        append(
            files,
            "Cargo.lock",
            "\n[[package]]\nname = \"sneaky\"\nversion = \"0.1.0\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\"\n",
        );
    });
    assert_eq!(codes(&unlisted), vec!["FLN-STRUCT-018"]);
    assert!(unlisted.findings[0].detail.contains("sneaky"));

    // 2. Listed crate at an unlisted version fails with FLN-STRUCT-018.
    let wrong_version = run_with("registry-wrong-version", |files| {
        add_allowlisted_suite_registry_closure(files);
        replace_fragment(
            files,
            "Cargo.lock",
            "name = \"serde\"\nversion = \"1.0.219\"",
            "name = \"serde\"\nversion = \"1.0.220\"",
        );
    });
    assert_eq!(codes(&wrong_version), vec!["FLN-STRUCT-018"]);
    assert!(wrong_version.findings[0].detail.contains("1.0.220"));
    assert!(wrong_version.findings[0].detail.contains("1.0.219"));

    // 3. Listed crate with a mismatched checksum fails with FLN-STRUCT-018.
    let bad_checksum = run_with("registry-bad-checksum", |files| {
        add_allowlisted_suite_registry_closure(files);
        let tampered = "f".repeat(64);
        replace_fragment(files, "Cargo.lock", SERDE_CHECKSUM, &tampered);
    });
    assert_eq!(codes(&bad_checksum), vec!["FLN-STRUCT-018"]);
    assert!(bad_checksum.findings[0].detail.contains("checksum"));

    // 4. Git-sourced external crate stays prohibited even if allowlist names the crate.
    let git_source = run_with("registry-git-source", |files| {
        add_allowlisted_suite_registry_closure(files);
        replace_fragment(
            files,
            "Cargo.lock",
            "source = \"registry+https://github.com/rust-lang/crates.io-index\"",
            "source = \"git+https://github.com/serde-rs/serde#0123456789abcdef0123456789abcdef01234567\"",
        );
    });
    assert_eq!(codes(&git_source), vec!["FLN-STRUCT-018"]);
    assert!(git_source.findings[0].detail.contains("git"));
}

#[test]
fn registry_closure_enforces_suite_reachability_and_offline_vendoring() {
    // 1. An allowlisted registry crate NOT reachable from any suite crate is refused.
    let orphan = run_with("registry-orphan", |files| {
        add_allowlisted_suite_registry_closure(files);
        replace_fragment(files, "Cargo.lock", " \"serde\",\n", "");
    });
    assert_eq!(codes(&orphan), vec!["FLN-STRUCT-018"]);
    assert!(orphan.findings[0].detail.contains("not reachable"));

    // 2. Missing vendor/cargo offline directory is refused.
    let no_vendor = run_with("registry-no-vendor-dir", |files| {
        add_allowlisted_suite_registry_closure(files);
        files.retain(|(rel, _)| !rel.starts_with("vendor/cargo/"));
    });
    assert_eq!(codes(&no_vendor), vec!["FLN-STRUCT-018"]);
    assert_eq!(no_vendor.findings[0].path, "vendor/cargo");

    // 3. Vendored .cargo-checksum.json digest drift is refused.
    let bad_vendor = run_with("registry-vendor-checksum-drift", |files| {
        add_allowlisted_suite_registry_closure(files);
        let tampered = "e".repeat(64);
        replace(
            files,
            "vendor/cargo/serde/.cargo-checksum.json",
            &format!("{{\"files\":{{}},\"package\":\"{tampered}\"}}"),
        );
    });
    assert_eq!(codes(&bad_vendor), vec!["FLN-STRUCT-018"]);
    assert!(bad_vendor.findings[0].detail.contains("package digest"));

    // 4. Direct dependency from a workspace crate onto an allowlisted registry crate is refused.
    let direct_ws = run_with("registry-direct-workspace-dep", |files| {
        add_allowlisted_suite_registry_closure(files);
        replace_fragment(
            files,
            "Cargo.lock",
            "name = \"fln-core\"\nversion = \"0.0.0\"\ndependencies = [\n \"asupersync\",\n]\n",
            "name = \"fln-core\"\nversion = \"0.0.0\"\ndependencies = [\n \"asupersync\",\n \"serde\",\n]\n",
        );
    });
    assert!(
        direct_ws.findings.iter().any(
            |f| f.code == "FLN-STRUCT-018" && f.detail.contains("directly depends on registry")
        ),
        "expected direct workspace registry dep finding, got {:?}",
        direct_ws.findings
    );

    // 5. A stale registry allowlist row (one of two versions dropped from Cargo.lock) emits FLN-STRUCT-019.
    let stale_version = run_with("registry-stale-version", |files| {
        add_allowlisted_suite_registry_closure(files);
        replace_fragment(files, "Cargo.lock", " \"block-buffer 0.12.1\",\n", "");
        replace_fragment(
            files,
            "Cargo.lock",
            &format!(
                "\n[[package]]\nname = \"block-buffer\"\nversion = \"0.12.1\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"{BB_12_CHECKSUM}\"\n"
            ),
            "",
        );
    });
    assert_eq!(codes(&stale_version), vec!["FLN-STRUCT-019"]);
    assert!(stale_version.findings[0].detail.contains("block-buffer"));
}

// ---- suite packages in a subdirectory, inherited metadata, and root patches -----------------
//
// fastmcp_rust's packages live in `crates/<name>` of their repository, inherit `version` and
// `license` from `[workspace.package]`, and name asupersync by registry version, so admitting them
// needed three narrow extensions: a SUITE.lock `crate` row may name the package's subdirectory, a
// suite manifest's `x.workspace = true` resolves from the pinned repository's root, and the root
// manifest may `[patch.crates-io]` a suite package onto its own pinned checkout. Every cell below
// that passes has a sibling that must still refuse.

const SUBDIR_WORKSPACE_ROOT: &str = "[workspace]\nmembers = [\"crates/*\"]\n\n[workspace.package]\nversion = \"0.1.0\"\nlicense = \"MIT\"\n";
const SUBDIR_PACKAGE: &str = "[package]\nname = \"asupersync\"\nversion = \"0.1.0\"\nedition = \"2024\"\nlicense = \"MIT\"\npublish = false\n\n[dependencies]\n";
const INHERITING_PACKAGE: &str = "[package]\nname = \"asupersync\"\nversion.workspace = true\nedition = \"2024\"\nlicense.workspace = true\npublish = false\n\n[dependencies]\n";

/// The asupersync fixture with its package in `crates/asupersync` of the pinned checkout. `row`
/// is the SUITE.lock crate row, `declared` the dependency path, and the package manifest at the
/// subdirectory is `package`; the repository root becomes a workspace manifest.
fn add_subdir_asupersync(
    files: &mut Vec<(String, String)>,
    row: &str,
    declared: &str,
    package: &str,
) {
    add_asupersync_dependency(files, declared);
    replace_fragment(
        files,
        "SUITE.lock",
        "crate asupersync repo=asupersync\n",
        row,
    );
    replace(files, "suite/asupersync/Cargo.toml", SUBDIR_WORKSPACE_ROOT);
    files.push((
        "suite/asupersync/crates/asupersync/Cargo.toml".to_string(),
        package.to_string(),
    ));
}

const SUBDIR_ROW: &str = "crate asupersync repo=asupersync path=crates/asupersync\n";
const SUBDIR_DEP: &str = "@FIXTURE_ROOT@/suite/asupersync/crates/asupersync";

#[test]
fn a_suite_crate_row_binds_its_package_subdirectory_exactly() {
    let clean = run_with("subdir-clean", |files| {
        add_subdir_asupersync(files, SUBDIR_ROW, SUBDIR_DEP, SUBDIR_PACKAGE);
    });
    assert!(
        clean.findings.is_empty(),
        "exact subdirectory binding: {:?}",
        clean.findings
    );

    // A row naming a subdirectory no longer admits the repository root.
    let root_dep = run_with("subdir-row-root-dep", |files| {
        add_subdir_asupersync(
            files,
            SUBDIR_ROW,
            "@FIXTURE_ROOT@/suite/asupersync",
            SUBDIR_PACKAGE,
        );
        replace(files, "suite/asupersync/Cargo.toml", SUBDIR_PACKAGE);
    });
    assert_eq!(codes(&root_dep), vec!["FLN-STRUCT-020"]);
    assert!(
        root_dep.findings[0]
            .detail
            .contains("package→repo→SUITE.lock")
    );

    // A row without `path=` still binds the root, so a subdirectory dependency is refused.
    let unrowed = run_with("subdir-dep-root-row", |files| {
        add_subdir_asupersync(
            files,
            "crate asupersync repo=asupersync\n",
            SUBDIR_DEP,
            SUBDIR_PACKAGE,
        );
    });
    assert_eq!(codes(&unrowed), vec!["FLN-STRUCT-020"]);

    // Some other subdirectory of the same pinned repository is refused too.
    let sibling = run_with("subdir-sibling", |files| {
        add_subdir_asupersync(
            files,
            SUBDIR_ROW,
            "@FIXTURE_ROOT@/suite/asupersync/crates/other",
            SUBDIR_PACKAGE,
        );
        files.push((
            "suite/asupersync/crates/other/Cargo.toml".to_string(),
            SUBDIR_PACKAGE.to_string(),
        ));
    });
    assert_eq!(codes(&sibling), vec!["FLN-STRUCT-020"]);
}

#[test]
fn a_crate_row_subdirectory_must_be_relative_and_lexically_normal() {
    for bad in ["../x", "/abs/x", "a/./b", "a//b", "a/", ".", ""] {
        let out = run_with("subdir-grammar", |files| {
            add_subdir_asupersync(
                files,
                &format!("crate asupersync repo=asupersync path={bad}\n"),
                SUBDIR_DEP,
                SUBDIR_PACKAGE,
            );
        });
        assert!(
            codes(&out).contains(&"FLN-STRUCT-016")
                && out
                    .findings
                    .iter()
                    .any(|f| f.detail.contains("crate row path")),
            "path={bad:?} must be a SUITE.lock grammar refusal: {:?}",
            out.findings
        );
    }
}

#[test]
fn a_subdirectory_reached_through_a_symlink_is_refused() {
    let mut files = base_files();
    add_subdir_asupersync(&mut files, SUBDIR_ROW, SUBDIR_DEP, SUBDIR_PACKAGE);
    // The real package lives at `elsewhere/asupersync`; `crates` is a link to `elsewhere`.
    files.retain(|(path, _)| path != "suite/asupersync/crates/asupersync/Cargo.toml");
    files.push((
        "suite/asupersync/elsewhere/asupersync/Cargo.toml".to_string(),
        SUBDIR_PACKAGE.to_string(),
    ));
    let root = materialize("subdir-symlink", &files);
    std::os::unix::fs::symlink(
        root.join("suite/asupersync/elsewhere"),
        root.join("suite/asupersync/crates"),
    )
    .expect("plant the intermediate symlink");
    let out = checks::run(&root).expect("guard runs");
    assert_eq!(codes(&out), vec!["FLN-STRUCT-020"], "{:?}", out.findings);
    assert!(out.findings[0].detail.contains("package→repo→SUITE.lock"));
}

#[test]
fn inherited_suite_metadata_resolves_from_the_pinned_root_and_is_still_compared() {
    let clean = run_with("inherit-clean", |files| {
        add_subdir_asupersync(files, SUBDIR_ROW, SUBDIR_DEP, INHERITING_PACKAGE);
    });
    assert!(
        clean.findings.is_empty(),
        "exact inheritance: {:?}",
        clean.findings
    );

    let inline = run_with("inherit-inline", |files| {
        add_subdir_asupersync(
            files,
            SUBDIR_ROW,
            SUBDIR_DEP,
            &INHERITING_PACKAGE
                .replace("version.workspace = true", "version = { workspace = true }"),
        );
    });
    assert!(
        inline.findings.is_empty(),
        "inline-table inheritance: {:?}",
        inline.findings
    );

    // The resolved value is compared like a literal one: inheritance is never a pass by itself.
    let drift = run_with("inherit-version-drift", |files| {
        add_subdir_asupersync(files, SUBDIR_ROW, SUBDIR_DEP, INHERITING_PACKAGE);
        replace(
            files,
            "suite/asupersync/Cargo.toml",
            &SUBDIR_WORKSPACE_ROOT.replace("version = \"0.1.0\"", "version = \"0.2.0\""),
        );
    });
    assert_eq!(
        codes(&drift),
        vec!["FLN-STRUCT-018"],
        "{:?}",
        drift.findings
    );
    assert!(
        drift.findings[0]
            .detail
            .contains("`0.2.0` != allowlist/lock version `0.1.0`")
    );

    let license_drift = run_with("inherit-license-drift", |files| {
        add_subdir_asupersync(files, SUBDIR_ROW, SUBDIR_DEP, INHERITING_PACKAGE);
        replace(
            files,
            "suite/asupersync/Cargo.toml",
            &SUBDIR_WORKSPACE_ROOT.replace("license = \"MIT\"", "license = \"Apache-2.0\""),
        );
    });
    assert_eq!(
        codes(&license_drift),
        vec!["FLN-STRUCT-018"],
        "{:?}",
        license_drift.findings
    );

    // Inheriting a key the root does not define is an unresolvable inheritance, not `None`.
    let absent = run_with("inherit-absent", |files| {
        add_subdir_asupersync(files, SUBDIR_ROW, SUBDIR_DEP, INHERITING_PACKAGE);
        replace(
            files,
            "suite/asupersync/Cargo.toml",
            "[workspace]\nmembers = [\"crates/*\"]\n\n[workspace.package]\nlicense = \"MIT\"\n",
        );
    });
    assert_eq!(
        codes(&absent),
        vec!["FLN-STRUCT-020"],
        "{:?}",
        absent.findings
    );
    assert!(absent.findings[0].detail.contains("has no version"));

    // `license-file` is not an SPDX string, inherited or not.
    let license_file = run_with("inherit-license-file", |files| {
        add_subdir_asupersync(
            files,
            SUBDIR_ROW,
            SUBDIR_DEP,
            &INHERITING_PACKAGE
                .replace("license.workspace = true", "license-file.workspace = true"),
        );
        replace(
            files,
            "suite/asupersync/Cargo.toml",
            "[workspace]\nmembers = [\"crates/*\"]\n\n[workspace.package]\nversion = \"0.1.0\"\nlicense-file = \"LICENSE\"\n",
        );
    });
    assert_eq!(
        codes(&license_file),
        vec!["FLN-STRUCT-018"],
        "{:?}",
        license_file.findings
    );
    assert!(
        license_file.findings[0]
            .detail
            .contains("license `missing`")
    );
}

#[test]
fn inheritance_refuses_every_layout_where_cargo_could_resolve_elsewhere() {
    // A manifest between the package and the root could be a nearer workspace.
    let intermediate = run_with("inherit-intermediate", |files| {
        add_subdir_asupersync(files, SUBDIR_ROW, SUBDIR_DEP, INHERITING_PACKAGE);
        files.push((
            "suite/asupersync/crates/Cargo.toml".to_string(),
            SUBDIR_WORKSPACE_ROOT.to_string(),
        ));
    });
    assert_eq!(
        codes(&intermediate),
        vec!["FLN-STRUCT-020"],
        "{:?}",
        intermediate.findings
    );
    assert!(intermediate.findings[0].detail.contains("nearer workspace"));

    // A package declaring its own [workspace] inherits from itself.
    let own_workspace = run_with("inherit-own-workspace", |files| {
        add_subdir_asupersync(
            files,
            SUBDIR_ROW,
            SUBDIR_DEP,
            &format!("{INHERITING_PACKAGE}\n[workspace]\n"),
        );
    });
    assert_eq!(
        codes(&own_workspace),
        vec!["FLN-STRUCT-020"],
        "{:?}",
        own_workspace.findings
    );
    assert!(
        own_workspace.findings[0]
            .detail
            .contains("declares its own [workspace]")
    );

    for (tag, package) in [
        (
            "inherit-false",
            INHERITING_PACKAGE.replace("version.workspace = true", "version.workspace = false"),
        ),
        (
            "inherit-and-literal",
            INHERITING_PACKAGE.replace(
                "version.workspace = true",
                "version.workspace = true\nversion = \"0.1.0\"",
            ),
        ),
        (
            "inherit-inline-extra",
            INHERITING_PACKAGE.replace(
                "version.workspace = true",
                "version = { workspace = true, path = \"x\" }",
            ),
        ),
        (
            "inherit-name",
            INHERITING_PACKAGE.replace("name = \"asupersync\"", "name.workspace = true"),
        ),
    ] {
        let out = run_with(tag, |files| {
            add_subdir_asupersync(files, SUBDIR_ROW, SUBDIR_DEP, &package);
        });
        assert_eq!(
            codes(&out),
            vec!["FLN-STRUCT-020"],
            "{tag}: {:?}",
            out.findings
        );
        assert!(
            out.findings[0]
                .detail
                .contains("failed audited package metadata extraction"),
            "{tag}: {:?}",
            out.findings
        );
    }
}

/// The asupersync fixture plus a root `[patch.crates-io]` table.
fn with_root_patch(files: &mut Vec<(String, String)>, patch_table: &str) {
    add_asupersync_dependency(files, "@FIXTURE_ROOT@/suite/asupersync");
    append(
        files,
        "Cargo.toml",
        &format!("\n[patch.crates-io]\n{patch_table}"),
    );
}

#[test]
fn the_root_may_patch_only_a_suite_package_onto_its_pinned_checkout() {
    let clean = run_with("patch-clean", |files| {
        with_root_patch(files, "asupersync = { path = \"suite/asupersync\" }\n");
    });
    assert!(
        clean.findings.is_empty(),
        "suite patch at the pin: {:?}",
        clean.findings
    );

    // The smuggling vector the rule exists to close: a registry crate swapped for local code.
    let non_suite = run_with("patch-non-suite", |files| {
        with_root_patch(files, "serde = { path = \"vendor-local/serde\" }\n");
        files.push((
            "vendor-local/serde/Cargo.toml".to_string(),
            "[package]\nname = \"serde\"\nversion = \"1.0.0\"\n".to_string(),
        ));
    });
    assert_eq!(
        codes(&non_suite),
        vec!["FLN-STRUCT-021"],
        "{:?}",
        non_suite.findings
    );
    assert!(
        non_suite.findings[0]
            .detail
            .contains("not a SUITE.lock suite package")
    );

    let wrong_path = run_with("patch-wrong-path", |files| {
        with_root_patch(files, "asupersync = { path = \"suite/not-pinned\" }\n");
        files.push((
            "suite/not-pinned/Cargo.toml".to_string(),
            SUBDIR_PACKAGE.to_string(),
        ));
    });
    assert_eq!(
        codes(&wrong_path),
        vec!["FLN-STRUCT-021"],
        "{:?}",
        wrong_path.findings
    );
    assert!(
        wrong_path.findings[0]
            .detail
            .contains("package→repo→SUITE.lock")
    );

    let missing = run_with("patch-missing-path", |files| {
        with_root_patch(files, "asupersync = { path = \"suite/absent\" }\n");
    });
    assert_eq!(
        codes(&missing),
        vec!["FLN-STRUCT-021"],
        "{:?}",
        missing.findings
    );

    // Shapes the grammar refuses outright: a git source, extra keys, an empty table, a duplicate
    // entry, and every other patch or replacement table.
    for (tag, tail) in [
        (
            "patch-git",
            "\n[patch.crates-io]\nasupersync = { git = \"https://example.invalid/a\" }\n",
        ),
        (
            "patch-extra-key",
            "\n[patch.crates-io]\nasupersync = { path = \"suite/asupersync\", version = \"0.1.0\" }\n",
        ),
        ("patch-empty", "\n[patch.crates-io]\n"),
        (
            "patch-other-registry",
            "\n[patch.other]\nasupersync = { path = \"suite/asupersync\" }\n",
        ),
        (
            "patch-replace",
            "\n[replace]\n\"asupersync:0.1.0\" = { path = \"suite/asupersync\" }\n",
        ),
        (
            "patch-duplicate",
            "\n[patch.crates-io]\nasupersync = { path = \"suite/asupersync\" }\nasupersync = { path = \"suite/asupersync\" }\n",
        ),
    ] {
        let out = run_with(tag, |files| {
            add_asupersync_dependency(files, "@FIXTURE_ROOT@/suite/asupersync");
            append(files, "Cargo.toml", tail);
        });
        assert_eq!(
            codes(&out),
            vec!["FLN-STRUCT-021"],
            "{tag}: {:?}",
            out.findings
        );
    }
}

#[test]
fn a_root_patch_through_a_symlink_is_refused() {
    let mut files = base_files();
    with_root_patch(&mut files, "asupersync = { path = \"linked\" }\n");
    let root = materialize("patch-symlink", &files);
    std::os::unix::fs::symlink(root.join("suite/asupersync"), root.join("linked"))
        .expect("plant the symlink");
    let out = checks::run(&root).expect("guard runs");
    assert_eq!(codes(&out), vec!["FLN-STRUCT-021"], "{:?}", out.findings);
    assert!(out.findings[0].detail.contains("is a symlink"));
}

#[test]
fn the_suite_universe_names_packages_that_exist() {
    let universe_refusal = |tag: &str, package: &str| {
        let out = run_with(tag, |files| {
            let graph = format!("{GRAPH}suite-dep {package}\n");
            replace(files, "ci/WORKSPACE_GRAPH.txt", &graph);
        });
        out.findings
            .iter()
            .any(|f| f.code == "FLN-STRUCT-024" && f.detail.contains(package))
    };
    // fastmcp_rust's real packages are admitted (they still need SUITE.lock rows, which this cell
    // does not add, so FLN-STRUCT-020 is expected and is not what is asserted here).
    for package in [
        "fastmcp-core",
        "fastmcp-protocol",
        "fastmcp-transport",
        "fastmcp-server",
        "fastmcp-client",
        "fastmcp-console",
        "asupersync-macros",
    ] {
        assert!(
            !universe_refusal("universe-admits", package),
            "`{package}` is a package of an admitted suite repository"
        );
    }
    // The repository name was never a package, and an arbitrary registry crate is not suite.
    assert!(universe_refusal("universe-retired-name", "fastmcp_rust"));
    assert!(universe_refusal("universe-outsider", "serde"));
}
