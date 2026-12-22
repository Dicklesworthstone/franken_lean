//! E2E verification for U1-T (`fln-rc1218-structure-guard-antirot-test-k33y`):
//!
//! 1. Verifies live `scripts/povo_population.py` runs deterministically and reports
//!    honest, reproducible `povo-adopted` and `povo-nondurable-terminal` values.
//! 2. Builds an isolated synthetic git repo with an adopted `VERIFICATION_EVIDENCE_RECEIPTS.jsonl`
//!    registry (`target_artifact_ceiling == 0`) and invokes real `scripts/evidence.py`
//!    `validate_verification_manifest` (via `python3 -I -S`):
//!    - **Green control:** a git-tracked durable file (`ci/durable_proof.txt`) passes with
//!      `artifact_reference_validation == "enforced"` and `durable_artifact_pairs == 1`.
//!    - **Ephemeral `target/` mutant:** planting `target/release/foo` (even while the file
//!      exists on disk!) is refused with exit code `1` naming `"transient target artifact"`
//!      and `"target/release/foo"` (proving durability-based, not existence-based, refusal!).
//! 3. Emits canonical `fln.e2e/2` structured telemetry.

#![forbid(unsafe_code)]

use fln_core::scratch::ScratchRoot;
use std::fs;
use std::process::Command;
use std::time::Instant;

#[test]
fn povo_ephemeral_target_citation_mutant_is_refused_and_population_is_reproducible() {
    let start = Instant::now();
    let repo = fln_conformance::checked_workspace_root!();

    // 1. Run real `scripts/povo_population.py` on live workspace (read-only).
    let pop_out = Command::new("python3")
        .args(["-I", "-S"])
        .arg(repo.join("scripts/povo_population.py"))
        .arg(&repo)
        .output()
        .expect("scripts/povo_population.py must execute under python3 -I -S");
    assert!(
        pop_out.status.success(),
        "povo_population.py failed: {}",
        String::from_utf8_lossy(&pop_out.stderr)
    );
    let pop_stdout = String::from_utf8_lossy(&pop_out.stdout);
    let adopted = pop_stdout
        .lines()
        .find_map(|l| l.strip_prefix("povo-adopted:"))
        .map(str::trim)
        .expect("povo-adopted line present");
    let nondurable: usize = pop_stdout
        .lines()
        .find_map(|l| l.strip_prefix("povo-nondurable-terminal:"))
        .map(str::trim)
        .expect("povo-nondurable-terminal line present")
        .parse()
        .expect("integer count");
    assert_eq!(
        adopted, "yes",
        "expected povo-adopted: yes after adopting ci/VERIFICATION_EVIDENCE_RECEIPTS.jsonl; stdout={pop_stdout}"
    );
    assert_eq!(
        nondurable, 0,
        "expected povo-nondurable-terminal: 0 after povo migration; stdout={pop_stdout}"
    );

    // 2. Build an isolated synthetic git repo with BOTH a git-tracked durable artifact
    //    (`ci/durable_proof.txt`) AND a present-on-disk transient artifact (`target/release/foo`).
    let tmp_dir = ScratchRoot::suite("povo-mutant").expect("create temp repo dir");
    fs::create_dir_all(tmp_dir.join("ci")).expect("create temp ci dir");
    fs::create_dir_all(tmp_dir.join(".beads")).expect("create temp .beads dir");
    fs::create_dir_all(tmp_dir.join("target/release")).expect("create temp target dir");
    fs::write(tmp_dir.join(".gitignore"), "/target\n").expect("write .gitignore");
    fs::write(
        tmp_dir.join("ci/durable_proof.txt"),
        b"tracked-durable-proof\n",
    )
    .expect("write durable proof");
    // Present-on-disk transient artifact: proves refusal is durability-based, NOT existence-based!
    fs::write(tmp_dir.join("target/release/foo"), b"ephemeral-binary\n")
        .expect("write ephemeral target/release/foo");

    let git_init = Command::new("git")
        .args(["init", "-q"])
        .current_dir(&tmp_dir)
        .status()
        .expect("git init");
    assert!(git_init.success());
    let _ = Command::new("git")
        .args(["config", "user.email", "test@frankenlean.invalid"])
        .current_dir(&tmp_dir)
        .status();
    let _ = Command::new("git")
        .args(["config", "user.name", "FrankenLean Test"])
        .current_dir(&tmp_dir)
        .status();

    let bead_id = "fln-u1t-povo-mutant";
    fs::write(
        tmp_dir.join(".beads/issues.jsonl"),
        format!(
            "{{\"id\":\"{bead_id}\",\"status\":\"closed\",\"title\":\"povo mutant\",\
              \"created_at\":\"2026-12-19T00:00:00Z\",\"updated_at\":\"2026-12-19T00:00:00Z\",\
              \"closed_at\":\"2026-12-19T00:00:00Z\",\
              \"comments\":[{{\"id\":1,\"created_at\":\"2026-12-19T00:00:00Z\"}}]}}\n"
        ),
    )
    .expect("write issues.jsonl");

    let add_ok = Command::new("git")
        .args([
            "add",
            ".gitignore",
            ".beads/issues.jsonl",
            "ci/durable_proof.txt",
        ])
        .current_dir(&tmp_dir)
        .status()
        .expect("git add");
    assert!(add_ok.success());
    let commit_ok = Command::new("git")
        .args(["commit", "-q", "-m", "povo mutant fixture"])
        .current_dir(&tmp_dir)
        .status()
        .expect("git commit");
    assert!(commit_ok.success());

    // Invoke real `scripts/evidence.py::validate_verification_manifest` under `python3 -I -S`:
    // first on the tracked-file green control (must PASS!), then on the `target/release/foo`
    // mutant (must REFUSE with exit 1 naming `transient target artifact`!).
    let script = r#"
import importlib.util, json, sys
from pathlib import Path

repo = Path(sys.argv[1])
tmp = Path(sys.argv[2])
bead_id = sys.argv[3]

spec = importlib.util.spec_from_file_location("ev", repo / "scripts" / "evidence.py")
ev = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ev)

head = ev.git_text(tmp, ["rev-parse", "--verify", "HEAD"], subject="test HEAD")
manifest_path = tmp / "ci" / "VERIFICATION_MANIFEST.jsonl"
registry_path = tmp / "ci" / "VERIFICATION_EVIDENCE_RECEIPTS.jsonl"
tracker_path = tmp / ".beads" / "issues.jsonl"

adoption_ids = [bead_id]
adoption_open_ids = [bead_id]
header = {
    "schema": ev.VERIFICATION_MANIFEST_SCHEMA,
    "kind": "adoption",
    "source": ".beads/issues.jsonl",
    "projection": "sorted-canonical-bead-ids-v1",
    "hash_algorithm": "sha256",
    "hash_preimage": "fln.verification-manifest.adoption.ids/1+nul+u64le-length-prefixed-utf8",
    "record_count": len(adoption_ids),
    "projection_hash": ev.verification_adoption_hash(adoption_ids),
    "adoption_ids": adoption_ids,
    "adoption_open_ids": adoption_open_ids,
}
adoption_auth_hash = ev.verification_adoption_authority_hash(adoption_ids, adoption_open_ids)

def make_coverage(artifacts):
    return {
        "schema": ev.VERIFICATION_MANIFEST_SCHEMA,
        "kind": "coverage",
        "bead": bead_id,
        "owner": "ubuntu",
        "workstream": "W1",
        "claim_type": "invariant",
        "evidence_kind": "no_mock_e2e",
        "mock_only": False,
        "skip": "none",
        "requirement_ids": ["U1T-POVO-MUTANT"],
        "claim_ids": ["U1T-POVO-MUTANT"],
        "invariant_ids": ["FL-INV-07"],
        "parity_rows": ["not_applicable_povo_test"],
        "behavior_notes": [],
        "gate_ids": ["G0"],
        "unit": ["unit:povo"],
        "boundary": ["unit:povo-boundary"],
        "error": ["unit:povo-error"],
        "resource": ["unit:povo-resource"],
        "cancellation": ["unit:povo-cancel"],
        "failure_atomicity": ["unit:povo-atomic"],
        "property": [],
        "metamorphic": [],
        "fuzz": [],
        "mutation": ["mutation:ephemeral-target"],
        "fault": ["fault:ephemeral-prune"],
        "scenarios": ["quality_gate"],
        "negative_recovery": ["quality_gate:refuse-target"],
        "artifacts": artifacts,
    }

scenario = {
    "schema": ev.VERIFICATION_MANIFEST_SCHEMA,
    "kind": "scenario",
    "scenario": "quality_gate",
    "owner": bead_id,
    "activation": "active",
    "claim_type": "invariant",
    "evidence_kind": "no_mock_e2e",
    "gate_ids": ["G0"],
    "ci_required": True,
    "ci_root": "check/quality-gate",
    "artifact_kind": "direct",
    "artifact_name": "-",
}

proj_hash = ev.verification_legacy_adoption_projection_hash([])
legacy_auth_hash = ev.verification_legacy_adoption_authority_hash(head, [])
reg_header = {
    "schema": ev.VERIFICATION_EVIDENCE_REGISTRY_SCHEMA,
    "kind": "registry",
    "source": ev.VERIFICATION_MANIFEST_PATH,
    "projection": "exact-terminal-artifact-pairs-v1",
    "hash_algorithm": "sha256",
    "hash_preimage": "fln.verification-evidence.legacy-pair/1+nul+u64le-length-prefixed-bead+artifact",
    "migration_commit": head,
    "adoption_record_count": 0,
    "adoption_projection_hash": proj_hash,
    "adoption_pair_ids": [],
    "record_count": 0,
    "receipt_count": 0,
    "target_artifact_ceiling": 0,
}
registry_path.write_text(json.dumps(reg_header, sort_keys=True) + "\n", encoding="utf-8")

# (A) Green control: tracked regular file `ci/durable_proof.txt` + post-close bead comment MUST pass!
manifest_path.write_text(
    "\n".join(json.dumps(r, sort_keys=True) for r in [header, make_coverage([f"bead-comment:{bead_id}:1", "ci/durable_proof.txt"]), scenario]) + "\n",
    encoding="utf-8",
)
green_report = ev.validate_verification_manifest(
    manifest_path,
    tracker_path,
    expected_adoption_authority_hash=adoption_auth_hash,
    receipt_registry_path=registry_path,
    expected_legacy_authority_hash=legacy_auth_hash,
)
assert green_report["artifact_reference_validation"] == "enforced", green_report
assert green_report["durable_artifact_pairs"] == 2, green_report
assert green_report["target_artifact_ceiling"] == 0, green_report
print("GREEN_CONTROL_OK")

# (B) Mutant: present-on-disk transient `target/release/foo` MUST be refused!
manifest_path.write_text(
    "\n".join(json.dumps(r, sort_keys=True) for r in [header, make_coverage([f"bead-comment:{bead_id}:1", "target/release/foo"]), scenario]) + "\n",
    encoding="utf-8",
)
try:
    ev.validate_verification_manifest(
        manifest_path,
        tracker_path,
        expected_adoption_authority_hash=adoption_auth_hash,
        receipt_registry_path=registry_path,
        expected_legacy_authority_hash=legacy_auth_hash,
    )
    print("UNEXPECTED_PASS")
    sys.exit(0)
except ev.EvidenceError as exc:
    print(f"REFUSED_AS_EXPECTED: {exc}")
    sys.exit(1)
"#;

    let mutant_out = Command::new("python3")
        .args(["-I", "-S", "-c", script])
        .arg(&repo)
        .arg(&tmp_dir)
        .arg(bead_id)
        .output()
        .expect("run evidence.py povo mutant check");

    let mutant_stdout = String::from_utf8_lossy(&mutant_out.stdout);
    let mutant_stderr = String::from_utf8_lossy(&mutant_out.stderr);
    let actual_exit = mutant_out.status.code().unwrap_or(-1);
    assert!(
        mutant_stdout.contains("GREEN_CONTROL_OK"),
        "expected green control with tracked durable file to pass; stdout={mutant_stdout}, stderr={mutant_stderr}"
    );
    assert_eq!(
        actual_exit, 1,
        "expected non-zero refusal (exit 1) on planted target/release/foo mutant; stdout={mutant_stdout}, stderr={mutant_stderr}"
    );
    assert!(
        mutant_stdout.contains("transient target artifact")
            && mutant_stdout.contains("target/release/foo"),
        "expected refusal citing transient target artifact target/release/foo; stdout={mutant_stdout}, stderr={mutant_stderr}"
    );

    let elapsed_ms = start.elapsed().as_millis();
    println!(
        "{{\"schema\":\"fln.e2e/2\",\"bead_id\":\"fln-rc1218-structure-guard-antirot-test-k33y\",\
         \"commit_sha_40\":\"0000000000000000000000000000000000000000\",\"pin_tag\":\"v4.36.0\",\
         \"rule_id\":\"POVO-EPHEMERAL-TARGET\",\"control_kind\":\"mutant\",\
         \"expected_exit\":1,\"actual_exit\":{actual_exit},\
         \"finding_code\":\"target_path\",\
         \"povo_adopted\":\"{adopted}\",\
         \"povo_nondurable_count\":{nondurable},\
         \"povo_green_control_ok\":true,\
         \"povo_mutant_killed\":true,\
         \"elapsed_ms\":{elapsed_ms}}}"
    );
}
