//! Pin-bearing CI coverage and anti-hollow-green guard (bead `franken_lean-z8j.1.22`).
//!
//! Asserts two coupled invariants directly from workspace artifacts:
//! 1. The pin-bearing `.github/workflows/contract-drift.yml` workflow exports
//!    `FLN_REQUIRE_REFERENCE=1`, `FLN_REFERENCE_LIB`, and `FLN_REFERENCE_LEAN`
//!    and explicitly invokes every core pin-dependent test target plus the
//!    stage0 ABI gauntlet chain (`bignum_vectors.sh` -> `marrow_stage0_gauntlet.sh`).
//! 2. Every hardened pin-dependent test file and the stage0 gauntlet script
//!    checks `FLN_REQUIRE_REFERENCE`, preventing regression to silent hollow
//!    greens when the pinned toolchain is absent.
#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

#[test]
fn pin_bearing_workflow_invokes_every_core_pin_dependent_target() {
    let root = repo_root();
    let workflow = fs::read_to_string(root.join(".github/workflows/contract-drift.yml"))
        .expect("read contract-drift.yml");

    for required_env in [
        "export FLN_REFERENCE_LIB",
        "export FLN_REFERENCE_LEAN",
        "export FLN_REQUIRE_REFERENCE=1",
    ] {
        assert!(
            workflow.contains(required_env),
            "contract-drift.yml must export `{required_env}` in its pin-bearing job"
        );
    }

    // Core pin-dependent targets that must execute in the pin-bearing CI job.
    let required_invocations: &[(&str, &[&str])] = &[
        (
            "fln-unsafe-abi plugin door",
            &[
                "-p fln-unsafe-abi",
                "door_loads_a_reference_built_plugin_end_to_end",
            ],
        ),
        (
            "fln-vm calling_convention + runtime_arrays",
            &[
                "-p fln-vm",
                "--test calling_convention",
                "--test runtime_arrays",
            ],
        ),
        (
            "fln-conformance pinned_nat_council + real fixtures + unfold",
            &[
                "-p fln-conformance",
                "--test pinned_nat_council",
                "--test real_module_fixtures_e2e",
                "--test real_attribute_fixtures_e2e",
                "--test unfold_differential",
            ],
        ),
        (
            "fln-conformance kernel_replay",
            &["-p fln-conformance --test kernel_replay"],
        ),
        ("fln-olean stdlib suite", &["-p fln-olean"]),
        (
            "fln-kernel reference_differential",
            &["-p fln-kernel --test reference_differential"],
        ),
        (
            "fln-parse pin inventory & differential tests",
            &[
                "-p fln-parse",
                "--test reference_parse_tree",
                "--test parser_category_inventory",
                "--test scoped_layout",
            ],
        ),
        (
            "fln-cli source_reference_differential + lake_module_build + olean_header_pin",
            &[
                "--test source_reference_differential",
                "--test lake_module_build",
                "--test olean_header_pin",
            ],
        ),
        (
            "stage0 ABI gauntlet via bignum_vectors.sh",
            &["FLN_REQUIRE_REFERENCE=1", "./scripts/e2e/bignum_vectors.sh"],
        ),
    ];

    for (label, needles) in required_invocations {
        for needle in *needles {
            assert!(
                workflow.contains(needle),
                "pin-bearing contract-drift.yml is missing `{needle}` required for {label}"
            );
        }
    }

    let bignum_lane = fs::read_to_string(root.join("scripts/e2e/bignum_vectors.sh"))
        .expect("read bignum_vectors.sh");
    assert!(
        bignum_lane.contains("scripts/e2e/marrow_stage0_gauntlet.sh"),
        "bignum_vectors.sh must invoke scripts/e2e/marrow_stage0_gauntlet.sh"
    );
}

#[test]
fn hardened_pin_dependent_surfaces_honor_fln_require_reference() {
    let root = repo_root();
    let hardened_surfaces = [
        "crates/fln-unsafe-abi/src/tests.rs",
        "crates/fln-vm/tests/calling_convention.rs",
        "crates/fln-vm/tests/runtime_arrays.rs",
        "crates/fln-conformance/tests/pinned_nat_council.rs",
        "crates/fln-olean/src/rebuild.rs",
        "crates/fln-olean/src/decl.rs",
        "crates/fln-olean/tests/pinned_header_scan.rs",
        "crates/fln-parse/tests/reference_parse_tree.rs",
        "crates/fln-parse/tests/parser_category_inventory.rs",
        "crates/fln-parse/tests/scoped_layout.rs",
        "scripts/e2e/marrow_stage0_gauntlet.sh",
    ];
    for rel in hardened_surfaces {
        let content =
            fs::read_to_string(root.join(rel)).unwrap_or_else(|e| panic!("read {rel}: {e}"));
        assert!(
            content.contains("FLN_REQUIRE_REFERENCE"),
            "pin-dependent surface `{rel}` must check FLN_REQUIRE_REFERENCE so pin-bearing CI cannot pass as a hollow green"
        );
    }
}
