//! Pin-bearing CI coverage and anti-hollow-green guard (bead `franken_lean-z8j.1.22`).
//!
//! Asserts two coupled invariants directly from workspace artifacts:
//! 1. In `.github/workflows/contract-drift.yml`, every core pin-dependent test
//!    target and the stage0 ABI gauntlet chain (`bignum_vectors.sh` ->
//!    `marrow_stage0_gauntlet.sh`) runs as an executable (non-comment) shell
//!    command inside a pin-bearing job (one that installs the `SUITE.lock`
//!    Reference toolchain) with `FLN_REQUIRE_REFERENCE=1` active on that step.
//! 2. Every hardened pin-dependent test file and the stage0 gauntlet script
//!    honors `FLN_REQUIRE_REFERENCE`, preventing regression to silent hollow
//!    greens when the pinned toolchain is absent.
//!
//! Includes live negative-control mutants proving that commenting out a
//! command, dropping `FLN_REQUIRE_REFERENCE=1`, or removing pin installation
//! from a job causes the workflow verifier to fail.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;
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

#[derive(Debug, Default)]
struct WorkflowStep {
    commands: Vec<String>,
    env_require_reference: bool,
}

#[derive(Debug, Default)]
struct WorkflowJob {
    steps: Vec<WorkflowStep>,
    env_require_reference: bool,
}

impl WorkflowJob {
    fn installs_pinned_reference(&self) -> bool {
        self.steps.iter().any(|step| {
            step.commands.iter().any(|cmd| {
                cmd.contains("elan toolchain install") && cmd.contains("leanprover/lean4:$PIN_TAG")
            })
        })
    }

    fn executes_under_require_reference(&self, needles: &[&str]) -> bool {
        for step in &self.steps {
            let mut exported_require = self.env_require_reference || step.env_require_reference;
            for cmd in &step.commands {
                let unsets_require = cmd.contains("unset FLN_REQUIRE_REFERENCE")
                    || cmd.contains("export FLN_REQUIRE_REFERENCE=0")
                    || cmd.contains("export FLN_REQUIRE_REFERENCE=\"\"")
                    || cmd.contains("export FLN_REQUIRE_REFERENCE=''")
                    || cmd.trim() == "export FLN_REQUIRE_REFERENCE=";
                let is_export = !unsets_require
                    && (cmd.contains("export FLN_REQUIRE_REFERENCE=1")
                        || (cmd.contains("FLN_REQUIRE_REFERENCE=1")
                            && cmd.contains("export ")
                            && cmd.contains("FLN_REQUIRE_REFERENCE")));
                if unsets_require {
                    exported_require = false;
                } else if is_export {
                    exported_require = true;
                }
                let disabled_on_cmd = cmd.contains("env -u FLN_REQUIRE_REFERENCE")
                    || cmd.contains("FLN_REQUIRE_REFERENCE=0")
                    || cmd.contains("FLN_REQUIRE_REFERENCE=\"\"")
                    || cmd.contains("FLN_REQUIRE_REFERENCE=''");
                let active_here = !disabled_on_cmd
                    && (exported_require || cmd.contains("FLN_REQUIRE_REFERENCE=1"));
                if active_here && needles.iter().all(|needle| cmd.contains(needle)) {
                    return true;
                }
            }
        }
        false
    }
}

/// Strip `#` comments from a shell line outside single/double quotes.
fn strip_shell_comment(line: &str) -> String {
    let mut out = String::with_capacity(line.len());
    let mut in_single = false;
    let mut in_double = false;
    let mut escaped = false;
    let mut prev_space = true;
    for ch in line.chars() {
        if escaped {
            out.push(ch);
            escaped = false;
            prev_space = false;
            continue;
        }
        if !in_single && ch == '\\' {
            out.push(ch);
            escaped = true;
            prev_space = false;
            continue;
        }
        if !in_double && ch == '\'' {
            in_single = !in_single;
            out.push(ch);
            prev_space = false;
            continue;
        }
        if !in_single && ch == '"' {
            in_double = !in_double;
            out.push(ch);
            prev_space = false;
            continue;
        }
        if !in_single && !in_double && ch == '#' && prev_space {
            break;
        }
        prev_space = ch.is_whitespace();
        out.push(ch);
    }
    out
}

/// Join backslash-continued shell lines into logical commands, skipping blank
/// and comment-only lines.
fn parse_shell_commands(lines: &[String]) -> Vec<String> {
    let mut commands = Vec::new();
    let mut current = String::new();
    for raw in lines {
        let stripped = strip_shell_comment(raw);
        let trimmed = stripped.trim();
        if trimmed.is_empty() {
            if !current.is_empty() {
                commands.push(std::mem::take(&mut current));
            }
            continue;
        }
        if let Some(prefix) = trimmed.strip_suffix('\\') {
            if !current.is_empty() {
                current.push(' ');
            }
            current.push_str(prefix.trim_end());
        } else {
            if !current.is_empty() {
                current.push(' ');
            }
            current.push_str(trimmed);
            commands.push(std::mem::take(&mut current));
        }
    }
    if !current.is_empty() {
        commands.push(current);
    }
    commands
}

/// Minimal structural extractor for GitHub Actions workflow `jobs:` -> `steps:`
/// -> `run:` blocks and `env:` blocks, ignoring YAML comments.
fn parse_workflow_jobs(workflow: &str) -> BTreeMap<String, WorkflowJob> {
    let lines: Vec<&str> = workflow.lines().collect();
    let mut jobs: BTreeMap<String, WorkflowJob> = BTreeMap::new();
    let mut in_jobs = false;
    let mut current_job: Option<String> = None;
    let mut steps_key_indent: Option<usize> = None;
    let mut step_dash_indent: Option<usize> = None;
    let mut i = 0usize;

    while i < lines.len() {
        let line = lines[i];
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            i += 1;
            continue;
        }
        let indent = line.len() - line.trim_start_matches(' ').len();

        if indent == 0 {
            in_jobs = trimmed == "jobs:";
            current_job = None;
            steps_key_indent = None;
            step_dash_indent = None;
            i += 1;
            continue;
        }
        if !in_jobs {
            i += 1;
            continue;
        }

        // Top-level job key at indent 2.
        if indent == 2 && trimmed.ends_with(':') && !trimmed.starts_with('-') {
            let name = trimmed.trim_end_matches(':').to_string();
            jobs.entry(name.clone()).or_default();
            current_job = Some(name);
            steps_key_indent = None;
            step_dash_indent = None;
            i += 1;
            continue;
        }

        let Some(job_name) = current_job.as_deref() else {
            i += 1;
            continue;
        };

        // Leave steps: section if a sibling key at or shallower than steps_key_indent appears.
        if let Some(sk) = steps_key_indent
            && indent <= sk
            && !trimmed.starts_with("- ")
        {
            steps_key_indent = None;
            step_dash_indent = None;
        }

        // Job-level env: block at indent 4.
        if indent == 4 && trimmed == "env:" {
            let env_indent = indent;
            i += 1;
            while i < lines.len() {
                let sub = lines[i];
                let sub_trim = sub.trim();
                if sub_trim.is_empty() || sub_trim.starts_with('#') {
                    i += 1;
                    continue;
                }
                let sub_indent = sub.len() - sub.trim_start_matches(' ').len();
                if sub_indent <= env_indent {
                    break;
                }
                if sub_trim == "FLN_REQUIRE_REFERENCE: '1'"
                    || sub_trim == "FLN_REQUIRE_REFERENCE: \"1\""
                    || sub_trim == "FLN_REQUIRE_REFERENCE: 1"
                {
                    jobs.get_mut(job_name).unwrap().env_require_reference = true;
                }
                i += 1;
            }
            continue;
        }

        // Job-level steps: section (indent 4).
        if indent == 4 && trimmed == "steps:" {
            steps_key_indent = Some(indent);
            step_dash_indent = None;
            i += 1;
            continue;
        }

        // Start of a new step (`- ...` at steps_key_indent or steps_key_indent + 2).
        if let Some(sk) = steps_key_indent
            && trimmed.starts_with("- ")
            && (indent == sk || indent == sk + 2)
        {
            step_dash_indent = Some(indent);
            let mut step = WorkflowStep::default();
            // Handle inline `- run: ...` on the same line if present.
            if let Some(after) = trimmed.strip_prefix("- run:") {
                let rest = after.trim();
                if rest.starts_with('|') || rest.starts_with('>') {
                    let block_parent = indent + 2;
                    let mut block_lines = Vec::new();
                    i += 1;
                    while i < lines.len() {
                        let bl = lines[i];
                        if bl.trim().is_empty() {
                            block_lines.push(String::new());
                            i += 1;
                            continue;
                        }
                        let bi = bl.len() - bl.trim_start_matches(' ').len();
                        if bi <= block_parent {
                            break;
                        }
                        block_lines.push(bl[bi..].to_string());
                        i += 1;
                    }
                    step.commands.extend(parse_shell_commands(&block_lines));
                    jobs.get_mut(job_name).unwrap().steps.push(step);
                    continue;
                } else if !rest.is_empty() {
                    step.commands
                        .extend(parse_shell_commands(&[rest.to_string()]));
                }
            }
            jobs.get_mut(job_name).unwrap().steps.push(step);
            i += 1;
            continue;
        }

        let step_prop_indent = step_dash_indent.map(|d| d + 2);

        // Step-level env: block.
        if step_prop_indent == Some(indent) && trimmed == "env:" {
            let env_indent = indent;
            i += 1;
            while i < lines.len() {
                let sub = lines[i];
                let sub_trim = sub.trim();
                if sub_trim.is_empty() || sub_trim.starts_with('#') {
                    i += 1;
                    continue;
                }
                let sub_indent = sub.len() - sub.trim_start_matches(' ').len();
                if sub_indent <= env_indent {
                    break;
                }
                if (sub_trim == "FLN_REQUIRE_REFERENCE: '1'"
                    || sub_trim == "FLN_REQUIRE_REFERENCE: \"1\""
                    || sub_trim == "FLN_REQUIRE_REFERENCE: 1")
                    && let Some(step) = jobs.get_mut(job_name).unwrap().steps.last_mut()
                {
                    step.env_require_reference = true;
                }
                i += 1;
            }
            continue;
        }

        // Step-level run: key.
        if step_prop_indent == Some(indent)
            && let Some(after) = trimmed.strip_prefix("run:")
        {
            let rest = after.trim();
            if rest.starts_with('|') || rest.starts_with('>') {
                let mut block_lines = Vec::new();
                i += 1;
                while i < lines.len() {
                    let bl = lines[i];
                    if bl.trim().is_empty() {
                        block_lines.push(String::new());
                        i += 1;
                        continue;
                    }
                    let bi = bl.len() - bl.trim_start_matches(' ').len();
                    if bi <= indent {
                        break;
                    }
                    block_lines.push(bl[bi..].to_string());
                    i += 1;
                }
                if let Some(step) = jobs.get_mut(job_name).unwrap().steps.last_mut() {
                    step.commands.extend(parse_shell_commands(&block_lines));
                }
                continue;
            } else if !rest.is_empty()
                && let Some(step) = jobs.get_mut(job_name).unwrap().steps.last_mut()
            {
                step.commands
                    .extend(parse_shell_commands(&[rest.to_string()]));
            }
        }

        i += 1;
    }

    jobs
}

/// Core pin-dependent invocations that must execute in a pin-bearing job under
/// `FLN_REQUIRE_REFERENCE=1` (non-comment shell commands).
const REQUIRED_INVOCATIONS: &[(&str, &[&str])] = &[
    (
        "fln-unsafe-abi plugin door",
        &[
            "cargo test",
            "-p fln-unsafe-abi",
            "door_loads_a_reference_built_plugin_end_to_end",
        ],
    ),
    (
        "fln-vm calling_convention + runtime_arrays",
        &[
            "cargo test",
            "-p fln-vm",
            "--test calling_convention",
            "--test runtime_arrays",
        ],
    ),
    (
        "fln-conformance pinned_nat_council + real fixtures + unfold",
        &[
            "cargo test",
            "-p fln-conformance",
            "--test pinned_nat_council",
            "--test real_module_fixtures_e2e",
            "--test real_attribute_fixtures_e2e",
            "--test unfold_differential",
        ],
    ),
    (
        "fln-conformance kernel_replay bemc (Nat.Basic)",
        &[
            "FLN_BEMC_MODULE=Bemc.Init.Data.Nat.Basic",
            "cargo test",
            "-p fln-conformance",
            "--test kernel_replay",
            "bemc_synthetic_module_pin_and_kernel_verdicts_join",
        ],
    ),
    (
        "fln-conformance kernel_replay bemc (List.Basic)",
        &[
            "FLN_BEMC_MODULE=Bemc.Init.Data.List.Basic",
            "cargo test",
            "-p fln-conformance",
            "--test kernel_replay",
            "bemc_synthetic_module_pin_and_kernel_verdicts_join",
        ],
    ),
    (
        "fln-conformance kernel_replay bemc (Prelude)",
        &[
            "FLN_BEMC_MODULE=Bemc.Init.Prelude",
            "cargo test",
            "-p fln-conformance",
            "--test kernel_replay",
            "bemc_synthetic_module_pin_and_kernel_verdicts_join",
        ],
    ),
    (
        "fln-conformance reference_reject_council",
        &[
            "cargo test",
            "-p fln-conformance",
            "--test reference_reject_council",
        ],
    ),
    ("fln-olean stdlib suite", &["cargo test", "-p fln-olean"]),
    (
        "fln-kernel reference_differential",
        &[
            "cargo test",
            "-p fln-kernel",
            "--test reference_differential",
        ],
    ),
    (
        "fln-parse pin inventory & differential tests",
        &[
            "cargo test",
            "-p fln-parse",
            "--test reference_parse_tree",
            "--test parser_category_inventory",
            "--test scoped_layout",
        ],
    ),
    (
        "fln-cli source_reference_differential",
        &[
            "cargo test",
            "-p fln-cli",
            "--test source_reference_differential",
        ],
    ),
    (
        "fln-cli lake_module_build + olean_header_pin",
        &[
            "cargo test",
            "-p fln-cli",
            "--test lake_module_build",
            "--test olean_header_pin",
        ],
    ),
    (
        "stage0 ABI gauntlet via bignum_vectors.sh",
        &["./scripts/e2e/bignum_vectors.sh"],
    ),
];

fn verify_pin_bearing_workflow(workflow: &str) -> Result<(), Vec<String>> {
    let jobs = parse_workflow_jobs(workflow);
    let pin_jobs: Vec<(&String, &WorkflowJob)> = jobs
        .iter()
        .filter(|(_, job)| job.installs_pinned_reference())
        .collect();
    if pin_jobs.is_empty() {
        return Err(vec![
            "workflow has no pin-bearing job installing leanprover/lean4:$PIN_TAG".to_string(),
        ]);
    }

    let mut errors = Vec::new();
    for (label, needles) in REQUIRED_INVOCATIONS {
        let covered = pin_jobs
            .iter()
            .any(|(_, job)| job.executes_under_require_reference(needles));
        if !covered {
            errors.push(format!(
                "missing executable command under FLN_REQUIRE_REFERENCE=1 in a pin-bearing job for {label} (needles: {needles:?})"
            ));
        }
    }

    // Also verify FLN_REFERENCE_LIB and FLN_REFERENCE_LEAN are exported in at
    // least one pin-bearing job's non-comment shell commands.
    for required_export in ["export FLN_REFERENCE_LIB", "export FLN_REFERENCE_LEAN"] {
        let exported = pin_jobs.iter().any(|(_, job)| {
            job.steps.iter().any(|step| {
                step.commands
                    .iter()
                    .any(|cmd| cmd.contains(required_export))
            })
        });
        if !exported {
            errors.push(format!(
                "pin-bearing job must execute `{required_export}` in a non-comment shell command"
            ));
        }
    }

    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}

#[test]
fn pin_bearing_workflow_invokes_every_core_pin_dependent_target() {
    let root = repo_root();
    let workflow = fs::read_to_string(root.join(".github/workflows/contract-drift.yml"))
        .expect("read contract-drift.yml");

    if let Err(errors) = verify_pin_bearing_workflow(&workflow) {
        panic!(
            "contract-drift.yml failed pin-bearing coverage audit:\n - {}",
            errors.join("\n - ")
        );
    }

    let bignum_lane = fs::read_to_string(root.join("scripts/e2e/bignum_vectors.sh"))
        .expect("read bignum_vectors.sh");
    let bignum_cmds = parse_shell_commands(
        &bignum_lane
            .lines()
            .map(ToOwned::to_owned)
            .collect::<Vec<_>>(),
    );
    assert!(
        bignum_cmds
            .iter()
            .any(|cmd| cmd.contains("scripts/e2e/marrow_stage0_gauntlet.sh")),
        "bignum_vectors.sh must invoke scripts/e2e/marrow_stage0_gauntlet.sh in a non-comment line"
    );
}

#[test]
fn mutant_commented_out_command_is_rejected() {
    let root = repo_root();
    let workflow = fs::read_to_string(root.join(".github/workflows/contract-drift.yml"))
        .expect("read contract-drift.yml");
    let target = "          cargo test --locked -p fln-unsafe-abi --lib \\\n            door_loads_a_reference_built_plugin_end_to_end -- --exact --nocapture || rc=1";
    let commented = "          # cargo test --locked -p fln-unsafe-abi --lib \\\n          #   door_loads_a_reference_built_plugin_end_to_end -- --exact --nocapture || rc=1";
    assert!(
        workflow.contains(target),
        "expected target snippet in contract-drift.yml"
    );
    let mutated = workflow.replacen(target, commented, 1);
    let err = verify_pin_bearing_workflow(&mutated)
        .expect_err("commenting out the plugin-door invocation must fail the coverage guard");
    assert!(
        err.iter()
            .any(|msg| msg.contains("fln-unsafe-abi plugin door")),
        "expected plugin-door failure, got: {err:?}"
    );
}

#[test]
fn mutant_dropped_fln_require_reference_is_rejected() {
    let root = repo_root();
    let workflow = fs::read_to_string(root.join(".github/workflows/contract-drift.yml"))
        .expect("read contract-drift.yml");
    let target =
        "            FLN_REQUIRE_REFERENCE=1 \\\n            ./scripts/e2e/bignum_vectors.sh";
    let dropped = "            ./scripts/e2e/bignum_vectors.sh";
    assert!(
        workflow.contains(target),
        "expected bignum_vectors.sh FLN_REQUIRE_REFERENCE=1 prefix in contract-drift.yml"
    );
    let mutated = workflow.replacen(target, dropped, 1);
    let err = verify_pin_bearing_workflow(&mutated)
        .expect_err("dropping FLN_REQUIRE_REFERENCE=1 from bignum_vectors.sh must fail the guard");
    assert!(
        err.iter().any(|msg| msg.contains("bignum_vectors.sh")),
        "expected bignum_vectors.sh failure, got: {err:?}"
    );
}

#[test]
fn mutant_unpinned_job_is_rejected() {
    let root = repo_root();
    let workflow = fs::read_to_string(root.join(".github/workflows/contract-drift.yml"))
        .expect("read contract-drift.yml");
    let target = "elan toolchain install \"leanprover/lean4:$PIN_TAG\"";
    let matches = workflow.matches(target).count();
    assert!(
        matches >= 2,
        "expected at least 2 pin-bearing jobs installing leanprover/lean4:$PIN_TAG, found {matches}"
    );
    // Remove pin installation from the second job (`pin-gated-differentials`).
    let idx = workflow.rfind(target).expect("second pin install");
    let mut mutated = workflow.clone();
    mutated.replace_range(idx..idx + target.len(), "# elan install removed by mutant");
    let err = verify_pin_bearing_workflow(&mutated)
        .expect_err("removing pin installation from pin-gated-differentials must fail the guard");
    assert!(
        err.iter()
            .any(|msg| msg.contains("fln-unsafe-abi plugin door")
                && !err.iter().any(|m| m.contains("bignum_vectors.sh"))),
        "expected pin-gated-differentials targets to fail while contract-drift stays covered, got: {err:?}"
    );
}

#[test]
fn mutant_unset_fln_require_reference_is_rejected() {
    let root = repo_root();
    let workflow = fs::read_to_string(root.join(".github/workflows/contract-drift.yml"))
        .expect("read contract-drift.yml");
    let target = "          export FLN_REQUIRE_REFERENCE=1";
    let unsetting =
        "          export FLN_REQUIRE_REFERENCE=1\n          unset FLN_REQUIRE_REFERENCE";
    assert!(
        workflow.contains(target),
        "expected export FLN_REQUIRE_REFERENCE=1 in contract-drift.yml"
    );
    let mutated = workflow.replacen(target, unsetting, 1);
    let err = verify_pin_bearing_workflow(&mutated)
        .expect_err("unsetting FLN_REQUIRE_REFERENCE after export must fail the coverage guard");
    assert!(
        err.iter().any(|msg| msg.contains("pinned_nat_council")),
        "expected pinned_nat_council failure after unset FLN_REQUIRE_REFERENCE, got: {err:?}"
    );

    let plugin_target = "          cargo test --locked -p fln-unsafe-abi --lib \\";
    let env_u =
        "          env -u FLN_REQUIRE_REFERENCE cargo test --locked -p fln-unsafe-abi --lib \\";
    assert!(
        workflow.contains(plugin_target),
        "expected plugin-door cargo test line in contract-drift.yml"
    );
    let mutated_env_u = workflow.replacen(plugin_target, env_u, 1);
    let err_env_u = verify_pin_bearing_workflow(&mutated_env_u)
        .expect_err("env -u FLN_REQUIRE_REFERENCE on plugin-door must fail the coverage guard");
    assert!(
        err_env_u
            .iter()
            .any(|msg| msg.contains("fln-unsafe-abi plugin door")),
        "expected plugin-door failure after env -u FLN_REQUIRE_REFERENCE, got: {err_env_u:?}"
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
        "crates/fln-conformance/tests/real_module_fixtures_e2e.rs",
        "crates/fln-conformance/tests/core_observables.rs",
        "crates/fln-conformance/tests/d17i_constantinfo_kinds.rs",
        "crates/fln-conformance/tests/kernel_replay.rs",
        "crates/fln-conformance/tests/norm_num_kernel_replay.rs",
        "crates/fln-conformance/tests/reference_reject_council.rs",
        "crates/fln-conformance/tests/unfold_differential.rs",
        "crates/fln/tests/source_norm_num.rs",
        "crates/fln-kernel/tests/reference_differential.rs",
        "crates/fln-olean/src/rebuild.rs",
        "crates/fln-olean/src/decl.rs",
        "crates/fln-olean/tests/pinned_header_scan.rs",
        "crates/fln-olean/tests/decl_decode.rs",
        "crates/fln-olean/tests/ilean_codec.rs",
        "crates/fln-olean/tests/private_companion_decode.rs",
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
