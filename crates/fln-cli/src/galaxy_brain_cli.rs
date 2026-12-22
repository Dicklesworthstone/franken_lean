//! Shared opt-in `--galaxy-brain` CLI option parser and transparency renderer
//! (bead `fln-rc1218-bridge-program-gtxv.59`, plan S10).
//!
//! Reusable across `fln doctor`, `fln build explain`, `fln diff`, `fln-bench`,
//! and Envoy MCP surfaces. Disabled by default: when omitted (or explicitly set
//! to `--galaxy-brain=off`), output bytes are guaranteed byte-identical to
//! baseline and card construction closures are never evaluated.

use crate::UsageError;
use fln_core::galaxy_brain::{
    GalaxyBrainCard, GalaxyBrainCardInput, GalaxyBrainCardKind, GalaxyBrainCollector,
    GalaxyBrainConfig, GalaxyBrainReport, GalaxyBrainValue,
};
use std::collections::BTreeMap;
use std::ffi::OsString;

/// Extract shared `--galaxy-brain` and `--galaxy-brain-max-cards` flags from a
/// subcommand's argument vector (stopping at `--`), preserving all other args.
pub(crate) fn take_galaxy_brain_option(
    arguments: Vec<OsString>,
) -> Result<(Vec<OsString>, GalaxyBrainConfig), UsageError> {
    let mut remaining = Vec::with_capacity(arguments.len());
    let mut config = GalaxyBrainConfig::disabled();
    let mut iter = arguments.into_iter();
    let mut options = true;

    while let Some(arg) = iter.next() {
        if !options {
            remaining.push(arg);
            continue;
        }
        if arg == "--" {
            options = false;
            remaining.push(arg);
            continue;
        }
        let Some(text) = arg.to_str() else {
            remaining.push(arg);
            continue;
        };
        if text == "--galaxy-brain" {
            config.enabled = true;
            continue;
        }
        if let Some(val) = text.strip_prefix("--galaxy-brain=") {
            match val {
                "on" | "true" | "1" => config.enabled = true,
                "off" | "false" | "0" => config.enabled = false,
                other => {
                    return Err(UsageError(format!(
                        "invalid value `{other}` for --galaxy-brain (expected on|off)"
                    )));
                }
            }
            continue;
        }
        if text == "--galaxy-brain-max-cards" {
            let next = iter.next().ok_or_else(|| {
                UsageError("--galaxy-brain-max-cards requires a non-negative integer".to_owned())
            })?;
            let raw = next.to_str().ok_or_else(|| {
                UsageError("--galaxy-brain-max-cards must be valid UTF-8".to_owned())
            })?;
            config.max_cards_per_run = raw.parse::<usize>().map_err(|_| {
                UsageError(format!(
                    "invalid value `{raw}` for --galaxy-brain-max-cards (expected non-negative integer)"
                ))
            })?;
            continue;
        }
        if let Some(raw) = text.strip_prefix("--galaxy-brain-max-cards=") {
            config.max_cards_per_run = raw.parse::<usize>().map_err(|_| {
                UsageError(format!(
                    "invalid value `{raw}` for --galaxy-brain-max-cards (expected non-negative integer)"
                ))
            })?;
            continue;
        }
        remaining.push(arg);
    }

    Ok((remaining, config))
}

/// Attach `"galaxy_brain": <report>` to a single-line JSON object response when
/// enabled; returns `base_json` byte-for-byte unchanged when disabled.
pub(crate) fn attach_json_report(base_json: &str, report: &GalaxyBrainReport) -> String {
    if !report.enabled {
        return base_json.to_owned();
    }
    let trimmed = base_json.trim_end_matches('\n');
    let trailing_newlines = &base_json[trimmed.len()..];
    if let Some(prefix) = trimmed.strip_suffix('}') {
        let mut out = String::with_capacity(base_json.len() + 256);
        out.push_str(prefix);
        out.push_str(",\"galaxy_brain\":");
        out.push_str(&report.to_canonical_json());
        out.push('}');
        out.push_str(trailing_newlines);
        out
    } else {
        base_json.to_owned()
    }
}

/// Append a collapsed human-readable transparency block when enabled; returns
/// `base_text` byte-for-byte unchanged when disabled.
pub(crate) fn append_human_report(base_text: &str, report: &GalaxyBrainReport) -> String {
    if !report.enabled {
        return base_text.to_owned();
    }
    let section = report.render_human();
    if section.is_empty() {
        return base_text.to_owned();
    }
    let mut out = String::with_capacity(base_text.len() + section.len() + 1);
    out.push_str(base_text);
    if !base_text.ends_with('\n') {
        out.push('\n');
    }
    out.push_str(&section);
    out
}

/// Build a truthful `InfoBudget` card summarizing `fln doctor`'s live probe checks.
pub(crate) fn build_doctor_report(
    config: GalaxyBrainConfig,
    required_total: usize,
    required_passed: usize,
    total_checks: usize,
    reference_tag: &str,
) -> GalaxyBrainReport {
    let mut collector = GalaxyBrainCollector::new(config);
    let _ = collector.push_lazy(|| {
        let mut values = BTreeMap::new();
        values.insert("required_passed".to_owned(), GalaxyBrainValue::Uint(required_passed as u64));
        values.insert("required_total".to_owned(), GalaxyBrainValue::Uint(required_total as u64));
        values.insert("total_checks".to_owned(), GalaxyBrainValue::Uint(total_checks as u64));
        values.insert(
            "reference_tag".to_owned(),
            GalaxyBrainValue::Text(reference_tag.to_owned()),
        );
        let all_ok = required_passed == required_total;
        GalaxyBrainCard::new(GalaxyBrainCardInput {
            id: "doctor.environment_probe".to_owned(),
            title: "Environment Probe Required-Check Gate".to_owned(),
            card_kind: GalaxyBrainCardKind::InfoBudget,
            equation: "exit_code = 0 iff required_passed == required_total (optional info checks never fail gate)"
                .to_owned(),
            substituted: format!(
                "required_passed = {required_passed} / {required_total} (total_checks = {total_checks}) -> exit_code = {}",
                u8::from(!all_ok)
            ),
            values,
            intuition: if all_ok {
                "All required local toolchain probes passed; optional tools are reported informatively."
                    .to_owned()
            } else {
                "At least one required local toolchain probe failed, forcing a fail-closed exit code 1."
                    .to_owned()
            },
            assumptions: vec![
                format!("pinned reference epoch = {reference_tag}"),
                "source pipeline smoke check runs within SOURCE_RUN_KERNEL_STACK_BYTES budget"
                    .to_owned(),
            ],
            counterfactual: if all_ok {
                "If any required check (source_pipeline_smoke or checkout pin agreement) fails, exit_code flips from 0 to 1."
                    .to_owned()
            } else {
                "Repairing every failing required probe restores required_passed == required_total and flips exit_code from 1 to 0."
                    .to_owned()
            },
            evidence_links: vec!["SUITE.lock".to_owned(), "fln doctor".to_owned()],
        })
    });
    collector.finish()
}

/// Build a truthful `TransportPlan` card summarizing `fln build explain`.
pub(crate) fn build_explain_report(
    config: GalaxyBrainConfig,
    exit_code: u8,
    target: Option<&str>,
) -> GalaxyBrainReport {
    let mut collector = GalaxyBrainCollector::new(config);
    let _ = collector.push_lazy(|| {
        let target_label = target.unwrap_or("<default>");
        let mut values = BTreeMap::new();
        values.insert("exit_code".to_owned(), GalaxyBrainValue::Uint(u64::from(exit_code)));
        values.insert(
            "target".to_owned(),
            GalaxyBrainValue::Text(target_label.to_owned()),
        );
        GalaxyBrainCard::new(GalaxyBrainCardInput {
            id: "build.explain_plan".to_owned(),
            title: "Build Invalidation Explainability Summary".to_owned(),
            card_kind: GalaxyBrainCardKind::TransportPlan,
            equation: "rebuild(T) = file_cone_changed(T) || missing_artifact(T) (faithful model until Ledger B1 cutover)"
                .to_owned(),
            substituted: format!(
                "target = {target_label}, explain_exit_code = {exit_code}"
            ),
            values,
            intuition: "Reports the exact Reference-faithful rebuild decision for the requested target without mutating workspace artifacts."
                .to_owned(),
            assumptions: vec![
                "explain operates read-only over the current Lake/workspace snapshot".to_owned(),
            ],
            counterfactual: "Changing any upstream imported module header or deleting the target artifact flips skip -> rebuild."
                .to_owned(),
            evidence_links: vec!["fln build explain".to_owned()],
        })
    });
    collector.finish()
}

/// Build a truthful `ObstructionWitness` report for `fln diff --merge`,
/// appending every concrete Čech H¹ sheaf-cohomology obstruction card
/// (`fln_ledger::coherence::SheafCoherenceVerdict`) alongside the summary gate card.
pub(crate) fn build_merge_report_with_sheaf(
    config: GalaxyBrainConfig,
    total_decls: usize,
    conflict_count: usize,
    outcome: &str,
    sheaf: &fln_ledger::coherence::SheafCoherenceVerdict,
) -> GalaxyBrainReport {
    let mut collector = GalaxyBrainCollector::new(config);
    let _ = collector.push_lazy(|| {
        let mut values = BTreeMap::new();
        values.insert(
            "total_decls".to_owned(),
            GalaxyBrainValue::Uint(total_decls as u64),
        );
        values.insert(
            "delta_or_conflicts".to_owned(),
            GalaxyBrainValue::Uint(conflict_count as u64),
        );
        values.insert(
            "outcome".to_owned(),
            GalaxyBrainValue::Text(outcome.to_owned()),
        );
        values.insert(
            "h1_vanishes".to_owned(),
            GalaxyBrainValue::Bool(sheaf.h1_vanishes),
        );
        values.insert(
            "overlaps_checked".to_owned(),
            GalaxyBrainValue::Uint(sheaf.overlaps_checked as u64),
        );
        values.insert(
            "cech_obstructions".to_owned(),
            GalaxyBrainValue::Uint(sheaf.obstructions.len() as u64),
        );
        values.insert(
            "cech_witness_digest".to_owned(),
            GalaxyBrainValue::Text(sheaf.witness_digest.to_hex()),
        );
        GalaxyBrainCard::new(GalaxyBrainCardInput {
            id: "diff.semantic_merge_gate".to_owned(),
            title: "3-Way Semantic Merge & Čech H¹ Coherence Gate".to_owned(),
            card_kind: GalaxyBrainCardKind::ObstructionWitness,
            equation: "merge_admitted iff |conflicts| == 0 && !imports_diverge && |raw_hazards| == 0 && H¹(U, F) == 0"
                .to_owned(),
            substituted: format!(
                "|conflicts| = {conflict_count}, h1_vanishes = {}, overlaps = {}, declarations = {total_decls} -> outcome = {outcome}",
                sheaf.h1_vanishes, sheaf.overlaps_checked
            ),
            values,
            intuition: if conflict_count == 0 && sheaf.h1_vanishes {
                "No declaration divergence, import divergence, read-after-write hazard, or Čech H¹ gluing obstruction detected; merged set still requires kernel re-check."
                    .to_owned()
            } else {
                "Semantic merge blocked fail-closed because branches exhibit overlapping declaration, extension, import, or Čech H¹ sheaf gluing obstructions."
                    .to_owned()
            },
            assumptions: vec![
                "BASE, LEFT, and RIGHT each passed checked-module elaboration".to_owned(),
                "Čech 1-cocycle coboundary δ⁰(s) evaluated across Env, Simp, Inst, and Notation planes".to_owned(),
            ],
            counterfactual: if conflict_count == 0 && sheaf.h1_vanishes {
                "Introducing an overlapping edit to any shared declaration, extension plane, or read dependency makes H¹(U, F) != 0 and flips outcome from merged to blocked (exit 1)."
                    .to_owned()
            } else {
                "Reconciling all reported semantic conflicts and Čech H¹ gluing obstructions restores H¹(U, F) == 0 and flips outcome from blocked to merged (exit 0)."
                    .to_owned()
            },
            evidence_links: vec![
                "fln diff --merge".to_owned(),
                "crates/fln-ledger/src/coherence.rs".to_owned(),
            ],
        })
    });
    for ob in &sheaf.obstructions {
        let _ = collector.push_lazy(|| Ok(ob.to_galaxy_brain_card()));
    }
    collector.finish()
}

/// Build a truthful `ObstructionWitness` or `CausalEffect` card summarizing `fln diff`.
pub(crate) fn build_diff_report(
    config: GalaxyBrainConfig,
    is_merge: bool,
    total_decls: usize,
    delta_or_conflicts: usize,
    outcome: &str,
) -> GalaxyBrainReport {
    let mut collector = GalaxyBrainCollector::new(config);
    let _ = collector.push_lazy(|| {
        let mut values = BTreeMap::new();
        values.insert("total_decls".to_owned(), GalaxyBrainValue::Uint(total_decls as u64));
        values.insert(
            "delta_or_conflicts".to_owned(),
            GalaxyBrainValue::Uint(delta_or_conflicts as u64),
        );
        values.insert("outcome".to_owned(), GalaxyBrainValue::Text(outcome.to_owned()));
        if is_merge {
            GalaxyBrainCard::new(GalaxyBrainCardInput {
                id: "diff.semantic_merge_gate".to_owned(),
                title: "3-Way Semantic Merge Coherence Gate".to_owned(),
                card_kind: GalaxyBrainCardKind::ObstructionWitness,
                equation: "merge_admitted iff |conflicts| == 0 && !imports_diverge && |raw_hazards| == 0"
                    .to_owned(),
                substituted: format!(
                    "|conflicts| = {delta_or_conflicts}, declarations = {total_decls} -> outcome = {outcome}"
                ),
                values,
                intuition: if delta_or_conflicts == 0 {
                    "No declaration divergence, import divergence, or read-after-write hazard detected; merged set still requires kernel re-check."
                        .to_owned()
                } else {
                    "Semantic merge blocked fail-closed because branches exhibit overlapping declaration, import, or read-after-write conflicts."
                        .to_owned()
                },
                assumptions: vec![
                    "BASE, LEFT, and RIGHT each passed checked-module elaboration".to_owned(),
                ],
                counterfactual: if delta_or_conflicts == 0 {
                    "Introducing an overlapping edit to any shared declaration or read dependency flips outcome from merged to blocked (exit 1)."
                        .to_owned()
                } else {
                    "Resolving all reported semantic conflicts reduces |conflicts| to 0 and flips outcome from blocked to merged (exit 0)."
                        .to_owned()
                },
                evidence_links: vec!["fln diff --merge".to_owned()],
            })
        } else {
            GalaxyBrainCard::new(GalaxyBrainCardInput {
                id: "diff.semantic_source_delta".to_owned(),
                title: "Multi-Level Semantic Diff Summary".to_owned(),
                card_kind: GalaxyBrainCardKind::CausalEffect,
                equation: "unchanged iff |added| + |removed| + |modified| == 0 && !imports_changed"
                    .to_owned(),
                substituted: format!(
                    "changed_decls = {delta_or_conflicts} / {total_decls} -> outcome = {outcome}"
                ),
                values,
                intuition: "Classifies checked declaration changes by semantic level (interface vs. proof-only) instead of raw text diff."
                    .to_owned(),
                assumptions: vec![
                    "LEFT and RIGHT were checked under identical import posture".to_owned(),
                ],
                counterfactual: "Editing only a proof body keeps interface hashes unchanged; changing a declaration type flips proof-only -> interface change."
                    .to_owned(),
                evidence_links: vec!["fln diff --source".to_owned()],
            })
        }
    });
    collector.finish()
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_core::galaxy_brain::GALAXY_BRAIN_REPORT_SCHEMA;

    fn args(xs: &[&str]) -> Vec<OsString> {
        xs.iter().map(OsString::from).collect()
    }

    #[test]
    fn parses_galaxy_brain_flags_and_rejects_invalid_values() {
        let (rest, cfg) = take_galaxy_brain_option(args(&["--json"])).unwrap();
        assert!(!cfg.enabled);
        assert_eq!(rest, args(&["--json"]));

        let (rest, cfg) = take_galaxy_brain_option(args(&[
            "--json",
            "--galaxy-brain",
            "--galaxy-brain-max-cards=5",
        ]))
        .unwrap();
        assert!(cfg.enabled);
        assert_eq!(cfg.max_cards_per_run, 5);
        assert_eq!(rest, args(&["--json"]));

        let (rest, cfg) = take_galaxy_brain_option(args(&[
            "--galaxy-brain=on",
            "--galaxy-brain=off",
            "--",
            "--galaxy-brain",
        ]))
        .unwrap();
        assert!(!cfg.enabled);
        assert_eq!(rest, args(&["--", "--galaxy-brain"]));

        assert!(take_galaxy_brain_option(args(&["--galaxy-brain=maybe"])).is_err());
        assert!(take_galaxy_brain_option(args(&["--galaxy-brain-max-cards=nope"])).is_err());
    }

    #[test]
    fn observer_invariance_default_doctor_output_is_byte_identical() {
        let baseline_json = crate::render_doctor(true, b"def doctorProbe : Nat := 6 * 7");
        let off_json = crate::render_doctor_with_galaxy_brain(
            true,
            b"def doctorProbe : Nat := 6 * 7",
            GalaxyBrainConfig::disabled(),
        );
        assert_eq!(baseline_json, off_json);

        let baseline_human = crate::render_doctor(false, b"def doctorProbe : Nat := 6 * 7");
        let off_human = crate::render_doctor_with_galaxy_brain(
            false,
            b"def doctorProbe : Nat := 6 * 7",
            GalaxyBrainConfig::disabled(),
        );
        assert_eq!(baseline_human, off_human);
    }

    #[test]
    fn enabled_doctor_emits_round_trippable_report_and_respects_truncation() {
        let out = crate::render_doctor_with_galaxy_brain(
            true,
            b"def doctorProbe : Nat := 6 * 7",
            GalaxyBrainConfig::enabled_default(),
        );
        assert_eq!(out.exit_code, 0);
        let marker = ",\"galaxy_brain\":";
        let idx = out.stdout.find(marker).expect("galaxy_brain json field");
        let report_json = out.stdout[idx + marker.len()..]
            .trim_end_matches('\n')
            .strip_suffix('}')
            .expect("closing outer brace");
        let parsed = GalaxyBrainReport::from_canonical_json(report_json)
            .expect("valid GalaxyBrainReport JSON");
        assert!(parsed.enabled);
        assert_eq!(parsed.cards.len(), 1);
        assert_eq!(parsed.cards_truncated, 0);
        assert_eq!(parsed.cards[0].card_kind(), GalaxyBrainCardKind::InfoBudget);
        assert!(report_json.contains(GALAXY_BRAIN_REPORT_SCHEMA));

        // FL-INV-07 max_cards_per_run = 0 truncation test.
        let truncated = crate::render_doctor_with_galaxy_brain(
            true,
            b"def doctorProbe : Nat := 6 * 7",
            GalaxyBrainConfig {
                enabled: true,
                max_cards_per_run: 0,
                max_card_bytes: 16_384,
            },
        );
        let idx2 = truncated.stdout.find(marker).expect("galaxy_brain field");
        let rj2 = truncated.stdout[idx2 + marker.len()..]
            .trim_end_matches('\n')
            .strip_suffix('}')
            .expect("closing brace");
        let parsed2 = GalaxyBrainReport::from_canonical_json(rj2).expect("truncated report");
        assert!(parsed2.enabled);
        assert!(parsed2.cards.is_empty());
        assert_eq!(parsed2.cards_truncated, 1);
    }
}
