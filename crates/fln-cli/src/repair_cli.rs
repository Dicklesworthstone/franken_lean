//! Real `fln repair` and `fln counterfactual` CLI verbs backed by
//! `fln_hound::{BloodhoundIndex, propose_proof_repairs, run_counterfactual_analysis}`,
//! `checked_module` (Crucible K1 + independent checker admission), and atomic
//! rollback on unrepairable or unsound patches (Plan §16.1; beads `gtxv.45` & `gtxv.46`).

use std::collections::BTreeSet;
use std::ffi::OsString;
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};

use fln::source_check::modules::reuse::ImportPosture;
use fln_core::name::Name;
use fln_hound::{
    BloodhoundIndex, CandidateVerification, HoundLimits, IndexedDeclaration,
    run_counterfactual_analysis,
};
use fln_server::json_string;

use crate::policy_flags::{active_cli_policy, mode_as_str};
use crate::source_check::checked_module::{self, CheckedModuleOptions};
use crate::source_check::take_import_posture_option;
use crate::{
    MultiplexerOutput, SOURCE_RUN_DEFAULT_MAX_BYTES, UsageError, default_import_jobs,
    take_jobs_option,
};

const REPAIR_SCHEMA: &str = "fln.repair/1";
const COUNTERFACTUAL_SCHEMA: &str = "fln.counterfactual/1";

pub(crate) const REPAIR_USAGE: &str = concat!(
    "Usage:\n",
    "  fln repair [--apply] [--json] [--import-posture recheck|reuse-verified] [--jobs N] [--max-bytes BYTES] FILE.lean\n",
    "\n",
    "Diagnoses broken proof/definition references in FILE.lean, retrieves candidate\n",
    "replacements via Bloodhound, and kernel-checks every candidate patch through\n",
    "Crucible before reporting or (with --apply) atomically writing FILE.lean.\n",
    "Unsound or unrepairable proofs fail closed leaving FILE.lean byte-identical.\n",
);

pub(crate) const COUNTERFACTUAL_USAGE: &str = concat!(
    "Usage:\n",
    "  fln counterfactual [--without-import MOD | --minimal-simp] [--json] [--import-posture recheck|reuse-verified] [--jobs N] [--max-bytes BYTES] FILE.lean\n",
    "\n",
    "Replays FILE.lean through Crucible with each import or `@[simp]` rule dropped\n",
    "in turn via `fln_hound::run_counterfactual_analysis`, partitioning dependencies\n",
    "into genuinely load-bearing vs. redundant (prunable) sets.\n",
);

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct RepairCommand {
    pub(crate) help: bool,
    pub(crate) apply: bool,
    pub(crate) json: bool,
    pub(crate) import_posture: ImportPosture,
    pub(crate) jobs: NonZeroUsize,
    pub(crate) max_bytes: usize,
    pub(crate) path: PathBuf,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct CounterfactualCommand {
    pub(crate) help: bool,
    pub(crate) without_import: Option<String>,
    pub(crate) minimal_simp: bool,
    pub(crate) json: bool,
    pub(crate) import_posture: ImportPosture,
    pub(crate) jobs: NonZeroUsize,
    pub(crate) max_bytes: usize,
    pub(crate) path: PathBuf,
}

fn take_opt(
    flag: &str,
    arg: &OsString,
    rest: &mut std::vec::IntoIter<OsString>,
) -> Result<Option<OsString>, UsageError> {
    let Some(text) = arg.to_str() else {
        return Ok(None);
    };
    if text == flag {
        let v = rest
            .next()
            .ok_or_else(|| UsageError(format!("{flag} requires a value")))?;
        Ok(Some(v))
    } else if let Some(val) = text.strip_prefix(flag).and_then(|s| s.strip_prefix('=')) {
        Ok(Some(OsString::from(val)))
    } else {
        Ok(None)
    }
}

pub(crate) fn parse_repair(arguments: Vec<OsString>) -> Result<RepairCommand, UsageError> {
    let (arguments, jobs_opt) = take_jobs_option(arguments)?;
    let (arguments, import_posture) = take_import_posture_option(arguments)?;
    let jobs = jobs_opt.unwrap_or_else(default_import_jobs);
    let mut iter = arguments.into_iter();
    let mut apply = false;
    let mut json = false;
    let mut max_bytes = SOURCE_RUN_DEFAULT_MAX_BYTES;
    let mut paths: Vec<PathBuf> = Vec::new();
    let mut options = true;

    while let Some(arg) = iter.next() {
        if options && arg == "--" {
            options = false;
            continue;
        }
        if options && (arg == "--help" || arg == "-h") {
            return Ok(RepairCommand {
                help: true,
                apply: false,
                json,
                import_posture,
                jobs,
                max_bytes,
                path: PathBuf::new(),
            });
        }
        if options && arg == "--apply" {
            apply = true;
            continue;
        }
        if options && arg == "--json" {
            json = true;
            continue;
        }
        if options {
            if let Some(v) = take_opt("--max-bytes", &arg, &mut iter)? {
                let raw = v
                    .to_str()
                    .ok_or_else(|| UsageError("--max-bytes must be valid UTF-8".to_owned()))?;
                max_bytes = raw
                    .parse::<usize>()
                    .map_err(|_| UsageError(format!("invalid --max-bytes `{raw}`")))?;
                if max_bytes == 0 {
                    return Err(UsageError("--max-bytes must be positive".to_owned()));
                }
                continue;
            }
            if arg.as_encoded_bytes().first() == Some(&b'-') {
                return Err(UsageError(format!(
                    "unknown option `{}` for `fln repair`",
                    arg.to_string_lossy()
                )));
            }
        }
        paths.push(PathBuf::from(arg));
    }

    if paths.len() != 1 {
        return Err(UsageError(
            "fln repair requires exactly one FILE.lean path".to_owned(),
        ));
    }
    Ok(RepairCommand {
        help: false,
        apply,
        json,
        import_posture,
        jobs,
        max_bytes,
        path: paths.into_iter().next().expect("1 path"),
    })
}

pub(crate) fn parse_counterfactual(
    arguments: Vec<OsString>,
) -> Result<CounterfactualCommand, UsageError> {
    let (arguments, jobs_opt) = take_jobs_option(arguments)?;
    let (arguments, import_posture) = take_import_posture_option(arguments)?;
    let jobs = jobs_opt.unwrap_or_else(default_import_jobs);
    let mut iter = arguments.into_iter();
    let mut without_import: Option<String> = None;
    let mut minimal_simp = false;
    let mut json = false;
    let mut max_bytes = SOURCE_RUN_DEFAULT_MAX_BYTES;
    let mut paths: Vec<PathBuf> = Vec::new();
    let mut options = true;

    while let Some(arg) = iter.next() {
        if options && arg == "--" {
            options = false;
            continue;
        }
        if options && (arg == "--help" || arg == "-h") {
            return Ok(CounterfactualCommand {
                help: true,
                without_import: None,
                minimal_simp: false,
                json,
                import_posture,
                jobs,
                max_bytes,
                path: PathBuf::new(),
            });
        }
        if options && arg == "--minimal-simp" {
            minimal_simp = true;
            continue;
        }
        if options && arg == "--json" {
            json = true;
            continue;
        }
        if options {
            if let Some(v) = take_opt("--without-import", &arg, &mut iter)? {
                let raw = v
                    .to_str()
                    .ok_or_else(|| UsageError("--without-import must be valid UTF-8".to_owned()))?;
                without_import = Some(raw.to_owned());
                continue;
            }
            if let Some(v) = take_opt("--max-bytes", &arg, &mut iter)? {
                let raw = v
                    .to_str()
                    .ok_or_else(|| UsageError("--max-bytes must be valid UTF-8".to_owned()))?;
                max_bytes = raw
                    .parse::<usize>()
                    .map_err(|_| UsageError(format!("invalid --max-bytes `{raw}`")))?;
                if max_bytes == 0 {
                    return Err(UsageError("--max-bytes must be positive".to_owned()));
                }
                continue;
            }
            if arg.as_encoded_bytes().first() == Some(&b'-') {
                return Err(UsageError(format!(
                    "unknown option `{}` for `fln counterfactual`",
                    arg.to_string_lossy()
                )));
            }
        }
        paths.push(PathBuf::from(arg));
    }

    if paths.len() != 1 {
        return Err(UsageError(
            "fln counterfactual requires exactly one FILE.lean path".to_owned(),
        ));
    }
    Ok(CounterfactualCommand {
        help: false,
        without_import,
        minimal_simp,
        json,
        import_posture,
        jobs,
        max_bytes,
        path: paths.into_iter().next().expect("1 path"),
    })
}

fn extract_unknown_identifiers(diagnostic: &str) -> Vec<String> {
    let mut found = Vec::new();
    let mut seen = BTreeSet::new();
    for needle in [
        "Unknown identifier `",
        "unknown identifier `",
        "Unknown constant `",
        "unknown constant `",
        "unknown identifier '",
    ] {
        let mut rest = diagnostic;
        while let Some(pos) = rest.find(needle) {
            let after = &rest[pos + needle.len()..];
            let end_char = if needle.ends_with('\'') { '\'' } else { '`' };
            if let Some(end) = after.find(end_char) {
                let ident = after[..end].trim();
                if !ident.is_empty() && seen.insert(ident.to_owned()) {
                    found.push(ident.to_owned());
                }
                rest = &after[end + 1..];
            } else {
                break;
            }
        }
    }
    found
}

fn declared_names_in_source(source: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for line in source.lines() {
        let trimmed = line.trim_start();
        let after_attr = if trimmed.starts_with("@[") {
            trimmed
                .find(']')
                .map(|i| trimmed[i + 1..].trim_start())
                .unwrap_or(trimmed)
        } else {
            trimmed
        };
        for kw in ["theorem ", "lemma ", "def ", "abbrev ", "axiom "] {
            if let Some(rest) = after_attr.strip_prefix(kw) {
                let name: String = rest
                    .chars()
                    .take_while(|c| c.is_alphanumeric() || *c == '_' || *c == '.' || *c == '\'')
                    .collect();
                if !name.is_empty() && seen.insert(name.clone()) {
                    out.push(name);
                }
                break;
            }
        }
    }
    out
}

fn replace_whole_identifier(source: &str, old_id: &str, new_id: &str) -> String {
    let mut out = String::with_capacity(source.len() + 32);
    let bytes = source.as_bytes();
    let old_bytes = old_id.as_bytes();
    let is_id_char = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'\'';
    let mut i = 0usize;
    while i < bytes.len() {
        if i + old_bytes.len() <= bytes.len() && &bytes[i..i + old_bytes.len()] == old_bytes {
            let prev_ok = i == 0 || !is_id_char(bytes[i - 1]);
            let next_ok =
                i + old_bytes.len() == bytes.len() || !is_id_char(bytes[i + old_bytes.len()]);
            if prev_ok && next_ok {
                out.push_str(new_id);
                i += old_bytes.len();
                continue;
            }
        }
        let ch = source[i..].chars().next().expect("valid utf8");
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

fn similarity_score(a: &str, b: &str) -> usize {
    let al = a.to_ascii_lowercase();
    let bl = b.to_ascii_lowercase();
    let mut score = 0usize;
    if al == bl {
        score += 100;
    }
    if bl.contains(&al) || al.contains(&bl) {
        score += 40;
    }
    let atoks: BTreeSet<&str> = al.split(['_', '.']).filter(|s| !s.is_empty()).collect();
    let btoks: BTreeSet<&str> = bl.split(['_', '.']).filter(|s| !s.is_empty()).collect();
    score += atoks.intersection(&btoks).count() * 25;
    score
}

fn write_atomic_no_corrupt(path: &Path, contents: &str) -> Result<(), String> {
    let parent = path.parent().unwrap_or_else(|| Path::new("."));
    let file_name = path
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("repaired.lean");
    let tmp = parent.join(format!(".{file_name}.fln-repair.tmp"));
    std::fs::write(&tmp, contents).map_err(|e| format!("write tmp failed: {e}"))?;
    std::fs::rename(&tmp, path).map_err(|e| format!("atomic rename failed: {e}"))?;
    Ok(())
}

pub(crate) fn run_repair(cmd: RepairCommand) -> MultiplexerOutput {
    if cmd.help {
        return MultiplexerOutput::success(REPAIR_USAGE.to_owned());
    }
    let source = match std::fs::read_to_string(&cmd.path) {
        Ok(s) => s,
        Err(e) => {
            return MultiplexerOutput::failure(
                format!("fln repair: cannot read {}: {e}\n", cmd.path.display()),
                2,
            );
        }
    };
    let opts = CheckedModuleOptions {
        max_bytes: cmd.max_bytes,
        jobs: cmd.jobs,
        posture: cmd.import_posture,
        cancellation: None,
    };

    // 1. Check original file through Crucible.
    let err_diag = match checked_module::check_file(&cmd.path, opts) {
        Ok(view) => {
            let root = view.logical_root.0.to_hex();
            if cmd.json {
                return MultiplexerOutput::success(format!(
                    "{{\"schema\":{},\"status\":\"already_valid\",\"repaired\":false,\"applied\":false,\"kernelChecked\":true,\"path\":{},\"logicalRoot\":{}}}\n",
                    json_string(REPAIR_SCHEMA),
                    json_string(&cmd.path.display().to_string()),
                    json_string(&root),
                ));
            }
            return MultiplexerOutput::success(format!(
                "fln repair: {} already checks cleanly (root={root})\n",
                cmd.path.display()
            ));
        }
        Err(err) => err.detail,
    };

    // 2. Build candidate replacement pool from Bloodhound-indexed prefix + declared names.
    let unknown_ids = extract_unknown_identifiers(&err_diag);
    let mut candidate_names = declared_names_in_source(&source);

    // Also try checking each valid prefix block to seed BloodhoundIndex with real typed declarations!
    let mut index = BloodhoundIndex::new();
    let limits = HoundLimits::default();
    let mut prefix = String::new();
    for line in source.lines() {
        let mut trial = prefix.clone();
        trial.push_str(line);
        trial.push('\n');
        if let Ok(view) =
            checked_module::check_inline(&trial, Name::from_components(["FlnRepairPrefix"]), opts)
        {
            let root_bytes = view.logical_root_bytes();
            for d in &view.declarations {
                let name_str = d.display_name.to_display_string();
                if !candidate_names.contains(&name_str) {
                    candidate_names.push(name_str);
                }
                let _ = index.upsert(
                    IndexedDeclaration {
                        name: d.display_name.clone(),
                        statement: d.info.constant_val().type_.clone(),
                        docstring: d.docstring.clone(),
                        required_imports: Vec::new(),
                        required_instances: Vec::new(),
                        is_simp: d.is_simp,
                        is_instance: d.is_instance,
                        prior_use_count: 0,
                        fragility_score: 0,
                        uses_private_api: d.is_private,
                        logical_root: root_bytes,
                    },
                    limits,
                );
            }
            prefix = trial;
        }
    }

    // 3. Try every ranked replacement for every broken identifier and REQUIRE
    //    full Crucible K1 + independent checker acceptance before accepting!
    let mut candidates_tried = 0usize;
    let mut rejected_by_kernel = 0usize;
    let mut working_source = source.clone();
    let mut applied_replacements: Vec<(String, String)> = Vec::new();

    for broken_id in &unknown_ids {
        let mut scored: Vec<(usize, String)> = candidate_names
            .iter()
            .filter(|c| c.as_str() != broken_id.as_str())
            .map(|c| (similarity_score(broken_id, c), c.clone()))
            .collect();
        scored.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));

        for (_, repl) in scored {
            candidates_tried += 1;
            let patched = replace_whole_identifier(&working_source, broken_id, &repl);
            if patched == working_source {
                continue;
            }
            match checked_module::check_inline(
                &patched,
                Name::from_components(["FlnRepairCandidate"]),
                opts,
            ) {
                Ok(checked) => {
                    working_source = patched;
                    applied_replacements.push((broken_id.clone(), repl));
                    let root = checked.logical_root.0.to_hex();
                    let mut wrote = false;
                    if cmd.apply {
                        if let Err(io_err) = write_atomic_no_corrupt(&cmd.path, &working_source) {
                            return MultiplexerOutput::failure(
                                format!("fln repair: {io_err}\n"),
                                2,
                            );
                        }
                        wrote = true;
                    }
                    if cmd.json {
                        let repls_json: Vec<String> = applied_replacements
                            .iter()
                            .map(|(a, b)| {
                                format!("{{\"from\":{},\"to\":{}}}", json_string(a), json_string(b))
                            })
                            .collect();
                        return MultiplexerOutput::success(format!(
                            "{{\"schema\":{},\"status\":\"repaired\",\"repaired\":true,\"applied\":{wrote},\"kernelChecked\":true,\"path\":{},\"indexedCandidates\":{},\"candidatesTried\":{candidates_tried},\"rejectedByKernel\":{rejected_by_kernel},\"replacements\":[{}],\"logicalRoot\":{}}}\n",
                            json_string(REPAIR_SCHEMA),
                            json_string(&cmd.path.display().to_string()),
                            index.len(),
                            repls_json.join(","),
                            json_string(&root),
                        ));
                    }
                    return MultiplexerOutput::success(format!(
                        "fln repair: repaired {} ({} replacement(s), kernel_checked=true, applied={wrote}, root={root})\n",
                        cmd.path.display(),
                        applied_replacements.len()
                    ));
                }
                Err(_) => {
                    rejected_by_kernel += 1;
                }
            }
        }
    }

    // Unrepairable or all candidates rejected by Crucible -> fail closed, ZERO file mutations!
    if cmd.json {
        MultiplexerOutput {
            stdout: format!(
                "{{\"schema\":{},\"status\":\"unrepaired\",\"repaired\":false,\"applied\":false,\"kernelChecked\":false,\"path\":{},\"indexedCandidates\":{},\"candidatesTried\":{candidates_tried},\"rejectedByKernel\":{rejected_by_kernel},\"error\":{}}}\n",
                json_string(REPAIR_SCHEMA),
                json_string(&cmd.path.display().to_string()),
                index.len(),
                json_string(&err_diag),
            ),
            stderr: String::new(),
            exit_code: 1,
        }
    } else {
        MultiplexerOutput::failure(
            format!(
                "fln repair: unrepaired ({candidates_tried} candidate(s) tried, {rejected_by_kernel} rejected by Crucible; file untouched)\n"
            ),
            1,
        )
    }
}

pub(crate) fn run_counterfactual(cmd: CounterfactualCommand) -> MultiplexerOutput {
    if cmd.help {
        return MultiplexerOutput::success(COUNTERFACTUAL_USAGE.to_owned());
    }
    let source = match std::fs::read_to_string(&cmd.path) {
        Ok(s) => s,
        Err(e) => {
            return MultiplexerOutput::failure(
                format!(
                    "fln counterfactual: cannot read {}: {e}\n",
                    cmd.path.display()
                ),
                2,
            );
        }
    };
    let opts = CheckedModuleOptions {
        max_bytes: cmd.max_bytes,
        jobs: cmd.jobs,
        posture: cmd.import_posture,
        cancellation: None,
    };

    // Baseline check MUST succeed before running counterfactual ablations!
    let base_view = match checked_module::check_file(&cmd.path, opts) {
        Ok(v) => v,
        Err(err) => {
            return MultiplexerOutput::failure(
                format!(
                    "fln counterfactual: baseline file failed to check: {}\n",
                    err.detail
                ),
                1,
            );
        }
    };

    let mut targets: Vec<Name> = Vec::new();
    let mode_label: &str;

    if let Some(ref imp) = cmd.without_import {
        mode_label = "without-import";
        targets.push(Name::from_components(imp.split('.')));
    } else if cmd.minimal_simp {
        mode_label = "minimal-simp";
        for d in &base_view.declarations {
            if d.is_simp {
                targets.push(d.display_name.clone());
            }
        }
    } else {
        mode_label = "all-imports-and-simp";
        for imp in &base_view.declared_imports {
            targets.push(imp.clone());
        }
        for d in &base_view.declarations {
            if d.is_simp {
                targets.push(d.display_name.clone());
            }
        }
    }

    let mut never_cancel = || false;
    let report = match run_counterfactual_analysis(
        base_view.identity.module_name.clone(),
        &targets,
        HoundLimits::default(),
        &mut never_cancel,
        |dep: &Name| {
            let dep_str = dep.to_display_string();
            let ablated = if cmd.minimal_simp
                || base_view
                    .declarations
                    .iter()
                    .any(|d| d.is_simp && d.display_name == *dep)
            {
                // Strip `@[simp]` attribute from lines declaring `dep_str`
                source
                    .lines()
                    .map(|line| {
                        let t = line.trim_start();
                        if t.starts_with("@[simp]") && line.contains(&dep_str) {
                            line.replacen("@[simp]", "", 1)
                        } else {
                            line.to_owned()
                        }
                    })
                    .collect::<Vec<_>>()
                    .join("\n")
                    + "\n"
            } else {
                // Drop `import <dep_str>` line
                source
                    .lines()
                    .filter(|line| {
                        let t = line.trim();
                        t != format!("import {dep_str}")
                    })
                    .collect::<Vec<_>>()
                    .join("\n")
                    + "\n"
            };

            match checked_module::check_inline(
                &ablated,
                Name::from_components(["FlnCounterfactualProbe"]),
                opts,
            ) {
                Ok(v) => CandidateVerification::Accepted {
                    receipt_digest: v.logical_root_bytes(),
                    kernel_cost: 1,
                },
                Err(e) => CandidateVerification::Rejected { reason: e.detail },
            }
        },
    ) {
        Ok(r) => r,
        Err(e) => {
            return MultiplexerOutput::failure(
                format!("fln counterfactual: analysis failed: {e:?}\n"),
                1,
            );
        }
    };

    let policy = active_cli_policy();
    let policy_json = format!(
        "{{\"mode\":{},\"reproducible\":{},\"noPlugins\":{},\"pureElab\":{},\"trust\":{}}}",
        json_string(mode_as_str(policy.mode)),
        policy.reproducible,
        policy.no_plugins,
        policy.pure_elab,
        json_string(policy.trust.as_str()),
    );
    if cmd.json {
        let lb: Vec<String> = report
            .load_bearing
            .iter()
            .map(|n| json_string(&n.to_display_string()))
            .collect();
        let rd: Vec<String> = report
            .redundant
            .iter()
            .map(|n| json_string(&n.to_display_string()))
            .collect();
        let inc: Vec<String> = report
            .inconclusive
            .iter()
            .map(|n| json_string(&n.to_display_string()))
            .collect();
        MultiplexerOutput::success(format!(
            "{{\"schema\":{},\"mode\":{},\"path\":{},\"policy\":{policy_json},\"targetsProbed\":{},\"loadBearing\":[{}],\"redundant\":[{}],\"inconclusive\":[{}]}}\n",
            json_string(COUNTERFACTUAL_SCHEMA),
            json_string(mode_label),
            json_string(&cmd.path.display().to_string()),
            targets.len(),
            lb.join(","),
            rd.join(","),
            inc.join(","),
        ))
    } else {
        MultiplexerOutput::success(format!(
            "fln counterfactual ({mode_label}): {} probed — {} load-bearing, {} redundant, {} inconclusive\n",
            targets.len(),
            report.load_bearing.len(),
            report.redundant.len(),
            report.inconclusive.len(),
        ))
    }
}
