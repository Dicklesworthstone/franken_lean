//! Tribunal CLI for file-scale T2/T3 declaration-identity differential runs
//! against the pinned Reference `lean -o` (beads `fln-file-scale-t2-differential-5f1b`,
//! `fln-t2-baseline-identity-z90j`, `fln-t2-baseline-identity-test-q7nm`).
//!
//! Ordinary verification (read-only; checks ledger epoch/commit/normalizer/population
//! before invoking the Reference or loading imports):
//!   t2-differential [--workspace DIR] [--pin-lean BIN] [--jobs N]
//!                   [--ledger PATH] [--resume PATH] [--allow-partial-resume] [--log PATH]
//!
//! Deliberate baseline migration (never overwrites baseline unless `--publish-migration`
//! is passed AND all safety/explanation gates succeed; retains old baseline backup):
//!   t2-differential [--workspace DIR] [--pin-lean BIN] [--jobs N]
//!                   --migrate-from OLD_LEDGER --migrate-report REPORT_MD
//!                   [--migrate-out NEW_LEDGER] [--migrate-backup BACKUP_PATH]
//!                   [--migrate-explanations TSV_PATH] [--publish-migration]
//!                   [--resume PATH] [--allow-partial-resume] [--log PATH]
#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use fln_conformance::t2_differential::parse_reviewed_explanations;
use fln_conformance::t2_differential::runner::{
    LEDGER_REL, RunMode, RunOptions, run_file_scale_differential,
};

fn suite_lock_field(root: &Path, prefix: &str) -> Option<String> {
    let lock = fs::read_to_string(root.join("SUITE.lock")).ok()?;
    lock.lines()
        .find(|line| line.starts_with("reference leanprover/lean4 "))?
        .split_whitespace()
        .find_map(|field| field.strip_prefix(prefix).map(str::to_owned))
}

fn default_pin_lean(tag: &str) -> Option<PathBuf> {
    if let Ok(path) =
        std::env::var("FLN_REFERENCE_BIN").or_else(|_| std::env::var("FLN_REFERENCE_LEAN"))
    {
        let candidate = PathBuf::from(path);
        return candidate.is_file().then_some(candidate);
    }
    let home = std::env::var_os("HOME")?;
    let candidate = PathBuf::from(home)
        .join(".elan/toolchains")
        .join(format!("leanprover--lean4---{tag}"))
        .join("bin/lean");
    candidate.is_file().then_some(candidate)
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut workspace: Option<PathBuf> = None;
    let mut pin_lean_override: Option<PathBuf> = None;
    let mut pin_tag_override: Option<String> = None;
    let mut pin_commit_override: Option<String> = None;
    let mut ledger_override: Option<PathBuf> = None;
    let mut migrate_from: Option<PathBuf> = None;
    let mut migrate_out: Option<PathBuf> = None;
    let mut migrate_backup: Option<PathBuf> = None;
    let mut migrate_report: Option<PathBuf> = None;
    let mut migrate_explanations_path: Option<PathBuf> = None;
    let mut publish_migration = false;
    let mut options = RunOptions::default();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--workspace" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("error: --workspace requires a path");
                    return ExitCode::from(2);
                };
                workspace = Some(PathBuf::from(val));
            }
            "--pin-lean" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("error: --pin-lean requires a path");
                    return ExitCode::from(2);
                };
                pin_lean_override = Some(PathBuf::from(val));
            }
            "--pin-tag" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("error: --pin-tag requires a value");
                    return ExitCode::from(2);
                };
                pin_tag_override = Some(val.clone());
            }
            "--pin-commit" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("error: --pin-commit requires a value");
                    return ExitCode::from(2);
                };
                pin_commit_override = Some(val.clone());
            }
            "--jobs" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("error: --jobs requires a positive integer");
                    return ExitCode::from(2);
                };
                match val.parse::<usize>().ok().filter(|n| *n > 0) {
                    Some(n) => options.workers = n,
                    None => {
                        eprintln!("error: invalid --jobs value {val:?}");
                        return ExitCode::from(2);
                    }
                }
            }
            "--ledger" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("error: --ledger requires a path");
                    return ExitCode::from(2);
                };
                ledger_override = Some(PathBuf::from(val));
            }
            "--resume" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("error: --resume requires a path");
                    return ExitCode::from(2);
                };
                options.resume_path = Some(PathBuf::from(val));
            }
            "--allow-partial-resume" => {
                options.allow_partial_resume = true;
            }
            "--log" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("error: --log requires a path");
                    return ExitCode::from(2);
                };
                options.log_path = Some(PathBuf::from(val));
            }
            "--migrate-from" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("error: --migrate-from requires a path");
                    return ExitCode::from(2);
                };
                migrate_from = Some(PathBuf::from(val));
            }
            "--migrate-out" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("error: --migrate-out requires a path");
                    return ExitCode::from(2);
                };
                migrate_out = Some(PathBuf::from(val));
            }
            "--migrate-backup" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("error: --migrate-backup requires a path");
                    return ExitCode::from(2);
                };
                migrate_backup = Some(PathBuf::from(val));
            }
            "--migrate-report" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("error: --migrate-report requires a path");
                    return ExitCode::from(2);
                };
                migrate_report = Some(PathBuf::from(val));
            }
            "--migrate-explanations" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("error: --migrate-explanations requires a path");
                    return ExitCode::from(2);
                };
                migrate_explanations_path = Some(PathBuf::from(val));
            }
            "--publish-migration" => {
                publish_migration = true;
            }
            "--write-ledger" => {
                eprintln!(
                    "error[CLI_FORBIDDEN_SILENT_OVERWRITE]: --write-ledger is removed; use explicit --migrate-from / --migrate-report / --publish-migration instead"
                );
                return ExitCode::from(2);
            }
            other => {
                eprintln!("error: unknown option {other:?}");
                return ExitCode::from(2);
            }
        }
        i += 1;
    }

    let root =
        workspace.unwrap_or_else(|| std::env::current_dir().unwrap_or_else(|_| PathBuf::from(".")));
    let Some(pin_tag) = pin_tag_override.or_else(|| suite_lock_field(&root, "tag=")) else {
        eprintln!(
            "error: SUITE.lock under {} has no reference tag",
            root.display()
        );
        return ExitCode::from(3);
    };
    let Some(pin_commit) = pin_commit_override.or_else(|| suite_lock_field(&root, "commit="))
    else {
        eprintln!(
            "error: SUITE.lock under {} has no reference commit",
            root.display()
        );
        return ExitCode::from(3);
    };
    let Some(pin_lean) = pin_lean_override.or_else(|| default_pin_lean(&pin_tag)) else {
        eprintln!("error: pinned Reference lean for {pin_tag} not found");
        return ExitCode::from(3);
    };

    if let Some(old_ledger_path) = migrate_from {
        if ledger_override.is_some() {
            eprintln!("error: --ledger cannot be combined with --migrate-from");
            return ExitCode::from(2);
        }
        let Some(report_path) = migrate_report else {
            eprintln!("error: --migrate-from requires --migrate-report PATH");
            return ExitCode::from(2);
        };
        let output_ledger_path = migrate_out.unwrap_or_else(|| root.join(LEDGER_REL));
        let backup_ledger_path = migrate_backup.unwrap_or_else(|| {
            let mut os = old_ledger_path.as_os_str().to_os_string();
            os.push(".backup");
            PathBuf::from(os)
        });
        let reviewed_explanations = if let Some(path) = migrate_explanations_path {
            match fs::read_to_string(&path)
                .map_err(|e| format!("read {}: {e}", path.display()))
                .and_then(|text| parse_reviewed_explanations(&text))
            {
                Ok(map) => map,
                Err(error) => {
                    eprintln!("error: {error}");
                    return ExitCode::from(2);
                }
            }
        } else {
            BTreeMap::new()
        };
        options.mode = RunMode::Migrate {
            old_ledger_path,
            output_ledger_path,
            backup_ledger_path,
            report_path,
            publish: publish_migration,
            reviewed_explanations,
        };
    } else {
        if publish_migration
            || migrate_out.is_some()
            || migrate_backup.is_some()
            || migrate_report.is_some()
            || migrate_explanations_path.is_some()
        {
            eprintln!("error: migration flags require --migrate-from OLD_LEDGER");
            return ExitCode::from(2);
        }
        options.mode = RunMode::Verify {
            ledger_path: ledger_override,
        };
    }

    match run_file_scale_differential(&root, &pin_lean, &pin_tag, &pin_commit, &options) {
        Ok(summary) => {
            println!(
                "t2-differential: pin={} commit={} normalizer={} population={} binary={} pin_exe_supplied={} pin_exe_resolved={} pin_exe_digest={} total={} resumed={}",
                summary.identity.pin_tag,
                summary.identity.pin_commit,
                summary.identity.normalizer.as_str(),
                &summary.identity.population_digest[..16],
                &summary.binary_digest[..16],
                summary.pin_executable.supplied_path.display(),
                summary.pin_executable.resolved_path.display(),
                &summary.pin_executable.content_digest[..16],
                summary.observed.len(),
                summary.resumed_rows,
            );
            for (family, s) in &summary.per_family {
                println!(
                    "  family={family:<15} total={:<3} both_accept={:<3} both_reject={:<2} native_rejects={:<2} false_accept={} inconclusive={} primary_t2_id={:<3} full_t2_id={:<3} t3_id={:<3}",
                    s.total,
                    s.both_accept,
                    s.both_reject,
                    s.native_rejects,
                    s.false_accept,
                    s.inconclusive,
                    s.primary_t2_identical,
                    s.full_t2_identical,
                    s.t3_identical
                );
            }
            if let Some(diff) = &summary.migration_diff {
                println!(
                    "  migration: {} ({}) -> {} ({}) | pin_verdict_changes={} native_regressions={} lost_primary_t2={} lost_full_t2={} gained_primary_t2={} gained_full_t2={} t3_changes={} unexplained={}",
                    diff.old_pin_tag,
                    diff.old_pin_commit,
                    diff.new_identity.pin_tag,
                    diff.new_identity.pin_commit,
                    diff.pin_verdict_changes.len(),
                    diff.native_verdict_changes.len(),
                    diff.lost_primary_t2.len(),
                    diff.lost_full_t2.len(),
                    diff.gained_primary_t2.len(),
                    diff.gained_full_t2.len(),
                    diff.t3_changes.len(),
                    diff.unexplained_files().len(),
                );
            }
            for imp in &summary.improvements {
                println!("  {imp}");
            }
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("error[{}]: {error}", error.code());
            ExitCode::from(error.exit_code())
        }
    }
}
