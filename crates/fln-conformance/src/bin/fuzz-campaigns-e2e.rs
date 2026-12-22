//! Zero-mock CLI runner and self-verifier for the 4 budgeted product fuzz targets,
//! Hierarchical Delta Debugger (HDD), T5 Concolic guard solver, Family 27 Submodular
//! corpus minimizer, and all 12 `ci/CAMPAIGN_OWNER_MATRIX.txt` adapters
//! (beads `fln-rc1218-bridge-program-gtxv.11` & `.12`).
#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use fln_conformance::campaign::{AdapterState, OwnerMatrix};
use fln_conformance::fuzz_campaigns::{
    campaign_ndjson_digest, minimize_corpus_submodular, run_all_12_matrix_adapters,
    run_deep_4_branch_concolic_differential, run_planted_bug_controls_4_domains,
    verify_seed_replay_determinism,
};

fn usage() -> &'static str {
    "Usage:\n\
       fuzz-campaigns-e2e run-all [--repo-root <dir>] [--executions <N>] [--seed <u64>] [--out-ndjson <path>]\n\
       fuzz-campaigns-e2e self-verify [--repo-root <dir>]\n"
}

fn load_bead_ids(repo: &Path) -> Result<BTreeSet<String>, String> {
    let text = fs::read_to_string(repo.join(".beads/issues.jsonl"))
        .map_err(|e| format!("read .beads/issues.jsonl: {e}"))?;
    let mut ids = BTreeSet::new();
    for line in text.lines() {
        if line.trim().is_empty() {
            continue;
        }
        let at = if let Some(p) = line.find("\"id\":\"") {
            p + 6
        } else if let Some(p) = line.find("\"id\": \"") {
            p + 7
        } else {
            continue;
        };
        let rest = &line[at..];
        if let Some(end) = rest.find('"') {
            ids.insert(rest[..end].to_owned());
        }
    }
    Ok(ids)
}

fn verify_campaign_owner_matrix(repo: &Path) -> Result<(usize, usize), String> {
    let text = fs::read_to_string(repo.join("ci/CAMPAIGN_OWNER_MATRIX.txt"))
        .map_err(|e| format!("read ci/CAMPAIGN_OWNER_MATRIX.txt: {e}"))?;
    let matrix = OwnerMatrix::parse(&text).map_err(|e| format!("matrix parse: {e}"))?;
    let beads = load_bead_ids(repo)?;
    let errors = matrix.validate(|id| beads.contains(id));
    if !errors.is_empty() {
        return Err(format!("matrix validation errors: {errors:?}"));
    }
    let registered = matrix
        .adapters
        .iter()
        .filter(|r| r.state == AdapterState::Registered)
        .count();
    let green = matrix
        .adapters
        .iter()
        .filter(
            |r| matches!(&r.state, AdapterState::Green { evidence } if !evidence.trim().is_empty()),
        )
        .count();
    if registered != 0 || green != 12 {
        return Err(format!(
            "CAMPAIGN_OWNER_MATRIX.txt must have 12 green / 0 registered adapters, got green={green}, registered={registered}"
        ));
    }
    Ok((green, registered))
}

fn cmd_run_all(args: &[String]) -> Result<ExitCode, String> {
    let mut repo_root = PathBuf::from(".");
    let mut executions = 10_000_u64;
    let mut seed = 0x464C_4E11_u64;
    let mut out_ndjson: Option<PathBuf> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--repo-root" => {
                i += 1;
                repo_root = PathBuf::from(args.get(i).ok_or("--repo-root requires path")?);
            }
            "--executions" => {
                i += 1;
                executions = args
                    .get(i)
                    .ok_or("--executions requires u64")?
                    .parse::<u64>()
                    .map_err(|e| format!("bad --executions: {e}"))?;
            }
            "--seed" => {
                i += 1;
                let raw = args.get(i).ok_or("--seed requires u64")?;
                seed = if let Some(hex) = raw.strip_prefix("0x") {
                    u64::from_str_radix(hex, 16).map_err(|e| format!("bad hex --seed: {e}"))?
                } else {
                    raw.parse::<u64>().map_err(|e| format!("bad --seed: {e}"))?
                };
            }
            "--out-ndjson" => {
                i += 1;
                out_ndjson = Some(PathBuf::from(
                    args.get(i).ok_or("--out-ndjson requires path")?,
                ));
            }
            other => return Err(format!("unknown arg `{other}`")),
        }
        i += 1;
    }

    let reports = run_all_12_matrix_adapters(&repo_root, seed, executions);
    let mut ndjson = String::new();
    let mut total_panics = 0u64;
    let mut total_divergences = 0u64;
    let mut total_execs = 0u64;
    let mut green_adapters = 0usize;

    for r in &reports {
        ndjson.push_str(&r.to_ndjson());
        total_panics += r.panics;
        total_divergences += r.divergences;
        total_execs += r.executions;
        if r.status == "green" {
            green_adapters += 1;
        }
    }

    if let Some(out) = &out_ndjson {
        if let Some(parent) = out.parent() {
            fs::create_dir_all(parent).map_err(|e| format!("mkdir {}: {e}", parent.display()))?;
        }
        fs::write(out, &ndjson).map_err(|e| format!("write {}: {e}", out.display()))?;
    }

    let digest = campaign_ndjson_digest(&reports);
    let (matrix_green, matrix_registered) = verify_campaign_owner_matrix(&repo_root)?;

    println!(
        "FUZZ_CAMPAIGNS_E2E adapters={green_adapters}/12 matrix_green={matrix_green}/12 \
         matrix_registered={matrix_registered} total_executions={total_execs} \
         panics={total_panics} divergences={total_divergences} digest={}",
        &digest[..16]
    );

    if green_adapters != 12 || total_panics != 0 || total_divergences != 0 {
        return Err(format!(
            "campaign failed: green={green_adapters}/12, panics={total_panics}, divergences={total_divergences}"
        ));
    }
    Ok(ExitCode::SUCCESS)
}

fn cmd_self_verify(args: &[String]) -> Result<ExitCode, String> {
    let mut repo_root = PathBuf::from(".");
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--repo-root" {
            i += 1;
            repo_root = PathBuf::from(args.get(i).ok_or("--repo-root requires path")?);
        }
        i += 1;
    }

    // 1. Planted bugs in all 4 domains discovered <= 500 seeds + HDD 500-line & 132-node shrink
    let (c_olean, c_kernel, c_elab, c_vm, shrunk_lines, shrunk_nodes) =
        run_planted_bug_controls_4_domains()?;

    // 2. Seed replay determinism
    if !verify_seed_replay_determinism(0x5EED_1218, 250) {
        return Err("seed replay determinism check failed".to_owned());
    }

    // 3. T5 deep 4-branch concolic differential (concolic <= 1000 vs blind miss + HDD <= 10 lines)
    let concolic = run_deep_4_branch_concolic_differential(0xC0C0_1218, 1_000);
    if concolic.blind_hit_step.is_some() {
        return Err("blind random unexpectedly hit deep 4-branch guard".to_owned());
    }
    let concolic_hit = concolic
        .concolic_hit_step
        .ok_or("concolic solver missed deep 4-branch guard within 1,000 steps")?;
    let c_src = concolic
        .shrunk_source
        .as_ref()
        .ok_or("concolic HDD source shrink missing")?;
    let c_expr = concolic
        .shrunk_expr
        .as_ref()
        .ok_or("concolic HDD expr shrink missing")?;
    if c_src.final_lines > 10 || c_expr.final_measure > 15 {
        return Err(format!(
            "concolic HDD exceeded bounds: lines={}, nodes={}",
            c_src.final_lines, c_expr.final_measure
        ));
    }

    // 4. Family 27 Submodular corpus minimization: >= 99% coverage in <= 20% of raw corpus
    let mut raw_covs: Vec<BTreeSet<u64>> = Vec::with_capacity(200);
    // 15 anchor seeds collectively covering 150 unique branches; 185 redundant variants covering subsets
    for a in 0..15_u64 {
        let mut s = BTreeSet::new();
        for b in 0..10_u64 {
            s.insert(a * 10 + b);
        }
        raw_covs.push(s);
    }
    for r in 0..185_u64 {
        let mut s = BTreeSet::new();
        let base = (r % 15) * 10;
        for b in 0..5_u64 {
            s.insert(base + b);
        }
        raw_covs.push(s);
    }
    let submod = minimize_corpus_submodular(&raw_covs, 0.99);
    if submod.coverage_retained_ratio < 0.99 || submod.corpus_minimized_ratio > 0.20 {
        return Err(format!(
            "submodular corpus minimization failed target: retained={:.4}, ratio={:.4}",
            submod.coverage_retained_ratio, submod.corpus_minimized_ratio
        ));
    }

    // 5. Campaign Owner Matrix live validation (12/12 green, 0 registered)
    let (matrix_green, matrix_registered) = verify_campaign_owner_matrix(&repo_root)?;

    println!(
        "{{\"schema\":\"fln.fuzz-campaigns.self-verify/1\",\"planted_cases\":{{\"olean\":{c_olean},\
         \"kernel\":{c_kernel},\"elab\":{c_elab},\"vm\":{c_vm}}},\"hdd_500_to_lines\":{shrunk_lines},\
         \"hdd_132_to_nodes\":{shrunk_nodes},\"seed_replay_deterministic\":true,\
         \"concolic_blind_hit\":false,\"concolic_hit_step\":{concolic_hit},\
         \"concolic_guards_solved\":{},\"concolic_hdd_lines\":{},\"concolic_hdd_nodes\":{},\
         \"submodular_retained\":{:.4},\"submodular_ratio\":{:.4},\
         \"matrix_green\":{matrix_green},\"matrix_registered\":{matrix_registered},\"status\":\"PASS\"}}",
        concolic.ledger.guards_solved,
        c_src.final_lines,
        c_expr.final_measure,
        submod.coverage_retained_ratio,
        submod.corpus_minimized_ratio,
    );
    Ok(ExitCode::SUCCESS)
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let res = match args.first().map(String::as_str) {
        Some("run-all") => cmd_run_all(&args[1..]),
        Some("self-verify") => cmd_self_verify(&args[1..]),
        _ => {
            eprint!("{}", usage());
            return ExitCode::from(2);
        }
    };
    match res {
        Ok(code) => code,
        Err(err) => {
            eprintln!("error: {err}");
            ExitCode::FAILURE
        }
    }
}
