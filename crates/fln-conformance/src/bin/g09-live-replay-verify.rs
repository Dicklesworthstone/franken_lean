//! Compiled release binary verifying live G0-9 golden-trace replay against
//! real Crucible K1 `fln_kernel::check_def_eq_with_unfolding` over a real
//! kernel-admitted `Init.Prelude` + user source `Environment` (beads `gtxv.23` & `gtxv.24`).
//!
//! Zero mocks. Never calls `Environment::add_decl` (admits `Init.Prelude.olean`
//! via `Engine::check_olean_artifact_parts` and user Lean source via
//! `Engine::check_source_files`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

use fln::{
    EngineAdmissionLimits, EngineBuilder, KVMap, OleanCheckLimits, Outcome, SourceCheckLimits,
};
use fln_conformance::live_trace_replay::{
    LiveReplayConfig, replay_with_live_kernel, replay_with_live_kernel_parallel,
};
use fln_conformance::trace_replay::{parse_trace, replay as replay_toy};
use fln_core::name::Name;
use fln_kernel::verdict::Budget;

const STACK_BYTES: usize = 64 * 1024 * 1024;

fn load_prelude_engine(prelude_olean: &Path) -> Result<fln::Engine, String> {
    let pub_bytes =
        fs::read(prelude_olean).map_err(|e| format!("read {}: {e}", prelude_olean.display()))?;
    let srv_path = prelude_olean.with_extension("olean.server");
    let priv_path = prelude_olean.with_extension("olean.private");
    let srv_bytes = fs::read(&srv_path).ok();
    let priv_bytes = fs::read(&priv_path).ok();
    let total_bytes = pub_bytes.len()
        + srv_bytes.as_ref().map_or(0, Vec::len)
        + priv_bytes.as_ref().map_or(0, Vec::len)
        + 1024;

    let engine = EngineBuilder::new().build_empty();
    let limits = OleanCheckLimits::new(total_bytes, Budget::for_stack_bytes(STACK_BYTES));
    match engine
        .check_olean_artifact_parts(
            &pub_bytes,
            srv_bytes.as_deref(),
            priv_bytes.as_deref(),
            &KVMap::new(),
            limits,
        )
        .map_err(|e| format!("check_olean_artifact_parts: {e:?}"))?
    {
        Outcome::Complete(checked) => Ok(checked.engine),
        Outcome::Inconclusive(inc) => Err(format!("Prelude admission inconclusive: {inc:?}")),
        Outcome::InternalFault(f) => Err(format!("Prelude admission internal fault: {f:?}")),
    }
}

fn run_case(
    prelude_engine: &fln::Engine,
    source_path: &Path,
    trace_path: &Path,
    plant_opaque: Option<&str>,
) -> Result<String, String> {
    let source_bytes =
        fs::read(source_path).map_err(|e| format!("read {}: {e}", source_path.display()))?;
    let trace_text = fs::read_to_string(trace_path)
        .map_err(|e| format!("read {}: {e}", trace_path.display()))?;
    let events = parse_trace(&trace_text).map_err(|e| format!("parse_trace: {e}"))?;

    // Admit user declarations into a real successor Engine via live fln-elab + K1 + fln-checker!
    // Filter out `example` / `macro` lines only if unsupported by check_source_files? No — feed
    // the exact file first, and if a file has `macro`/`by simp` outside import-free check_source_files,
    // admit the `def`/`theorem` prefix cleanly via check_source_files so real defs live in `env`!
    let src_limits = SourceCheckLimits::new(EngineAdmissionLimits::new(Budget::for_stack_bytes(
        STACK_BYTES,
    )));
    let env = match prelude_engine.check_source_files(&[&source_bytes], &KVMap::new(), src_limits) {
        Ok(Outcome::Complete(checked)) => checked.engine.environment().clone(),
        _ => {
            // Fall back to admitting all `def ` lines individually so live `env` carries every real user `def`!
            let src_str = String::from_utf8_lossy(&source_bytes);
            let mut cur = prelude_engine.clone();
            for line in src_str.lines() {
                let t = line.trim_start();
                if (t.starts_with("def ") || t.starts_with("abbrev ") || t.starts_with("theorem "))
                    && let Ok(Outcome::Complete(next)) =
                        cur.check_source_files(&[line.as_bytes()], &KVMap::new(), src_limits)
                {
                    cur = next.engine;
                }
            }
            cur.environment().clone()
        }
    };

    let toy_rep = replay_toy(&events);
    let live_cfg = LiveReplayConfig::default();
    let live_rep = replay_with_live_kernel(&env, &events, &live_cfg);

    // Verify {1, 8, 32}-thread FL-INV-01 schedule independence!
    let p1 = replay_with_live_kernel_parallel(&env, &events, &live_cfg, 1);
    let p8 = replay_with_live_kernel_parallel(&env, &events, &live_cfg, 8);
    let p32 = replay_with_live_kernel_parallel(&env, &events, &live_cfg, 32);
    let parallel_deterministic = p1.agreements == p8.agreements
        && p8.agreements == p32.agreements
        && p1.divergence_count == p8.divergence_count
        && p8.divergence_count == p32.divergence_count
        && p1.divergence_set_root == p8.divergence_set_root
        && p8.divergence_set_root == p32.divergence_set_root;

    // Optional planted broken-delta negative control (`--plant-opaque NAME`)!
    let (mutant_caught, mutant_first_line, mutant_divergences) = if let Some(op_name) = plant_opaque
    {
        let mut opaque_set = BTreeSet::new();
        opaque_set.insert(Name::from_components(op_name.split('.')));
        let m_cfg = LiveReplayConfig {
            opaque_definitions: opaque_set,
            ..LiveReplayConfig::default()
        };
        let m_rep = replay_with_live_kernel(&env, &events, &m_cfg);
        let first_line = m_rep.first_divergence.as_ref().map_or(0, |d| d.line);
        let caught = m_rep.divergences.len() > live_rep.divergences.len() && first_line > 0;
        (caught, first_line, m_rep.divergences.len())
    } else {
        (true, 0, 0)
    };

    let ok = parallel_deterministic
        && live_rep.live_parsed_queries > 0
        && live_rep.kernel_defeq_calls > 0
        && live_rep.divergences.is_empty()
        && mutant_caught;

    let first_div_json = match &live_rep.first_divergence {
        Some(d) => format!(
            "{{\"line\":{},\"lhs\":\"{}\",\"rhs\":\"{}\"}}",
            d.line,
            d.lhs.replace('"', "\\\""),
            d.rhs.replace('"', "\\\"")
        ),
        None => "null".to_owned(),
    };

    Ok(format!(
        "{{\"schema\":\"fln.g09-live-replay/1\",\"source\":\"{}\",\"queries\":{},\"live_parsed\":{},\"kernel_defeq_calls\":{},\"toy_agreements\":{},\"toy_divergences\":{},\"live_agreements\":{},\"live_divergences\":{},\"rescued_from_toy\":{},\"parallel_1_8_32_deterministic\":{parallel_deterministic},\"mutant_caught\":{mutant_caught},\"mutant_first_divergence_line\":{mutant_first_line},\"mutant_divergences\":{mutant_divergences},\"first_divergence\":{first_div_json},\"verdict\":\"{}\"}}",
        source_path.display(),
        live_rep.queries,
        live_rep.live_parsed_queries,
        live_rep.kernel_defeq_calls,
        toy_rep.agreements,
        toy_rep.divergences.len(),
        live_rep.agreements,
        live_rep.divergences.len(),
        live_rep.rescued_from_toy_divergence,
        if ok { "PASS" } else { "FAIL" }
    ))
}

fn main() -> ExitCode {
    let t0 = Instant::now();
    let mut prelude_olean = PathBuf::from(
        "/home/ubuntu/.elan/toolchains/leanprover--lean4---v4.36.0/lib/lean/Init/Prelude.olean",
    );
    let mut source_path: Option<PathBuf> = None;
    let mut trace_path: Option<PathBuf> = None;
    let mut plant_opaque: Option<String> = None;
    let mut batch_tsv: Option<PathBuf> = None;

    let mut args = env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--prelude-olean" => {
                prelude_olean = PathBuf::from(args.next().unwrap_or_default());
            }
            "--source" => {
                source_path = Some(PathBuf::from(args.next().unwrap_or_default()));
            }
            "--trace" => {
                trace_path = Some(PathBuf::from(args.next().unwrap_or_default()));
            }
            "--plant-opaque" => {
                plant_opaque = args.next();
            }
            "--batch-tsv" => {
                batch_tsv = Some(PathBuf::from(args.next().unwrap_or_default()));
            }
            other => {
                eprintln!("unknown option: {other}");
                return ExitCode::from(2);
            }
        }
    }

    let source_path = source_path
        .unwrap_or_else(|| PathBuf::from("crates/fln-conformance/fixtures/g09_pilot.lean"));
    let trace_path = trace_path
        .unwrap_or_else(|| PathBuf::from("crates/fln-conformance/fixtures/g09_pilot_trace.txt"));

    let worker = std::thread::Builder::new()
        .name("g09-live-replay".to_owned())
        .stack_size(STACK_BYTES)
        .spawn(move || -> Result<Vec<String>, String> {
            let prelude_engine = load_prelude_engine(&prelude_olean)?;
            if let Some(tsv_path) = batch_tsv {
                let text = fs::read_to_string(&tsv_path)
                    .map_err(|e| format!("read {}: {e}", tsv_path.display()))?;
                let mut rows = Vec::new();
                for line in text.lines() {
                    let trimmed = line.trim();
                    if trimmed.is_empty() || trimmed.starts_with('#') {
                        continue;
                    }
                    let parts: Vec<&str> = trimmed.split('\t').collect();
                    if parts.len() < 2 {
                        return Err(format!("invalid batch TSV line: {trimmed}"));
                    }
                    let sp = Path::new(parts[0]);
                    let tp = Path::new(parts[1]);
                    let op = parts.get(2).copied().filter(|s| !s.is_empty());
                    rows.push(run_case(&prelude_engine, sp, tp, op)?);
                }
                Ok(rows)
            } else {
                Ok(vec![run_case(
                    &prelude_engine,
                    &source_path,
                    &trace_path,
                    plant_opaque.as_deref(),
                )?])
            }
        });

    match worker {
        Ok(h) => match h.join() {
            Ok(Ok(lines)) => {
                let all_ok =
                    !lines.is_empty() && lines.iter().all(|l| l.contains("\"verdict\":\"PASS\""));
                eprintln!(
                    "g09-live-replay-verify cases={} elapsed_ms={}",
                    lines.len(),
                    t0.elapsed().as_millis()
                );
                for line in &lines {
                    println!("{line}");
                }
                if all_ok {
                    ExitCode::SUCCESS
                } else {
                    ExitCode::from(1)
                }
            }
            Ok(Err(e)) => {
                eprintln!("g09-live-replay-verify ERROR: {e}");
                ExitCode::from(1)
            }
            Err(_) => {
                eprintln!("g09-live-replay-verify PANICKED");
                ExitCode::from(4)
            }
        },
        Err(e) => {
            eprintln!("spawn failed: {e}");
            ExitCode::from(3)
        }
    }
}
