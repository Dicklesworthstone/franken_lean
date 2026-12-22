//! Live release-executable runner for all 88 `KERNEL_CONTRACT.md` rules
//! (176 positive + negative/inconclusive fixtures) + 5 planted mutants +
//! real `.olean` emission for `fln check-olean` and pinned Reference
//! `leanchecker` v4.36.0 (beads `fln-rc1218-bridge-program-gtxv.39` & `.40`).

#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;

use fln_conformance::kernel_contract_fixtures::{
    all_rule_fixtures, run_all_rule_fixtures, run_planted_mutant_suite,
    verify_contract_registration,
};

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c <= '\u{1f}' => {
                use std::fmt::Write as _;
                let _ = write!(&mut out, "\\u{:04x}", u32::from(c));
            }
            c => out.push(c),
        }
    }
    out
}

fn opt_json_str(v: Option<&str>) -> String {
    match v {
        Some(s) => format!("\"{}\"", json_escape(s)),
        None => "null".to_string(),
    }
}

fn main() -> ExitCode {
    let mut args = env::args().skip(1);
    let mut emit_dir: Option<PathBuf> = None;
    let mut contract_path: Option<PathBuf> = None;
    let mut run_mutants = false;
    let mut run_fixtures = false;
    let mut validate_contract = false;

    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--emit-oleans" => {
                let Some(dir) = args.next() else {
                    eprintln!("--emit-oleans requires a directory path");
                    return ExitCode::from(2);
                };
                emit_dir = Some(PathBuf::from(dir));
            }
            "--contract" => {
                let Some(path) = args.next() else {
                    eprintln!("--contract requires a file path");
                    return ExitCode::from(2);
                };
                contract_path = Some(PathBuf::from(path));
                validate_contract = true;
            }
            "--run-fixtures" => run_fixtures = true,
            "--run-mutants" => run_mutants = true,
            "--all" => {
                run_fixtures = true;
                run_mutants = true;
                validate_contract = true;
            }
            other => {
                eprintln!("unknown argument: {other}");
                return ExitCode::from(2);
            }
        }
    }

    if !run_fixtures && !run_mutants && !validate_contract {
        run_fixtures = true;
        run_mutants = true;
        validate_contract = true;
    }

    let mut failed = false;

    if validate_contract {
        let path = contract_path.unwrap_or_else(|| PathBuf::from("KERNEL_CONTRACT.md"));
        let text = match fs::read_to_string(&path) {
            Ok(t) => t,
            Err(e) => {
                eprintln!("cannot read {}: {e}", path.display());
                return ExitCode::from(1);
            }
        };
        let findings = verify_contract_registration(&text);
        let ok = findings.is_empty();
        if !ok {
            failed = true;
        }
        println!(
            "{{\"record\":\"contract_registration\",\"path\":\"{}\",\"rules_registered\":{},\"findings_count\":{},\"ok\":{},\"findings\":\"{}\"}}",
            json_escape(&path.display().to_string()),
            all_rule_fixtures().len(),
            findings.len(),
            ok,
            json_escape(&findings.join("; "))
        );
    }

    if run_fixtures {
        let evals = match run_all_rule_fixtures(emit_dir.as_deref()) {
            Ok(e) => e,
            Err(err) => {
                eprintln!("fixture run error: {err}");
                return ExitCode::from(1);
            }
        };
        for ev in &evals {
            if !ev.in_process_match {
                failed = true;
            }
            println!(
                "{{\"record\":\"fixture\",\"rule_id\":\"{}\",\"fixture_kind\":\"{}\",\"expected\":\"{}\",\"k1_verdict\":\"{}\",\"k1_detail\":\"{}\",\"checker_verdict\":\"{}\",\"checker_detail\":\"{}\",\"elapsed_ms\":{},\"in_process_match\":{},\"olean_module\":\"{}\",\"olean_base_module\":{},\"ref_timeout_source\":{},\"allow_checker_defer\":{},\"allow_ref_skip_reason\":{}}}",
                ev.rule_id,
                ev.fixture_kind,
                ev.expected.as_str(),
                ev.k1_verdict.kind_str(),
                json_escape(ev.k1_verdict.detail()),
                ev.checker_verdict.kind_str(),
                json_escape(ev.checker_verdict.detail()),
                ev.elapsed_ms,
                ev.in_process_match,
                json_escape(&ev.olean_module_name),
                opt_json_str(ev.olean_base_module_name.as_deref()),
                opt_json_str(ev.reference_lean_timeout_source),
                ev.allow_checker_defer,
                opt_json_str(ev.allow_ref_skip_reason),
            );
        }
    }

    if run_mutants {
        let pairs = all_rule_fixtures();
        let reports = run_planted_mutant_suite(&pairs);
        for rep in &reports {
            if !rep.killed {
                failed = true;
            }
            println!(
                "{{\"record\":\"mutant\",\"mutant_id\":\"{}\",\"baseline_passed\":{},\"killed\":{},\"killed_by\":\"{}\",\"detail\":\"{}\"}}",
                rep.mutant.id(),
                rep.baseline_passed,
                rep.killed,
                json_escape(&rep.killed_by_rules.join(",")),
                json_escape(&rep.detail),
            );
        }
    }

    if failed {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}
