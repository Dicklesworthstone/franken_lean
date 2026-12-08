//! Standalone WASM/WASI and native offline sealed-capsule Judge CLI (`fln-wasm-judge`).
//!
//! Reads a sealed `.flnpack` capsule (default / `--flnpack`) or standalone `.olean`
//! artifact (`--olean`) from `stdin` up to the configured byte budget, runs the
//! independent `fln-checker` seat via `fln-wasm`, prints the deterministic
//! `fln.wasm-judge-verdict/1` JSON report (or `fln.wasm-judge-browse/1` under
//! `--browse`, or `fln.wasm-judge-deps/1` under `--deps <DECL>`) to `stdout`,
//! and exits with the strict FL-INV-07 exit code (`0` accepted, `1` rejected,
//! `2` malformed/usage, `3` inconclusive/I/O).
//!
//! Compiles cleanly for `wasm32-wasip1` and native targets with `#![forbid(unsafe_code)]`
//! and zero external dependencies.

#![forbid(unsafe_code)]

use std::io::{self, Read, Write};
use std::process::ExitCode;

use fln_core::name::Name;
use fln_wasm::{
    BrowseError, BrowseQuery, DEFAULT_MAX_DEP_SLICE_DEPTH, DEFAULT_MAX_DEP_SLICE_NODES, PIN_COMMIT,
    PIN_TAG, PINNED_EPOCH, SCHEMA_WASM_JUDGE_VERDICT, Verdict, VerificationBudget,
    inspect_flnpack_capsule, verify_flnpack_capsule, verify_olean_parts,
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum InputMode {
    Flnpack,
    Olean,
}

enum OutputMode {
    Verdict,
    Browse(BrowseQuery),
    Deps {
        root: Name,
        max_nodes: usize,
        max_depth: usize,
    },
}

enum Action {
    Help,
    Version,
    Run {
        mode: InputMode,
        output: OutputMode,
        budget: VerificationBudget,
    },
}

fn parse_lean_name(raw: &str, flag: &str) -> Result<Name, String> {
    if raw.is_empty() || raw.split('.').any(str::is_empty) {
        return Err(format!("invalid {flag} declaration/module name `{raw}`"));
    }
    Ok(Name::from_components(raw.split('.')))
}

fn parse_args<I>(args: I) -> Result<Action, String>
where
    I: IntoIterator<Item = String>,
{
    let mut mode: Option<InputMode> = None;
    let mut budget = VerificationBudget::default();
    let mut want_browse = false;
    let mut deps_root: Option<Name> = None;
    let mut offset: Option<usize> = None;
    let mut page_size: Option<usize> = None;
    let mut module_filter: Option<Name> = None;
    let mut name_prefix: Option<String> = None;
    let mut max_nodes: Option<usize> = None;
    let mut max_depth: Option<usize> = None;

    let mut iter = args.into_iter();
    while let Some(arg) = iter.next() {
        match arg.as_str() {
            "-h" | "--help" => return Ok(Action::Help),
            "-V" | "--version" => return Ok(Action::Version),
            "--flnpack" => {
                if matches!(mode, Some(InputMode::Olean)) {
                    return Err("--flnpack and --olean are mutually exclusive".to_owned());
                }
                mode = Some(InputMode::Flnpack);
            }
            "--olean" => {
                if matches!(mode, Some(InputMode::Flnpack)) {
                    return Err("--flnpack and --olean are mutually exclusive".to_owned());
                }
                mode = Some(InputMode::Olean);
            }
            "--browse" => {
                want_browse = true;
            }
            "--deps" => {
                if deps_root.is_some() {
                    return Err("--deps may only be specified once".to_owned());
                }
                let raw = iter
                    .next()
                    .ok_or_else(|| "--deps requires a declaration name".to_owned())?;
                deps_root = Some(parse_lean_name(&raw, "--deps")?);
            }
            "--offset" => {
                let raw = iter
                    .next()
                    .ok_or_else(|| "--offset requires a usize value".to_owned())?;
                offset = Some(
                    raw.parse::<usize>()
                        .map_err(|_| format!("invalid --offset value `{raw}`"))?,
                );
            }
            "--page-size" => {
                let raw = iter
                    .next()
                    .ok_or_else(|| "--page-size requires a usize value".to_owned())?;
                page_size = Some(
                    raw.parse::<usize>()
                        .map_err(|_| format!("invalid --page-size value `{raw}`"))?,
                );
            }
            "--module" => {
                let raw = iter
                    .next()
                    .ok_or_else(|| "--module requires a module name".to_owned())?;
                module_filter = Some(parse_lean_name(&raw, "--module")?);
            }
            "--prefix" => {
                let raw = iter
                    .next()
                    .ok_or_else(|| "--prefix requires a string value".to_owned())?;
                name_prefix = Some(raw);
            }
            "--max-nodes" => {
                let raw = iter
                    .next()
                    .ok_or_else(|| "--max-nodes requires a usize value".to_owned())?;
                max_nodes = Some(
                    raw.parse::<usize>()
                        .map_err(|_| format!("invalid --max-nodes value `{raw}`"))?,
                );
            }
            "--max-depth" => {
                let raw = iter
                    .next()
                    .ok_or_else(|| "--max-depth requires a usize value".to_owned())?;
                max_depth = Some(
                    raw.parse::<usize>()
                        .map_err(|_| format!("invalid --max-depth value `{raw}`"))?,
                );
            }
            "--max-declarations" => {
                let raw = iter
                    .next()
                    .ok_or_else(|| "--max-declarations requires a u32 value".to_owned())?;
                budget.max_declarations = raw
                    .parse::<u32>()
                    .map_err(|_| format!("invalid --max-declarations value `{raw}`"))?;
            }
            "--max-payload-bytes" => {
                let raw = iter
                    .next()
                    .ok_or_else(|| "--max-payload-bytes requires a u64 value".to_owned())?;
                budget.max_payload_bytes = raw
                    .parse::<u64>()
                    .map_err(|_| format!("invalid --max-payload-bytes value `{raw}`"))?;
            }
            "--max-steps" => {
                let raw = iter
                    .next()
                    .ok_or_else(|| "--max-steps requires a u64 value".to_owned())?;
                budget.max_steps = raw
                    .parse::<u64>()
                    .map_err(|_| format!("invalid --max-steps value `{raw}`"))?;
            }
            other => {
                return Err(format!("unknown argument `{other}` (use --help)"));
            }
        }
    }

    if want_browse && deps_root.is_some() {
        return Err("--browse and --deps are mutually exclusive".to_owned());
    }
    let has_browse_opts =
        offset.is_some() || page_size.is_some() || module_filter.is_some() || name_prefix.is_some();
    if has_browse_opts && !want_browse {
        return Err("--offset/--page-size/--module/--prefix require --browse".to_owned());
    }
    let has_deps_opts = max_nodes.is_some() || max_depth.is_some();
    if has_deps_opts && deps_root.is_none() {
        return Err("--max-nodes/--max-depth require --deps".to_owned());
    }

    let resolved_mode = mode.unwrap_or(InputMode::Flnpack);
    let output = if want_browse {
        if resolved_mode == InputMode::Olean {
            return Err("--browse is only supported for --flnpack capsules".to_owned());
        }
        OutputMode::Browse(BrowseQuery {
            offset: offset.unwrap_or(0),
            page_size: page_size.unwrap_or(50),
            module_filter,
            name_prefix,
            kind_filter: None,
        })
    } else if let Some(root) = deps_root {
        if resolved_mode == InputMode::Olean {
            return Err("--deps is only supported for --flnpack capsules".to_owned());
        }
        OutputMode::Deps {
            root,
            max_nodes: max_nodes.unwrap_or(DEFAULT_MAX_DEP_SLICE_NODES),
            max_depth: max_depth.unwrap_or(DEFAULT_MAX_DEP_SLICE_DEPTH),
        }
    } else {
        OutputMode::Verdict
    };

    Ok(Action::Run {
        mode: resolved_mode,
        output,
        budget,
    })
}

fn read_stdin_bounded(limit: u64) -> io::Result<(Vec<u8>, bool)> {
    let stdin = io::stdin();
    let mut handle = stdin.lock().take(limit.saturating_add(1));
    let mut buf = Vec::new();
    handle.read_to_end(&mut buf)?;
    let exceeded = (buf.len() as u64) > limit;
    Ok((buf, exceeded))
}

fn emit_json_line(line: &str, code: u8) -> ExitCode {
    let mut stdout = io::stdout().lock();
    if writeln!(stdout, "{line}").is_err() || stdout.flush().is_err() {
        return ExitCode::from(3);
    }
    ExitCode::from(code)
}

fn emit_verdict(verdict: &Verdict) -> ExitCode {
    emit_json_line(&verdict.to_json(), verdict.exit_code())
}

fn main() -> ExitCode {
    let action = match parse_args(std::env::args().skip(1)) {
        Ok(action) => action,
        Err(msg) => {
            let _ = writeln!(io::stderr(), "fln-wasm-judge: {msg}");
            return ExitCode::from(2);
        }
    };

    match action {
        Action::Help => {
            let _ = writeln!(
                io::stdout(),
                "Usage: fln-wasm-judge [--flnpack | --olean] [--browse [--offset N] [--page-size N] [--module M] [--prefix P] | --deps DECL [--max-nodes N] [--max-depth N]] [--max-declarations N] [--max-payload-bytes N] [--max-steps N] < input"
            );
            ExitCode::SUCCESS
        }
        Action::Version => {
            let _ = writeln!(
                io::stdout(),
                "{{\"schema\":\"{SCHEMA_WASM_JUDGE_VERDICT}\",\"pin_tag\":\"{PIN_TAG}\",\"pin_commit\":\"{PIN_COMMIT}\",\"epoch\":{}}}",
                PINNED_EPOCH.get()
            );
            ExitCode::SUCCESS
        }
        Action::Run {
            mode,
            output,
            budget,
        } => {
            let (bytes, exceeded) = match read_stdin_bounded(budget.max_payload_bytes) {
                Ok(pair) => pair,
                Err(err) => {
                    let verdict = Verdict::Inconclusive {
                        verified_so_far: 0,
                        reason: format!("stdin read failed: {err}"),
                    };
                    return emit_verdict(&verdict);
                }
            };
            if exceeded {
                let verdict = Verdict::Inconclusive {
                    verified_so_far: 0,
                    reason: format!("input exceeds byte budget {}", budget.max_payload_bytes),
                };
                return emit_verdict(&verdict);
            }

            match output {
                OutputMode::Verdict => {
                    let verdict = match mode {
                        InputMode::Flnpack => verify_flnpack_capsule(&bytes, budget),
                        InputMode::Olean => verify_olean_parts(&[&bytes], budget),
                    };
                    emit_verdict(&verdict)
                }
                OutputMode::Browse(query) => {
                    let report = inspect_flnpack_capsule(&bytes, budget);
                    match report.browser {
                        Some(browser) => {
                            let page = browser.browse_declarations(&query);
                            emit_json_line(&page.to_json(), report.verdict.exit_code())
                        }
                        None => emit_verdict(&report.verdict),
                    }
                }
                OutputMode::Deps {
                    root,
                    max_nodes,
                    max_depth,
                } => {
                    let report = inspect_flnpack_capsule(&bytes, budget);
                    match report.browser {
                        Some(browser) => {
                            match browser.dependency_closure(&root, max_nodes, max_depth) {
                                Ok(slice) => {
                                    emit_json_line(&slice.to_json(), report.verdict.exit_code())
                                }
                                Err(err @ BrowseError::BudgetExceeded { .. }) => {
                                    let _ = writeln!(io::stderr(), "fln-wasm-judge: {err}");
                                    ExitCode::from(3)
                                }
                                Err(err) => {
                                    let _ = writeln!(io::stderr(), "fln-wasm-judge: {err}");
                                    ExitCode::from(2)
                                }
                            }
                        }
                        None => emit_verdict(&report.verdict),
                    }
                }
            }
        }
    }
}
