//! Standalone WASM/WASI and native offline sealed-capsule Judge CLI (`fln-wasm-judge`).
//!
//! Reads a sealed `.flnpack` capsule (default / `--flnpack`) or standalone `.olean`
//! artifact (`--olean`) from `stdin` up to the configured byte budget, runs the
//! independent `fln-checker` seat via `fln-wasm`, prints the deterministic
//! `fln.wasm-judge-verdict/1` JSON report to `stdout`, and exits with the strict
//! FL-INV-07 exit code (`0` accepted, `1` rejected, `2` malformed/usage,
//! `3` inconclusive/I/O).
//!
//! Compiles cleanly for `wasm32-wasip1` and native targets with `#![forbid(unsafe_code)]`
//! and zero external dependencies.

#![forbid(unsafe_code)]

use std::io::{self, Read, Write};
use std::process::ExitCode;

use fln_wasm::{
    PIN_COMMIT, PIN_TAG, PINNED_EPOCH, SCHEMA_WASM_JUDGE_VERDICT, Verdict, VerificationBudget,
    verify_flnpack_capsule, verify_olean_parts,
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum InputMode {
    Flnpack,
    Olean,
}

enum Action {
    Help,
    Version,
    Verify {
        mode: InputMode,
        budget: VerificationBudget,
    },
}

fn parse_args<I>(args: I) -> Result<Action, String>
where
    I: IntoIterator<Item = String>,
{
    let mut mode: Option<InputMode> = None;
    let mut budget = VerificationBudget::default();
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
    Ok(Action::Verify {
        mode: mode.unwrap_or(InputMode::Flnpack),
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

fn emit_verdict(verdict: &Verdict) -> ExitCode {
    let mut stdout = io::stdout().lock();
    let line = verdict.to_json();
    if writeln!(stdout, "{line}").is_err() || stdout.flush().is_err() {
        return ExitCode::from(3);
    }
    ExitCode::from(verdict.exit_code())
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
                "Usage: fln-wasm-judge [--flnpack | --olean] [--max-declarations N] [--max-payload-bytes N] [--max-steps N] < input"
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
        Action::Verify { mode, budget } => {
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
            let verdict = if exceeded {
                Verdict::Inconclusive {
                    verified_so_far: 0,
                    reason: format!("input exceeds byte budget {}", budget.max_payload_bytes),
                }
            } else {
                match mode {
                    InputMode::Flnpack => verify_flnpack_capsule(&bytes, budget),
                    InputMode::Olean => verify_olean_parts(&[&bytes], budget),
                }
            };
            emit_verdict(&verdict)
        }
    }
}
