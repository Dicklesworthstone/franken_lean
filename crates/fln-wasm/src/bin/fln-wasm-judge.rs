//! Standalone WASM/WASI and native offline sealed-capsule Judge CLI (`fln-wasm-judge`).
//!
//! Reads a sealed `.flnpack` capsule (default / `--flnpack`), a standalone `.olean`
//! (`--olean`), or its concatenated public, server and private parts (`--olean-parts`)
//! from `stdin` up to the configured total byte budget, runs the
//! independent `fln-checker` seat via `fln-wasm`, prints the deterministic
//! `fln.wasm-judge-verdict/1` JSON report (or `fln.offline-capsule-judgment/1`
//! under `--qualify`, or `fln.wasm-judge-browse/1` under `--browse`, or
//! `fln.wasm-judge-deps/1` under `--deps <DECL>`) to `stdout`, and exits with
//! the strict FL-INV-07 exit code (`0` accepted, `1` rejected,
//! `2` malformed/unsupported/usage, `3` inconclusive/I/O).
//!
//! Compiles cleanly for `wasm32-wasip1` and native targets with `#![forbid(unsafe_code)]`
//! and zero filesystem, network, or external dependencies.

#![forbid(unsafe_code)]

use std::io::{self, Read, Write};
use std::process::ExitCode;

use fln_core::name::Name;
use fln_hash::domain::Digest;
use fln_wasm::{
    AxiomPolicy, BrowseError, BrowseQuery, CapsuleError, ConsensusVerdict, ConsumerBudget,
    ConsumerPolicy, DEFAULT_MAX_DEP_SLICE_DEPTH, DEFAULT_MAX_DEP_SLICE_NODES, DeclarationKind,
    OfflineJudgment, PIN_COMMIT, PIN_TAG, PINNED_EPOCH, SCHEMA_OFFLINE_CAPSULE_JUDGMENT,
    SCHEMA_WASM_JUDGE_VERDICT, StatementExpectation, Verdict, VerificationBudget,
    inspect_flnpack_capsule, judge_flnpack_capsule, judge_olean_parts, verify_flnpack_capsule,
    verify_flnpack_capsule_dual_seat, verify_olean_parts, verify_olean_parts_dual_seat,
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum InputMode {
    Flnpack,
    Olean,
    OleanParts { public: u64, server: u64 },
}

enum OutputMode {
    Verdict,
    DualSeat,
    Qualify(Box<ConsumerPolicy>),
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
    let mut name = Name::anonymous();
    for part in raw.split('.') {
        let is_canonical_num =
            part == "0" || (!part.starts_with('0') && part.bytes().all(|b| b.is_ascii_digit()));
        if is_canonical_num && let Ok(num) = part.parse::<u64>() {
            name = Name::num(name, num);
        } else {
            name = Name::str(name, part);
        }
    }
    Ok(name)
}

fn parse_hex_digest(raw: &str, flag: &str) -> Result<Digest, String> {
    let bytes = raw.as_bytes();
    if bytes.len() != 64 {
        return Err(format!(
            "invalid {flag} digest `{raw}` (expected 64 lowercase hex characters)"
        ));
    }
    let mut out = [0u8; 32];
    for (idx, chunk) in bytes.as_chunks::<2>().0.iter().enumerate() {
        let hi = hex_nibble(chunk[0]).ok_or_else(|| format!("invalid hex in {flag} `{raw}`"))?;
        let lo = hex_nibble(chunk[1]).ok_or_else(|| format!("invalid hex in {flag} `{raw}`"))?;
        out[idx] = (hi << 4) | lo;
    }
    Ok(Digest(out))
}

const fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

fn parse_statement_expectation(raw: &str) -> Result<StatementExpectation, String> {
    if let Some((name_part, digest_part)) = raw.split_once('=') {
        let name = parse_lean_name(name_part, "--require-statement")?;
        let digest = parse_hex_digest(digest_part, "--require-statement")?;
        Ok(StatementExpectation::named(name).with_statement_digest(digest))
    } else {
        let name = parse_lean_name(raw, "--require-statement")?;
        Ok(StatementExpectation::named(name))
    }
}

fn parse_declaration_kind(raw: &str) -> Result<DeclarationKind, String> {
    match raw {
        "axiom" => Ok(DeclarationKind::Axiom),
        "theorem" => Ok(DeclarationKind::Theorem),
        "opaque" => Ok(DeclarationKind::Opaque),
        "definition" => Ok(DeclarationKind::Definition),
        "inductive" => Ok(DeclarationKind::Inductive),
        "constructor" => Ok(DeclarationKind::Constructor),
        "recursor" => Ok(DeclarationKind::Recursor),
        "quotient" => Ok(DeclarationKind::Quotient),
        other => Err(format!(
            "invalid --kind value `{other}` (expected axiom|theorem|opaque|definition|inductive|constructor|recursor|quotient)"
        )),
    }
}

fn set_once<T>(slot: &mut Option<T>, value: T, flag: &str) -> Result<(), String> {
    if slot.is_some() {
        return Err(format!("{flag} may only be specified once"));
    }
    *slot = Some(value);
    Ok(())
}

fn parse_args<I>(args: I) -> Result<Action, String>
where
    I: IntoIterator<Item = String>,
{
    let mut mode: Option<InputMode> = None;
    let mut budget = VerificationBudget::default();
    let mut want_dual_seat = false;
    let mut max_declarations_override: Option<u32> = None;
    let mut max_payload_bytes_override: Option<u64> = None;
    let mut max_steps_override: Option<u64> = None;
    let mut max_memory_bytes: Option<u64> = None;
    let mut max_reductions: Option<u64> = None;
    let mut max_time_ms: Option<u64> = None;

    let mut want_qualify = false;
    let mut allowed_axioms: Vec<Name> = Vec::new();
    let mut standard_axioms = false;
    let mut allow_unsafe = false;
    let mut allow_partial = false;
    let mut no_verify_roots = false;
    let mut required_statements: Vec<StatementExpectation> = Vec::new();

    let mut want_browse = false;
    let mut deps_root: Option<Name> = None;
    let mut offset: Option<usize> = None;
    let mut page_size: Option<usize> = None;
    let mut module_filter: Option<Name> = None;
    let mut name_prefix: Option<String> = None;
    let mut kind_filter: Option<DeclarationKind> = None;
    let mut max_nodes: Option<usize> = None;
    let mut max_depth: Option<usize> = None;

    let mut iter = args.into_iter();
    while let Some(arg) = iter.next() {
        match arg.as_str() {
            "-h" | "--help" => return Ok(Action::Help),
            "-V" | "--version" => return Ok(Action::Version),
            "--flnpack" | "--olean" | "--olean-parts" => {
                let selected = match arg.as_str() {
                    "--flnpack" => InputMode::Flnpack,
                    "--olean" => InputMode::Olean,
                    _ => {
                        let mut length = |part| {
                            iter.next()
                                .and_then(|s| s.parse::<u64>().ok())
                                .ok_or_else(|| {
                                    format!("--olean-parts requires an unsigned {part} byte count")
                                })
                        };
                        InputMode::OleanParts {
                            public: length("public")?,
                            server: length("server")?,
                        }
                    }
                };
                if mode.is_some_and(|old| old != selected) {
                    return Err("select one verifier input mode".to_owned());
                }
                mode = Some(selected);
            }
            "--dual-seat" => {
                want_dual_seat = true;
            }
            "--qualify" => {
                want_qualify = true;
            }
            "--allow-axiom" => {
                let raw = iter
                    .next()
                    .ok_or_else(|| "--allow-axiom requires a declaration name".to_owned())?;
                allowed_axioms.push(parse_lean_name(&raw, "--allow-axiom")?);
            }
            "--standard-axioms" => {
                standard_axioms = true;
            }
            "--allow-unsafe" => {
                allow_unsafe = true;
            }
            "--allow-partial" => {
                allow_partial = true;
            }
            "--no-verify-roots" => {
                no_verify_roots = true;
            }
            "--require-statement" => {
                let raw = iter
                    .next()
                    .ok_or_else(|| "--require-statement requires NAME or NAME=DIGEST".to_owned())?;
                required_statements.push(parse_statement_expectation(&raw)?);
            }
            "--max-memory-bytes" => {
                let raw = iter
                    .next()
                    .ok_or_else(|| "--max-memory-bytes requires a u64 value".to_owned())?;
                let parsed = raw
                    .parse::<u64>()
                    .map_err(|_| format!("invalid --max-memory-bytes value `{raw}`"))?;
                set_once(&mut max_memory_bytes, parsed, "--max-memory-bytes")?;
            }
            "--max-reductions" => {
                let raw = iter
                    .next()
                    .ok_or_else(|| "--max-reductions requires a u64 value".to_owned())?;
                let parsed = raw
                    .parse::<u64>()
                    .map_err(|_| format!("invalid --max-reductions value `{raw}`"))?;
                set_once(&mut max_reductions, parsed, "--max-reductions")?;
            }
            "--max-time-ms" => {
                let raw = iter
                    .next()
                    .ok_or_else(|| "--max-time-ms requires a u64 value".to_owned())?;
                let parsed = raw
                    .parse::<u64>()
                    .map_err(|_| format!("invalid --max-time-ms value `{raw}`"))?;
                set_once(&mut max_time_ms, parsed, "--max-time-ms")?;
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
                let parsed = raw
                    .parse::<usize>()
                    .map_err(|_| format!("invalid --offset value `{raw}`"))?;
                set_once(&mut offset, parsed, "--offset")?;
            }
            "--page-size" => {
                let raw = iter
                    .next()
                    .ok_or_else(|| "--page-size requires a usize value".to_owned())?;
                let parsed = raw
                    .parse::<usize>()
                    .map_err(|_| format!("invalid --page-size value `{raw}`"))?;
                set_once(&mut page_size, parsed, "--page-size")?;
            }
            "--module" => {
                let raw = iter
                    .next()
                    .ok_or_else(|| "--module requires a module name".to_owned())?;
                set_once(
                    &mut module_filter,
                    parse_lean_name(&raw, "--module")?,
                    "--module",
                )?;
            }
            "--prefix" => {
                let raw = iter
                    .next()
                    .ok_or_else(|| "--prefix requires a string value".to_owned())?;
                set_once(&mut name_prefix, raw, "--prefix")?;
            }
            "--kind" => {
                let raw = iter
                    .next()
                    .ok_or_else(|| "--kind requires a declaration kind".to_owned())?;
                set_once(&mut kind_filter, parse_declaration_kind(&raw)?, "--kind")?;
            }
            "--max-nodes" => {
                let raw = iter
                    .next()
                    .ok_or_else(|| "--max-nodes requires a usize value".to_owned())?;
                let parsed = raw
                    .parse::<usize>()
                    .map_err(|_| format!("invalid --max-nodes value `{raw}`"))?;
                set_once(&mut max_nodes, parsed, "--max-nodes")?;
            }
            "--max-depth" => {
                let raw = iter
                    .next()
                    .ok_or_else(|| "--max-depth requires a usize value".to_owned())?;
                let parsed = raw
                    .parse::<usize>()
                    .map_err(|_| format!("invalid --max-depth value `{raw}`"))?;
                set_once(&mut max_depth, parsed, "--max-depth")?;
            }
            "--max-declarations" => {
                let raw = iter
                    .next()
                    .ok_or_else(|| "--max-declarations requires a u32 value".to_owned())?;
                let parsed = raw
                    .parse::<u32>()
                    .map_err(|_| format!("invalid --max-declarations value `{raw}`"))?;
                budget.max_declarations = parsed;
                max_declarations_override = Some(parsed);
            }
            "--max-payload-bytes" => {
                let raw = iter
                    .next()
                    .ok_or_else(|| "--max-payload-bytes requires a u64 value".to_owned())?;
                let parsed = raw
                    .parse::<u64>()
                    .map_err(|_| format!("invalid --max-payload-bytes value `{raw}`"))?;
                budget.max_payload_bytes = parsed;
                max_payload_bytes_override = Some(parsed);
            }
            "--max-steps" => {
                let raw = iter
                    .next()
                    .ok_or_else(|| "--max-steps requires a u64 value".to_owned())?;
                let parsed = raw
                    .parse::<u64>()
                    .map_err(|_| format!("invalid --max-steps value `{raw}`"))?;
                budget.max_steps = parsed;
                max_steps_override = Some(parsed);
            }
            other => {
                return Err(format!("unknown argument `{other}` (use --help)"));
            }
        }
    }

    let mode_count = usize::from(want_qualify)
        + usize::from(want_dual_seat)
        + usize::from(want_browse)
        + usize::from(deps_root.is_some());
    if mode_count > 1 {
        return Err(
            "--qualify, --dual-seat, --browse, and --deps are mutually exclusive".to_owned(),
        );
    }
    let has_qualify_opts = !allowed_axioms.is_empty()
        || standard_axioms
        || allow_unsafe
        || allow_partial
        || no_verify_roots
        || !required_statements.is_empty()
        || max_memory_bytes.is_some()
        || max_reductions.is_some()
        || max_time_ms.is_some();
    if has_qualify_opts && !want_qualify {
        return Err(
            "--allow-axiom/--standard-axioms/--allow-unsafe/--allow-partial/--no-verify-roots/--require-statement/--max-memory-bytes/--max-reductions/--max-time-ms require --qualify"
                .to_owned(),
        );
    }
    let has_browse_opts = offset.is_some()
        || page_size.is_some()
        || module_filter.is_some()
        || name_prefix.is_some()
        || kind_filter.is_some();
    if has_browse_opts && !want_browse {
        return Err("--offset/--page-size/--module/--prefix/--kind require --browse".to_owned());
    }
    let has_deps_opts = max_nodes.is_some() || max_depth.is_some();
    if has_deps_opts && deps_root.is_none() {
        return Err("--max-nodes/--max-depth require --deps".to_owned());
    }

    let resolved_mode = mode.unwrap_or(InputMode::Flnpack);
    let output = if want_qualify {
        let mut axioms = if standard_axioms {
            AxiomPolicy::standard_lean()
        } else {
            AxiomPolicy::pure()
        };
        for ax in allowed_axioms {
            axioms = axioms.allow_axiom(ax);
        }
        axioms = axioms
            .with_allow_unsafe(allow_unsafe)
            .with_allow_partial(allow_partial);
        let mut cbudget = ConsumerBudget::default();
        if let Some(d) = max_declarations_override {
            cbudget.max_declarations = d;
        }
        if let Some(b) = max_payload_bytes_override {
            cbudget.max_payload_bytes = b;
        }
        if let Some(s) = max_steps_override {
            cbudget.max_steps = s;
        }
        if let Some(m) = max_memory_bytes {
            cbudget.max_memory_bytes = m;
        }
        if let Some(r) = max_reductions {
            cbudget.max_reductions = r;
        }
        cbudget.max_time_ms = max_time_ms;
        OutputMode::Qualify(Box::new(ConsumerPolicy {
            axioms,
            budget: cbudget,
            require_verified_roots: !no_verify_roots,
            required_statements,
        }))
    } else if want_browse {
        if resolved_mode != InputMode::Flnpack {
            return Err("--browse is only supported for --flnpack capsules".to_owned());
        }
        OutputMode::Browse(BrowseQuery {
            offset: offset.unwrap_or(0),
            page_size: page_size.unwrap_or(50),
            module_filter,
            name_prefix,
            kind_filter,
        })
    } else if let Some(root) = deps_root {
        if resolved_mode != InputMode::Flnpack {
            return Err("--deps is only supported for --flnpack capsules".to_owned());
        }
        OutputMode::Deps {
            root,
            max_nodes: max_nodes.unwrap_or(DEFAULT_MAX_DEP_SLICE_NODES),
            max_depth: max_depth.unwrap_or(DEFAULT_MAX_DEP_SLICE_DEPTH),
        }
    } else if want_dual_seat {
        OutputMode::DualSeat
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

fn emit_consensus_verdict(verdict: &ConsensusVerdict) -> ExitCode {
    let code = match verdict {
        ConsensusVerdict::Accepted { .. } => 0,
        ConsensusVerdict::Rejected { .. } | ConsensusVerdict::DisagreementHalt { .. } => 1,
        ConsensusVerdict::Malformed { .. } | ConsensusVerdict::SeatMissing { .. } => 2,
        ConsensusVerdict::Inconclusive { .. } => 3,
    };
    emit_json_line(&verdict.to_json(), code)
}

fn emit_judgment(judgment: &OfflineJudgment) -> ExitCode {
    emit_json_line(&judgment.to_json(), judgment.exit_code())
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
                "Usage: fln-wasm-judge [--flnpack | --olean | --olean-parts PUBLIC_BYTES SERVER_BYTES] [--qualify [--allow-axiom NAME]... [--standard-axioms] [--allow-unsafe] [--allow-partial] [--no-verify-roots] [--require-statement NAME[=DIGEST]]... [--max-memory-bytes N] [--max-reductions N] [--max-time-ms N] | --dual-seat | --browse [--offset N] [--page-size N] [--module M] [--prefix P] [--kind K] | --deps DECL [--max-nodes N] [--max-depth N]] [--max-declarations N] [--max-payload-bytes N] [--max-steps N] < input"
            );
            ExitCode::SUCCESS
        }
        Action::Version => {
            let _ = writeln!(
                io::stdout(),
                "{{\"schema\":\"{SCHEMA_WASM_JUDGE_VERDICT}\",\"qualify_schema\":\"{SCHEMA_OFFLINE_CAPSULE_JUDGMENT}\",\"pin_tag\":\"{PIN_TAG}\",\"pin_commit\":\"{PIN_COMMIT}\",\"epoch\":{}}}",
                PINNED_EPOCH.get()
            );
            ExitCode::SUCCESS
        }
        Action::Run {
            mode,
            output,
            budget,
        } => match output {
            OutputMode::Qualify(policy) => {
                let read_cap = policy
                    .budget
                    .max_payload_bytes
                    .min(policy.budget.max_memory_bytes);
                let (bytes, _exceeded) = match read_stdin_bounded(read_cap) {
                    Ok(pair) => pair,
                    Err(_) => {
                        let mut zero_policy = (*policy).clone();
                        zero_policy.budget.max_memory_bytes = 0;
                        let judgment = judge_flnpack_capsule(&[], &zero_policy);
                        return emit_judgment(&judgment);
                    }
                };
                let judgment = match mode {
                    InputMode::Flnpack => judge_flnpack_capsule(&bytes, &policy),
                    InputMode::Olean => judge_olean_parts(&[&bytes], &policy),
                    InputMode::OleanParts { public, server } => {
                        if (bytes.len() as u64) > read_cap {
                            judge_olean_parts(&[&bytes], &policy)
                        } else {
                            let parts = || {
                                let (p, rest) =
                                    bytes.split_at_checked(usize::try_from(public).ok()?)?;
                                let (s, private) =
                                    rest.split_at_checked(usize::try_from(server).ok()?)?;
                                (!private.is_empty()).then_some([p, s, private])
                            };
                            match parts() {
                                Some(parts) => judge_olean_parts(&parts, &policy),
                                None => judge_olean_parts(&[], &policy),
                            }
                        }
                    }
                };
                emit_judgment(&judgment)
            }
            other_output => {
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

                match other_output {
                    OutputMode::DualSeat => {
                        let consensus = match mode {
                            InputMode::Flnpack => verify_flnpack_capsule_dual_seat(&bytes, budget),
                            InputMode::Olean => verify_olean_parts_dual_seat(&[&bytes], budget),
                            InputMode::OleanParts { public, server } => {
                                let parts = || {
                                    let (p, rest) =
                                        bytes.split_at_checked(usize::try_from(public).ok()?)?;
                                    let (s, private) =
                                        rest.split_at_checked(usize::try_from(server).ok()?)?;
                                    (!private.is_empty()).then_some([p, s, private])
                                };
                                match parts() {
                                    Some(parts) => verify_olean_parts_dual_seat(&parts, budget),
                                    None => {
                                        let v = Verdict::Malformed(CapsuleError::Truncated);
                                        fln_wasm::reconcile_two_seat_verdicts(Some(&v), Some(&v))
                                    }
                                }
                            }
                        };
                        emit_consensus_verdict(&consensus)
                    }
                    OutputMode::Verdict => {
                        let verdict = match mode {
                            InputMode::Flnpack => verify_flnpack_capsule(&bytes, budget),
                            InputMode::Olean => verify_olean_parts(&[&bytes], budget),
                            InputMode::OleanParts { public, server } => {
                                let parts = || {
                                    let (p, rest) =
                                        bytes.split_at_checked(usize::try_from(public).ok()?)?;
                                    let (s, private) =
                                        rest.split_at_checked(usize::try_from(server).ok()?)?;
                                    (!private.is_empty()).then_some([p, s, private])
                                };
                                match parts() {
                                    Some(parts) => verify_olean_parts(&parts, budget),
                                    None => Verdict::Malformed(CapsuleError::Truncated),
                                }
                            }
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
                    OutputMode::Qualify(_) => unreachable!(),
                }
            }
        },
    }
}
