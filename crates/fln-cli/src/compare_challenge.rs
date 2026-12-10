//! Challenge comparator: judge a compiled solution module against the
//! statement declared in a challenge module, through both checker seats.
//!
//! The transitive closures of both modules are captured under one byte
//! budget and admitted by the same council as `check-module`. The verdict
//! then compares the two target declarations inside the verified
//! environment (level parameters and type, binder names included — the
//! exact contract a proof-submission pipeline relies on) and collects the
//! solution's axiom closure against an allowlist (the standard three by
//! default). `authority` is true only for a `verified` outcome: council
//! completion, statement equality, and an empty forbidden set together.

use fln::{
    Budget, Engine, Environment, KVMap, Name, OleanCheckLimits, Outcome,
};
use fln_cli::MultiplexerOutput;
use fln_server::json_string as quote;
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::num::NonZeroUsize;
use std::path::PathBuf;

use crate::module_check::{Failure, Module, STACK_BYTES};

const DEFAULT_BYTES: usize = 256 * 1024 * 1024;
const MAX_ROOTS: usize = 64;
const DEFAULT_AXIOMS: &[&str] = &["propext", "Quot.sound", "Classical.choice"];
/// Generous but bounded walk budgets for the axiom closure; truncation is
/// reported as inconclusive, never silently dropped.
const AXIOM_MAX_CONSTANTS: usize = 10_000_000;
const AXIOM_MAX_TERM_VISITS: usize = 100_000_000;

pub(super) const HELP: &str = "Usage: fln compare-challenge [--json] [--jobs N] [--max-bytes BYTES] --challenge-module MODULE --solution-module MODULE --theorem NAME [--solution-theorem NAME] [--allow-axiom NAME]... ROOT...\n\nRe-check the union closure of a challenge module and a solution module through K1 and the independent checker, then judge the solution declaration against the challenge declaration: level parameters and type must be structurally equal, and the solution's transitive axiom closure must stay within the allowlist (propext, Quot.sound, Classical.choice, plus any --allow-axiom names). Roots are explicit .olean search directories, as in check-module. Exit: 0 verified; 1 failed (statement mismatch, forbidden axioms, or check failure); 2 usage; 3 inconclusive/resource; 4 internal fault.\n";

struct Config {
    challenge_module: Name,
    solution_module: Name,
    theorem: Name,
    solution_theorem: Name,
    allowed_axioms: BTreeSet<String>,
    roots: Vec<PathBuf>,
    max_bytes: usize,
    jobs: NonZeroUsize,
    json: bool,
}

type Result<T> = std::result::Result<T, Failure>;

fn decimal(value: &OsString, flag: &str) -> Result<usize> {
    let value = value
        .to_str()
        .filter(|s| !s.is_empty() && s.bytes().all(|c| c.is_ascii_digit()))
        .ok_or_else(|| Failure::usage(format!("{flag} requires a decimal nonnegative integer")))?;
    value
        .parse()
        .map_err(|_| Failure::usage(format!("{flag} exceeds this platform's integer range")))
}

fn flag_value(
    args: &mut std::vec::IntoIter<OsString>,
    text: &str,
    flag: &str,
) -> Result<OsString> {
    match text.strip_prefix(&format!("{flag}=")) {
        Some(s) => Ok(OsString::from(s)),
        None => args
            .next()
            .ok_or_else(|| Failure::usage(format!("{flag} requires a value"))),
    }
}

fn parse_name(text: &str, flag: &str) -> Result<Name> {
    if text.is_empty() || text.len() > 16 * 1024 || text.split('.').any(|p| p.is_empty()) {
        return Err(Failure::usage(format!(
            "{flag} must be a nonempty dotted name within 16 KiB"
        )));
    }
    Ok(Name::from_components(text.split('.')))
}

fn parse(arguments: Vec<OsString>) -> Result<Config> {
    let mut json = false;
    let mut max_bytes: Option<usize> = None;
    let mut jobs: Option<NonZeroUsize> = None;
    let mut challenge_module: Option<Name> = None;
    let mut solution_module: Option<Name> = None;
    let mut theorem: Option<Name> = None;
    let mut solution_theorem: Option<Name> = None;
    let mut allowed: BTreeSet<String> = DEFAULT_AXIOMS.iter().map(|s| (*s).to_owned()).collect();
    let mut positional: Vec<OsString> = Vec::new();
    let mut options = true;
    let mut args = arguments.into_iter();
    while let Some(argument) = args.next() {
        let text = argument.to_str().unwrap_or("");
        if options && argument == "--" {
            options = false;
            continue;
        }
        if options && argument == "--json" {
            if json {
                return Err(Failure::usage("--json may be supplied only once"));
            }
            json = true;
            continue;
        }
        if options && (text == "--max-bytes" || text.starts_with("--max-bytes=")) {
            if max_bytes.is_some() {
                return Err(Failure::usage("--max-bytes may be supplied only once"));
            }
            let value = flag_value(&mut args, text, "--max-bytes")?;
            max_bytes = Some(decimal(&value, "--max-bytes")?);
            continue;
        }
        if options && (text == "--jobs" || text.starts_with("--jobs=")) {
            if jobs.is_some() {
                return Err(Failure::usage("--jobs may be supplied only once"));
            }
            let value = flag_value(&mut args, text, "--jobs")?;
            let n = decimal(&value, "--jobs")?;
            if !(1..=64).contains(&n) {
                return Err(Failure::usage("--jobs must be in 1..64"));
            }
            jobs = NonZeroUsize::new(n);
            continue;
        }
        if options && (text == "--challenge-module" || text.starts_with("--challenge-module=")) {
            if challenge_module.is_some() {
                return Err(Failure::usage("--challenge-module may be supplied only once"));
            }
            let value = flag_value(&mut args, text, "--challenge-module")?;
            let text = value.to_str().ok_or_else(|| {
                Failure::usage("--challenge-module must be nonempty UTF-8")
            })?;
            challenge_module = Some(parse_name(text, "--challenge-module")?);
            continue;
        }
        if options && (text == "--solution-module" || text.starts_with("--solution-module=")) {
            if solution_module.is_some() {
                return Err(Failure::usage("--solution-module may be supplied only once"));
            }
            let value = flag_value(&mut args, text, "--solution-module")?;
            let text = value.to_str().ok_or_else(|| {
                Failure::usage("--solution-module must be nonempty UTF-8")
            })?;
            solution_module = Some(parse_name(text, "--solution-module")?);
            continue;
        }
        if options && (text == "--theorem" || text.starts_with("--theorem=")) {
            if theorem.is_some() {
                return Err(Failure::usage("--theorem may be supplied only once"));
            }
            let value = flag_value(&mut args, text, "--theorem")?;
            let text = value
                .to_str()
                .ok_or_else(|| Failure::usage("--theorem must be nonempty UTF-8"))?;
            theorem = Some(parse_name(text, "--theorem")?);
            continue;
        }
        if options && (text == "--solution-theorem" || text.starts_with("--solution-theorem=")) {
            if solution_theorem.is_some() {
                return Err(Failure::usage("--solution-theorem may be supplied only once"));
            }
            let value = flag_value(&mut args, text, "--solution-theorem")?;
            let text = value
                .to_str()
                .ok_or_else(|| Failure::usage("--solution-theorem must be nonempty UTF-8"))?;
            solution_theorem = Some(parse_name(text, "--solution-theorem")?);
            continue;
        }
        if options && (text == "--allow-axiom" || text.starts_with("--allow-axiom=")) {
            let value = flag_value(&mut args, text, "--allow-axiom")?;
            let text = value
                .to_str()
                .ok_or_else(|| Failure::usage("--allow-axiom must be nonempty UTF-8"))?;
            // Validate the shape; store the exact declared spelling.
            let _ = parse_name(text, "--allow-axiom")?;
            allowed.insert(text.to_owned());
            continue;
        }
        if options && argument.as_encoded_bytes().first() == Some(&b'-') {
            return Err(Failure::usage(format!(
                "unknown option {}",
                argument.to_string_lossy()
            )));
        }
        if positional.len() >= MAX_ROOTS {
            return Err(Failure::usage("at most 64 search roots are permitted"));
        }
        positional.push(argument);
    }
    let challenge_module = challenge_module
        .ok_or_else(|| Failure::usage("--challenge-module is required"))?;
    let solution_module =
        solution_module.ok_or_else(|| Failure::usage("--solution-module is required"))?;
    let theorem = theorem.ok_or_else(|| Failure::usage("--theorem is required"))?;
    if positional.is_empty() {
        return Err(Failure::usage("at least one search root is required"));
    }
    Ok(Config {
        challenge_module,
        solution_module,
        theorem,
        solution_theorem: solution_theorem
            .unwrap_or_else(|| Name::from_components(["solution"])),
        allowed_axioms: allowed,
        roots: positional.into_iter().map(PathBuf::from).collect(),
        max_bytes: max_bytes.unwrap_or(DEFAULT_BYTES),
        jobs: jobs.unwrap_or(NonZeroUsize::MIN),
        json,
    })
}

fn json_array(items: &[String]) -> String {
    let parts: Vec<String> = items.iter().map(|s| quote(s)).collect();
    format!("[{}]", parts.join(","))
}

struct Verdict {
    outcome: &'static str,
    authority: bool,
    statement_match: bool,
    used_axioms: Vec<String>,
    forbidden: Vec<String>,
}

fn check(config: Config) -> Result<MultiplexerOutput> {
    let search = crate::module_check::roots(&config.roots)?;
    let json = config.json;
    let (modules, bytes) = crate::module_check::capture_modules(
        &[config.challenge_module.clone(), config.solution_module.clone()],
        &search,
        config.max_bytes,
    )?;
    let inputs: Vec<_> = modules.iter().map(Module::input).collect();
    let checked = Engine::from_environment(Environment::new())
        .check_olean_modules_scheduled(
            &inputs,
            &KVMap::new(),
            OleanCheckLimits::new(config.max_bytes, Budget::for_stack_bytes(STACK_BYTES)),
            fln::OleanFrontierJobs {
                threads: config.jobs,
                worker_stack_bytes: STACK_BYTES,
            },
            None,
        )
        .map_err(crate::module_check::checking_failure)?;
    let checked = match checked {
        Outcome::Complete(checked) => checked,
        Outcome::Inconclusive(reason) => {
            return Err(Failure::new(3, "inconclusive", format!("{reason:?}")));
        }
        Outcome::InternalFault(fault) => {
            return Err(Failure::new(4, "internal-fault", format!("{fault:?}")));
        }
    };

    let environment = checked.engine.environment();
    let mut index: BTreeMap<Name, &fln::ConstantInfo> = BTreeMap::new();
    for (name, info) in environment.constants() {
        if index.insert(name.clone(), info).is_some() {
            return Err(Failure::new(
                4,
                "internal-fault",
                format!(
                    "duplicate constant {} in the verified environment",
                    name.to_display_string()
                ),
            ));
        }
    }
    let challenge = index.get(&config.theorem).ok_or_else(|| {
        Failure::input(format!(
            "challenge theorem {} is absent from the verified closure",
            config.theorem.to_display_string()
        ))
    })?;
    let solution = index.get(&config.solution_theorem).ok_or_else(|| {
        Failure::input(format!(
            "solution theorem {} is absent from the verified closure",
            config.solution_theorem.to_display_string()
        ))
    })?;

    let statement_match = {
        let a = challenge.constant_val();
        let b = solution.constant_val();
        a.level_params == b.level_params && a.type_ == b.type_
    };

    let closure = fln::axioms::collect(
        &config.solution_theorem,
        |name| index.get(name).copied(),
        AXIOM_MAX_CONSTANTS,
        AXIOM_MAX_TERM_VISITS,
    );
    if closure.truncated || !closure.unresolved.is_empty() {
        return Err(Failure::new(
            3,
            "inconclusive",
            format!(
                "axiom closure of {} is incomplete ({} unresolved, truncated={})",
                config.solution_theorem.to_display_string(),
                closure.unresolved.len(),
                closure.truncated
            ),
        ));
    }
    let mut used: Vec<String> = closure
        .axioms
        .iter()
        .map(fln::Name::to_display_string)
        .collect();
    used.sort();
    used.dedup();
    let forbidden: Vec<String> = used
        .iter()
        .filter(|name| !config.allowed_axioms.contains(*name))
        .cloned()
        .collect();

    let verdict = if !statement_match {
        Verdict {
            outcome: "statement-mismatch",
            authority: false,
            statement_match: false,
            used_axioms: used,
            forbidden,
        }
    } else if !forbidden.is_empty() {
        Verdict {
            outcome: "forbidden-axioms",
            authority: false,
            statement_match: true,
            used_axioms: used,
            forbidden,
        }
    } else {
        Verdict {
            outcome: "verified",
            authority: true,
            statement_match: true,
            used_axioms: used,
            forbidden,
        }
    };

    let declarations: usize = checked.modules.iter().map(|m| m.declarations.len()).sum();
    let solution_declarations = checked
        .modules
        .iter()
        .find(|m| m.name == config.solution_module)
        .map(|m| m.declarations.len())
        .unwrap_or(0);

    let stdout = if json {
        format!(
            "{{\"schema\":\"fln.compare-challenge/1\",\"outcome\":{},\"authority\":{},\"checkers\":[\"k1\",\"independent\"],\"challengeModule\":{},\"solutionModule\":{},\"targets\":[{{\"name\":{},\"solutionName\":{},\"statementMatch\":{}}}],\"usedAxioms\":{},\"forbiddenAxiomsFound\":{},\"solutionDeclarations\":{solution_declarations},\"moduleCount\":{},\"declarations\":{declarations},\"artifactBytes\":{bytes},\"baseLogicalRoot\":{},\"resultLogicalRoot\":{},\"executed\":false,\"extensionsInterpreted\":false}}\n",
            quote(verdict.outcome),
            verdict.authority,
            quote(&config.challenge_module.to_display_string()),
            quote(&config.solution_module.to_display_string()),
            quote(&config.theorem.to_display_string()),
            quote(&config.solution_theorem.to_display_string()),
            verdict.statement_match,
            json_array(&verdict.used_axioms),
            json_array(&verdict.forbidden),
            modules.len(),
            quote(&checked.base_logical_root.0.to_hex()),
            quote(&checked.result_logical_root.0.to_hex()),
        )
    } else {
        let mut out = format!(
            "compare-challenge: {} (authority={})\n",
            verdict.outcome, verdict.authority
        );
        out.push_str(&format!(
            "challenge {}.{} := solution {}.{} (statement {}, {} modules, {declarations} declarations)\n",
            config.challenge_module.to_display_string(),
            config.theorem.to_display_string(),
            config.solution_module.to_display_string(),
            config.solution_theorem.to_display_string(),
            if verdict.statement_match { "match" } else { "MISMATCH" },
            modules.len()
        ));
        out.push_str(&format!(
            "used axioms: {}\n",
            if verdict.used_axioms.is_empty() {
                "(none)".to_owned()
            } else {
                verdict.used_axioms.join(", ")
            }
        ));
        if !verdict.forbidden.is_empty() {
            out.push_str(&format!(
                "forbidden axioms: {}\n",
                verdict.forbidden.join(", ")
            ));
        }
        out
    };

    Ok(MultiplexerOutput {
        stdout,
        stderr: String::new(),
        exit_code: if verdict.authority { 0 } else { 1 },
    })
}

pub(super) fn run(arguments: Vec<OsString>) -> MultiplexerOutput {
    if arguments
        .iter()
        .take_while(|arg| *arg != "--")
        .any(|arg| arg == "--help" || arg == "-h")
    {
        return MultiplexerOutput {
            stdout: HELP.to_owned(),
            stderr: String::new(),
            exit_code: 0,
        };
    }
    let json = arguments
        .iter()
        .take_while(|arg| *arg != "--")
        .any(|arg| arg == "--json");
    let config = match parse(arguments) {
        Ok(c) => c,
        Err(e) => return Failure::render(e, json),
    };
    let worker = std::thread::Builder::new()
        .name("fln-compare-challenge".to_owned())
        .stack_size(STACK_BYTES)
        .spawn(move || check(config));
    match worker {
        Ok(worker) => match worker.join() {
            Ok(Ok(output)) => output,
            Ok(Err(error)) => Failure::render(error, json),
            Err(_) => Failure::render(
                Failure::new(
                    4,
                    "internal-fault",
                    "compare-challenge worker panicked; no result is authoritative",
                ),
                json,
            ),
        },
        Err(error) => Failure::render(
            Failure::new(
                3,
                "resource",
                format!("could not start bounded checking worker: {error}"),
            ),
            json,
        ),
    }
}
