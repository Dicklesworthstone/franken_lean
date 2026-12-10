//! Real `fln search` CLI backed by `fln_hound` (Bloodhound hybrid lexical +
//! Loogle-style type-shape library search, plan §16.1) over kernel-checked
//! `.lean` source files and decoded `.olean` artifacts.

use crate::{
    MultiplexerOutput, OLEAN_INSPECT_DEFAULT_MAX_BYTES, SOURCE_RUN_KERNEL_STACK_BYTES, UsageError,
    read_bounded,
};
use fln::{Engine, EngineExecutionLimits, Environment, KVMap, OleanDecodeLimits, Outcome};
use fln_core::name::Name;
use fln_hash::domain::{Domain, DomainHasher};
use fln_hound::{
    BloodhoundIndex, CandidateGrade, HoundError, HoundLimits, IndexedDeclaration, SearchQuery,
    SearchQueryKind, search_with_pipeline,
};
use fln_server::json_string;
use std::collections::BTreeMap;
use std::ffi::OsString;
use std::path::PathBuf;

const SEARCH_SCHEMA: &str = "fln.search/1";
const DEFAULT_MAX_BYTES: usize = 64 * 1024 * 1024;
const DEFAULT_LIMIT: u32 = 20;

pub(crate) const SEARCH_USAGE: &str = concat!(
    "Usage:\n",
    "  fln search [--text | --pattern] [--limit N] [--max-bytes BYTES] [--json] QUERY FILE...\n",
    "\n",
    "Indexes declarations from kernel-checked Lean `.lean` files and/or decoded `.olean`\n",
    "artifacts into Bloodhound (`fln-hound`, plan §16.1) and returns ranked matches.\n",
    "Use `--pattern` for Loogle-style type-shape queries (e.g. `Nat -> Nat`).\n",
);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SearchMode {
    Text,
    Pattern,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct SearchCommand {
    pub(crate) help: bool,
    pub(crate) mode: SearchMode,
    pub(crate) limit: u32,
    pub(crate) max_bytes: usize,
    pub(crate) json: bool,
    pub(crate) query: String,
    pub(crate) files: Vec<PathBuf>,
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

pub(crate) fn parse(arguments: Vec<OsString>) -> Result<SearchCommand, UsageError> {
    let mut iter = arguments.into_iter();
    let mut text_flag = false;
    let mut pattern_flag = false;
    let mut limit = DEFAULT_LIMIT;
    let mut max_bytes = DEFAULT_MAX_BYTES;
    let mut json = false;
    let mut positional: Vec<OsString> = Vec::new();
    let mut options = true;

    while let Some(arg) = iter.next() {
        if options && arg == "--" {
            options = false;
            continue;
        }
        if options && (arg == "--help" || arg == "-h") {
            return Ok(SearchCommand {
                help: true,
                mode: SearchMode::Text,
                limit,
                max_bytes,
                json,
                query: String::new(),
                files: Vec::new(),
            });
        }
        if options && arg == "--json" {
            json = true;
            continue;
        }
        if options && arg == "--text" {
            text_flag = true;
            continue;
        }
        if options && arg == "--pattern" {
            pattern_flag = true;
            continue;
        }
        if options {
            if let Some(v) = take_opt("--limit", &arg, &mut iter)? {
                let text = v
                    .to_str()
                    .ok_or_else(|| UsageError("--limit must be valid UTF-8".to_owned()))?;
                let parsed = text
                    .parse::<u32>()
                    .map_err(|_| UsageError(format!("invalid --limit `{text}`")))?;
                if parsed == 0 || parsed > 1000 {
                    return Err(UsageError("--limit must be between 1 and 1000".to_owned()));
                }
                limit = parsed;
                continue;
            }
            if let Some(v) = take_opt("--max-bytes", &arg, &mut iter)? {
                let text = v
                    .to_str()
                    .ok_or_else(|| UsageError("--max-bytes must be valid UTF-8".to_owned()))?;
                let parsed = text
                    .parse::<usize>()
                    .map_err(|_| UsageError(format!("invalid --max-bytes `{text}`")))?;
                if parsed == 0 {
                    return Err(UsageError("--max-bytes must be positive".to_owned()));
                }
                max_bytes = parsed.min(OLEAN_INSPECT_DEFAULT_MAX_BYTES);
                continue;
            }
            if arg.as_encoded_bytes().first() == Some(&b'-') {
                return Err(UsageError(format!(
                    "unknown option `{}` for `fln search`",
                    arg.to_string_lossy()
                )));
            }
        }
        positional.push(arg);
    }

    if text_flag && pattern_flag {
        return Err(UsageError(
            "fln search: --text and --pattern are mutually exclusive".to_owned(),
        ));
    }
    let mode = if pattern_flag {
        SearchMode::Pattern
    } else {
        SearchMode::Text
    };

    if positional.len() < 2 {
        return Err(UsageError(
            "fln search requires a QUERY followed by at least one `.lean` or `.olean` FILE"
                .to_owned(),
        ));
    }
    let query_os = positional.remove(0);
    let query = query_os
        .into_string()
        .map_err(|_| UsageError("search QUERY must be valid UTF-8".to_owned()))?;
    if query.trim().is_empty() {
        return Err(UsageError("search QUERY must not be empty".to_owned()));
    }
    let files = positional.into_iter().map(PathBuf::from).collect();

    Ok(SearchCommand {
        help: false,
        mode,
        limit,
        max_bytes,
        json,
        query,
        files,
    })
}

fn search_error(class: &str, detail: &str, code: u8, json: bool) -> MultiplexerOutput {
    if json {
        let out = format!(
            "{{\"schema\":{},\"outcome\":\"failed\",\"class\":{},\"detail\":{}}}\n",
            json_string(SEARCH_SCHEMA),
            json_string(class),
            json_string(detail),
        );
        MultiplexerOutput {
            stdout: out,
            stderr: String::new(),
            exit_code: code,
        }
    } else {
        MultiplexerOutput::failure(format!("fln search: {class}: {detail}\n"), code)
    }
}

fn hound_err_to_output(err: HoundError, json: bool) -> MultiplexerOutput {
    let (class, code) = match err {
        HoundError::Inconclusive(_) => ("inconclusive", 3),
        HoundError::InvalidPattern(_) => ("invalid-pattern", 2),
        HoundError::UnverifiedMinimizationInput(_) => ("unverified-input", 1),
    };
    search_error(class, &err.to_string(), code, json)
}

pub(crate) fn run(cmd: SearchCommand) -> MultiplexerOutput {
    if cmd.help {
        return MultiplexerOutput::success(SEARCH_USAGE.to_owned());
    }
    let json = cmd.json;
    let worker = std::thread::Builder::new()
        .name("fln-search".to_owned())
        .stack_size(SOURCE_RUN_KERNEL_STACK_BYTES)
        .spawn(move || run_inner(cmd));
    match worker {
        Ok(handle) => match handle.join() {
            Ok(out) => out,
            Err(_) => search_error("internal-fault", "search worker panicked", 4, json),
        },
        Err(e) => search_error(
            "resource",
            &format!("could not start search worker: {e}"),
            3,
            json,
        ),
    }
}

struct DeclMeta {
    kind: &'static str,
    source_path: String,
    source_kind: &'static str,
}

fn run_inner(cmd: SearchCommand) -> MultiplexerOutput {
    let mut index = BloodhoundIndex::new();
    let limits = HoundLimits::default();
    let mut root_hasher = DomainHasher::new(Domain::LogicalRoot);
    let mut decl_meta: BTreeMap<Name, DeclMeta> = BTreeMap::new();

    for path in &cmd.files {
        let bytes = match read_bounded(path, cmd.max_bytes, "search input") {
            Ok(b) => b,
            Err(e) => return search_error(e.class(), &e.to_string(), e.exit_code(), cmd.json),
        };
        let path_display = path.display().to_string();
        let is_olean = bytes.starts_with(b"olean")
            && (path.extension().and_then(|e| e.to_str()) == Some("olean")
                || bytes.get(5).is_some_and(|&v| v == 2 || v == 3));
        if is_olean {
            let decoded =
                match fln::decode_olean_artifact(&bytes, OleanDecodeLimits::new(bytes.len())) {
                    Ok(d) => d,
                    Err(e) => {
                        let (cls, _) = e.disposition();
                        let code = if matches!(cls, "resource" | "inconclusive") {
                            3
                        } else {
                            1
                        };
                        return search_error(
                            cls,
                            &format!("{}: {e}", path.display()),
                            code,
                            cmd.json,
                        );
                    }
                };
            let mut olean_hasher = DomainHasher::new(Domain::ArtifactProduct);
            olean_hasher.update(&bytes);
            let file_root = olean_hasher.finalize().0;
            root_hasher.update(&file_root);
            for info in &decoded.constants {
                let name = info.name().clone();
                let decl = IndexedDeclaration {
                    name: name.clone(),
                    statement: info.constant_val().type_.clone(),
                    docstring: None,
                    required_imports: Vec::new(),
                    required_instances: Vec::new(),
                    is_simp: false,
                    is_instance: false,
                    prior_use_count: 0,
                    fragility_score: 0,
                    uses_private_api: false,
                    logical_root: file_root,
                };
                if let Err(e) = index.upsert(decl, limits) {
                    return hound_err_to_output(e, cmd.json);
                }
                decl_meta.insert(
                    name,
                    DeclMeta {
                        kind: info.kind_name(),
                        source_path: path_display.clone(),
                        source_kind: "olean",
                    },
                );
            }
        } else {
            let source = match std::str::from_utf8(&bytes) {
                Ok(s) => s,
                Err(_) => {
                    return search_error(
                        "input",
                        &format!(
                            "{} is neither an .olean nor valid UTF-8 Lean source",
                            path.display()
                        ),
                        1,
                        cmd.json,
                    );
                }
            };
            let exec_limits = EngineExecutionLimits::for_stack_bytes(SOURCE_RUN_KERNEL_STACK_BYTES);
            let outcome = Engine::from_environment(Environment::new())
                .execute_source_commands_with_checks(source.as_bytes(), &KVMap::new(), exec_limits);
            let exec = match outcome {
                Ok(Outcome::Complete(exec)) => exec,
                Ok(Outcome::Inconclusive(inc)) => {
                    return search_error(
                        "inconclusive",
                        &format!("{}: {inc:?}", path.display()),
                        3,
                        cmd.json,
                    );
                }
                Ok(Outcome::InternalFault(fault)) => {
                    return search_error(
                        "internal-fault",
                        &format!("{}: {fault:?}", path.display()),
                        4,
                        cmd.json,
                    );
                }
                Err(err) => {
                    return search_error(
                        "check-rejected",
                        &format!("{}: {err}", path.display()),
                        1,
                        cmd.json,
                    );
                }
            };
            let file_root = exec.batch.result_logical_root.0.0;
            root_hasher.update(&file_root);
            for (name, info) in exec.batch.engine.environment().constants() {
                let decl = IndexedDeclaration {
                    name: name.clone(),
                    statement: info.constant_val().type_.clone(),
                    docstring: None,
                    required_imports: Vec::new(),
                    required_instances: Vec::new(),
                    is_simp: false,
                    is_instance: false,
                    prior_use_count: 0,
                    fragility_score: 0,
                    uses_private_api: false,
                    logical_root: file_root,
                };
                if let Err(e) = index.upsert(decl, limits) {
                    return hound_err_to_output(e, cmd.json);
                }
                decl_meta.insert(
                    name.clone(),
                    DeclMeta {
                        kind: info.kind_name(),
                        source_path: path_display.clone(),
                        source_kind: "lean",
                    },
                );
            }
        }
    }

    let combined_root = root_hasher.finalize().0;
    index.set_index_logical_root(combined_root);

    let kind = match cmd.mode {
        SearchMode::Text => SearchQueryKind::Text(cmd.query.clone()),
        SearchMode::Pattern => SearchQueryKind::TypePattern(cmd.query.clone()),
    };
    let query = SearchQuery {
        kind,
        limit: cmd.limit,
        min_grade: CandidateGrade::Initial,
        verify: false,
    };
    let mut never_cancel = || false;
    let report = match search_with_pipeline(
        &index,
        &query,
        &[],
        Some(combined_root),
        None,
        limits,
        &mut never_cancel,
        None::<fn(&fln_hound::CandidateCard) -> Result<fln_hound::RefinementScore, String>>,
        None::<fn(&fln_hound::CandidateCard) -> fln_hound::CandidateVerification>,
    ) {
        Ok(r) => r,
        Err(e) => return hound_err_to_output(e, cmd.json),
    };

    let mode_label = match cmd.mode {
        SearchMode::Text => "text",
        SearchMode::Pattern => "pattern",
    };

    if cmd.json {
        let candidates: Vec<String> = report
            .outcome
            .candidates
            .iter()
            .map(|c| {
                let grade = match c.grade {
                    CandidateGrade::Initial => "initial",
                    CandidateGrade::Refined => "refined",
                    CandidateGrade::Verified => "verified",
                };
                let score = if c.score.is_finite() { c.score } else { 0.0 };
                let (kind_str, src_path, src_kind) = decl_meta
                    .get(&c.name)
                    .map(|m| (m.kind, m.source_path.as_str(), m.source_kind))
                    .unwrap_or(("unknown", "", "unknown"));
                format!(
                    "{{\"name\":{},\"kind\":{},\"source\":{},\"sourceKind\":{},\"score\":{score:.4},\"grade\":{}}}",
                    json_string(&c.name.to_display_string()),
                    json_string(kind_str),
                    json_string(src_path),
                    json_string(src_kind),
                    json_string(grade),
                )
            })
            .collect();
        let out = format!(
            "{{\"schema\":{},\"outcome\":\"searched\",\"mode\":{},\"query\":{},\"files\":{},\"indexedDeclarations\":{},\"staleIndex\":{},\"candidates\":[{}]}}\n",
            json_string(SEARCH_SCHEMA),
            json_string(mode_label),
            json_string(&cmd.query),
            cmd.files.len(),
            index.len(),
            report.stale_index_detected,
            candidates.join(","),
        );
        MultiplexerOutput::success(out)
    } else {
        let mut out = format!(
            "fln search ({mode_label}): {} match(es) across {} indexed declaration(s) from {} file(s)\n",
            report.outcome.candidates.len(),
            index.len(),
            cmd.files.len(),
        );
        for c in &report.outcome.candidates {
            let score = if c.score.is_finite() { c.score } else { 0.0 };
            let (kind_str, src_path) = decl_meta
                .get(&c.name)
                .map(|m| (m.kind, m.source_path.as_str()))
                .unwrap_or(("decl", ""));
            out.push_str(&format!(
                "  {:.4}  {kind_str:<10} {}  ({src_path})\n",
                score,
                c.name.to_display_string(),
            ));
        }
        MultiplexerOutput::success(out)
    }
}
