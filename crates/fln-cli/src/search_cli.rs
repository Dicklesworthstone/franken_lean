//! Real `fln search` CLI backed by `fln_hound` (Bloodhound hybrid lexical +
//! Loogle-style type-shape library search, plan §16.1) over checked `.lean`
//! source modules (`source_check::checked_module`) and decoded `.olean` artifacts.

use crate::source_check::checked_module::{
    self, CheckedDeclarationOrigin, CheckedModuleError, CheckedModuleOptions, posture_label,
};
use crate::source_check::take_import_posture_option;
use crate::{
    MultiplexerOutput, OLEAN_CHECK_KERNEL_STACK_BYTES, OLEAN_INSPECT_DEFAULT_MAX_BYTES,
    SOURCE_RUN_KERNEL_STACK_BYTES, UsageError, default_import_jobs, read_bounded, take_jobs_option,
};
use fln::OleanDecodeLimits;
use fln::source_check::modules::reuse::ImportPosture;
use fln_core::name::Name;
use fln_doc::hex_32;
use fln_hash::domain::{Domain, DomainHasher};
use fln_hound::{
    BloodhoundIndex, CandidateCard, CandidateGrade, CandidateVerification, HoundError, HoundLimits,
    IndexedDeclaration, RefinementScore, RerankerIdentity, RetrievalChannel, SearchQuery,
    SearchQueryKind, SubmodularCandidate, search_with_pipeline, select_diverse_minoux_lazy_greedy,
};
use fln_server::json_string;
use std::collections::BTreeMap;
use std::ffi::OsString;
use std::io::Read;
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};

const SEARCH_SCHEMA: &str = "fln.search/1";
const DEFAULT_MAX_BYTES: usize = 64 * 1024 * 1024;
const DEFAULT_LIMIT: u32 = 20;

pub(crate) const SEARCH_USAGE: &str = concat!(
    "Usage:\n",
    "  fln search [--text | --pattern] [--verify] [--diverse] [--limit N] [--import-posture recheck|reuse-verified] [--jobs N] [--max-bytes BYTES] [--json] QUERY FILE...\n",
    "\n",
    "Checks `.lean` source modules through the admission-only checked module pipeline (without\n",
    "executing `#eval`) and/or decodes `.olean` artifacts into per-root Bloodhound indexes\n",
    "(`fln-hound`, plan §16.1), returning deterministically ranked matches.\n",
    "Use `--pattern` for Loogle-style type-shape queries (e.g. `Nat -> Nat`).\n",
    "Use `--verify` to promote K1/checker-admitted declarations to `verified` with content digests.\n",
    "Use `--diverse` to apply Minoux Lazy Accelerated Greedy submodular diversification (emitting a SubmodularSelectionCertificate).\n",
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
    pub(crate) verify: bool,
    pub(crate) diverse: bool,
    pub(crate) limit: u32,
    pub(crate) import_posture: ImportPosture,
    pub(crate) jobs: NonZeroUsize,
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
    let (arguments, jobs_opt) = take_jobs_option(arguments)?;
    let (arguments, import_posture) = take_import_posture_option(arguments)?;
    let jobs = jobs_opt.unwrap_or_else(default_import_jobs);
    let mut iter = arguments.into_iter();
    let mut text_flag = false;
    let mut pattern_flag = false;
    let mut verify = false;
    let mut diverse = false;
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
                verify: false,
                diverse: false,
                limit,
                import_posture,
                jobs,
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
        if options && arg == "--verify" {
            verify = true;
            continue;
        }
        if options && arg == "--diverse" {
            diverse = true;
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
        verify,
        diverse,
        limit,
        import_posture,
        jobs,
        max_bytes,
        json,
        query,
        files,
    })
}

fn search_error(class: &str, detail: &str, code: u8, json: bool) -> MultiplexerOutput {
    if json {
        let incomplete = matches!(class, "resource" | "inconclusive" | "cancelled" | "io");
        let out = format!(
            "{{\"schema\":{},\"outcome\":\"failed\",\"class\":{},\"incomplete\":{incomplete},\"detail\":{}}}\n",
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

fn search_checked_error(err: &CheckedModuleError, json: bool) -> MultiplexerOutput {
    if json {
        let out = format!(
            "{{\"schema\":{},\"outcome\":\"failed\",\"class\":{},\"diagnosticClass\":{},\"authoritative\":{},\"incomplete\":{},\"detail\":{}}}\n",
            json_string(SEARCH_SCHEMA),
            json_string(err.consumer_class),
            json_string(err.diagnostic_class),
            err.authoritative,
            err.is_incomplete(),
            json_string(&err.detail),
        );
        MultiplexerOutput {
            stdout: out,
            stderr: String::new(),
            exit_code: err.exit_code,
        }
    } else {
        MultiplexerOutput::failure(
            format!("fln search: {}: {}\n", err.consumer_class, err.detail),
            err.exit_code,
        )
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
        .stack_size(OLEAN_CHECK_KERNEL_STACK_BYTES.max(SOURCE_RUN_KERNEL_STACK_BYTES))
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

fn looks_like_olean(path: &Path) -> bool {
    if path.extension().and_then(|e| e.to_str()) == Some("olean") {
        return true;
    }
    let Ok(mut file) = std::fs::File::open(path) else {
        return false;
    };
    let mut header = [0u8; 6];
    let Ok(n) = file.read(&mut header) else {
        return false;
    };
    n >= 6 && &header[..5] == b"olean" && (header[5] == 2 || header[5] == 3)
}

struct DeclMeta {
    display_name: Name,
    admitted_name: Name,
    kind: &'static str,
    is_private: bool,
    is_simp: bool,
    is_instance: bool,
    admitted_by_kernel: bool,
    content_digest: [u8; 32],
    origin: Option<CheckedDeclarationOrigin>,
}

struct IndexedSource {
    module_name: String,
    source_path: String,
    source_kind: &'static str,
    seed: &'static str,
    posture: &'static str,
    base_logical_root: Option<String>,
    logical_root: [u8; 32],
    index: BloodhoundIndex,
    decl_meta: BTreeMap<Name, DeclMeta>,
}

struct RankedHit {
    display_name: String,
    admitted_name: String,
    kind: &'static str,
    module_name: String,
    source_path: String,
    source_kind: &'static str,
    logical_root_hex: String,
    is_private: bool,
    origin: Option<CheckedDeclarationOrigin>,
    score: f64,
    grade: CandidateGrade,
    receipt_digest: Option<[u8; 32]>,
}

fn run_inner(cmd: SearchCommand) -> MultiplexerOutput {
    let limits = HoundLimits::default();
    let check_opts = CheckedModuleOptions {
        max_bytes: cmd.max_bytes,
        jobs: cmd.jobs,
        posture: cmd.import_posture,
        cancellation: None,
    };

    let mut sources: Vec<IndexedSource> = Vec::with_capacity(cmd.files.len());
    let mut total_indexed = 0usize;

    for path in &cmd.files {
        let path_display = path.display().to_string();
        if looks_like_olean(path) {
            let bytes = match read_bounded(path, cmd.max_bytes, "search input") {
                Ok(b) => b,
                Err(e) => {
                    let (cls, code) = if e.class() == "input" {
                        ("io", 2)
                    } else {
                        (e.class(), e.exit_code())
                    };
                    return search_error(cls, &format!("{path_display}: {e}"), code, cmd.json);
                }
            };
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
            let mut index = BloodhoundIndex::new();
            let mut decl_meta = BTreeMap::new();
            let olean_imports: Vec<Name> = decoded
                .module
                .imports
                .iter()
                .map(|imp| imp.module.clone())
                .collect();
            for info in &decoded.constants {
                let name = info.name().clone();
                let is_private = fln::source_check::modules::is_private_declaration_name(&name);
                let decl = IndexedDeclaration {
                    name: name.clone(),
                    statement: info.constant_val().type_.clone(),
                    docstring: None,
                    required_imports: olean_imports.clone(),
                    required_instances: Vec::new(),
                    is_simp: false,
                    is_instance: false,
                    prior_use_count: 0,
                    fragility_score: 0,
                    uses_private_api: is_private,
                    logical_root: file_root,
                };
                if let Err(e) = index.upsert(decl, limits) {
                    return hound_err_to_output(e, cmd.json);
                }
                decl_meta.insert(
                    name.clone(),
                    DeclMeta {
                        display_name: name.clone(),
                        admitted_name: name,
                        kind: info.kind_name(),
                        is_private,
                        is_simp: false,
                        is_instance: false,
                        admitted_by_kernel: false,
                        content_digest: fln::Environment::decl_content_digest(info).0,
                        origin: None,
                    },
                );
            }
            index.set_index_logical_root(file_root);
            let module_name = path
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or("olean")
                .to_owned();
            total_indexed += index.len();
            sources.push(IndexedSource {
                module_name,
                source_path: path_display,
                source_kind: "olean",
                seed: "olean",
                posture: "artifact",
                base_logical_root: None,
                logical_root: file_root,
                index,
                decl_meta,
            });
        } else {
            let view = match checked_module::check_file(path, check_opts) {
                Ok(v) => v,
                Err(err) => return search_checked_error(&err, cmd.json),
            };
            let file_root = view.logical_root_bytes();
            let mut index = BloodhoundIndex::new();
            let mut decl_meta = BTreeMap::new();
            for decl_entry in &view.declarations {
                let key = decl_entry.admitted_name.clone();
                let indexed = IndexedDeclaration {
                    name: key.clone(),
                    statement: decl_entry.info.constant_val().type_.clone(),
                    docstring: decl_entry.docstring.clone(),
                    required_imports: view.declared_imports.clone(),
                    required_instances: Vec::new(),
                    is_simp: decl_entry.is_simp,
                    is_instance: decl_entry.is_instance,
                    prior_use_count: 0,
                    fragility_score: 0,
                    uses_private_api: decl_entry.is_private,
                    logical_root: file_root,
                };
                if let Err(e) = index.upsert(indexed, limits) {
                    return hound_err_to_output(e, cmd.json);
                }
                decl_meta.insert(
                    key,
                    DeclMeta {
                        display_name: decl_entry.display_name.clone(),
                        admitted_name: decl_entry.admitted_name.clone(),
                        kind: decl_entry.info.kind_name(),
                        is_private: decl_entry.is_private,
                        is_simp: decl_entry.is_simp,
                        is_instance: decl_entry.is_instance,
                        admitted_by_kernel: true,
                        content_digest: fln::Environment::decl_content_digest(&decl_entry.info).0,
                        origin: decl_entry.origin.clone(),
                    },
                );
            }
            index.set_index_logical_root(file_root);
            total_indexed += index.len();
            sources.push(IndexedSource {
                module_name: view.identity.module_name.to_display_string(),
                source_path: path_display,
                source_kind: "lean",
                seed: view.seed_label(),
                posture: view.posture_label(),
                base_logical_root: Some(view.imported_logical_root.0.to_hex()),
                logical_root: file_root,
                index,
                decl_meta,
            });
        }
    }

    let kind = match cmd.mode {
        SearchMode::Text => SearchQueryKind::Text(cmd.query.clone()),
        SearchMode::Pattern => SearchQueryKind::TypePattern(cmd.query.clone()),
    };
    let retrieval_limit = if cmd.diverse {
        cmd.limit.saturating_mul(8).clamp(cmd.limit, 1000)
    } else {
        cmd.limit
    };
    let query = SearchQuery {
        kind,
        limit: retrieval_limit,
        min_grade: CandidateGrade::Initial,
        verify: cmd.verify,
    };
    let query_lower = cmd.query.trim().to_ascii_lowercase();
    let reranker = RerankerIdentity {
        model_id: "fln-hound-structural-rrf".to_owned(),
        version: "1".to_owned(),
    };

    let mut stale_index = false;
    let mut hits: Vec<RankedHit> = Vec::new();
    for source in &sources {
        let mut never_cancel = || false;
        let decl_meta_ref = &source.decl_meta;
        let query_lower_ref = &query_lower;
        let refiner = move |card: &CandidateCard| -> Result<RefinementScore, String> {
            let mut delta = 0.0f64;
            let mut channel = None;
            if let Some(meta) = decl_meta_ref.get(&card.name) {
                let display = meta.display_name.to_display_string().to_ascii_lowercase();
                let tail = display.rsplit('.').next().unwrap_or(&display);
                if display == *query_lower_ref {
                    delta += 0.35;
                    channel = Some(RetrievalChannel::NameLexical);
                } else if tail == *query_lower_ref {
                    delta += 0.20;
                    channel = Some(RetrievalChannel::NameLexical);
                }
                if meta.is_simp {
                    delta += 0.04;
                    channel.get_or_insert(RetrievalChannel::SimpMembership);
                }
                if meta.is_instance {
                    delta += 0.03;
                    channel.get_or_insert(RetrievalChannel::InstanceMembership);
                }
            }
            Ok(RefinementScore {
                delta_score: delta,
                channel,
            })
        };
        let verifier = move |card: &CandidateCard| -> CandidateVerification {
            match decl_meta_ref.get(&card.name) {
                Some(meta) if meta.admitted_by_kernel => CandidateVerification::Accepted {
                    receipt_digest: meta.content_digest,
                    kernel_cost: 1,
                },
                Some(_) => CandidateVerification::Rejected {
                    reason: "raw decoded .olean entry has not undergone K1/checker admission"
                        .to_owned(),
                },
                None => CandidateVerification::Rejected {
                    reason: "candidate absent from checked declaration catalog".to_owned(),
                },
            }
        };
        let report = match search_with_pipeline(
            &source.index,
            &query,
            &[],
            Some(source.logical_root),
            Some(reranker.clone()),
            limits,
            &mut never_cancel,
            Some(refiner),
            Some(verifier),
        ) {
            Ok(r) => r,
            Err(e) => return hound_err_to_output(e, cmd.json),
        };
        stale_index |= report.stale_index_detected;
        let root_hex = hex_32(&source.logical_root);
        for c in report.outcome.candidates {
            let score = if c.score.is_finite() { c.score } else { 0.0 };
            let receipt_digest = report.verified_receipts.get(&c.name).copied();
            let (display_name, admitted_name, kind_str, is_private, origin) = source
                .decl_meta
                .get(&c.name)
                .map(|m| {
                    (
                        m.display_name.to_display_string(),
                        m.admitted_name.to_display_string(),
                        m.kind,
                        m.is_private,
                        m.origin.clone(),
                    )
                })
                .unwrap_or_else(|| {
                    let s = c.name.to_display_string();
                    (s.clone(), s, "unknown", false, None)
                });
            hits.push(RankedHit {
                display_name,
                admitted_name,
                kind: kind_str,
                module_name: source.module_name.clone(),
                source_path: source.source_path.clone(),
                source_kind: source.source_kind,
                logical_root_hex: root_hex.clone(),
                is_private,
                origin,
                score,
                grade: c.grade,
                receipt_digest,
            });
        }
    }

    // Deterministic cross-root ordering: score desc, display name asc, source path asc, root asc.
    hits.sort_by(|a, b| {
        b.score
            .total_cmp(&a.score)
            .then_with(|| a.display_name.cmp(&b.display_name))
            .then_with(|| a.source_path.cmp(&b.source_path))
            .then_with(|| a.logical_root_hex.cmp(&b.logical_root_hex))
    });

    let submodular_cert = if cmd.diverse && !hits.is_empty() {
        let max_score = hits
            .iter()
            .map(|h| h.score.max(0.0))
            .fold(0.0f64, f64::max)
            .max(1e-9);
        let submod_cands: Vec<SubmodularCandidate> = hits
            .iter()
            .map(|h| {
                let mut fw: BTreeMap<String, f64> = BTreeMap::new();
                fw.insert(format!("module:{}", h.module_name), 0.35);
                fw.insert(format!("kind:{}", h.kind), 0.25);
                let display = h.display_name.as_str();
                if let Some((ns, leaf)) = display.rsplit_once('.') {
                    fw.insert(format!("ns:{ns}"), 1.0);
                    let stem: String = leaf
                        .split('_')
                        .take_while(|part| {
                            !part.is_empty() && !part.chars().all(|c| c.is_ascii_digit())
                        })
                        .collect::<Vec<_>>()
                        .join("_");
                    if !stem.is_empty() {
                        fw.insert(format!("stem:{ns}.{stem}"), 1.0);
                    }
                } else {
                    let stem: String = display
                        .split('_')
                        .take_while(|part| {
                            !part.is_empty() && !part.chars().all(|c| c.is_ascii_digit())
                        })
                        .collect::<Vec<_>>()
                        .join("_");
                    if !stem.is_empty() {
                        fw.insert(format!("stem:{stem}"), 1.0);
                    }
                }
                for tok in display
                    .split(['.', '_'])
                    .filter(|t| !t.is_empty() && !t.chars().all(|c| c.is_ascii_digit()))
                {
                    fw.insert(format!("tok:{}", tok.to_ascii_lowercase()), 0.30);
                }
                SubmodularCandidate {
                    id: h.display_name.clone(),
                    relevance: (h.score.max(0.0) / max_score).clamp(0.0, 1.0),
                    feature_weights: fw,
                }
            })
            .collect();
        let (selected_indices, cert) =
            select_diverse_minoux_lazy_greedy(&submod_cands, cmd.limit as usize, 1.0, 0.25);
        let mut reordered = Vec::with_capacity(selected_indices.len());
        let mut slots: Vec<Option<RankedHit>> = hits.into_iter().map(Some).collect();
        for idx in selected_indices {
            if let Some(hit) = slots.get_mut(idx).and_then(Option::take) {
                reordered.push(hit);
            }
        }
        hits = reordered;
        Some(cert)
    } else {
        hits.truncate(cmd.limit as usize);
        None
    };

    let mode_label = match cmd.mode {
        SearchMode::Text => "text",
        SearchMode::Pattern => "pattern",
    };

    if cmd.json {
        let candidates: Vec<String> = hits
            .iter()
            .map(|h| {
                let grade = match h.grade {
                    CandidateGrade::Initial => "initial",
                    CandidateGrade::Refined => "refined",
                    CandidateGrade::Verified => "verified",
                };
                let span_json = h.origin.as_ref().map_or_else(
                    || "null".to_owned(),
                    |o| {
                        format!(
                            "{{\"start\":{},\"end\":{},\"selectionStart\":{},\"selectionEnd\":{}}}",
                            o.range.start,
                            o.range.end,
                            o.selection_range.start,
                            o.selection_range.end,
                        )
                    },
                );
                let receipt_json = h
                    .receipt_digest
                    .map_or_else(|| "null".to_owned(), |d| json_string(&hex_32(&d)));
                format!(
                    "{{\"name\":{},\"admittedName\":{},\"kind\":{},\"module\":{},\"source\":{},\"sourceKind\":{},\"logicalRoot\":{},\"isPrivate\":{},\"span\":{span_json},\"score\":{:.4},\"grade\":{},\"receiptDigest\":{receipt_json}}}",
                    json_string(&h.display_name),
                    json_string(&h.admitted_name),
                    json_string(h.kind),
                    json_string(&h.module_name),
                    json_string(&h.source_path),
                    json_string(h.source_kind),
                    json_string(&h.logical_root_hex),
                    h.is_private,
                    h.score,
                    json_string(grade),
                )
            })
            .collect();
        let sources_json: Vec<String> = sources
            .iter()
            .map(|s| {
                let base_root_json = s
                    .base_logical_root
                    .as_deref()
                    .map_or_else(|| "null".to_owned(), json_string);
                format!(
                    "{{\"path\":{},\"module\":{},\"sourceKind\":{},\"seed\":{},\"posture\":{},\"baseLogicalRoot\":{base_root_json},\"logicalRoot\":{},\"declarations\":{}}}",
                    json_string(&s.source_path),
                    json_string(&s.module_name),
                    json_string(s.source_kind),
                    json_string(s.seed),
                    json_string(s.posture),
                    json_string(&hex_32(&s.logical_root)),
                    s.index.len(),
                )
            })
            .collect();
        let submod_field = match &submodular_cert {
            Some(cert) => format!(
                ",\"submodularCertificate\":{{\"kRequested\":{},\"objectiveValue\":{:.6},\"certifiedOptUpperBound\":{:.6},\"certifiedRatioLowerBound\":{:.6},\"theoreticalNemhauserBound\":{:.6},\"lazyEvalsSkipped\":{},\"totalMarginalEvals\":{},\"distinctFeaturesCovered\":{},\"fingerprint\":{}}}",
                cert.k_requested,
                cert.objective_value,
                cert.certified_opt_upper_bound,
                cert.certified_ratio_lower_bound,
                cert.theoretical_nemhauser_bound,
                cert.lazy_evals_skipped,
                cert.total_marginal_evals,
                cert.distinct_features_covered,
                json_string(&hex_32(&cert.certificate_fingerprint)),
            ),
            None => String::new(),
        };
        let out = format!(
            "{{\"schema\":{},\"outcome\":\"searched\",\"mode\":{},\"query\":{},\"importPosture\":{},\"files\":{},\"indexedDeclarations\":{},\"staleIndex\":{},\"sources\":[{}],\"candidates\":[{}]{submod_field}}}\n",
            json_string(SEARCH_SCHEMA),
            json_string(mode_label),
            json_string(&cmd.query),
            json_string(posture_label(cmd.import_posture)),
            cmd.files.len(),
            total_indexed,
            stale_index,
            sources_json.join(","),
            candidates.join(","),
        );
        MultiplexerOutput::success(out)
    } else {
        let mut out = format!(
            "fln search ({mode_label}): {} match(es) across {} indexed declaration(s) from {} file(s)\n",
            hits.len(),
            total_indexed,
            cmd.files.len(),
        );
        for h in &hits {
            let vis = if h.is_private { "private " } else { "" };
            out.push_str(&format!(
                "  {:.4}  {vis}{:<10} {}  ({})\n",
                h.score, h.kind, h.display_name, h.source_path,
            ));
        }
        MultiplexerOutput::success(out)
    }
}
