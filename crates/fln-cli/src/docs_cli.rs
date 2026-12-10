//! Real `fln docs` CLI backed by `fln_doc` (Folio receipt-bound native HTML/PDF
//! documentation renderer, plan §16.2) and `fln::Engine` kernel verification.

use crate::{
    MultiplexerOutput, SOURCE_RUN_DEFAULT_MAX_BYTES, SOURCE_RUN_KERNEL_STACK_BYTES, UsageError,
    read_bounded,
};
use fln::{Engine, EngineExecutionLimits, Environment, KVMap, Outcome};
use fln_core::name::Name;
use fln_doc::{
    DocBlock, DocGraphKind, DocPage, DocPageKind, DocSection, FolioBuildCache, FolioError,
    FolioLimits, FolioSite, OutputFormat, RenderConfig, hex_32, render_site,
};
use fln_hash::domain::{Domain, DomainHasher};
use fln_server::json_string;
use std::collections::BTreeSet;
use std::ffi::OsString;
use std::path::{Path, PathBuf};

const DOCS_SCHEMA: &str = "fln.docs/1";
const DEFAULT_OUT_DIR: &str = ".fln-docs";

pub(crate) const DOCS_USAGE: &str = concat!(
    "Usage:\n",
    "  fln docs [--out DIR] [--format html|pdf|both] [--title TITLE] [--incremental] [--no-graphs] [--no-source] [--max-bytes BYTES] [--json] FILE...\n",
    "\n",
    "Elaborates and kernel-checks each Lean source file through fln::Engine, then renders\n",
    "receipt-bound native HTML and/or PDF 1.4 documentation via Folio (fln-doc, plan §16.2).\n",
    "Refuses to emit documentation if any input fails kernel checking.\n",
);

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct DocsCommand {
    pub(crate) help: bool,
    pub(crate) files: Vec<PathBuf>,
    pub(crate) output_dir: PathBuf,
    pub(crate) format: OutputFormat,
    pub(crate) title: String,
    pub(crate) include_graphs: bool,
    pub(crate) include_source: bool,
    pub(crate) incremental: bool,
    pub(crate) max_bytes: usize,
    pub(crate) json: bool,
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

fn parse_format(raw: &str) -> Result<OutputFormat, UsageError> {
    match raw {
        "html" => Ok(OutputFormat::Html),
        "pdf" => Ok(OutputFormat::Pdf),
        "both" => Ok(OutputFormat::Both),
        _ => Err(UsageError(format!(
            "unknown --format `{raw}`; expected html, pdf, or both"
        ))),
    }
}

pub(crate) fn parse(arguments: Vec<OsString>) -> Result<DocsCommand, UsageError> {
    let mut iter = arguments.into_iter();
    let mut output_dir = PathBuf::from(DEFAULT_OUT_DIR);
    let mut format = OutputFormat::Html;
    let mut title = "FrankenLean Documentation".to_owned();
    let mut include_graphs = true;
    let mut include_source = true;
    let mut incremental = false;
    let mut max_bytes = SOURCE_RUN_DEFAULT_MAX_BYTES;
    let mut json = false;
    let mut files = Vec::new();
    let mut options = true;

    while let Some(arg) = iter.next() {
        if options && arg == "--" {
            options = false;
            continue;
        }
        if options && (arg == "--help" || arg == "-h") {
            return Ok(DocsCommand {
                help: true,
                files,
                output_dir,
                format,
                title,
                include_graphs,
                include_source,
                incremental,
                max_bytes,
                json,
            });
        }
        if options && arg == "--json" {
            json = true;
            continue;
        }
        if options && arg == "--incremental" {
            incremental = true;
            continue;
        }
        if options && arg == "--no-graphs" {
            include_graphs = false;
            continue;
        }
        if options && arg == "--no-source" {
            include_source = false;
            continue;
        }
        if options {
            if let Some(v) = take_opt("--out", &arg, &mut iter)? {
                if v.is_empty() {
                    return Err(UsageError(
                        "--out requires a non-empty directory path".to_owned(),
                    ));
                }
                output_dir = PathBuf::from(v);
                continue;
            }
            if let Some(v) = take_opt("--format", &arg, &mut iter)? {
                format = parse_format(&v.to_string_lossy())?;
                continue;
            }
            if let Some(v) = take_opt("--title", &arg, &mut iter)? {
                title = v.to_string_lossy().into_owned();
                continue;
            }
            if let Some(v) = take_opt("--max-bytes", &arg, &mut iter)? {
                let text = v
                    .to_str()
                    .ok_or_else(|| UsageError("--max-bytes must be valid UTF-8".to_owned()))?;
                max_bytes = text
                    .parse::<usize>()
                    .map_err(|_| UsageError(format!("invalid --max-bytes `{text}`")))?;
                if max_bytes == 0 {
                    return Err(UsageError("--max-bytes must be positive".to_owned()));
                }
                continue;
            }
            if arg.as_encoded_bytes().first() == Some(&b'-') {
                return Err(UsageError(format!(
                    "unknown option `{}` for `fln docs`",
                    arg.to_string_lossy()
                )));
            }
        }
        files.push(PathBuf::from(arg));
    }

    if files.is_empty() {
        return Err(UsageError(
            "fln docs requires at least one Lean source FILE".to_owned(),
        ));
    }

    Ok(DocsCommand {
        help: false,
        files,
        output_dir,
        format,
        title,
        include_graphs,
        include_source,
        incremental,
        max_bytes,
        json,
    })
}

fn docs_error(class: &str, detail: &str, code: u8, json: bool) -> MultiplexerOutput {
    if json {
        let out = format!(
            "{{\"schema\":{},\"outcome\":\"failed\",\"class\":{},\"detail\":{}}}\n",
            json_string(DOCS_SCHEMA),
            json_string(class),
            json_string(detail),
        );
        MultiplexerOutput {
            stdout: out,
            stderr: String::new(),
            exit_code: code,
        }
    } else {
        MultiplexerOutput::failure(format!("fln docs: {class}: {detail}\n"), code)
    }
}

fn folio_err_to_output(err: FolioError, json: bool) -> MultiplexerOutput {
    let (class, code) = match err {
        FolioError::Inconclusive(_) => ("inconclusive", 3),
        FolioError::DuplicatePage { .. } => ("duplicate-page", 1),
        FolioError::DanglingCrossRef { .. } => ("dangling-xref", 1),
        FolioError::UnsafeOutputPath(_) => ("unsafe-output-path", 2),
        FolioError::Io(_) => ("io", 1),
    };
    docs_error(class, &err.to_string(), code, json)
}

fn unique_module_name_from_path(
    path: &Path,
    index: usize,
    seen_modules: &mut BTreeSet<Name>,
) -> Name {
    let stem = path
        .file_stem()
        .and_then(|s| s.to_str())
        .filter(|s| !s.is_empty())
        .map(ToOwned::to_owned)
        .unwrap_or_else(|| format!("Module{index}"));
    let primary = Name::from_components([stem.as_str()]);
    if seen_modules.insert(primary.clone()) {
        return primary;
    }
    if let Some(parent) = path
        .parent()
        .and_then(|p| p.file_name())
        .and_then(|s| s.to_str())
        .filter(|s| !s.is_empty())
    {
        let qualified = Name::from_components([parent, stem.as_str()]);
        if seen_modules.insert(qualified.clone()) {
            return qualified;
        }
    }
    let mut suffix = 2usize;
    loop {
        let candidate = Name::from_components([format!("{stem}_{suffix}").as_str()]);
        if seen_modules.insert(candidate.clone()) {
            return candidate;
        }
        suffix += 1;
    }
}

fn extract_module_docstrings(source: &str) -> Vec<String> {
    let mut docs = Vec::new();
    let bytes = source.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        // Skip Lean raw string literals (`r"..."`, `r#"..."#`, ...) where backslashes are literal.
        if bytes[i] == b'r' {
            let prev_is_ident = i > 0 && {
                let p = bytes[i - 1];
                p.is_ascii_alphanumeric() || p == b'_' || p == b'\'' || p >= 0x80
            };
            if !prev_is_ident {
                let mut hashes = 0usize;
                while i + 1 + hashes < bytes.len() && bytes[i + 1 + hashes] == b'#' {
                    hashes += 1;
                }
                if i + 1 + hashes < bytes.len() && bytes[i + 1 + hashes] == b'"' {
                    i += 2 + hashes;
                    while i < bytes.len() {
                        if bytes[i] == b'"'
                            && i + hashes < bytes.len()
                            && bytes[i + 1..i + 1 + hashes].iter().all(|&b| b == b'#')
                        {
                            i += 1 + hashes;
                            break;
                        }
                        i += 1;
                    }
                    continue;
                }
            }
        }
        // Skip Lean string literals so `"/-! ... -/"` inside code is never extracted.
        if bytes[i] == b'"' {
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    i = (i + 2).min(bytes.len());
                } else if bytes[i] == b'"' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        // Skip standalone character literals like `'"'` without confusing identifier prime suffixes
        // (`x'`, `foo'`).
        if bytes[i] == b'\'' {
            let prev_is_ident = i > 0 && {
                let p = bytes[i - 1];
                p.is_ascii_alphanumeric() || p == b'_' || p == b'\'' || p >= 0x80
            };
            if !prev_is_ident {
                if i + 3 < bytes.len() && bytes[i + 1] == b'\\' && bytes[i + 3] == b'\'' {
                    i += 4;
                    continue;
                }
                if i + 2 < bytes.len()
                    && bytes[i + 1] != b'\n'
                    && bytes[i + 1] != b'\''
                    && bytes[i + 2] == b'\''
                {
                    i += 3;
                    continue;
                }
            }
        }
        // Skip Lean `-- ...` line comments.
        if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Handle nested Lean block comments (`/- ... -/`), capturing only top-level `/-! ... -/`.
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            let is_module_doc = i + 2 < bytes.len() && bytes[i + 2] == b'!';
            let body_start = if is_module_doc { i + 3 } else { i + 2 };
            i = body_start;
            let mut depth = 1usize;
            while i + 1 < bytes.len() && depth > 0 {
                if bytes[i] == b'/' && bytes[i + 1] == b'-' {
                    depth += 1;
                    i += 2;
                } else if bytes[i] == b'-' && bytes[i + 1] == b'/' {
                    depth -= 1;
                    if depth == 0 && is_module_doc {
                        let body = source[body_start..i].trim();
                        if !body.is_empty() {
                            docs.push(body.to_owned());
                        }
                    }
                    i += 2;
                } else {
                    i += 1;
                }
            }
            if depth > 0 {
                break;
            }
            continue;
        }
        i += 1;
    }
    docs
}

fn seed_cache_from_manifest(output_dir: &Path, max_bytes: usize) -> FolioBuildCache {
    let mut cache = FolioBuildCache::default();
    let manifest_path = output_dir.join("folio-manifest.json");
    let Ok(bytes) = read_bounded(
        &manifest_path,
        max_bytes.min(16 * 1024 * 1024),
        "folio manifest",
    ) else {
        return cache;
    };
    let Ok(text) = std::str::from_utf8(&bytes) else {
        return cache;
    };
    for line in text.lines() {
        let Some(slug) = extract_quoted_field(line, "\"slug\":\"") else {
            continue;
        };
        if !line.contains("\"stale\":false") {
            continue;
        }
        let Some(hex) = extract_quoted_field(line, "\"sha256\":\"") else {
            continue;
        };
        if let Some(digest) = parse_hex32(&hex) {
            cache.rendered_digests.insert(slug, digest);
        }
    }
    cache
}

fn extract_quoted_field(line: &str, prefix: &str) -> Option<String> {
    let start = line.find(prefix)? + prefix.len();
    let rest = &line[start..];
    let mut out = String::new();
    let mut chars = rest.chars();
    while let Some(ch) = chars.next() {
        match ch {
            '"' => return Some(out),
            '\\' => {
                let esc = chars.next()?;
                out.push(esc);
            }
            _ => out.push(ch),
        }
    }
    None
}

fn parse_hex32(hex: &str) -> Option<[u8; 32]> {
    let bytes = hex.as_bytes();
    if bytes.len() != 64 {
        return None;
    }
    let nibble = |b: u8| -> Option<u8> {
        match b {
            b'0'..=b'9' => Some(b - b'0'),
            b'a'..=b'f' => Some(b - b'a' + 10),
            b'A'..=b'F' => Some(b - b'A' + 10),
            _ => None,
        }
    };
    let mut out = [0u8; 32];
    for (i, slot) in out.iter_mut().enumerate() {
        let hi = nibble(bytes[i * 2])?;
        let lo = nibble(bytes[i * 2 + 1])?;
        *slot = (hi << 4) | lo;
    }
    Some(out)
}

pub(crate) fn run(cmd: DocsCommand) -> MultiplexerOutput {
    if cmd.help {
        return MultiplexerOutput::success(DOCS_USAGE.to_owned());
    }
    let json = cmd.json;
    let worker = std::thread::Builder::new()
        .name("fln-docs".to_owned())
        .stack_size(SOURCE_RUN_KERNEL_STACK_BYTES)
        .spawn(move || run_inner(cmd));
    match worker {
        Ok(handle) => match handle.join() {
            Ok(out) => out,
            Err(_) => docs_error("internal-fault", "docs worker panicked", 4, json),
        },
        Err(e) => docs_error(
            "resource",
            &format!("could not start docs worker: {e}"),
            3,
            json,
        ),
    }
}

struct CheckedDocModule {
    name: Name,
    source: String,
    root: [u8; 32],
    decls: Vec<(Name, &'static str)>,
}

fn run_inner(cmd: DocsCommand) -> MultiplexerOutput {
    let mut checked_modules: Vec<CheckedDocModule> = Vec::new();
    let mut site_root_hasher = DomainHasher::new(Domain::LogicalRoot);
    let mut seen_modules: BTreeSet<Name> = BTreeSet::new();
    let mut seen_decls: BTreeSet<Name> = BTreeSet::new();
    let mut total_declarations = 0usize;

    for (idx, path) in cmd.files.iter().enumerate() {
        let bytes = match read_bounded(path, cmd.max_bytes, "Lean source") {
            Ok(b) => b,
            Err(e) => return docs_error(e.class(), &e.to_string(), e.exit_code(), cmd.json),
        };
        let source = match std::str::from_utf8(&bytes) {
            Ok(s) => s.to_owned(),
            Err(_) => {
                return docs_error(
                    "input",
                    &format!("{} is not valid UTF-8", path.display()),
                    1,
                    cmd.json,
                );
            }
        };
        let limits = EngineExecutionLimits::for_stack_bytes(SOURCE_RUN_KERNEL_STACK_BYTES);
        let outcome = Engine::from_environment(Environment::new())
            .execute_source_commands_with_checks(source.as_bytes(), &KVMap::new(), limits);
        let exec = match outcome {
            Ok(Outcome::Complete(exec)) => exec,
            Ok(Outcome::Inconclusive(inc)) => {
                return docs_error(
                    "inconclusive",
                    &format!("{}: {inc:?}", path.display()),
                    3,
                    cmd.json,
                );
            }
            Ok(Outcome::InternalFault(fault)) => {
                return docs_error(
                    "internal-fault",
                    &format!("{}: {fault:?}", path.display()),
                    4,
                    cmd.json,
                );
            }
            Err(err) => {
                return docs_error(
                    "check-rejected",
                    &format!("{}: {err}", path.display()),
                    1,
                    cmd.json,
                );
            }
        };

        let root = exec.batch.result_logical_root.0.0;
        let mod_name = unique_module_name_from_path(path, idx, &mut seen_modules);
        let mod_name_str = mod_name.to_display_string();
        site_root_hasher.update(&(mod_name_str.len() as u64).to_le_bytes());
        site_root_hasher.update(mod_name_str.as_bytes());
        site_root_hasher.update(&root);

        let mut decls = Vec::new();
        for (name, info) in exec.batch.engine.environment().constants() {
            decls.push((name.clone(), info.kind_name()));
        }
        total_declarations += decls.len();
        checked_modules.push(CheckedDocModule {
            name: mod_name,
            source,
            root,
            decls,
        });
    }

    let site_root = if checked_modules.len() == 1 {
        checked_modules[0].root
    } else {
        site_root_hasher.finalize().0
    };

    let limits = FolioLimits::default();
    let mut site = FolioSite::new(cmd.title.clone(), site_root);

    for CheckedDocModule {
        name: mod_name,
        source,
        root,
        decls,
    } in &checked_modules
    {
        let mut overview_blocks = Vec::new();
        let docstrings = extract_module_docstrings(source);
        if docstrings.is_empty() {
            overview_blocks.push(DocBlock::Prose(format!(
                "Kernel-checked module `{}` with {} admitted declaration(s).",
                mod_name.to_display_string(),
                decls.len(),
            )));
        } else {
            for doc in docstrings {
                overview_blocks.push(DocBlock::Prose(doc));
            }
        }
        overview_blocks.push(DocBlock::SourceExcerpt {
            code: source.clone(),
            receipt: Some(*root),
        });

        let mut sections = vec![DocSection {
            heading: "Overview".to_owned(),
            blocks: overview_blocks,
        }];

        if !decls.is_empty() {
            let mut decl_blocks = Vec::new();
            let graph_nodes: Vec<Name> = decls
                .iter()
                .take(limits.max_graph_nodes)
                .map(|(n, _)| n.clone())
                .collect();
            decl_blocks.push(DocBlock::Graph {
                kind: DocGraphKind::Dependency,
                nodes: graph_nodes,
            });
            for (dname, kind_label) in decls {
                decl_blocks.push(DocBlock::CrossRef {
                    target: dname.clone(),
                    label: format!("{kind_label} {}", dname.to_display_string()),
                });
            }
            sections.push(DocSection {
                heading: "Declarations".to_owned(),
                blocks: decl_blocks,
            });
        }

        let mod_page = DocPage {
            name: mod_name.clone(),
            kind: DocPageKind::Module,
            logical_root: *root,
            stale: false,
            sections,
        };
        if let Err(e) = site.add_page(mod_page, limits) {
            return folio_err_to_output(e, cmd.json);
        }

        for (dname, kind_label) in decls {
            if !seen_decls.insert(dname.clone()) {
                continue;
            }
            let decl_page = DocPage {
                name: dname.clone(),
                kind: DocPageKind::Declaration,
                logical_root: *root,
                stale: false,
                sections: vec![DocSection {
                    heading: "Declaration".to_owned(),
                    blocks: vec![
                        DocBlock::Prose(format!(
                            "Kernel-checked `{kind_label}` declaration `{}` from module `{}`.",
                            dname.to_display_string(),
                            mod_name.to_display_string(),
                        )),
                        DocBlock::CrossRef {
                            target: mod_name.clone(),
                            label: format!("Module {}", mod_name.to_display_string()),
                        },
                    ],
                }],
            };
            if let Err(e) = site.add_page(decl_page, limits) {
                return folio_err_to_output(e, cmd.json);
            }
        }
    }

    if let Err(e) = site.validate_cross_refs(&BTreeSet::new()) {
        return folio_err_to_output(e, cmd.json);
    }

    let config = RenderConfig {
        format: cmd.format,
        output_dir: cmd.output_dir.clone(),
        include_graphs: cmd.include_graphs,
        include_source: cmd.include_source,
        incremental: cmd.incremental,
    };
    let mut cache = if cmd.incremental {
        seed_cache_from_manifest(&cmd.output_dir, cmd.max_bytes)
    } else {
        FolioBuildCache::default()
    };
    let mut never_cancel = || false;
    let outcome = match render_site(&site, &config, &mut cache, limits, &mut never_cancel) {
        Ok(o) => o,
        Err(e) => return folio_err_to_output(e, cmd.json),
    };

    if cmd.json {
        let out = format!(
            "{{\"schema\":{},\"outcome\":\"rendered\",\"format\":{},\"outputDir\":{},\"logicalRoot\":{},\"modules\":{},\"declarations\":{},\"pagesRendered\":{},\"pagesSkipped\":{},\"pagesStale\":{}}}\n",
            json_string(DOCS_SCHEMA),
            json_string(&cmd.format.to_string()),
            json_string(&outcome.output_dir.display().to_string()),
            json_string(&hex_32(&site_root)),
            checked_modules.len(),
            total_declarations,
            outcome.pages_rendered,
            outcome.pages_skipped,
            outcome.pages_stale,
        );
        MultiplexerOutput::success(out)
    } else {
        MultiplexerOutput::success(format!(
            "fln docs: rendered {} page(s) ({} skipped, {} stale) in {} ({}, {} module(s), {} declaration(s), root={})\n",
            outcome.pages_rendered,
            outcome.pages_skipped,
            outcome.pages_stale,
            outcome.output_dir.display(),
            cmd.format,
            checked_modules.len(),
            total_declarations,
            hex_32(&site_root),
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_rejects_zero_max_bytes_and_allows_file_named_help() {
        let err = parse(vec![
            OsString::from("--max-bytes"),
            OsString::from("0"),
            OsString::from("A.lean"),
        ])
        .expect_err("zero --max-bytes must be refused");
        assert!(err.0.contains("positive"), "{err:?}");

        let cmd = parse(vec![OsString::from("help")]).expect("bare `help` is a file path");
        assert!(!cmd.help);
        assert_eq!(cmd.files, vec![PathBuf::from("help")]);
    }

    #[test]
    fn extract_module_docstrings_ignores_strings_line_comments_and_non_doc_blocks() {
        let source = concat!(
            "-- /-! commented out -/\n",
            "def quoteChar : Char := '\"'\n",
            "def rawZero : String := r\"trailing \\\"\n",
            "def rawStr : String := r#\"trailing \\\" /-! fake in raw string -/\"#\n",
            "def x' : String := \"escaped \\\" /-! fake in string -/\"\n",
            "/- regular block /-! nested non-doc -/ end -/\n",
            "/-! Real docstring /- nested note -/ tail -/\n",
        );
        let docs = extract_module_docstrings(source);
        assert_eq!(docs, vec!["Real docstring /- nested note -/ tail"]);
    }

    #[test]
    fn unique_module_name_disambiguates_colliding_stems_deterministically() {
        let mut seen = BTreeSet::new();
        let a = unique_module_name_from_path(Path::new("dir1/Mod.lean"), 0, &mut seen);
        let b = unique_module_name_from_path(Path::new("dir2/Mod.lean"), 1, &mut seen);
        let c = unique_module_name_from_path(Path::new("dir2/Mod.lean"), 2, &mut seen);
        assert_eq!(a.to_display_string(), "Mod");
        assert_eq!(b.to_display_string(), "dir2.Mod");
        assert_eq!(c.to_display_string(), "Mod_2");
    }
}
