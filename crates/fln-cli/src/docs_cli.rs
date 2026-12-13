//! Real `fln docs` CLI backed by `fln_doc` (Folio receipt-bound native HTML/PDF
//! documentation renderer, plan §16.2) and the checked module pipeline
//! (`source_check::checked_module`).

use crate::source_check::checked_module::{
    self, CheckedModuleError, CheckedModuleOptions, CheckedModuleView, posture_label,
};
use crate::source_check::take_import_posture_option;
use crate::{
    MultiplexerOutput, OLEAN_CHECK_KERNEL_STACK_BYTES, SOURCE_RUN_DEFAULT_MAX_BYTES,
    SOURCE_RUN_KERNEL_STACK_BYTES, UsageError, default_import_jobs, read_bounded, take_jobs_option,
};
use fln::source_check::modules::reuse::ImportPosture;
use fln_core::name::Name;
use fln_doc::{
    DocBlock, DocGraphKind, DocPage, DocPageKind, DocSection, FolioBuildCache, FolioError,
    FolioLimits, FolioSite, OutputFormat, RenderConfig, hex_32, render_site,
    verify_cached_page_digest,
};
use fln_hash::domain::{Domain, DomainHasher};
use fln_server::json_string;
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};

const DOCS_SCHEMA: &str = "fln.docs/1";
const DEFAULT_OUT_DIR: &str = ".fln-docs";

pub(crate) const DOCS_USAGE: &str = concat!(
    "Usage:\n",
    "  fln docs [--out DIR] [--format html|pdf|both] [--title TITLE] [--incremental] [--no-graphs] [--no-source] [--import-posture recheck|reuse-verified] [--jobs N] [--max-bytes BYTES] [--json] FILE...\n",
    "\n",
    "Checks each Lean source module and its explicit import closure through the admission-only\n",
    "checked module pipeline (without executing `#eval`), then renders receipt-bound native HTML\n",
    "and/or PDF 1.4 documentation via Folio (fln-doc, plan §16.2).\n",
    "Refuses to emit or update documentation if any input fails checking.\n",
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
    pub(crate) import_posture: ImportPosture,
    pub(crate) jobs: NonZeroUsize,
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
    let (arguments, jobs_opt) = take_jobs_option(arguments)?;
    let (arguments, import_posture) = take_import_posture_option(arguments)?;
    let jobs = jobs_opt.unwrap_or_else(default_import_jobs);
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
                import_posture,
                jobs,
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
        import_posture,
        jobs,
        max_bytes,
        json,
    })
}

fn docs_error(class: &str, detail: &str, code: u8, json: bool) -> MultiplexerOutput {
    if json {
        let incomplete = matches!(class, "resource" | "inconclusive" | "cancelled" | "io");
        let out = format!(
            "{{\"schema\":{},\"outcome\":\"failed\",\"class\":{},\"incomplete\":{incomplete},\"detail\":{}}}\n",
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

fn docs_checked_error(err: &CheckedModuleError, json: bool) -> MultiplexerOutput {
    if json {
        let out = format!(
            "{{\"schema\":{},\"outcome\":\"failed\",\"class\":{},\"diagnosticClass\":{},\"authoritative\":{},\"incomplete\":{},\"detail\":{}}}\n",
            json_string(DOCS_SCHEMA),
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
            format!("fln docs: {}: {}\n", err.consumer_class, err.detail),
            err.exit_code,
        )
    }
}

fn folio_err_to_output(err: FolioError, json: bool) -> MultiplexerOutput {
    let (class, code) = match err {
        FolioError::Inconclusive(_) => ("inconclusive", 3),
        FolioError::DuplicatePage { .. } => ("duplicate-page", 1),
        FolioError::DanglingCrossRef { .. } => ("dangling-xref", 1),
        FolioError::UnsafeOutputPath(_) => ("unsafe-output-path", 2),
        FolioError::Io(_) => ("io", 2),
    };
    docs_error(class, &err.to_string(), code, json)
}

fn unique_module_name_from_identity(
    preferred: &Name,
    path: &Path,
    index: usize,
    seen_modules: &mut BTreeSet<Name>,
) -> Name {
    if !preferred.is_anonymous()
        && preferred.to_display_string() != "__document"
        && seen_modules.insert(preferred.clone())
    {
        return preferred.clone();
    }
    unique_module_name_from_path(path, index, seen_modules)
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

fn seed_cache_from_manifest(
    output_dir: &Path,
    format: OutputFormat,
    max_bytes: usize,
) -> FolioBuildCache {
    let mut cache = FolioBuildCache::default();
    let manifest_path = output_dir.join("folio-manifest.json");
    let cap = max_bytes.min(16 * 1024 * 1024);
    let Ok(bytes) = read_bounded(&manifest_path, cap, "folio manifest") else {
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
        let Some(digest) = parse_hex32(&hex) else {
            continue;
        };
        if verify_cached_page_digest(output_dir, &slug, format, &digest, cap) {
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
        .stack_size(OLEAN_CHECK_KERNEL_STACK_BYTES.max(SOURCE_RUN_KERNEL_STACK_BYTES))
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
    page_name: Name,
    view: CheckedModuleView,
}

fn run_inner(cmd: DocsCommand) -> MultiplexerOutput {
    let mut checked_modules: Vec<CheckedDocModule> = Vec::new();
    let mut site_root_hasher = DomainHasher::new(Domain::LogicalRoot);
    let mut seen_modules: BTreeSet<Name> = BTreeSet::new();
    let mut total_declarations = 0usize;

    let check_opts = CheckedModuleOptions {
        max_bytes: cmd.max_bytes,
        jobs: cmd.jobs,
        posture: cmd.import_posture,
        cancellation: None,
    };

    for (idx, path) in cmd.files.iter().enumerate() {
        let view = match checked_module::check_file(path, check_opts) {
            Ok(view) => view,
            Err(err) => return docs_checked_error(&err, cmd.json),
        };
        let page_name = unique_module_name_from_identity(
            &view.identity.module_name,
            path,
            idx,
            &mut seen_modules,
        );
        let mod_name_str = page_name.to_display_string();
        let root = view.logical_root_bytes();
        site_root_hasher.update(&(mod_name_str.len() as u64).to_le_bytes());
        site_root_hasher.update(mod_name_str.as_bytes());
        site_root_hasher.update(&root);
        site_root_hasher.update(&view.import_closure_digest);
        total_declarations += view.declarations.len();
        checked_modules.push(CheckedDocModule { page_name, view });
    }

    // Count declaration display names across modules so equal names in isolated
    // roots never collide or silently drop pages.
    let mut decl_name_counts: BTreeMap<Name, usize> = BTreeMap::new();
    for module in &checked_modules {
        let mut per_mod_seen = BTreeSet::new();
        for decl in &module.view.declarations {
            if per_mod_seen.insert(decl.display_name.clone()) {
                *decl_name_counts
                    .entry(decl.display_name.clone())
                    .or_insert(0) += 1;
            }
        }
    }

    let site_root = if checked_modules.len() == 1 {
        checked_modules[0].view.logical_root_bytes()
    } else {
        site_root_hasher.finalize().0
    };

    let limits = FolioLimits::default();
    let mut site = FolioSite::new(cmd.title.clone(), site_root);
    let mut seen_decl_pages: BTreeSet<Name> = BTreeSet::new();

    for CheckedDocModule {
        page_name: mod_name,
        view,
    } in &checked_modules
    {
        let root = view.logical_root_bytes();
        let mut overview_blocks = Vec::new();
        if view.module_docstrings.is_empty() {
            overview_blocks.push(DocBlock::Prose(format!(
                "Kernel-checked module `{}` with {} admitted declaration(s).",
                mod_name.to_display_string(),
                view.declarations.len(),
            )));
        } else {
            for doc in &view.module_docstrings {
                overview_blocks.push(DocBlock::Prose(doc.clone()));
            }
        }
        if !view.declared_imports.is_empty() {
            let imports_list: Vec<String> = view
                .declared_imports
                .iter()
                .map(Name::to_display_string)
                .collect();
            overview_blocks.push(DocBlock::Prose(format!(
                "Imports: {} (posture: {}, closure digest: {}).",
                imports_list.join(", "),
                view.posture_label(),
                hex_32(&view.import_closure_digest),
            )));
        }
        overview_blocks.push(DocBlock::SourceExcerpt {
            code: view.source.clone(),
            receipt: Some(root),
        });

        let mut sections = vec![DocSection {
            heading: "Overview".to_owned(),
            blocks: overview_blocks,
        }];

        // Resolve page names for this module's own declarations.
        let mut page_targets: Vec<(Name, usize)> = Vec::with_capacity(view.declarations.len());
        let mut per_mod_decl_pages: BTreeSet<Name> = BTreeSet::new();
        for (decl_idx, decl) in view.declarations.iter().enumerate() {
            let collides_across_modules = decl_name_counts
                .get(&decl.display_name)
                .copied()
                .unwrap_or(0)
                > 1;
            let base_target = if collides_across_modules {
                mod_name.append_core(&decl.display_name)
            } else {
                decl.display_name.clone()
            };
            let target = if per_mod_decl_pages.insert(base_target.clone()) {
                base_target
            } else {
                decl.admitted_name.clone()
            };
            page_targets.push((target, decl_idx));
        }

        if !view.declarations.is_empty() {
            let mut decl_blocks = Vec::new();
            let graph_nodes: Vec<Name> = page_targets
                .iter()
                .take(limits.max_graph_nodes)
                .map(|(target, _)| target.clone())
                .collect();
            decl_blocks.push(DocBlock::Graph {
                kind: DocGraphKind::Dependency,
                nodes: graph_nodes,
            });
            for (target, decl_idx) in &page_targets {
                let decl = &view.declarations[*decl_idx];
                let vis = if decl.is_private { "private " } else { "" };
                decl_blocks.push(DocBlock::CrossRef {
                    target: target.clone(),
                    label: format!(
                        "{vis}{} {}",
                        decl.info.kind_name(),
                        decl.display_name.to_display_string()
                    ),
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
            logical_root: root,
            stale: false,
            sections,
        };
        if let Err(e) = site.add_page(mod_page, limits) {
            return folio_err_to_output(e, cmd.json);
        }

        for (target, decl_idx) in &page_targets {
            if !seen_decl_pages.insert(target.clone()) {
                continue;
            }
            let decl = &view.declarations[*decl_idx];
            let kind_label = decl.info.kind_name();
            let visibility = if decl.is_private { "private" } else { "public" };
            let mut blocks = Vec::new();
            if let Some(doc) = &decl.docstring {
                blocks.push(DocBlock::Prose(doc.clone()));
            }
            let span_note = decl.origin.as_ref().map_or_else(String::new, |origin| {
                format!(
                    " Source span: bytes {}..{} (line {}:{}, identifier {}..{}).",
                    origin.range.start,
                    origin.range.end,
                    origin.start_pos.line,
                    origin.start_pos.column,
                    origin.selection_range.start,
                    origin.selection_range.end,
                )
            });
            blocks.push(DocBlock::Prose(format!(
                "Kernel-checked {visibility} `{kind_label}` declaration `{}` from module `{}`.{span_note}",
                decl.display_name.to_display_string(),
                mod_name.to_display_string(),
            )));
            if let Some(origin) = &decl.origin
                && let Some(excerpt) = view.source.get(origin.range.clone())
            {
                blocks.push(DocBlock::SourceExcerpt {
                    code: excerpt.to_owned(),
                    receipt: Some(root),
                });
            }
            blocks.push(DocBlock::CrossRef {
                target: mod_name.clone(),
                label: format!("Module {}", mod_name.to_display_string()),
            });
            let decl_page = DocPage {
                name: target.clone(),
                kind: DocPageKind::Declaration,
                logical_root: root,
                stale: false,
                sections: vec![DocSection {
                    heading: "Declaration".to_owned(),
                    blocks,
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
        seed_cache_from_manifest(&cmd.output_dir, cmd.format, cmd.max_bytes)
    } else {
        FolioBuildCache::default()
    };
    let mut never_cancel = || false;
    let outcome = match render_site(&site, &config, &mut cache, limits, &mut never_cancel) {
        Ok(o) => o,
        Err(e) => return folio_err_to_output(e, cmd.json),
    };

    if cmd.json {
        let module_details: Vec<String> = checked_modules
            .iter()
            .map(|m| {
                let imports_json: Vec<String> = m
                    .view
                    .declared_imports
                    .iter()
                    .map(|imp| json_string(&imp.to_display_string()))
                    .collect();
                let decls_json: Vec<String> = m
                    .view
                    .declarations
                    .iter()
                    .map(|d| {
                        let doc_json = d
                            .docstring
                            .as_deref()
                            .map_or_else(|| "null".to_owned(), json_string);
                        let span_json = d.origin.as_ref().map_or_else(
                            || "null".to_owned(),
                            |o| {
                                format!(
                                    "{{\"start\":{},\"end\":{},\"selectionStart\":{},\"selectionEnd\":{},\"startLine\":{},\"startCol\":{},\"endLine\":{},\"endCol\":{}}}",
                                    o.range.start,
                                    o.range.end,
                                    o.selection_range.start,
                                    o.selection_range.end,
                                    o.start_pos.line,
                                    o.start_pos.column,
                                    o.end_pos.line,
                                    o.end_pos.column,
                                )
                            },
                        );
                        format!(
                            "{{\"name\":{},\"admittedName\":{},\"kind\":{},\"isPrivate\":{},\"docstring\":{doc_json},\"span\":{span_json}}}",
                            json_string(&d.display_name.to_display_string()),
                            json_string(&d.admitted_name.to_display_string()),
                            json_string(d.info.kind_name()),
                            d.is_private,
                        )
                    })
                    .collect();
                let local_deps_json: Vec<String> = m
                    .view
                    .local_dependencies
                    .iter()
                    .map(|dep| json_string(&dep.to_display_string()))
                    .collect();
                let ext_roots_json: Vec<String> = m
                    .view
                    .external_import_roots
                    .iter()
                    .map(|dep| json_string(&dep.to_display_string()))
                    .collect();
                let posture_report_json = m
                    .view
                    .import_posture_report
                    .as_ref()
                    .map_or_else(String::new, |report| {
                        format!(",{}", crate::source_check::posture_json(report))
                    });
                format!(
                    "{{\"module\":{},\"pageName\":{},\"source\":{},\"seed\":{},\"prelude\":{},\"posture\":{},\"logicalRoot\":{},\"importedLogicalRoot\":{},\"importClosureDigest\":{},\"sourceBytes\":{},\"imports\":[{}],\"localDependencies\":[{}],\"externalImports\":[{}]{posture_report_json},\"declarations\":[{}]}}",
                    json_string(&m.view.identity.module_name.to_display_string()),
                    json_string(&m.page_name.to_display_string()),
                    json_string(&m.view.origin_label),
                    json_string(m.view.seed_label()),
                    m.view.prelude,
                    json_string(m.view.posture_label()),
                    json_string(&m.view.logical_root.0.to_hex()),
                    json_string(&m.view.imported_logical_root.0.to_hex()),
                    json_string(&hex_32(&m.view.import_closure_digest)),
                    m.view.total_source_bytes,
                    imports_json.join(","),
                    local_deps_json.join(","),
                    ext_roots_json.join(","),
                    decls_json.join(","),
                )
            })
            .collect();
        let out = format!(
            "{{\"schema\":{},\"outcome\":\"rendered\",\"format\":{},\"outputDir\":{},\"logicalRoot\":{},\"importPosture\":{},\"modules\":{},\"declarations\":{},\"pagesRendered\":{},\"pagesSkipped\":{},\"pagesStale\":{},\"moduleDetails\":[{}]}}\n",
            json_string(DOCS_SCHEMA),
            json_string(&cmd.format.to_string()),
            json_string(&outcome.output_dir.display().to_string()),
            json_string(&hex_32(&site_root)),
            json_string(posture_label(cmd.import_posture)),
            checked_modules.len(),
            total_declarations,
            outcome.pages_rendered,
            outcome.pages_skipped,
            outcome.pages_stale,
            module_details.join(","),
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
        let docs = checked_module::extract_module_docstrings(source);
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
