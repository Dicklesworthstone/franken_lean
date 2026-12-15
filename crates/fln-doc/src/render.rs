//! §16.2 — Offline deterministic HTML renderer (embedded CSS, Lean syntax
//! highlighting, TeX-math rendering, accessible SVG dependency/instance graphs),
//! self-contained PDF 1.4 writer, and crash-safe atomic incremental site publisher.

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::fs::{self, File, OpenOptions};
use std::io::{Read as _, Write as _};
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};

use fln_core::name::Name;

use crate::model::{
    FolioBuildCache, FolioError, FolioInconclusive, FolioLimits, FolioSite, hex_32, page_name,
    sha256, slug_for_page,
};
use crate::{DocBlock, DocGraphKind, DocPage, OutputFormat, RenderConfig, RenderOutcome};

const EMBEDDED_CSS: &str = "body{font-family:system-ui,-apple-system,sans-serif;max-width:60rem;margin:2rem auto;padding:0 1.25rem;line-height:1.55;color:#1b1f23;background:#fff}header{border-bottom:1px solid #d0d7de;padding-bottom:1rem;margin-bottom:1.5rem}.fln-badge{display:inline-block;padding:.15rem .5rem;border-radius:4px;font-size:.8rem;font-weight:600}.fln-verified{background:#dafbe1;color:#116329}.fln-provisional{background:#fff8c5;color:#6f4200}.fln-stale{background:#ffebe9;color:#a40e26;border:1px solid #cf222e;padding:.75rem;border-radius:6px;margin:1rem 0}pre.fln-code{background:#f6f8fa;padding:.85rem;border-radius:6px;overflow-x:auto;font-family:ui-monospace,SFMono-Regular,monospace;font-size:.9rem}.kw{color:#cf222e;font-weight:600}.cm{color:#6e7781;font-style:italic}.st{color:#0a3069}.nm{color:#0550ae}.fln-math-display{display:block;text-align:center;margin:1rem 0;font-size:1.1rem}.fln-math-inline{font-family:Georgia,serif}svg.fln-graph{border:1px solid #d0d7de;border-radius:6px;background:#fafbfc;max-width:100%}a.fln-xref{color:#0969da;text-decoration:none}a.fln-xref:hover{text-decoration:underline}";

/// Render a single [`DocPage`] into a self-contained, offline, accessible HTML5
/// document bound to `page.logical_root` and every excerpt's receipt digest.
pub fn render_page_html(
    page: &DocPage,
    site: Option<&FolioSite>,
    config: &RenderConfig,
    limits: FolioLimits,
) -> Result<String, FolioError> {
    let title = page_name(&page.name);
    let root_hex = hex_32(&page.logical_root);
    let freshness = if page.stale { "stale" } else { "fresh" };

    let mut out = String::with_capacity(2048);
    out.push_str("<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n");
    out.push_str("<meta name=\"viewport\" content=\"width=device-width,initial-scale=1\">\n");
    let _ = writeln!(
        out,
        "<meta name=\"fln-logical-root\" content=\"{root_hex}\">"
    );
    let _ = writeln!(out, "<meta name=\"fln-freshness\" content=\"{freshness}\">");
    let _ = writeln!(out, "<title>{} — Folio</title>", html_escape(&title));
    let _ = writeln!(out, "<style>{EMBEDDED_CSS}</style>");
    out.push_str("</head>\n<body>\n<header>\n");
    let _ = writeln!(
        out,
        "<nav aria-label=\"Site navigation\"><a href=\"index.html\">Index</a> · <span>{}</span></nav>",
        html_escape(&page.kind.to_string())
    );
    let _ = writeln!(out, "<h1>{}</h1>", html_escape(&title));
    let _ = writeln!(
        out,
        "<p class=\"fln-meta\">Logical root: <code>{root_hex}</code> · Status: <span class=\"fln-badge {}\">{}</span></p>",
        if page.stale {
            "fln-provisional"
        } else {
            "fln-verified"
        },
        if page.stale { "stale" } else { "fresh" }
    );
    if page.stale {
        out.push_str("<div class=\"fln-stale\" role=\"alert\"><strong>STALE ARTIFACT:</strong> Source or receipts changed after this page was rendered; verification badges are downgraded until re-checked.</div>\n");
    }
    out.push_str("</header>\n<main>\n");

    for (sec_idx, section) in page.sections.iter().enumerate() {
        if out.len() > limits.max_bytes_per_page
            || out.len().saturating_add(section.heading.len()) > limits.max_bytes_per_page
        {
            return Err(FolioInconclusive::ByteLimit.into());
        }
        let _ = writeln!(
            out,
            "<section id=\"sec-{sec_idx}\">\n<h2>{}</h2>",
            html_escape(&section.heading)
        );
        for block in &section.blocks {
            if out.len() > limits.max_bytes_per_page {
                return Err(FolioInconclusive::ByteLimit.into());
            }
            match block {
                DocBlock::Prose(text) => {
                    if out.len().saturating_add(text.len() / 2) > limits.max_bytes_per_page {
                        return Err(FolioInconclusive::ByteLimit.into());
                    }
                    let _ = writeln!(out, "<p>{}</p>", render_prose_with_inline_math(text));
                }
                DocBlock::SourceExcerpt { code, receipt } => {
                    if !config.include_source {
                        continue;
                    }
                    if out.len().saturating_add(code.len()) > limits.max_bytes_per_page {
                        return Err(FolioInconclusive::ByteLimit.into());
                    }
                    let (badge_cls, badge_label, receipt_attr) = match (page.stale, receipt) {
                        (true, Some(r)) => (
                            "fln-provisional",
                            "stale-receipt (re-check required)",
                            format!(" data-receipt=\"{}\"", hex_32(r)),
                        ),
                        (true, None) => ("fln-provisional", "stale-unverified", String::new()),
                        (false, Some(r)) => (
                            "fln-verified",
                            "kernel-verified",
                            format!(" data-receipt=\"{}\"", hex_32(r)),
                        ),
                        (false, None) => ("fln-provisional", "unverified", String::new()),
                    };
                    let _ = writeln!(
                        out,
                        "<figure class=\"fln-excerpt\"{receipt_attr}><figcaption><span class=\"fln-badge {badge_cls}\">{badge_label}</span></figcaption><pre class=\"fln-code\"><code>{}</code></pre></figure>",
                        highlight_lean_html(code)
                    );
                }
                DocBlock::Math { tex, display } => {
                    if out.len().saturating_add(tex.len()) > limits.max_bytes_per_page {
                        return Err(FolioInconclusive::ByteLimit.into());
                    }
                    let rendered = render_tex_unicode(tex);
                    if *display {
                        let _ = writeln!(
                            out,
                            "<div class=\"fln-math-display\" data-tex=\"{}\" role=\"math\" aria-label=\"{}\">{}</div>",
                            html_escape(tex),
                            html_escape(tex),
                            html_escape(&rendered)
                        );
                    } else {
                        let _ = writeln!(
                            out,
                            "<span class=\"fln-math-inline\" data-tex=\"{}\" role=\"math\">{}</span>",
                            html_escape(tex),
                            html_escape(&rendered)
                        );
                    }
                }
                DocBlock::Graph { kind, nodes } => {
                    if !config.include_graphs {
                        continue;
                    }
                    if nodes.len() > limits.max_graph_nodes {
                        return Err(FolioInconclusive::GraphLimit.into());
                    }
                    out.push_str(&render_graph_svg(*kind, nodes));
                    out.push('\n');
                }
                DocBlock::CrossRef { target, label } | DocBlock::PageRef { target, label, .. } => {
                    let href = if let DocBlock::PageRef { kind, .. } = block {
                        format!("{}.html", slug_for_page(*kind, target))
                    } else {
                        site.and_then(|s| s.resolve_html_href(target))
                            .unwrap_or_else(|| {
                                format!(
                                    "{}.html",
                                    slug_for_page(crate::DocPageKind::Declaration, target)
                                )
                            })
                    };
                    let _ = writeln!(
                        out,
                        "<p><a class=\"fln-xref\" href=\"{}\" data-target=\"{}\">{}</a></p>",
                        html_escape(&href),
                        html_escape(&page_name(target)),
                        html_escape(label)
                    );
                }
            }
        }
        out.push_str("</section>\n");
    }

    out.push_str("</main>\n</body>\n</html>\n");
    if out.len() > limits.max_bytes_per_page {
        return Err(FolioInconclusive::ByteLimit.into());
    }
    Ok(out)
}

/// Render a single [`DocPage`] into a valid, self-contained, byte-deterministic
/// **PDF 1.4** document (zero external binaries/LaTeX).
pub fn render_page_pdf(
    page: &DocPage,
    config: &RenderConfig,
    limits: FolioLimits,
) -> Result<Vec<u8>, FolioError> {
    let mut lines: Vec<String> = Vec::new();
    let title = page_name(&page.name);
    let root_hex = hex_32(&page.logical_root);
    lines.push(format!("Folio ({}) - {title}", page.kind));
    lines.push(format!("Logical root: {root_hex}"));
    if page.stale {
        lines.push(
            "STATUS: STALE ARTIFACT (re-check required; verified badges downgraded)".to_owned(),
        );
    } else {
        lines.push("STATUS: FRESH (receipt-bound)".to_owned());
    }
    lines.push(String::new());

    let mut est_bytes = 512usize;
    for section in &page.sections {
        if est_bytes > limits.max_bytes_per_page
            || est_bytes.saturating_add(section.heading.len()) > limits.max_bytes_per_page
        {
            return Err(FolioInconclusive::ByteLimit.into());
        }
        push_pdf_line(
            &mut lines,
            &mut est_bytes,
            limits.max_bytes_per_page,
            format!("## {}", section.heading),
        )?;
        for block in &section.blocks {
            if est_bytes > limits.max_bytes_per_page {
                return Err(FolioInconclusive::ByteLimit.into());
            }
            match block {
                DocBlock::Prose(p) => {
                    push_wrapped_ascii_lines(
                        p,
                        "",
                        84,
                        &mut lines,
                        &mut est_bytes,
                        limits.max_bytes_per_page,
                    )?;
                }
                DocBlock::SourceExcerpt { code, receipt } => {
                    if !config.include_source {
                        continue;
                    }
                    let tag = match (page.stale, receipt) {
                        (true, Some(r)) => format!("[STALE receipt={}]", &hex_32(r)[..16]),
                        (true, None) => "[STALE unverified]".to_owned(),
                        (false, Some(r)) => format!("[VERIFIED receipt={}]", &hex_32(r)[..16]),
                        (false, None) => "[UNVERIFIED]".to_owned(),
                    };
                    push_pdf_line(&mut lines, &mut est_bytes, limits.max_bytes_per_page, tag)?;
                    for code_line in code.lines() {
                        push_wrapped_ascii_lines(
                            code_line,
                            "  ",
                            84,
                            &mut lines,
                            &mut est_bytes,
                            limits.max_bytes_per_page,
                        )?;
                    }
                }
                DocBlock::Math { tex, display } => {
                    let prefix = if *display {
                        "MATH[display]: "
                    } else {
                        "MATH: "
                    };
                    push_wrapped_ascii_lines(
                        tex,
                        prefix,
                        84,
                        &mut lines,
                        &mut est_bytes,
                        limits.max_bytes_per_page,
                    )?;
                }
                DocBlock::Graph { kind, nodes } => {
                    if !config.include_graphs {
                        continue;
                    }
                    if nodes.len() > limits.max_graph_nodes {
                        return Err(FolioInconclusive::GraphLimit.into());
                    }
                    let joined: Vec<String> = nodes.iter().map(page_name).collect();
                    push_wrapped_ascii_lines(
                        &joined.join(" -> "),
                        &format!("GRAPH[{kind}]: "),
                        84,
                        &mut lines,
                        &mut est_bytes,
                        limits.max_bytes_per_page,
                    )?;
                }
                DocBlock::CrossRef { target, label } | DocBlock::PageRef { target, label, .. } => {
                    push_wrapped_ascii_lines(
                        &format!("{label} -> {}", page_name(target)),
                        "REF: ",
                        84,
                        &mut lines,
                        &mut est_bytes,
                        limits.max_bytes_per_page,
                    )?;
                }
            }
        }
        push_pdf_line(
            &mut lines,
            &mut est_bytes,
            limits.max_bytes_per_page,
            String::new(),
        )?;
    }

    let pdf_bytes = build_minimal_pdf_1_4(&lines);
    if pdf_bytes.len() > limits.max_bytes_per_page {
        return Err(FolioInconclusive::ByteLimit.into());
    }
    Ok(pdf_bytes)
}

/// Publish a [`FolioSite`] with atomic replacement of each artifact. The manifest
/// is written last. Cancellation can leave a partially updated directory.
pub fn render_site(
    site: &FolioSite,
    config: &RenderConfig,
    cache: &mut FolioBuildCache,
    limits: FolioLimits,
    cancel: &mut dyn FnMut() -> bool,
) -> Result<RenderOutcome, FolioError> {
    if config.output_dir.as_os_str().is_empty() {
        return Err(FolioError::UnsafeOutputPath(
            "output_dir must not be empty".to_owned(),
        ));
    }
    fs::create_dir_all(&config.output_dir).map_err(|e| FolioError::Io(e.to_string()))?;

    let mut pages_rendered = 0u64;
    let mut pages_skipped = 0u64;
    let mut pages_stale = 0u64;
    let mut manifest_rows: Vec<(String, String, bool, String)> = Vec::new();

    // Check every filename before writing the first artifact. Even different
    // names can share a shortened digest on a case-insensitive filesystem.
    let mut filenames = BTreeSet::new();
    let mut pages = Vec::new();
    for page in site.pages() {
        if cancel() {
            return Err(FolioInconclusive::Cancelled.into());
        }
        if pages.len() as u64 >= limits.max_steps {
            return Err(FolioInconclusive::StepLimit.into());
        }
        if pages.len() >= limits.max_pages {
            return Err(FolioInconclusive::PageLimit.into());
        }
        let slug = slug_for_page(page.kind, &page.name);
        if !filenames.insert(slug.to_ascii_lowercase()) {
            return Err(FolioError::UnsafeOutputPath(format!(
                "duplicate output stem {slug}"
            )));
        }
        pages.push((page, slug));
    }
    drop(filenames);

    for (page, slug) in pages {
        if cancel() {
            return Err(FolioInconclusive::Cancelled.into());
        }
        if page.stale {
            pages_stale += 1;
        }

        let html_bytes = match config.format {
            OutputFormat::Html | OutputFormat::Both => {
                Some(render_page_html(page, Some(site), config, limits)?.into_bytes())
            }
            OutputFormat::Pdf => None,
        };
        let pdf_bytes = match config.format {
            OutputFormat::Pdf | OutputFormat::Both => Some(render_page_pdf(page, config, limits)?),
            OutputFormat::Html => None,
        };

        // Combined content digest covers rendered HTML/PDF bytes + freshness + format.
        let page_digest =
            page_artifact_digest(page.stale, html_bytes.as_deref(), pdf_bytes.as_deref());

        let html_path = config.output_dir.join(format!("{slug}.html"));
        let pdf_path = config.output_dir.join(format!("{slug}.pdf"));
        let is_cached = config.incremental
            && !page.stale
            && cache.rendered_digests.get(&slug) == Some(&page_digest)
            && verify_cached_page_digest(
                &config.output_dir,
                &slug,
                config.format,
                &page_digest,
                limits.max_bytes_per_page,
            );

        if is_cached {
            pages_skipped += 1;
        } else {
            if let Some(ref h) = html_bytes {
                atomic_write_artifact(&html_path, h)?;
            }
            if let Some(ref p) = pdf_bytes {
                atomic_write_artifact(&pdf_path, p)?;
            }
            cache.rendered_digests.insert(slug.clone(), page_digest);
            pages_rendered += 1;
        }

        manifest_rows.push((
            slug,
            page_name(&page.name),
            page.stale,
            hex_32(&page_digest),
        ));
    }

    // Write site index.html when HTML output is enabled.
    if matches!(config.format, OutputFormat::Html | OutputFormat::Both) {
        let index_html = render_index_html(site, &manifest_rows);
        atomic_write_artifact(&config.output_dir.join("index.html"), index_html.as_bytes())?;
    }

    // Write deterministic receipt-bound manifest JSON.
    let manifest_json = render_manifest_json(site, &manifest_rows);
    atomic_write_artifact(
        &config.output_dir.join("folio-manifest.json"),
        manifest_json.as_bytes(),
    )?;

    Ok(RenderOutcome {
        pages_rendered,
        pages_skipped,
        pages_stale,
        output_dir: config.output_dir.clone(),
    })
}

fn page_artifact_digest(stale: bool, html: Option<&[u8]>, pdf: Option<&[u8]>) -> [u8; 32] {
    let mut digest_buf = Vec::new();
    digest_buf.push(u8::from(stale));
    if let Some(h) = html {
        digest_buf.extend_from_slice(&(h.len() as u64).to_le_bytes());
        digest_buf.extend_from_slice(h);
    }
    if let Some(p) = pdf {
        digest_buf.extend_from_slice(&(p.len() as u64).to_le_bytes());
        digest_buf.extend_from_slice(p);
    }
    sha256(&digest_buf)
}

/// Verify that the on-disk rendered artifacts for `slug` exist, fit within
/// `max_bytes` each, and hash to `expected` under `format` (with `stale = false`).
/// Rejects stale, truncated, or tampered on-disk files even if the manifest was left untouched.
pub fn verify_cached_page_digest(
    output_dir: &Path,
    slug: &str,
    format: OutputFormat,
    expected: &[u8; 32],
    max_bytes: usize,
) -> bool {
    if slug.is_empty()
        || slug.contains(['/', '\\'])
        || slug.contains("..")
        || slug.bytes().any(|b| b == 0)
    {
        return false;
    }
    let read_capped = |path: &Path| -> Option<Vec<u8>> {
        let meta = fs::symlink_metadata(path).ok()?;
        if meta.file_type().is_symlink() || !meta.is_file() || meta.len() > max_bytes as u64 {
            return None;
        }
        let mut bytes = Vec::new();
        File::open(path)
            .ok()?
            .take((max_bytes as u64).saturating_add(1))
            .read_to_end(&mut bytes)
            .ok()?;
        (bytes.len() <= max_bytes).then_some(bytes)
    };
    let html = match format {
        OutputFormat::Html | OutputFormat::Both => {
            let Some(bytes) = read_capped(&output_dir.join(format!("{slug}.html"))) else {
                return false;
            };
            Some(bytes)
        }
        OutputFormat::Pdf => None,
    };
    let pdf = match format {
        OutputFormat::Pdf | OutputFormat::Both => {
            let Some(bytes) = read_capped(&output_dir.join(format!("{slug}.pdf"))) else {
                return false;
            };
            Some(bytes)
        }
        OutputFormat::Html => None,
    };
    &page_artifact_digest(false, html.as_deref(), pdf.as_deref()) == expected
}

fn render_index_html(site: &FolioSite, rows: &[(String, String, bool, String)]) -> String {
    let root_hex = hex_32(&site.current_logical_root);
    let mut out = String::new();
    out.push_str("<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n");
    let _ = writeln!(
        out,
        "<meta name=\"fln-logical-root\" content=\"{root_hex}\">"
    );
    let _ = writeln!(out, "<title>{}</title>", html_escape(&site.title));
    let _ = writeln!(out, "<style>{EMBEDDED_CSS}</style>");
    out.push_str("</head>\n<body>\n<header>\n");
    let _ = writeln!(out, "<h1>{}</h1>", html_escape(&site.title));
    let _ = writeln!(out, "<p>Logical root: <code>{root_hex}</code></p>");
    out.push_str("</header>\n<main>\n<ul>\n");
    for (slug, name, stale, _) in rows {
        let badge = if *stale { " [stale]" } else { "" };
        let _ = writeln!(
            out,
            "<li><a class=\"fln-xref\" href=\"{slug}.html\">{}</a>{badge}</li>",
            html_escape(name)
        );
    }
    out.push_str("</ul>\n</main>\n</body>\n</html>\n");
    out
}

fn render_manifest_json(site: &FolioSite, rows: &[(String, String, bool, String)]) -> String {
    let mut out = String::new();
    out.push_str("{\n");
    out.push_str("  \"schema\": \"fln.folio.manifest/1\",\n");
    let _ = writeln!(out, "  \"title\": \"{}\",", json_escape(&site.title));
    let _ = writeln!(
        out,
        "  \"logical_root\": \"{}\",",
        hex_32(&site.current_logical_root)
    );
    out.push_str("  \"pages\": [\n");
    for (idx, (slug, name, stale, digest)) in rows.iter().enumerate() {
        let comma = if idx + 1 < rows.len() { "," } else { "" };
        let _ = writeln!(
            out,
            "    {{\"slug\":\"{}\",\"name\":\"{}\",\"stale\":{},\"sha256\":\"{}\"}}{comma}",
            json_escape(slug),
            json_escape(name),
            stale,
            digest
        );
    }
    out.push_str("  ]\n}\n");
    out
}

/// Deterministic accessible SVG dependency/instance/typeclass graph renderer.
pub fn render_graph_svg(kind: DocGraphKind, nodes: &[Name]) -> String {
    let node_w = 180usize;
    let node_h = 34usize;
    let gap_x = 36usize;
    let cols = 3usize;
    let rows = nodes.len().div_ceil(cols).max(1);
    let width = (cols * node_w + (cols + 1) * gap_x).max(320);
    let height = rows * (node_h + 24) + 56;

    let mut out = String::new();
    let _ = writeln!(
        out,
        "<svg class=\"fln-graph\" xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 {width} {height}\" role=\"img\" aria-label=\"{kind} graph ({} nodes)\">",
        nodes.len()
    );
    let _ = writeln!(out, "<title>{kind} graph</title>");

    let coords: Vec<(usize, usize)> = (0..nodes.len())
        .map(|i| {
            let col = i % cols;
            let row = i / cols;
            let x = gap_x + col * (node_w + gap_x);
            let y = 24 + row * (node_h + 24);
            (x, y)
        })
        .collect();

    // Connect sequential graph nodes deterministically.
    for i in 1..coords.len() {
        let (x1, y1) = coords[i - 1];
        let (x2, y2) = coords[i];
        let _ = writeln!(
            out,
            "<line x1=\"{}\" y1=\"{}\" x2=\"{}\" y2=\"{}\" stroke=\"#57606a\" stroke-width=\"1.5\"/>",
            x1 + node_w / 2,
            y1 + node_h / 2,
            x2 + node_w / 2,
            y2 + node_h / 2
        );
    }

    for (i, node) in nodes.iter().enumerate() {
        let (x, y) = coords[i];
        let label = page_name(node);
        let short = if label.chars().count() > 22 {
            let prefix: String = label.chars().take(19).collect();
            format!("{prefix}...")
        } else {
            label
        };
        let _ = writeln!(
            out,
            "<rect x=\"{x}\" y=\"{y}\" width=\"{node_w}\" height=\"{node_h}\" rx=\"6\" fill=\"#ffffff\" stroke=\"#0969da\" stroke-width=\"1.2\"/>"
        );
        let _ = writeln!(
            out,
            "<text x=\"{}\" y=\"{}\" text-anchor=\"middle\" font-family=\"monospace\" font-size=\"12\" fill=\"#1b1f23\">{}</text>",
            x + node_w / 2,
            y + 21,
            html_escape(&short)
        );
    }

    out.push_str("</svg>");
    out
}

/// Highlight Lean 4 keywords, comments, strings, and numbers safely with HTML escaping.
pub fn highlight_lean_html(code: &str) -> String {
    const KEYWORDS: &[&str] = &[
        "theorem",
        "lemma",
        "def",
        "axiom",
        "opaque",
        "inductive",
        "structure",
        "class",
        "instance",
        "where",
        "by",
        "match",
        "with",
        "fun",
        "forall",
        "let",
        "in",
        "import",
        "namespace",
        "section",
        "end",
        "open",
        "variable",
        "universe",
        "Prop",
        "Type",
        "Sort",
    ];
    let mut out = String::with_capacity(code.len() + 64);
    for (line_idx, line) in code.lines().enumerate() {
        if line_idx > 0 {
            out.push('\n');
        }
        let bytes = line.as_bytes();
        let mut i = 0usize;
        while i < bytes.len() {
            if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
                out.push_str("<span class=\"cm\">");
                out.push_str(&html_escape(&line[i..]));
                out.push_str("</span>");
                break;
            }
            if bytes[i] == b'"' {
                let start = i;
                i += 1;
                while i < bytes.len() {
                    if bytes[i] == b'\\' {
                        i += 1;
                        if i < bytes.len() {
                            let esc_ch = line[i..].chars().next().unwrap_or(' ');
                            i += esc_ch.len_utf8();
                        }
                        continue;
                    }
                    if bytes[i] == b'"' {
                        i += 1;
                        break;
                    }
                    let ch = line[i..].chars().next().unwrap_or(' ');
                    i += ch.len_utf8();
                }
                out.push_str("<span class=\"st\">");
                out.push_str(&html_escape(&line[start..i]));
                out.push_str("</span>");
                continue;
            }
            if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
                let start = i;
                while i < bytes.len()
                    && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'\'')
                {
                    i += 1;
                }
                let word = &line[start..i];
                if KEYWORDS.contains(&word) {
                    out.push_str("<span class=\"kw\">");
                    out.push_str(&html_escape(word));
                    out.push_str("</span>");
                } else {
                    out.push_str(&html_escape(word));
                }
                continue;
            }
            if bytes[i].is_ascii_digit() {
                let start = i;
                while i < bytes.len() && bytes[i].is_ascii_digit() {
                    i += 1;
                }
                out.push_str("<span class=\"nm\">");
                out.push_str(&line[start..i]);
                out.push_str("</span>");
                continue;
            }
            // Advance one UTF-8 char safely.
            let ch = line[i..].chars().next().unwrap_or(' ');
            push_html_escaped_char(&mut out, ch);
            i += ch.len_utf8();
        }
    }
    out
}

/// Convert common TeX math macros to Unicode mathematical symbols deterministically.
///
/// Uses maximal-alphabetic control-sequence tokenization so prefix macros like
/// `\in`, `\le`, `\to`, `\ne` NEVER corrupt longer macros like `\int`, `\left`,
/// `\top`, or `\newline`.
pub fn render_tex_unicode(tex: &str) -> String {
    let mut out = String::with_capacity(tex.len());
    let mut chars = tex.char_indices().peekable();
    while let Some((idx, ch)) = chars.next() {
        if ch != '\\' {
            out.push(ch);
            continue;
        }
        // Consume TeX control symbol `\\` (line break) as a two-character unit so
        // `\\alpha` or `\\mathbb{R}` does not misparse the second `\` as a macro.
        if let Some(&(_, '\\')) = chars.peek() {
            chars.next();
            out.push_str("\\\\");
            continue;
        }
        // Check for `\mathbb{X}` first.
        if let Some(rest) = tex[idx..].strip_prefix("\\mathbb{")
            && let Some(close) = rest.find('}')
        {
            let inner = &rest[..close];
            let replacement = match inner {
                "N" => Some("ℕ"),
                "Z" => Some("ℤ"),
                "Q" => Some("ℚ"),
                "R" => Some("ℝ"),
                "C" => Some("ℂ"),
                _ => None,
            };
            if let Some(sym) = replacement {
                out.push_str(sym);
                let end_idx = idx + "\\mathbb{".len() + close + 1;
                while let Some(&(next_i, _)) = chars.peek() {
                    if next_i < end_idx {
                        chars.next();
                    } else {
                        break;
                    }
                }
                continue;
            }
        }
        // Read maximal alphabetic control sequence after `\`.
        let cmd_start = idx + 1;
        let mut cmd_end = cmd_start;
        while let Some(&(next_i, next_ch)) = chars.peek() {
            if next_ch.is_ascii_alphabetic() {
                cmd_end = next_i + next_ch.len_utf8();
                chars.next();
            } else {
                break;
            }
        }
        if cmd_end == cmd_start {
            out.push('\\');
            continue;
        }
        let cmd = &tex[cmd_start..cmd_end];
        match cmd {
            "leftrightarrow" | "iff" => out.push('↔'),
            "rightarrow" | "to" => out.push('→'),
            "mapsto" => out.push('↦'),
            "forall" => out.push('∀'),
            "exists" => out.push('∃'),
            "subseteq" => out.push('⊆'),
            "subset" => out.push('⊂'),
            "alpha" => out.push('α'),
            "beta" => out.push('β'),
            "gamma" => out.push('γ'),
            "delta" => out.push('δ'),
            "lambda" => out.push('λ'),
            "sigma" => out.push('σ'),
            "omega" => out.push('ω'),
            "infty" => out.push('∞'),
            "times" => out.push('×'),
            "cdot" => out.push('·'),
            "circ" => out.push('∘'),
            "le" | "leq" => out.push('≤'),
            "ge" | "geq" => out.push('≥'),
            "ne" | "neq" => out.push('≠'),
            "in" => out.push('∈'),
            _ => {
                out.push('\\');
                out.push_str(cmd);
            }
        }
    }
    out
}

fn render_prose_with_inline_math(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(pos) = rest.find(['$', '\\']) {
        out.push_str(&html_escape(&rest[..pos]));
        if rest[pos..].starts_with("\\\\") {
            out.push_str("\\\\");
            rest = &rest[pos + 2..];
            continue;
        }
        if rest[pos..].starts_with("\\$") {
            out.push('$');
            rest = &rest[pos + 2..];
            continue;
        }
        if rest[pos..].starts_with('\\') {
            out.push('\\');
            rest = &rest[pos + 1..];
            continue;
        }
        // Display math `$$...$$` inside prose, respecting escaped `\$` and `\\`.
        if let Some(after_dd) = rest[pos..].strip_prefix("$$") {
            if let Some(close) = find_unescaped_double_dollar(after_dd)
                && close > 0
            {
                let tex = &after_dd[..close];
                let rendered = render_tex_unicode(tex);
                let _ = write!(
                    out,
                    "<div class=\"fln-math-display\" data-tex=\"{}\" role=\"math\" aria-label=\"{}\">{}</div>",
                    html_escape(tex),
                    html_escape(tex),
                    html_escape(&rendered)
                );
                rest = &after_dd[close + 2..];
                continue;
            }
            out.push_str("$$");
            rest = after_dd;
            continue;
        }
        // Inline math `$...$` (non-empty), respecting escaped `\$` and `\\` inside math.
        let after_open = &rest[pos + 1..];
        if let Some(close) = find_unescaped_dollar(after_open)
            && close > 0
        {
            let tex = &after_open[..close];
            let rendered = render_tex_unicode(tex);
            let _ = write!(
                out,
                "<span class=\"fln-math-inline\" data-tex=\"{}\" role=\"math\">{}</span>",
                html_escape(tex),
                html_escape(&rendered)
            );
            rest = &after_open[close + 1..];
        } else {
            out.push('$');
            rest = after_open;
        }
    }
    out.push_str(&html_escape(rest));
    out
}

fn find_unescaped_double_dollar(input: &str) -> Option<usize> {
    let bytes = input.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'\\' {
            if matches!(bytes.get(i + 1), Some(b'\\' | b'$')) {
                i += 2;
            } else {
                i += 1;
            }
            continue;
        }
        if bytes[i] == b'$' && bytes.get(i + 1) == Some(&b'$') {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn find_unescaped_dollar(input: &str) -> Option<usize> {
    let bytes = input.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'\\' {
            if matches!(bytes.get(i + 1), Some(b'\\' | b'$')) {
                i += 2;
            } else {
                i += 1;
            }
            continue;
        }
        if bytes[i] == b'$' {
            return Some(i);
        }
        i += 1;
    }
    None
}

pub(crate) fn html_escape(input: &str) -> String {
    let mut out = String::with_capacity(input.len());
    for ch in input.chars() {
        push_html_escaped_char(&mut out, ch);
    }
    out
}

fn push_html_escaped_char(out: &mut String, ch: char) {
    match ch {
        '&' => out.push_str("&amp;"),
        '<' => out.push_str("&lt;"),
        '>' => out.push_str("&gt;"),
        '"' => out.push_str("&quot;"),
        '\'' => out.push_str("&#39;"),
        _ => out.push(ch),
    }
}

fn json_escape(input: &str) -> String {
    let mut out = String::with_capacity(input.len());
    for ch in input.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out
}

fn push_pdf_line(
    lines: &mut Vec<String>,
    est_bytes: &mut usize,
    max_bytes: usize,
    line: String,
) -> Result<(), FolioError> {
    *est_bytes = est_bytes.saturating_add(line.len().saturating_add(8));
    if *est_bytes > max_bytes {
        return Err(FolioInconclusive::ByteLimit.into());
    }
    lines.push(line);
    Ok(())
}

fn push_wrapped_ascii_lines(
    input: &str,
    prefix: &str,
    width: usize,
    lines: &mut Vec<String>,
    est_bytes: &mut usize,
    max_bytes: usize,
) -> Result<(), FolioError> {
    let map_char = |c: char| -> char {
        if c.is_ascii() && !c.is_ascii_control() {
            c
        } else if c == '\t' {
            ' '
        } else {
            '?'
        }
    };
    let mut first_raw_line = true;
    for raw_line in input.split('\n') {
        let trimmed = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        let mut chunk = String::with_capacity(width);
        let mut line_emitted = false;
        if first_raw_line {
            first_raw_line = false;
            for c in prefix.chars() {
                chunk.push(map_char(c));
                if chunk.len() == width {
                    push_pdf_line(lines, est_bytes, max_bytes, std::mem::take(&mut chunk))?;
                    chunk = String::with_capacity(width);
                    line_emitted = true;
                }
            }
        }
        for c in trimmed.chars() {
            chunk.push(map_char(c));
            if chunk.len() == width {
                push_pdf_line(lines, est_bytes, max_bytes, std::mem::take(&mut chunk))?;
                chunk = String::with_capacity(width);
                line_emitted = true;
            }
        }
        if !chunk.is_empty() || !line_emitted {
            push_pdf_line(lines, est_bytes, max_bytes, chunk)?;
        }
    }
    Ok(())
}

/// Build a valid, byte-deterministic PDF 1.4 document with accurate `xref` offsets.
fn build_minimal_pdf_1_4(lines: &[String]) -> Vec<u8> {
    // Split into pages of at most 48 lines each (Letter 612x792 pt).
    let lines_per_page = 48usize;
    let chunks: Vec<&[String]> = if lines.is_empty() {
        vec![&[]]
    } else {
        lines.chunks(lines_per_page).collect()
    };

    // Object numbering:
    // 1: Catalog
    // 2: Pages
    // 3: Font (/Courier)
    // For each page i in 0..N:
    //   4 + 2*i: Page object
    //   5 + 2*i: Content stream object
    let page_count = chunks.len();
    let total_objs = 3 + 2 * page_count;

    let mut pdf = Vec::new();
    pdf.extend_from_slice(b"%PDF-1.4\n%\xe2\xe3\xcf\xd3\n");
    let mut offsets = vec![0usize; total_objs + 1];

    // Obj 1: Catalog
    offsets[1] = pdf.len();
    pdf.extend_from_slice(b"1 0 obj\n<< /Type /Catalog /Pages 2 0 R >>\nendobj\n");

    // Obj 2: Pages
    offsets[2] = pdf.len();
    let mut kids = String::new();
    for i in 0..page_count {
        let page_obj = 4 + 2 * i;
        let _ = write!(kids, "{page_obj} 0 R ");
    }
    let pages_obj =
        format!("2 0 obj\n<< /Type /Pages /Kids [ {kids}] /Count {page_count} >>\nendobj\n");
    pdf.extend_from_slice(pages_obj.as_bytes());

    // Obj 3: Font
    offsets[3] = pdf.len();
    pdf.extend_from_slice(
        b"3 0 obj\n<< /Type /Font /Subtype /Type1 /BaseFont /Courier >>\nendobj\n",
    );

    // Page & content stream objects
    for (i, page_lines) in chunks.iter().enumerate() {
        let page_obj_id = 4 + 2 * i;
        let stream_obj_id = 5 + 2 * i;

        offsets[page_obj_id] = pdf.len();
        let page_str = format!(
            "{page_obj_id} 0 obj\n<< /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] /Resources << /Font << /F1 3 0 R >> >> /Contents {stream_obj_id} 0 R >>\nendobj\n"
        );
        pdf.extend_from_slice(page_str.as_bytes());

        let mut stream = String::from("BT\n/F1 10 Tf\n14 TL\n48 744 Td\n");
        for (li, line) in page_lines.iter().enumerate() {
            if li > 0 {
                stream.push_str("T*\n");
            }
            let _ = writeln!(stream, "({}) Tj", pdf_escape_string(line));
        }
        stream.push_str("ET\n");

        offsets[stream_obj_id] = pdf.len();
        let header = format!(
            "{stream_obj_id} 0 obj\n<< /Length {} >>\nstream\n",
            stream.len()
        );
        pdf.extend_from_slice(header.as_bytes());
        pdf.extend_from_slice(stream.as_bytes());
        pdf.extend_from_slice(b"endstream\nendobj\n");
    }

    let xref_offset = pdf.len();
    let xref_hdr = format!("xref\n0 {}\n0000000000 65535 f \n", total_objs + 1);
    pdf.extend_from_slice(xref_hdr.as_bytes());
    for &off in &offsets[1..] {
        let entry = format!("{off:010} 00000 n \n");
        pdf.extend_from_slice(entry.as_bytes());
    }
    let trailer = format!(
        "trailer\n<< /Size {} /Root 1 0 R >>\nstartxref\n{xref_offset}\n%%EOF\n",
        total_objs + 1
    );
    pdf.extend_from_slice(trailer.as_bytes());
    pdf
}

fn pdf_escape_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '(' => out.push_str("\\("),
            ')' => out.push_str("\\)"),
            c if c.is_ascii() && !c.is_ascii_control() => out.push(c),
            _ => out.push('?'),
        }
    }
    out
}

static TMP_ARTIFACT_SEQ: AtomicU64 = AtomicU64::new(0);

fn atomic_write_artifact(dest: &Path, bytes: &[u8]) -> Result<(), FolioError> {
    let file_name = dest
        .file_name()
        .and_then(|n| n.to_str())
        .ok_or_else(|| FolioError::UnsafeOutputPath("invalid target filename".to_owned()))?;
    let seq = TMP_ARTIFACT_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp = dest.with_file_name(format!(".{file_name}.{}.{seq}.tmp", std::process::id()));
    publish_via_temporary_file(dest, &tmp, bytes)
}

fn publish_via_temporary_file(dest: &Path, tmp: &Path, bytes: &[u8]) -> Result<(), FolioError> {
    // A failed exclusive open gives us no temporary file to clean up.
    let mut f = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(tmp)
        .map_err(|err| FolioError::Io(err.to_string()))?;
    let res = (|| -> std::io::Result<()> {
        f.write_all(bytes)?;
        f.sync_all()?;
        drop(f);
        fs::rename(tmp, dest)?;
        if let Some(parent) = dest.parent()
            && let Ok(dir) = File::open(parent)
        {
            let _ = dir.sync_all();
        }
        Ok(())
    })();
    if let Err(err) = res {
        let _ = fs::remove_file(tmp);
        return Err(FolioError::Io(err.to_string()));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{DocPageKind, DocSection};

    #[test]
    fn occupied_temporary_path_leaves_both_existing_files_alone() {
        let stamp = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir =
            std::env::temp_dir().join(format!("fln-folio-occupied-{}-{stamp}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let dest = dir.join("index.html");
        let tmp = dir.join("occupied.tmp");
        fs::write(&dest, "published").unwrap();
        fs::write(&tmp, "other writer").unwrap();
        assert!(matches!(
            publish_via_temporary_file(&dest, &tmp, b"new"),
            Err(FolioError::Io(_))
        ));
        assert_eq!(fs::read(&dest).unwrap(), b"published");
        assert_eq!(fs::read(&tmp).unwrap(), b"other writer");
        publish_via_temporary_file(&dest, &dir.join("available.tmp"), b"new").unwrap();
        assert_eq!(fs::read(&dest).unwrap(), b"new");
    }

    #[test]
    fn render_tex_unicode_preserves_double_backslash_line_break() {
        assert_eq!(render_tex_unicode(r"\\alpha"), r"\\alpha");
        assert_eq!(render_tex_unicode(r"\\mathbb{R}"), r"\\mathbb{R}");
        assert_eq!(render_tex_unicode(r"\\\alpha"), r"\\α");
        assert_eq!(render_tex_unicode(r"\\\mathbb{R}"), r"\\ℝ");
    }

    #[test]
    fn render_prose_display_math_respects_escaped_dollars() {
        let html = render_prose_with_inline_math(r"Price: $$x + \$5 = y$$ done.");
        assert!(
            html.contains(r#"class="fln-math-display""#),
            "expected display math block, got: {html}"
        );
        assert!(
            html.contains(r#"data-tex="x + \$5 = y""#),
            "escaped dollar should stay inside display math, got: {html}"
        );
        assert!(html.ends_with(" done."));
    }

    #[test]
    fn render_page_pdf_and_html_enforce_byte_limit_inside_single_huge_block() {
        let page = DocPage {
            kind: DocPageKind::Module,
            name: Name::from_components(["Huge"]),
            logical_root: [0x11; 32],
            stale: false,
            sections: vec![DocSection {
                heading: "Body".to_owned(),
                blocks: vec![DocBlock::Prose("a".repeat(200_000))],
            }],
        };
        let config = RenderConfig {
            format: OutputFormat::Pdf,
            output_dir: std::path::PathBuf::from("."),
            include_graphs: true,
            include_source: true,
            incremental: false,
        };
        let limits = FolioLimits {
            max_bytes_per_page: 4_096,
            ..FolioLimits::default()
        };
        let pdf_err = render_page_pdf(&page, &config, limits)
            .expect_err("huge single prose block must hit ByteLimit in PDF");
        assert_eq!(
            pdf_err,
            FolioError::Inconclusive(FolioInconclusive::ByteLimit)
        );

        let html_err = render_page_html(&page, None, &config, limits)
            .expect_err("huge single prose block must hit ByteLimit in HTML");
        assert_eq!(
            html_err,
            FolioError::Inconclusive(FolioInconclusive::ByteLimit)
        );
    }
}
