//! Comprehensive E2E and mutation-kill suite for `fln-doc` (Bet B6 Folio, §16.2).
//!
//! Covers:
//! 1. Witness-discipline receipt binding and staleness reconciliation: fresh
//!    checked excerpts earn `kernel-verified` badges with `data-receipt`,
//!    unverified excerpts render as `unverified`, and root drift OR missing
//!    receipts mark the page `stale` and downgrade badges (zero lying badges!).
//! 2. Offline deterministic HTML5 + SVG graphs (including multi-byte Unicode
//!    Lean names without panicking!) + Lean syntax highlighting + XSS escaping +
//!    prefix-safe TeX-math tokenization (`\in` vs `\int`, `\le` vs `\left`, `\to` vs `\top`).
//! 3. Valid byte-deterministic PDF 1.4 output (`%PDF-1.4`, `xref`, `%%EOF`).
//! 4. Duplicate page rejection, dangling cross-ref detection, incremental
//!    skip/re-render disk publication (`OutputFormat::Both`), cancellation,
//!    and `{1, 8, 32}`-thread FL-INV-01 determinism.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;

use fln_core::name::Name;
use fln_doc::{
    DocBlock, DocGraphKind, DocPage, DocPageKind, DocSection, FolioBuildCache, FolioError,
    FolioInconclusive, FolioLimits, FolioSite, OutputFormat, RenderConfig, hex_32,
    render_page_html, render_page_pdf, render_site, render_tex_unicode, slug_for_page,
};

fn n(parts: &[&str]) -> Name {
    Name::from_components(parts.iter().copied())
}

#[test]
fn page_urls_preserve_component_boundaries_and_existing_ordinary_links() {
    let slug = |name: Name| slug_for_page(DocPageKind::Declaration, &name);
    let qualified = n(&["A", "B"]);
    let dotted = n(&["A.B"]);
    assert_eq!(qualified.to_display_string(), dotted.to_display_string());
    assert_eq!(slug(qualified.clone()), "decl-A_B-78dad893");
    assert_ne!(slug(qualified), slug(dotted));
    assert_ne!(slug(n(&["", "A"])), slug(n(&["A"])));
    assert_ne!(slug(Name::anonymous()), slug(n(&["[anonymous]"])));
    assert_ne!(slug(Name::num(n(&["A"]), 1)), slug(n(&["A", "1"])));
    assert_ne!(
        slug(Name::num(n(&["A"]), u64::MAX)),
        slug(Name::num_overflowing(n(&["A"]), u64::MAX))
    );
}

#[test]
fn a_declaration_cannot_fill_in_for_a_missing_module_backlink() {
    let name = n(&["Twin"]);
    let mut site = FolioSite::new("Twin", [0; 32]);
    let limits = FolioLimits::default();
    let mut page = DocPage {
        name: name.clone(),
        kind: DocPageKind::Declaration,
        logical_root: [0; 32],
        stale: false,
        sections: vec![DocSection {
            heading: "Source".into(),
            blocks: vec![DocBlock::PageRef {
                kind: DocPageKind::Module,
                target: name.clone(),
                label: "Module Twin".into(),
            }],
        }],
    };
    site.add_page(page.clone(), limits).unwrap();
    assert!(matches!(
        site.validate_cross_refs(&BTreeSet::from([name])),
        Err(FolioError::DanglingCrossRef { .. })
    ));
    page.kind = DocPageKind::Module;
    page.sections.clear();
    site.add_page(page, limits).unwrap();
    site.validate_cross_refs(&BTreeSet::new()).unwrap();
}

fn unique_temp_dir(tag: &str) -> PathBuf {
    static COUNTER: AtomicU64 = AtomicU64::new(0);
    loop {
        let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("fln_doc_test_{tag}_{}_{seq}", std::process::id()));
        match fs::create_dir(&dir) {
            Ok(()) => return dir,
            Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(err) => panic!("create Folio test directory {dir:?}: {err}"),
        }
    }
}

#[test]
fn receipt_binding_staleness_downgrade_xss_tex_unicode_and_pdf_generation() {
    let root_v1 = [0x11; 32];
    let receipt_ok = [0xAA; 32];
    let receipt_revoked = [0xBB; 32];

    let mut site = FolioSite::new("Mathlib Folio <v4.32>", root_v1);
    site.add_page(
        DocPage {
            name: n(&["Nat", "add_comm"]),
            kind: DocPageKind::Declaration,
            logical_root: root_v1,
            stale: false,
            sections: vec![DocSection {
                heading: "Statement & <script>alert(1)</script>".to_owned(),
                blocks: vec![
                    DocBlock::Prose(
                        "Proves $\\forall a b \\in \\mathbb{N}, a + b = b + a$ cleanly.".to_owned(),
                    ),
                    DocBlock::SourceExcerpt {
                        code:
                            "-- comment\ntheorem add_comm (a b : Nat) : a + b = b + a := by omega"
                                .to_owned(),
                        receipt: Some(receipt_ok),
                    },
                    DocBlock::SourceExcerpt {
                        code: "example : True := trivial".to_owned(),
                        receipt: None,
                    },
                    DocBlock::Math {
                        tex: "\\int_0^\\infty f(x) \\le \\left(1\\right) \\to \\top".to_owned(),
                        display: true,
                    },
                    DocBlock::Graph {
                        kind: DocGraphKind::Dependency,
                        nodes: vec![
                            n(&["Init", "Prelude"]),
                            n(&["Mathlib", "VeryLongUnicodeName_αβγδεζηθικλμνξ"]),
                            n(&["Nat", "add_comm"]),
                        ],
                    },
                    DocBlock::CrossRef {
                        target: n(&["Nat", "Basic"]),
                        label: "Nat.Basic module".to_owned(),
                    },
                ],
            }],
        },
        FolioLimits::default(),
    )
    .unwrap();
    site.add_page(
        DocPage {
            name: n(&["Nat", "Basic"]),
            kind: DocPageKind::Module,
            logical_root: root_v1,
            stale: false,
            sections: Vec::new(),
        },
        FolioLimits::default(),
    )
    .unwrap();

    // 1. Duplicate page rejected cleanly.
    assert!(matches!(
        site.add_page(
            DocPage {
                name: n(&["Nat", "Basic"]),
                kind: DocPageKind::Module,
                logical_root: root_v1,
                stale: false,
                sections: Vec::new(),
            },
            FolioLimits::default()
        ),
        Err(FolioError::DuplicatePage { .. })
    ));

    // 2. Cross-reference validation passes when all targets exist, fails on dangling target!
    site.validate_cross_refs(&BTreeSet::new()).unwrap();
    let mut broken_site = site.clone();
    broken_site
        .add_page(
            DocPage {
                name: n(&["Broken", "Page"]),
                kind: DocPageKind::Declaration,
                logical_root: root_v1,
                stale: false,
                sections: vec![DocSection {
                    heading: "Ref".to_owned(),
                    blocks: vec![DocBlock::CrossRef {
                        target: n(&["DoesNot", "Exist"]),
                        label: "broken".to_owned(),
                    }],
                }],
            },
            FolioLimits::default(),
        )
        .unwrap();
    assert!(matches!(
        broken_site.validate_cross_refs(&BTreeSet::new()),
        Err(FolioError::DanglingCrossRef { .. })
    ));

    // 3. Prefix-safe TeX rendering never corrupts `\int`, `\left`, or `\top`!
    let tex_out = render_tex_unicode("\\int_0^\\infty f(x) \\le \\left(1\\right) \\to \\top");
    assert!(tex_out.contains("\\int"), "corrupted \\int: {tex_out}");
    assert!(tex_out.contains("\\left"), "corrupted \\left: {tex_out}");
    assert!(tex_out.contains("\\top"), "corrupted \\top: {tex_out}");
    assert!(tex_out.contains('∞'));
    assert!(tex_out.contains('≤'));
    assert!(tex_out.contains('→'));

    // 4. Fresh reconciliation & HTML rendering: XSS escaped, verified badge present,
    //    unverified excerpt explicitly marked `unverified`, Unicode SVG node safe!
    let valid_receipts = BTreeSet::from([receipt_ok]);
    let reports = site.reconcile_all_freshness(&valid_receipts);
    assert!(reports.iter().all(|r| !r.is_stale));

    let cfg = RenderConfig {
        format: OutputFormat::Both,
        output_dir: PathBuf::from("/tmp/unused"),
        include_graphs: true,
        include_source: true,
        incremental: true,
    };
    let page = site
        .pages()
        .find(|p| p.name == n(&["Nat", "add_comm"]))
        .unwrap();
    let html = render_page_html(page, Some(&site), &cfg, FolioLimits::default()).unwrap();
    assert!(!html.contains("<script>alert(1)</script>"));
    assert!(html.contains("&lt;script&gt;alert(1)&lt;/script&gt;"));
    assert!(html.contains(&format!("data-receipt=\"{}\"", hex_32(&receipt_ok))));
    assert!(html.contains("kernel-verified"));
    assert!(html.contains(">unverified<"));
    assert!(html.contains("<span class=\"kw\">theorem</span>"));
    assert!(html.contains("svg class=\"fln-graph\""));
    assert!(html.contains("∀"));
    assert!(html.contains('ℕ'));

    // 5. Valid byte-deterministic PDF 1.4 generation.
    let pdf1 = render_page_pdf(page, &cfg, FolioLimits::default()).unwrap();
    let pdf2 = render_page_pdf(page, &cfg, FolioLimits::default()).unwrap();
    assert_eq!(pdf1, pdf2);
    assert!(pdf1.starts_with(b"%PDF-1.4\n"));
    let pdf_text = String::from_utf8_lossy(&pdf1);
    assert!(pdf_text.contains("xref\n"));
    assert!(pdf_text.ends_with("%%EOF\n"));
    assert!(pdf_text.contains("[VERIFIED receipt="));

    // 6. Witness staleness law: advancing site logical_root OR revoking a receipt
    //    marks the page `stale = true` and DOWNGRADES every `kernel-verified` badge!
    site.current_logical_root = [0x22; 32];
    let stale_reports = site.reconcile_all_freshness(&BTreeSet::from([receipt_revoked]));
    assert!(stale_reports.iter().all(|r| r.is_stale));
    let stale_page = site
        .pages()
        .find(|p| p.name == n(&["Nat", "add_comm"]))
        .unwrap();
    assert!(stale_page.stale);
    let stale_html =
        render_page_html(stale_page, Some(&site), &cfg, FolioLimits::default()).unwrap();
    assert!(stale_html.contains("STALE ARTIFACT"));
    assert!(!stale_html.contains(">kernel-verified<"));
    assert!(stale_html.contains("stale-receipt (re-check required)"));

    let stale_pdf = render_page_pdf(stale_page, &cfg, FolioLimits::default()).unwrap();
    let stale_pdf_text = String::from_utf8_lossy(&stale_pdf);
    assert!(stale_pdf_text.contains("STATUS: STALE ARTIFACT"));
    assert!(!stale_pdf_text.contains("[VERIFIED receipt="));

    // 7. Slug disambiguation: `Foo.bar` and `Foo_bar` NEVER collide and never contain `..` or `/`.
    let s1 = slug_for_page(DocPageKind::Declaration, &n(&["Foo", "bar"]));
    let s2 = slug_for_page(DocPageKind::Declaration, &n(&["Foo_bar"]));
    assert_ne!(s1, s2);
    let hostile_slug = slug_for_page(DocPageKind::Declaration, &n(&["../../../etc/passwd"]));
    assert!(!hostile_slug.contains(".."));
    assert!(!hostile_slug.contains('/'));

    // 8. UTF-8 backslash-escaped string literal in Lean highlighter never slices mid-char!
    let highlighted = fln_doc::highlight_lean_html("def s := \"\\α\" -- ok");
    assert!(highlighted.contains("\\α"));
    assert!(highlighted.contains("<span class=\"st\">"));

    // 9. Escaped `\$` and `$$...$$` display math in prose + multi-line prose in PDF!
    let prose_page = DocPage {
        name: n(&["Math", "Prose"]),
        kind: DocPageKind::Declaration,
        logical_root: root_v1,
        stale: false,
        sections: vec![DocSection {
            heading: "Escapes".to_owned(),
            blocks: vec![DocBlock::Prose(
                "Costs \\$5 and \\$10.\nDisplay: $$\\forall x \\in \\mathbb{R}, x = x$$".to_owned(),
            )],
        }],
    };
    let prose_html = render_page_html(&prose_page, None, &cfg, FolioLimits::default()).unwrap();
    assert!(prose_html.contains("Costs $5 and $10."));
    assert!(prose_html.contains("<div class=\"fln-math-display\""));
    assert!(prose_html.contains("∀ x ∈ ℝ, x = x"));
    let prose_pdf = render_page_pdf(&prose_page, &cfg, FolioLimits::default()).unwrap();
    let prose_pdf_str = String::from_utf8_lossy(&prose_pdf);
    assert!(prose_pdf_str.contains("(Costs \\\\$5 and \\\\$10.) Tj"));
    assert!(!prose_pdf_str.contains("?Display:"));
}

#[test]
fn incremental_atomic_site_publication_cancellation_and_thread_determinism() {
    let dir = unique_temp_dir("incremental_pub");
    let root = [0x33; 32];
    let receipt = [0xCC; 32];

    let mut site = FolioSite::new("Incremental Folio", root);
    for decl in ["alpha", "beta", "gamma"] {
        site.add_page(
            DocPage {
                name: n(&["Pkg", decl]),
                kind: DocPageKind::Declaration,
                logical_root: root,
                stale: false,
                sections: vec![DocSection {
                    heading: "Body".to_owned(),
                    blocks: vec![DocBlock::SourceExcerpt {
                        code: format!("def {decl} : Nat := 1"),
                        receipt: Some(receipt),
                    }],
                }],
            },
            FolioLimits::default(),
        )
        .unwrap();
    }

    let cfg = RenderConfig {
        format: OutputFormat::Both,
        output_dir: dir.clone(),
        include_graphs: true,
        include_source: true,
        incremental: true,
    };
    let mut cache = FolioBuildCache::default();

    // A render can have tighter limits than the original site construction.
    let limits = FolioLimits {
        max_pages: 2,
        ..FolioLimits::default()
    };
    assert_eq!(
        render_site(&site, &cfg, &mut cache, limits, &mut || false).unwrap_err(),
        FolioError::Inconclusive(FolioInconclusive::PageLimit)
    );
    let limits = FolioLimits {
        max_steps: 2,
        ..FolioLimits::default()
    };
    assert_eq!(
        render_site(&site, &cfg, &mut cache, limits, &mut || false).unwrap_err(),
        FolioError::Inconclusive(FolioInconclusive::StepLimit)
    );

    // Different ordinary identifiers with the same first 64 characters and
    // the same 32-bit URL suffix (88d969bb). Refuse before writing either.
    let mut collision = FolioSite::new("Collision", root);
    for suffix in ["50149", "50915"] {
        let mut page = site.pages().next().unwrap().clone();
        page.name = n(&[&format!("{}{suffix}", "a".repeat(64))]);
        collision.add_page(page, FolioLimits::default()).unwrap();
    }
    assert!(matches!(
        render_site(
            &collision,
            &cfg,
            &mut cache,
            FolioLimits::default(),
            &mut || false
        ),
        Err(FolioError::UnsafeOutputPath(_))
    ));
    assert!(fs::read_dir(&dir).unwrap().next().is_none());
    assert!(cache.rendered_digests.is_empty());

    // First build renders all 3 pages (HTML + PDF + index.html + folio-manifest.json).
    let out1 = render_site(&site, &cfg, &mut cache, FolioLimits::default(), &mut || {
        false
    })
    .unwrap();
    assert_eq!(out1.pages_rendered, 3);
    assert_eq!(out1.pages_skipped, 0);
    assert_eq!(out1.pages_stale, 0);
    assert!(dir.join("index.html").is_file());
    assert!(dir.join("folio-manifest.json").is_file());

    // Second build with no changes skips all 3 pages cleanly!
    let out2 = render_site(&site, &cfg, &mut cache, FolioLimits::default(), &mut || {
        false
    })
    .unwrap();
    assert_eq!(out2.pages_rendered, 0);
    assert_eq!(out2.pages_skipped, 3);

    // Reuse the same library cache after one artifact changes on disk.
    // In Both mode either half must invalidate the whole page.
    let slug = slug_for_page(DocPageKind::Declaration, &n(&["Pkg", "alpha"]));
    for extension in ["html", "pdf"] {
        let path = dir.join(format!("{slug}.{extension}"));
        let original = fs::read(&path).unwrap();
        let mut changed = original.clone();
        changed[0] ^= 1;
        fs::write(&path, changed).unwrap();
        let repaired = render_site(&site, &cfg, &mut cache, FolioLimits::default(), &mut || {
            false
        })
        .unwrap();
        assert_eq!((repaired.pages_rendered, repaired.pages_skipped), (1, 2));
        assert_eq!(fs::read(path).unwrap(), original);
    }

    // Editing ONE page re-renders ONLY that 1 page and skips the other 2!
    for page in site.pages_mut() {
        if page.name == n(&["Pkg", "beta"]) {
            page.sections[0]
                .blocks
                .push(DocBlock::Prose("Updated note.".to_owned()));
        }
    }
    let out3 = render_site(&site, &cfg, &mut cache, FolioLimits::default(), &mut || {
        false
    })
    .unwrap();
    assert_eq!(out3.pages_rendered, 1);
    assert_eq!(out3.pages_skipped, 2);

    // Cancellation returns typed FolioInconclusive::Cancelled (FL-INV-07).
    assert_eq!(
        render_site(&site, &cfg, &mut cache, FolioLimits::default(), &mut || {
            true
        })
        .unwrap_err(),
        FolioError::Inconclusive(FolioInconclusive::Cancelled)
    );

    // FL-INV-01 bit-identical HTML & PDF across {1, 8, 32} concurrent threads.
    let target_page = site.pages().next().unwrap().clone();
    let expected_html =
        render_page_html(&target_page, Some(&site), &cfg, FolioLimits::default()).unwrap();
    let expected_pdf = render_page_pdf(&target_page, &cfg, FolioLimits::default()).unwrap();
    for threads in [1usize, 8, 32] {
        let outputs: Vec<(String, Vec<u8>)> = thread::scope(|scope| {
            (0..threads)
                .map(|_| {
                    scope.spawn(|| {
                        let h = render_page_html(
                            &target_page,
                            Some(&site),
                            &cfg,
                            FolioLimits::default(),
                        )
                        .unwrap();
                        let p =
                            render_page_pdf(&target_page, &cfg, FolioLimits::default()).unwrap();
                        (h, p)
                    })
                })
                .collect::<Vec<_>>()
                .into_iter()
                .map(|h| h.join().unwrap())
                .collect()
        });
        for (h, p) in outputs {
            assert_eq!(h, expected_html);
            assert_eq!(p, expected_pdf);
        }
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn prose_escaped_backslash_before_inline_math_preserves_math_span() {
    let page = DocPage {
        name: n(&["MathEscape"]),
        kind: DocPageKind::Module,
        logical_root: [0x11; 32],
        stale: false,
        sections: vec![DocSection {
            heading: "Escapes".to_owned(),
            blocks: vec![DocBlock::Prose(
                r"Double backslash \\$\alpha$ vs escaped \$notmath vs triple \\\$lit vs math $a + \$b$"
                    .to_owned(),
            )],
        }],
    };
    let cfg = RenderConfig {
        format: OutputFormat::Html,
        output_dir: PathBuf::from("unused"),
        include_graphs: false,
        include_source: false,
        incremental: false,
    };
    let html = render_page_html(&page, None, &cfg, FolioLimits::default()).unwrap();
    assert!(
        html.contains(
            "\\\\<span class=\"fln-math-inline\" data-tex=\"\\alpha\" role=\"math\">α</span>"
        ),
        "escaped backslash before $...$ must still render inline math: {html}"
    );
    assert!(
        html.contains("escaped $notmath "),
        "single backslash before $ must escape literal dollar: {html}"
    );
    assert!(
        html.contains("triple \\\\$lit "),
        "triple backslash before $ must emit double backslash + literal dollar: {html}"
    );
    assert!(
        html.contains("data-tex=\"a + \\$b\""),
        "escaped \\$ inside inline math must not prematurely close the math span: {html}"
    );
}
