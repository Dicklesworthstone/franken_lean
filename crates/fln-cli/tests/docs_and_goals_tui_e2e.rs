#![forbid(unsafe_code)]
//! End-to-end no-mock integration & adversarial-mutant tests for the wired
//! `fln docs` (Folio `fln-doc`) and `fln goals --tui/--robot-ndjson` (`fln-tui`) CLI surfaces.

use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

struct ScratchDir(PathBuf);

impl ScratchDir {
    fn new(tag: &str) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        loop {
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let dir = std::env::temp_dir()
                .join(format!("fln-docs-tui-{tag}-{}-{id}", std::process::id()));
            match fs::create_dir(&dir) {
                Ok(()) => return Self(dir),
                Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(err) => panic!("create scratch directory {dir:?}: {err}"),
            }
        }
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn docs_keep_named_declarations_distinct_and_link_back_to_the_owning_module() {
    let scratch = ScratchDir::new("page-identity");
    let dir = scratch.path();
    for (file, declarations) in [
        ("One", &["same", "One", "A.B", "«A.B»"][..]),
        ("Two", &["same"][..]),
        ("Three", &["One.same"][..]),
    ] {
        let mut source = String::from("prelude\n");
        for name in declarations {
            source.push_str(&format!("def {name} (P : Prop) (h : P) : P := h\n"));
        }
        fs::File::create_new(dir.join(format!("{file}.lean")))
            .unwrap()
            .write_all(source.as_bytes())
            .unwrap();
    }
    let site = dir.join("site");
    let build = || {
        let result = Command::new(env!("CARGO_BIN_EXE_fln"))
            .current_dir(dir)
            .args([
                "docs",
                "--out",
                "site",
                "--format",
                "both",
                "--incremental",
                "--json",
                "One.lean",
                "Two.lean",
                "Three.lean",
            ])
            .output()
            .unwrap();
        assert!(result.status.success(), "{result:?}");
        String::from_utf8(result.stdout).unwrap()
    };
    let first = build();
    assert!(first.contains(r#""declarations":6"#), "{first}");
    assert!(first.contains(r#""pagesRendered":9"#), "{first}");
    let index = fs::read_to_string(site.join("index.html")).unwrap();
    assert!(index.contains(">A.B</a>"));
    assert!(index.contains(">«A.B»</a>"));
    let links = |html: &str| {
        html.split(r#"class="fln-xref" href=""#)
            .skip(1)
            .map(|link| link.split_once('"').unwrap().0.to_owned())
            .collect::<Vec<_>>()
    };
    let pages = links(&index);
    let mut visited = std::collections::BTreeSet::new();
    for module in pages.iter().filter(|name| name.starts_with("mod-")) {
        let html = fs::read_to_string(site.join(module)).unwrap();
        let targets = links(&html);
        assert_eq!(
            targets.len(),
            if module.starts_with("mod-One-") { 4 } else { 1 }
        );
        if module.starts_with("mod-Three-") {
            assert!(targets[0].starts_with("decl-One_same-"), "{targets:?}");
        }
        for target in targets {
            assert!(target.starts_with("decl-"), "{target}");
            assert!(visited.insert(target.clone()), "shared target {target}");
            let path = site.join(&target);
            assert!(path.with_extension("pdf").is_file());
            let declaration = fs::read_to_string(path).unwrap();
            assert_eq!(
                links(&declaration),
                std::slice::from_ref(module),
                "{target}"
            );
        }
    }
    assert_eq!(visited.len(), 6);
    let second = build();
    assert!(second.contains(r#""pagesSkipped":9"#), "{second}");
    let changed = site.join(visited.first().unwrap()).with_extension("pdf");
    let original = fs::read(&changed).unwrap();
    fs::write(&changed, b"incomplete").unwrap();
    let repaired = build();
    assert!(repaired.contains(r#""pagesRendered":1"#), "{repaired}");
    assert!(repaired.contains(r#""pagesSkipped":8"#), "{repaired}");
    assert_eq!(fs::read(changed).unwrap(), original);
}

#[test]
fn fln_docs_renders_receipt_bound_html_pdf_incremental_and_refuses_ill_typed_source() {
    let scratch = ScratchDir::new("docs");
    let src_path = scratch.path().join("DemoDocs.lean");
    let out_dir = scratch.path().join("site");
    let bad_src = scratch.path().join("BrokenDocs.lean");
    let bad_out = scratch.path().join("broken_site");

    fs::write(
        &src_path,
        concat!(
            "/-! Module documentation with inline math $\\alpha \\to \\alpha$. -/\n",
            "def docId (P : Prop) (h : P) : P := h\n",
            "theorem docThm (P : Prop) (h : P) : P := docId P h\n",
        ),
    )
    .expect("write valid lean");

    // 1. Render both native HTML and native PDF 1.4 from kernel-checked Lean source.
    let first = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["docs", "--format", "both", "--out"])
        .arg(&out_dir)
        .args(["--title", "Demo Folio", "--json"])
        .arg(&src_path)
        .output()
        .expect("run fln docs");
    assert_eq!(first.status.code(), Some(0), "{first:?}");
    let first_out = String::from_utf8(first.stdout).expect("utf8");
    assert!(
        first_out.contains("\"outcome\":\"rendered\""),
        "{first_out}"
    );
    assert!(first_out.contains("\"declarations\":2"), "{first_out}");
    assert!(first_out.contains("\"pagesRendered\":3"), "{first_out}");
    assert!(first_out.contains("\"pagesSkipped\":0"), "{first_out}");
    assert!(first_out.contains("\"pagesStale\":0"), "{first_out}");

    // Verify index.html, folio-manifest.json, receipt-bound module HTML, SVG graph, and PDF 1.4.
    let index_html = fs::read_to_string(out_dir.join("index.html")).expect("read index.html");
    assert!(index_html.contains("Demo Folio"), "{index_html}");
    assert!(index_html.contains("DemoDocs"), "{index_html}");
    let manifest = fs::read_to_string(out_dir.join("folio-manifest.json")).expect("read manifest");
    assert!(
        manifest.contains("\"schema\": \"fln.folio.manifest/1\""),
        "{manifest}"
    );
    assert!(manifest.contains("\"stale\":false"), "{manifest}");

    let mut found_mod_html = false;
    let mut found_pdf = false;
    for entry in fs::read_dir(&out_dir).expect("read_dir") {
        let p = entry.expect("entry").path();
        let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if name.starts_with("mod-DemoDocs-") && name.ends_with(".html") {
            let html = fs::read_to_string(&p).expect("read mod html");
            assert!(html.contains("kernel-verified"), "{html}");
            assert!(html.contains("data-receipt=\""), "{html}");
            assert!(html.contains("<svg class=\"fln-graph\""), "{html}");
            assert!(html.contains("α"), "TeX math should render: {html}");
            found_mod_html = true;
        }
        if name.starts_with("mod-DemoDocs-") && name.ends_with(".pdf") {
            let pdf = fs::read(&p).expect("read mod pdf");
            assert!(pdf.starts_with(b"%PDF-1.4\n"), "missing PDF header");
            assert!(pdf.ends_with(b"%%EOF\n"), "missing PDF EOF");
            found_pdf = true;
        }
    }
    assert!(
        found_mod_html,
        "expected receipt-bound module HTML artifact"
    );
    assert!(found_pdf, "expected native PDF 1.4 artifact");

    // 2. Incremental rerun over unchanged source MUST skip all 3 pages (0 re-rendered).
    let second = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["docs", "--format", "both", "--out"])
        .arg(&out_dir)
        .args(["--title", "Demo Folio", "--incremental", "--json"])
        .arg(&src_path)
        .output()
        .expect("run incremental fln docs");
    assert_eq!(second.status.code(), Some(0), "{second:?}");
    let second_out = String::from_utf8(second.stdout).expect("utf8");
    assert!(second_out.contains("\"pagesRendered\":0"), "{second_out}");
    assert!(second_out.contains("\"pagesSkipped\":3"), "{second_out}");

    // 3. Adversarial negative control: ill-typed source MUST fail closed (exit 1)
    //    and NEVER emit an output directory or verified docs!
    fs::write(
        &bad_src,
        "def unsound (P : Prop) (Q : Prop) (h : P) : Q := h\n",
    )
    .expect("write bad lean");
    let rejected = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["docs", "--out"])
        .arg(&bad_out)
        .arg("--json")
        .arg(&bad_src)
        .output()
        .expect("run bad docs");
    assert_eq!(rejected.status.code(), Some(1), "{rejected:?}");
    assert!(
        String::from_utf8_lossy(&rejected.stdout).contains("\"class\":\"check-rejected\""),
        "{rejected:?}"
    );
    assert!(
        !bad_out.join("index.html").exists(),
        "rejected source must not publish docs"
    );
}

#[test]
fn goals_coordinates_do_not_silently_select_a_different_cursor() {
    let scratch = ScratchDir::new("coordinates");
    let path = scratch.path().join("位置.lean");
    let first = "theorem idP (α : Prop) (h : α) : α := by";
    fs::write(&path, format!("{first}\r\n  exact h\r\n")).unwrap();
    for args in [
        &["--col", "2"][..],
        &["--line", "0"],
        &["--line", "1", "--col", "0"],
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_fln"))
            .arg("goals")
            .args(args)
            .arg(&path)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(2), "{args:?} {output:?}");
        assert!(output.stdout.is_empty());
    }
    let end = goals_output(&path, "--json", "1", "999");
    assert!(
        end.contains(&format!("\"offset\":{},", first.len())),
        "{end}"
    );
    let exact = goals_output(
        &path,
        "--json",
        "1",
        &(first.chars().count() + 1).to_string(),
    );
    assert_eq!(exact, end);
    assert!(end.contains("⊢ α"), "{end}");
}

#[test]
fn goals_preserve_native_local_names_and_the_checked_prefix() {
    let scratch = ScratchDir::new("native-goals");
    let path = scratch.path().join("Names.lean");
    let source = "def seed : Nat := 7\ntheorem demo (P : Prop) («left side» : P) («x:y» : P) : ∀ (_ : P), P := by\n  intro x\n  exact «left side»\n";
    fs::write(&path, source).unwrap();
    let inspect = |mode| goals_output(&path, mode, "4", "2");
    let robot = inspect("--robot-ndjson");
    assert!(
        robot.contains(r#""name":"left side","type":"P""#),
        "{robot}"
    );
    assert!(robot.contains(r#""name":"x:y","type":"P""#), "{robot}");
    assert_eq!(robot.matches(r#""name":"#).count(), 4, "{robot}");
    assert!(!robot.contains(&"0".repeat(64)), "{robot}");
    assert!(robot.contains(r#""receipt_digest":null"#), "{robot}");
    let terminal = inspect("--assistive");
    assert!(
        terminal.contains("  left side : P\n  x:y : P\n  x : P\n  |- P\n"),
        "{terminal}"
    );
    let json = inspect("--json");
    assert!(json.contains(r#""authority":false"#), "{json}");
    assert!(
        json.contains(r#"left side : P\nx:y : P\nx : P\n⊢ P"#),
        "{json}"
    );
}

fn goals_output(path: &Path, mode: &str, line: &str, col: &str) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["goals", mode, "--line", line, "--col", col])
        .arg(path)
        .output()
        .expect("inspect real Lean source");
    assert!(output.status.success(), "{output:?}");
    String::from_utf8(output.stdout).unwrap()
}

#[test]
fn goals_distinguish_unavailable_from_an_observed_empty_tactic_state() {
    let scratch = ScratchDir::new("empty-goals");
    let path = scratch.path().join("Empty.lean");
    fs::write(
        &path,
        "theorem demo (P : Prop) (h : P) : P := by\n  exact h\n",
    )
    .unwrap();
    for mode in ["--json", "--robot-ndjson"] {
        let absent = goals_output(&path, mode, "1", "1");
        assert!(absent.contains(r#""outcome":"unavailable""#), "{absent}");
        assert!(absent.contains(r#""goals":null"#), "{absent}");
        let solved = goals_output(&path, mode, "2", "999");
        assert!(solved.contains(r#""goals":[]"#), "{solved}");
        assert!(!solved.contains(r#""authority":true"#), "{solved}");
    }
    let absent = goals_output(&path, "--no-color", "1", "1");
    assert!(absent.contains("No goal information"), "{absent}");
    let solved = goals_output(&path, "--no-color", "2", "999");
    assert!(solved.contains("No goals"), "{solved}");
    assert!(!solved.contains("proof complete"), "{solved}");
}

#[test]
fn fln_goals_tui_no_color_assistive_robot_ndjson_and_mid_utf8_offset() {
    let scratch = ScratchDir::new("goals-tui");
    let src_path = scratch.path().join("GoalDemo.lean");
    let src = "theorem demo (P : Prop) (h : P) : ∀ (_ : P), P := by\n  intro x\n  exact h\n";
    fs::write(&src_path, src).expect("write goal demo");

    // 1. `--tui --no-color --cols 60 --rows 20` renders bounded ANSI-free InfoView frame.
    let no_color = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args([
            "goals",
            "--tui",
            "--no-color",
            "--cols",
            "60",
            "--rows",
            "20",
            "--line",
            "2",
        ])
        .arg(&src_path)
        .output()
        .expect("run goals --tui --no-color");
    assert_eq!(no_color.status.code(), Some(0), "{no_color:?}");
    let nc_out = String::from_utf8(no_color.stdout).expect("utf8");
    assert!(
        nc_out.contains("fln goals [PROVISIONAL] GoalDemo"),
        "{nc_out}"
    );
    assert!(
        !nc_out.contains('\x1b'),
        "NO_COLOR output contained ANSI escape: {nc_out:?}"
    );
    assert!(
        nc_out.lines().count() <= 20,
        "exceeded --rows budget: {nc_out}"
    );

    // 2. `--tui --assistive` uses ASCII turnstile `|-` when goals are present and zero ANSI.
    let assistive = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["goals", "--tui", "--assistive", "--line", "2"])
        .arg(&src_path)
        .output()
        .expect("run goals --tui --assistive");
    assert_eq!(assistive.status.code(), Some(0), "{assistive:?}");
    let as_out = String::from_utf8(assistive.stdout).expect("utf8");
    assert!(
        !as_out.contains('\x1b'),
        "assistive output contained ANSI: {as_out:?}"
    );

    // 3. `--robot-ndjson` emits single-line ANSI-free `fln.goals.tui/1` NDJSON record.
    let ndjson = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["goals", "--robot-ndjson", "--line", "2"])
        .arg(&src_path)
        .output()
        .expect("run goals --robot-ndjson");
    assert_eq!(ndjson.status.code(), Some(0), "{ndjson:?}");
    let nd_out = String::from_utf8(ndjson.stdout).expect("utf8");
    assert_eq!(
        nd_out.lines().count(),
        1,
        "expected 1 NDJSON line: {nd_out}"
    );
    assert!(
        nd_out.contains("\"schema\":\"fln.goals.tui/1\""),
        "{nd_out}"
    );
    assert!(nd_out.contains("\"grade\":\"provisional\""), "{nd_out}");
    assert!(
        !nd_out.contains('\x1b'),
        "NDJSON must be ANSI-free: {nd_out:?}"
    );

    // 4. Mid-UTF-8 byte offset inside `∀` (bytes 34..37) must clamp cleanly without panic!
    let forall_byte = src.find('∀').expect("find forall");
    let mid_utf8 = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["goals", "--tui", "--no-color", "--offset"])
        .arg((forall_byte + 1).to_string())
        .arg(&src_path)
        .output()
        .expect("run goals mid-utf8 offset");
    assert_eq!(mid_utf8.status.code(), Some(0), "{mid_utf8:?}");

    // 5. Mutual-exclusion usage error: `--json` + `--tui` must exit 2.
    let conflict = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["goals", "--json", "--tui"])
        .arg(&src_path)
        .output()
        .expect("run conflicting goals flags");
    assert_eq!(conflict.status.code(), Some(2), "{conflict:?}");
}
