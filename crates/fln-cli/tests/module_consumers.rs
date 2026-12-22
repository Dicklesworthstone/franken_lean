#![forbid(unsafe_code)]
//! Real-binary end-to-end regression suite for checked module consumers
//! (`fln-module-consumers-5x5n` / `fln-module-consumers-test-wkop`).
//!
//! Exercises the literal two-file `docs/NATIVE_LAKE.md` example (with unmodified
//! `prelude` headers) and a downstream file outside the source tree across
//! `lake build`, `fln check-source`, `fln docs`, `fln search`, `fln diff --source`,
//! `fln diff --merge`, and `fln serve-mcp`, plus every required positive/negative
//! control: raw-route failure control, header-free positive control, missing and
//! changed imports, equal names in isolated roots, invalid proofs, tight budgets,
//! unavailable inputs, stale caches, non-executing `#eval` sentinels, docstrings,
//! local visibility, and module-identity/posture-gated logical root comparisons.

use fastmcp_protocol::serde_json::{self, Value};
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc;
use std::time::{Duration, Instant};

#[path = "support/tiny_init.rs"]
mod tiny_init;

const LAKEFILE_TOML: &str = concat!(
    "name = \"checked_proofs\"\n",
    "defaultTargets = [\"Proofs\"]\n",
    "\n",
    "[[lean_lib]]\n",
    "name = \"Proofs\"\n",
);

/// Literal bytes from `docs/NATIVE_LAKE.md` (`Proofs/Base.lean`).
const PROOFS_BASE_LEAN: &str = concat!(
    "prelude\n",
    "noncomputable def Proofs.identity (A : Type) (a : A) : A := a\n",
    "theorem Proofs.keep (P : Prop) (h : P) : P := h\n",
);

/// Literal bytes from `docs/NATIVE_LAKE.md` (`Proofs.lean`).
const PROOFS_LEAN: &str = concat!(
    "prelude\n",
    "import Proofs.Base\n",
    "noncomputable def Proofs.again (A : Type) (a : A) : A := Proofs.identity A a\n",
);

/// Literal bytes from `docs/NATIVE_LAKE.md` (`consumer/Use.lean`).
const CONSUMER_USE_LEAN: &str = concat!(
    "prelude\n",
    "import Proofs\n",
    "theorem imported (P : Prop) (h : P) : P := Proofs.keep P h\n",
);

struct ScratchDir(PathBuf);

impl ScratchDir {
    fn new(tag: &str) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "fln-module-consumers-{tag}-{}-{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create scratch dir");
        Self(dir)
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

fn fln_bin() -> &'static str {
    env!("CARGO_BIN_EXE_fln")
}

fn lake_bin() -> &'static str {
    env!("CARGO_BIN_EXE_lake")
}

fn parse_json_stdout(output: &Output, label: &str) -> Value {
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    serde_json::from_str(&stdout).unwrap_or_else(|err| {
        panic!(
            "{label}: stdout is not JSON ({err})\nstatus={:?}\nstdout={stdout}\nstderr={stderr}",
            output.status.code()
        )
    })
}

fn write_native_lake_fixture(root: &Path) -> (PathBuf, PathBuf, PathBuf, PathBuf) {
    let proj = root.join("pkg");
    let outside = root.join("outside_consumer");
    fs::create_dir_all(proj.join("Proofs")).expect("mkdir Proofs");
    fs::create_dir_all(&outside).expect("mkdir outside_consumer");
    fs::write(proj.join("lakefile.toml"), LAKEFILE_TOML).expect("write lakefile.toml");
    let base_path = proj.join("Proofs/Base.lean");
    let proofs_path = proj.join("Proofs.lean");
    let use_path = outside.join("Use.lean");
    fs::write(&base_path, PROOFS_BASE_LEAN).expect("write Proofs/Base.lean");
    fs::write(&proofs_path, PROOFS_LEAN).expect("write Proofs.lean");
    fs::write(&use_path, CONSUMER_USE_LEAN).expect("write outside Use.lean");
    (proj, base_path, proofs_path, use_path)
}

fn pinned_reference_lean() -> Option<PathBuf> {
    std::env::var_os("FLN_REFERENCE_LEAN")
        .map(PathBuf::from)
        .or_else(|| {
            std::env::var_os("HOME").map(|home| {
                PathBuf::from(home)
                    .join(".elan/toolchains")
                    .join(format!("leanprover--lean4---{}", fln::OLEAN_PIN_TAG))
                    .join("bin/lean")
            })
        })
        .filter(|path| path.is_file())
}

#[test]
fn native_lake_fixture_end_to_end_across_lake_check_source_docs_search_diff_and_merge() {
    let scratch = ScratchDir::new("e2e-fixture");
    let reuse_dir = scratch.path().join("import-reuse");
    fs::create_dir_all(&reuse_dir).expect("mkdir import-reuse");
    let (proj, base_path, proofs_path, use_path) = write_native_lake_fixture(scratch.path());

    // 1. Negative control: old raw batch route MUST fail the unchanged `prelude` fixture at byte 0.
    let raw_limits = fln::EngineExecutionLimits::for_stack_bytes(16 * 1024 * 1024);
    let raw_err = fln::Engine::from_environment(fln::Environment::new())
        .execute_source_commands_with_checks(
            PROOFS_BASE_LEAN.as_bytes(),
            &fln::KVMap::new(),
            raw_limits,
        )
        .expect_err("old raw route must fail unchanged prelude fixture");
    assert!(
        raw_err.to_string().contains("byte 0"),
        "expected command 0 byte 0 failure on raw route, got: {raw_err}"
    );

    // 2. Build real `.olean` artifacts with `lake build +Proofs:olean`.
    let build = Command::new(lake_bin())
        .current_dir(&proj)
        .env("FLN_IMPORT_REUSE_DIR", &reuse_dir)
        .args(["build", "+Proofs:olean"])
        .output()
        .expect("run lake build +Proofs:olean");
    assert_eq!(
        build.status.code(),
        Some(0),
        "lake build failed: stdout={} stderr={}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    let lib_dir = proj.join(".lake/build/lib/lean");
    let base_olean = lib_dir.join("Proofs/Base.olean");
    let proofs_olean = lib_dir.join("Proofs.olean");
    assert!(base_olean.is_file(), "missing {}", base_olean.display());
    assert!(proofs_olean.is_file(), "missing {}", proofs_olean.display());

    // 3. Pinned Lean accepts the outside consumer against emitted artifacts when installed.
    if let Some(ref_lean) = pinned_reference_lean() {
        let pin_check = Command::new(&ref_lean)
            .env("LEAN_PATH", &lib_dir)
            .arg(&use_path)
            .output()
            .expect("run pinned lean on outside consumer");
        assert_eq!(
            pin_check.status.code(),
            Some(0),
            "pinned lean rejected consumer/Use.lean: stdout={} stderr={}",
            String::from_utf8_lossy(&pin_check.stdout),
            String::from_utf8_lossy(&pin_check.stderr)
        );
    } else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "FLN_REQUIRE_REFERENCE is set but pinned lean binary is absent"
        );
    }

    // 4. `fln check-source` succeeds on Base, Proofs, and downstream Use.lean via LEAN_PATH,
    //    starting from an empty base environment (never leaking coercion seed into `prelude`).
    let mut check_source_base_root = String::new();
    let mut check_source_base_initial_root = String::new();
    for (label, file, with_lean_path) in [
        ("check-source Base", &base_path, false),
        ("check-source Proofs", &proofs_path, false),
        ("check-source Use", &use_path, true),
    ] {
        let mut cmd = Command::new(fln_bin());
        cmd.env("FLN_IMPORT_REUSE_DIR", &reuse_dir)
            .args(["check-source", "--import-posture", "recheck", "--json"])
            .arg(file);
        if with_lean_path {
            cmd.env("LEAN_PATH", &lib_dir);
        }
        let out = cmd.output().expect(label);
        assert_eq!(
            out.status.code(),
            Some(0),
            "{label} failed: stdout={} stderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let json = parse_json_stdout(&out, label);
        assert_eq!(json["outcome"], "complete", "{label}: {json}");
        if label == "check-source Base" {
            check_source_base_initial_root = json["baseLogicalRoot"]
                .as_str()
                .expect("baseLogicalRoot")
                .to_owned();
            check_source_base_root = json["resultLogicalRoot"]
                .as_str()
                .expect("resultLogicalRoot")
                .to_owned();
        }
    }
    // Negative control: `prelude` with no imports must NOT leak `Nat` from the synthetic coercion seed.
    let prelude_leak = scratch.path().join("PreludeLeak.lean");
    fs::write(&prelude_leak, "prelude\ndef leak : Nat := 1\n").expect("write PreludeLeak.lean");
    let leak_out = Command::new(fln_bin())
        .args(["check-source", "--json"])
        .arg(&prelude_leak)
        .output()
        .expect("check-source prelude leak");
    assert_ne!(
        leak_out.status.code(),
        Some(0),
        "prelude module must not silently receive coercion-seed Nat: {leak_out:?}"
    );

    // 5. `fln docs --format both` on `Proofs/Base.lean`: real HTML + PDF, both names, exact spans.
    let base_docs_dir = scratch.path().join("docs_base");
    let base_docs = Command::new(fln_bin())
        .env("FLN_IMPORT_REUSE_DIR", &reuse_dir)
        .args([
            "docs",
            "--format",
            "both",
            "--import-posture",
            "recheck",
            "--out",
        ])
        .arg(&base_docs_dir)
        .arg("--json")
        .arg(&base_path)
        .output()
        .expect("run fln docs on Proofs/Base.lean");
    assert_eq!(base_docs.status.code(), Some(0), "{base_docs:?}");
    let base_docs_json = parse_json_stdout(&base_docs, "docs Base");
    assert_eq!(base_docs_json["outcome"], "rendered", "{base_docs_json}");
    assert_eq!(base_docs_json["declarations"], 2, "{base_docs_json}");
    assert_eq!(
        base_docs_json["importPosture"], "recheck",
        "{base_docs_json}"
    );
    let base_mod_detail = &base_docs_json["moduleDetails"][0];
    assert_eq!(
        base_mod_detail["module"], "Proofs.Base",
        "{base_mod_detail}"
    );
    assert_eq!(base_mod_detail["seed"], "empty", "{base_mod_detail}");
    let base_docs_root = base_mod_detail["logicalRoot"]
        .as_str()
        .expect("logicalRoot")
        .to_owned();
    assert_eq!(
        base_mod_detail["importedLogicalRoot"], check_source_base_initial_root,
        "docs and check-source must start from the same empty initial root on prelude Base.lean"
    );
    assert_eq!(
        base_docs_root, check_source_base_root,
        "docs and check-source must produce the same logical root on prelude Base.lean"
    );
    let decls = base_mod_detail["declarations"].as_array().expect("decls");
    assert_eq!(decls.len(), 2, "{decls:?}");
    assert_eq!(decls[0]["name"], "Proofs.identity");
    assert_eq!(decls[1]["name"], "Proofs.keep");
    for (decl, expected_ident, expected_line) in [
        (
            &decls[0],
            "Proofs.identity",
            "noncomputable def Proofs.identity (A : Type) (a : A) : A := a",
        ),
        (
            &decls[1],
            "Proofs.keep",
            "theorem Proofs.keep (P : Prop) (h : P) : P := h",
        ),
    ] {
        let start = decl["span"]["start"].as_u64().expect("span.start") as usize;
        let end = decl["span"]["end"].as_u64().expect("span.end") as usize;
        let sel_start = decl["span"]["selectionStart"]
            .as_u64()
            .expect("selectionStart") as usize;
        let sel_end = decl["span"]["selectionEnd"].as_u64().expect("selectionEnd") as usize;
        assert_eq!(&PROOFS_BASE_LEAN[start..end], expected_line, "{decl}");
        assert_eq!(
            &PROOFS_BASE_LEAN[sel_start..sel_end],
            expected_ident,
            "{decl}"
        );
    }
    // Verify real HTML + real PDF 1.4 artifacts for module and both declarations.
    let index_html = fs::read_to_string(base_docs_dir.join("index.html")).expect("index.html");
    assert!(index_html.contains("Proofs.identity"), "{index_html}");
    assert!(index_html.contains("Proofs.keep"), "{index_html}");
    let mut html_count = 0usize;
    let mut pdf_count = 0usize;
    for entry in fs::read_dir(&base_docs_dir).expect("read_dir docs_base") {
        let p = entry.expect("entry").path();
        if p.extension().and_then(|e| e.to_str()) == Some("html")
            && p.file_name().and_then(|n| n.to_str()) != Some("index.html")
        {
            let html = fs::read_to_string(&p).expect("read html");
            assert!(html.contains("kernel-verified"), "{}: {html}", p.display());
            html_count += 1;
        }
        if p.extension().and_then(|e| e.to_str()) == Some("pdf") {
            let pdf = fs::read(&p).expect("read pdf");
            assert!(pdf.starts_with(b"%PDF-1.4\n"), "{}", p.display());
            assert!(pdf.ends_with(b"%%EOF\n"), "{}", p.display());
            pdf_count += 1;
        }
    }
    assert_eq!(html_count, 3, "expected module + 2 decl HTML pages");
    assert_eq!(pdf_count, 3, "expected module + 2 decl PDF pages");

    // 6. `fln docs --format both` on dependency chain (`Proofs.lean` & outside `Use.lean`).
    let proofs_docs_dir = scratch.path().join("docs_proofs");
    let proofs_docs = Command::new(fln_bin())
        .env("FLN_IMPORT_REUSE_DIR", &reuse_dir)
        .args([
            "docs",
            "--format",
            "both",
            "--import-posture",
            "recheck",
            "--out",
        ])
        .arg(&proofs_docs_dir)
        .arg("--json")
        .arg(&proofs_path)
        .output()
        .expect("run fln docs on Proofs.lean");
    assert_eq!(proofs_docs.status.code(), Some(0), "{proofs_docs:?}");
    let proofs_docs_json = parse_json_stdout(&proofs_docs, "docs Proofs");
    assert_eq!(proofs_docs_json["declarations"], 1, "{proofs_docs_json}");
    assert_eq!(
        proofs_docs_json["moduleDetails"][0]["declarations"][0]["name"],
        "Proofs.again"
    );
    // Unrelated imported declarations must NOT leak into Proofs.lean's declaration list.
    assert_eq!(
        proofs_docs_json["moduleDetails"][0]["imports"],
        serde_json::json!(["Proofs.Base"])
    );

    let use_docs_dir = scratch.path().join("docs_use");
    let use_docs = Command::new(fln_bin())
        .env("FLN_IMPORT_REUSE_DIR", &reuse_dir)
        .env("LEAN_PATH", &lib_dir)
        .args([
            "docs",
            "--format",
            "both",
            "--import-posture",
            "reuse-verified",
            "--out",
        ])
        .arg(&use_docs_dir)
        .arg("--json")
        .arg(&use_path)
        .output()
        .expect("run fln docs on outside consumer/Use.lean");
    assert_eq!(use_docs.status.code(), Some(0), "{use_docs:?}");
    let use_docs_json = parse_json_stdout(&use_docs, "docs Use");
    assert_eq!(use_docs_json["declarations"], 1, "{use_docs_json}");
    assert_eq!(
        use_docs_json["moduleDetails"][0]["declarations"][0]["name"],
        "imported"
    );
    assert_eq!(
        use_docs_json["moduleDetails"][0]["imports"],
        serde_json::json!(["Proofs"])
    );

    // 7. `fln search` (`--text` AND `--pattern`) on `Proofs/Base.lean` agrees with `Base.olean`.
    for (mode_flag, query, expected_name) in [
        ("--text", "identity", "Proofs.identity"),
        ("--text", "keep", "Proofs.keep"),
        ("--pattern", "_ -> _ -> _", "Proofs.identity"),
    ] {
        let lean_search = Command::new(fln_bin())
            .env("FLN_IMPORT_REUSE_DIR", &reuse_dir)
            .args([
                "search",
                mode_flag,
                "--import-posture",
                "recheck",
                "--json",
                query,
            ])
            .arg(&base_path)
            .output()
            .expect("fln search on Base.lean");
        assert_eq!(lean_search.status.code(), Some(0), "{lean_search:?}");
        let lean_json = parse_json_stdout(&lean_search, "search Base.lean");

        let olean_search = Command::new(fln_bin())
            .args(["search", mode_flag, "--json", query])
            .arg(&base_olean)
            .output()
            .expect("fln search on Base.olean");
        assert_eq!(olean_search.status.code(), Some(0), "{olean_search:?}");
        let olean_json = parse_json_stdout(&olean_search, "search Base.olean");

        let names = |v: &Value| -> Vec<String> {
            v["candidates"]
                .as_array()
                .expect("candidates")
                .iter()
                .map(|c| c["name"].as_str().expect("name").to_owned())
                .collect()
        };
        let lean_names = names(&lean_json);
        let olean_names = names(&olean_json);
        assert_eq!(
            lean_names, olean_names,
            "search mismatch between Base.lean and Base.olean for {mode_flag} {query:?}: lean={lean_json} olean={olean_json}"
        );
        assert!(
            lean_names.iter().any(|n| n == expected_name),
            "missing `{expected_name}` for {mode_flag} {query:?}: {lean_names:?}"
        );
        // Logical root of `Base.lean` under equal module identity (`Proofs.Base`) and posture (`recheck`)
        // matches `fln docs` on the identical source bytes.
        assert_eq!(
            lean_json["sources"][0]["module"], "Proofs.Base",
            "{lean_json}"
        );
        assert_eq!(
            lean_json["sources"][0]["logicalRoot"], base_docs_root,
            "{lean_json}"
        );
    }

    // Searching `Use.lean` via LEAN_PATH indexes ONLY `imported` (never leaks Proofs.identity/keep/again).
    let use_search = Command::new(fln_bin())
        .env("FLN_IMPORT_REUSE_DIR", &reuse_dir)
        .env("LEAN_PATH", &lib_dir)
        .args(["search", "--text", "--json", "imported"])
        .arg(&use_path)
        .output()
        .expect("fln search Use.lean");
    assert_eq!(use_search.status.code(), Some(0), "{use_search:?}");
    let use_search_json = parse_json_stdout(&use_search, "search Use.lean");
    assert_eq!(
        use_search_json["indexedDeclarations"], 1,
        "{use_search_json}"
    );
    assert_eq!(
        use_search_json["candidates"][0]["name"], "imported",
        "{use_search_json}"
    );

    // 8. `fln diff --source`: empty self-diff on Base, Proofs, and Use.lean.
    let self_diff = Command::new(fln_bin())
        .env("FLN_IMPORT_REUSE_DIR", &reuse_dir)
        .args(["diff", "--source", "--import-posture", "recheck", "--json"])
        .arg(&base_path)
        .arg(&base_path)
        .output()
        .expect("fln diff --source self Base");
    assert_eq!(self_diff.status.code(), Some(0), "{self_diff:?}");
    let self_diff_json = parse_json_stdout(&self_diff, "self diff Base");
    assert_eq!(self_diff_json["unchanged"], true, "{self_diff_json}");
    assert_eq!(
        self_diff_json["allChangesProofOnly"], true,
        "{self_diff_json}"
    );
    assert_eq!(
        self_diff_json["logicalRootsComparable"], true,
        "{self_diff_json}"
    );
    assert_eq!(
        self_diff_json["leftLogicalRoot"], self_diff_json["rightLogicalRoot"],
        "{self_diff_json}"
    );
    assert_eq!(
        self_diff_json["leftLogicalRoot"], base_docs_root,
        "equal module identity + posture must produce equal logical root across docs, search, diff"
    );

    let use_self_diff = Command::new(fln_bin())
        .env("FLN_IMPORT_REUSE_DIR", &reuse_dir)
        .env("LEAN_PATH", &lib_dir)
        .args(["diff", "--source", "--json"])
        .arg(&use_path)
        .arg(&use_path)
        .output()
        .expect("fln diff --source self Use");
    assert_eq!(use_self_diff.status.code(), Some(0), "{use_self_diff:?}");
    let use_self_json = parse_json_stdout(&use_self_diff, "self diff Use");
    assert_eq!(use_self_json["unchanged"], true, "{use_self_json}");
    assert_eq!(
        use_self_json["logicalRootsComparable"], true,
        "{use_self_json}"
    );

    // 9. Intentional change + proof-only change + clean 3-way merge + conflicting 3-way merge
    //    (all preserving the unmodified `prelude` header).
    let merge_dir = scratch.path().join("merge_cases");
    fs::create_dir_all(&merge_dir).expect("mkdir merge_cases");
    let m_base = merge_dir.join("Base.lean");
    let m_proof_only = merge_dir.join("ProofOnly.lean");
    let m_left = merge_dir.join("Left.lean");
    let m_right = merge_dir.join("Right.lean");
    let m_conflict = merge_dir.join("Conflict.lean");
    fs::write(&m_base, PROOFS_BASE_LEAN).expect("write m_base");
    fs::write(
        &m_proof_only,
        concat!(
            "prelude\n",
            "noncomputable def Proofs.identity (A : Type) (a : A) : A := a\n",
            "theorem Proofs.keep (P : Prop) (h : P) : P := (fun (x : P) => x) h\n",
        ),
    )
    .expect("write m_proof_only");
    fs::write(
        &m_left,
        format!(
            "{PROOFS_BASE_LEAN}noncomputable def Proofs.leftOnly (A : Type) (a : A) : A := a\n"
        ),
    )
    .expect("write m_left");
    fs::write(
        &m_right,
        format!("{PROOFS_BASE_LEAN}theorem Proofs.rightOnly (P : Prop) (h : P) : P := h\n"),
    )
    .expect("write m_right");
    fs::write(
        &m_conflict,
        concat!(
            "prelude\n",
            "noncomputable def Proofs.identity (A : Type) (a : A) : A := a\n",
            "theorem Proofs.keep (P : Prop) (h : P) : P := h\n",
            "noncomputable def Proofs.leftOnly (A : Type) (a : A) : A := Proofs.identity A a\n",
        ),
    )
    .expect("write m_conflict");

    // Different standalone file identities (`Base` vs `ProofOnly`) MUST report `logicalRootsComparable: false`.
    let proof_diff = Command::new(fln_bin())
        .args(["diff", "--source", "--json"])
        .arg(&m_base)
        .arg(&m_proof_only)
        .output()
        .expect("fln diff --source proof-only");
    assert_eq!(proof_diff.status.code(), Some(0), "{proof_diff:?}");
    let proof_diff_json = parse_json_stdout(&proof_diff, "diff proof-only");
    assert_eq!(proof_diff_json["unchanged"], false, "{proof_diff_json}");
    assert_eq!(
        proof_diff_json["allChangesProofOnly"], true,
        "{proof_diff_json}"
    );
    assert_eq!(
        proof_diff_json["logicalRootsComparable"], false,
        "distinct module identities must not treat logical roots as directly comparable: {proof_diff_json}"
    );

    let sem_diff = Command::new(fln_bin())
        .args(["diff", "--source", "--json"])
        .arg(&m_base)
        .arg(&m_left)
        .output()
        .expect("fln diff --source intentional change");
    assert_eq!(sem_diff.status.code(), Some(0), "{sem_diff:?}");
    let sem_diff_json = parse_json_stdout(&sem_diff, "diff intentional");
    assert_eq!(sem_diff_json["unchanged"], false, "{sem_diff_json}");
    assert_eq!(
        sem_diff_json["allChangesProofOnly"], false,
        "{sem_diff_json}"
    );
    assert_eq!(
        sem_diff_json["added"],
        serde_json::json!(["Proofs.leftOnly"]),
        "{sem_diff_json}"
    );

    // Clean commuting three-way merge.
    let clean_merge = Command::new(fln_bin())
        .args(["diff", "--merge", "--json"])
        .arg(&m_base)
        .arg(&m_left)
        .arg(&m_right)
        .output()
        .expect("fln diff --merge clean");
    assert_eq!(clean_merge.status.code(), Some(0), "{clean_merge:?}");
    let clean_merge_json = parse_json_stdout(&clean_merge, "merge clean");
    assert_eq!(clean_merge_json["outcome"], "merged", "{clean_merge_json}");
    assert_eq!(
        clean_merge_json["declarations"],
        serde_json::json!([
            "Proofs.identity",
            "Proofs.keep",
            "Proofs.leftOnly",
            "Proofs.rightOnly"
        ]),
        "{clean_merge_json}"
    );

    // Conflicting three-way merge (same-declaration divergence on `Proofs.leftOnly`).
    let blocked_merge = Command::new(fln_bin())
        .args(["diff", "--merge", "--json"])
        .arg(&m_base)
        .arg(&m_left)
        .arg(&m_conflict)
        .output()
        .expect("fln diff --merge conflict");
    assert_eq!(blocked_merge.status.code(), Some(1), "{blocked_merge:?}");
    let blocked_json = parse_json_stdout(&blocked_merge, "merge conflict");
    assert_eq!(blocked_json["outcome"], "blocked", "{blocked_json}");
    assert_eq!(
        blocked_json["conflicts"][0]["kind"], "same-declaration-divergence",
        "{blocked_json}"
    );
    assert_eq!(
        blocked_json["conflicts"][0]["name"], "Proofs.leftOnly",
        "{blocked_json}"
    );

    // 10. Header-free positive control: without `prelude` the file imports `Init`, and it still
    //     succeeds across all consumers.
    let no_header = scratch.path().join("HeaderFree.lean");
    let no_header_src = PROOFS_BASE_LEAN
        .strip_prefix("prelude\n")
        .expect("prelude prefix");
    fs::write(&no_header, no_header_src).expect("write HeaderFree.lean");
    let hf_check_source = Command::new(fln_bin())
        .args(["check-source", "--json"])
        .arg(&no_header)
        .output()
        .expect("check-source header-free");
    assert_eq!(
        hf_check_source.status.code(),
        Some(0),
        "{hf_check_source:?}"
    );
    let hf_cs_json = parse_json_stdout(&hf_check_source, "check-source header-free");
    // Legacy headerless `check-source` uses the synthetic coercion seed, so its base and result
    // roots intentionally differ from the empty-seed `prelude` check — proving clients must
    // compare seed/baseLogicalRoot before reusing roots across contexts.
    assert_ne!(
        hf_cs_json["baseLogicalRoot"], check_source_base_initial_root,
        "headerless check-source uses coercion seed, distinct from empty prelude root"
    );
    assert_ne!(
        hf_cs_json["resultLogicalRoot"], check_source_base_root,
        "cross-seed logical roots must remain distinct"
    );
    let hf_docs = Command::new(fln_bin())
        .envs(tiny_init::environment())
        .args(["docs", "--format", "both", "--out"])
        .arg(scratch.path().join("hf_docs"))
        .arg("--json")
        .arg(&no_header)
        .output()
        .expect("docs header-free");
    assert_eq!(hf_docs.status.code(), Some(0), "{hf_docs:?}");
    let hf_docs_json = parse_json_stdout(&hf_docs, "docs header-free");
    assert_eq!(hf_docs_json["moduleDetails"][0]["seed"], "empty");
    assert_eq!(hf_docs_json["moduleDetails"][0]["prelude"], false);
    assert_ne!(
        hf_docs_json["moduleDetails"][0]["logicalRoot"], base_docs_root,
        "the root of a file that imports `Init` covers that closure too"
    );
    let hf_search = Command::new(fln_bin())
        .envs(tiny_init::environment())
        .args(["search", "--text", "--json", "identity"])
        .arg(&no_header)
        .output()
        .expect("search header-free");
    assert_eq!(hf_search.status.code(), Some(0), "{hf_search:?}");
    let hf_diff = Command::new(fln_bin())
        .envs(tiny_init::environment())
        .args(["diff", "--source", "--json"])
        .arg(&no_header)
        .arg(&no_header)
        .output()
        .expect("diff header-free");
    assert_eq!(hf_diff.status.code(), Some(0), "{hf_diff:?}");
    assert_eq!(
        parse_json_stdout(&hf_diff, "diff header-free")["unchanged"],
        true
    );
    // Cross-context diff (`Proofs/Base.lean` vs `HeaderFree.lean`) MUST refuse root comparison
    // (`logicalRootsComparable: false`) because their module identities differ (`Proofs.Base` vs `HeaderFree`).
    let cross_diff = Command::new(fln_bin())
        .envs(tiny_init::environment())
        .args(["diff", "--source", "--json"])
        .arg(&base_path)
        .arg(&no_header)
        .output()
        .expect("diff Base vs HeaderFree");
    assert_eq!(cross_diff.status.code(), Some(0), "{cross_diff:?}");
    let cross_json = parse_json_stdout(&cross_diff, "diff Base vs HeaderFree");
    assert_eq!(cross_json["logicalRootsComparable"], false, "{cross_json}");
}

#[test]
fn missing_and_changed_imports_invalidate_docs_diff_and_merge() {
    let scratch = ScratchDir::new("imports-invalidation");
    let (proj_a, base_a, proofs_a, use_a) = write_native_lake_fixture(&scratch.path().join("a"));
    let (_proj_b, base_b, proofs_b, _use_b) = write_native_lake_fixture(&scratch.path().join("b"));
    let (_proj_c, base_c, proofs_c, _use_c) = write_native_lake_fixture(&scratch.path().join("c"));

    // 1. Missing import: `Use.lean` without `LEAN_PATH` MUST fail across docs, search, diff, merge
    //    and NEVER publish fresh docs, a valid search index, or a successful empty diff.
    let bad_docs_dir = scratch.path().join("missing_import_docs");
    let docs_missing = Command::new(fln_bin())
        .env_remove("LEAN_PATH")
        .args(["docs", "--format", "both", "--out"])
        .arg(&bad_docs_dir)
        .arg("--json")
        .arg(&use_a)
        .output()
        .expect("docs missing import");
    assert_eq!(docs_missing.status.code(), Some(1), "{docs_missing:?}");
    assert!(!bad_docs_dir.join("index.html").exists());

    let search_missing = Command::new(fln_bin())
        .env_remove("LEAN_PATH")
        .args(["search", "--text", "--json", "imported"])
        .arg(&use_a)
        .output()
        .expect("search missing import");
    assert_eq!(search_missing.status.code(), Some(1), "{search_missing:?}");
    assert_eq!(
        parse_json_stdout(&search_missing, "search missing")["outcome"],
        "failed"
    );

    let diff_missing = Command::new(fln_bin())
        .env_remove("LEAN_PATH")
        .args(["diff", "--source", "--json"])
        .arg(&use_a)
        .arg(&use_a)
        .output()
        .expect("diff missing import");
    assert_eq!(diff_missing.status.code(), Some(1), "{diff_missing:?}");
    assert_eq!(
        parse_json_stdout(&diff_missing, "diff missing")["outcome"],
        "failed"
    );

    // 2. Incremental `fln docs`: unchanged rerun skips all pages; editing ONLY imported
    //    `Proofs/Base.lean` (leaving `Proofs.lean` byte-identical) invalidates and re-renders.
    let inc_dir = scratch.path().join("inc_docs");
    let first = Command::new(fln_bin())
        .args(["docs", "--format", "both", "--out"])
        .arg(&inc_dir)
        .arg("--json")
        .arg(&proofs_a)
        .output()
        .expect("docs first");
    assert_eq!(first.status.code(), Some(0), "{first:?}");
    let first_json = parse_json_stdout(&first, "inc first");
    assert_eq!(first_json["pagesRendered"], 2, "{first_json}");
    assert_eq!(first_json["pagesSkipped"], 0, "{first_json}");

    let second = Command::new(fln_bin())
        .args(["docs", "--format", "both", "--incremental", "--out"])
        .arg(&inc_dir)
        .arg("--json")
        .arg(&proofs_a)
        .output()
        .expect("docs incremental hit");
    assert_eq!(second.status.code(), Some(0), "{second:?}");
    let second_json = parse_json_stdout(&second, "inc second");
    assert_eq!(second_json["pagesRendered"], 0, "{second_json}");
    assert_eq!(second_json["pagesSkipped"], 2, "{second_json}");

    // Tamper an on-disk HTML page while leaving `folio-manifest.json` untouched -> stale cache
    // MUST be detected and re-rendered.
    let tampered_html = fs::read_dir(&inc_dir)
        .expect("read inc_dir")
        .filter_map(Result::ok)
        .map(|e| e.path())
        .find(|p| {
            p.file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n.starts_with("mod-") && n.ends_with(".html"))
        })
        .expect("find mod html");
    fs::write(&tampered_html, "<html>stale tampered cache</html>").expect("tamper html");
    let after_tamper = Command::new(fln_bin())
        .args(["docs", "--format", "both", "--incremental", "--out"])
        .arg(&inc_dir)
        .arg("--json")
        .arg(&proofs_a)
        .output()
        .expect("docs after tamper");
    assert_eq!(after_tamper.status.code(), Some(0), "{after_tamper:?}");
    let after_tamper_json = parse_json_stdout(&after_tamper, "inc after tamper");
    assert!(
        after_tamper_json["pagesRendered"].as_u64().unwrap_or(0) >= 1,
        "tampered on-disk HTML must invalidate incremental cache: {after_tamper_json}"
    );
    assert!(
        fs::read_to_string(&tampered_html)
            .expect("re-read repaired html")
            .contains("kernel-verified")
    );

    // Now edit ONLY `Proofs/Base.lean` (leave `Proofs.lean` untouched) -> must re-render ALL pages!
    let _ = proj_a;
    fs::write(
        &base_a,
        format!("{PROOFS_BASE_LEAN}theorem Proofs.addedInBase (P : Prop) (h : P) : P := h\n"),
    )
    .expect("edit Base.lean only");
    let after_import_edit = Command::new(fln_bin())
        .args(["docs", "--format", "both", "--incremental", "--out"])
        .arg(&inc_dir)
        .arg("--json")
        .arg(&proofs_a)
        .output()
        .expect("docs after import-only edit");
    assert_eq!(
        after_import_edit.status.code(),
        Some(0),
        "{after_import_edit:?}"
    );
    let after_imp_json = parse_json_stdout(&after_import_edit, "inc after import edit");
    assert_eq!(after_imp_json["pagesRendered"], 2, "{after_imp_json}");
    assert_eq!(after_imp_json["pagesSkipped"], 0, "{after_imp_json}");
    assert_ne!(
        first_json["logicalRoot"], after_imp_json["logicalRoot"],
        "import-only edit must change logicalRoot"
    );

    // 3. `fln diff --source` when ONLY the imported `Base.lean` changed between isolated roots:
    //    `proofs_b` vs `proofs_c` have identical `Proofs.lean` text, but `base_c` edits `Proofs.identity`.
    fs::write(
        &base_c,
        concat!(
            "prelude\n",
            "noncomputable def Proofs.identity (A : Type) (a : A) : A := (fun (x : A) => x) a\n",
            "theorem Proofs.keep (P : Prop) (h : P) : P := h\n",
        ),
    )
    .expect("edit base_c");
    let imp_diff = Command::new(fln_bin())
        .args(["diff", "--source", "--json"])
        .arg(&proofs_b)
        .arg(&proofs_c)
        .output()
        .expect("diff import-only change");
    assert_eq!(imp_diff.status.code(), Some(0), "{imp_diff:?}");
    let imp_diff_json = parse_json_stdout(&imp_diff, "diff import-only change");
    assert_eq!(imp_diff_json["unchanged"], false, "{imp_diff_json}");
    assert_eq!(imp_diff_json["importsChanged"], true, "{imp_diff_json}");
    assert_eq!(
        imp_diff_json["importedRootChanged"], true,
        "{imp_diff_json}"
    );
    assert_eq!(
        imp_diff_json["logicalRootsComparable"], true,
        "both are module `Proofs` under identical posture: {imp_diff_json}"
    );
    assert_ne!(
        imp_diff_json["leftLogicalRoot"], imp_diff_json["rightLogicalRoot"],
        "{imp_diff_json}"
    );
    assert_eq!(
        imp_diff_json["modified"][0]["name"], "Proofs.again",
        "downstream consumer reading edited imported def must be flagged modified: {imp_diff_json}"
    );

    // 4. `fln diff --merge` blocks divergent import changes (`proofs_b` base, `proofs_a` left, `proofs_c` right).
    let _ = base_b;
    let imp_merge = Command::new(fln_bin())
        .args(["diff", "--merge", "--json"])
        .arg(&proofs_b)
        .arg(&proofs_a)
        .arg(&proofs_c)
        .output()
        .expect("merge import divergence");
    assert_eq!(imp_merge.status.code(), Some(1), "{imp_merge:?}");
    let imp_merge_json = parse_json_stdout(&imp_merge, "merge import divergence");
    assert_eq!(imp_merge_json["outcome"], "blocked", "{imp_merge_json}");
    let conflicts = imp_merge_json["conflicts"].as_array().expect("conflicts");
    assert!(
        conflicts.iter().any(|c| c["kind"] == "import-divergence"),
        "expected import-divergence conflict: {imp_merge_json}"
    );
}

#[test]
fn equal_names_in_isolated_roots_docstrings_private_visibility_budgets_invalid_proofs_and_eval_sentinel()
 {
    let scratch = ScratchDir::new("controls");

    // 1. Equal names in isolated roots (`root_a/Same.lean` vs `root_b/Same.lean`).
    let root_a = scratch.path().join("root_a");
    let root_b = scratch.path().join("root_b");
    fs::create_dir_all(&root_a).expect("mkdir root_a");
    fs::create_dir_all(&root_b).expect("mkdir root_b");
    let same_a = root_a.join("Same.lean");
    let same_b = root_b.join("Same.lean");
    fs::write(
        &same_a,
        concat!(
            "prelude\n",
            "/-! Isolated root A. -/\n",
            "/-- Doc from root A. -/\n",
            "def Shared.val (P : Prop) (h : P) : P := h\n",
            "/-- Private helper in root A. -/\n",
            "private def hidden (P : Prop) (h : P) : P := Shared.val P h\n",
        ),
    )
    .expect("write same_a");
    fs::write(
        &same_b,
        concat!(
            "prelude\n",
            "/-! Isolated root B. -/\n",
            "/-- Doc from root B. -/\n",
            "def Shared.val (A : Type) (a : A) : A := a\n",
        ),
    )
    .expect("write same_b");

    // Search MUST keep both isolated `Shared.val` entries separate (zero clobbering).
    let isolated_search = Command::new(fln_bin())
        .args(["search", "--text", "--json", "Shared.val"])
        .arg(&same_a)
        .arg(&same_b)
        .output()
        .expect("search equal names in isolated roots");
    assert_eq!(
        isolated_search.status.code(),
        Some(0),
        "{isolated_search:?}"
    );
    let iso_json = parse_json_stdout(&isolated_search, "isolated search");
    let cands = iso_json["candidates"].as_array().expect("candidates");
    let shared_hits: Vec<&Value> = cands.iter().filter(|c| c["name"] == "Shared.val").collect();
    assert_eq!(
        shared_hits.len(),
        2,
        "equal names in isolated roots must stay separated: {iso_json}"
    );
    assert_ne!(
        shared_hits[0]["source"], shared_hits[1]["source"],
        "{iso_json}"
    );
    assert_ne!(
        shared_hits[0]["logicalRoot"], shared_hits[1]["logicalRoot"],
        "{iso_json}"
    );

    // Search MUST find docstring terms AND report local visibility (`isPrivate: true`).
    let doc_search = Command::new(fln_bin())
        .args(["search", "--text", "--json", "Private helper"])
        .arg(&same_a)
        .output()
        .expect("search docstring + private");
    assert_eq!(doc_search.status.code(), Some(0), "{doc_search:?}");
    let doc_json = parse_json_stdout(&doc_search, "search docstring");
    let hidden_hit = doc_json["candidates"]
        .as_array()
        .expect("candidates")
        .iter()
        .find(|c| c["name"] == "hidden")
        .unwrap_or_else(|| panic!("expected `hidden` match via docstring: {doc_json}"));
    assert_eq!(hidden_hit["isPrivate"], true, "{hidden_hit}");

    // Docs across both isolated roots MUST render BOTH modules and BOTH `Shared.val` pages.
    let iso_docs_dir = scratch.path().join("iso_docs");
    let iso_docs = Command::new(fln_bin())
        .args(["docs", "--format", "both", "--out"])
        .arg(&iso_docs_dir)
        .arg("--json")
        .arg(&same_a)
        .arg(&same_b)
        .output()
        .expect("docs equal names in isolated roots");
    assert_eq!(iso_docs.status.code(), Some(0), "{iso_docs:?}");
    let iso_docs_json = parse_json_stdout(&iso_docs, "isolated docs");
    assert_eq!(iso_docs_json["modules"], 2, "{iso_docs_json}");
    assert_eq!(iso_docs_json["declarations"], 3, "{iso_docs_json}");
    assert_eq!(
        iso_docs_json["pagesRendered"], 5,
        "2 modules + 3 distinct decl pages (no dropped collision): {iso_docs_json}"
    );
    assert_eq!(
        iso_docs_json["moduleDetails"][0]["declarations"][0]["docstring"],
        "Doc from root A."
    );
    assert_eq!(
        iso_docs_json["moduleDetails"][0]["declarations"][1]["isPrivate"],
        true
    );

    // 2. Non-executing `#eval` sentinel: NEVER executes and fails closed across all CLI consumers.
    let eval_file = scratch.path().join("EvalSentinel.lean");
    fs::write(
        &eval_file,
        concat!(
            "prelude\n",
            "def ok (P : Prop) (h : P) : P := h\n",
            "#eval ok\n",
        ),
    )
    .expect("write EvalSentinel.lean");
    let eval_docs_dir = scratch.path().join("eval_docs");
    for (label, args) in [
        (
            "docs eval sentinel",
            vec![
                "docs".to_owned(),
                "--format".to_owned(),
                "both".to_owned(),
                "--out".to_owned(),
                eval_docs_dir.display().to_string(),
                "--json".to_owned(),
                eval_file.display().to_string(),
            ],
        ),
        (
            "search eval sentinel",
            vec![
                "search".to_owned(),
                "--text".to_owned(),
                "--json".to_owned(),
                "ok".to_owned(),
                eval_file.display().to_string(),
            ],
        ),
        (
            "diff eval sentinel",
            vec![
                "diff".to_owned(),
                "--source".to_owned(),
                "--json".to_owned(),
                eval_file.display().to_string(),
                eval_file.display().to_string(),
            ],
        ),
        (
            "merge eval sentinel",
            vec![
                "diff".to_owned(),
                "--merge".to_owned(),
                "--json".to_owned(),
                eval_file.display().to_string(),
                eval_file.display().to_string(),
                eval_file.display().to_string(),
            ],
        ),
    ] {
        let out = Command::new(fln_bin()).args(&args).output().expect(label);
        assert_ne!(
            out.status.code(),
            Some(0),
            "{label} must fail closed: {out:?}"
        );
        let j = parse_json_stdout(&out, label);
        assert_eq!(j["outcome"], "failed", "{label}: {j}");
    }
    assert!(
        !eval_docs_dir.join("index.html").exists(),
        "eval sentinel failure must not publish docs"
    );

    // 3. Invalid proof MUST NOT overwrite existing docs or publish fresh docs / index / empty diff.
    let invalid_file = scratch.path().join("InvalidProof.lean");
    fs::write(
        &invalid_file,
        "prelude\ntheorem bogus (P : Prop) (Q : Prop) (h : P) : Q := h\n",
    )
    .expect("write InvalidProof.lean");
    let preserved_docs = scratch.path().join("preserved_docs");
    let seed_ok = Command::new(fln_bin())
        .args(["docs", "--format", "html", "--out"])
        .arg(&preserved_docs)
        .arg("--json")
        .arg(&same_b)
        .output()
        .expect("seed docs");
    assert_eq!(seed_ok.status.code(), Some(0));
    let before_manifest =
        fs::read_to_string(preserved_docs.join("folio-manifest.json")).expect("read manifest");

    let bad_docs = Command::new(fln_bin())
        .args(["docs", "--format", "both", "--out"])
        .arg(&preserved_docs)
        .arg("--json")
        .arg(&invalid_file)
        .output()
        .expect("docs invalid proof");
    assert_eq!(bad_docs.status.code(), Some(1), "{bad_docs:?}");
    let bad_docs_json = parse_json_stdout(&bad_docs, "docs invalid proof");
    assert_eq!(bad_docs_json["class"], "check-rejected", "{bad_docs_json}");
    assert_eq!(
        fs::read_to_string(preserved_docs.join("folio-manifest.json")).expect("manifest unchanged"),
        before_manifest,
        "failed check must not touch or publish fresh docs"
    );

    let bad_search = Command::new(fln_bin())
        .args(["search", "--text", "--json", "bogus"])
        .arg(&invalid_file)
        .output()
        .expect("search invalid proof");
    assert_eq!(bad_search.status.code(), Some(1), "{bad_search:?}");
    assert_eq!(
        parse_json_stdout(&bad_search, "search invalid")["class"],
        "check-rejected"
    );

    let bad_diff = Command::new(fln_bin())
        .args(["diff", "--source", "--json"])
        .arg(&invalid_file)
        .arg(&invalid_file)
        .output()
        .expect("diff invalid proof");
    assert_eq!(bad_diff.status.code(), Some(1), "{bad_diff:?}");
    assert_eq!(
        parse_json_stdout(&bad_diff, "diff invalid")["class"],
        "check-rejected"
    );

    // 4. Budgets (`--max-bytes`) and unavailable inputs remain visible as incomplete (`incomplete: true`).
    for (label, args) in [
        (
            "docs budget",
            vec![
                "docs".to_owned(),
                "--max-bytes".to_owned(),
                "16".to_owned(),
                "--out".to_owned(),
                scratch.path().join("budget_docs").display().to_string(),
                "--json".to_owned(),
                same_a.display().to_string(),
            ],
        ),
        (
            "search budget",
            vec![
                "search".to_owned(),
                "--max-bytes".to_owned(),
                "16".to_owned(),
                "--json".to_owned(),
                "Shared".to_owned(),
                same_a.display().to_string(),
            ],
        ),
        (
            "diff budget",
            vec![
                "diff".to_owned(),
                "--source".to_owned(),
                "--max-bytes".to_owned(),
                "16".to_owned(),
                "--json".to_owned(),
                same_a.display().to_string(),
                same_a.display().to_string(),
            ],
        ),
    ] {
        let out = Command::new(fln_bin()).args(&args).output().expect(label);
        assert_eq!(
            out.status.code(),
            Some(3),
            "{label} must exit 3 (resource/incomplete): {out:?}"
        );
        let j = parse_json_stdout(&out, label);
        assert_eq!(j["class"], "resource", "{label}: {j}");
        assert_eq!(j["incomplete"], true, "{label}: {j}");
    }

    let missing_path = scratch.path().join("does_not_exist.lean");
    for (label, args) in [
        (
            "docs unavailable",
            vec![
                "docs".to_owned(),
                "--out".to_owned(),
                scratch.path().join("missing_docs").display().to_string(),
                "--json".to_owned(),
                missing_path.display().to_string(),
            ],
        ),
        (
            "search unavailable",
            vec![
                "search".to_owned(),
                "--json".to_owned(),
                "anything".to_owned(),
                missing_path.display().to_string(),
            ],
        ),
        (
            "diff unavailable",
            vec![
                "diff".to_owned(),
                "--source".to_owned(),
                "--json".to_owned(),
                missing_path.display().to_string(),
                missing_path.display().to_string(),
            ],
        ),
    ] {
        let out = Command::new(fln_bin()).args(&args).output().expect(label);
        assert_eq!(
            out.status.code(),
            Some(2),
            "{label} must exit 2 (io/unavailable): {out:?}"
        );
        let j = parse_json_stdout(&out, label);
        assert_eq!(j["class"], "io", "{label}: {j}");
        assert_eq!(j["incomplete"], true, "{label}: {j}");
    }
}

#[test]
fn mcp_check_source_accepts_unmodified_prelude_fixture_and_refuses_eval_sentinel() {
    let mut child = Command::new(fln_bin())
        .arg("serve-mcp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn fln serve-mcp");
    let mut stdin = child.stdin.take().expect("stdin");
    let stdout = child.stdout.take().expect("stdout");
    let mut stderr_pipe = child.stderr.take().expect("stderr");

    let (tx, rx) = mpsc::channel();
    std::thread::spawn(move || {
        for line in BufReader::new(stdout).lines().map_while(Result::ok) {
            if tx.send(line).is_err() {
                break;
            }
        }
    });
    let stderr_thread = std::thread::spawn(move || {
        let mut s = String::new();
        let _ = stderr_pipe.read_to_string(&mut s);
        s
    });

    let request = |stdin: &mut std::process::ChildStdin, id: u64, line: &str| -> Value {
        writeln!(stdin, "{line}").expect("write mcp");
        stdin.flush().expect("flush mcp");
        loop {
            let raw = rx
                .recv_timeout(Duration::from_secs(120))
                .unwrap_or_else(|e| panic!("timeout waiting for id={id}: {e}"));
            let msg: Value = serde_json::from_str(&raw).expect("valid jsonrpc");
            if msg.get("id").and_then(Value::as_u64) == Some(id) {
                return msg;
            }
        }
    };

    let init = request(
        &mut stdin,
        1,
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2024-11-05","capabilities":{},"clientInfo":{"name":"module-consumers-test","version":"0"}}}"#,
    );
    assert_eq!(init["result"]["protocolVersion"], "2024-11-05", "{init}");
    writeln!(
        stdin,
        r#"{{"jsonrpc":"2.0","method":"notifications/initialized"}}"#
    )
    .expect("initialized");
    stdin.flush().expect("flush");

    // 1. Unmodified `Proofs/Base.lean` (with `prelude` header!) succeeds and indexes both decls.
    let check_req = serde_json::json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "tools/call",
        "params": {
            "name": "fln_check_source",
            "arguments": {
                "source": PROOFS_BASE_LEAN
            }
        }
    });
    let check_resp = request(&mut stdin, 2, &check_req.to_string());
    let text = check_resp["result"]["content"][0]["text"]
        .as_str()
        .expect("check text");
    let robot: Value = serde_json::from_str(text).expect("robot json");
    assert_eq!(robot["grade"], "verified", "{robot}");
    assert_eq!(robot["data"]["accepted"], true, "{robot}");
    assert_eq!(robot["data"]["declarationsIndexed"], 2, "{robot}");
    assert_eq!(robot["data"]["seed"], "empty", "{robot}");
    assert_eq!(robot["data"]["module"], "__mcp", "{robot}");
    let mcp_root = robot["data"]["resultLogicalRoot"]
        .as_str()
        .expect("resultLogicalRoot")
        .to_owned();
    assert_ne!(mcp_root, "0".repeat(64), "{robot}");
    assert_eq!(robot["provenance"]["envRoot"], mcp_root, "{robot}");
    assert_eq!(robot["provenance"]["receiptDigest"], mcp_root, "{robot}");

    // 2. Both names are searchable in Envoy Bloodhound.
    let search_req = serde_json::json!({
        "jsonrpc": "2.0",
        "id": 3,
        "method": "tools/call",
        "params": {
            "name": "fln_search_lemmas",
            "arguments": {
                "query": "identity"
            }
        }
    });
    let search_resp = request(&mut stdin, 3, &search_req.to_string());
    let search_robot: Value = serde_json::from_str(
        search_resp["result"]["content"][0]["text"]
            .as_str()
            .expect("search text"),
    )
    .expect("search robot");
    assert!(
        search_robot["data"]["candidates"]
            .as_array()
            .expect("candidates")
            .iter()
            .any(|c| c["name"] == "Proofs.identity"),
        "{search_robot}"
    );

    // 3. `#eval` sentinel does NOT execute and returns `accepted: false`, `grade: "provisional"`.
    let eval_req = serde_json::json!({
        "jsonrpc": "2.0",
        "id": 4,
        "method": "tools/call",
        "params": {
            "name": "fln_check_source",
            "arguments": {
                "source": "prelude\ndef mcpEvalOk (P : Prop) (h : P) : P := h\n#eval mcpEvalOk\n"
            }
        }
    });
    let eval_resp = request(&mut stdin, 4, &eval_req.to_string());
    let eval_robot: Value = serde_json::from_str(
        eval_resp["result"]["content"][0]["text"]
            .as_str()
            .expect("eval text"),
    )
    .expect("eval robot");
    assert_eq!(eval_robot["grade"], "provisional", "{eval_robot}");
    assert_eq!(eval_robot["data"]["accepted"], false, "{eval_robot}");
    assert_eq!(
        eval_robot["provenance"]["envRoot"], mcp_root,
        "failed eval check must preserve last verified session envRoot: {eval_robot}"
    );
    assert!(
        eval_robot["provenance"]["receiptDigest"].is_null(),
        "{eval_robot}"
    );

    drop(stdin);
    let started = Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait().expect("try_wait") {
            break status;
        }
        assert!(
            started.elapsed() < Duration::from_secs(60),
            "fln serve-mcp hung after stdin EOF"
        );
        std::thread::sleep(Duration::from_millis(20));
    };
    let stderr = stderr_thread.join().expect("stderr");
    assert_eq!(status.code(), Some(0), "stderr={stderr}");
}

#[test]
fn add_decl_doc_and_visibility_flip_are_preserved_across_docs_search_and_diff() {
    let scratch = ScratchDir::new("doc-and-visibility");
    let v_pub = scratch.path().join("VisPub.lean");
    let v_priv = scratch.path().join("VisPriv.lean");
    fs::write(
        &v_pub,
        concat!(
            "prelude\n",
            "def helper (P : Prop) (h : P) : P := h\n",
            "/-- Attached via add_decl_doc. -/\n",
            "add_decl_doc helper\n",
        ),
    )
    .expect("write VisPub.lean");
    fs::write(
        &v_priv,
        concat!(
            "prelude\n",
            "private def helper (P : Prop) (h : P) : P := h\n",
            "/-- Attached via add_decl_doc. -/\n",
            "add_decl_doc helper\n",
        ),
    )
    .expect("write VisPriv.lean");

    // 1. `fln docs` preserves the `add_decl_doc` docstring on `helper`.
    let docs_out = Command::new(fln_bin())
        .args(["docs", "--format", "both", "--out"])
        .arg(scratch.path().join("vis_docs"))
        .arg("--json")
        .arg(&v_pub)
        .output()
        .expect("docs add_decl_doc");
    assert_eq!(docs_out.status.code(), Some(0), "{docs_out:?}");
    let docs_json = parse_json_stdout(&docs_out, "docs add_decl_doc");
    assert_eq!(
        docs_json["moduleDetails"][0]["declarations"][0]["docstring"], "Attached via add_decl_doc.",
        "{docs_json}"
    );
    assert_eq!(
        docs_json["moduleDetails"][0]["declarations"][0]["isPrivate"], false,
        "{docs_json}"
    );

    // 2. `fln search` indexes the `add_decl_doc` docstring text and preserves `isPrivate: true`.
    let search_out = Command::new(fln_bin())
        .args(["search", "--text", "--json", "add_decl_doc"])
        .arg(&v_priv)
        .output()
        .expect("search add_decl_doc");
    assert_eq!(search_out.status.code(), Some(0), "{search_out:?}");
    let search_json = parse_json_stdout(&search_out, "search add_decl_doc");
    assert_eq!(
        search_json["candidates"][0]["name"], "helper",
        "{search_json}"
    );
    assert_eq!(
        search_json["candidates"][0]["isPrivate"], true,
        "{search_json}"
    );

    // 3. `fln diff --source` detects flipping `public` <-> `private` as a semantic interface change.
    let vis_diff = Command::new(fln_bin())
        .args(["diff", "--source", "--json"])
        .arg(&v_pub)
        .arg(&v_priv)
        .output()
        .expect("diff visibility flip");
    assert_eq!(vis_diff.status.code(), Some(0), "{vis_diff:?}");
    let vis_diff_json = parse_json_stdout(&vis_diff, "diff visibility flip");
    assert_eq!(vis_diff_json["unchanged"], false, "{vis_diff_json}");
    assert_eq!(
        vis_diff_json["allChangesProofOnly"], false,
        "{vis_diff_json}"
    );
    assert_eq!(
        vis_diff_json["modified"][0]["name"], "helper",
        "{vis_diff_json}"
    );
    assert_eq!(
        vis_diff_json["modified"][0]["isProofOnly"], false,
        "{vis_diff_json}"
    );
}
