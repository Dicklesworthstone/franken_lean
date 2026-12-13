//! Installed-CLI E2E matrix for `fln check-olean --policy` (plan §8.3c, bead `fln-9908`).
//!
//! Exercises the real compiled `fln` binary across all four registered policies
//! (`standard`, `release`, `paranoid`, `compat-bench`) plus unknown/invalid
//! policy invocations, across single-file `.olean`, closed module-set with
//! `--receipts`, and parallel `--continue --jobs` frontier runs.
#![forbid(unsafe_code)]

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use fln::{
    AxiomVal, BinderInfo, ConstantInfo, ConstantVal, DefinitionSafety, DefinitionVal, Expr, Level,
    Name, OLEAN_ACCEPTED_VERSIONS, OLEAN_PIN_COMMIT, OLEAN_PIN_TAG, OLEAN_REGION_ALIGN,
    OleanModuleImport, OleanModuleWriteInput, OleanWriteBudget, OleanWriteHeader,
    ReducibilityHints, TheoremVal, encode_olean_module,
};

static COUNTER: AtomicU64 = AtomicU64::new(0);

fn scratch_dir(label: &str) -> PathBuf {
    let id = COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "fln-policy-cli-{label}-{}-{id}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).expect("create scratch dir");
    dir
}

fn n(parts: &[&str]) -> Name {
    Name::from_components(parts.iter().copied())
}

fn bv(idx: u32) -> Expr {
    Expr::bvar(idx).expect("small bvar")
}

fn encode(imports: &[OleanModuleImport], constants: &[ConstantInfo]) -> Vec<u8> {
    encode_olean_module(
        OleanModuleWriteInput {
            is_module: false,
            imports,
            constants,
            extra_const_names: &[],
        },
        OleanWriteHeader {
            version: OLEAN_ACCEPTED_VERSIONS[0],
            flags: 1,
            lean_version: OLEAN_PIN_TAG.trim_start_matches('v'),
            githash: OLEAN_PIN_COMMIT,
            base_addr: OLEAN_REGION_ALIGN as u64,
        },
        OleanWriteBudget::default(),
    )
    .expect("encode olean")
    .bytes
}

fn prop_axiom(name: Name) -> ConstantInfo {
    ConstantInfo::Axiom(AxiomVal {
        base: ConstantVal {
            name,
            level_params: Vec::new(),
            type_: Expr::sort(Level::zero()),
        },
        is_unsafe: false,
    })
}

fn id_thm(name: Name, prop: &Name) -> ConstantInfo {
    let p = Expr::const_(prop.clone(), Vec::new());
    ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name,
            level_params: Vec::new(),
            type_: Expr::forall_e(n(&["h"]), p.clone(), p.clone(), BinderInfo::Default),
        },
        value: Expr::lam(n(&["h"]), p, bv(0), BinderInfo::Default),
        all: Vec::new(),
    })
}

fn unsafe_def(name: Name, prop: &Name) -> ConstantInfo {
    let p = Expr::const_(prop.clone(), Vec::new());
    ConstantInfo::Defn(DefinitionVal {
        base: ConstantVal {
            name: name.clone(),
            level_params: Vec::new(),
            type_: Expr::forall_e(n(&["h"]), p.clone(), p.clone(), BinderInfo::Default),
        },
        value: Expr::lam(n(&["h"]), p, bv(0), BinderInfo::Default),
        hints: ReducibilityHints::Opaque,
        safety: DefinitionSafety::Unsafe,
        all: vec![name],
    })
}

fn run_fln(args: &[&str]) -> (Option<i32>, String, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(args)
        .output()
        .expect("execute installed fln binary");
    (
        output.status.code(),
        String::from_utf8(output.stdout).expect("utf8 stdout"),
        String::from_utf8(output.stderr).expect("utf8 stderr"),
    )
}

fn extract_json_str<'a>(text: &'a str, key: &str) -> Option<&'a str> {
    let needle = format!("\"{key}\":\"");
    let rest = text.split(&needle).nth(1)?;
    rest.split('"').next()
}

fn extract_json_u64(text: &str, key: &str) -> Option<u64> {
    let needle = format!("\"{key}\":");
    let rest = text.split(&needle).nth(1)?;
    let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    digits.parse().ok()
}

fn write_module(root: &Path, parts: &[&str], bytes: &[u8]) -> PathBuf {
    let mut path = root.to_path_buf();
    for part in &parts[..parts.len() - 1] {
        path.push(part);
    }
    std::fs::create_dir_all(&path).expect("create module dir");
    path.push(format!("{}.olean", parts[parts.len() - 1]));
    std::fs::write(&path, bytes).expect("write module olean");
    path
}

#[test]
fn installed_cli_policy_matrix_single_file_receipts_and_frontier() {
    let root = scratch_dir("matrix");

    // 1. Standalone single-file artifact with 48 ordinary theorems + 1 high-risk unsafe def.
    let prop = n(&["CliPol", "P"]);
    let mut single_rows = vec![prop_axiom(prop.clone())];
    for i in 0..48 {
        single_rows.push(id_thm(n(&["CliPol", &format!("t{i:02}")]), &prop));
    }
    single_rows.push(unsafe_def(n(&["CliPol", "u0"]), &prop));
    let single_path = root.join("Single.olean");
    std::fs::write(&single_path, encode(&[], &single_rows)).expect("write Single.olean");
    let single = single_path.to_str().expect("utf8 path");

    // Unknown/missing/duplicate policy -> typed usage error (exit 2).
    for (args, expected_fragment) in [
        (
            vec!["check-olean", "--policy", "bogus", single],
            "unknown --policy value",
        ),
        (
            vec!["check-olean", "--policy=bogus", single],
            "unknown --policy value",
        ),
        (vec!["check-olean", "--policy"], "--policy requires a value"),
        (
            vec![
                "check-olean",
                "--policy",
                "standard",
                "--policy",
                "release",
                single,
            ],
            "--policy may be supplied at most once",
        ),
    ] {
        let (code, stdout, stderr) = run_fln(&args);
        assert_eq!(
            code,
            Some(2),
            "args={args:?} stdout={stdout} stderr={stderr}"
        );
        assert!(
            stderr.contains(expected_fragment),
            "args={args:?} stderr={stderr}"
        );
    }

    // Default (omitted --policy) == --policy release.
    let (code_def, out_def, err_def) = run_fln(&["check-olean", "--json", single]);
    assert_eq!(code_def, Some(0), "{err_def}");
    let (code_rel, out_rel, err_rel) =
        run_fln(&["check-olean", "--json", "--policy", "release", single]);
    assert_eq!(code_rel, Some(0), "{err_rel}");
    assert_eq!(
        out_def, out_rel,
        "default policy must equal --policy release"
    );
    assert_eq!(extract_json_str(&out_rel, "policy"), Some("release"));
    assert!(out_rel.contains("\"authority\":true"), "{out_rel}");
    assert!(out_rel.contains("\"attestable\":true"), "{out_rel}");
    assert!(out_rel.contains("\"g1Eligible\":true"), "{out_rel}");
    assert_eq!(extract_json_u64(&out_rel, "k1Checked"), Some(50));
    assert_eq!(extract_json_u64(&out_rel, "checkerSelected"), Some(50));
    assert_eq!(extract_json_u64(&out_rel, "skipped"), Some(0));

    // --policy standard: skips low-risk declarations outside 1/16 bucket, checks high-risk floor.
    let (code_std, out_std, err_std) =
        run_fln(&["check-olean", "--json", "--policy=standard", single]);
    assert_eq!(code_std, Some(0), "{err_std}");
    assert_eq!(extract_json_str(&out_std, "policy"), Some("standard"));
    assert!(out_std.contains("\"authority\":true"), "{out_std}");
    assert!(out_std.contains("\"attestable\":true"), "{out_std}");
    assert!(out_std.contains("\"g1Eligible\":false"), "{out_std}");
    let std_selected = extract_json_u64(&out_std, "checkerSelected").expect("checkerSelected");
    let std_skipped = extract_json_u64(&out_std, "skipped").expect("skipped");
    let std_high_risk = extract_json_u64(&out_std, "highRisk").expect("highRisk");
    assert_eq!(std_selected + std_skipped, 50, "{out_std}");
    assert!(std_skipped > 0 && std_selected < 50, "{out_std}");
    assert!(std_high_risk >= 1, "{out_std}");
    assert_eq!(
        extract_json_str(&out_std, "resultLogicalRoot"),
        extract_json_str(&out_rel, "resultLogicalRoot"),
        "standard and release must produce identical logical roots"
    );

    // --policy compat-bench: sampled, NEVER attestable, authority=false.
    let (code_cb, out_cb, err_cb) =
        run_fln(&["check-olean", "--json", "--policy", "compat-bench", single]);
    assert_eq!(code_cb, Some(0), "{err_cb}");
    assert_eq!(extract_json_str(&out_cb, "policy"), Some("compat-bench"));
    assert!(out_cb.contains("\"authority\":false"), "{out_cb}");
    assert!(out_cb.contains("\"attestable\":false"), "{out_cb}");
    assert!(out_cb.contains("\"g1Eligible\":false"), "{out_cb}");
    assert_eq!(
        extract_json_u64(&out_cb, "checkerSelected"),
        Some(std_selected)
    );
    assert_eq!(extract_json_u64(&out_cb, "skipped"), Some(std_skipped));

    // --policy paranoid: unavailable required witness -> exit 3 inconclusive, NEVER silent fallback.
    let (code_par, out_par, err_par) =
        run_fln(&["check-olean", "--json", "--policy", "paranoid", single]);
    assert_eq!(code_par, Some(3), "stdout={out_par} stderr={err_par}");
    assert!(
        out_par.is_empty(),
        "error JSON must go to stderr: {out_par}"
    );
    assert!(err_par.contains("\"class\":\"inconclusive\""), "{err_par}");
    assert_eq!(extract_json_str(&err_par, "policy"), Some("paranoid"));
    assert!(err_par.contains("paranoid-second-witness"), "{err_par}");

    // 2. Closed module-set directory: receipts preserve policy identity & chain differs per policy.
    let set_dir = root.join("modset");
    let base_name = n(&["Set", "Base"]);
    let imp = |module: &Name| OleanModuleImport {
        module: module.clone(),
        import_all: false,
        is_exported: false,
        is_meta: false,
    };
    write_module(
        &set_dir,
        &["Set", "Base"],
        &encode(&[], &[prop_axiom(prop.clone())]),
    );
    let mut leaf_a_rows: Vec<ConstantInfo> = (0..24)
        .map(|i| id_thm(n(&["Set", &format!("a{i:02}")]), &prop))
        .collect();
    leaf_a_rows.push(unsafe_def(n(&["Set", "aUnsafe"]), &prop));
    write_module(
        &set_dir,
        &["Set", "LeafA"],
        &encode(&[imp(&base_name)], &leaf_a_rows),
    );
    let leaf_b_rows: Vec<ConstantInfo> = (0..24)
        .map(|i| id_thm(n(&["Set", &format!("b{i:02}")]), &prop))
        .collect();
    write_module(
        &set_dir,
        &["Set", "LeafB"],
        &encode(&[imp(&base_name)], &leaf_b_rows),
    );
    let set_str = set_dir.to_str().expect("utf8 set_dir");

    let rcpt_rel = root.join("receipts-release.jsonl");
    let rcpt_std = root.join("receipts-standard.jsonl");
    let rcpt_cb = root.join("receipts-compat-bench.jsonl");
    for (policy, rcpt_path, expected_attestable, expected_g1) in [
        ("release", &rcpt_rel, "true", "true"),
        ("standard", &rcpt_std, "true", "false"),
        ("compat-bench", &rcpt_cb, "false", "false"),
    ] {
        let rcpt_str = rcpt_path.to_str().expect("utf8 path");
        let (code, stdout, stderr) = run_fln(&[
            "check-olean",
            "--json",
            "--policy",
            policy,
            "--receipts",
            rcpt_str,
            set_str,
        ]);
        assert_eq!(code, Some(0), "policy={policy} stderr={stderr}");
        assert_eq!(extract_json_str(&stdout, "policy"), Some(policy));
        assert!(
            stdout.contains(&format!("\"attestable\":{expected_attestable}")),
            "policy={policy} stdout={stdout}"
        );
        assert!(
            stdout.contains(&format!("\"g1Eligible\":{expected_g1}")),
            "policy={policy} stdout={stdout}"
        );
        let rcpt_text = std::fs::read_to_string(rcpt_path).expect("read receipt jsonl");
        let lines: Vec<&str> = rcpt_text.lines().collect();
        assert_eq!(lines.len(), 4, "3 module rows + 1 summary row");
        for line in &lines {
            assert_eq!(
                extract_json_str(line, "policy"),
                Some(policy),
                "every receipt row must preserve policy: {line}"
            );
            assert!(
                line.contains(&format!("\"attestable\":{expected_attestable}")),
                "every receipt row must preserve attestable: {line}"
            );
        }
        if policy == "compat-bench" {
            assert!(stdout.contains("\"authority\":false"), "{stdout}");
        }
        if policy == "standard" {
            assert!(
                rcpt_text.contains("\"policy-skipped\":"),
                "standard receipts must honestly label skipped declarations: {rcpt_text}"
            );
        }
    }
    let rel_chain = std::fs::read_to_string(&rcpt_rel).unwrap();
    let std_chain = std::fs::read_to_string(&rcpt_std).unwrap();
    let cb_chain = std::fs::read_to_string(&rcpt_cb).unwrap();
    assert_ne!(
        extract_json_str(rel_chain.lines().last().unwrap(), "chain"),
        extract_json_str(std_chain.lines().last().unwrap(), "chain"),
        "release and standard receipt chains must be cryptographically distinct"
    );
    assert_ne!(
        extract_json_str(std_chain.lines().last().unwrap(), "chain"),
        extract_json_str(cb_chain.lines().last().unwrap(), "chain"),
        "standard and compat-bench receipt chains must be cryptographically distinct"
    );

    // 3. Frontier (--continue --json --jobs 1 vs --jobs 4): schedule-independent selectionDigest.
    let frontier_serial = root.join("frontier-serial.jsonl");
    let frontier_parallel = root.join("frontier-parallel.jsonl");
    let (code_j1, out_j1, err_j1) = run_fln(&[
        "check-olean",
        "--continue",
        "--json",
        "--jobs",
        "1",
        "--receipts",
        frontier_serial.to_str().unwrap(),
        "--policy",
        "standard",
        set_str,
    ]);
    assert_eq!(code_j1, Some(0), "{err_j1}");
    let (code_j4, out_j4, err_j4) = run_fln(&[
        "check-olean",
        "--continue",
        "--json",
        "--jobs",
        "4",
        "--receipts",
        frontier_parallel.to_str().unwrap(),
        "--policy",
        "standard",
        set_str,
    ]);
    assert_eq!(code_j4, Some(0), "{err_j4}");
    let serial = std::fs::read_to_string(frontier_serial).unwrap();
    let parallel = std::fs::read_to_string(frontier_parallel).unwrap();
    assert_eq!(
        serial, parallel,
        "a complete phase-1 receipt is independent of job count"
    );
    assert_eq!(serial.lines().count(), 4);
    assert!(serial.contains("\"agreementGrounds\":null"));
    let chain = extract_json_str(serial.lines().last().unwrap(), "chain").unwrap();
    assert_eq!(extract_json_str(&out_j1, "chain"), Some(chain));
    assert_eq!(extract_json_str(&out_j4, "chain"), Some(chain));

    let extra_fuel = root.join("frontier-extra-fuel.jsonl");
    let steps = (fln::Budget::DEFAULT_STEPS + 1).to_string();
    let (code, stdout, stderr) = run_fln(&[
        "check-olean",
        "--json",
        "--continue",
        "--provisional",
        "--policy",
        "standard",
        "--max-steps",
        &steps,
        "--receipts",
        extra_fuel.to_str().unwrap(),
        set_str,
    ]);
    assert_eq!(code, Some(0), "{stdout} {stderr}");
    let extra = std::fs::read_to_string(extra_fuel).unwrap();
    let extra_summary = extra.lines().last().unwrap();
    assert_eq!(
        extract_json_u64(extra_summary, "kernelSteps"),
        Some(fln::Budget::DEFAULT_STEPS + 1),
    );
    assert_ne!(extract_json_str(extra_summary, "chain"), Some(chain));
    assert_eq!(
        extract_json_str(&out_j1, "selectionDigest"),
        extract_json_str(&out_j4, "selectionDigest"),
        "standard frontier selectionDigest must be identical across --jobs 1 and --jobs 4"
    );
    assert_eq!(
        extract_json_u64(&out_j1, "checkerSelected"),
        extract_json_u64(&out_j4, "checkerSelected")
    );
    assert_eq!(
        extract_json_u64(&out_j1, "skipped"),
        extract_json_u64(&out_j4, "skipped")
    );

    // Frontier with --policy paranoid -> exit 3 (inconclusive rows, never accepted).
    let partial = root.join("partial.jsonl");
    let (code_fpar, out_fpar, err_fpar) = run_fln(&[
        "check-olean",
        "--continue",
        "--json",
        "--policy",
        "paranoid",
        "--receipts",
        partial.to_str().unwrap(),
        set_str,
    ]);
    assert_eq!(
        code_fpar,
        Some(1),
        "blocked dependents after inconclusive Base exit 1: {out_fpar} {err_fpar}"
    );
    assert!(
        !partial.exists(),
        "inconclusive and blocked rows must never produce a set receipt"
    );
    assert!(out_fpar.contains("\"accepted\":0"), "{out_fpar}");
    assert!(out_fpar.contains("\"inconclusive\":1"), "{out_fpar}");
    assert_eq!(extract_json_str(&out_fpar, "policy"), Some("paranoid"));
}

#[test]
fn frontier_receipts_cover_each_import_closure_even_when_modules_cannot_merge() {
    let root = scratch_dir("receipt-scope");
    let inputs = root.join("inputs");
    let name = n(&["Shared"]);
    write_module(&inputs, &["A"], &encode(&[], &[prop_axiom(name.clone())]));
    let other = ConstantInfo::Axiom(AxiomVal {
        base: ConstantVal {
            name,
            level_params: Vec::new(),
            type_: Expr::sort(Level::one()),
        },
        is_unsafe: false,
    });
    write_module(&inputs, &["B"], &encode(&[], &[other]));
    let receipt = root.join("run.jsonl");
    let path = receipt.to_str().unwrap();
    let inputs = inputs.to_str().unwrap();

    let (code, stdout, stderr) = run_fln(&["check-olean", "--json", "--receipts", path, inputs]);
    assert_ne!(code, Some(0), "{stdout} {stderr}");
    assert!(!receipt.exists());

    let (code, stdout, stderr) = run_fln(&[
        "check-olean",
        "--continue",
        "--json",
        "--receipts",
        path,
        inputs,
    ]);
    assert_eq!(code, Some(0), "{stdout} {stderr}");
    let (code, stdout, stderr) = run_fln(&[
        "check-olean",
        "--continue",
        "--jobs=4",
        "--json",
        "--verify-receipts",
        path,
        inputs,
    ]);
    assert_eq!(code, Some(0), "{stdout} {stderr}");
    assert!(stdout.contains("\"scope\":\"supplied-import-closures\""));
    assert_eq!(extract_json_u64(&stdout, "freshDecisions"), Some(2));
    assert_eq!(
        extract_json_u64(&stdout, "identicalPriorAdmissions"),
        Some(0)
    );
    let receipt = std::fs::read_to_string(receipt).unwrap();
    assert!(receipt.lines().all(|line| {
        extract_json_str(line, "schema") == Some("fln.check-olean.frontier-receipt/1")
    }));
    let summary = receipt.lines().last().unwrap();
    assert_eq!(
        extract_json_str(summary, "scope"),
        Some("per-module-import-closure")
    );
    assert_eq!(extract_json_u64(summary, "moduleRows"), Some(2));
}

#[test]
fn receipt_rows_bind_the_structural_name_even_when_the_display_names_match() {
    let root = scratch_dir("receipt-names");
    let identical = encode(&[], &[prop_axiom(n(&["P"]))]);
    let run = |dir: &str, components: &[&str]| {
        let inputs = root.join(dir);
        write_module(&inputs, components, &identical);
        let receipt = root.join(format!("{dir}.jsonl"));
        let (code, stdout, stderr) = run_fln(&[
            "check-olean",
            "--continue",
            "--receipts",
            receipt.to_str().unwrap(),
            inputs.to_str().unwrap(),
        ]);
        assert_eq!(code, Some(0), "{stdout} {stderr}");
        std::fs::read_to_string(receipt).unwrap()
    };
    let dotted = run("dotted", &["A.B"]);
    let nested = run("nested", &["A", "B"]);
    let dotted = dotted.lines().next().unwrap();
    let nested = nested.lines().next().unwrap();
    for row in [dotted, nested] {
        assert_eq!(extract_json_str(row, "module"), Some("A.B"));
    }
    assert_eq!(
        extract_json_str(dotted, "artifactRoot"),
        extract_json_str(nested, "artifactRoot")
    );
    for field in ["moduleNameCanonicalHex", "rowHash"] {
        assert_ne!(
            extract_json_str(dotted, field).unwrap(),
            extract_json_str(nested, field).unwrap()
        );
    }
}

#[test]
fn release_replay_requires_the_exact_requested_population_and_terminal_bytes() {
    let root = scratch_dir("release-coverage");
    let base = root.join("base");
    let extra = root.join("extra");
    let alternate = root.join("alternate");
    let renamed = root.join("renamed");
    let base_bytes = encode(&[], &[prop_axiom(n(&["P"]))]);
    let changed = encode(&[], &[prop_axiom(n(&["Q"]))]);
    assert_eq!(base_bytes.len(), changed.len());
    let file = write_module(&base, &["A", "B"], &base_bytes);
    write_module(&alternate, &["A", "B"], &changed);
    write_module(&renamed, &["A.B"], &base_bytes);
    let import = OleanModuleImport {
        module: n(&["A", "B"]),
        import_all: false,
        is_exported: false,
        is_meta: false,
    };
    // A real repeated declaration exercises serial reassembly after the
    // independently scheduled child has read the same imported axiom.
    write_module(
        &extra,
        &["C"],
        &encode(
            &[import],
            &[prop_axiom(n(&["P"])), id_thm(n(&["keep"]), &n(&["P"]))],
        ),
    );
    let small = root.join("base.jsonl");
    let full = root.join("full.jsonl");
    let run = |mode: &str, receipt: &Path, dirs: &[&Path], flags: &[&str]| {
        let mut args = vec!["check-olean", "--json", mode, receipt.to_str().unwrap()];
        args.extend_from_slice(flags);
        args.extend(dirs.iter().map(|dir| dir.to_str().unwrap()));
        run_fln(&args)
    };
    for (path, dirs) in [
        (&small, vec![base.as_path()]),
        (&full, vec![base.as_path(), extra.as_path()]),
    ] {
        let (code, out, err) = run("--receipts", path, &dirs, &[]);
        assert_eq!(code, Some(0), "{out} {err}");
    }
    let verify = "--verify-receipts";
    let before = std::fs::read(&full).unwrap();
    let (code, out, err) = run(verify, &full, &[&extra, &base], &["--jobs=4"]);
    assert_eq!(code, Some(0), "{out} {err}");
    assert!(out.contains("\"verified\":true"), "{out}");
    assert_eq!(extract_json_u64(&out, "freshDecisions"), Some(2));
    assert_eq!(extract_json_u64(&out, "identicalPriorAdmissions"), Some(1));
    // Index the edges by the actual structural-name order in the receipt,
    // independently of display sorting and dependency-first admission order.
    let modules: Vec<_> = std::str::from_utf8(&before)
        .unwrap()
        .lines()
        .filter_map(|row| extract_json_str(row, "module"))
        .collect();
    let edges = match modules.as_slice() {
        ["C", "A.B"] => "[[1],[]]",
        ["A.B", "C"] => "[[],[0]]",
        _ => panic!("wrong modules: {modules:?}"),
    };
    assert!(out.contains(&format!("\"importRows\":{edges}")), "{out}");
    assert!(
        out.contains("\"module\":\"C\",\"declaration\":\"P\",\"origin\":\"A.B\""),
        "{out}"
    );
    let mismatch = |receipt: &Path, dirs: &[&Path], flags: &[&str]| {
        let (code, out, err) = run(verify, receipt, dirs, flags);
        assert_eq!(code, Some(1), "{out} {err}");
        assert_eq!(
            extract_json_str(&err, "class"),
            Some("receipt-coverage"),
            "{err}"
        );
        assert!(err.contains("\"authority\":false") && out.is_empty());
    };
    mismatch(&small, &[&extra, &base], &[]);
    mismatch(&full, &[&base], &[]);
    mismatch(&small, &[&alternate], &[]);
    mismatch(&small, &[&renamed], &[]);
    mismatch(&small, &[&base], &["--max-steps=1000000"]);
    let frontier = root.join("closures.jsonl");
    let (code, out, err) = run("--receipts", &frontier, &[&base, &extra], &["--continue"]);
    assert_eq!(code, Some(0), "{out} {err}");
    let (code, out, err) = run(
        verify,
        &frontier,
        &[&extra, &base],
        &["--continue", "--jobs=4"],
    );
    assert_eq!(code, Some(0), "{out} {err}");
    assert_eq!(extract_json_u64(&out, "freshDecisions"), Some(2));
    assert_eq!(extract_json_u64(&out, "identicalPriorAdmissions"), Some(1));
    assert!(out.contains("\"module\":\"C\",\"declaration\":\"P\",\"origin\":\"A.B\""));
    mismatch(&frontier, &[&base, &extra], &[]);
    mismatch(&full, &[&base, &extra], &["--continue"]);
    let incomplete = root.join("incomplete");
    write_module(&incomplete, &["A", "B"], &base_bytes);
    std::fs::write(incomplete.join("A/B.olean.server"), &base_bytes).unwrap();
    let (code, out, err) = run(verify, &small, &[&incomplete], &[]);
    assert_eq!(code, Some(1), "{out} {err}");
    assert!(
        err.contains("has .olean.server but no .olean.private"),
        "{err}"
    );
    let damaged = root.join("interrupted.jsonl");
    std::fs::write(&damaged, &before[..before.len() - 1]).unwrap();
    mismatch(&damaged, &[&base, &extra], &[]);
    let trailing = root.join("trailing.jsonl");
    std::fs::write(&trailing, [before.as_slice(), b"\n"].concat()).unwrap();
    mismatch(&trailing, &[&base, &extra], &[]);
    for (dirs, flags) in [
        (vec![base.as_path(), &alternate], vec![]),
        (vec![extra.as_path()], vec![]),
        (vec![file.as_path()], vec![]),
        (vec![base.as_path()], vec!["--continue", "--provisional"]),
        (vec![base.as_path()], vec!["--policy=standard"]),
        (
            vec![base.as_path()],
            vec!["--receipts", full.to_str().unwrap()],
        ),
    ] {
        let (code, out, err) = run(verify, &small, &dirs, &flags);
        assert!(matches!(code, Some(1 | 2)), "{out} {err}");
        assert!(!out.contains("\"verified\":true"));
    }
    let (code, out, err) = run(verify, &small, &[&base], &[]);
    assert_eq!(code, Some(0), "{out} {err}");
    assert_eq!(extract_json_u64(&out, "freshDecisions"), Some(1));
    assert_eq!(extract_json_u64(&out, "identicalPriorAdmissions"), Some(0));
    assert_eq!(std::fs::read(full).unwrap(), before);
}

#[test]
fn strict_check_merges_package_roots_and_reproduces_the_serial_receipt() {
    let root = scratch_dir("strict-package-roots");
    let library = root.join("library");
    let package = root.join("package");
    let prop = n(&["Lib", "P"]);
    write_module(
        &library,
        &["Lib"],
        &encode(&[], &[prop_axiom(prop.clone())]),
    );
    for leaf in ["Left", "Right"] {
        let import = OleanModuleImport {
            module: n(&["Lib"]),
            import_all: false,
            is_exported: false,
            is_meta: false,
        };
        write_module(
            &package,
            &[leaf],
            &encode(&[import], &[id_thm(n(&[leaf, "identity"]), &prop)]),
        );
    }
    let check = |jobs: &str, first: &Path, second: &Path| {
        let receipt = root.join(format!("strict-{jobs}.jsonl"));
        let (code, stdout, stderr) = run_fln(&[
            "check-olean",
            "--json",
            "--receipts",
            receipt.to_str().unwrap(),
            "--jobs",
            jobs,
            "--max-steps=1000000",
            first.to_str().unwrap(),
            second.to_str().unwrap(),
        ]);
        assert_eq!(code, Some(0), "{stdout} {stderr}");
        assert_eq!(extract_json_u64(&stdout, "importsResolved"), Some(2));
        std::fs::read_to_string(receipt).unwrap()
    };
    let serial = check("1", &package, &library);
    assert_eq!(serial, check("4", &library, &package));
    let summary = serial.lines().last().unwrap();
    assert_eq!(
        extract_json_str(summary, "scope"),
        Some("combined-environment")
    );
    assert_eq!(extract_json_u64(summary, "moduleRows"), Some(3));
    assert_eq!(extract_json_u64(summary, "declarationsChecked"), Some(3));
    assert_eq!(extract_json_u64(summary, "kernelSteps"), Some(1_000_000));

    // Each module is valid in isolation, but the declarations cannot coexist.
    let clash = ConstantInfo::Axiom(AxiomVal {
        base: ConstantVal {
            name: prop,
            level_params: Vec::new(),
            type_: Expr::sort(Level::one()),
        },
        is_unsafe: false,
    });
    write_module(&package, &["Clash"], &encode(&[], &[clash]));
    for jobs in ["1", "4"] {
        let receipt = root.join(format!("conflict-{jobs}.jsonl"));
        let (code, stdout, stderr) = run_fln(&[
            "check-olean",
            "--jobs",
            jobs,
            "--receipts",
            receipt.to_str().unwrap(),
            library.to_str().unwrap(),
            package.to_str().unwrap(),
        ]);
        assert_ne!(code, Some(0), "{stdout} {stderr}");
        assert!(!receipt.exists());
    }
}
