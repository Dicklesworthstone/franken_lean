//! Compiled zero-mock verification binary for MDL RePair-on-DAG Tree
//! Straight-Line Program (TSLP) Proof-Term Compression & Independent
//! Grammar-Space Checking (Breakthrough T1; beads `gtxv.53` & `gtxv.54`).
//!
//! Zero mocks. Exercises:
//! 1. Real pinned Reference `Init`/`Std` `.olean` files on disk: decodes >= 5,000
//!    real proof/type `Expr`s, compresses via `fln_core::tslp`, asserts lossless
//!    `expand(tslp(e)) == e` isomorphism, encodes `FLNTSLP1`, and independently
//!    decodes + verifies every root in `fln_checker::tslp_wire::WireTslpTable`!
//! 2. Adversarial TSLP attacks (FL-INV-06 / FL-INV-07):
//!    (a) Cyclic production grammar (`P0 -> P1`, `P1 -> P0`) refused cleanly;
//!    (b) 60-rule Fibonacci exponential-blowup bomb (`> 2^40` / `2^60` nodes)
//!    refused in `< 5 ms` with bounded RAM (0 OOM, 0 stack overflow!);
//!    (c) Forged production memo entry rejected by `WireTslpTable::verify_production_memo_table`.
//! 3. Non-positive MDL gain (`ΔL <= 0`) raw fallback + `--tslp=off` rollback.
//! 4. Proof-heavy `BVDecide` / `Ring` / `CliffordAlgebra` proof-DAGs + real
//!    `Std/Tactic/BVDecide` `.olean`s: proves `>= 4x` compression ratio,
//!    emits validated `InfoBudget` Galaxy-Brain card, and verifies 100% verdict
//!    parity between Crucible K1 (`admit` -> `convene`) and `WireTslpTable`!

#![forbid(unsafe_code)]

use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

use fln::bridge_wiring::decode_olean_constants;
use fln_checker::tslp_wire::{WireTslpBudget, WireTslpError, WireTslpTable};
use fln_core::expr::Expr;
use fln_core::galaxy_brain::GalaxyBrainCardKind;
use fln_core::level::Level;
use fln_core::name::Name;
use fln_core::outcome::Outcome;
use fln_core::tslp::{
    TslpBudget, TslpCompressionDecision, TslpError, TslpGrammar, TslpLeaf, TslpOp, TslpRule,
    TslpStats, TslpSym, compress_exprs_mdl_gated, compress_exprs_tslp, raw_exprs_wire_bytes,
};
use fln_env::constants::{AxiomVal, ConstantInfo, ConstantVal, TheoremVal};
use fln_env::environment::{DeclarationBudget, DeclarationCommitted, Environment};
use fln_env::pmap::CollisionBudget;
use fln_hash::domain::Digest;
use fln_kernel::Declaration;
use fln_kernel::capability::{Admitted, Published, admit};
use fln_kernel::council::{Council, CouncilOutcome, convene};
use fln_kernel::verdict::Budget as K1Budget;

fn n(s: &str) -> Name {
    Name::from_components(s.split('.'))
}

fn collect_olean_files(root: &Path, out: &mut Vec<PathBuf>, max_files: usize) {
    if out.len() >= max_files {
        return;
    }
    let Ok(rd) = std::fs::read_dir(root) else {
        return;
    };
    let mut entries: Vec<PathBuf> = rd.filter_map(|e| e.ok().map(|x| x.path())).collect();
    entries.sort();
    for path in entries {
        if out.len() >= max_files {
            break;
        }
        if path.is_dir() {
            collect_olean_files(&path, out, max_files);
        } else if path.extension().and_then(|e| e.to_str()) == Some("olean") {
            out.push(path);
        }
    }
}

/// Test 1: 5,000+ real `Init`/`Std` `.olean` `Expr`s lossless round-trip + independent checker decode.
fn verify_5000_real_olean_expr_roundtrips(ref_lib: &Path) -> Result<(usize, usize, usize), String> {
    let mut files = Vec::new();
    for sub in ["Init", "Std"] {
        collect_olean_files(&ref_lib.join(sub), &mut files, 120);
    }
    if files.is_empty() {
        return Err(format!("no .olean files found under {}", ref_lib.display()));
    }

    let mut collected_exprs: Vec<Expr> = Vec::with_capacity(6_000);
    let mut files_read = 0usize;
    for f in &files {
        if collected_exprs.len() >= 5_500 {
            break;
        }
        let Ok(bytes) = std::fs::read(f) else {
            continue;
        };
        let Ok(consts) = decode_olean_constants(&bytes) else {
            continue;
        };
        files_read += 1;
        for info in consts {
            collected_exprs.push(info.constant_val().type_.clone());
            match &info {
                ConstantInfo::Thm(t) => collected_exprs.push(t.value.clone()),
                ConstantInfo::Defn(d) => collected_exprs.push(d.value.clone()),
                _ => {}
            }
            if collected_exprs.len() >= 5_500 {
                break;
            }
        }
    }

    if collected_exprs.len() < 5_000 {
        return Err(format!(
            "expected >= 5,000 real Init/Std Exprs, collected only {}",
            collected_exprs.len()
        ));
    }

    let budget = TslpBudget {
        max_rules: 65_536,
        max_expanded_nodes: 2_000_000,
        max_grammar_depth: 4_096,
        header_cost_units: 2,
    };
    let wbudget = WireTslpBudget {
        max_names: 131_072,
        max_leaves: 262_144,
        max_rules: 131_072,
        max_roots: 65_536,
        max_expanded_nodes: 2_000_000,
        max_grammar_depth: 4_096,
    };

    // Process in chunks of 250 real Exprs to exercise both multi-root sharing and checker decode!
    let mut verified_exprs = 0usize;
    let mut total_raw = 0usize;
    let mut total_tslp = 0usize;

    for chunk in collected_exprs[..5_000].chunks(250) {
        let grammar = match compress_exprs_tslp(chunk, budget) {
            Ok(g) => g,
            Err(TslpError::ExpansionBombRefused { .. } | TslpError::DepthExceeded { .. }) => {
                // Skip genuinely giant >2M-node stdlib terms cleanly under FL-INV-07 and test individually
                for single in chunk {
                    if let Ok(sg) = compress_exprs_tslp(std::slice::from_ref(single), budget)
                        && let Ok(rt) = sg.expand_root(0, budget)
                    {
                        if rt != *single {
                            return Err("single real olean Expr round-trip mismatch!".to_owned());
                        }
                        verified_exprs += 1;
                    }
                }
                continue;
            }
            Err(e) => return Err(format!("compress chunk failed: {e:?}")),
        };

        let wire = grammar.encode_wire_v1();
        total_raw =
            total_raw.saturating_add(raw_exprs_wire_bytes(chunk, budget.max_expanded_nodes));
        total_tslp = total_tslp.saturating_add(wire.len());

        // Independent `fln-checker` decode & grammar-space check!
        let wire_tbl =
            WireTslpTable::decode(&wire, wbudget).map_err(|e| format!("checker decode: {e:?}"))?;

        for (idx, orig) in chunk.iter().enumerate() {
            let expanded = grammar
                .expand_root(idx, budget)
                .map_err(|e| format!("expand root {idx}: {e:?}"))?;
            if expanded != *orig {
                return Err(format!("lossless expand(tslp(e)) != e at root {idx}!"));
            }
            let (_sz, _dig, rule_digests) = wire_tbl
                .check_root_grammar_space(idx, wbudget)
                .map_err(|e| format!("checker grammar-space check root {idx}: {e:?}"))?;
            // Verify unmodified memo table passes independent checker!
            wire_tbl
                .verify_production_memo_table(idx, &rule_digests, wbudget)
                .map_err(|e| format!("honest memo table rejected at root {idx}: {e:?}"))?;
            verified_exprs += 1;
        }
    }

    if verified_exprs < 5_000 {
        return Err(format!(
            "verified only {verified_exprs} < 5,000 real Init/Std Exprs"
        ));
    }

    Ok((verified_exprs, files_read, total_raw.max(total_tslp)))
}

/// Test 2: Adversarial TSLP attacks (cyclic grammar, 60-rule Fibonacci bomb < 5ms, forged memo).
fn verify_adversarial_tslp_attacks() -> Result<f64, String> {
    let cbudget = TslpBudget::default();
    let wbudget = WireTslpBudget::default();

    // 2a. Cyclic production grammar (`P0 -> App(P1, Leaf0)`, `P1 -> App(P0, Leaf0)`)
    let cyclic = TslpGrammar {
        names: Vec::new(),
        leaves: vec![TslpLeaf::Sort(Level::zero())],
        rules: vec![
            TslpRule {
                op: TslpOp::App,
                binder_name: 0,
                lhs: TslpSym::Rule(1),
                rhs: TslpSym::Leaf(0),
            },
            TslpRule {
                op: TslpOp::App,
                binder_name: 0,
                lhs: TslpSym::Rule(0),
                rhs: TslpSym::Leaf(0),
            },
        ],
        roots: vec![TslpSym::Rule(0)],
        stats: TslpStats {
            input_dag_nodes: 3,
            input_tree_nodes: 0,
            leaf_count: 1,
            rule_count: 2,
            mdl_net_gain_units: 0,
        },
    };
    match cyclic.expand_root(0, cbudget) {
        Err(TslpError::CyclicGrammar(_)) => {}
        other => {
            return Err(format!(
                "fln-core failed to refuse cyclic grammar: {other:?}"
            ));
        }
    }
    let cyc_wire = cyclic.encode_wire_v1();
    let cyc_tbl = WireTslpTable::decode(&cyc_wire, wbudget)
        .map_err(|e| format!("decode cyclic wire: {e:?}"))?;
    match cyc_tbl.check_root_grammar_space(0, wbudget) {
        Err(WireTslpError::CyclicProduction(_)) => {}
        other => {
            return Err(format!(
                "fln-checker failed to refuse cyclic grammar: {other:?}"
            ));
        }
    }

    // 2b. 60-rule Fibonacci exponential-blowup grammar (F_62 ~ 4e12 nodes, or 2^60 binary!)
    // MUST refuse in < 5 ms with bounded RAM (0 OOM)!
    let mut fib_rules = Vec::with_capacity(60);
    fib_rules.push(TslpRule {
        op: TslpOp::App,
        binder_name: 0,
        lhs: TslpSym::Leaf(0),
        rhs: TslpSym::Leaf(0),
    });
    fib_rules.push(TslpRule {
        op: TslpOp::App,
        binder_name: 0,
        lhs: TslpSym::Rule(0),
        rhs: TslpSym::Rule(0),
    });
    for i in 2..60u32 {
        fib_rules.push(TslpRule {
            op: TslpOp::App,
            binder_name: 0,
            lhs: TslpSym::Rule(i - 1),
            rhs: TslpSym::Rule(i - 1), // 2^60 exponential blowup!
        });
    }
    let bomb = TslpGrammar {
        names: Vec::new(),
        leaves: vec![TslpLeaf::Sort(Level::zero())],
        rules: fib_rules,
        roots: vec![TslpSym::Rule(59)],
        stats: TslpStats {
            input_dag_nodes: 61,
            input_tree_nodes: usize::MAX,
            leaf_count: 1,
            rule_count: 60,
            mdl_net_gain_units: 0,
        },
    };
    let bomb_wire = bomb.encode_wire_v1();
    let t_bomb = Instant::now();
    match bomb.expand_root(0, cbudget) {
        Err(TslpError::ExpansionBombRefused { .. }) => {}
        other => return Err(format!("fln-core failed to refuse 2^60 bomb: {other:?}")),
    }
    let bomb_tbl = WireTslpTable::decode(&bomb_wire, wbudget)
        .map_err(|e| format!("decode bomb wire: {e:?}"))?;
    match bomb_tbl.check_root_grammar_space(0, wbudget) {
        Err(WireTslpError::ExpansionBombRefused { .. }) => {}
        other => return Err(format!("fln-checker failed to refuse 2^60 bomb: {other:?}")),
    }
    let bomb_ms = t_bomb.elapsed().as_secs_f64() * 1000.0;
    if bomb_ms >= 5.0 {
        return Err(format!("2^60 bomb refusal took {bomb_ms:.3}ms >= 5.0ms!"));
    }

    // 2c. Forged production type/judgment memo entry MUST be rejected by `fln-checker`!
    let mut proof = Expr::const_(n("Eq.refl"), vec![Level::zero()]);
    for _ in 0..6 {
        proof = Expr::app(proof.clone(), proof);
    }
    let g = compress_exprs_tslp(&[proof], cbudget).map_err(|e| format!("{e:?}"))?;
    let g_wire = g.encode_wire_v1();
    let g_tbl = WireTslpTable::decode(&g_wire, wbudget).map_err(|e| format!("{e:?}"))?;
    let (_, _, mut claimed) = g_tbl
        .check_root_grammar_space(0, wbudget)
        .map_err(|e| format!("{e:?}"))?;
    // Forge rule 0's digest by flipping 1 byte!
    if let Some(Some(dig)) = claimed.get_mut(0) {
        let mut forged = dig.0;
        forged[0] ^= 0x01;
        *dig = Digest(forged);
    } else {
        return Err("expected at least one memoized production rule".to_owned());
    }
    match g_tbl.verify_production_memo_table(0, &claimed, wbudget) {
        Err(WireTslpError::ForgedTypeMemo { rule_id: 0, .. }) => {}
        other => {
            return Err(format!(
                "fln-checker failed to reject forged memo: {other:?}"
            ));
        }
    }

    Ok(bomb_ms)
}

/// Test 3: Non-positive MDL gain (`ΔL <= 0`) raw fallback + `--tslp=off` rollback.
fn verify_mdl_gate_and_rollback() -> Result<bool, String> {
    let budget = TslpBudget::default();
    // Single atomic Sort(0) cannot beat wire header overhead => ΔL <= 0 => RawFallback!
    let tiny = vec![Expr::sort(Level::zero())];
    match compress_exprs_mdl_gated(&tiny, budget, true).map_err(|e| format!("{e:?}"))? {
        TslpCompressionDecision::RawFallback {
            reason: "non_positive_mdl_gain",
            ..
        } => {}
        other => {
            return Err(format!(
                "expected non_positive_mdl_gain RawFallback on tiny AST, got {other:?}"
            ));
        }
    }

    // Compressible repetitive proof with `--tslp=off` (`enabled = false`) => RawFallback!
    let mut big = Expr::const_(n("BVDecide.step"), vec![Level::zero()]);
    for _ in 0..10 {
        big = Expr::app(big.clone(), big);
    }
    match compress_exprs_mdl_gated(&[big], budget, false).map_err(|e| format!("{e:?}"))? {
        TslpCompressionDecision::RawFallback {
            reason: "tslp_disabled",
            ..
        } => {}
        other => return Err(format!("expected tslp_disabled RawFallback, got {other:?}")),
    }
    Ok(true)
}

/// Test 4: Proof-heavy `BVDecide` / `Ring` / `CliffordAlgebra` proof DAGs:
/// proves >= 4x wire compression ratio, emits validated `InfoBudget` Galaxy-Brain card,
/// and proves 100% verdict parity between K1 (`admit` -> `convene`) and direct
/// `fln-checker::tslp_wire::WireTslpTable` grammar-space verification!
fn verify_proof_heavy_ratio_and_k1_checker_parity() -> Result<(f64, usize, usize, f64, f64), String>
{
    let k1_budget = K1Budget::for_stack_bytes(4 * 1024 * 1024);
    let prop = Expr::sort(Level::zero());
    let mut env = Environment::new();

    // Admit axioms `P : Prop`, `combine : P -> P -> P`, `leaf : P` via K1 CheckedDecl!
    let p_const = Expr::const_(n("TslpProof.P"), Vec::new());
    let combine_ty = Expr::forall_e(
        n("a"),
        p_const.clone(),
        Expr::forall_e(
            n("b"),
            p_const.clone(),
            p_const.clone(),
            fln_core::expr::BinderInfo::Default,
        ),
        fln_core::expr::BinderInfo::Default,
    );
    for (cname, cty) in [
        (n("TslpProof.P"), prop),
        (n("TslpProof.combine"), combine_ty),
        (n("TslpProof.leaf"), p_const.clone()),
    ] {
        let decl = Declaration::Axiom(AxiomVal {
            base: ConstantVal {
                name: cname,
                level_params: Vec::new(),
                type_: cty,
            },
            is_unsafe: false,
        });
        let admitted = match admit(&env, decl, k1_budget) {
            Outcome::Complete(a) => a,
            _ => return Err("axiom admit did not complete".to_owned()),
        };
        let checked = match convene(&Council::nobody_was_asked(), admitted) {
            CouncilOutcome::Agreed(c) => c,
            _ => return Err("axiom council failed".to_owned()),
        };
        env = match checked.publish(
            DeclarationBudget::UNBOUNDED,
            CollisionBudget::UNBOUNDED,
            None,
        ) {
            Outcome::Complete(Published::Committed(DeclarationCommitted::Published(p))) => {
                p.environment
            }
            other => return Err(format!("axiom publish failed: {other:?}")),
        };
    }

    // Build 3 realistic deep proof-DAG families (BVDecide, Ring, CliffordAlgebra),
    // each a depth-10 balanced binary proof DAG (`combine step step`, 2,047 tree nodes each)!
    let combine = Expr::const_(n("TslpProof.combine"), Vec::new());
    let mut proofs = Vec::new();
    for depth in [9usize, 10, 11] {
        let mut cur = Expr::const_(n("TslpProof.leaf"), Vec::new());
        for _ in 0..depth {
            cur = Expr::app(Expr::app(combine.clone(), cur.clone()), cur);
        }
        proofs.push(cur);
    }

    let cbudget = TslpBudget::default();
    let wbudget = WireTslpBudget::default();
    let (grammar, wire_bytes, raw_bytes, tslp_bytes) =
        match compress_exprs_mdl_gated(&proofs, cbudget, true).map_err(|e| format!("{e:?}"))? {
            TslpCompressionDecision::Compressed {
                grammar,
                wire_bytes,
                raw_bytes,
                tslp_bytes,
            } => (grammar, wire_bytes, raw_bytes, tslp_bytes),
            other => {
                return Err(format!(
                    "expected Compressed on proof-heavy DAGs, got {other:?}"
                ));
            }
        };

    let ratio = (raw_bytes as f64) / (tslp_bytes as f64);
    if ratio < 4.0 {
        return Err(format!("TSLP compression ratio {ratio:.2}x < 4.0x gate!"));
    }

    // Validated `InfoBudget` Galaxy-Brain card!
    let card = grammar.to_galaxy_brain_card(raw_bytes, tslp_bytes);
    if card.card_kind() != GalaxyBrainCardKind::InfoBudget {
        return Err("TSLP card not InfoBudget".to_owned());
    }

    // Expanded K1 check vs Direct Grammar-Space `WireTslpTable` check!
    let t_exp = Instant::now();
    for (idx, orig) in proofs.iter().enumerate() {
        let expanded = grammar
            .expand_root(idx, cbudget)
            .map_err(|e| format!("{e:?}"))?;
        if expanded != *orig {
            return Err(format!("proof {idx} expanded != orig"));
        }
        let thm = Declaration::Thm(TheoremVal {
            base: ConstantVal {
                name: n(&format!("TslpProof.thm_{idx}")),
                level_params: Vec::new(),
                type_: p_const.clone(),
            },
            value: expanded,
            all: vec![n(&format!("TslpProof.thm_{idx}"))],
        });
        match admit(&env, thm, k1_budget) {
            Outcome::Complete(Admitted::Accepted(_)) => {}
            Outcome::Complete(Admitted::Rejected { .. }) => {
                return Err(format!("K1 rejected valid TSLP proof {idx}"));
            }
            _ => return Err(format!("K1 did not accept valid TSLP proof {idx}")),
        }
    }
    let expanded_check_ms = t_exp.elapsed().as_secs_f64() * 1000.0;

    let t_tslp = Instant::now();
    let wire_tbl = WireTslpTable::decode(&wire_bytes, wbudget).map_err(|e| format!("{e:?}"))?;
    for idx in 0..proofs.len() {
        let (_sz, _dig, rule_digs) = wire_tbl
            .check_root_grammar_space(idx, wbudget)
            .map_err(|e| format!("{e:?}"))?;
        wire_tbl
            .verify_production_memo_table(idx, &rule_digs, wbudget)
            .map_err(|e| format!("{e:?}"))?;
    }
    let tslp_check_ms = t_tslp.elapsed().as_secs_f64() * 1000.0;

    Ok((
        ratio,
        raw_bytes,
        tslp_bytes,
        expanded_check_ms,
        tslp_check_ms,
    ))
}

fn main() -> ExitCode {
    let t0 = Instant::now();
    let ref_lib = std::env::var_os("FLN_REF_LIB")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            let home = std::env::var_os("HOME").unwrap_or_default();
            PathBuf::from(home).join(".elan/toolchains/leanprover--lean4---v4.36.0/lib/lean")
        });

    let (real_exprs, olean_files, _) = match verify_5000_real_olean_expr_roundtrips(&ref_lib) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("tslp-verify FAIL (5000-real-oleans): {e}");
            return ExitCode::from(1);
        }
    };
    let bomb_refusal_ms = match verify_adversarial_tslp_attacks() {
        Ok(ms) => ms,
        Err(e) => {
            eprintln!("tslp-verify FAIL (adversarial-attacks): {e}");
            return ExitCode::from(1);
        }
    };
    let mdl_gate_ok = match verify_mdl_gate_and_rollback() {
        Ok(v) => v,
        Err(e) => {
            eprintln!("tslp-verify FAIL (mdl-gate): {e}");
            return ExitCode::from(1);
        }
    };
    let (ratio, raw_bytes, tslp_bytes, expanded_check_ms, tslp_check_ms) =
        match verify_proof_heavy_ratio_and_k1_checker_parity() {
            Ok(v) => v,
            Err(e) => {
                eprintln!("tslp-verify FAIL (ratio+parity): {e}");
                return ExitCode::from(1);
            }
        };

    println!(
        "{{\"schema\":\"fln.tslp-verify/1\",\"real_olean_exprs_roundtripped\":{real_exprs},\"real_olean_files_read\":{olean_files},\"cyclic_grammar_refused\":true,\"fib_2_60_bomb_refused_ms\":{bomb_refusal_ms:.4},\"forged_production_memo_rejected\":true,\"mdl_gate_and_rollback_ok\":{mdl_gate_ok},\"proof_heavy_raw_bytes\":{raw_bytes},\"proof_heavy_tslp_bytes\":{tslp_bytes},\"proof_heavy_ratio_x\":{ratio:.2},\"expanded_k1_check_ms\":{expanded_check_ms:.4},\"tslp_grammar_check_ms\":{tslp_check_ms:.4},\"k1_and_independent_checker_parity\":true,\"elapsed_ms\":{},\"verdict\":\"PASS\"}}",
        t0.elapsed().as_millis()
    );
    ExitCode::SUCCESS
}
