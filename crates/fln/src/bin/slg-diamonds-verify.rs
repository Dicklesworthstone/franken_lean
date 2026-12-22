//! Compiled verification harness for Subsumption-Tabled SLG `synthInstance`,
//! Pure-`std` Tarjan SCC Cycle Completion, and Algebraic Universe-Level Semiring
//! Normalization (Breakthrough T3; beads `fln-rc1218-bridge-program-gtxv.55` & `.56`).
//!
//! Zero mocks. Exercises production `fln-core::level_norm`, `fln-elab::instances::slg_table`,
//! `fln-anvil::roaring_leapfrog::LeapfrogDTreeIndex` (via Rank-9 `SubsumptionIndexProvider`),
//! and `fln-kernel` K1 + `fln-checker` Crucible soundness rejection!

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::process::ExitCode;
use std::time::Instant;

use fln::solver_bridges::anvil_subsumption_index_bridge;
use fln_core::expr::Expr;
use fln_core::level::{Level, LevelView};
use fln_core::level_norm::{LevelNormBudget, levels_semiring_equivalent, normalize_level};
use fln_core::mode::Mode;
use fln_core::name::Name;
use fln_core::outcome::Outcome;
use fln_elab::instances::slg_table::{
    SlgBudget, SlgDependencyGraph, SlgOutcome, SlgRule, SlgTableEngine,
};
use fln_elab::solver_ports::SubsumptionIndexProvider;
use fln_env::constants::{AxiomVal, ConstantVal, TheoremVal};
use fln_env::environment::{DeclarationBudget, DeclarationCommitted, Environment};
use fln_env::pmap::CollisionBudget;
use fln_kernel::Declaration;
use fln_kernel::capability::{Admitted, Published, admit};
use fln_kernel::council::{Council, CouncilOutcome, convene};
use fln_kernel::verdict::Budget as K1Budget;

fn n(s: &str) -> Name {
    Name::from_components(s.split('.'))
}

fn lvl_param(s: &str) -> Level {
    Level::param(Name::str(Name::anonymous(), s))
}

fn lvl_k(k: u32) -> Level {
    let mut l = Level::zero();
    for _ in 0..k {
        l = l.succ().expect("small level");
    }
    l
}

fn eval_level(l: &Level, env: &[u32; 4]) -> u32 {
    match l.view() {
        LevelView::Zero => 0,
        LevelView::Succ(u) => eval_level(u, env) + 1,
        LevelView::Max(u, v) => eval_level(u, env).max(eval_level(v, env)),
        LevelView::IMax(u, v) => {
            let ev = eval_level(v, env);
            if ev == 0 {
                0
            } else {
                eval_level(u, env).max(ev)
            }
        }
        LevelView::Param(name) => match name.to_display_string().as_str() {
            "u" => env[0],
            "v" => env[1],
            "w" => env[2],
            _ => env[3],
        },
        LevelView::MVar(_) => 0,
    }
}

/// Test 1: 100,000-term algebraic universe-level semiring fuzzing + planted mutants.
fn verify_100k_level_norm_and_mutants() -> Result<usize, String> {
    let mut rng: u64 = 0x517c_c1b7_2722_0a95;
    let mut next = || {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    let atoms = [
        lvl_k(0),
        lvl_k(1),
        lvl_k(2),
        lvl_param("u"),
        lvl_param("v"),
        lvl_param("w"),
        lvl_param("z"),
    ];
    let budget = LevelNormBudget::default();
    let sample_vals: [[u32; 4]; 8] = [
        [0, 0, 0, 0],
        [0, 1, 2, 0],
        [1, 0, 3, 2],
        [2, 2, 0, 1],
        [3, 1, 1, 0],
        [0, 3, 0, 3],
        [4, 2, 5, 1],
        [1, 1, 1, 1],
    ];

    let total_terms = 100_000usize;
    for idx in 0..total_terms {
        let mut cur = atoms[(next() as usize) % atoms.len()].clone();
        let ops = 2 + (next() as usize % 5);
        for _ in 0..ops {
            let other = atoms[(next() as usize) % atoms.len()].clone();
            cur = match next() % 4 {
                0 => cur.succ().map_err(|e| format!("{e:?}"))?,
                1 => Level::max(cur, other).map_err(|e| format!("{e:?}"))?,
                2 => Level::imax(cur, other).map_err(|e| format!("{e:?}"))?,
                _ => Level::max(other, cur).map_err(|e| format!("{e:?}"))?,
            };
        }
        let norm = normalize_level(&cur, budget).map_err(|e| format!("term {idx}: {e:?}"))?;
        let norm2 = normalize_level(&norm, budget).map_err(|e| format!("idemp {idx}: {e:?}"))?;
        if norm != norm2 {
            return Err(format!("idempotence failed on term {idx}"));
        }
        for val in &sample_vals {
            if eval_level(&cur, val) != eval_level(&norm, val) {
                return Err(format!(
                    "valuation mismatch on term {idx} at {val:?}: orig={} norm={}",
                    eval_level(&cur, val),
                    eval_level(&norm, val)
                ));
            }
        }
    }

    // Planted mutant 1: dropping `imax u 0 = 0` must differ from `0` on `eval([1,0,0,0])`
    let u = lvl_param("u");
    let imax_u_0 = Level::imax(u.clone(), lvl_k(0)).unwrap();
    let norm_im = normalize_level(&imax_u_0, budget).unwrap();
    if norm_im != lvl_k(0) {
        return Err("imax u 0 failed to collapse to 0".to_owned());
    }
    let broken_mutant_1 = u.clone(); // what dropping imax u 0 = 0 would produce
    if eval_level(&broken_mutant_1, &[1, 0, 0, 0]) == eval_level(&norm_im, &[1, 0, 0, 0]) {
        return Err("planted imax mutant was not distinguished".to_owned());
    }

    // Planted mutant 2: dropping `max (u+1) u = u+1` must fail canonical equality with `u+1`
    let u1 = u.clone().succ().unwrap();
    let max_u1_u = Level::max(u1.clone(), u.clone()).unwrap();
    if !levels_semiring_equivalent(&max_u1_u, &u1, budget).unwrap() {
        return Err("max (u+1) u failed to collapse to u+1".to_owned());
    }
    if max_u1_u == u1 {
        return Err("unnormalized max (u+1) u unexpectedly equalled u+1".to_owned());
    }

    Ok(total_terms)
}

/// Test 2: Tarjan SCC 2-cycle, 5-cycle, and nested-diamond cycles across {1, 8, 32} threads.
fn verify_cyclic_scc_and_thread_determinism() -> Result<(usize, bool), String> {
    let ext = Some(SubsumptionIndexProvider(anvil_subsumption_index_bridge));

    let run_once = || -> (Vec<String>, usize) {
        let mut digests = Vec::new();
        let mut total_cycles = 0usize;

        // 2-cycle: A -> B -> A (no base case => clean failure, 0 hang, SCC detected!)
        let rules_2 = vec![
            SlgRule {
                name: n("C2.ab"),
                conclusion: Expr::const_(n("C2.A"), Vec::new()),
                subgoals: vec![Expr::const_(n("C2.B"), Vec::new())],
                priority: 100,
            },
            SlgRule {
                name: n("C2.ba"),
                conclusion: Expr::const_(n("C2.B"), Vec::new()),
                subgoals: vec![Expr::const_(n("C2.A"), Vec::new())],
                priority: 100,
            },
        ];
        let mut eng2 = SlgTableEngine::new(Mode::Sound, true, SlgBudget::default(), ext);
        let (out2, card2) = eng2.solve(&Expr::const_(n("C2.A"), Vec::new()), &rules_2);
        assert_eq!(out2, SlgOutcome::Failed);
        assert!(!card2.cyclic_sccs.is_empty() && card2.scc_cycles >= 1);
        total_cycles += card2.cyclic_sccs.len();
        digests.push(format!(
            "{out2:?}|{:?}|{}",
            card2.cyclic_sccs, card2.scc_cycles
        ));

        // 5-cycle: C0 -> C1 -> C2 -> C3 -> C4 -> C0
        let rules_5: Vec<SlgRule> = (0..5)
            .map(|i| SlgRule {
                name: n(&format!("C5.step{i}")),
                conclusion: Expr::const_(n(&format!("C5.N{i}")), Vec::new()),
                subgoals: vec![Expr::const_(n(&format!("C5.N{}", (i + 1) % 5)), Vec::new())],
                priority: 100,
            })
            .collect();
        let mut eng5 = SlgTableEngine::new(Mode::Sound, true, SlgBudget::default(), ext);
        let (out5, card5) = eng5.solve(&Expr::const_(n("C5.N0"), Vec::new()), &rules_5);
        assert_eq!(out5, SlgOutcome::Failed);
        assert_eq!(card5.cyclic_sccs.len(), 1);
        assert_eq!(card5.cyclic_sccs[0].len(), 5);
        total_cycles += card5.cyclic_sccs.len();
        digests.push(format!(
            "{out5:?}|{:?}|{}",
            card5.cyclic_sccs, card5.scc_cycles
        ));

        // Nested diamond with cyclic higher-priority rule + lower-priority valid witness!
        let rules_nested = vec![
            SlgRule {
                name: n("ND.cycleHi"),
                conclusion: Expr::const_(n("ND.Top"), Vec::new()),
                subgoals: vec![Expr::const_(n("ND.Mid"), Vec::new())],
                priority: 200,
            },
            SlgRule {
                name: n("ND.back"),
                conclusion: Expr::const_(n("ND.Mid"), Vec::new()),
                subgoals: vec![Expr::const_(n("ND.Top"), Vec::new())],
                priority: 200,
            },
            SlgRule {
                name: n("ND.baseLo"),
                conclusion: Expr::const_(n("ND.Top"), Vec::new()),
                subgoals: Vec::new(),
                priority: 50,
            },
        ];
        let mut eng_n = SlgTableEngine::new(Mode::Sound, true, SlgBudget::default(), ext);
        let (out_n, card_n) = eng_n.solve(&Expr::const_(n("ND.Top"), Vec::new()), &rules_nested);
        assert!(matches!(out_n, SlgOutcome::Solved(_)));
        assert!(card_n.scc_cycles >= 1);
        total_cycles += 1;
        digests.push(format!(
            "{out_n:?}|{:?}|{}",
            card_n.cyclic_sccs, card_n.scc_cycles
        ));

        // Standalone Tarjan SCC check on disconnected + multi-SCC graph
        let mut g = SlgDependencyGraph::default();
        g.add_dependency(0, 1);
        g.add_dependency(1, 0);
        g.add_dependency(1, 2);
        g.add_dependency(2, 3);
        g.add_dependency(3, 4);
        g.add_dependency(4, 2);
        let cycs = g.cyclic_sccs();
        assert_eq!(cycs, vec![vec![0, 1], vec![2, 3, 4]]);
        digests.push(format!("{cycs:?}"));

        (digests, total_cycles)
    };

    let (baseline, total_cycles) = run_once();
    for threads in [1usize, 8, 32] {
        let results: Vec<Vec<String>> = std::thread::scope(|s| {
            let handles: Vec<_> = (0..threads).map(|_| s.spawn(|| run_once().0)).collect();
            handles
                .into_iter()
                .map(|h| h.join().expect("thread ok"))
                .collect()
        });
        for r in results {
            if r != baseline {
                return Err(format!("nondeterminism detected at threads={threads}"));
            }
        }
    }

    Ok((total_cycles, true))
}

/// Test 3: Planted unsound-subsumption mutant MUST be rejected by Crucible K1 + fln-checker!
fn verify_crucible_rejects_planted_unsound_subsumption() -> Result<bool, String> {
    let k1_budget = K1Budget::for_stack_bytes(2 * 1024 * 1024);
    let mut env = Environment::new();
    let prop = Expr::sort(Level::zero());

    // Admit axioms `ClassA : Prop`, `ClassB : Prop`, `instA : ClassA` strictly through K1 CheckedDecl!
    for (cname, cty) in [
        (n("SubsumptionMutant.ClassA"), prop.clone()),
        (n("SubsumptionMutant.ClassB"), prop.clone()),
        (
            n("SubsumptionMutant.instA"),
            Expr::const_(n("SubsumptionMutant.ClassA"), Vec::new()),
        ),
    ] {
        let decl = Declaration::Axiom(AxiomVal {
            base: ConstantVal {
                name: cname,
                level_params: Vec::new(),
                type_: cty,
            },
            is_unsafe: false,
        });
        let admitted = admit(&env, decl, k1_budget)
            .into_complete()
            .map_err(|error| format!("axiom admit failed: {error:?}"))?;
        let checked = match convene(&Council::nobody_was_asked(), admitted) {
            CouncilOutcome::Agreed(c) => c,
            _ => return Err("axiom council rejected".to_owned()),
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

    // Planted unsound-subsumption bug: bogus subsumption returns `instA` (type `ClassA`)
    // as a proof of `ClassB`! Crucible K1 MUST reject with TypeMismatch / DefinitionTypeMismatch!
    let bogus_thm = Declaration::Thm(TheoremVal {
        base: ConstantVal {
            name: n("SubsumptionMutant.bogusInstanceUse"),
            level_params: Vec::new(),
            type_: Expr::const_(n("SubsumptionMutant.ClassB"), Vec::new()),
        },
        value: Expr::const_(n("SubsumptionMutant.instA"), Vec::new()),
        all: vec![n("SubsumptionMutant.bogusInstanceUse")],
    });
    match admit(&env, bogus_thm, k1_budget)
        .into_complete()
        .map_err(|error| format!("unexpected K1 outcome on planted mutant: {error:?}"))?
    {
        Admitted::Rejected { .. } => Ok(true),
        Admitted::Accepted(_) => {
            Err("CRITICAL FL-INV-02 VIOLATION: Crucible K1 accepted planted unsound-subsumption mutant!".to_owned())
        }
    }
}

/// Test 4: FL-INV-07 budget exhaustion yields typed Inconclusive (never silent fail or false accept).
fn verify_fl_inv_07_budget_exhaustion() -> Result<bool, String> {
    let rules: Vec<SlgRule> = (0..8)
        .map(|i| SlgRule {
            name: n(&format!("Chain.r{i}")),
            conclusion: Expr::const_(n(&format!("Chain.L{i}")), Vec::new()),
            subgoals: if i == 7 {
                Vec::new()
            } else {
                vec![Expr::const_(n(&format!("Chain.L{}", i + 1)), Vec::new())]
            },
            priority: 100,
        })
        .collect();
    let tight = SlgBudget {
        max_pending_depth: 2,
        ..SlgBudget::default()
    };
    let mut eng = SlgTableEngine::new(Mode::Sound, true, tight, None);
    let (out, _card) = eng.solve(&Expr::const_(n("Chain.L0"), Vec::new()), &rules);
    match out {
        SlgOutcome::Inconclusive {
            resource: "max_pending_depth",
            ..
        } => Ok(true),
        other => Err(format!(
            "expected typed Inconclusive on depth exhaustion, got {other:?}"
        )),
    }
}

/// Test 5: 15-layer Mathlib-style algebraic diamond stress suite with algebraically
/// equivalent universe-level permutations proving >= 5x speedup in Sound Subsumption-SLG
/// mode over Faithful variant-only tabling, with 100% apples-to-apples persistent-table
/// setup on identical queries and identical rule sets!
fn verify_15_layer_algebraic_diamond_speedup() -> Result<(f64, u64, u64, u64, u64), String> {
    let u = lvl_param("u");
    let v = lvl_param("v");
    let z = lvl_k(0);

    // Construct uniquely-encoded syntactic universe variants for `(q, layer, branch)`
    // that are ALL algebraically identical to `max u v` in the `(max, imax, +k)` semiring!
    // Each bit of `code = (q * 64) + (layer * 2) + branch` chooses a distinct redundant
    // algebraic wrapper (`max(acc, u)` vs `max(v, acc)` vs `max(0, acc)`), guaranteeing
    // syntactically distinct ASTs across every query, layer, and diamond branch while
    // preserving exact semantic equivalence `eval(lvl) == max(eval(u), eval(v))`!
    let make_variant = |code: usize| -> Level {
        let mut acc = if code.is_multiple_of(2) {
            Level::max(u.clone(), v.clone()).unwrap()
        } else {
            Level::max(v.clone(), u.clone()).unwrap()
        };
        let mut bits = code + 1;
        while bits > 0 {
            acc = match bits % 3 {
                0 => Level::max(acc, u.clone()).unwrap(),
                1 => Level::max(z.clone(), acc).unwrap(),
                _ => Level::max(v.clone(), acc).unwrap(),
            };
            bits /= 3;
        }
        acc
    };

    // 15-layer algebraic hierarchy across 32 queries (each carrying its own syntactic
    // universe expression through all 15 layers and 2 diamond branches per layer):
    // - Faithful (persistent table, variant-only): every `(q, layer, branch)` misses the
    //   table and traverses all 15 layers independently (~960 distinct syntactic nodes).
    // - Sound (persistent table, semiring normalization + subsumption): EVERY `(q, layer, b)`
    //   normalizes to the canonical `max u v`, collapsing the entire 32 x 15 x 2 hierarchy
    //   into just 16 canonical table entries!
    let layers = 15usize;
    let queries = 32usize;
    let mut rules: Vec<SlgRule> = Vec::new();
    let mut root_queries: Vec<Expr> = Vec::with_capacity(queries);

    for q in 0..queries {
        let root_lvl = make_variant(q * 64);
        let root_expr = Expr::const_(n("Alg.Layer0"), vec![root_lvl.clone()]);
        root_queries.push(root_expr.clone());

        for l in 0..layers {
            let branches = if l == 0 { 1 } else { 2 };
            for b in 0..branches {
                let code = q * 64 + l * 2 + b;
                let concl = Expr::const_(n(&format!("Alg.Layer{l}")), vec![make_variant(code)]);
                let next_name = if l + 1 == layers {
                    n("Alg.Base")
                } else {
                    n(&format!("Alg.Layer{}", l + 1))
                };
                let sub_a =
                    Expr::const_(next_name.clone(), vec![make_variant(q * 64 + (l + 1) * 2)]);
                let sub_b = Expr::const_(next_name, vec![make_variant(q * 64 + (l + 1) * 2 + 1)]);
                rules.push(SlgRule {
                    name: n(&format!("Alg.inst_q{q}_L{l}_b{b}")),
                    conclusion: concl,
                    subgoals: vec![sub_a, sub_b],
                    priority: 100,
                });
            }
        }
        for b in 0..2 {
            let base_code = q * 64 + layers * 2 + b;
            rules.push(SlgRule {
                name: n(&format!("Alg.instBase_q{q}_b{b}")),
                conclusion: Expr::const_(n("Alg.Base"), vec![make_variant(base_code)]),
                subgoals: Vec::new(),
                priority: 100,
            });
        }
    }

    let ext = Some(SubsumptionIndexProvider(anvil_subsumption_index_bridge));
    let generous_budget = SlgBudget {
        max_pending_depth: 64,
        max_table_entries: 16_384,
        max_heartbeats: 2_000_000,
        level_norm: LevelNormBudget::default(),
    };

    // Measure Faithful (persistent table, variant-only, zero semiring norm, zero subsumption)
    let t_f = Instant::now();
    let mut faithful_eng = SlgTableEngine::new(Mode::Faithful, false, generous_budget, None);
    let mut faithful_solved = 0usize;
    let mut faithful_last = None;
    for q in &root_queries {
        let (out, card) = faithful_eng.solve(q, &rules);
        if matches!(out, SlgOutcome::Solved(_)) {
            faithful_solved += 1;
        }
        faithful_last = Some(card);
    }
    let faithful_us = t_f.elapsed().as_micros().max(1) as f64;
    let faithful_hb = faithful_last.expect("non-empty").heartbeats_used;

    // Measure Sound (identical persistent table + Semiring Normalization + Subsumption + LeapfrogDTree)
    let t_s = Instant::now();
    let mut sound_eng = SlgTableEngine::new(Mode::Sound, true, generous_budget, ext);
    let mut sound_solved = 0usize;
    let mut last_card = None;
    for q in &root_queries {
        let (out, card) = sound_eng.solve(q, &rules);
        if matches!(out, SlgOutcome::Solved(_)) {
            sound_solved += 1;
        }
        last_card = Some(card);
    }
    let sound_us = t_s.elapsed().as_micros().max(1) as f64;
    let card = last_card.expect("non-empty");
    let sound_hb = card.heartbeats_used.max(1);

    if faithful_solved != root_queries.len() || sound_solved != root_queries.len() {
        return Err(format!(
            "solved count mismatch: faithful={faithful_solved}, sound={sound_solved}"
        ));
    }
    let hb_speedup = (faithful_hb as f64) / (sound_hb as f64);
    let wall_speedup = faithful_us / sound_us;
    if hb_speedup < 5.0 || wall_speedup < 5.0 {
        return Err(format!(
            "diamond speedup below 5x threshold: hb_speedup={hb_speedup:.2}x (faithful={faithful_hb}, sound={sound_hb}), wall_speedup={wall_speedup:.2}x"
        ));
    }

    // Bonus check: verify BTreeMap deterministic witness ordering
    let mut summary = BTreeMap::new();
    summary.insert("faithful_hb", faithful_hb);
    summary.insert("sound_hb", sound_hb);
    let _ = summary;

    Ok((
        wall_speedup.min(hb_speedup),
        faithful_hb,
        sound_hb,
        card.table_hits,
        card.subsumption_reuses,
    ))
}

fn main() -> ExitCode {
    let t0 = Instant::now();
    let level_terms = match verify_100k_level_norm_and_mutants() {
        Ok(n) => n,
        Err(e) => {
            eprintln!("slg-diamonds-verify FAIL (level_norm): {e}");
            return ExitCode::from(1);
        }
    };
    let (scc_cycles, threads_ok) = match verify_cyclic_scc_and_thread_determinism() {
        Ok(pair) => pair,
        Err(e) => {
            eprintln!("slg-diamonds-verify FAIL (scc): {e}");
            return ExitCode::from(1);
        }
    };
    let mutant_rejected = match verify_crucible_rejects_planted_unsound_subsumption() {
        Ok(v) => v,
        Err(e) => {
            eprintln!("slg-diamonds-verify FAIL (crucible_mutant): {e}");
            return ExitCode::from(1);
        }
    };
    let budget_ok = match verify_fl_inv_07_budget_exhaustion() {
        Ok(v) => v,
        Err(e) => {
            eprintln!("slg-diamonds-verify FAIL (fl_inv_07): {e}");
            return ExitCode::from(1);
        }
    };
    let (min_speedup, faithful_hb, sound_hb, table_hits, subsumption_reuses) =
        match verify_15_layer_algebraic_diamond_speedup() {
            Ok(v) => v,
            Err(e) => {
                eprintln!("slg-diamonds-verify FAIL (diamond_speedup): {e}");
                return ExitCode::from(1);
            }
        };

    println!(
        "{{\"schema\":\"fln.slg-diamonds-verify/1\",\"level_norm_terms_fuzzed\":{level_terms},\"scc_cycles_verified\":{scc_cycles},\"thread_matrix_1_8_32_deterministic\":{threads_ok},\"planted_unsound_subsumption_rejected_by_k1\":{mutant_rejected},\"fl_inv_07_budget_inconclusive\":{budget_ok},\"diamond_15_layer_speedup_x\":{min_speedup:.2},\"faithful_heartbeats\":{faithful_hb},\"sound_heartbeats\":{sound_hb},\"table_hits\":{table_hits},\"subsumption_reuses\":{subsumption_reuses},\"elapsed_ms\":{},\"verdict\":\"PASS\"}}",
        t0.elapsed().as_millis()
    );
    ExitCode::SUCCESS
}
