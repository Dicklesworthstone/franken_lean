//! §12.7 — Deterministic speculative tactic portfolio racing.
//!
//! Races heterogeneous tactic lanes (e.g. `norm_num`, `simp`, `egraph`,
//! `grind`) against one goal under either [`RacingPolicy::FirstSuccess`] or
//! [`RacingPolicy::ShortestProof`].
//!
//! FL-INV-01 (Determinism under parallelism):
//! * Under [`RacingPolicy::ShortestProof`], every lane executes and the unique
//!   winner minimizes `(expr_ast_size(&proof), lane_index)` regardless of
//!   thread scheduling.
//! * Under [`RacingPolicy::FirstSuccess`], lanes race speculatively in
//!   parallel while preserving **deterministic priority order**: as soon as
//!   lane `k` succeeds and all higher-priority lanes `0..k` have failed, every
//!   lower-priority lane `k+1..n` receives cooperative cancellation via
//!   per-lane `AtomicBool` flags and lane `k` wins — guaranteeing the exact
//!   same `(index, proof)` at 1, 8, or 32 threads!
//!
//! FL-INV-06: portfolio lanes emit ordinary untrusted `Expr` proof candidates;
//! winning proofs must still cross Crucible K1 and `fln-checker`.
//!
//! FL-INV-07: [`race_with_report`] preserves per-lane `Inconclusive` status so
//! callers distinguish resource/cancellation stops from genuine `AllFailed`.

use std::collections::BTreeMap;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;

use fln_core::expr::{Expr, ExprNode};

/// Policy for selecting the winner among speculative tactic runs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RacingPolicy {
    /// Lowest-index succeeding tactic wins deterministically; strictly
    /// lower-priority losers are cooperatively cancelled once a higher-priority
    /// lane succeeds.
    FirstSuccess,
    /// All lanes run to completion; smallest proof AST wins (ties broken by
    /// lowest lane index).
    ShortestProof,
}

/// Outcome of a portfolio race.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PortfolioOutcome {
    /// A tactic won the race.
    Winner {
        /// Index of the winning tactic in the input list.
        index: usize,
        /// The proof produced by the winner.
        proof: Expr,
    },
    /// All tactics failed or were inconclusive.
    AllFailed,
}

/// Result returned by one portfolio tactic lane.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PortfolioLaneOutcome {
    /// Lane produced a candidate proof term.
    Proved(Expr),
    /// Lane determined it cannot close the goal.
    Failed,
    /// Lane stopped due to resource cap or cooperative cancellation (FL-INV-07).
    Inconclusive,
}

/// Observable per-lane status recorded in [`PortfolioReport`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PortfolioLaneStatus {
    Proved {
        proof_nodes: u64,
    },
    Failed,
    Inconclusive,
    /// Lane had strictly lower priority than a deterministic [`RacingPolicy::FirstSuccess`] winner.
    Superseded,
}

/// Detailed portfolio race result separating `Inconclusive` stops from genuine
/// `AllFailed` (FL-INV-07).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PortfolioReport {
    pub outcome: PortfolioOutcome,
    pub lane_statuses: Vec<PortfolioLaneStatus>,
    pub any_inconclusive: bool,
}

/// Configuration for [`race`] / [`race_with_report`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PortfolioConfig {
    pub policy: RacingPolicy,
    /// Whether to execute lanes concurrently on scoped worker threads (`true`)
    /// or sequentially on the caller thread (`false`). Both modes produce the
    /// exact same [`PortfolioOutcome`] by FL-INV-01.
    pub parallel: bool,
}

impl Default for PortfolioConfig {
    fn default() -> Self {
        Self {
            policy: RacingPolicy::FirstSuccess,
            parallel: true,
        }
    }
}

/// Iterative, DAG-memoized (stack-safe, O(unique DAG nodes)) exact AST node
/// count of a Lean `Expr`, used as the deterministic proof-size metric for
/// [`RacingPolicy::ShortestProof`].
pub fn expr_ast_size(expr: &Expr) -> u64 {
    enum Work<'a> {
        Enter(&'a Expr),
        Finish(usize, usize),
    }

    let mut memo: BTreeMap<usize, u64> = BTreeMap::new();
    let mut stack: Vec<Work<'_>> = vec![Work::Enter(expr)];
    let mut values: Vec<u64> = Vec::new();

    while let Some(item) = stack.pop() {
        match item {
            Work::Enter(cur) => {
                let ptr = std::ptr::from_ref(cur.node()) as usize;
                if let Some(&cached) = memo.get(&ptr) {
                    values.push(cached);
                    continue;
                }
                match cur.node() {
                    ExprNode::App { f, a } => {
                        stack.push(Work::Finish(ptr, 2));
                        stack.push(Work::Enter(a));
                        stack.push(Work::Enter(f));
                    }
                    ExprNode::Lam {
                        binder_type, body, ..
                    }
                    | ExprNode::ForallE {
                        binder_type, body, ..
                    } => {
                        stack.push(Work::Finish(ptr, 2));
                        stack.push(Work::Enter(body));
                        stack.push(Work::Enter(binder_type));
                    }
                    ExprNode::LetE {
                        type_, value, body, ..
                    } => {
                        stack.push(Work::Finish(ptr, 3));
                        stack.push(Work::Enter(body));
                        stack.push(Work::Enter(value));
                        stack.push(Work::Enter(type_));
                    }
                    ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                        stack.push(Work::Finish(ptr, 1));
                        stack.push(Work::Enter(expr));
                    }
                    ExprNode::BVar { .. }
                    | ExprNode::FVar { .. }
                    | ExprNode::MVar { .. }
                    | ExprNode::Sort { .. }
                    | ExprNode::Const { .. }
                    | ExprNode::Lit { .. } => {
                        memo.insert(ptr, 1);
                        values.push(1);
                    }
                }
            }
            Work::Finish(ptr, child_count) => {
                let mut total = 1u64;
                for _ in 0..child_count {
                    let child = values.pop().unwrap_or(0);
                    total = total.saturating_add(child);
                }
                memo.insert(ptr, total);
                values.push(total);
            }
        }
    }

    values.pop().unwrap_or(0)
}

/// Race a slice of tactic closures under `config` and `external_cancel`,
/// returning [`PortfolioOutcome`].
pub fn race<F>(
    lanes: &[F],
    config: PortfolioConfig,
    external_cancel: &(dyn Fn() -> bool + Sync),
) -> PortfolioOutcome
where
    F: Fn(&dyn Fn() -> bool) -> PortfolioLaneOutcome + Sync,
{
    race_with_report(lanes, config, external_cancel).outcome
}

/// Race a slice of tactic closures under `config` and `external_cancel`,
/// returning both [`PortfolioOutcome`] and per-lane telemetry.
pub fn race_with_report<F>(
    lanes: &[F],
    config: PortfolioConfig,
    external_cancel: &(dyn Fn() -> bool + Sync),
) -> PortfolioReport
where
    F: Fn(&dyn Fn() -> bool) -> PortfolioLaneOutcome + Sync,
{
    if lanes.is_empty() {
        return PortfolioReport {
            outcome: PortfolioOutcome::AllFailed,
            lane_statuses: Vec::new(),
            any_inconclusive: false,
        };
    }

    let lane_results: Vec<PortfolioLaneOutcome> = if !config.parallel || lanes.len() == 1 {
        run_sequential(lanes, config.policy, external_cancel)
    } else {
        run_parallel_deterministic(lanes, config.policy, external_cancel)
    };

    summarize_results(lane_results, config.policy)
}

fn run_sequential<F>(
    lanes: &[F],
    policy: RacingPolicy,
    external_cancel: &(dyn Fn() -> bool + Sync),
) -> Vec<PortfolioLaneOutcome>
where
    F: Fn(&dyn Fn() -> bool) -> PortfolioLaneOutcome + Sync,
{
    let mut results = Vec::with_capacity(lanes.len());
    let mut winner_found = false;
    for lane in lanes {
        if winner_found && policy == RacingPolicy::FirstSuccess {
            results.push(PortfolioLaneOutcome::Inconclusive);
            continue;
        }
        let res = catch_unwind(AssertUnwindSafe(|| lane(external_cancel)))
            .unwrap_or(PortfolioLaneOutcome::Inconclusive);
        if matches!(res, PortfolioLaneOutcome::Proved(_)) {
            winner_found = true;
        }
        results.push(res);
    }
    results
}

fn run_parallel_deterministic<F>(
    lanes: &[F],
    policy: RacingPolicy,
    external_cancel: &(dyn Fn() -> bool + Sync),
) -> Vec<PortfolioLaneOutcome>
where
    F: Fn(&dyn Fn() -> bool) -> PortfolioLaneOutcome + Sync,
{
    let n = lanes.len();
    // Per-lane cooperative cancellation flags: under FirstSuccess, once lane `i`
    // succeeds, every strictly lower-priority lane `j > i` is cancelled immediately
    // while higher-priority lanes `0..i` run undisturbed to preserve FL-INV-01.
    let cancel_flags: Vec<AtomicBool> = (0..n).map(|_| AtomicBool::new(false)).collect();

    thread::scope(|scope| {
        let mut handles = Vec::with_capacity(n);
        for (idx, lane) in lanes.iter().enumerate() {
            let flags = &cancel_flags;
            handles.push(scope.spawn(move || {
                let is_cancelled = || flags[idx].load(Ordering::Acquire) || external_cancel();
                let outcome = lane(&is_cancelled);
                if policy == RacingPolicy::FirstSuccess
                    && matches!(outcome, PortfolioLaneOutcome::Proved(_))
                {
                    for later in &flags[idx + 1..] {
                        later.store(true, Ordering::Release);
                    }
                }
                outcome
            }));
        }
        handles
            .into_iter()
            .map(|h| h.join().unwrap_or(PortfolioLaneOutcome::Inconclusive))
            .collect()
    })
}

fn summarize_results(results: Vec<PortfolioLaneOutcome>, policy: RacingPolicy) -> PortfolioReport {
    let mut lane_statuses = Vec::with_capacity(results.len());
    let mut any_inconclusive = false;
    let mut best: Option<(usize, u64, Expr)> = None;

    for (idx, outcome) in results.into_iter().enumerate() {
        if policy == RacingPolicy::FirstSuccess && best.is_some() {
            lane_statuses.push(PortfolioLaneStatus::Superseded);
            continue;
        }
        match outcome {
            PortfolioLaneOutcome::Proved(proof) => {
                let size = expr_ast_size(&proof);
                lane_statuses.push(PortfolioLaneStatus::Proved { proof_nodes: size });
                let take = match (policy, &best) {
                    (_, None) => true,
                    (RacingPolicy::FirstSuccess, Some(_)) => false,
                    (RacingPolicy::ShortestProof, Some((_, best_size, _))) => size < *best_size,
                };
                if take {
                    best = Some((idx, size, proof));
                }
            }
            PortfolioLaneOutcome::Failed => {
                lane_statuses.push(PortfolioLaneStatus::Failed);
            }
            PortfolioLaneOutcome::Inconclusive => {
                any_inconclusive = true;
                lane_statuses.push(PortfolioLaneStatus::Inconclusive);
            }
        }
    }

    let outcome = match best {
        Some((index, _, proof)) => PortfolioOutcome::Winner { index, proof },
        None => PortfolioOutcome::AllFailed,
    };

    PortfolioReport {
        outcome,
        lane_statuses,
        any_inconclusive,
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;
    use std::sync::atomic::AtomicUsize;

    use fln_core::name::Name;

    use super::*;

    type BoxedLane = Box<dyn Fn(&dyn Fn() -> bool) -> PortfolioLaneOutcome + Send + Sync>;
    type FnLane = fn(&dyn Fn() -> bool) -> PortfolioLaneOutcome;

    fn c(name: &str) -> Expr {
        Expr::const_(Name::from_components([name]), Vec::new())
    }

    fn big_proof(depth: usize) -> Expr {
        (0..depth).fold(c("base"), |acc, _| Expr::app(c("step"), acc))
    }

    #[test]
    fn shortest_proof_picks_smallest_ast_with_lowest_index_tiebreak() {
        let p_large = big_proof(10);
        let p_small_a = big_proof(2);
        let p_small_b = big_proof(2);
        assert_eq!(expr_ast_size(&p_small_a), 5);
        assert_eq!(expr_ast_size(&p_large), 21);

        let lanes: Vec<BoxedLane> = vec![
            Box::new(move |_| PortfolioLaneOutcome::Proved(p_large.clone())),
            Box::new(|_| PortfolioLaneOutcome::Failed),
            Box::new(move |_| PortfolioLaneOutcome::Proved(p_small_a.clone())),
            Box::new(move |_| PortfolioLaneOutcome::Proved(p_small_b.clone())),
        ];
        let lane_refs: Vec<_> = lanes
            .iter()
            .map(|f| move |c: &dyn Fn() -> bool| f(c))
            .collect();

        for parallel in [false, true] {
            let report = race_with_report(
                &lane_refs,
                PortfolioConfig {
                    policy: RacingPolicy::ShortestProof,
                    parallel,
                },
                &|| false,
            );
            assert_eq!(
                report.outcome,
                PortfolioOutcome::Winner {
                    index: 2,
                    proof: big_proof(2),
                }
            );
            assert!(!report.any_inconclusive);
        }
    }

    #[test]
    fn first_success_is_deterministic_across_parallel_and_sequential_and_cancels_lower_priority() {
        use std::sync::Barrier;

        let p0 = big_proof(8);
        let p1 = big_proof(1);
        let lane2_saw_cancel = Arc::new(AtomicUsize::new(0));
        let c2 = Arc::clone(&lane2_saw_cancel);

        let lanes: Vec<BoxedLane> = vec![
            Box::new(move |_| PortfolioLaneOutcome::Proved(p0.clone())),
            Box::new(move |_| PortfolioLaneOutcome::Proved(p1.clone())),
            Box::new(move |cancel| {
                for _ in 0..10_000 {
                    if cancel() {
                        c2.fetch_add(1, Ordering::Relaxed);
                        return PortfolioLaneOutcome::Inconclusive;
                    }
                    std::hint::spin_loop();
                }
                PortfolioLaneOutcome::Failed
            }),
        ];
        let lane_refs: Vec<_> = lanes
            .iter()
            .map(|f| move |c: &dyn Fn() -> bool| f(c))
            .collect();

        let seq = race_with_report(
            &lane_refs,
            PortfolioConfig {
                policy: RacingPolicy::FirstSuccess,
                parallel: false,
            },
            &|| false,
        );
        for _ in 0..8 {
            let par = race_with_report(
                &lane_refs,
                PortfolioConfig {
                    policy: RacingPolicy::FirstSuccess,
                    parallel: true,
                },
                &|| false,
            );
            assert_eq!(
                par, seq,
                "FL-INV-01 violation: parallel FirstSuccess report differed from sequential"
            );
            assert_eq!(
                par.outcome,
                PortfolioOutcome::Winner {
                    index: 0,
                    proof: big_proof(8),
                }
            );
            assert_eq!(
                par.lane_statuses,
                vec![
                    PortfolioLaneStatus::Proved { proof_nodes: 17 },
                    PortfolioLaneStatus::Superseded,
                    PortfolioLaneStatus::Superseded,
                ]
            );
            assert!(!par.any_inconclusive);
        }

        // Deterministic cooperative-cancellation handshake: lane 0 and lane 1
        // rendezvous at a barrier so lane 1 is guaranteed to be running when
        // lane 0 returns `Proved`, then lane 1 observes `cancel() == true`.
        let barrier = Arc::new(Barrier::new(2));
        let b0 = Arc::clone(&barrier);
        let b1 = Arc::clone(&barrier);
        let observed_cancel = Arc::new(AtomicBool::new(false));
        let obs = Arc::clone(&observed_cancel);
        let p_fast = big_proof(3);

        let cancel_lanes: Vec<BoxedLane> = vec![
            Box::new(move |_| {
                b0.wait();
                PortfolioLaneOutcome::Proved(p_fast.clone())
            }),
            Box::new(move |cancel| {
                b1.wait();
                for _ in 0..5_000_000 {
                    if cancel() {
                        obs.store(true, Ordering::Release);
                        return PortfolioLaneOutcome::Inconclusive;
                    }
                    std::thread::yield_now();
                }
                PortfolioLaneOutcome::Failed
            }),
        ];
        let cancel_refs: Vec<_> = cancel_lanes
            .iter()
            .map(|f| move |c: &dyn Fn() -> bool| f(c))
            .collect();
        let report = race_with_report(
            &cancel_refs,
            PortfolioConfig {
                policy: RacingPolicy::FirstSuccess,
                parallel: true,
            },
            &|| false,
        );
        assert!(
            observed_cancel.load(Ordering::Acquire),
            "lower-priority lane must observe cooperative cancellation after lane 0 succeeds"
        );
        assert_eq!(
            report.outcome,
            PortfolioOutcome::Winner {
                index: 0,
                proof: big_proof(3),
            }
        );
        assert_eq!(
            report.lane_statuses,
            vec![
                PortfolioLaneStatus::Proved { proof_nodes: 7 },
                PortfolioLaneStatus::Superseded,
            ]
        );
    }

    #[test]
    fn expr_ast_size_memoizes_shared_dag_without_exponential_blowup() {
        let mut dag = c("leaf");
        for _ in 0..64 {
            dag = Expr::app(dag.clone(), dag);
        }
        assert_eq!(expr_ast_size(&dag), u64::MAX);
    }

    #[test]
    fn panicking_lane_degrades_to_inconclusive_identically_in_seq_and_par() {
        let p = big_proof(2);
        let lanes: Vec<BoxedLane> = vec![
            Box::new(|_| panic!("simulated tactic panic")),
            Box::new(move |_| PortfolioLaneOutcome::Proved(p.clone())),
        ];
        let lane_refs: Vec<_> = lanes
            .iter()
            .map(|f| move |c: &dyn Fn() -> bool| f(c))
            .collect();

        for policy in [RacingPolicy::FirstSuccess, RacingPolicy::ShortestProof] {
            let seq = race_with_report(
                &lane_refs,
                PortfolioConfig {
                    policy,
                    parallel: false,
                },
                &|| false,
            );
            let par = race_with_report(
                &lane_refs,
                PortfolioConfig {
                    policy,
                    parallel: true,
                },
                &|| false,
            );
            assert_eq!(par, seq);
            assert!(par.any_inconclusive);
            assert_eq!(par.lane_statuses[0], PortfolioLaneStatus::Inconclusive);
            assert_eq!(
                par.outcome,
                PortfolioOutcome::Winner {
                    index: 1,
                    proof: big_proof(2),
                }
            );
        }
    }

    #[test]
    fn external_cancellation_and_all_failed_report_honestly() {
        let lanes: Vec<FnLane> = vec![
            |cancel| {
                if cancel() {
                    PortfolioLaneOutcome::Inconclusive
                } else {
                    PortfolioLaneOutcome::Failed
                }
            },
            |_| PortfolioLaneOutcome::Failed,
        ];

        let fail_report = race_with_report(&lanes, PortfolioConfig::default(), &|| false);
        assert_eq!(fail_report.outcome, PortfolioOutcome::AllFailed);
        assert!(!fail_report.any_inconclusive);

        let cancel_report = race_with_report(&lanes, PortfolioConfig::default(), &|| true);
        assert_eq!(cancel_report.outcome, PortfolioOutcome::AllFailed);
        assert!(cancel_report.any_inconclusive);
    }
}
