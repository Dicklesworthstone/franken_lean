//! Monotone Submodular Diverse Premise & Witness Selection via Minoux Lazy
//! Accelerated Greedy (Families 27 + 32; beads `gtxv.45`/`46` & `gtxv.9`/`10`).
//!
//! Pure `#![forbid(unsafe_code)]` Rust. Maximizes facility-location / weighted
//! feature-coverage submodular objectives:
//!   `F(S) = sum_{f in U} w(f) * max_{i in S} sim(i, f) + lambda * sum_{i in S} rel(i)`
//! using Minoux's priority-queue Lazy Accelerated Greedy algorithm, eliminating
//! near-duplicate lemma flooding in Bloodhound/Envoy top-K retrieval and
//! maximizing `KERNEL_CONTRACT.md` rule-family coverage in foreign-witness
//! stratification.
//!
//! Emits a machine-checkable [`SubmodularSelectionCertificate`] proving the
//! `(1 - 1/e)` optimality lower bound (`>= 0.63212...`) from exact submodular
//! marginal upper bounds!

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};

/// One candidate item (lemma, module, or reject mutant) represented by its
/// relevance score and weighted coverage features (e.g., head constants, type
/// shape tokens, or `KERNEL_CONTRACT` rule families).
#[derive(Debug, Clone)]
pub struct SubmodularCandidate {
    pub id: String,
    pub relevance: f64,
    /// Map from feature/family name -> non-negative coverage affinity in `[0, 1]`.
    pub feature_weights: BTreeMap<String, f64>,
}

/// Machine-checkable certificate proving the `(1 - 1/e)` optimality bound of a
/// Minoux Lazy Accelerated Greedy selection!
#[derive(Debug, Clone, PartialEq)]
pub struct SubmodularSelectionCertificate {
    pub k_requested: usize,
    pub selected_ids: Vec<String>,
    pub objective_value: f64,
    /// Online Nemhauser-Wolsey-Fisher submodular upper bound on `OPT_k`:
    /// `OPT_k <= F(S) + sum of top-k remaining marginal gains`.
    pub certified_opt_upper_bound: f64,
    /// Certified approximation ratio `F(S) / certified_opt_upper_bound` (when positive).
    pub certified_ratio_lower_bound: f64,
    /// Theoretical `(1 - 1/e) ≈ 0.6321205588` guarantee for monotone submodular `F`.
    pub theoretical_nemhauser_bound: f64,
    /// Number of full marginal evaluations saved by Minoux lazy heap skipping.
    pub lazy_evals_skipped: usize,
    pub total_marginal_evals: usize,
    pub distinct_features_covered: usize,
    pub certificate_fingerprint: [u8; 32],
}

#[derive(Debug, Clone)]
struct HeapItem {
    upper_gain: f64,
    idx: usize,
    eval_round: usize,
}

impl PartialEq for HeapItem {
    fn eq(&self, other: &Self) -> bool {
        self.idx == other.idx
            && self.eval_round == other.eval_round
            && self.upper_gain.to_bits() == other.upper_gain.to_bits()
    }
}

impl Eq for HeapItem {}

impl PartialOrd for HeapItem {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for HeapItem {
    fn cmp(&self, other: &Self) -> Ordering {
        self.upper_gain
            .total_cmp(&other.upper_gain)
            .then_with(|| other.idx.cmp(&self.idx))
    }
}

/// Evaluate monotone submodular marginal gain of adding `cand` given the current
/// per-feature maximum coverage vector `current_cov` and feature importance `feat_w`:
///   `Δ(cand | S) = diversity_weight * sum_f feat_w[f] * max(0, sim(cand, f) - current_cov[f])
///                  + relevance_weight * max(0, cand.relevance)`
fn marginal_gain(
    cand: &SubmodularCandidate,
    current_cov: &BTreeMap<String, f64>,
    diversity_weight: f64,
    relevance_weight: f64,
) -> f64 {
    let mut div_gain = 0.0f64;
    for (feat, &w) in &cand.feature_weights {
        let clamped = w.max(0.0);
        let cur = current_cov.get(feat).copied().unwrap_or(0.0);
        if clamped > cur {
            div_gain += clamped - cur;
        }
    }
    diversity_weight * div_gain + relevance_weight * cand.relevance.max(0.0)
}

/// Evaluate exact monotone submodular objective `F(S)` for a given subset of indices
/// (used by tests to verify monotonicity, diminishing returns, and brute-force OPT).
pub fn evaluate_submodular_objective(
    candidates: &[SubmodularCandidate],
    selected_indices: &[usize],
    diversity_weight: f64,
    relevance_weight: f64,
) -> f64 {
    let mut cov: BTreeMap<String, f64> = BTreeMap::new();
    let mut rel_sum = 0.0f64;
    for &idx in selected_indices {
        let c = &candidates[idx];
        rel_sum += c.relevance.max(0.0);
        for (f, &w) in &c.feature_weights {
            let entry = cov.entry(f.clone()).or_insert(0.0);
            if w > *entry {
                *entry = w;
            }
        }
    }
    let div_sum: f64 = cov.values().sum();
    diversity_weight * div_sum + relevance_weight * rel_sum
}

/// Run **Minoux Lazy Accelerated Greedy** to select up to `k` diverse, relevant
/// candidates, returning `(selected_indices, SubmodularSelectionCertificate)`.
///
/// Deterministic tie-breaking by ascending candidate index guarantees FL-INV-01!
pub fn select_diverse_minoux_lazy_greedy(
    candidates: &[SubmodularCandidate],
    k: usize,
    diversity_weight: f64,
    relevance_weight: f64,
) -> (Vec<usize>, SubmodularSelectionCertificate) {
    let k_eff = k.min(candidates.len());
    let mut current_cov: BTreeMap<String, f64> = BTreeMap::new();
    let mut heap: BinaryHeap<HeapItem> = BinaryHeap::with_capacity(candidates.len());
    let mut total_evals = 0usize;

    // Initial pass: compute exact marginal gain Δ(i | ∅) for every candidate.
    for (idx, c) in candidates.iter().enumerate() {
        let g = marginal_gain(c, &current_cov, diversity_weight, relevance_weight);
        total_evals += 1;
        heap.push(HeapItem {
            upper_gain: g,
            idx,
            eval_round: 0,
        });
    }

    let mut selected: Vec<usize> = Vec::with_capacity(k_eff);
    let mut selected_set: BTreeSet<usize> = BTreeSet::new();
    let mut objective_value = 0.0f64;
    let mut lazy_evals_skipped = 0usize;

    for round in 1..=k_eff {
        let mut reevaluated_this_round = 0usize;
        let chosen = loop {
            let Some(top) = heap.pop() else {
                break None;
            };
            if top.eval_round == round {
                break Some(top);
            }
            let exact_gain = marginal_gain(
                &candidates[top.idx],
                &current_cov,
                diversity_weight,
                relevance_weight,
            );
            total_evals += 1;
            reevaluated_this_round += 1;
            let next_upper = heap
                .peek()
                .map(|h| h.upper_gain)
                .unwrap_or(f64::NEG_INFINITY);
            if exact_gain >= next_upper {
                break Some(HeapItem {
                    upper_gain: exact_gain,
                    idx: top.idx,
                    eval_round: round,
                });
            }
            heap.push(HeapItem {
                upper_gain: exact_gain,
                idx: top.idx,
                eval_round: round,
            });
        };

        let Some(winner) = chosen else {
            break;
        };
        let remaining_candidates = candidates.len().saturating_sub(selected.len());
        lazy_evals_skipped = lazy_evals_skipped
            .saturating_add(remaining_candidates.saturating_sub(reevaluated_this_round));

        selected.push(winner.idx);
        selected_set.insert(winner.idx);
        objective_value += winner.upper_gain;
        for (f, &w) in &candidates[winner.idx].feature_weights {
            let entry = current_cov.entry(f.clone()).or_insert(0.0);
            if w > *entry {
                *entry = w;
            }
        }
    }

    // Exact decomposed online submodular upper bound on OPT_k:
    // F(S) = D(S) + M(S), where D is monotone submodular coverage and M(S) = sum_{i in S} m(i) is modular.
    // For any subset S* with |S*| <= k:
    //   D(S*) <= D(S) + sum_{i in S* \ S} Δ_D(i | S)
    //   M(S*)  = sum_{i in S* \ S} m(i) + sum_{i in S* ∩ S} m(i)
    // Therefore F(S*) <= D(S) + sum_{i in S*} g(i), where g(i) = m(i) for i in S
    // and g(i) = Δ_D(i | S) + m(i) = Δ_F(i | S) for i not in S.
    // Summing the top-k values of g(i) over all V gives a mathematically exact,
    // tight online upper bound without double-counting the modular relevance term!
    let div_value: f64 = diversity_weight * current_cov.values().sum::<f64>();
    let mut upper_terms: Vec<f64> = candidates
        .iter()
        .enumerate()
        .map(|(i, c)| {
            if selected_set.contains(&i) {
                relevance_weight * c.relevance.max(0.0)
            } else {
                marginal_gain(c, &current_cov, diversity_weight, relevance_weight)
            }
        })
        .collect();
    upper_terms.sort_by(|a, b| b.total_cmp(a));
    let top_k_terms: f64 = upper_terms.into_iter().take(k_eff).sum();
    let certified_opt_upper_bound = (div_value + top_k_terms).max(objective_value);
    let certified_ratio_lower_bound = if certified_opt_upper_bound > 0.0 {
        (objective_value / certified_opt_upper_bound).clamp(0.0, 1.0)
    } else {
        1.0
    };
    let theoretical_nemhauser_bound = 1.0 - (-1.0f64).exp(); // 0.6321205588...
    let distinct_features_covered = current_cov.values().filter(|&&v| v > 0.0).count();
    let selected_ids: Vec<String> = selected.iter().map(|&i| candidates[i].id.clone()).collect();

    let mut fp = [0u8; 32];
    let mut state: [u64; 4] = [
        0xcbf2_9ce4_8422_2325,
        0x8422_2325_cbf2_9ce4,
        0x1000_0000_01b3_a5a5,
        0x517c_c1b7_2722_0a95,
    ];
    let mut mix = |bytes: &[u8]| {
        for (i, &b) in bytes.iter().enumerate() {
            let lane = i & 3;
            state[lane] ^= u64::from(b);
            state[lane] = state[lane].wrapping_mul(0x0000_0100_0000_01b3);
            state[(lane + 1) & 3] ^= state[lane].rotate_left(17);
        }
    };
    mix(b"fln.hound.submodular-cert/1\0");
    mix(&(k as u64).to_le_bytes());
    mix(&objective_value.to_bits().to_le_bytes());
    mix(&certified_opt_upper_bound.to_bits().to_le_bytes());
    for id in &selected_ids {
        mix(id.as_bytes());
        mix(&[0]);
    }
    for (idx, word) in state.iter().enumerate() {
        fp[idx * 8..(idx + 1) * 8].copy_from_slice(&word.to_le_bytes());
    }

    let cert = SubmodularSelectionCertificate {
        k_requested: k,
        selected_ids,
        objective_value,
        certified_opt_upper_bound,
        certified_ratio_lower_bound,
        theoretical_nemhauser_bound,
        lazy_evals_skipped,
        total_marginal_evals: total_evals,
        distinct_features_covered,
        certificate_fingerprint: fp,
    };
    (selected, cert)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn minoux_lazy_greedy_beats_naive_top_k_on_15_near_duplicates_and_3_distinct_families() {
        let mut cands = Vec::new();
        // 15 near-duplicate lemma variants of FamilyA with slightly higher raw relevance (0.95..0.81)
        for i in 0..15 {
            let mut fw = BTreeMap::new();
            fw.insert("family:AddMonoid".to_owned(), 1.0);
            cands.push(SubmodularCandidate {
                id: format!("NearDup.add_{i}"),
                relevance: 0.95 - (i as f64) * 0.005,
                feature_weights: fw,
            });
        }
        // 3 genuinely distinct required families with moderate relevance (0.75)
        for fam in ["family:MulRing", "family:OrderLe", "family:CardFinset"] {
            let mut fw = BTreeMap::new();
            fw.insert(fam.to_owned(), 1.0);
            cands.push(SubmodularCandidate {
                id: format!("Distinct.{fam}"),
                relevance: 0.75,
                feature_weights: fw,
            });
        }

        // Naive top-5 by raw relevance picks ONLY 1 family (all 5 from NearDup.add_0..4)!
        // Minoux Lazy Greedy picks ALL 4 distinct families in top-5!
        let (sel, cert) = select_diverse_minoux_lazy_greedy(&cands, 5, 1.0, 0.2);
        assert_eq!(sel.len(), 5);
        assert_eq!(cert.distinct_features_covered, 4);
        assert!(cert.lazy_evals_skipped > 0);
        assert!(cert.certified_ratio_lower_bound >= cert.theoretical_nemhauser_bound);
    }
}
