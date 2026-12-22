//! Čech H¹ Sheaf Cohomology Obstruction Detector & Grothendieck Descent
//! Cross-Epoch Transport (Ambition Round 4 S1, Families 03 + 05;
//! bead `fln-rc1218-bridge-program-gtxv.49`).
//!
//! Pure `#![forbid(unsafe_code)]` Rust. Detects *local checks pass, global glue
//! fails* obstructions across mixed-producer `.olean` closures, `ExtensionJournal`
//! merges, `fln diff --merge` three-way merges, and cross-epoch `fln-ledger`
//! cache transport (`v4.36.0 -> v4.37.0`), emitting exact minimal obstruction
//! witnesses and validated `GalaxyBrainCardKind::Obstruction` cards.

use std::collections::{BTreeMap, BTreeSet};

use fln_core::galaxy_brain::{
    GalaxyBrainCard, GalaxyBrainCardInput, GalaxyBrainCardKind, GalaxyBrainValue,
};
use fln_hash::domain::{Digest, Domain, DomainHasher};

/// Extension plane over which local sections are restricted and glued.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ExtensionPlane {
    Env,
    LcnfSig,
    Simp,
    Inst,
    Notation,
    Macro,
    Option,
}

impl ExtensionPlane {
    pub const ALL: [Self; 7] = [
        Self::Env,
        Self::LcnfSig,
        Self::Simp,
        Self::Inst,
        Self::Notation,
        Self::Macro,
        Self::Option,
    ];

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Env => "env",
            Self::LcnfSig => "lcnf_sig",
            Self::Simp => "simp",
            Self::Inst => "inst",
            Self::Notation => "notation",
            Self::Macro => "macro",
            Self::Option => "option",
        }
    }
}

/// One local section `s_i ∈ F(U_i)` contributed by a module/branch patch `U_i`
/// on a named [`ExtensionPlane`], mapping canonical entry keys (e.g. constant
/// name, scoped notation key, instance head) to content digests.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LocalSection {
    pub patch_id: String,
    pub plane: ExtensionPlane,
    pub producer_tag: String,
    pub entries: BTreeMap<String, Digest>,
}

impl LocalSection {
    pub fn new(
        patch_id: impl Into<String>,
        plane: ExtensionPlane,
        producer_tag: impl Into<String>,
    ) -> Self {
        Self {
            patch_id: patch_id.into(),
            plane,
            producer_tag: producer_tag.into(),
            entries: BTreeMap::new(),
        }
    }

    pub fn with_entry(mut self, key: impl Into<String>, digest: Digest) -> Self {
        self.entries.insert(key.into(), digest);
        self
    }

    /// Restriction map `ρ_{U_i, U_i ∩ U_j}(s_i)` onto an overlap key set.
    pub fn restrict(&self, overlap_keys: &BTreeSet<String>) -> BTreeMap<String, Digest> {
        overlap_keys
            .iter()
            .filter_map(|k| self.entries.get(k).map(|&d| (k.clone(), d)))
            .collect()
    }
}

/// Explicit FL-INV-07 resource budget bounding Čech overlap enumeration and
/// Grothendieck descent transport classification. Exhaustion yields typed
/// [`CoherenceOutcome::Inconclusive`] and forces fail-closed fallback
/// (conservative cold re-elaboration or merge refusal — NEVER silent gluing!).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CoherenceBudget {
    pub max_cover_pairs: usize,
    pub max_obstructions: usize,
    pub max_triple_checks: usize,
    pub max_descent_checks: usize,
}

impl Default for CoherenceBudget {
    fn default() -> Self {
        Self {
            max_cover_pairs: 100_000,
            max_obstructions: 4_096,
            max_triple_checks: 100_000,
            max_descent_checks: 500_000,
        }
    }
}

/// FL-INV-07 outcome wrapper: resource exhaustion is NEVER coerced to
/// `h1_vanishes == true` or `TransportSafe`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CoherenceOutcome<T> {
    Complete(T),
    Inconclusive {
        resource: &'static str,
        limit: usize,
        observed: usize,
    },
}

/// Concrete deterministic remediation playbook entry emitted by a
/// [`CechObstruction`]: reconciling `patch_b` (or `patch_a`) on `(plane, overlap_key)`
/// to `target_digest` collapses `δ⁰(s)_{ij}` to `0`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RemediationAction {
    pub plane: ExtensionPlane,
    pub patch_a: String,
    pub patch_b: String,
    pub overlap_key: String,
    pub target_digest: Digest,
    pub playbook: String,
}

/// One non-trivial Čech 1-cocycle witness proving `H¹(U, F) != 0` on an overlap
/// `U_i ∩ U_j`: both patches claim the same canonical key on the same extension
/// plane with strictly distinct section digests.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CechObstruction {
    pub plane: ExtensionPlane,
    pub patch_a: String,
    pub producer_a: String,
    pub patch_b: String,
    pub producer_b: String,
    pub overlap_key: String,
    pub digest_a: Digest,
    pub digest_b: Digest,
}

impl CechObstruction {
    /// Emit a deterministic remediation action reconciling `patch_b` onto `patch_a`'s
    /// canonical digest on `(plane, overlap_key)`.
    pub fn remediation_playbook(&self) -> RemediationAction {
        RemediationAction {
            plane: self.plane,
            patch_a: self.patch_a.clone(),
            patch_b: self.patch_b.clone(),
            overlap_key: self.overlap_key.clone(),
            target_digest: self.digest_a,
            playbook: format!(
                "Reconcile extension plane '{}' key '{}' between {} ({}) and {} ({}) to canonical digest {:02x}{:02x}{:02x}{:02x}..",
                self.plane.as_str(),
                self.overlap_key,
                self.patch_a,
                self.producer_a,
                self.patch_b,
                self.producer_b,
                self.digest_a.0[0],
                self.digest_a.0[1],
                self.digest_a.0[2],
                self.digest_a.0[3],
            ),
        }
    }

    /// Emit a validated [`GalaxyBrainCard`] (`GalaxyBrainCardKind::ObstructionWitness`)
    /// diagnosing this exact gluing failure.
    pub fn to_galaxy_brain_card(&self) -> GalaxyBrainCard {
        let mut values = BTreeMap::new();
        values.insert(
            "plane".to_owned(),
            GalaxyBrainValue::Text(self.plane.as_str().to_owned()),
        );
        values.insert(
            "patch_a".to_owned(),
            GalaxyBrainValue::Text(self.patch_a.clone()),
        );
        values.insert(
            "patch_b".to_owned(),
            GalaxyBrainValue::Text(self.patch_b.clone()),
        );
        values.insert(
            "overlap_key".to_owned(),
            GalaxyBrainValue::Text(self.overlap_key.clone()),
        );

        GalaxyBrainCard::new(GalaxyBrainCardInput {
            id: format!(
                "cech-h1-{}-{}-{}-{}",
                self.plane.as_str(),
                self.patch_a,
                self.patch_b,
                self.overlap_key
            ),
            title: format!(
                "Čech H¹ gluing obstruction on {}: {}",
                self.plane.as_str(),
                self.overlap_key
            ),
            card_kind: GalaxyBrainCardKind::ObstructionWitness,
            equation: "δ⁰(s)_{ij} = ρ_{ij}(s_i) ⊖ ρ_{ji}(s_j) != 0  ==>  H¹(U, F) != 0".to_owned(),
            substituted: format!(
                "plane={} key={} {}({}) != {}({})",
                self.plane.as_str(),
                self.overlap_key,
                self.patch_a,
                self.producer_a,
                self.patch_b,
                self.producer_b
            ),
            values,
            intuition: format!(
                "Both {} and {} are locally valid, but their restrictions onto the shared '{}' key '{}' disagree, so no unique global section exists.",
                self.patch_a,
                self.patch_b,
                self.plane.as_str(),
                self.overlap_key
            ),
            assumptions: vec![
                "Global environment coherence requires identical section digests on every pairwise cover overlap U_i ∩ U_j.".to_owned(),
            ],
            counterfactual: format!(
                "Reconciling '{}' between {} and {} makes δ⁰(s)_{{ij}} = 0 and clears H¹.",
                self.overlap_key, self.patch_a, self.patch_b
            ),
            evidence_links: vec!["crates/fln-ledger/src/coherence.rs".to_owned()],
        })
        .expect("valid Cech H1 obstruction GalaxyBrainCard")
    }
}

/// Complete coherence verdict over a cover `{U_i}`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SheafCoherenceVerdict {
    pub h1_vanishes: bool,
    pub patches_checked: usize,
    pub overlaps_checked: usize,
    pub obstructions: Vec<CechObstruction>,
    /// Canonical glued global section `s ∈ F(⋃ U_i)` (present ONLY when `h1_vanishes`).
    pub global_section: Option<BTreeMap<(ExtensionPlane, String), Digest>>,
    /// Deterministic commitment digest over the cover & coherence verdict.
    pub witness_digest: Digest,
}

/// Compute the Čech 1-cocycle coboundary `δ⁰(s)` across all pairwise overlaps
/// `U_i ∩ U_j` of `sections` under an explicit FL-INV-07 [`CoherenceBudget`].
///
/// If cover-pair or obstruction budgets are exceeded, returns
/// [`CoherenceOutcome::Inconclusive`] so callers fail closed (conservative cold
/// re-elaboration or merge refusal — NEVER silent gluing!).
pub fn check_sheaf_coherence_budgeted(
    sections: &[LocalSection],
    budget: CoherenceBudget,
) -> CoherenceOutcome<SheafCoherenceVerdict> {
    // Group sections by ExtensionPlane in deterministic sorted patch_id order.
    let mut by_plane: BTreeMap<ExtensionPlane, Vec<&LocalSection>> = BTreeMap::new();
    for s in sections {
        by_plane.entry(s.plane).or_default().push(s);
    }
    for group in by_plane.values_mut() {
        group.sort_by(|a, b| {
            a.patch_id
                .cmp(&b.patch_id)
                .then_with(|| a.producer_tag.cmp(&b.producer_tag))
        });
    }

    let mut pairs_checked = 0usize;
    let mut overlaps_checked = 0usize;
    let mut obstructions = Vec::new();
    let mut glued: BTreeMap<(ExtensionPlane, String), Digest> = BTreeMap::new();

    for (plane, group) in &by_plane {
        for i in 0..group.len() {
            for (k, &v) in &group[i].entries {
                glued.entry((*plane, k.clone())).or_insert(v);
            }
            for j in (i + 1)..group.len() {
                pairs_checked += 1;
                if pairs_checked > budget.max_cover_pairs {
                    return CoherenceOutcome::Inconclusive {
                        resource: "max_cover_pairs",
                        limit: budget.max_cover_pairs,
                        observed: pairs_checked,
                    };
                }
                let a = group[i];
                let b = group[j];
                // Compute exact overlap U_i ∩ U_j.
                let overlap: BTreeSet<String> = a
                    .entries
                    .keys()
                    .filter(|k| b.entries.contains_key(*k))
                    .cloned()
                    .collect();
                if overlap.is_empty() {
                    continue;
                }
                let ra = a.restrict(&overlap);
                let rb = b.restrict(&overlap);
                for key in overlap {
                    overlaps_checked += 1;
                    let da = ra[&key];
                    let db = rb[&key];
                    if da != db {
                        if obstructions.len() >= budget.max_obstructions {
                            return CoherenceOutcome::Inconclusive {
                                resource: "max_obstructions",
                                limit: budget.max_obstructions,
                                observed: obstructions.len() + 1,
                            };
                        }
                        obstructions.push(CechObstruction {
                            plane: *plane,
                            patch_a: a.patch_id.clone(),
                            producer_a: a.producer_tag.clone(),
                            patch_b: b.patch_id.clone(),
                            producer_b: b.producer_tag.clone(),
                            overlap_key: key,
                            digest_a: da,
                            digest_b: db,
                        });
                    }
                }
            }
        }
    }

    let h1_vanishes = obstructions.is_empty();
    let mut hasher = DomainHasher::new(Domain::CacheKey);
    hasher.update(b"fln.ledger.cech-h1/1\0");
    hasher.update(&(sections.len() as u64).to_le_bytes());
    hasher.update(&(overlaps_checked as u64).to_le_bytes());
    hasher.update(&(obstructions.len() as u64).to_le_bytes());
    for ob in &obstructions {
        hasher.update(ob.plane.as_str().as_bytes());
        hasher.update(&[0]);
        hasher.update(ob.patch_a.as_bytes());
        hasher.update(&[0]);
        hasher.update(ob.patch_b.as_bytes());
        hasher.update(&[0]);
        hasher.update(ob.overlap_key.as_bytes());
        hasher.update(&ob.digest_a.0);
        hasher.update(&ob.digest_b.0);
    }

    CoherenceOutcome::Complete(SheafCoherenceVerdict {
        h1_vanishes,
        patches_checked: sections.len(),
        overlaps_checked,
        obstructions,
        global_section: if h1_vanishes { Some(glued) } else { None },
        witness_digest: hasher.finalize(),
    })
}

/// Convenience wrapper for [`check_sheaf_coherence_budgeted`] with default bounds.
pub fn check_sheaf_coherence(sections: &[LocalSection]) -> SheafCoherenceVerdict {
    match check_sheaf_coherence_budgeted(sections, CoherenceBudget::default()) {
        CoherenceOutcome::Complete(v) => v,
        CoherenceOutcome::Inconclusive { .. } => {
            // Unreachable for modest covers; fail closed if ever triggered.
            let mut hasher = DomainHasher::new(Domain::CacheKey);
            hasher.update(b"fln.ledger.cech-h1.inconclusive/1\0");
            SheafCoherenceVerdict {
                h1_vanishes: false,
                patches_checked: sections.len(),
                overlaps_checked: 0,
                obstructions: Vec::new(),
                global_section: None,
                witness_digest: hasher.finalize(),
            }
        }
    }
}

/// Apply a deterministic [`RemediationAction`] to a cover in place, reconciling
/// `patch_b`'s section on `(plane, overlap_key)` to `target_digest` so the
/// counterfactual coboundary `δ⁰(s)_{ij}` collapses to `0`.
pub fn apply_remediation(sections: &mut [LocalSection], action: &RemediationAction) -> bool {
    let mut applied = false;
    for sec in sections.iter_mut() {
        if sec.plane == action.plane && sec.patch_id == action.patch_b {
            sec.entries
                .insert(action.overlap_key.clone(), action.target_digest);
            applied = true;
        }
    }
    applied
}

/// Directed pairwise transition map `g_{ij}` on an overlap `U_i ∩ U_j`
/// (e.g., precedence/priority offset or namespace transition shift between
/// locally valid patches). Every single `TransitionCocycle` can satisfy local
/// pairwise checks while failing the global triple-overlap Čech 1-cocycle law
/// `g_{ij} + g_{jk} = g_{ik}` on `U_i ∩ U_j ∩ U_k`!
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TransitionCocycle {
    pub plane: ExtensionPlane,
    pub patch_from: String,
    pub patch_to: String,
    pub overlap_key: String,
    pub shift: i64,
    pub note: String,
}

/// Non-zero Čech 1-cocycle twist on a triple overlap `U_i ∩ U_j ∩ U_k` where
/// every pairwise overlap `(i,j)`, `(j,k)`, `(i,k)` is individually valid yet
/// `δ¹(g)_{ijk} = g_{ij} + g_{jk} - g_{ik} != 0`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TripleCocycleObstruction {
    pub plane: ExtensionPlane,
    pub patch_i: String,
    pub patch_j: String,
    pub patch_k: String,
    pub overlap_key: String,
    pub g_ij: i64,
    pub g_jk: i64,
    pub g_ik: i64,
    pub defect: i64,
}

impl TripleCocycleObstruction {
    /// Required value of `g_{ik}` to collapse `δ¹(g)_{ijk}` to `0`.
    pub fn remediated_g_ik(&self) -> i64 {
        self.g_ij.saturating_add(self.g_jk)
    }

    /// Emit a validated [`GalaxyBrainCard`] (`GalaxyBrainCardKind::ObstructionWitness`)
    /// proving global triple-overlap cocycle failure despite local pairwise passes.
    pub fn to_galaxy_brain_card(&self) -> GalaxyBrainCard {
        let mut values = BTreeMap::new();
        values.insert(
            "plane".to_owned(),
            GalaxyBrainValue::Text(self.plane.as_str().to_owned()),
        );
        values.insert(
            "patch_i".to_owned(),
            GalaxyBrainValue::Text(self.patch_i.clone()),
        );
        values.insert(
            "patch_j".to_owned(),
            GalaxyBrainValue::Text(self.patch_j.clone()),
        );
        values.insert(
            "patch_k".to_owned(),
            GalaxyBrainValue::Text(self.patch_k.clone()),
        );
        values.insert(
            "overlap_key".to_owned(),
            GalaxyBrainValue::Text(self.overlap_key.clone()),
        );
        values.insert("g_ij".to_owned(), GalaxyBrainValue::Int(self.g_ij));
        values.insert("g_jk".to_owned(), GalaxyBrainValue::Int(self.g_jk));
        values.insert("g_ik".to_owned(), GalaxyBrainValue::Int(self.g_ik));
        values.insert("defect".to_owned(), GalaxyBrainValue::Int(self.defect));

        GalaxyBrainCard::new(GalaxyBrainCardInput {
            id: format!(
                "cech-h1-triple-{}-{}-{}-{}-{}",
                self.plane.as_str(),
                self.patch_i,
                self.patch_j,
                self.patch_k,
                self.overlap_key
            ),
            title: format!(
                "Čech H¹ triple-overlap cocycle obstruction on {}: {}",
                self.plane.as_str(),
                self.overlap_key
            ),
            card_kind: GalaxyBrainCardKind::ObstructionWitness,
            equation: "δ¹(g)_{ijk} = g_{ij} + g_{jk} - g_{ik} != 0  ==>  H¹(U, F) != 0".to_owned(),
            substituted: format!(
                "plane={} key={} ({} -> {} -> {}): {} + {} - {} = {} != 0",
                self.plane.as_str(),
                self.overlap_key,
                self.patch_i,
                self.patch_j,
                self.patch_k,
                self.g_ij,
                self.g_jk,
                self.g_ik,
                self.defect
            ),
            values,
            intuition: format!(
                "Every pairwise overlap among ({}, {}, {}) is locally consistent on '{}', but composing {}->{} and {}->{} disagrees with {}->{} by {}.",
                self.patch_i,
                self.patch_j,
                self.patch_k,
                self.overlap_key,
                self.patch_i,
                self.patch_j,
                self.patch_j,
                self.patch_k,
                self.patch_i,
                self.patch_k,
                self.defect
            ),
            assumptions: vec![
                "Global sheaf descent over triple intersections U_i ∩ U_j ∩ U_k requires the 1-cocycle law g_ij + g_jk = g_ik.".to_owned(),
            ],
            counterfactual: format!(
                "Setting transition g_({},{}) to {} collapses δ¹(g)_{{ijk}} to 0 and restores global descent.",
                self.patch_i,
                self.patch_k,
                self.remediated_g_ik()
            ),
            evidence_links: vec!["crates/fln-ledger/src/coherence.rs".to_owned()],
        })
        .expect("valid triple-overlap Cech H1 GalaxyBrainCard")
    }
}

/// Verdict of triple-overlap Čech 1-cocycle checking across all triangles
/// `(U_i, U_j, U_k)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TripleCocycleVerdict {
    pub cocycle_vanishes: bool,
    pub triples_checked: usize,
    pub obstructions: Vec<TripleCocycleObstruction>,
    pub witness_digest: Digest,
}

/// Check the Čech 1-cocycle condition `g_{ij} + g_{jk} - g_{ik} == 0` on every
/// triple intersection `(U_i, U_j, U_k)` sharing `(plane, overlap_key)` under an
/// explicit FL-INV-07 [`CoherenceBudget`].
pub fn check_triple_cocycle_coherence(
    transitions: &[TransitionCocycle],
    budget: CoherenceBudget,
) -> CoherenceOutcome<TripleCocycleVerdict> {
    // Group directed transition shifts by `(plane, overlap_key)` in canonical sorted order.
    let mut by_key: BTreeMap<(ExtensionPlane, String), BTreeMap<(String, String), i64>> =
        BTreeMap::new();
    let mut patches_by_key: BTreeMap<(ExtensionPlane, String), BTreeSet<String>> = BTreeMap::new();

    for t in transitions {
        let k = (t.plane, t.overlap_key.clone());
        by_key
            .entry(k.clone())
            .or_default()
            .insert((t.patch_from.clone(), t.patch_to.clone()), t.shift);
        let pset = patches_by_key.entry(k).or_default();
        pset.insert(t.patch_from.clone());
        pset.insert(t.patch_to.clone());
    }

    let mut triples_checked = 0usize;
    let mut obstructions = Vec::new();

    for ((plane, overlap_key), edge_map) in &by_key {
        let patches: Vec<String> = patches_by_key
            .get(&(*plane, overlap_key.clone()))
            .map(|s| s.iter().cloned().collect())
            .unwrap_or_default();
        for a in 0..patches.len() {
            for b in (a + 1)..patches.len() {
                for c in (b + 1)..patches.len() {
                    let pi = &patches[a];
                    let pj = &patches[b];
                    let pk = &patches[c];
                    let Some(&g_ij) = edge_map.get(&(pi.clone(), pj.clone())) else {
                        continue;
                    };
                    let Some(&g_jk) = edge_map.get(&(pj.clone(), pk.clone())) else {
                        continue;
                    };
                    let Some(&g_ik) = edge_map.get(&(pi.clone(), pk.clone())) else {
                        continue;
                    };
                    triples_checked += 1;
                    if triples_checked > budget.max_triple_checks {
                        return CoherenceOutcome::Inconclusive {
                            resource: "max_triple_checks",
                            limit: budget.max_triple_checks,
                            observed: triples_checked,
                        };
                    }
                    let defect = g_ij.saturating_add(g_jk).saturating_sub(g_ik);
                    if defect != 0 {
                        if obstructions.len() >= budget.max_obstructions {
                            return CoherenceOutcome::Inconclusive {
                                resource: "max_obstructions",
                                limit: budget.max_obstructions,
                                observed: obstructions.len() + 1,
                            };
                        }
                        obstructions.push(TripleCocycleObstruction {
                            plane: *plane,
                            patch_i: pi.clone(),
                            patch_j: pj.clone(),
                            patch_k: pk.clone(),
                            overlap_key: overlap_key.clone(),
                            g_ij,
                            g_jk,
                            g_ik,
                            defect,
                        });
                    }
                }
            }
        }
    }

    let cocycle_vanishes = obstructions.is_empty();
    let mut hasher = DomainHasher::new(Domain::CacheKey);
    hasher.update(b"fln.ledger.cech-triple-cocycle/1\0");
    hasher.update(&(triples_checked as u64).to_le_bytes());
    hasher.update(&(obstructions.len() as u64).to_le_bytes());
    for ob in &obstructions {
        hasher.update(ob.plane.as_str().as_bytes());
        hasher.update(&[0]);
        hasher.update(ob.patch_i.as_bytes());
        hasher.update(&[0]);
        hasher.update(ob.patch_j.as_bytes());
        hasher.update(&[0]);
        hasher.update(ob.patch_k.as_bytes());
        hasher.update(&[0]);
        hasher.update(ob.overlap_key.as_bytes());
        hasher.update(&ob.defect.to_le_bytes());
    }

    CoherenceOutcome::Complete(TripleCocycleVerdict {
        cocycle_vanishes,
        triples_checked,
        obstructions,
        witness_digest: hasher.finalize(),
    })
}

/// Grothendieck Descent cross-epoch transport classification for a cached
/// declaration bridging epoch `source_epoch` -> `target_epoch`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DescentClassification {
    /// Every dependency & extension-plane datum satisfies the descent cocycle
    /// condition; the cached declaration transports safely with zero re-elaboration.
    TransportSafe,
    /// At least one dependency or extension plane changed incompatibly between
    /// epochs; declaration MUST be re-elaborated / re-checked.
    Obstructed { reasons: Vec<String> },
}

/// Evaluate Grothendieck Descent transport safety for a declaration with
/// dependency closure keys `deps` between `source_epoch_sections` and
/// `target_epoch_sections`.
pub fn classify_cross_epoch_descent(
    deps: &[String],
    source_entries: &BTreeMap<String, Digest>,
    target_entries: &BTreeMap<String, Digest>,
) -> DescentClassification {
    let mut reasons = Vec::new();
    for dep in deps {
        match (source_entries.get(dep), target_entries.get(dep)) {
            (Some(ds), Some(dt)) if ds == dt => {}
            (Some(_), Some(_)) => reasons.push(format!("digest_drift:{dep}")),
            (Some(_), None) => reasons.push(format!("removed_in_target_epoch:{dep}")),
            (None, Some(_)) => reasons.push(format!("missing_in_source_epoch:{dep}")),
            (None, None) => reasons.push(format!("unresolved_dependency:{dep}")),
        }
    }
    if reasons.is_empty() {
        DescentClassification::TransportSafe
    } else {
        DescentClassification::Obstructed { reasons }
    }
}

/// Complete Grothendieck Descent cross-epoch transport bundle partitioning all
/// declarations across `source_epoch -> target_epoch` across all 7 extension
/// planes, with FL-INV-07 fail-closed fallback to full cold rebuild on budget
/// exhaustion (guaranteeing 0 stale cache hits!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DescentTransportBundle {
    pub source_epoch: String,
    pub target_epoch: String,
    pub transported_decls: Vec<String>,
    pub rebuilt_decls: Vec<String>,
    pub obstructions: BTreeMap<String, Vec<String>>,
    pub checks_performed: usize,
    pub inconclusive: bool,
    pub fallback_cold_rebuild: bool,
    pub bundle_digest: Digest,
}

impl DescentTransportBundle {
    /// Emit a validated [`GalaxyBrainCard`] summarizing the cross-epoch descent
    /// transport partition (or fail-closed conservative fallback).
    pub fn to_galaxy_brain_card(&self) -> GalaxyBrainCard {
        let mut values = BTreeMap::new();
        values.insert(
            "source_epoch".to_owned(),
            GalaxyBrainValue::Text(self.source_epoch.clone()),
        );
        values.insert(
            "target_epoch".to_owned(),
            GalaxyBrainValue::Text(self.target_epoch.clone()),
        );
        values.insert(
            "transported_decls".to_owned(),
            GalaxyBrainValue::Uint(self.transported_decls.len() as u64),
        );
        values.insert(
            "rebuilt_decls".to_owned(),
            GalaxyBrainValue::Uint(self.rebuilt_decls.len() as u64),
        );
        values.insert(
            "inconclusive".to_owned(),
            GalaxyBrainValue::Bool(self.inconclusive),
        );

        let kind = if self.inconclusive || !self.obstructions.is_empty() {
            GalaxyBrainCardKind::ObstructionWitness
        } else {
            GalaxyBrainCardKind::TransportPlan
        };

        GalaxyBrainCard::new(GalaxyBrainCardInput {
            id: format!("grothendieck-descent-{}-to-{}", self.source_epoch, self.target_epoch),
            title: format!(
                "Grothendieck Descent Cross-Epoch Transport ({} -> {})",
                self.source_epoch, self.target_epoch
            ),
            card_kind: kind,
            equation: "TransportSafe(d) <==> ∀(p, k) ∈ deps(d), ρ_src(p, k) == ρ_tgt(p, k)  ∧  budget_ok"
                .to_owned(),
            substituted: format!(
                "transported={}, rebuilt={}, obstructed={}, inconclusive={}",
                self.transported_decls.len(),
                self.rebuilt_decls.len(),
                self.obstructions.len(),
                self.inconclusive
            ),
            values,
            intuition: if self.fallback_cold_rebuild {
                "Budget exhausted during descent check; failed closed (FL-INV-07) to full cold re-elaboration so zero stale declarations can ever enter the target epoch.".to_owned()
            } else {
                format!(
                    "{} declarations satisfy exact 7-plane descent coherence and skip cold re-elaboration; {} declarations carry epoch drift obstructions and MUST re-elaborate.",
                    self.transported_decls.len(),
                    self.rebuilt_decls.len()
                )
            },
            assumptions: vec![
                "Every declaration's dependency closure spans all 7 extension planes (env, lcnf_sig, simp, inst, notation, macro, option).".to_owned(),
                "FL-INV-07: any inconclusive check forces fallback_cold_rebuild=true with 0 transported declarations.".to_owned(),
            ],
            counterfactual: "Pinning any drifted (plane, key) back to its source-epoch digest moves its dependent declarations from rebuilt_decls into transported_decls.".to_owned(),
            evidence_links: vec!["crates/fln-ledger/src/coherence.rs".to_owned()],
        })
        .expect("valid DescentTransportBundle GalaxyBrainCard")
    }
}

/// Compute a deterministic 7-plane [`DescentTransportBundle`] bridging
/// `source_epoch -> target_epoch`. Exhausting `budget.max_descent_checks` fails
/// closed (`inconclusive = true`, `fallback_cold_rebuild = true`,
/// `transported_decls = []`, all declarations routed to `rebuilt_decls`).
pub fn compute_descent_transport_bundle(
    source_epoch: impl Into<String>,
    target_epoch: impl Into<String>,
    decl_deps: &BTreeMap<String, Vec<(ExtensionPlane, String)>>,
    source_planes: &BTreeMap<(ExtensionPlane, String), Digest>,
    target_planes: &BTreeMap<(ExtensionPlane, String), Digest>,
    budget: CoherenceBudget,
) -> DescentTransportBundle {
    let source_epoch = source_epoch.into();
    let target_epoch = target_epoch.into();
    let mut transported_decls = Vec::new();
    let mut rebuilt_decls = Vec::new();
    let mut obstructions: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut checks_performed = 0usize;
    let mut inconclusive = false;

    'outer: for (decl, deps) in decl_deps {
        let mut reasons = Vec::new();
        for (plane, key) in deps {
            checks_performed += 1;
            if checks_performed > budget.max_descent_checks {
                inconclusive = true;
                break 'outer;
            }
            let pk = (*plane, key.clone());
            match (source_planes.get(&pk), target_planes.get(&pk)) {
                (Some(ds), Some(dt)) if ds == dt => {}
                (Some(_), Some(_)) => {
                    reasons.push(format!("digest_drift:{}:{}", plane.as_str(), key));
                }
                (Some(_), None) => {
                    reasons.push(format!(
                        "removed_in_target_epoch:{}:{}",
                        plane.as_str(),
                        key
                    ));
                }
                (None, Some(_)) => {
                    reasons.push(format!(
                        "missing_in_source_epoch:{}:{}",
                        plane.as_str(),
                        key
                    ));
                }
                (None, None) => {
                    reasons.push(format!("unresolved_dependency:{}:{}", plane.as_str(), key));
                }
            }
        }
        if reasons.is_empty() {
            transported_decls.push(decl.clone());
        } else {
            rebuilt_decls.push(decl.clone());
            obstructions.insert(decl.clone(), reasons);
        }
    }

    let fallback_cold_rebuild = inconclusive;
    if fallback_cold_rebuild {
        // Fail closed (FL-INV-07): zero declarations may skip cold rebuild!
        transported_decls.clear();
        rebuilt_decls = decl_deps.keys().cloned().collect();
        obstructions.clear();
        for decl in &rebuilt_decls {
            obstructions.insert(
                decl.clone(),
                vec!["fl_inv_07_inconclusive_cold_rebuild_fallback".to_owned()],
            );
        }
    }

    let mut hasher = DomainHasher::new(Domain::CacheKey);
    hasher.update(b"fln.ledger.grothendieck-descent/1\0");
    hasher.update(source_epoch.as_bytes());
    hasher.update(&[0]);
    hasher.update(target_epoch.as_bytes());
    hasher.update(&[u8::from(inconclusive)]);
    for d in &transported_decls {
        hasher.update(b"T:");
        hasher.update(d.as_bytes());
        hasher.update(&[0]);
    }
    for d in &rebuilt_decls {
        hasher.update(b"R:");
        hasher.update(d.as_bytes());
        hasher.update(&[0]);
    }

    DescentTransportBundle {
        source_epoch,
        target_epoch,
        transported_decls,
        rebuilt_decls,
        obstructions,
        checks_performed,
        inconclusive,
        fallback_cold_rebuild,
        bundle_digest: hasher.finalize(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_hash::domain::hash;

    fn d(tag: &str) -> Digest {
        hash(Domain::CacheKey, tag.as_bytes())
    }

    #[test]
    fn coherent_cover_vanishes_h1_and_glues_unique_global_section() {
        let s1 = LocalSection::new("Init.Prelude", ExtensionPlane::LcnfSig, "frankenlean")
            .with_entry("Nat.add", d("sig:nat_add_v1"))
            .with_entry("Bool.not", d("sig:bool_not_v1"));
        let s2 = LocalSection::new("Init.Coe", ExtensionPlane::LcnfSig, "reference-v4.36.0")
            .with_entry("Nat.add", d("sig:nat_add_v1"))
            .with_entry("Coe.coe", d("sig:coe_v1"));

        let verdict = check_sheaf_coherence(&[s1, s2]);
        assert!(verdict.h1_vanishes);
        assert_eq!(verdict.overlaps_checked, 1);
        assert!(verdict.obstructions.is_empty());
        let glued = verdict.global_section.expect("unique global section");
        assert_eq!(glued.len(), 3);
    }

    #[test]
    fn planted_overlap_corruption_triggers_h1_obstruction_and_galaxy_brain_card() {
        let s1 = LocalSection::new("Init.Prelude", ExtensionPlane::LcnfSig, "frankenlean")
            .with_entry("impureSigExt:Nat.add", d("franken_sig"));
        let s2 = LocalSection::new("Init.Coe", ExtensionPlane::LcnfSig, "reference-v4.36.0")
            .with_entry("impureSigExt:Nat.add", d("ref_sig_mismatch"));

        let verdict = check_sheaf_coherence(&[s1, s2]);
        assert!(!verdict.h1_vanishes);
        assert!(verdict.global_section.is_none());
        assert_eq!(verdict.obstructions.len(), 1);
        let card = verdict.obstructions[0].to_galaxy_brain_card();
        assert_eq!(card.card_kind(), GalaxyBrainCardKind::ObstructionWitness);
        assert!(card.title().contains("impureSigExt:Nat.add"));
    }

    #[test]
    fn grothendieck_descent_separates_transport_safe_from_drifted_decls() {
        let mut v436 = BTreeMap::new();
        v436.insert("Nat.add".to_owned(), d("nat_add_same"));
        v436.insert("List.map".to_owned(), d("list_map_436"));

        let mut v437 = BTreeMap::new();
        v437.insert("Nat.add".to_owned(), d("nat_add_same"));
        v437.insert("List.map".to_owned(), d("list_map_437_changed"));

        assert_eq!(
            classify_cross_epoch_descent(&["Nat.add".to_owned()], &v436, &v437),
            DescentClassification::TransportSafe
        );
        assert_eq!(
            classify_cross_epoch_descent(
                &["Nat.add".to_owned(), "List.map".to_owned()],
                &v436,
                &v437
            ),
            DescentClassification::Obstructed {
                reasons: vec!["digest_drift:List.map".to_owned()]
            }
        );
    }
}
