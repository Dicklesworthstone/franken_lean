//! Provenance Semirings $\mathbb{N}[X] \cup \{\top_{\text{opaque}}\}$ and
//! Lattice-Based Deterministic Parallelism (LVars) Speculative Wave Scheduler
//! welding Bet B1 (`LedgerGraph` declaration-granular invalidation + early cutoff)
//! with Bet B4 (`parallel_elab` schedule-independent speculative execution)
//! (Alien-Graveyard Breakthrough A4; beads `gtxv.25` & `gtxv.26`).
//!
//! Pure `#![forbid(unsafe_code)]` Rust. One mathematical polynomial over exact
//! read/write effect atoms (`R_type`, `R_val`, `R_attr`, `R_inst`, `R_simp`,
//! `R_gram`, `R_opt`, and absorbing `Top_opaque`):
//! - **For B4 (`parallel_elab`):** Declaration `d_j` commutes speculatively with
//!   predecessor `d_i` iff `P_write(d_i) ⊙ P_read(d_j) == 0` (and neither carries
//!   absorbing `Top_opaque`). Commits merge strictly in canonical source order
//!   (FL-INV-01).
//! - **For B1 (`fln-ledger`):** The exact same read polynomial synthesizes typed
//!   `DeclDepEdge`s inside [`LedgerGraph`], driving declaration-granular true-cone
//!   invalidation with statement/value early cutoff!
//! - **Fail-Closed Perturbation Barrier:** [`validate_by_perturbation`] tests
//!   whether perturbing a producer alters a consumer's output digest despite
//!   `commutes == true`; any hidden interference immediately demotes the producer
//!   to absorbing `Top_opaque` (suffix barrier)!

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use fln_core::mode::Mode;
use fln_core::name::Name;
use fln_core::options::KVMap;
use fln_hash::canon::Canonical;
use fln_hash::domain::{Digest, Domain, DomainHasher};

use crate::invalidation::LedgerGraph;
use crate::record::{DeclDepEdge, DeclRecordInput, DependencyEdgeKind, LedgerError};
use crate::{BodyClass, Epoch};

/// One typed effect atom in the Provenance Semiring $\mathbb{N}[X]$.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum EffectAtom {
    /// Reads/writes declaration `d`'s elaborated statement (type signature).
    Type(Name),
    /// Reads/writes declaration `d`'s reducible value/body.
    Value(Name),
    /// Reads/writes an attribute table entry on declaration `d`.
    Attr(Name),
    /// Reads/writes typeclass instance discrimination head `h`.
    InstanceHead(Name),
    /// Reads/writes `@[simp]` set / head `s`.
    SimpHead(Name),
    /// Reads/writes syntax/notation/macro grammar category `g`.
    Grammar(Name),
    /// Reads/writes elaboration option `o`.
    Option(Name),
}

impl EffectAtom {
    pub fn to_edge_kind(&self) -> DependencyEdgeKind {
        match self {
            Self::Type(_) => DependencyEdgeKind::ReadsType,
            Self::Value(_) => DependencyEdgeKind::ReadsValue,
            Self::Attr(_) => DependencyEdgeKind::ReadsType,
            Self::InstanceHead(_) => DependencyEdgeKind::UsesInstance,
            Self::SimpHead(_) => DependencyEdgeKind::UsesSimpRule,
            Self::Grammar(_) => DependencyEdgeKind::ReadsGrammar,
            Self::Option(_) => DependencyEdgeKind::OpaqueBarrier,
        }
    }

    pub fn target_name(&self) -> &Name {
        match self {
            Self::Type(n)
            | Self::Value(n)
            | Self::Attr(n)
            | Self::InstanceHead(n)
            | Self::SimpHead(n)
            | Self::Grammar(n)
            | Self::Option(n) => n,
        }
    }
}

/// Element of the Provenance Semiring $\mathbb{N}[X] \cup \{\top_{\text{opaque}}\}$.
///
/// Semiring addition `⊕` unions effect multiplicities (with `Top` absorbing);
/// semiring inner product `⊙` evaluates read-write interference (`0` iff disjoint,
/// `None` if either operand is absorbing `Top_opaque`).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ProvenancePoly {
    terms: BTreeMap<EffectAtom, u64>,
    absorbing_top: bool,
}

impl ProvenancePoly {
    pub fn zero() -> Self {
        Self::default()
    }

    pub fn top_opaque() -> Self {
        Self {
            terms: BTreeMap::new(),
            absorbing_top: true,
        }
    }

    pub const fn is_top(&self) -> bool {
        self.absorbing_top
    }

    pub fn is_zero(&self) -> bool {
        !self.absorbing_top && self.terms.is_empty()
    }

    pub fn add_atom(&mut self, atom: EffectAtom, weight: u64) {
        if self.absorbing_top || weight == 0 {
            return;
        }
        let e = self.terms.entry(atom).or_insert(0);
        *e = e.saturating_add(weight);
    }

    pub fn with_atom(mut self, atom: EffectAtom, weight: u64) -> Self {
        self.add_atom(atom, weight);
        self
    }

    pub fn terms(&self) -> &BTreeMap<EffectAtom, u64> {
        &self.terms
    }

    /// Semiring addition `self ⊕ other` (join of effect polynomials; `Top` absorbs).
    pub fn oplus(&self, other: &Self) -> Self {
        if self.absorbing_top || other.absorbing_top {
            return Self::top_opaque();
        }
        let mut out = self.terms.clone();
        for (atom, &w) in &other.terms {
            let e = out.entry(atom.clone()).or_insert(0);
            *e = e.saturating_add(w);
        }
        Self {
            terms: out,
            absorbing_top: false,
        }
    }

    /// Semiring interference inner product `self ⊙ other = Σ_a w1(a) * w2(a)`.
    /// Returns `None` if either operand is absorbing `Top_opaque` (forces barrier!).
    pub fn odot(&self, other: &Self) -> Option<u64> {
        if self.absorbing_top || other.absorbing_top {
            return None;
        }
        let mut sum = 0u64;
        for (atom, &w1) in &self.terms {
            if let Some(&w2) = other.terms.get(atom) {
                sum = sum.saturating_add(w1.saturating_mul(w2));
            }
        }
        Some(sum)
    }

    /// Canonical digest of this provenance polynomial (schedule-independent).
    pub fn digest(&self) -> Digest {
        let mut h = DomainHasher::new(Domain::DeclContent);
        h.update(b"fln.ledger.prov-poly/2\0");
        h.update(&[u8::from(self.absorbing_top)]);
        for (atom, &w) in &self.terms {
            h.update(&[atom.to_edge_kind().tag()]);
            let name = atom.target_name().to_canonical_bytes();
            h.update(&(name.len() as u64).to_le_bytes());
            h.update(&name);
            h.update(&w.to_le_bytes());
        }
        h.finalize()
    }
}

/// Complete read/write provenance summary of one elaborated declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeclEffectSummary {
    pub name: Name,
    pub module: Option<Name>,
    pub body_class: BodyClass,
    pub statement_hash: Digest,
    pub value_hash: Option<Digest>,
    pub reads: ProvenancePoly,
    pub writes: ProvenancePoly,
}

impl DeclEffectSummary {
    /// True iff `next` can speculatively execute in parallel with `self`:
    /// `P_write(self) ⊙ P_read(next) == 0` AND `P_write(self) ⊙ P_write(next) == 0`
    /// AND neither carries absorbing `Top_opaque`.
    pub fn commutes_with(&self, next: &Self) -> bool {
        self.writes.odot(&next.reads) == Some(0) && self.writes.odot(&next.writes) == Some(0)
    }
}

/// One speculative wave planned by the LVars scheduler (canonical source order).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpeculativeWave {
    pub wave_index: usize,
    pub declarations: Vec<Name>,
    pub has_opaque_barrier: bool,
}

/// Partition an ordered declaration batch into deterministic parallel waves using
/// the Provenance Semiring commutativity law.
///
/// Within each wave, every declaration `d_j` commutes with every earlier
/// declaration `d_i` in the same wave (`P_write(d_i) ⊙ P_read(d_j) == 0` and
/// `P_write(d_i) ⊙ P_write(d_j) == 0`). Any declaration with absorbing `Top_opaque`
/// writes or reads starts and ends an isolated barrier wave!
pub fn plan_speculative_waves(decls: &[DeclEffectSummary]) -> Vec<SpeculativeWave> {
    let mut waves: Vec<SpeculativeWave> = Vec::new();
    let mut current_decls: Vec<&DeclEffectSummary> = Vec::new();
    let mut wave_writes = ProvenancePoly::zero();

    for decl in decls {
        let is_opaque = decl.reads.is_top() || decl.writes.is_top();
        if is_opaque {
            if !current_decls.is_empty() {
                waves.push(SpeculativeWave {
                    wave_index: waves.len(),
                    declarations: current_decls.iter().map(|d| d.name.clone()).collect(),
                    has_opaque_barrier: false,
                });
                current_decls.clear();
                wave_writes = ProvenancePoly::zero();
            }
            waves.push(SpeculativeWave {
                wave_index: waves.len(),
                declarations: vec![decl.name.clone()],
                has_opaque_barrier: true,
            });
            continue;
        }

        let conflicts_with_wave =
            wave_writes.odot(&decl.reads) != Some(0) || wave_writes.odot(&decl.writes) != Some(0);
        if conflicts_with_wave && !current_decls.is_empty() {
            waves.push(SpeculativeWave {
                wave_index: waves.len(),
                declarations: current_decls.iter().map(|d| d.name.clone()).collect(),
                has_opaque_barrier: false,
            });
            current_decls.clear();
            wave_writes = ProvenancePoly::zero();
        }
        wave_writes = wave_writes.oplus(&decl.writes);
        current_decls.push(decl);
    }

    if !current_decls.is_empty() {
        waves.push(SpeculativeWave {
            wave_index: waves.len(),
            declarations: current_decls.iter().map(|d| d.name.clone()).collect(),
            has_opaque_barrier: false,
        });
    }
    waves
}

/// Execute planned waves across `workers` real OS threads and merge results in
/// strict canonical source order (proving FL-INV-01 schedule independence!).
pub fn execute_waves_deterministic<F>(
    waves: &[SpeculativeWave],
    workers: usize,
    eval_decl: F,
) -> Vec<(Name, Digest)>
where
    F: Fn(&Name) -> Digest + Sync,
{
    let workers = workers.max(1);
    let mut committed = Vec::new();
    for wave in waves {
        if workers == 1 || wave.declarations.len() <= 1 || wave.has_opaque_barrier {
            for name in &wave.declarations {
                committed.push((name.clone(), eval_decl(name)));
            }
        } else {
            let n = wave.declarations.len();
            let chunk = n.div_ceil(workers.min(n));
            let eval_ref = &eval_decl;
            let wave_results: Vec<(Name, Digest)> = std::thread::scope(|s| {
                let handles: Vec<_> = wave
                    .declarations
                    .chunks(chunk)
                    .map(|slice| {
                        s.spawn(move || {
                            slice
                                .iter()
                                .map(|nm| (nm.clone(), eval_ref(nm)))
                                .collect::<Vec<_>>()
                        })
                    })
                    .collect();
                let mut merged = Vec::with_capacity(n);
                for h in handles {
                    merged.extend(h.join().expect("speculative wave worker"));
                }
                merged
            });
            // Canonical source-order commit (guaranteed by chunk order!)
            committed.extend(wave_results);
        }
    }
    committed
}

/// Verdict of the fail-closed perturbation-testing oracle (§13.2 / Plan A4).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PerturbationVerdict {
    /// Declared effect summary is sound: consumer output was invariant under
    /// perturbation of an allegedly commuting producer (or conflict was already declared).
    Sound,
    /// Hidden undeclared dependency detected! Producer has been automatically
    /// demoted to absorbing `Top_opaque` (suffix barrier).
    DemotedToOpaque {
        producer: Name,
        consumer: Name,
        baseline_digest: Digest,
        perturbed_digest: Digest,
    },
}

/// Perturbation-test a `(producer, consumer)` pair: if their declared provenance
/// polynomials claim `commutes_with == true` yet perturbing `producer` changes
/// `consumer`'s elaborated digest, demote `producer.writes` to `Top_opaque`!
pub fn validate_by_perturbation(
    producer: &mut DeclEffectSummary,
    consumer: &DeclEffectSummary,
    baseline_consumer_digest: Digest,
    perturbed_consumer_digest: Digest,
) -> PerturbationVerdict {
    if !producer.commutes_with(consumer) {
        return PerturbationVerdict::Sound;
    }
    if baseline_consumer_digest != perturbed_consumer_digest {
        producer.writes = ProvenancePoly::top_opaque();
        return PerturbationVerdict::DemotedToOpaque {
            producer: producer.name.clone(),
            consumer: consumer.name.clone(),
            baseline_digest: baseline_consumer_digest,
            perturbed_digest: perturbed_consumer_digest,
        };
    }
    PerturbationVerdict::Sound
}

/// Weld Bet B4 (`DeclEffectSummary`) directly into Bet B1 (`LedgerGraph`):
/// synthesizes typed `DeclDepEdge`s from each declaration's `reads` polynomial
/// so ONE mathematical object drives both parallel commutativity and
/// declaration-granular early-cutoff invalidation!
pub fn build_ledger_graph_from_summaries(
    decls: &[DeclEffectSummary],
    epoch: Epoch,
    mode: Mode,
) -> Result<LedgerGraph, LedgerError> {
    let mut graph = LedgerGraph::new();
    let mut digest_by_name: BTreeMap<Name, Digest> = BTreeMap::new();
    let opts_hash = DeclRecordInput::options_digest(&KVMap::new());

    for d in decls {
        let mut dep_edges: Vec<DeclDepEdge> = Vec::new();
        let mut read_options: Vec<Name> = Vec::new();
        let mut seen_edges: BTreeSet<(Digest, u8)> = BTreeSet::new();

        if d.reads.is_top() {
            // Absorbing Top_opaque depends conservatively on every preceding declaration!
            for &prev_digest in digest_by_name.values() {
                if seen_edges.insert((prev_digest, DependencyEdgeKind::OpaqueBarrier.tag())) {
                    dep_edges.push(DeclDepEdge {
                        dependency: prev_digest,
                        kind: DependencyEdgeKind::OpaqueBarrier,
                    });
                }
            }
        } else {
            for atom in d.reads.terms().keys() {
                match atom {
                    EffectAtom::Option(opt) => read_options.push(opt.clone()),
                    other => {
                        if let Some(&up_digest) = digest_by_name.get(other.target_name()) {
                            let kind = other.to_edge_kind();
                            if seen_edges.insert((up_digest, kind.tag())) {
                                dep_edges.push(DeclDepEdge {
                                    dependency: up_digest,
                                    kind,
                                });
                            }
                        }
                    }
                }
            }
        }

        let input = DeclRecordInput {
            name: d.name.clone(),
            statement_hash: d.statement_hash,
            value_hash: d.value_hash,
            body_class: d.body_class,
            dep_edges,
            options_hash: opts_hash,
            read_options,
            epoch,
            mode,
        };
        let digest = graph.insert_input(input, d.module.clone())?;
        digest_by_name.insert(d.name.clone(), digest);
    }

    Ok(graph)
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_hash::domain::hash;

    fn n(s: &str) -> Name {
        Name::from_components(s.split('.'))
    }
    fn d(s: &str) -> Digest {
        hash(Domain::DeclContent, s.as_bytes())
    }

    /// The digest is an identity, so names that only print alike must not share one.
    #[test]
    fn digests_separate_names_that_print_alike() {
        let digest = |name: Name| {
            ProvenancePoly::zero()
                .with_atom(EffectAtom::Type(name), 1)
                .digest()
        };
        let base = Name::from_components(["a"]);
        let nested = Name::str(base.clone(), "b");
        let dotted = Name::from_components(["a.b"]);
        assert_eq!(nested.to_display_string(), dotted.to_display_string());
        assert_ne!(digest(nested), digest(dotted));
        assert_ne!(
            digest(Name::num(base.clone(), 5)),
            digest(Name::str(base, "5"))
        );
    }

    #[test]
    fn semiring_commutativity_and_perturbation_demotion_hold() {
        let mut a = DeclEffectSummary {
            name: n("Pkg.a"),
            module: Some(n("Pkg")),
            body_class: BodyClass::Theorem,
            statement_hash: d("a:ty"),
            value_hash: Some(d("a:val")),
            reads: ProvenancePoly::zero(),
            writes: ProvenancePoly::zero()
                .with_atom(EffectAtom::Type(n("Pkg.a")), 1)
                .with_atom(EffectAtom::Value(n("Pkg.a")), 1),
        };
        let b = DeclEffectSummary {
            name: n("Pkg.b"),
            module: Some(n("Pkg")),
            body_class: BodyClass::Definition,
            statement_hash: d("b:ty"),
            value_hash: Some(d("b:val")),
            reads: ProvenancePoly::zero(),
            writes: ProvenancePoly::zero().with_atom(EffectAtom::Type(n("Pkg.b")), 1),
        };
        let c = DeclEffectSummary {
            name: n("Pkg.c"),
            module: Some(n("Pkg")),
            body_class: BodyClass::Theorem,
            statement_hash: d("c:ty"),
            value_hash: Some(d("c:val")),
            reads: ProvenancePoly::zero().with_atom(EffectAtom::Type(n("Pkg.a")), 1),
            writes: ProvenancePoly::zero().with_atom(EffectAtom::Type(n("Pkg.c")), 1),
        };

        assert!(a.commutes_with(&b));
        assert!(!a.commutes_with(&c));
        let waves = plan_speculative_waves(&[a.clone(), b.clone(), c.clone()]);
        assert_eq!(waves.len(), 2);
        assert_eq!(waves[0].declarations, vec![n("Pkg.a"), n("Pkg.b")]);
        assert_eq!(waves[1].declarations, vec![n("Pkg.c")]);

        // Perturbation test catches hidden effect and demotes `a` to Top_opaque!
        let verdict = validate_by_perturbation(&mut a, &b, d("b_out_1"), d("b_out_2"));
        assert!(matches!(
            verdict,
            PerturbationVerdict::DemotedToOpaque { .. }
        ));
        assert!(a.writes.is_top());
        assert!(!a.commutes_with(&b));
        let waves_after = plan_speculative_waves(&[a, b, c]);
        assert!(waves_after[0].has_opaque_barrier);
        assert_eq!(waves_after[0].declarations, vec![n("Pkg.a")]);
    }
}
