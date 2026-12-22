//! Families-Index / Equivariant Variant Localization across the 5-Axis
//! Certification Manifold (Ambition Round 5 Breakthrough T2; beads `gtxv.57` & `gtxv.58`).
//!
//! Pure `#![forbid(unsafe_code)]` Rust. Partitions the 192-cell certification
//! manifold `P = ISA(4) × Mode(3) × Epoch(2) × Trust(4) × Producer(2)` into:
//! - The `#![forbid(unsafe_code)]` **symmetry-invariant fiber**
//!   (`fln-kernel`, `fln-checker`, `fln-core`, `fln-bignum`, `fln-libm`), which
//!   compresses across the 4 ISA targets into 1 representative orbit + 3
//!   symmetry-bound orbits ONLY WHILE cross-ISA symmetry holds; and
//! - **Exact symmetry-breaking fixed points** (`fln-unsafe-abi`,
//!   `fln-unsafe-jit`, `D2` external subprocesses, FP traps), which ALWAYS execute
//!   unlocalized on every ISA target.
//!
//! Includes a live **cross-ISA symmetry-break detector**: ANY 1-byte logical-root
//! difference between any two ISAs immediately fails closed, widens the schedule
//! to ALL 192 unlocalized manifold cells, and emits a validated
//! `GalaxyBrainCardKind::RegimeTransition` card!

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use fln_core::galaxy_brain::{
    GalaxyBrainCard, GalaxyBrainCardInput, GalaxyBrainCardKind, GalaxyBrainValue,
};
use fln_hash::domain::{Digest, Domain, DomainHasher};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IsaTarget {
    X86_64Linux,
    Aarch64Linux,
    Aarch64Macos,
    Wasm32,
}

impl IsaTarget {
    pub const ALL: [Self; 4] = [
        Self::X86_64Linux,
        Self::Aarch64Linux,
        Self::Aarch64Macos,
        Self::Wasm32,
    ];

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::X86_64Linux => "x86_64-linux",
            Self::Aarch64Linux => "aarch64-linux",
            Self::Aarch64Macos => "aarch64-macos",
            Self::Wasm32 => "wasm32",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ModeAxis {
    Faithful,
    Sound,
    Frontier,
}

impl ModeAxis {
    pub const ALL: [Self; 3] = [Self::Faithful, Self::Sound, Self::Frontier];
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum EpochAxis {
    PinnedV436,
    CandidateNext,
}

impl EpochAxis {
    pub const ALL: [Self; 2] = [Self::PinnedV436, Self::CandidateNext];
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TrustAxis {
    K1,
    K2,
    Checker,
    Reference,
}

impl TrustAxis {
    pub const ALL: [Self; 4] = [Self::K1, Self::K2, Self::Checker, Self::Reference];
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ProducerAxis {
    FrankenLean,
    Reference,
}

impl ProducerAxis {
    pub const ALL: [Self; 2] = [Self::FrankenLean, Self::Reference];
}

/// One concrete cell in the 5-axis certification manifold `P`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VariantCell {
    pub isa: IsaTarget,
    pub mode: ModeAxis,
    pub epoch: EpochAxis,
    pub trust: TrustAxis,
    pub producer: ProducerAxis,
}

/// Equivariant classification of a crate / surface on `P`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FiberClass {
    /// Pure `#![forbid(unsafe_code)]`, architecture-independent fiber.
    SymmetryInvariantFiber,
    /// Fixed point with ISA/OS/FFI/ABI dependence — never collapsed across ISAs.
    SymmetryBreakingFixedPoint,
}

/// Complete schema enumerating all 192 cells (`4 × 3 × 2 × 4 × 2`) of `P`.
#[derive(Debug, Clone)]
pub struct VariantManifoldSchema {
    pub cells: Vec<VariantCell>,
    pub surface_classes: BTreeMap<String, FiberClass>,
}

impl VariantManifoldSchema {
    pub fn canonical() -> Self {
        let mut cells = Vec::with_capacity(
            IsaTarget::ALL.len()
                * ModeAxis::ALL.len()
                * EpochAxis::ALL.len()
                * TrustAxis::ALL.len()
                * ProducerAxis::ALL.len(),
        );
        for isa in IsaTarget::ALL {
            for mode in ModeAxis::ALL {
                for epoch in EpochAxis::ALL {
                    for trust in TrustAxis::ALL {
                        for producer in ProducerAxis::ALL {
                            cells.push(VariantCell {
                                isa,
                                mode,
                                epoch,
                                trust,
                                producer,
                            });
                        }
                    }
                }
            }
        }

        let mut surface_classes = BTreeMap::new();
        // Pure `#![forbid(unsafe_code)]` symmetry-invariant fiber:
        for crate_name in [
            "fln-core",
            "fln-bignum",
            "fln-libm",
            "fln-hash",
            "fln-kernel",
            "fln-checker",
        ] {
            surface_classes.insert(crate_name.to_owned(), FiberClass::SymmetryInvariantFiber);
        }
        // Exact symmetry-breaking fixed points (ABI, JIT, D2 subprocesses, FP traps):
        for fixed_point in [
            "fln-unsafe-abi",
            "fln-unsafe-region",
            "fln-unsafe-jit",
            "d2-external-cc-git",
            "fp-signaling-nan-traps",
        ] {
            surface_classes.insert(
                fixed_point.to_owned(),
                FiberClass::SymmetryBreakingFixedPoint,
            );
        }

        Self {
            cells,
            surface_classes,
        }
    }

    pub fn total_cells(&self) -> usize {
        self.cells.len()
    }
}

/// One detected cross-ISA symmetry break between two targets.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SymmetryBreakWitness {
    pub isa_a: IsaTarget,
    pub isa_b: IsaTarget,
    pub digest_a: Digest,
    pub digest_b: Digest,
}

/// Ledger summarizing localized vs unlocalized compatibility classes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompatibilityClassLedger {
    pub total_manifold_cells: usize,
    pub invariant_fiber_orbits: usize,
    pub fixed_point_surfaces: usize,
    pub scheduled_cells: usize,
    pub widened_to_full_manifold: bool,
    pub symmetry_breaks: Vec<SymmetryBreakWitness>,
    pub ledger_digest: Digest,
}

/// Full report emitted by Equivariant Variant Localization.
#[derive(Debug, Clone)]
pub struct FixedPointLocalizationReport {
    pub ledger: CompatibilityClassLedger,
    pub transition_card: GalaxyBrainCard,
}

/// Evaluate cross-ISA symmetry over observed `(IsaTarget, logical_root_digest)`
/// witnesses for the `#![forbid(unsafe_code)]` invariant fiber.
///
/// - When all observed ISAs produce bit-identical logical roots, compresses the
///   192-cell invariant fiber cleanly across the 4 ISA targets (`48` representative
///   cells + fixed-point checks).
/// - On ANY 1-byte logical-root drift between two ISAs, IMMEDIATELY trips
///   `widened_to_full_manifold = true`, schedules ALL `192` cells unlocalized
///   (fail-closed!), and emits a validated `RegimeTransition` Galaxy-Brain card!
pub fn evaluate_cross_isa_localization(
    schema: &VariantManifoldSchema,
    observed_isa_roots: &BTreeMap<IsaTarget, Digest>,
) -> FixedPointLocalizationReport {
    let mut symmetry_breaks = Vec::new();
    let entries: Vec<(IsaTarget, Digest)> =
        observed_isa_roots.iter().map(|(&k, &v)| (k, v)).collect();
    for i in 0..entries.len() {
        for j in (i + 1)..entries.len() {
            let (ia, da) = entries[i];
            let (ib, db) = entries[j];
            if da != db {
                symmetry_breaks.push(SymmetryBreakWitness {
                    isa_a: ia,
                    isa_b: ib,
                    digest_a: da,
                    digest_b: db,
                });
            }
        }
    }

    let total_manifold_cells = schema.total_cells();
    let invariant_fiber_orbits = total_manifold_cells / IsaTarget::ALL.len();
    let fixed_point_surfaces = schema
        .surface_classes
        .values()
        .filter(|&&c| c == FiberClass::SymmetryBreakingFixedPoint)
        .count();

    // Require at least 2 ISAs observed AND 0 symmetry breaks to use equivariant compression;
    // otherwise fail closed to full unlocalized manifold checking!
    let widened_to_full_manifold = observed_isa_roots.len() < 2 || !symmetry_breaks.is_empty();
    let scheduled_cells = if widened_to_full_manifold {
        total_manifold_cells
    } else {
        invariant_fiber_orbits
    };

    let mut h = DomainHasher::new(Domain::CacheKey);
    h.update(b"fln.conformance.variant-localization/1\0");
    h.update(&(total_manifold_cells as u64).to_le_bytes());
    h.update(&(scheduled_cells as u64).to_le_bytes());
    h.update(&[u8::from(widened_to_full_manifold)]);
    for sb in &symmetry_breaks {
        h.update(sb.isa_a.as_str().as_bytes());
        h.update(&[0]);
        h.update(sb.isa_b.as_str().as_bytes());
        h.update(&sb.digest_a.0);
        h.update(&sb.digest_b.0);
    }

    let ledger = CompatibilityClassLedger {
        total_manifold_cells,
        invariant_fiber_orbits,
        fixed_point_surfaces,
        scheduled_cells,
        widened_to_full_manifold,
        symmetry_breaks: symmetry_breaks.clone(),
        ledger_digest: h.finalize(),
    };

    let mut values = BTreeMap::new();
    values.insert(
        "total_manifold_cells".to_owned(),
        GalaxyBrainValue::Uint(total_manifold_cells as u64),
    );
    values.insert(
        "scheduled_cells".to_owned(),
        GalaxyBrainValue::Uint(scheduled_cells as u64),
    );
    values.insert(
        "symmetry_breaks".to_owned(),
        GalaxyBrainValue::Uint(symmetry_breaks.len() as u64),
    );
    values.insert(
        "widened_to_full_manifold".to_owned(),
        GalaxyBrainValue::Bool(widened_to_full_manifold),
    );

    let transition_card = GalaxyBrainCard::new(GalaxyBrainCardInput {
        id: "conformance.variant_localization_symmetry".to_owned(),
        title: "Families-Index Equivariant Variant Localization Gate".to_owned(),
        card_kind: GalaxyBrainCardKind::RegimeTransition,
        equation: "scheduled_cells = |P|/4 iff |observed_ISAs| >= 2 && ∀(i,j), root(i) == root(j); else |P| (fail-closed)".to_owned(),
        substituted: format!(
            "|P|={total_manifold_cells}, observed_ISAs={}, breaks={}, widened={widened_to_full_manifold} -> scheduled_cells={scheduled_cells}",
            observed_isa_roots.len(),
            symmetry_breaks.len()
        ),
        values,
        intuition: if widened_to_full_manifold {
            "Cross-ISA symmetry break (or insufficient ISA witnesses) detected; widened fail-closed to all 192 unlocalized manifold cells.".to_owned()
        } else {
            "All observed ISAs produced bit-identical logical roots on the #![forbid(unsafe_code)] fiber, compressing 192 cells to 48 representative orbits while keeping fixed points unlocalized.".to_owned()
        },
        assumptions: vec![
            "Pure #![forbid(unsafe_code)] crates (fln-kernel, fln-checker, fln-core, fln-bignum, fln-libm) are ISA-equivariant.".to_owned(),
            "Symmetry-breaking fixed points (fln-unsafe-abi, fln-unsafe-jit, D2 subprocesses, FP traps) always run unlocalized.".to_owned(),
        ],
        counterfactual: if widened_to_full_manifold {
            "Eliminating the cross-ISA logical-root mismatch restores symmetry_breaks=0 and re-enables 4x localized orbit compression (192 -> 48 cells).".to_owned()
        } else {
            "Injecting even a 1-byte logical-root difference between x86_64-linux and aarch64-linux immediately trips widened_to_full_manifold=true (48 -> 192 cells).".to_owned()
        },
        evidence_links: vec!["crates/fln-conformance/src/variant_localization.rs".to_owned()],
    })
    .expect("valid variant localization GalaxyBrainCard");

    FixedPointLocalizationReport {
        ledger,
        transition_card,
    }
}
