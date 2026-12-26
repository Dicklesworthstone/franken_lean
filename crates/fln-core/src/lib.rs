//! **fln-core** — names, levels, expressions, literals, options, and source positions —
//! the term-plane vocabulary shared by every FrankenLean subsystem (plan §21, §1.1).
//!
//! Everything here is **API surface, not internals**: user metaprograms pattern-match
//! on the constructor inventory and read the cached observables (hashes, loose-bvar
//! ranges, has-fvar/has-mvar flags), so each module reproduces the pinned Reference's
//! semantics bit-for-bit, with a source anchor on every rule. Where upstream would
//! `lean_internal_panic` on a packing overflow, this crate returns a typed error
//! instead — malformed input must never panic (plan D8 taxonomy, FL-INV-07 posture).
//!
//! The layout (bead franken_lean-p8a):
//! * [`lean_hash`] — the observable hash primitives (`mixHash`, `String.hash`);
//!   content addressing is fln-hash's charter, not this;
//! * [`name`] — hierarchical names, `Name.hash`, and both comparison orders;
//! * [`level`] — universe levels, the packed data word, and full normalization
//!   (including the `imax u 0 = 0` collapse Prop impredicativity depends on);
//! * [`expr`] — the kernel expression inventory with per-constructor cached data;
//! * [`options`] — `KVMap`/`DataValue` and the canonical resource limits;
//! * [`outcome`] — the FL-INV-07 operation-outcome algebra: complete / inconclusive /
//!   internal-fault, kept orthogonal to the [`diag`] cause vocabulary;
//! * [`pos`] — byte positions and the `FileMap` line/column model;
//! * [`ids`] — the distinct semantic-kind newtypes of §8.2b.
//!
//! [`scratch`] is the deliberate exception to "term-plane vocabulary": the
//! workspace's single test-scratch reclaimer lives at rank 0 so every harness
//! stands behind one fence with zero new dependency edges (bead
//! `franken_lean-eir2`, Option B; the decision record is the module's own header).
//! [`tree_identity`] is the same Option B for the cross-tree bake check (bead
//! `fln-cross-tree-baked-root-k60n`): macros expand `env!` at the call site so a
//! test binary refuses to answer for a checkout it was not compiled in.

#![forbid(unsafe_code)]

mod debug_walk;

pub mod arena;
pub mod diag;
pub mod divergence_barrier;
pub mod expr;
pub mod fast_map;
pub mod galaxy_brain;
pub mod hindsight;
pub mod ids;
pub mod lean_hash;
pub mod left_right;
pub mod level;
pub mod level_norm;
pub mod mode;
pub mod name;
pub mod options;
pub mod outcome;
pub mod pos;
pub mod s3_fifo;
pub mod scratch;
pub mod seqlock;
pub mod term_ops;
pub mod trace_port;
pub mod tree_identity;
pub mod tslp;
