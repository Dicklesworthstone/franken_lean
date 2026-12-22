//! **structure-guard** — the workspace structural CI gate (bead fln-8mj).
//!
//! Compares the actual cargo workspace against the reviewed acknowledgment files
//! `ci/WORKSPACE_GRAPH.txt` and `ci/UNSAFE_LEDGER.txt` and enforces, statically:
//!
//! * the **snapshot law** — every crate and every inter-crate dependency edge must be
//!   explicitly acknowledged in the reviewed graph file, both directions;
//! * the **strictly-downward layering** of plan §5/§21 (`rank(from) > rank(to)`);
//! * the **D3 structural laws** — declared transitive prohibitions (no `fln-unsafe-*`
//!   path into `fln-kernel`/`fln-checker`; kernel/checker engine independence);
//! * the **trust-base covenants** — exhaustive direct-dependency allowlists for
//!   `fln-kernel`/`fln-checker` and the ≤ 12 KLOC kernel line-count covenant;
//! * the **unsafe posture** — `#![forbid(unsafe_code)]` at every ordinary crate root,
//!   `#![deny(unsafe_code)]` at boundary-crate roots, and a ledger row for every
//!   `#[allow(unsafe_code)]` site (stale rows fail too);
//! * the **closed dependency universe** (D1) — external dependencies only from the
//!   FrankenSuite allowlist, only by `path`.
//!
//! The guard is deliberately `std`-only (D1 applies to the apparatus too) and parses a
//! constrained, uniform Cargo.toml style; a manifest it cannot parse is a finding, not
//! a guess. Exit codes: 0 clean, 1 findings, 2 setup/parse failure at the root.

#![forbid(unsafe_code)]

pub mod antirot;
pub mod boundary_api;
pub mod checks;
pub mod contract_handoff;
pub mod contract_inventory;
pub mod export_status;
pub mod graph;
pub mod ledger;
pub mod lockfile;
pub mod manifest;
pub mod mode_closure;
pub mod ownership_publication;
pub mod report;
pub mod scratch;

/// Workspace-relative path of the reviewed graph acknowledgment file.
pub const GRAPH_FILE: &str = "ci/WORKSPACE_GRAPH.txt";
/// Workspace-relative path of the unsafe-boundary ledger.
pub const LEDGER_FILE: &str = "ci/UNSAFE_LEDGER.txt";
/// Workspace-relative path of the reviewed boundary-crate public-API allowlist.
pub const BOUNDARY_API_FILE: &str = "ci/BOUNDARY_API.txt";
/// Workspace-relative path of the reviewed per-symbol C-export status ledger (§6.5).
pub const EXPORT_STATUS_FILE: &str = "ci/ABI_EXPORT_STATUS.txt";
/// Workspace-relative path of the generated ABI census the export covenant joins.
pub const ABI_CENSUS_FILE: &str = "crates/fln-rt/src/abi.rs";
/// The one crate allowed to carry `#[unsafe(export_name)]` sites (D3, §21.2).
pub const EXPORTING_CRATE: &str = "fln-unsafe-abi";
/// Workspace-relative path of the governed dependency-closure allowlist (D1).
pub const ALLOWLIST_FILE: &str = "ci/CLOSURE_ALLOWLIST.txt";
/// Workspace-relative path of the one-ceremony pin file.
pub const SUITE_LOCK_FILE: &str = "SUITE.lock";
/// Workspace-relative path of the cargo lockfile the closure audit walks.
pub const LOCK_FILE: &str = "Cargo.lock";
/// Workspace-relative path of the toolchain pin that must agree with SUITE.lock.
pub const TOOLCHAIN_FILE: &str = "rust-toolchain.toml";
/// Workspace-relative path of the normative pin/target inventory schema.
pub const CONTRACT_INVENTORY_SCHEMA_FILE: &str = "contracts/CONTRACT_INVENTORY_V1.txt";
/// Workspace-relative path of the reviewed policy joined bijectively to raw pin rows.
pub const CONTRACT_INVENTORY_POLICY_FILE: &str = "ci/PIN_TARGET_POLICY.txt";
/// Target-indexed ABI layouts mechanically extracted from the pinned Reference header.
pub const ABI_TARGET_LAYOUT_FILE: &str = "contracts/ABI_TARGET_LAYOUT.txt";
/// Interrupted ABI-layout publication. Its presence makes layout authority inconclusive.
pub const ABI_TARGET_LAYOUT_CANDIDATE_FILE: &str = "contracts/ABI_TARGET_LAYOUT.txt.candidate";
/// Exact OLEAN/ILEAN facts mechanically extracted from pinned source and artifacts.
pub const OLEAN_ILEAN_FORMAT_FILE: &str = "contracts/OLEAN_ILEAN_FORMAT.txt";
/// Interrupted exact-format publication. Presence makes format authority inconclusive.
pub const OLEAN_ILEAN_FORMAT_CANDIDATE_FILE: &str = "contracts/OLEAN_ILEAN_FORMAT.txt.candidate";
/// Rooted publication envelope for the exact extern and builtin environment walks.
pub const EXTERN_BUILTIN_ENVIRONMENT_FILE: &str = "contracts/EXTERN_BUILTIN_ENVIRONMENT.txt";
/// Interrupted legacy extern projection publication.
pub const EXTERN_CENSUS_CANDIDATE_FILE: &str = "contracts/extern_census.tsv.candidate";
/// Interrupted builtin observation publication.
pub const BUILTIN_ENVIRONMENT_CANDIDATE_FILE: &str = "contracts/builtin_environment.tsv.candidate";
/// Interrupted second builtin observation shard publication.
pub const BUILTIN_ENVIRONMENT_001_CANDIDATE_FILE: &str =
    "contracts/builtin_environment.001.tsv.candidate";
/// Interrupted third builtin observation shard publication.
pub const BUILTIN_ENVIRONMENT_002_CANDIDATE_FILE: &str =
    "contracts/builtin_environment.002.tsv.candidate";
/// Interrupted builtin policy projection publication.
pub const BUILTIN_PARTITION_CANDIDATE_FILE: &str = "contracts/builtin_partition.tsv.candidate";
/// Interrupted extern/builtin envelope publication.
pub const EXTERN_BUILTIN_ENVIRONMENT_CANDIDATE_FILE: &str =
    "contracts/EXTERN_BUILTIN_ENVIRONMENT.txt.candidate";
/// Workspace-relative path of the atomically published derived pin/target inventory.
pub const CONTRACT_INVENTORY_FILE: &str = "contracts/PIN_TARGET_INVENTORY.txt";
/// Interrupted-publication sibling. Its presence makes inventory authority inconclusive.
pub const CONTRACT_INVENTORY_CANDIDATE_FILE: &str = "contracts/PIN_TARGET_INVENTORY.txt.candidate";
/// Normative schema for the terminal W1 cross-surface handoff.
pub const CONTRACT_HANDOFF_SCHEMA_FILE: &str = "contracts/CONTRACT_HANDOFF_V1.txt";
/// Reviewed exact list of generated outputs bound by the terminal handoff.
pub const CONTRACT_HANDOFF_POLICY_FILE: &str = "ci/CONTRACT_HANDOFF_POLICY.txt";
/// Atomically published terminal W1 handoff over every generated contract surface.
pub const CONTRACT_HANDOFF_FILE: &str = "contracts/CONTRACT_HANDOFF.txt";
/// Interrupted handoff publication. Its presence makes consumption inconclusive.
pub const CONTRACT_HANDOFF_CANDIDATE_FILE: &str = "contracts/CONTRACT_HANDOFF.txt.candidate";
/// Interrupted kernel-ownership publication. Presence makes evidence authority inconclusive.
pub const KERNEL_OWNERSHIP_CANDIDATE_FILE: &str = "ci/KERNEL_CONTRACT_OWNERSHIP.jsonl.candidate";
/// NDJSON schema identifier for robot output.
///
/// `/4` adds the terminal `mode_closure` object (bead `fln-q8qt`). The version moves
/// because the contract is an EXACT key set — `evidence.py:require_guard_keys` compares
/// `set(record) != expected` — so a consumer pinned to `/3` is broken by an added key
/// exactly as it is by a removed one. A schema id that stayed put while its exact key set
/// moved would be a version claiming to describe a shape it no longer describes.
///
/// `/5` adds terminal `data_grade` and `unestablished` fields (bead
/// `fln-census-empty-referent-no-mock-krb0`). They distinguish an audited handoff root from
/// an audit that established no evidence without promoting the latter to a failure.
///
/// `/6` adds terminal `line_count_covenants` (bead
/// `franken_lean-kernel-loc-covenant-not-disclosed-t0g7`). The enforcing walk already carries
/// each `count_loc` result; publishing that one value with its reviewed limit and derived
/// headroom makes the covenant a machine-readable gauge rather than a human-only wall.
pub const NDJSON_SCHEMA: &str = "structure-guard/6";
