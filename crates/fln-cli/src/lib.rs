//! **fln-cli** — front-door diagnostic adapters for the `lean`/`leanc`/`lake`
//! personalities and the `fln` multiplexer (plan §17.1; bead
//! `franken_lean-wlan`).
//!
//! `fln-core` supplies a typed [`ProjectionSnapshot`]. This crate owns the CLI
//! framing and JSON/NDJSON bytes. The bytes never become authority: exit class,
//! cause, positions, related spans, evidence links, and truncation markers all
//! remain bound to the snapshot returned beside them.

#![forbid(unsafe_code)]
// `fln serve-mcp` drives fastmcp_server's stdio loop over `NativePipeWriter`. Proving the queued
// write future `Send` (for its `Pin<Box<dyn Future + Send>>` coercion) walks the output queue's
// auto-trait chain deeper than the default limit of 128 once the writer is concrete, which the
// compiler reports as the future-incompatible `recursion_depth_exceeding_limit` lint. fastmcp_rust's
// own stdio binaries raise the limit the same way.
#![recursion_limit = "256"]

mod cache_cli;
mod capsule;
mod docs_cli;
mod goal_traces;
#[cfg(test)]
mod guard_filter_tests;
mod guard_messages;
#[cfg(test)]
mod guard_spec_tests;
mod imported_ir;
mod lake_build;
mod lean_deps;
pub mod mcp_server;
mod output;
mod receipt_coverage;
mod replay_cli;
pub mod runtime_plane;
mod search_cli;
mod semantic_diff_cli;
mod source_check;
mod source_evaluation;
mod source_main;
mod stdout_capture;

pub use output::{enable_cli_process_exit_fast_drop, write_output};

/// Install the binary's once-only panic router before starting workers. JSON
/// execution workers render caught panics themselves; other threads retain
/// the previously installed hook. Library callers choose their own policy.
pub fn install_json_execution_panic_hook() {
    stdout_capture::install_panic_hook();
}

use fln::source_check::modules::reuse::ImportPosture;
use fln_core::diag::{
    DIAGNOSTIC_PROJECTION_SCHEMA, DIAGNOSTIC_SOUND_BEHAVIOR_NOTE_NAME, DiagnosticChannel,
    DiagnosticColorPolicy, DiagnosticFormat, DiagnosticFrontend, DiagnosticPathPolicy, ExitClass,
    ProjectionRefusal, ProjectionRequest, ProjectionSnapshot, RelatedSpan, Severity,
    StructuredDiagnostic, StructuredInconclusive, StructuredInternalFault,
};
use fln_core::level::LevelView;
use fln_core::mode::Mode;
use fln_core::outcome::BoundedText;
use fln_hash::canon::{Canonical, DecodeBudget};
use fln_hash::cartridge::{
    CartridgeArchiveV1, CartridgeDecodeBudgetsV1, CartridgeIndexV1, CartridgeObjectKindV1,
    CartridgeTransportStateV1, ObjectRequirementV1, WarmDefeqCacheV1,
};
use fln_hash::certificate::DeclarationCertificateV1;
use fln_hash::domain::{Digest, Domain, DomainHasher};
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fmt;
use std::io::Read;
use std::path::{Path, PathBuf};

/// Default whole-file ceiling for `fln olean inspect`.
///
/// The largest pinned module is far smaller than this. Keeping the ceiling
/// explicit prevents an accidental path to an unbounded `read_to_end` before
/// the codec's own structural budgets take over.
pub const OLEAN_INSPECT_DEFAULT_MAX_BYTES: usize = 512 * 1024 * 1024;

/// Default aggregate source ceiling for the current bounded source runner.
pub const SOURCE_RUN_DEFAULT_MAX_BYTES: usize = 1024 * 1024;

/// Native stack provided to the kernel worker used by both source front doors.
const SOURCE_RUN_KERNEL_STACK_BYTES: usize = 2 * 1024 * 1024;
/// Stack (and so kernel depth budget) for every thread that admits `.olean`
/// declarations: `check-olean`'s single artifact, strict module set, and
/// frontier coordinator and workers, and the `.olean` import closures that
/// `check-source` and `lake build` admit before checking source. Stdlib proofs
/// nest deeper than a source run's 2 MiB allows:
/// `Init.Data.Char.Ordinal` stopped at depth 1,588 against 1,587 in the S9
/// frontier, while the per-declaration probe with a 64 MiB budget admits all
/// 91 of its declarations.
const OLEAN_CHECK_KERNEL_STACK_BYTES: usize = 64 * 1024 * 1024;

/// Most `.olean` closure modules `check-source` and `lake build` check at once when
/// no `--jobs` is given. The import is identical at every count, so the default
/// only trades wall time against a shared host: each worker holds one module's
/// council and a 64 MiB stack, and a closure's width, not the core count, bounds
/// the useful parallelism.
const DEFAULT_IMPORT_JOBS_CAP: std::num::NonZeroUsize = std::num::NonZeroUsize::new(8).unwrap();

/// The `--jobs` the source front doors use when none is given: the available
/// parallelism, at most [`DEFAULT_IMPORT_JOBS_CAP`].
fn default_import_jobs() -> std::num::NonZeroUsize {
    std::thread::available_parallelism().map_or(std::num::NonZeroUsize::MIN, |available| {
        available.min(DEFAULT_IMPORT_JOBS_CAP)
    })
}

/// A `--jobs` value: one positive thread count.
fn parse_jobs_count(value: &std::ffi::OsStr) -> Result<std::num::NonZeroUsize, UsageError> {
    value
        .to_str()
        .and_then(|text| text.parse::<std::num::NonZeroUsize>().ok())
        .ok_or_else(|| UsageError("--jobs takes a positive thread count".to_owned()))
}

/// Remove `--jobs N` / `--jobs=N` from a front door's arguments, which otherwise
/// keep their order. Options end at `--`.
fn take_jobs_option(
    arguments: Vec<OsString>,
) -> Result<(Vec<OsString>, Option<std::num::NonZeroUsize>), UsageError> {
    let mut jobs = None;
    let mut kept = Vec::with_capacity(arguments.len());
    let mut options = true;
    let mut arguments = arguments.into_iter();
    while let Some(argument) = arguments.next() {
        if options && argument == "--" {
            options = false;
            kept.push(argument);
            continue;
        }
        let value =
            if options && argument == "--jobs" {
                Some(arguments.next().ok_or_else(|| {
                    UsageError("--jobs requires a following thread count".to_owned())
                })?)
            } else if options {
                argument
                    .to_str()
                    .and_then(|value| value.strip_prefix("--jobs="))
                    .map(OsString::from)
            } else {
                None
            };
        let Some(value) = value else {
            kept.push(argument);
            continue;
        };
        if jobs.is_some() {
            return Err(UsageError("--jobs may be supplied at most once".to_owned()));
        }
        jobs = Some(parse_jobs_count(&value)?);
    }
    Ok((kept, jobs))
}

const OLEAN_INSPECT_SCHEMA: &str = "fln.olean-inspect/1";
const OLEAN_DIFF_SCHEMA: &str = "fln.olean-diff/1";
const OLEAN_REBUILD_SCHEMA: &str = "fln.olean-rebuild/1";
/// `olean verify-rebuild` over a module-system chain: the standalone shape's
/// totals plus a `rows` array of per-part results, and a `part` member on
/// every refusal. A standalone image keeps [`OLEAN_REBUILD_SCHEMA`] unchanged.
const OLEAN_REBUILD_CHAIN_SCHEMA: &str = "fln.olean-rebuild-chain/1";
const ILEAN_INSPECT_SCHEMA: &str = "fln.ilean-inspect/1";
const IR_INSPECT_SCHEMA: &str = "fln.ir-inspect/1";
/// How many names `fln ir inspect` lists in one group before it reports how
/// many it left out.
const IR_INSPECT_LISTED_NAMES: usize = 64;
const CHECK_OLEAN_SCHEMA: &str = "fln.check-olean/1";
const VERIFY_CAPSULE_SCHEMA: &str = "fln.verify-capsule/2";
const CAPSULE_DEFAULT_MAX_BYTES: usize = 64 * 1024 * 1024;
const FLBC_RUN_SCHEMA: &str = "fln.flbc-run/3";
const SOURCE_RUN_SCHEMA: &str = "fln.source-run/9";
const PRODUCT_SIDECAR_MAX_BYTES: usize = 64 * 1024;
const TOOLCHAIN_IMAGE_MAX_BYTES: usize = 512 * 1024 * 1024;
const OLEAN_DIFF_MAX_RENDERED_CHANGES: usize = 256;
const OLEAN_MAX_RENDERED_NAME_CHARS: usize = 256;
const OLEAN_DIFF_MAX_RENDERED_KINDS_PER_SIDE: usize = 16;
const CHECK_OLEAN_MAX_RENDERED_PRIVATE_LOOP_AUXILIARIES: usize = 32;
const CORE_OBSERVABLES_LOOP_RESIDUAL_PREFIXES: [&str; 2] = [
    "_private.Init.Prelude.0.Lean.Syntax.getHeadInfo?.loop.",
    "_private.Init.Prelude.0.Lean.Syntax.getTailPos?.loop.",
];
const CORE_OBSERVABLES_LOOP_UNSAFE_REC_RESIDUAL_PREFIXES: [&str; 2] = [
    "_private.Init.Prelude.0.Lean.Syntax.getHeadInfo?.loop._unsafe_rec",
    "_private.Init.Prelude.0.Lean.Syntax.getTailPos?.loop._unsafe_rec",
];
const LEAN_NAME_HASH_PROOF_RESIDUAL_PREFIX: &str = "_private.Init.Prelude.0.Lean.Name.hash._proof_";
const LEAN_NAME_BEQ_MATCH_RESIDUAL_PREFIX: &str = "_private.Init.Prelude.0.Lean.Name.beq.match_";
const LIST_TO_ARRAY_AUX_MATCH_RESIDUAL_PREFIX: &str =
    "_private.Init.Data.List.ToArrayImpl.0.List.toArrayAux.match_";
const CORE_OBSERVABLES_SYNTAX_MATCH_RESIDUAL_PREFIXES: [&str; 2] = [
    "_private.Init.Prelude.0.Lean.Syntax.getHeadInfo?.match_",
    "_private.Init.Prelude.0.Lean.Syntax.getTailPos?.match_",
];
const ARRAY_MAP_M_PROOF_RESIDUAL_PREFIX: &str =
    "_private.Init.Data.Array.BasicAux.0.Array.mapM'._proof_";
const ARRAY_MAP_M_GO_RESIDUAL: &str = "_private.Init.Data.Array.BasicAux.0.Array.mapM'.go";
const STRING_EXTRA_UNSAFE_REC_RESIDUALS: [&str; 2] = [
    "_private.Init.Data.String.Extra.0.String.findLeadingSpacesSize.consumeSpaces._unsafe_rec",
    "_private.Init.Data.String.Extra.0.String.findLeadingSpacesSize.findNextLine._unsafe_rec",
];
const MERGE_SORT_COMPANION_ONLY_UNSAFE_REC_RESIDUALS: [&str; 3] = [
    "_private.Init.Data.List.Sort.Impl.0.List.MergeSort.Internal.mergeSortTR.run._unsafe_rec",
    "_private.Init.Data.List.Sort.Impl.0.List.MergeSort.Internal.mergeTR.go._unsafe_rec",
    "_private.Init.Data.List.Sort.Impl.0.List.MergeSort.Internal.splitRevAt.go._unsafe_rec",
];

const USAGE: &str = concat!(
    "Usage:\n",
    "  fln check-olean [--json] [--olean-epoch TAG] [--policy standard|release|paranoid|compat-bench] [--receipts PATH | --verify-receipts PATH] [--continue [--provisional [--provisional-jobs N]] [--progress]] [--jobs N] [--max-bytes BYTES] [--max-steps N] PATH [ROOT...]\n",
    "  fln check-source [--json] [--max-bytes BYTES] [--jobs N] [--import-posture P] [--imported-macros PARTITION.tsv [--macro-max-bytes BYTES] [--imported-syntax MODULE]...] PATH...\n",
    "    Check definitions and theorems without executing code. An import with no\n",
    "    source file under the entry's directory is read as an .olean from\n",
    "    LEAN_PATH or the toolchain's lib/lean. Its whole closure is\n",
    "    admitted by K1 and the independent checker first (trust: recheck), or,\n",
    "    under the default --import-posture reuse-verified, rebuilt from an\n",
    "    earlier admission of the identical bytes by the same admission\n",
    "    authority (the kernel, checker and decoder this binary was built from)\n",
    "    and re-proved by logical root (records in FLN_IMPORT_REUSE_DIR, else\n",
    "    the user cache).\n",
    "    Every report names the posture; check-olean always rechecks.\n",
    "    User macro and parser registrations are loaded automatically when a pinned\n",
    "    census is installed at <prefix>/share/franken_lean/builtin_partition.tsv\n",
    "    (prefix honors LEAN_SYSROOT), or contracts/builtin_partition.tsv in a\n",
    "    checkout. Native toolchain syntax keeps its ordinary path.\n",
    "    --imported-macros explicitly runs imported macros on Golem while checking\n",
    "    one source entry. Its census must match the pinned partition. Companion\n",
    "    .ir files come from the selected .olean paths, with a cumulative 64 MiB\n",
    "    default limit (--macro-max-bytes). Macro bodies compile on first use;\n",
    "    unsupported dispatched macros produce a typed refusal.\n",
    "    --imported-syntax MODULE installs the selected checked module's complete\n",
    "    parser journal; repeat for multiple modules. Requires --imported-macros.\n",
    "    Macro attempts and VM steps are reported; source #eval commands do not run.\n",
    "    Implicit `import Init` is not loaded. --jobs N checks up to N closure\n",
    "    modules at once (default: available cores, at most 8); the result does\n",
    "    not depend on N, and --jobs 1 checks them one by one. `lake build`\n",
    "    takes the same --jobs for the imports it admits.\n",
    "  fln run [--json] [--max-bytes BYTES] [--jobs N] [--import-posture P] [--fln-max-steps N] [--fln-max-frames N] [--emit-flbc PATH] [--emit-sidecar PATH] [--emit-olean-snapshot PATH] PATH...\n",
    "    Explicit external imports use the same bounded loader and import posture\n",
    "    as check-source. Each source module runs in its own import context;\n",
    "    The same installed policy enables imported user macros and syntax.\n",
    "    FLN_MACRO_PARTITION overrides that policy. FLN_SYNTAX_MODULES selects\n",
    "    comma-separated checked parser modules and requires that partition.\n",
    "    fln.source-program/1 reports raw results per module. These programs\n",
    "    can publish the entry's final self-contained --emit-flbc and an\n",
    "    --emit-sidecar binding all sources and imported artifact parts.\n",
    "    Imported .olean snapshots remain unsupported; `prelude` starts\n",
    "    without an ambient seed.\n",
    "  fln flbc run [--json] [--max-bytes BYTES] [--sidecar PATH] [--fln-max-steps N] [--fln-max-frames N] PATH\n",
    "    Execution limits count VM instructions and simultaneous frames per\n",
    "    evaluation (per artifact for flbc run), including imported source code.\n",
    "    Defaults: no instruction ceiling, 4,000,000 frames. Zero permits no\n",
    "    instructions/frames. Exhaustion exits 3; elaboration limits are separate.\n",
    "  fln olean inspect [--json] [--constants] [--max-bytes BYTES] PATH\n",
    "  fln olean diff [--json] [--max-bytes BYTES] LEFT RIGHT\n",
    "  fln diff [--json] [--max-bytes BYTES] LEFT RIGHT\n",
    "  fln diff --source [--json] [--max-bytes BYTES] LEFT.lean RIGHT.lean\n",
    "  fln diff --merge [--json] [--max-bytes BYTES] BASE.lean LEFT.lean RIGHT.lean\n",
    "  fln search [--text | --pattern] [--limit N] [--max-bytes BYTES] [--json] QUERY FILE...\n",
    "  fln goals [--json | --tui [--no-color | --assistive] [--cols N] [--rows N] | --robot-ndjson] [--max-bytes BYTES] [--offset OFFSET | --line LINE [--col COL]] PATH[:LINE[:COL]]\n",
    "  fln docs [--out DIR] [--format html|pdf|both] [--title TITLE] [--incremental] [--no-graphs] [--no-source] [--max-bytes BYTES] [--json] FILE...\n",
    "  fln olean verify-rebuild [--json] [--max-bytes BYTES] PATH\n",
    "  fln ilean inspect [--json] [--max-bytes BYTES] PATH\n",
    "  fln ir inspect [--json] [--declarations] [--max-bytes BYTES] PATH\n",
    "  fln ir run (--entry NAME | --entry-key KEY) --partition PATH [--nat N | --string TEXT | --float64-bits HEX16 | --float32-bits HEX8 | --erased] [--user NAME | --user-key KEY] [--initialize-globals | --initialize-modules] [--capture-output BYTES] [--stdin-text TEXT | --stdin-file PATH] [--json] [--max-bytes BYTES] [--fln-max-steps N] [--fln-max-frames N] IR_PATH...\n",
    "    Or replace IR_PATH... with --module NAME --search-path DIR (repeatable).\n",
    "  fln audit --tcb [--json] [--max-bytes BYTES] [--olean-epoch TAG] PATH\n",
    "  fln audit --receipt [--json] [--max-bytes BYTES] PATH\n",
    "  fln audit --transparency-log [--json] DIR\n",
    "  fln audit --audit-bundle [--json] [--max-bytes BYTES] PATH\n",
    "  fln why-trusts [--json] [--max-bytes BYTES] [--max-nodes N] [--olean-epoch TAG] NAME PATH [ROOT...]\n",
    "  fln identity [--json]\n",
    "  fln serve-lsp\n",
    "  fln doctor [--json]\n",
    "  fln serve-mcp [--cache-dir DIR] [--max-bytes BYTES] [--allow-write-tools]\n",
    "  fln replay [--json] [--max-bytes BYTES] [--blame NODE_ID] [--impact NODE_ID] [--trust-cone DECL] PATH\n",
    "  fln cache [stats | inspect | put | verify | clear] [--dir DIR] [--json]\n",
    "  fln build explain\n",
    "  fln seal-capsule [--json] [--max-bytes BYTES] --output PATH MODULE_DIR\n",
    "  fln verify-capsule [--json] [--require-semantic] [--max-bytes BYTES] PATH\n",
    "  fln --help\n",
    "  fln --version\n",
    "\n",
    "`diff` compares two pinned-format .oleans (alias for `olean diff`), or with `--source` / `--merge` runs Palimpsest multi-level semantic diff / 3-way conflict-aware semantic merge over kernel-checked Lean source files.\n",
    "`search` indexes declarations from Lean `.lean` files and/or `.olean` artifacts into Bloodhound for lexical or Loogle-style `--pattern` type-shape search.\n",
    "`goals` inspects provisional proof goals using one-based lines and Unicode scalar columns or a zero-based byte offset.\n",
    "JSON goals are null outside a tactic observation and [] when no obligations remain. Neither certifies a proof.\n",
    "`docs` elaborates and kernel-checks Lean source files and publishes receipt-bound Folio HTML/PDF documentation.\n",
    "`doctor` probes the local toolchain environment (pinned Reference toolchain,\n",
    "pin agreement, census shards, optional D2 tools, a live kernel admission) and\n",
    "lists registered commands separately from missing features. The SQL view\n",
    "(`doctor --sql`) is unavailable and exits 5.\n",
    "`serve-mcp` runs Envoy over stdin/stdout pipes. Network listening (--listen)\n",
    "and writing files through MCP are unavailable.\n",
    "`replay` verifies SHA-256 Palimpsest replay bundles (FLNRPLY1) / trace streams (FLNTRCE1)\n",
    "and rebuilds the Welding-Law CausalProofGraph for blame/impact/trust queries.\n",
    "`cache` manages the FL-INV-05 crash-safe DiskCasStore (stats, inspect, put, verify, clear).\n",
    "`build explain` compares the last successful `lake build` snapshot with the\n",
    "tree: changed inputs with old and new hashes, and the Reference (file-cone)\n",
    "rebuild decision. The native decision is unavailable (no Ledger records). It\n",
    "exits 5 when no snapshot exists or an input cannot be read.\n",
    "`seal-capsule` checks a closed directory of named .olean modules, including\n",
    "required .olean.server/.olean.private companions, through the kernel and\n",
    "independent checker before atomically writing a self-contained .flnpack.\n",
    "`verify-capsule` rechecks those declarations from the embedded artifacts\n",
    "without external imports or caches. Legacy capsules receive transport\n",
    "integrity verification only; --require-semantic refuses that weaker result.\n",
    "Certificate decoding remains separate from declaration verification.\n",
    "\n",
    "Exit codes: 0 success; 1 rejected or failed; 2 usage error; 3 inconclusive or\n",
    "resource limit; 4 internal fault; 5 capability not implemented.\n",
    "\n",
    "`olean inspect` audits and decodes one pinned-format .olean. It does not\n",
    "resolve imports, kernel-check declarations, or re-emit an artifact.\n",
    "With --constants (text mode), it also prints the declaration-order\n",
    "constant inventory with bounded term sketches — the order `check-olean`\n",
    "batch indices refer to.\n",
    "`olean diff` audits and decodes two pinned-format .oleans, then reports\n",
    "bounded structural changes in module metadata and declarations. It does\n",
    "not resolve imports, kernel-check either side, or convert olean-next.\n",
    "`olean verify-rebuild` re-derives one pinned-format .olean from parsed\n",
    "semantics and requires byte identity with no codec findings. Each part's\n",
    "header must carry the pinned flags, lean_version and githash. If PATH is a\n",
    "module-system part (X.olean with X.olean.server or X.olean.private beside\n",
    "it, or either companion itself), every present part of that chain is\n",
    "rebuilt in load order against the parts loaded before it and reported per\n",
    "part; a part whose predecessor is absent is refused, and --max-bytes bounds\n",
    "the parts together. It is not fresh emission, does not kernel-check\n",
    "declarations, and does not establish that the parts came from one build.\n",
    "`ilean inspect` budget-decodes one pinned-format .ilean and canonical-\n",
    "reencodes it, reporting byte identity and bounded aggregate counts. It\n",
    "does not resolve modules, read source, or establish LSP compatibility.\n",
    "`ir inspect` budget-decodes the compiled declarations stored in one\n",
    "pinned-format .ir file, or in an .olean that carries its own, and reports\n",
    "how many there are, which are extern, and which names they call;\n",
    "--declarations lists them. With --json, declarationKeys gives the matching\n",
    "--entry-key and --user-key spellings, with null for names outside the\n",
    "runner's limits. Inspection executes nothing and does not establish\n",
    "that FrankenLean can run any of them.\n",
    "`ir run` executes a bounded closure decoded from supplied IR files on Golem.\n",
    "--module resolves transitive imports through public .olean tables and reads\n",
    "each .ir companion from the same first matching --search-path directory.\n",
    "--max-bytes bounds the complete artifact closure. Missing IR companions are\n",
    "reported; any selected function without code remains unsupported. The\n",
    "partition must match the pinned census digest; toolchain APIs\n",
    "are refused, native externs retain native precedence, and --user explicitly\n",
    "names declarations outside the census.\n",
    "Use --entry-key and --user-key for generated names with numeric components,\n",
    "using structural census keys such as a/s\"_private\"/s\"User.Main\"/n0/s\"initFn\".\n",
    "Linked interpreted functions carry producer: reference. This does not grant\n",
    "kernel admission authority.\n",
    "--initialize-globals explicitly runs the selected named globals and their\n",
    "initializer dependency closure before the entry, with one shared execution\n",
    "budget. Unselected named initializers and their effects are not run. Named\n",
    "globals refuse if any supplied module contains standalone actions;\n",
    "--initialize-modules instead runs every named and standalone initializer\n",
    "in supplied file order, or dependency-first import order with --module.\n",
    "All IR companions must be present; forward global reads are refused.\n",
    "IO.initializing and other runtime-global services remain unsupported. A failed\n",
    "initializer exits 3 with its name and an io-error or malformed-result kind;\n",
    "its returned object never becomes a successful entry value.\n",
    "--capture-output explicitly permits bounded native stdout and diagnostic\n",
    "capture. The report retains exact accepted bytes on success or exhaustion;\n",
    "--stdin-text supplies UTF-8 input and --stdin-file supplies raw bytes.\n",
    "stdin.read and stdin.getLine share the input and stop at its end.\n",
    "Raw returned objects\n",
    "have value:null and a physical valueKind; no IO-result semantics are guessed.\n",
    "`check-olean` checks every declaration in one import-free pinned-format\n",
    ".olean, or directories containing one closed import set, through K1 and the\n",
    "independent checker, atomically. It reconstructs non-safe mutual definition\n",
    "blocks, the fixed quotient initializer, and bounded safe nonrecursive Type\n",
    "inductives, and derives dependency order. It does not reconstruct other\n",
    "inductive/quotient/mutual shapes, interpret extensions, run\n",
    "K2, or satisfy G1. Module-system inputs load complete .olean.server and\n",
    ".olean.private companion chains and refuse an incomplete chain.\n",
    "--policy selects plan §8.3c council sampling: release (default; fln-checker\n",
    "on 100% of declarations, G1-eligible), standard (K1 on every declaration;\n",
    "fln-checker on a deterministic content-seeded 1/16 sample plus all high-risk\n",
    "forms and declarations exceeding K1's step floor), paranoid (requires K2 or\n",
    "an external witness; returns inconclusive exit 3 when unavailable), and\n",
    "compat-bench (sampled observation only; never attestable, authority=false).\n",
    "With --receipts, a successful closed-module-set run over the supplied roots\n",
    "also writes one hash-chained JSONL receipt set recording per-module\n",
    "verdict accounting and the independent-checker agreement grounds. Rows\n",
    "carry no clock values, so an identical set and byte content reproduce the\n",
    "file byte-for-byte. Receipts attest THIS run; they are not proof\n",
    "certificates and do not widen what the check itself establishes.\n",
    "--verify-receipts PATH rechecks the expected directory roots under the\n",
    "pinned release policy and compares every byte of the selected receipt,\n",
    "including the executable and budgets. It also accounts for each fresh\n",
    "decision and identical prior admission. Supply the expected roots\n",
    "independently. Verification covers only those roots and writes nothing.\n",
    "With --continue, verification requires a complete per-import-closure\n",
    "frontier receipt. Without it, verification requires one merged environment.\n",
    "--jobs N schedules the strict check over N workers and merges the resulting\n",
    "declarations into one environment in serial order. --max-steps sets the\n",
    "kernel step budget for single artifacts, closed sets and frontier checks.\n",
    "With --continue (directory roots only), modules are checked individually in\n",
    "the same order and each gets a verdict row: accepted, failed, inconclusive,\n",
    "internal-fault, or blocked by a named import that has no accepted verdict.\n",
    "Exit 0 requires every module to be accepted. When all are unconditionally\n",
    "accepted, --receipts records each module in its own import closure.\n",
    "--progress also streams\n",
    "JSON lines to stderr: \"started\" as a module goes to the council, and\n",
    "\"decided\" with its row once every earlier row exists. --jobs N checks up to\n",
    "N modules at once, each against its own import closure, holding back new\n",
    "concurrent dispatches when current RSS plus the closure's decoded byte\n",
    "estimate exceeds the host or address-space limit (FLN_FRONTIER_MAX_MEMORY_BYTES\n",
    "or ulimit -v). A host-memory refusal during concurrent checking is retried\n",
    "once with no other module check in flight, under the same limits; its row\n",
    "records both attempts, so only a module refused alone settles as\n",
    "memory-inconclusive. Every row records its closure estimate, error, and\n",
    "peak bytes across K1's environment delta, the checker, decoded .olean\n",
    "images, and admitted entries, and the summary prints the top 20 rows by peak.\n",
    "The initial decoder also retries concurrent memory refusals once, after\n",
    "joining its workers, and finishes unstarted decodes serially. Its rows\n",
    "record separate decodeAttempts; a decoded artifact still needs council\n",
    "acceptance. Successfully decoded siblings remain in memory.\n",
    "Other resource stops are not retried. --progress reports \"retrying\"\n",
    "before that isolated attempt. In both strict and frontier modes,\n",
    "further ROOT directories join the module set, so a library checks together\n",
    "with the libraries it imports (a toolchain's lib/lean, a package's build);\n",
    "a module found under two roots is refused, and --max-bytes bounds the set.\n",
    "`audit --tcb` inventories the trust surface of one import-free .olean or a\n",
    "closed directory set: every axiom declaration, plus unsafe and partial\n",
    "definitions. It decodes only; it does not kernel-check or interpret\n",
    "extensions, and it does not yet track plugins or façade classes.\n",
    "`why-trusts NAME` reports the bounded trust closure of one decoded\n",
    "constant: every axiom reachable by following constant references through\n",
    "declaration types, bodies, and inductive constructors across the closed\n",
    "set. Supply the package, toolchain and dependency directories as separate\n",
    "roots. Recursor reduction rules, instance selection, and rewrite provenance\n",
    "are not traversed; this is not the Palimpsest causal graph.\n",
    "`identity` prints the baked build facts: package version, product root,\n",
    "modes, and the SUITE.lock reference/corpus/toolchain pins this binary was\n",
    "compiled against. It is compile-time derived, never probed at runtime.\n",
    "\n",
    "`run` executes supported Nat/String/Bool definitions and ordered bounded #eval commands, including parenthesized checked Nat.add/sub/mul/div/mod/gcd/pred/pow/log2/shiftLeft/shiftRight/land/lor/xor/beq/ble and String.append/length/utf8ByteSize/decEq calls. The exact scalar rows also accept pin-precedence ==, |||, ^^^, &&&, +, -, ++, *, /, %, <<<, >>>, and ^ infix syntax; == is bounded Nat/String equality, not general BEq or typeclass notation,\n",
    "from an import-free caller-ordered path batch, one entry path with a bounded\n",
    "local import closure, or an explicitly supplied closed import set. One entry\n",
    "uses the same ancestor-root discovery as the native lean personality. In an\n",
    "explicit set the last path is the entry, and `import A.B` binds only a supplied\n",
    "path ending in A/B.lean. Dependency order is derived, then\n",
    "every command crosses the native parser, elaborator, K1, independent checker,\n",
    "compiler, and Golem. The final command must produce a closed Nat, String, or Bool result to report. The\n",
    "batch is atomic, and --max-bytes bounds all source inputs together. With\n",
    "--emit-flbc, the final command's exact executed artifact is published\n",
    "only after the whole batch succeeds; any existing PATH is refused, never\n",
    "replaced. --emit-sidecar requires\n",
    "--emit-flbc and publishes a standard-profile closure manifest before the\n",
    "product, so any interrupted pair fails closed by root mismatch.\n",
    "With --emit-olean-snapshot (mutually exclusive with FLBC outputs), the exact\n",
    "final checked environment is written as one import-free, non-module .olean\n",
    "snapshot and published no-clobber after success. The snapshot is for the\n",
    "bounded `check-olean` door; it is not `lean -o`, a module artifact, or a\n",
    "Reference cross-load claim. The source runner is not general Lean, LEAN_PATH\n",
    "or package discovery, implicit Prelude processing, a\n",
    "project build, a certified build product, or\n",
    "evidence that `check-olean` is complete.\n",
    "\n",
    "`flbc run` validates and executes one canonical FLBC artifact through Golem.\n",
    "With --sidecar it first binds the exact artifact, current toolchain image,\n",
    "mode, epoch, target, profile, and static closure inputs. The v1 sidecar is\n",
    "standard-profile provenance, not certified source reproducibility. It does\n",
    "not admit declarations or prove how the artifact was compiled.\n",
    "\n",
    "`serve-lsp` starts a Language Server Protocol session over stdin/stdout.\n",
    "The server handles the LSP lifecycle (initialize/shutdown/exit), document\n",
    "sync (didOpen/didChange/didSave/didClose), local and .olean import worlds,\n",
    "hover/completion/definition/documentSymbol, $/lean/plainGoal, and bounded\n",
    "$/lean/rpc session procedures via fln-server. This is a synchronous,\n",
    "single-client stdio server; it is not yet the multi-client Lantern daemon\n",
    "with a cross-process shared import heap from the plan.\n",
);

const LEAN_USAGE: &str = concat!(
    "Usage:\n",
    "  lean [-o OUTPUT.olean] [-i OUTPUT.ilean] [--max-bytes BYTES] [--fln-max-steps N] [--fln-max-frames N] PATH\n",
    "  lean --stdin [--max-bytes BYTES] [--fln-max-steps N] [--fln-max-frames N]\n",
    "  lean --src-deps [--max-bytes BYTES] PATH\n",
    "  lean --deps [--max-bytes BYTES] (PATH | --stdin)\n",
    "  lean --deps-json [--max-bytes BYTES] [PATH ... | --stdin]\n",
    "  lean [--max-bytes BYTES] [--fln-max-steps N] [--fln-max-frames N] --run PATH [ARG...]\n",
    "  lean --help\n",
    "  lean -v | --version\n",
    "  lean -V | --short-version\n",
    "  lean -g | --githash\n",
    "  lean --features\n",
    "  lean --print-prefix\n",
    "  lean --print-libdir\n",
    "  lean --server\n",
    "\n",
    "This is FrankenLean's bounded native `lean` personality. It accepts exactly\n",
    "one source path and executes the currently supported Nat/String/Bool source\n",
    "slice through the same parser, elaborator, K1, independent checker,\n",
    "compiler, canonical FLBC, and Golem path as `fln run`. Successful\n",
    "scalar and first-order function definitions are silent; unlike `fln run`,\n",
    "the final definition need not produce a closed scalar.\n",
    "With -o/--olean, the same checked execution emits a module .olean, its\n",
    "required server/private companions, and native .ir for the supported ABI.\n",
    "Commands execute once; the complete artifact family is prepared before\n",
    "publication. Unsupported executable signatures fail without replacing\n",
    "existing outputs. With -i/--ilean, supported named declarations also produce\n",
    "checked editor references at the requested path. Metadata-only output does\n",
    "not require native IR. Paired -o/-i outputs share one rollback transaction.\n",
    "The metadata pass checks the captured source and imports without executing\n",
    "commands; mixed command files and unsupported reference forms are refused.\n",
    "Imported-macro output and --stdin output are unavailable.\n",
    "Import-free #check commands may appear anywhere among supported definitions\n",
    "and #eval commands. Each is inferred and admitted through\n",
    "K1 plus the independent checker in a discarded scratch successor, then\n",
    "printed as `term : type` without compilation, VM execution, or publication.\n",
    "A query sees its admitted import world and every preceding command successor.\n",
    "Completed command output and warnings survive a later elaboration or execution\n",
    "failure. Whole-program syntax preflight still precedes execution. A local-import entry gets the\n",
    "same ordered command stream after its transitive dependency closure completes.\n",
    "An empty source file or empty --stdin stream succeeds silently after imports.\n",
    "Dependency definitions, #eval, and scratch-only #check run silently.\n",
    "Every dependency query is checked against that module's transitive imports.\n",
    "An import-only entry succeeds silently after its checked dependency closure.\n",
    "The bounded renderer does not pretty-print dependent or other unsupported types.\n",
    "Each source module imports Init unless that module declares prelude.\n",
    "For `import A.B`, the complete local A/B.lean closure is resolved from\n",
    "the entry's directory under aggregate input limits. Compiled imports\n",
    "resolve from LEAN_PATH and the installed library. Missing imports and\n",
    "source symlinks are refused. A missing Init never substitutes a source seed.\n",
    "--stdin reads one bounded source module with the same import semantics,\n",
    "rooted at the current directory. The stream is the virtual _stdin module;\n",
    "its input bytes never come from or replace a file on disk.\n",
    "-j N / --threads=N sets parallel import-admission workers. Admission is\n",
    "serial by default to limit peak memory; zero also\n",
    "selects serial admission. Counts are unsigned 32-bit decimals. Work that\n",
    "is not admission (re-proving a reused admission record, reading each\n",
    "module's extension data) uses up to the available parallelism (at most 8\n",
    "threads), or N when that is larger.\n",
    "--fln-max-steps and --fln-max-frames set nonnegative per-evaluation VM\n",
    "ceilings, including imported source code. Defaults are no instruction\n",
    "ceiling and 4,000,000 frames; zero permits no instructions/frames. These\n",
    "FrankenLean extensions stop with exit 3 and do not change elaboration fuel.\n",
    "--src-deps prints validated direct local source imports in source order\n",
    "without elaborating or executing the file.\n",
    "--deps prints direct .olean paths in header order, including both implicit\n",
    "Init imports unless prelude is present. Paths are build inputs and may\n",
    "name files that have not yet been compiled.\n",
    "--run (or -r) checks the source and runs main once in its admitted import\n",
    "world, including implicit Init for files without prelude. Main accepts\n",
    "IO Unit, IO PUnit, IO UInt32, or one List String argument followed by one\n",
    "of those results. Unit and PUnit return status zero; UInt32 supplies the\n",
    "process status. Options stop at --run: PATH is next, and all remaining\n",
    "tokens are script arguments. --max-bytes separately bounds their UTF-8\n",
    "bytes plus one byte per argument. Main text stdout follows frontend\n",
    "messages in a bounded 16 MiB output; accepted output survives exceptions.\n",
    "-q and --quiet are accepted on source operations; this bounded personality\n",
    "currently has no verbose success messages for them to suppress. --githash\n",
    "prints the exact pinned Reference commit, and --features reports [] because\n",
    "this binary has no LLVM backend. --print-prefix and --print-libdir derive\n",
    "installation paths from LEAN_SYSROOT or the <prefix>/bin/lean layout.\n",
    "Development binaries outside that layout need an explicit sysroot for\n",
    "these two queries.\n",
    "--server starts the LSP server over stdin/stdout, matching the Reference's\n",
    "`lean --server` entry point used by editor extensions. The server handles\n",
    "the LSP lifecycle, incremental document sync, local and .olean import\n",
    "worlds, diagnostics, navigation, plain goals, and bounded $/lean/rpc\n",
    "procedures. This is the same synchronous single-client server as\n",
    "`fln serve-lsp`.\n",
    "An import that is not a local source is loaded as a compiled module from\n",
    "LEAN_PATH, then the installation's lib/lean. With neither available,\n",
    "development builds use the pin under ELAN_HOME or ~/.elan. The import\n",
    "closure is checked by the kernel before the file runs, or reused from a\n",
    "verified record of an earlier check; the first check of a large closure\n",
    "takes minutes. The file's own output is printed and nothing else.\n",
    "This does not implement the Reference CLI's option set, package\n",
    "discovery, implicit Prelude processing, general Lean elaboration, or\n",
    "diagnostic parity. Discovery assumes a trusted filesystem namespace that\n",
    "does not change during the invocation; directory-handle race sealing is not\n",
    "yet implemented.\n",
);

/// Complete process result produced by the `fln` multiplexer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MultiplexerOutput {
    pub stdout: String,
    pub stderr: String,
    pub exit_code: u8,
}

impl MultiplexerOutput {
    fn success(stdout: String) -> Self {
        Self {
            stdout,
            stderr: String::new(),
            exit_code: 0,
        }
    }

    fn failure(stderr: String, exit_code: u8) -> Self {
        Self {
            stdout: String::new(),
            stderr,
            exit_code,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ReceiptRequest {
    Write(PathBuf),
    Verify(PathBuf),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum MultiplexerCommand {
    SourceCheck {
        paths: Vec<PathBuf>,
        max_bytes: usize,
        json: bool,
        /// `.olean` closure modules checked at once; `None` takes
        /// [`default_import_jobs`].
        jobs: Option<std::num::NonZeroUsize>,
        /// How the imported `.olean` closure is obtained (bead `fln-uyuz`).
        import_posture: fln::source_check::modules::reuse::ImportPosture,
        imported_macros: Option<source_check::ImportedMacroConfig>,
    },
    Help,
    Version,
    CheckOlean {
        /// The input path, then any further module-set roots. Never empty.
        roots: Vec<PathBuf>,
        max_bytes: usize,
        max_steps: Option<u64>,
        json: bool,
        policy: fln::VerificationPolicy,
        receipts: Option<ReceiptRequest>,
        continue_on_failure: bool,
        provisional: Option<std::num::NonZeroUsize>,
        progress: bool,
        jobs: std::num::NonZeroUsize,
        olean_epoch: Option<String>,
    },
    SourceRun {
        paths: Vec<PathBuf>,
        max_bytes: usize,
        json: bool,
        vm_limits: fln::VmExecutionLimits,
        jobs: Option<std::num::NonZeroUsize>,
        import_posture: fln::source_check::modules::reuse::ImportPosture,
        emit_flbc: Option<PathBuf>,
        emit_sidecar: Option<PathBuf>,
        emit_olean_snapshot: Option<PathBuf>,
    },
    FlbcRun {
        path: PathBuf,
        max_bytes: usize,
        json: bool,
        sidecar: Option<PathBuf>,
        vm_limits: fln::VmExecutionLimits,
    },
    OleanInspect {
        path: PathBuf,
        max_bytes: usize,
        json: bool,
        constants: bool,
    },
    OleanDiff {
        left: PathBuf,
        right: PathBuf,
        max_bytes: usize,
        json: bool,
    },
    OleanVerifyRebuild {
        path: PathBuf,
        max_bytes: usize,
        json: bool,
    },
    IleanInspect {
        path: PathBuf,
        max_bytes: usize,
        json: bool,
    },
    IrInspect {
        path: PathBuf,
        max_bytes: usize,
        json: bool,
        declarations: bool,
    },
    IrRun(imported_ir::Arguments),
    Identity {
        json: bool,
    },
    AuditTcb {
        path: PathBuf,
        max_bytes: usize,
        json: bool,
        olean_epoch: Option<String>,
    },
    AuditReceipt {
        path: PathBuf,
        max_bytes: usize,
        json: bool,
    },
    AuditTransparencyLog {
        path: PathBuf,
        json: bool,
    },
    AuditTransparencyBundle {
        path: PathBuf,
        max_bytes: usize,
        json: bool,
    },
    WhyTrusts {
        name: String,
        path: PathBuf,
        roots: Vec<PathBuf>,
        max_bytes: usize,
        max_nodes: usize,
        json: bool,
        olean_epoch: Option<String>,
    },
    ServeLsp,
    ServeMcp(mcp_server::McpServerConfig),
    Replay(replay_cli::ReplayCommand),
    Cache(cache_cli::CacheSubcommand),
    Docs(docs_cli::DocsCommand),
    SemanticDiff(semantic_diff_cli::SemanticDiffCommand),
    Search(search_cli::SearchCommand),
    Goals {
        path: PathBuf,
        line: Option<usize>,
        col: Option<usize>,
        offset: Option<usize>,
        max_bytes: usize,
        output_mode: source_check::GoalsOutputMode,
    },
    CapabilityNotice {
        command: String,
        json: bool,
    },
    VerifyCapsule {
        path: PathBuf,
        max_bytes: usize,
        json: bool,
        require_semantic: bool,
    },
    SealCapsule {
        directory: PathBuf,
        output: PathBuf,
        max_bytes: usize,
        json: bool,
    },
    BuildExplain {
        target: Option<String>,
        dir: Option<PathBuf>,
        faithful_invalidation: bool,
        json: bool,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum LeanCommand {
    Help,
    Version,
    ShortVersion,
    GitHash,
    Features,
    PrintPrefix,
    PrintLibdir,
    Server,
    Stdin {
        max_bytes: usize,
        import_jobs: std::num::NonZeroUsize,
        vm_limits: fln::VmExecutionLimits,
    },
    SourceDependencies {
        path: PathBuf,
        max_bytes: usize,
    },
    ObjectDependencies {
        path: Option<PathBuf>,
        max_bytes: usize,
    },
    ImportHeaders {
        paths: Vec<PathBuf>,
        stdin: bool,
        max_bytes: usize,
    },
    Source {
        path: PathBuf,
        max_bytes: usize,
        import_jobs: std::num::NonZeroUsize,
        vm_limits: fln::VmExecutionLimits,
    },
    Compile {
        path: PathBuf,
        olean: Option<PathBuf>,
        ilean: Option<PathBuf>,
        max_bytes: usize,
        import_jobs: std::num::NonZeroUsize,
        vm_limits: fln::VmExecutionLimits,
    },
    Run {
        path: PathBuf,
        arguments: Result<Vec<String>, source_main::ArgumentsError>,
        max_bytes: usize,
        import_jobs: std::num::NonZeroUsize,
        vm_limits: fln::VmExecutionLimits,
    },
}

#[derive(Debug)]
enum BoundedReadFailure {
    Input {
        subject: &'static str,
        detail: String,
    },
    TooLarge {
        subject: &'static str,
        observed: usize,
        limit: usize,
    },
    Allocation {
        subject: &'static str,
        requested: usize,
    },
    Resource {
        detail: String,
    },
}

impl BoundedReadFailure {
    const fn class(&self) -> &'static str {
        match self {
            Self::Input { .. } => "input",
            Self::TooLarge { .. } | Self::Allocation { .. } | Self::Resource { .. } => "resource",
        }
    }

    const fn exit_code(&self) -> u8 {
        match self {
            Self::Input { .. } => 1,
            Self::TooLarge { .. } | Self::Allocation { .. } | Self::Resource { .. } => 3,
        }
    }
}

impl fmt::Display for BoundedReadFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Input { subject, detail } => write!(f, "could not read {subject}: {detail}"),
            Self::TooLarge {
                subject,
                observed,
                limit,
            } => write!(
                f,
                "{subject} exceeded the {limit}-byte input limit after reading {observed} bytes"
            ),
            Self::Allocation { subject, requested } => write!(
                f,
                "could not reserve memory for {requested} bytes of bounded {subject} input"
            ),
            Self::Resource { detail } => f.write_str(detail),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct UsageError(String);

impl fmt::Display for UsageError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

#[derive(Debug)]
enum OleanInspectFailure {
    Read(BoundedReadFailure),
    Decode(fln::OleanDecodeError),
}

impl OleanInspectFailure {
    const fn class(&self) -> &'static str {
        match self {
            Self::Read(error) => error.class(),
            Self::Decode(error) => error.disposition().0,
        }
    }
}

impl fmt::Display for OleanInspectFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Read(error) => write!(f, "{error}"),
            Self::Decode(error) => write!(f, "{error}"),
        }
    }
}

#[derive(Debug)]
enum OleanDiffFailure {
    Read(BoundedReadFailure),
    Decode {
        side: &'static str,
        error: fln::OleanDecodeError,
    },
    Allocation {
        resource: &'static str,
        requested: usize,
    },
}

impl OleanDiffFailure {
    const fn class(&self) -> &'static str {
        match self {
            Self::Read(error) => error.class(),
            Self::Decode { error, .. } => error.disposition().0,
            Self::Allocation { .. } => "resource",
        }
    }
}

impl fmt::Display for OleanDiffFailure {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Read(error) => error.fmt(formatter),
            Self::Decode { side, error } => write!(formatter, "{side} artifact: {error}"),
            Self::Allocation {
                resource,
                requested,
            } => write!(
                formatter,
                "could not reserve {requested} entries for {resource}"
            ),
        }
    }
}

fn parse_byte_limit(value: &OsString) -> Result<usize, UsageError> {
    let Some(value) = value.to_str() else {
        return Err(UsageError(
            "--max-bytes requires an ASCII integer".to_owned(),
        ));
    };
    let parsed = value.parse::<u64>().map_err(|_| {
        UsageError(format!(
            "invalid --max-bytes value {value:?}; expected a non-negative integer"
        ))
    })?;
    usize::try_from(parsed).map_err(|_| {
        UsageError(format!(
            "--max-bytes value {parsed} does not fit this platform"
        ))
    })
}

fn parse_path_options(
    arguments: Vec<OsString>,
    command: &'static str,
    default_max_bytes: usize,
) -> Result<Option<(Vec<PathBuf>, usize, bool)>, UsageError> {
    let mut paths = Vec::new();
    let mut max_bytes = default_max_bytes;
    let mut json = false;
    let mut options = true;
    let mut arguments = arguments.into_iter();

    while let Some(argument) = arguments.next() {
        if options && argument == "--" {
            options = false;
            continue;
        }
        if options && (argument == "--help" || argument == "-h") {
            return Ok(None);
        }
        if options && argument == "--json" {
            json = true;
            continue;
        }
        if options && argument == "--max-bytes" {
            let value = arguments
                .next()
                .ok_or_else(|| UsageError("--max-bytes requires a following integer".to_owned()))?;
            max_bytes = parse_byte_limit(&value)?;
            continue;
        }
        if options
            && let Some(value) = argument
                .to_str()
                .and_then(|value| value.strip_prefix("--max-bytes="))
        {
            max_bytes = parse_byte_limit(&OsString::from(value))?;
            continue;
        }
        if options && argument.to_string_lossy().starts_with('-') {
            return Err(UsageError(format!(
                "unknown {command} option {:?}",
                argument.to_string_lossy()
            )));
        }
        paths.push(PathBuf::from(argument));
    }

    if paths.is_empty() {
        return Err(UsageError(format!("{command} requires PATH")));
    }
    Ok(Some((paths, max_bytes, json)))
}

/// Explicit execution ceilings belong to Golem, not to elaboration heartbeats.
/// The `--fln-` prefix keeps these extensions distinct from the pinned Lean CLI.
struct VmLimitOptions {
    limits: fln::VmExecutionLimits,
    steps_seen: bool,
    frames_seen: bool,
}

impl Default for VmLimitOptions {
    fn default() -> Self {
        Self {
            limits: fln::VmExecutionLimits::user_program(),
            steps_seen: false,
            frames_seen: false,
        }
    }
}

impl VmLimitOptions {
    fn supplied(&self) -> bool {
        self.steps_seen || self.frames_seen
    }

    /// Consume one recognized option and its value. Call only before `--` and
    /// only for an option token, never for another option's path argument.
    fn take(
        &mut self,
        argument: &OsString,
        arguments: &mut impl Iterator<Item = OsString>,
    ) -> Result<bool, UsageError> {
        let Some(text) = argument.to_str() else {
            return Ok(false);
        };
        let (name, attached) = text
            .split_once('=')
            .map_or((text, None), |(name, value)| (name, Some(value)));
        let (seen, destination) = match name {
            "--fln-max-steps" => (&mut self.steps_seen, &mut self.limits.max_steps),
            "--fln-max-frames" => (&mut self.frames_seen, &mut self.limits.max_stack_depth),
            _ => return Ok(false),
        };
        if *seen {
            return Err(UsageError(format!("{name} may be supplied at most once")));
        }
        let value = match attached {
            Some(value) => OsString::from(value),
            None => arguments.next().ok_or_else(|| {
                UsageError(format!("{name} requires a following nonnegative integer"))
            })?,
        };
        let parsed = value
            .to_str()
            .filter(|value| !value.is_empty() && value.bytes().all(|byte| byte.is_ascii_digit()))
            .and_then(|value| value.parse::<u64>().ok())
            .ok_or_else(|| {
                UsageError(format!(
                    "{name} requires an ASCII nonnegative integer no greater than {}",
                    u64::MAX
                ))
            })?;
        *destination = parsed;
        *seen = true;
        Ok(true)
    }
}

fn parse_source_run(arguments: Vec<OsString>) -> Result<MultiplexerCommand, UsageError> {
    let mut jobs = None;
    let mut import_posture = None;
    let mut filtered = Vec::new();
    let mut emit_flbc = None;
    let mut emit_sidecar = None;
    let mut emit_olean_snapshot = None;
    let mut vm_options = VmLimitOptions::default();
    let mut options = true;
    let mut arguments = arguments.into_iter();
    while let Some(argument) = arguments.next() {
        if options && argument == "--" {
            options = false;
            filtered.push(argument);
            continue;
        }
        if options && (argument == "--help" || argument == "-h") {
            return Ok(MultiplexerCommand::Help);
        }
        if options && argument == "--max-bytes" {
            filtered.push(argument);
            filtered.push(arguments.next().ok_or_else(|| {
                UsageError("--max-bytes requires a following byte count".to_owned())
            })?);
            continue;
        }
        if options && vm_options.take(&argument, &mut arguments)? {
            continue;
        }
        let job_count =
            if options && argument == "--jobs" {
                Some(arguments.next().ok_or_else(|| {
                    UsageError("--jobs requires a following thread count".to_owned())
                })?)
            } else if options {
                argument
                    .to_str()
                    .and_then(|value| value.strip_prefix("--jobs="))
                    .map(OsString::from)
            } else {
                None
            };
        if let Some(value) = job_count {
            if jobs.is_some() {
                return Err(UsageError("--jobs may be supplied at most once".to_owned()));
            }
            jobs = Some(parse_jobs_count(&value)?);
            continue;
        }
        let posture = if options && argument == "--import-posture" {
            Some(arguments.next().ok_or_else(|| {
                UsageError("--import-posture requires `recheck` or `reuse-verified`".to_owned())
            })?)
        } else if options {
            argument
                .to_str()
                .and_then(|value| value.strip_prefix("--import-posture="))
                .map(OsString::from)
        } else {
            None
        };
        if let Some(value) = posture {
            if import_posture.is_some() {
                return Err(UsageError(
                    "--import-posture may be supplied at most once".to_owned(),
                ));
            }
            let text = value
                .to_str()
                .ok_or_else(|| UsageError("--import-posture is not UTF-8".to_owned()))?;
            import_posture = Some(ImportPosture::parse(text).map_err(UsageError)?);
            continue;
        }
        let sidecar = if options && argument == "--emit-sidecar" {
            Some(arguments.next().ok_or_else(|| {
                UsageError("--emit-sidecar requires a following output path".to_owned())
            })?)
        } else if options {
            argument
                .to_str()
                .and_then(|value| value.strip_prefix("--emit-sidecar="))
                .map(OsString::from)
        } else {
            None
        };
        if let Some(path) = sidecar {
            if path.is_empty() {
                return Err(UsageError(
                    "--emit-sidecar path must not be empty".to_owned(),
                ));
            }
            if emit_sidecar.replace(PathBuf::from(path)).is_some() {
                return Err(UsageError(
                    "--emit-sidecar may be supplied at most once".to_owned(),
                ));
            }
            continue;
        }
        let emitted = if options && argument == "--emit-flbc" {
            Some(arguments.next().ok_or_else(|| {
                UsageError("--emit-flbc requires a following output path".to_owned())
            })?)
        } else if options {
            argument
                .to_str()
                .and_then(|value| value.strip_prefix("--emit-flbc="))
                .map(OsString::from)
        } else {
            None
        };
        if let Some(path) = emitted {
            if path.is_empty() {
                return Err(UsageError("--emit-flbc path must not be empty".to_owned()));
            }
            if emit_flbc.replace(PathBuf::from(path)).is_some() {
                return Err(UsageError(
                    "--emit-flbc may be supplied at most once".to_owned(),
                ));
            }
            continue;
        }
        let snapshot = if options && argument == "--emit-olean-snapshot" {
            Some(arguments.next().ok_or_else(|| {
                UsageError("--emit-olean-snapshot requires a following output path".to_owned())
            })?)
        } else if options {
            argument
                .to_str()
                .and_then(|value| value.strip_prefix("--emit-olean-snapshot="))
                .map(OsString::from)
        } else {
            None
        };
        if let Some(path) = snapshot {
            if path.is_empty() {
                return Err(UsageError(
                    "--emit-olean-snapshot path must not be empty".to_owned(),
                ));
            }
            if emit_olean_snapshot.replace(PathBuf::from(path)).is_some() {
                return Err(UsageError(
                    "--emit-olean-snapshot may be supplied at most once".to_owned(),
                ));
            }
            continue;
        }
        filtered.push(argument);
    }
    let Some((paths, max_bytes, json)) =
        parse_path_options(filtered, "run", SOURCE_RUN_DEFAULT_MAX_BYTES)?
    else {
        return Ok(MultiplexerCommand::Help);
    };
    if emit_sidecar.is_some() && emit_flbc.is_none() {
        return Err(UsageError(
            "--emit-sidecar requires --emit-flbc so the manifest has a published product"
                .to_owned(),
        ));
    }
    if emit_olean_snapshot.is_some() && (emit_flbc.is_some() || emit_sidecar.is_some()) {
        return Err(UsageError(
            "--emit-olean-snapshot is mutually exclusive with --emit-flbc and --emit-sidecar"
                .to_owned(),
        ));
    }
    if emit_sidecar
        .as_deref()
        .zip(emit_flbc.as_deref())
        .is_some_and(|(sidecar, product)| output_paths_alias(sidecar, product))
    {
        return Err(UsageError(
            "--emit-sidecar and --emit-flbc must name different paths".to_owned(),
        ));
    }
    for output in [
        emit_flbc.as_deref(),
        emit_sidecar.as_deref(),
        emit_olean_snapshot.as_deref(),
    ]
    .into_iter()
    .flatten()
    {
        if let Some(source) = paths
            .iter()
            .find(|source| output_paths_alias(output, source))
        {
            return Err(UsageError(format!(
                "output path {} aliases source input {}",
                output.display(),
                source.display()
            )));
        }
    }
    Ok(MultiplexerCommand::SourceRun {
        paths,
        max_bytes,
        json,
        vm_limits: vm_options.limits,
        jobs,
        import_posture: import_posture.unwrap_or(ImportPosture::ReuseVerified),
        emit_flbc,
        emit_sidecar,
        emit_olean_snapshot,
    })
}

fn output_paths_alias(left: &Path, right: &Path) -> bool {
    if left == right {
        return true;
    }
    let identity = |path: &Path| {
        let file_name = path.file_name()?;
        let parent = path
            .parent()
            .filter(|parent| !parent.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        std::fs::canonicalize(parent)
            .ok()
            .map(|parent| parent.join(file_name))
    };
    identity(left)
        .zip(identity(right))
        .is_some_and(|pair| pair.0 == pair.1)
}

fn parse_verification_policy(value: &OsString) -> Result<fln::VerificationPolicy, UsageError> {
    let Some(text) = value.to_str() else {
        return Err(UsageError(
            "--policy requires UTF-8 policy name: standard, release, paranoid, or compat-bench"
                .to_owned(),
        ));
    };
    fln::VerificationPolicy::parse_name(text).ok_or_else(|| {
        UsageError(format!(
            "unknown --policy value {text:?}; expected one of: standard, release, paranoid, compat-bench"
        ))
    })
}

fn validate_olean_epoch_tag(value: &OsString) -> Result<String, UsageError> {
    let text = value
        .to_str()
        .ok_or_else(|| UsageError("--olean-epoch must be valid UTF-8".to_owned()))?;
    if fln::OleanDecodeLimits::new(1)
        .with_olean_epoch_tag(text)
        .is_none()
    {
        return Err(UsageError(format!(
            "unrecognized --olean-epoch `{text}`; recognized epochs: {}",
            fln::OleanDecodeLimits::recognized_olean_epoch_tags().join(", ")
        )));
    }
    Ok(text.to_owned())
}

fn parse_check_olean(arguments: Vec<OsString>) -> Result<MultiplexerCommand, UsageError> {
    let mut receipts = None;
    let mut policy: Option<fln::VerificationPolicy> = None;
    let mut olean_epoch: Option<String> = None;
    let mut continue_on_failure = false;
    let mut provisional = false;
    let mut provisional_jobs = None;
    let mut progress = false;
    let mut jobs: Option<std::num::NonZeroUsize> = None;
    let mut max_steps: Option<u64> = None;
    let mut filtered = Vec::new();
    let mut options = true;
    let mut arguments = arguments.into_iter();
    while let Some(argument) = arguments.next() {
        if options && argument == "--" {
            options = false;
            filtered.push(argument);
            continue;
        }
        let epoch_value = if options && argument == "--olean-epoch" {
            Some(arguments.next().ok_or_else(|| {
                UsageError("--olean-epoch requires a recognized Lean 4 tag".to_owned())
            })?)
        } else if options {
            argument
                .to_str()
                .and_then(|value| value.strip_prefix("--olean-epoch="))
                .map(OsString::from)
        } else {
            None
        };
        if let Some(value) = epoch_value {
            if olean_epoch.is_some() {
                return Err(UsageError(
                    "--olean-epoch may be supplied at most once".to_owned(),
                ));
            }
            olean_epoch = Some(validate_olean_epoch_tag(&value)?);
            continue;
        }
        if options && argument == "--continue" {
            if continue_on_failure {
                return Err(UsageError(
                    "--continue may be supplied at most once".to_owned(),
                ));
            }
            continue_on_failure = true;
            continue;
        }
        if options && argument == "--provisional" {
            if provisional {
                return Err(UsageError(
                    "--provisional may be supplied at most once".to_owned(),
                ));
            }
            provisional = true;
            continue;
        }
        if options && argument == "--progress" {
            if progress {
                return Err(UsageError(
                    "--progress may be supplied at most once".to_owned(),
                ));
            }
            progress = true;
            continue;
        }
        let max_steps_value =
            if options && argument == "--max-steps" {
                Some(arguments.next().ok_or_else(|| {
                    UsageError("--max-steps requires a positive integer".to_owned())
                })?)
            } else if options {
                argument
                    .to_str()
                    .and_then(|value| value.strip_prefix("--max-steps="))
                    .map(OsString::from)
            } else {
                None
            };
        if let Some(value) = max_steps_value {
            if max_steps.is_some() {
                return Err(UsageError(
                    "--max-steps may be supplied at most once".to_owned(),
                ));
            }
            let text = value
                .to_str()
                .ok_or_else(|| UsageError("--max-steps must be valid UTF-8".to_owned()))?;
            let parsed = text.parse::<u64>().ok().filter(|&n| n > 0).ok_or_else(|| {
                UsageError(format!(
                    "--max-steps requires a positive decimal integer, got `{text}`"
                ))
            })?;
            max_steps = Some(parsed);
            continue;
        }
        let policy_value = if options && argument == "--policy" {
            Some(arguments.next().ok_or_else(|| {
                UsageError(
                    "--policy requires a value: standard, release, paranoid, or compat-bench"
                        .to_owned(),
                )
            })?)
        } else if options {
            argument
                .to_str()
                .and_then(|value| value.strip_prefix("--policy="))
                .map(OsString::from)
        } else {
            None
        };
        if let Some(value) = policy_value {
            if policy.is_some() {
                return Err(UsageError(
                    "--policy may be supplied at most once".to_owned(),
                ));
            }
            policy = Some(parse_verification_policy(&value)?);
            continue;
        }
        if options && let Some(text) = argument.to_str() {
            let (key, inline) = text
                .split_once('=')
                .map_or((text, None), |(k, v)| (k, Some(v)));
            let slot = match key {
                "--jobs" => Some(&mut jobs),
                "--provisional-jobs" => Some(&mut provisional_jobs),
                _ => None,
            };
            if let Some(slot) = slot {
                if slot.is_some() {
                    return Err(UsageError(format!("{key} may be supplied at most once")));
                }
                let value = inline
                    .map(OsString::from)
                    .or_else(|| arguments.next())
                    .ok_or_else(|| {
                        UsageError(format!("{key} requires a following thread count"))
                    })?;
                *slot = Some(
                    parse_jobs_count(&value)
                        .map_err(|_| UsageError(format!("{key} takes a positive thread count")))?,
                );
                continue;
            }
        }
        if options
            && let Some((key, inline)) = argument.to_str().and_then(|argument| {
                let (key, value) = argument
                    .split_once('=')
                    .map_or((argument, None), |(k, v)| (k, Some(v)));
                matches!(key, "--receipts" | "--verify-receipts").then_some((key, value))
            })
        {
            let path = inline
                .map(OsString::from)
                .or_else(|| arguments.next())
                .ok_or_else(|| UsageError(format!("{key} requires a following path")))?;
            if path.is_empty() {
                return Err(UsageError(format!("{key} path must not be empty")));
            }
            if receipts.is_some() {
                return Err(UsageError(
                    "supply only one of --receipts or --verify-receipts, at most once".to_owned(),
                ));
            }
            receipts = Some(if key == "--verify-receipts" {
                ReceiptRequest::Verify(path.into())
            } else {
                ReceiptRequest::Write(path.into())
            });
            continue;
        }
        filtered.push(argument);
    }
    let Some((paths, max_bytes, json)) =
        parse_path_options(filtered, "check-olean", OLEAN_INSPECT_DEFAULT_MAX_BYTES)?
    else {
        return Ok(MultiplexerCommand::Help);
    };
    if provisional_jobs.is_some() && !provisional {
        return Err(UsageError(
            "--provisional-jobs requires --provisional".to_owned(),
        ));
    }
    if provisional && !continue_on_failure {
        return Err(UsageError(
            "--provisional explores past inconclusive imports, so it requires --continue"
                .to_owned(),
        ));
    }
    if progress && !continue_on_failure {
        return Err(UsageError(
            "--progress streams per-module rows, so it requires --continue".to_owned(),
        ));
    }
    if matches!(receipts, Some(ReceiptRequest::Verify(_)))
        && (provisional
            || olean_epoch.is_some()
            || policy.is_some_and(|p| p != fln::VerificationPolicy::Release))
    {
        return Err(UsageError(
            "--verify-receipts requires a release check at the pinned epoch, without --provisional or --olean-epoch".to_owned(),
        ));
    }
    let jobs = jobs.unwrap_or(std::num::NonZeroUsize::MIN);
    Ok(MultiplexerCommand::CheckOlean {
        roots: paths,
        max_bytes,
        max_steps,
        json,
        policy: policy.unwrap_or(fln::VerificationPolicy::Release),
        receipts,
        continue_on_failure,
        provisional: provisional.then_some(provisional_jobs.unwrap_or(jobs)),
        progress,
        jobs,
        olean_epoch,
    })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AuditScope {
    Tcb,
    Receipt,
    TransparencyLog,
    AuditBundle,
}

fn parse_audit(arguments: Vec<OsString>) -> Result<MultiplexerCommand, UsageError> {
    if arguments.len() == 1 && matches!(arguments[0].to_str(), Some("--help" | "-h")) {
        return Ok(MultiplexerCommand::Help);
    }
    let mut scope: Option<AuditScope> = None;
    let mut olean_epoch: Option<String> = None;
    let mut filtered = Vec::new();
    let mut options = true;
    let mut args = arguments.into_iter();
    while let Some(argument) = args.next() {
        if options && argument == "--" {
            options = false;
            filtered.push(argument);
            continue;
        }
        if options {
            let epoch_value = if argument == "--olean-epoch" {
                Some(args.next().ok_or_else(|| {
                    UsageError("--olean-epoch requires a recognized Lean 4 tag".to_owned())
                })?)
            } else {
                argument
                    .to_str()
                    .and_then(|value| value.strip_prefix("--olean-epoch="))
                    .map(OsString::from)
            };
            if let Some(value) = epoch_value {
                if olean_epoch.is_some() {
                    return Err(UsageError(
                        "--olean-epoch may be supplied at most once".to_owned(),
                    ));
                }
                olean_epoch = Some(validate_olean_epoch_tag(&value)?);
                continue;
            }
            let parsed_scope = match argument.to_str() {
                Some("--tcb") => Some(AuditScope::Tcb),
                Some("--receipt") => Some(AuditScope::Receipt),
                Some("--transparency-log") => Some(AuditScope::TransparencyLog),
                Some("--audit-bundle") => Some(AuditScope::AuditBundle),
                _ => None,
            };
            if let Some(next_scope) = parsed_scope {
                if scope.is_some() {
                    return Err(UsageError(
                        "audit accepts at most one scope flag (--tcb, --receipt, --transparency-log, or --audit-bundle)".to_owned(),
                    ));
                }
                scope = Some(next_scope);
                continue;
            }
            if argument.to_str() == Some("--help") {
                return Err(UsageError("--help must be used alone".to_owned()));
            }
        }
        filtered.push(argument);
    }
    let Some(scope) = scope else {
        return Err(UsageError(
            "audit requires --tcb, --receipt, --transparency-log, or --audit-bundle".to_owned(),
        ));
    };
    if olean_epoch.is_some() && scope != AuditScope::Tcb {
        return Err(UsageError(
            "--olean-epoch is only supported with audit --tcb".to_owned(),
        ));
    }
    let (label, default_max_bytes) = match scope {
        AuditScope::Tcb => ("audit --tcb", OLEAN_INSPECT_DEFAULT_MAX_BYTES),
        AuditScope::Receipt => ("audit --receipt", 4 * 1024 * 1024),
        AuditScope::TransparencyLog => ("audit --transparency-log", 4 * 1024 * 1024),
        AuditScope::AuditBundle => ("audit --audit-bundle", 4 * 1024 * 1024),
    };
    if scope == AuditScope::TransparencyLog {
        let mut json = false;
        let mut paths = Vec::new();
        let mut opts = true;
        for arg in filtered {
            if opts && arg == "--" {
                opts = false;
                continue;
            }
            if opts && arg == "--json" {
                if json {
                    return Err(UsageError("--json may be supplied at most once".to_owned()));
                }
                json = true;
                continue;
            }
            if opts && arg.to_str().is_some_and(|s| s.starts_with('-')) {
                return Err(UsageError(format!(
                    "unknown {label} option {:?}",
                    arg.to_string_lossy()
                )));
            }
            paths.push(PathBuf::from(arg));
        }
        let [path] = paths.as_slice() else {
            return Err(UsageError(
                "audit --transparency-log accepts exactly one directory path".to_owned(),
            ));
        };
        return Ok(MultiplexerCommand::AuditTransparencyLog {
            path: path.clone(),
            json,
        });
    }
    let Some((paths, max_bytes, json)) = parse_path_options(filtered, label, default_max_bytes)?
    else {
        return Ok(MultiplexerCommand::Help);
    };
    let [path] = paths.as_slice() else {
        return Err(UsageError(
            "audit accepts exactly one input path".to_owned(),
        ));
    };
    Ok(match scope {
        AuditScope::Tcb => MultiplexerCommand::AuditTcb {
            path: path.clone(),
            max_bytes,
            json,
            olean_epoch,
        },
        AuditScope::Receipt => MultiplexerCommand::AuditReceipt {
            path: path.clone(),
            max_bytes,
            json,
        },
        AuditScope::AuditBundle => MultiplexerCommand::AuditTransparencyBundle {
            path: path.clone(),
            max_bytes,
            json,
        },
        AuditScope::TransparencyLog => unreachable!("handled above"),
    })
}

fn parse_why_trusts(arguments: Vec<OsString>) -> Result<MultiplexerCommand, UsageError> {
    const DEFAULT_MAX_NODES: usize = 50_000;
    const MAX_NODES_CEILING: usize = 10_000_000;
    let mut max_nodes = DEFAULT_MAX_NODES;
    let mut max_nodes_seen = false;
    let mut olean_epoch: Option<String> = None;
    let mut filtered = Vec::new();
    let mut options = true;
    let mut arguments = arguments.into_iter();
    while let Some(argument) = arguments.next() {
        if options && argument == "--" {
            options = false;
            filtered.push(argument);
            continue;
        }
        let epoch_value = if options && argument == "--olean-epoch" {
            Some(arguments.next().ok_or_else(|| {
                UsageError("--olean-epoch requires a recognized Lean 4 tag".to_owned())
            })?)
        } else if options {
            argument
                .to_str()
                .and_then(|value| value.strip_prefix("--olean-epoch="))
                .map(OsString::from)
        } else {
            None
        };
        if let Some(value) = epoch_value {
            if olean_epoch.is_some() {
                return Err(UsageError(
                    "--olean-epoch may be supplied at most once".to_owned(),
                ));
            }
            olean_epoch = Some(validate_olean_epoch_tag(&value)?);
            continue;
        }
        let value =
            if options && argument == "--max-nodes" {
                Some(arguments.next().ok_or_else(|| {
                    UsageError("--max-nodes requires a following integer".to_owned())
                })?)
            } else if options {
                argument
                    .to_str()
                    .and_then(|value| value.strip_prefix("--max-nodes="))
                    .map(OsString::from)
            } else {
                None
            };
        if let Some(value) = value {
            if max_nodes_seen {
                return Err(UsageError(
                    "--max-nodes may be supplied at most once".to_owned(),
                ));
            }
            max_nodes_seen = true;
            max_nodes = parse_byte_limit(&value).map_err(|_| {
                UsageError("--max-nodes requires an ASCII integer within range".to_owned())
            })?;
            if max_nodes > MAX_NODES_CEILING {
                return Err(UsageError(format!(
                    "--max-nodes exceeds the {MAX_NODES_CEILING}-node ceiling"
                )));
            }
            continue;
        }
        filtered.push(argument);
    }
    let Some((paths, max_bytes, json)) =
        parse_path_options(filtered, "why-trusts", OLEAN_INSPECT_DEFAULT_MAX_BYTES)?
    else {
        return Ok(MultiplexerCommand::Help);
    };
    let [name, path, roots @ ..] = paths.as_slice() else {
        return Err(UsageError(
            "why-trusts requires a constant name and an input path".to_owned(),
        ));
    };
    let Some(name) = name.to_str() else {
        return Err(UsageError(
            "why-trusts constant names are dotted ASCII identifiers".to_owned(),
        ));
    };
    Ok(MultiplexerCommand::WhyTrusts {
        name: name.to_owned(),
        path: path.clone(),
        roots: roots.to_vec(),
        max_bytes,
        max_nodes,
        json,
        olean_epoch,
    })
}

fn parse_identity(arguments: Vec<OsString>) -> Result<MultiplexerCommand, UsageError> {
    let mut json = false;
    for argument in arguments {
        if argument == "--json" {
            if json {
                return Err(UsageError("--json may be supplied at most once".to_owned()));
            }
            json = true;
            continue;
        }
        return Err(UsageError(format!(
            "identity accepts only an optional --json, not {:?}",
            argument.to_string_lossy()
        )));
    }
    Ok(MultiplexerCommand::Identity { json })
}

fn parse_flbc_run(arguments: Vec<OsString>) -> Result<MultiplexerCommand, UsageError> {
    let mut filtered = Vec::new();
    let mut sidecar = None;
    let mut vm_options = VmLimitOptions::default();
    let mut options = true;
    let mut arguments = arguments.into_iter();
    while let Some(argument) = arguments.next() {
        if options && argument == "--" {
            options = false;
            filtered.push(argument);
            continue;
        }
        if options && argument == "--max-bytes" {
            filtered.push(argument);
            filtered.push(arguments.next().ok_or_else(|| {
                UsageError("--max-bytes requires a following byte count".to_owned())
            })?);
            continue;
        }
        if options && vm_options.take(&argument, &mut arguments)? {
            continue;
        }
        let selected = if options && argument == "--sidecar" {
            Some(arguments.next().ok_or_else(|| {
                UsageError("--sidecar requires a following input path".to_owned())
            })?)
        } else if options {
            argument
                .to_str()
                .and_then(|value| value.strip_prefix("--sidecar="))
                .map(OsString::from)
        } else {
            None
        };
        if let Some(path) = selected {
            if path.is_empty() {
                return Err(UsageError("--sidecar path must not be empty".to_owned()));
            }
            if sidecar.replace(PathBuf::from(path)).is_some() {
                return Err(UsageError(
                    "--sidecar may be supplied at most once".to_owned(),
                ));
            }
            continue;
        }
        filtered.push(argument);
    }
    let Some((paths, max_bytes, json)) = parse_path_options(
        filtered,
        "flbc run",
        fln::CodecLimits::default().max_artifact_bytes,
    )?
    else {
        return Ok(MultiplexerCommand::Help);
    };
    let [path] = paths.as_slice() else {
        return Err(UsageError(
            "flbc run accepts exactly one input path".to_owned(),
        ));
    };
    Ok(MultiplexerCommand::FlbcRun {
        path: path.clone(),
        max_bytes,
        json,
        sidecar,
        vm_limits: vm_options.limits,
    })
}

fn parse_olean_inspect(arguments: Vec<OsString>) -> Result<MultiplexerCommand, UsageError> {
    let mut constants = false;
    let filtered: Vec<OsString> = arguments
        .into_iter()
        .filter(|argument| {
            if argument.to_string_lossy() == "--constants" {
                constants = true;
                false
            } else {
                true
            }
        })
        .collect();
    let Some((paths, max_bytes, json)) =
        parse_path_options(filtered, "olean inspect", OLEAN_INSPECT_DEFAULT_MAX_BYTES)?
    else {
        return Ok(MultiplexerCommand::Help);
    };
    let [path] = paths.as_slice() else {
        return Err(UsageError(
            "olean inspect accepts exactly one input path".to_owned(),
        ));
    };
    Ok(MultiplexerCommand::OleanInspect {
        path: path.clone(),
        max_bytes,
        json,
        constants,
    })
}

fn parse_olean_diff(arguments: Vec<OsString>) -> Result<MultiplexerCommand, UsageError> {
    let Some((paths, max_bytes, json)) =
        parse_path_options(arguments, "olean diff", OLEAN_INSPECT_DEFAULT_MAX_BYTES)?
    else {
        return Ok(MultiplexerCommand::Help);
    };
    let [left, right] = paths.as_slice() else {
        return Err(UsageError(
            "olean diff accepts exactly two input paths".to_owned(),
        ));
    };
    Ok(MultiplexerCommand::OleanDiff {
        left: left.clone(),
        right: right.clone(),
        max_bytes,
        json,
    })
}

fn parse_olean_verify_rebuild(arguments: Vec<OsString>) -> Result<MultiplexerCommand, UsageError> {
    let Some((paths, max_bytes, json)) = parse_path_options(
        arguments,
        "olean verify-rebuild",
        OLEAN_INSPECT_DEFAULT_MAX_BYTES,
    )?
    else {
        return Ok(MultiplexerCommand::Help);
    };
    let [path] = paths.as_slice() else {
        return Err(UsageError(
            "olean verify-rebuild accepts exactly one input path".to_owned(),
        ));
    };
    Ok(MultiplexerCommand::OleanVerifyRebuild {
        path: path.clone(),
        max_bytes,
        json,
    })
}

fn parse_ilean_inspect(arguments: Vec<OsString>) -> Result<MultiplexerCommand, UsageError> {
    let Some((paths, max_bytes, json)) =
        parse_path_options(arguments, "ilean inspect", OLEAN_INSPECT_DEFAULT_MAX_BYTES)?
    else {
        return Ok(MultiplexerCommand::Help);
    };
    let [path] = paths.as_slice() else {
        return Err(UsageError(
            "ilean inspect accepts exactly one input path".to_owned(),
        ));
    };
    Ok(MultiplexerCommand::IleanInspect {
        path: path.clone(),
        max_bytes,
        json,
    })
}

fn parse_ir_inspect(arguments: Vec<OsString>) -> Result<MultiplexerCommand, UsageError> {
    let mut declarations = false;
    let filtered: Vec<OsString> = arguments
        .into_iter()
        .filter(|argument| {
            if argument.to_string_lossy() == "--declarations" {
                declarations = true;
                false
            } else {
                true
            }
        })
        .collect();
    let Some((paths, max_bytes, json)) =
        parse_path_options(filtered, "ir inspect", OLEAN_INSPECT_DEFAULT_MAX_BYTES)?
    else {
        return Ok(MultiplexerCommand::Help);
    };
    let [path] = paths.as_slice() else {
        return Err(UsageError(
            "ir inspect accepts exactly one input path".to_owned(),
        ));
    };
    Ok(MultiplexerCommand::IrInspect {
        path: path.clone(),
        max_bytes,
        json,
        declarations,
    })
}

fn parse_path_line_col(s: &str) -> Option<(&str, usize, Option<usize>)> {
    let (prefix, last) = s.rsplit_once(':')?;
    let last = last.parse().ok()?;
    if let Some((path, line)) = prefix.rsplit_once(':')
        && let Ok(line) = line.parse()
    {
        return (!path.is_empty()).then_some((path, line, Some(last)));
    }
    (!prefix.is_empty()).then_some((prefix, last, None))
}

fn parse_goals(arguments: Vec<OsString>) -> Result<MultiplexerCommand, UsageError> {
    let mut path: Option<PathBuf> = None;
    let mut line: Option<usize> = None;
    let mut col: Option<usize> = None;
    let mut offset: Option<usize> = None;
    let mut max_bytes = SOURCE_RUN_DEFAULT_MAX_BYTES;
    let mut json = false;
    let mut tui = false;
    let mut no_color = std::env::var_os("NO_COLOR").is_some_and(|v| !v.is_empty());
    let mut assistive = false;
    let mut robot_ndjson = false;
    let mut cols: u16 = 80;
    let mut rows: u16 = 40;

    let mut iter = arguments.into_iter();
    while let Some(arg) = iter.next() {
        if arg == "--help" || arg == "-h" || arg == "help" {
            return Ok(MultiplexerCommand::Help);
        }
        if arg == "--json" {
            json = true;
            continue;
        }
        if arg == "--tui" {
            tui = true;
            continue;
        }
        if arg == "--no-color" {
            tui = true;
            no_color = true;
            continue;
        }
        if arg == "--assistive" {
            tui = true;
            assistive = true;
            continue;
        }
        if arg == "--robot-ndjson" {
            robot_ndjson = true;
            continue;
        }
        if arg == "--cols" {
            let Some(val) = iter.next() else {
                return Err(UsageError("--cols requires an integer value".to_owned()));
            };
            let val_str = val.to_string_lossy();
            cols = val_str
                .parse::<u16>()
                .map_err(|_| UsageError(format!("invalid --cols value {val_str:?}")))?;
            continue;
        }
        if arg == "--rows" {
            let Some(val) = iter.next() else {
                return Err(UsageError("--rows requires an integer value".to_owned()));
            };
            let val_str = val.to_string_lossy();
            rows = val_str
                .parse::<u16>()
                .map_err(|_| UsageError(format!("invalid --rows value {val_str:?}")))?;
            continue;
        }
        if arg == "--max-bytes" {
            let Some(val) = iter.next() else {
                return Err(UsageError(
                    "--max-bytes requires an integer value".to_owned(),
                ));
            };
            let val_str = val.to_string_lossy();
            max_bytes = val_str
                .parse::<usize>()
                .map_err(|_| UsageError(format!("invalid --max-bytes value {val_str:?}")))?;
            continue;
        }
        if arg == "--offset" {
            let Some(val) = iter.next() else {
                return Err(UsageError("--offset requires an integer value".to_owned()));
            };
            let val_str = val.to_string_lossy();
            offset = Some(
                val_str
                    .parse::<usize>()
                    .map_err(|_| UsageError(format!("invalid --offset value {val_str:?}")))?,
            );
            continue;
        }
        if arg == "--line" {
            let Some(val) = iter.next() else {
                return Err(UsageError("--line requires an integer value".to_owned()));
            };
            let val_str = val.to_string_lossy();
            line = Some(
                val_str
                    .parse::<usize>()
                    .map_err(|_| UsageError(format!("invalid --line value {val_str:?}")))?,
            );
            continue;
        }
        if arg == "--col" {
            let Some(val) = iter.next() else {
                return Err(UsageError("--col requires an integer value".to_owned()));
            };
            let val_str = val.to_string_lossy();
            col = Some(
                val_str
                    .parse::<usize>()
                    .map_err(|_| UsageError(format!("invalid --col value {val_str:?}")))?,
            );
            continue;
        }
        if let Some(arg_str) = arg.to_str()
            && arg_str.starts_with("--")
        {
            return Err(UsageError(format!("unknown option {arg_str:?}")));
        }
        if path.is_some() {
            return Err(UsageError(
                "goals accepts exactly one input path".to_owned(),
            ));
        }
        if let Some((p, l, c)) = arg.to_str().and_then(parse_path_line_col) {
            path = Some(PathBuf::from(p));
            if line.is_none() {
                line = Some(l);
            }
            if col.is_none() && c.is_some() {
                col = c;
            }
        } else {
            path = Some(PathBuf::from(arg));
        }
    }

    let Some(path) = path else {
        return Err(UsageError("goals requires a source path".to_owned()));
    };

    if offset.is_some() && (line.is_some() || col.is_some()) {
        return Err(UsageError(
            "cannot combine --offset with --line or --col".to_owned(),
        ));
    }
    if col.is_some() && line.is_none() {
        return Err(UsageError("--col requires a line number".to_owned()));
    }
    if line == Some(0) || col == Some(0) {
        return Err(UsageError("goal lines and columns start at 1".to_owned()));
    }

    let modes_selected = usize::from(json) + usize::from(tui) + usize::from(robot_ndjson);
    if modes_selected > 1 {
        return Err(UsageError(
            "cannot combine --json, --tui, and --robot-ndjson".to_owned(),
        ));
    }
    let output_mode = if robot_ndjson {
        source_check::GoalsOutputMode::RobotNdjson
    } else if tui {
        let mode = if assistive {
            fln_tui::RenderMode::AssistivePlainText
        } else if no_color {
            fln_tui::RenderMode::NoColor
        } else {
            fln_tui::RenderMode::AnsiColor
        };
        source_check::GoalsOutputMode::Tui { mode, cols, rows }
    } else if json {
        source_check::GoalsOutputMode::Json
    } else {
        source_check::GoalsOutputMode::Plain
    };

    Ok(MultiplexerCommand::Goals {
        path,
        line,
        col,
        offset,
        max_bytes,
        output_mode,
    })
}

fn parse_capability_notice(
    command: String,
    arguments: Vec<OsString>,
) -> Result<MultiplexerCommand, UsageError> {
    let mut json = false;
    for arg in arguments {
        if arg == "--help" || arg == "-h" || arg == "help" {
            return Ok(MultiplexerCommand::Help);
        }
        if arg == "--json" {
            json = true;
        }
    }
    Ok(MultiplexerCommand::CapabilityNotice { command, json })
}

fn parse_doctor(arguments: Vec<OsString>) -> Result<MultiplexerCommand, UsageError> {
    let mut json = false;
    let mut sql = false;
    for arg in arguments {
        if arg == "--help" || arg == "-h" || arg == "help" {
            return Ok(MultiplexerCommand::Help);
        } else if arg == "--json" {
            json = true;
        } else if arg == "--sql" {
            sql = true;
        } else {
            return Err(UsageError(format!(
                "doctor accepts only --json (and the unimplemented --sql), got {:?}",
                arg.to_string_lossy()
            )));
        }
    }
    let command = if sql { "doctor --sql" } else { "doctor" };
    Ok(MultiplexerCommand::CapabilityNotice {
        command: command.to_owned(),
        json,
    })
}

fn parse_verify_capsule(arguments: Vec<OsString>) -> Result<MultiplexerCommand, UsageError> {
    capsule::parse(arguments, false)
}

fn parse_build_explain(arguments: Vec<OsString>) -> Result<MultiplexerCommand, UsageError> {
    let mut dir: Option<PathBuf> = None;
    let mut target: Option<String> = None;
    let mut faithful_invalidation = false;
    let mut json = false;
    let mut iter = arguments.into_iter();

    while let Some(arg) = iter.next() {
        let s = arg.to_string_lossy();
        if s == "--help" || s == "-h" || s == "help" {
            return Ok(MultiplexerCommand::Help);
        }
        if s == "--json" || s == "-J" {
            json = true;
            continue;
        }
        if s == "--faithful-invalidation" {
            faithful_invalidation = true;
            continue;
        }
        if s == "--dir" || s == "-d" {
            let Some(d) = iter.next() else {
                return Err(UsageError(
                    "missing directory argument for --dir".to_owned(),
                ));
            };
            dir = Some(PathBuf::from(d));
            continue;
        }
        if let Some(rest) = s.strip_prefix("--dir=") {
            dir = Some(PathBuf::from(rest));
            continue;
        }
        if let Some(rest) = s.strip_prefix("-d=") {
            dir = Some(PathBuf::from(rest));
            continue;
        }
        if s.starts_with('-') {
            return Err(UsageError(format!(
                "unknown option '{s}' for build explain"
            )));
        }
        if target.is_none() {
            target = Some(s.into_owned());
        } else {
            return Err(UsageError(format!(
                "unexpected argument '{s}' for build explain"
            )));
        }
    }

    Ok(MultiplexerCommand::BuildExplain {
        target,
        dir,
        faithful_invalidation,
        json,
    })
}

fn parse_command(
    arguments: impl IntoIterator<Item = OsString>,
) -> Result<MultiplexerCommand, UsageError> {
    let mut arguments = arguments.into_iter();
    let Some(command) = arguments.next() else {
        return Ok(MultiplexerCommand::Help);
    };
    if command == "--help" || command == "-h" || command == "help" {
        return Ok(MultiplexerCommand::Help);
    }
    if command == "--version" || command == "-V" || command == "version" {
        return Ok(MultiplexerCommand::Version);
    }
    if command == "check-source" {
        return source_check::parse(arguments.collect());
    }
    if command == "run" {
        return parse_source_run(arguments.collect());
    }
    if command == "check-olean" {
        return parse_check_olean(arguments.collect());
    }
    if command == "audit" {
        return parse_audit(arguments.collect());
    }
    if command == "why-trusts" {
        return parse_why_trusts(arguments.collect());
    }
    if command == "identity" {
        return parse_identity(arguments.collect());
    }
    if command == "serve-lsp" {
        return Ok(MultiplexerCommand::ServeLsp);
    }
    if command == "flbc" {
        let Some(subcommand) = arguments.next() else {
            return Err(UsageError("flbc requires the `run` subcommand".to_owned()));
        };
        if subcommand == "--help" || subcommand == "-h" || subcommand == "help" {
            return Ok(MultiplexerCommand::Help);
        }
        if subcommand == "run" {
            return parse_flbc_run(arguments.collect());
        }
        return Err(UsageError(format!(
            "unknown flbc subcommand {:?}",
            subcommand.to_string_lossy()
        )));
    }
    if command == "ilean" {
        let Some(subcommand) = arguments.next() else {
            return Err(UsageError(
                "ilean requires the `inspect` subcommand".to_owned(),
            ));
        };
        if subcommand == "--help" || subcommand == "-h" || subcommand == "help" {
            return Ok(MultiplexerCommand::Help);
        }
        if subcommand == "inspect" {
            return parse_ilean_inspect(arguments.collect());
        }
        return Err(UsageError(format!(
            "unknown ilean subcommand {:?}",
            subcommand.to_string_lossy()
        )));
    }
    if command == "ir" {
        let Some(subcommand) = arguments.next() else {
            return Err(UsageError(
                "ir requires the `inspect` or `run` subcommand".to_owned(),
            ));
        };
        if subcommand == "--help" || subcommand == "-h" || subcommand == "help" {
            return Ok(MultiplexerCommand::Help);
        }
        if subcommand == "inspect" {
            return parse_ir_inspect(arguments.collect());
        }
        if subcommand == "run" {
            return imported_ir::parse(arguments.collect());
        }
        return Err(UsageError(format!(
            "unknown ir subcommand {:?}",
            subcommand.to_string_lossy()
        )));
    }
    if command == "diff" {
        let rest: Vec<OsString> = arguments.collect();
        if semantic_diff_cli::requests_semantic_mode(&rest) {
            return semantic_diff_cli::parse(rest).map(MultiplexerCommand::SemanticDiff);
        }
        return parse_olean_diff(rest);
    }
    if command == "search" {
        return search_cli::parse(arguments.collect()).map(MultiplexerCommand::Search);
    }
    if command == "goals" {
        return parse_goals(arguments.collect());
    }
    if command == "verify-capsule" {
        return parse_verify_capsule(arguments.collect());
    }
    if command == "seal-capsule" {
        return capsule::parse(arguments.collect(), true);
    }
    if command == "doctor" {
        return parse_doctor(arguments.collect());
    }
    if command == "serve-mcp" {
        return mcp_server::parse(arguments.collect()).map(MultiplexerCommand::ServeMcp);
    }
    if command == "replay" {
        return replay_cli::parse(arguments.collect()).map(MultiplexerCommand::Replay);
    }
    if command == "cache" {
        return cache_cli::parse(arguments.collect()).map(MultiplexerCommand::Cache);
    }
    if command == "docs" {
        return docs_cli::parse(arguments.collect()).map(MultiplexerCommand::Docs);
    }
    if command == "build" {
        let mut rest: Vec<OsString> = arguments.collect();
        if rest.first().map(|s| s.to_string_lossy()) == Some("explain".into()) {
            rest.remove(0);
            return parse_build_explain(rest);
        }
        return parse_capability_notice("build".to_owned(), rest);
    }
    if command != "olean" {
        return Err(UsageError(format!(
            "unknown fln command {:?}",
            command.to_string_lossy()
        )));
    }
    let Some(subcommand) = arguments.next() else {
        return Err(UsageError(
            "olean requires an `inspect`, `diff`, or `verify-rebuild` subcommand".to_owned(),
        ));
    };
    if subcommand == "--help" || subcommand == "-h" || subcommand == "help" {
        return Ok(MultiplexerCommand::Help);
    }
    if subcommand == "inspect" {
        return parse_olean_inspect(arguments.collect());
    }
    if subcommand == "diff" {
        return parse_olean_diff(arguments.collect());
    }
    if subcommand == "verify-rebuild" {
        return parse_olean_verify_rebuild(arguments.collect());
    }
    Err(UsageError(format!(
        "unknown olean subcommand {:?}",
        subcommand.to_string_lossy()
    )))
}

fn parse_lean_command(
    arguments: impl IntoIterator<Item = OsString>,
) -> Result<LeanCommand, UsageError> {
    let mut arguments = arguments.into_iter();
    let Some(first) = arguments.next() else {
        return Ok(LeanCommand::Help);
    };
    if first == "--help" || first == "-h" {
        return if arguments.next().is_none() {
            Ok(LeanCommand::Help)
        } else {
            Err(UsageError("--help must be used alone".to_owned()))
        };
    }
    if first == "--version" || first == "-v" {
        return if arguments.next().is_none() {
            Ok(LeanCommand::Version)
        } else {
            Err(UsageError("--version must be used alone".to_owned()))
        };
    }
    if first == "--short-version" || first == "-V" {
        return if arguments.next().is_none() {
            Ok(LeanCommand::ShortVersion)
        } else {
            Err(UsageError("--short-version must be used alone".to_owned()))
        };
    }
    if first == "--githash" || first == "-g" {
        return if arguments.next().is_none() {
            Ok(LeanCommand::GitHash)
        } else {
            Err(UsageError("--githash must be used alone".to_owned()))
        };
    }
    if first == "--features" {
        return if arguments.next().is_none() {
            Ok(LeanCommand::Features)
        } else {
            Err(UsageError("--features must be used alone".to_owned()))
        };
    }
    if first == "--print-prefix" {
        return if arguments.next().is_none() {
            Ok(LeanCommand::PrintPrefix)
        } else {
            Err(UsageError("--print-prefix must be used alone".to_owned()))
        };
    }
    if first == "--print-libdir" {
        return if arguments.next().is_none() {
            Ok(LeanCommand::PrintLibdir)
        } else {
            Err(UsageError("--print-libdir must be used alone".to_owned()))
        };
    }
    if first == "--server" {
        return if arguments.next().is_none() {
            Ok(LeanCommand::Server)
        } else {
            Err(UsageError("--server must be used alone".to_owned()))
        };
    }

    let mut paths = Vec::new();
    let mut max_bytes = SOURCE_RUN_DEFAULT_MAX_BYTES;
    let mut max_bytes_seen = false;
    let mut stdin_source = false;
    let mut source_dependencies = false;
    let mut object_dependencies = false;
    let mut import_headers = false;
    let mut olean_output = None;
    let mut ilean_output = None;
    // Every ordinary Lean input imports Init. Keep the default admission
    // footprint to one council worker; -j/--threads opts into parallelism.
    let mut import_jobs = std::num::NonZeroUsize::MIN;
    let mut vm_options = VmLimitOptions::default();
    let mut options = true;
    let mut arguments = std::iter::once(first).chain(arguments);
    while let Some(argument) = arguments.next() {
        if options && argument == "--" {
            options = false;
            continue;
        }
        if options && (argument == "--run" || argument == "-r") {
            if stdin_source
                || source_dependencies
                || object_dependencies
                || import_headers
                || olean_output.is_some()
                || ilean_output.is_some()
                || !paths.is_empty()
            {
                return Err(UsageError(
                    "--run requires its own source path and cannot be combined with stdin, dependency, or artifact output modes"
                        .to_owned(),
                ));
            }
            // The pin stops option processing at --run, before consuming the
            // file name. Every later token belongs to the script unchanged.
            let path = arguments
                .next()
                .filter(|path| !path.is_empty())
                .ok_or_else(|| UsageError("--run requires a source path".to_owned()))?;
            return Ok(LeanCommand::Run {
                path: PathBuf::from(path),
                arguments: source_main::arguments(arguments, max_bytes),
                max_bytes,
                import_jobs,
                vm_limits: vm_options.limits,
            });
        }
        if options && vm_options.take(&argument, &mut arguments)? {
            continue;
        }
        if options {
            let output = if argument == "-o" || argument == "--olean" {
                Some(arguments.next().ok_or_else(|| {
                    UsageError("--olean requires a following output path".to_owned())
                })?)
            } else {
                argument.to_str().and_then(|argument| {
                    argument
                        .strip_prefix("--olean=")
                        .or_else(|| {
                            argument
                                .strip_prefix("-o")
                                .filter(|value| !value.is_empty())
                        })
                        .map(OsString::from)
                })
            };
            if let Some(output) = output {
                if output.is_empty() {
                    return Err(UsageError(
                        "--olean output path must not be empty".to_owned(),
                    ));
                }
                if olean_output.replace(PathBuf::from(output)).is_some() {
                    return Err(UsageError(
                        "--olean may be supplied at most once".to_owned(),
                    ));
                }
                continue;
            }
        }
        if options {
            let output = if argument == "-i" || argument == "--ilean" {
                Some(arguments.next().ok_or_else(|| {
                    UsageError("--ilean requires a following output path".to_owned())
                })?)
            } else {
                argument.to_str().and_then(|argument| {
                    argument
                        .strip_prefix("--ilean=")
                        .or_else(|| {
                            argument
                                .strip_prefix("-i")
                                .filter(|value| !value.is_empty())
                        })
                        .map(OsString::from)
                })
            };
            if let Some(output) = output {
                if output.is_empty() {
                    return Err(UsageError(
                        "--ilean output path must not be empty".to_owned(),
                    ));
                }
                if ilean_output.replace(PathBuf::from(output)).is_some() {
                    return Err(UsageError(
                        "--ilean may be supplied at most once".to_owned(),
                    ));
                }
                continue;
            }
        }
        if options {
            let threads = if argument == "-j" || argument == "--threads" {
                Some(arguments.next().ok_or_else(|| {
                    UsageError("--threads requires a following thread count".to_owned())
                })?)
            } else {
                argument.to_str().and_then(|argument| {
                    argument
                        .strip_prefix("--threads=")
                        .or_else(|| {
                            argument
                                .strip_prefix("-j")
                                .filter(|value| !value.is_empty())
                        })
                        .map(OsString::from)
                })
            };
            if let Some(value) = threads {
                // ShellOptions.process accepts decimal UInt32 counts; zero
                // disables the pool, which is serial admission here.
                let count = value
                    .to_str()
                    .filter(|value| {
                        !value.is_empty() && value.bytes().all(|byte| byte.is_ascii_digit())
                    })
                    .and_then(|value| value.parse::<u32>().ok())
                    .ok_or_else(|| {
                        UsageError("--threads requires an unsigned 32-bit decimal count".to_owned())
                    })?;
                let count = usize::try_from(count).map_err(|_| {
                    UsageError("thread count exceeds this platform's capacity".to_owned())
                })?;
                import_jobs =
                    std::num::NonZeroUsize::new(count).unwrap_or(std::num::NonZeroUsize::MIN);
                continue;
            }
        }
        if options && argument == "--max-bytes" {
            if max_bytes_seen {
                return Err(UsageError(
                    "--max-bytes may be supplied at most once".to_owned(),
                ));
            }
            let value = arguments
                .next()
                .ok_or_else(|| UsageError("--max-bytes requires a following integer".to_owned()))?;
            max_bytes = parse_byte_limit(&value)?;
            max_bytes_seen = true;
            continue;
        }
        if options && argument == "--src-deps" {
            if source_dependencies {
                return Err(UsageError(
                    "--src-deps may be supplied at most once".to_owned(),
                ));
            }
            source_dependencies = true;
            continue;
        }
        if options && argument == "--deps-json" {
            import_headers = true;
            continue;
        }
        if options && argument == "--deps" {
            object_dependencies = true;
            continue;
        }
        if options && argument == "--stdin" {
            if stdin_source {
                return Err(UsageError(
                    "--stdin may be supplied at most once".to_owned(),
                ));
            }
            stdin_source = true;
            continue;
        }
        if options && (argument == "--quiet" || argument == "-q") {
            continue;
        }
        if options
            && let Some(value) = argument
                .to_str()
                .and_then(|value| value.strip_prefix("--max-bytes="))
        {
            if max_bytes_seen {
                return Err(UsageError(
                    "--max-bytes may be supplied at most once".to_owned(),
                ));
            }
            max_bytes = parse_byte_limit(&OsString::from(value))?;
            max_bytes_seen = true;
            continue;
        }
        if options && argument.to_string_lossy().starts_with('-') {
            if argument == "--help" || argument == "-h" {
                return Err(UsageError("--help must be used alone".to_owned()));
            }
            if argument == "--version" || argument == "-v" {
                return Err(UsageError("--version must be used alone".to_owned()));
            }
            if argument == "--short-version" || argument == "-V" {
                return Err(UsageError("--short-version must be used alone".to_owned()));
            }
            if argument == "--githash" || argument == "-g" {
                return Err(UsageError("--githash must be used alone".to_owned()));
            }
            if argument == "--features" {
                return Err(UsageError("--features must be used alone".to_owned()));
            }
            if argument == "--print-prefix" {
                return Err(UsageError("--print-prefix must be used alone".to_owned()));
            }
            if argument == "--print-libdir" {
                return Err(UsageError("--print-libdir must be used alone".to_owned()));
            }
            return Err(UsageError(format!(
                "unknown lean option {:?}",
                argument.to_string_lossy()
            )));
        }
        if argument.is_empty() {
            return Err(UsageError("source path must not be empty".to_owned()));
        }
        if paths.len() >= lean_deps::MAX_FILES {
            return Err(UsageError("too many input paths".to_owned()));
        }
        paths.push(PathBuf::from(argument));
    }

    if (olean_output.is_some() || ilean_output.is_some())
        && (stdin_source || source_dependencies || object_dependencies || import_headers)
    {
        return Err(UsageError(
            "artifact output requires a source file and cannot be combined with dependency or stdin modes"
                .to_owned(),
        ));
    }
    if import_headers {
        if vm_options.supplied() {
            return Err(UsageError(
                "execution limits cannot be combined with --deps-json".to_owned(),
            ));
        }
        return Ok(LeanCommand::ImportHeaders {
            paths,
            stdin: stdin_source,
            max_bytes,
        });
    }
    if paths.len() > 1 {
        return Err(UsageError(
            "lean accepts exactly one source path".to_owned(),
        ));
    }
    let path = paths.pop();
    if object_dependencies {
        if vm_options.supplied() {
            return Err(UsageError(
                "execution limits cannot be combined with --deps".to_owned(),
            ));
        }
        if !stdin_source && path.is_none() {
            return Err(UsageError("--deps requires PATH or --stdin".to_owned()));
        }
        return Ok(LeanCommand::ObjectDependencies {
            path: if stdin_source { None } else { path },
            max_bytes,
        });
    }
    if stdin_source {
        if source_dependencies {
            return Err(UsageError(
                "--stdin and --src-deps cannot be combined in the bounded native personality"
                    .to_owned(),
            ));
        }
        if path.is_some() {
            return Err(UsageError(
                "--stdin does not accept a source path".to_owned(),
            ));
        }
        return Ok(LeanCommand::Stdin {
            max_bytes,
            import_jobs,
            vm_limits: vm_options.limits,
        });
    }
    let path = path.ok_or_else(|| UsageError("lean requires PATH or --stdin".to_owned()))?;
    if source_dependencies {
        if vm_options.supplied() {
            return Err(UsageError(
                "execution limits cannot be combined with --src-deps".to_owned(),
            ));
        }
        Ok(LeanCommand::SourceDependencies { path, max_bytes })
    } else if olean_output.is_some() || ilean_output.is_some() {
        Ok(LeanCommand::Compile {
            path,
            olean: olean_output,
            ilean: ilean_output,
            max_bytes,
            import_jobs,
            vm_limits: vm_options.limits,
        })
    } else {
        Ok(LeanCommand::Source {
            path,
            max_bytes,
            import_jobs,
            vm_limits: vm_options.limits,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct LeanInstallationPaths {
    prefix: PathBuf,
    libdir: PathBuf,
}

fn derive_lean_installation_paths(executable: &Path) -> Result<LeanInstallationPaths, String> {
    if let Some(sysroot) = std::env::var_os("LEAN_SYSROOT")
        && !sysroot.is_empty()
    {
        let prefix = PathBuf::from(sysroot);
        let libdir = prefix.join("lib").join("lean");
        return Ok(LeanInstallationPaths { prefix, libdir });
    }
    let bin = executable.parent().ok_or_else(|| {
        format!(
            "current executable {} has no parent directory",
            executable.display()
        )
    })?;
    if bin.file_name() != Some(std::ffi::OsStr::new("bin")) {
        return Err(format!(
            "current executable {} is not located at <prefix>/bin/lean",
            executable.display()
        ));
    }
    let prefix = bin.parent().ok_or_else(|| {
        format!(
            "current executable {} has no installation prefix",
            executable.display()
        )
    })?;
    if prefix.as_os_str().is_empty() {
        return Err(format!(
            "current executable {} has an empty installation prefix",
            executable.display()
        ));
    }
    Ok(LeanInstallationPaths {
        prefix: prefix.to_path_buf(),
        libdir: prefix.join("lib").join("lean"),
    })
}

fn lean_installation_path_output(
    select: impl FnOnce(LeanInstallationPaths) -> PathBuf,
) -> MultiplexerOutput {
    let executable = match std::env::current_exe() {
        Ok(executable) => executable,
        Err(error) => {
            return MultiplexerOutput::failure(
                format!("lean: installation: cannot locate the running executable: {error}\n"),
                1,
            );
        }
    };
    let paths = match derive_lean_installation_paths(&executable) {
        Ok(paths) => paths,
        Err(error) => {
            return MultiplexerOutput::failure(format!("lean: installation: {error}\n"), 1);
        }
    };
    let path = select(paths);
    let Some(path) = path.to_str() else {
        return MultiplexerOutput::failure(
            "lean: installation: derived path is not valid UTF-8\n".to_owned(),
            1,
        );
    };
    if path
        .chars()
        .any(|character| matches!(character, '\n' | '\r'))
    {
        return MultiplexerOutput::failure(
            "lean: installation: derived path contains a line break\n".to_owned(),
            1,
        );
    }
    MultiplexerOutput::success(format!("{path}\n"))
}

fn read_bounded_from<R: Read + ?Sized>(
    reader: &mut R,
    max_bytes: usize,
    subject: &'static str,
) -> Result<Vec<u8>, BoundedReadFailure> {
    let mut bytes = Vec::new();
    let mut chunk = [0_u8; 8192];
    loop {
        let read = match reader.read(&mut chunk) {
            Ok(read) => read,
            Err(error) if matches!(error.kind(), std::io::ErrorKind::Interrupted) => continue,
            Err(error) => {
                return Err(BoundedReadFailure::Input {
                    subject,
                    detail: error.to_string(),
                });
            }
        };
        if read == 0 {
            return Ok(bytes);
        }
        let observed = bytes.len().saturating_add(read);
        if observed > max_bytes {
            return Err(BoundedReadFailure::TooLarge {
                subject,
                observed,
                limit: max_bytes,
            });
        }
        bytes
            .try_reserve_exact(read)
            .map_err(|_| BoundedReadFailure::Allocation {
                subject,
                requested: observed,
            })?;
        bytes.extend_from_slice(&chunk[..read]);
    }
}

fn read_bounded(
    path: &Path,
    max_bytes: usize,
    subject: &'static str,
) -> Result<Vec<u8>, BoundedReadFailure> {
    let mut file = std::fs::File::open(path).map_err(|error| BoundedReadFailure::Input {
        subject,
        detail: format!("cannot open {}: {error}", path.display()),
    })?;
    read_bounded_from(&mut file, max_bytes, subject)
}

fn read_bounded_cumulative(
    path: &Path,
    total_bytes: &mut usize,
    max_bytes: usize,
    subject: &'static str,
) -> Result<Vec<u8>, BoundedReadFailure> {
    let remaining = max_bytes.saturating_sub(*total_bytes);
    let bytes = read_bounded(path, remaining, subject).map_err(|error| match error {
        BoundedReadFailure::TooLarge {
            subject, observed, ..
        } => BoundedReadFailure::TooLarge {
            subject,
            observed: total_bytes.saturating_add(observed),
            limit: max_bytes,
        },
        other => other,
    })?;
    *total_bytes = total_bytes.saturating_add(bytes.len());
    Ok(bytes)
}

fn vm_value_kind_name(kind: fln::VmValueKind) -> String {
    match kind {
        fln::VmValueKind::Scalar => "scalar".to_owned(),
        fln::VmValueKind::Ctor(tag) => format!("constructor:{tag}"),
        fln::VmValueKind::Promise => "promise".to_owned(),
        fln::VmValueKind::Closure => "closure".to_owned(),
        fln::VmValueKind::Array => "array".to_owned(),
        fln::VmValueKind::StructArray => "struct-array".to_owned(),
        fln::VmValueKind::ScalarArray => "scalar-array".to_owned(),
        fln::VmValueKind::String => "string".to_owned(),
        fln::VmValueKind::Mpz => "mpz".to_owned(),
        fln::VmValueKind::Thunk => "thunk".to_owned(),
        fln::VmValueKind::Task => "task".to_owned(),
        fln::VmValueKind::Ref => "reference".to_owned(),
        fln::VmValueKind::External => "external".to_owned(),
        fln::VmValueKind::Reserved => "reserved".to_owned(),
    }
}

fn root_hex(root: fln::ContentRoot) -> String {
    bytes_hex(root.bytes().as_ref())
}

fn bytes_hex(bytes: &[u8]) -> String {
    let mut rendered = String::with_capacity(bytes.len() * 2);
    for &byte in bytes {
        rendered.push(char::from_digit(u32::from(byte >> 4), 16).expect("nibble < 16"));
        rendered.push(char::from_digit(u32::from(byte & 0x0f), 16).expect("nibble < 16"));
    }
    rendered
}

fn closed_cli_value(
    exit: &fln::VmExit,
) -> Result<Option<SourceFinalValue>, fln::ClosedVmValueError> {
    fln::closed_vm_value(exit).map(|value| {
        value.map(|value| match value {
            fln::ClosedVmValue::Scalar(value) => SourceFinalValue::Nat(value.to_string()),
            fln::ClosedVmValue::NonnegativeMpz(value) => SourceFinalValue::Nat(value),
            fln::ClosedVmValue::String(value) => SourceFinalValue::String(value),
        })
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SourceResultKind {
    Nat,
    String,
    Bool,
}

impl SourceResultKind {
    const fn name(self) -> &'static str {
        match self {
            Self::Nat => "Nat",
            Self::String => "String",
            Self::Bool => "Bool",
        }
    }
}

fn source_result_kind(type_: &fln::Expr) -> Option<SourceResultKind> {
    if type_ == &fln::Expr::const_(fln::Name::from_components(["Nat"]), Vec::new()) {
        Some(SourceResultKind::Nat)
    } else if type_ == &fln::Expr::const_(fln::Name::from_components(["String"]), Vec::new()) {
        Some(SourceResultKind::String)
    } else if type_ == &fln::Expr::const_(fln::Name::from_components(["Bool"]), Vec::new()) {
        Some(SourceResultKind::Bool)
    } else {
        None
    }
}

#[derive(Debug)]
enum SourceValueProjectionError {
    Runtime(fln::ClosedVmValueError),
    Shaped(fln::ClosedShapedValueError),
    InvalidBoolScalar(usize),
    RepresentationMismatch {
        declared: SourceResultKind,
        runtime: &'static str,
    },
}

impl std::fmt::Display for SourceValueProjectionError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Runtime(error) => error.fmt(formatter),
            Self::Shaped(error) => error.fmt(formatter),
            Self::InvalidBoolScalar(value) => write!(
                formatter,
                "checked Bool result used invalid runtime scalar {value}; expected 0 or 1"
            ),
            Self::RepresentationMismatch { declared, runtime } => write!(
                formatter,
                "checked {} result used incompatible {runtime} runtime representation",
                declared.name()
            ),
        }
    }
}

impl std::error::Error for SourceValueProjectionError {}

impl From<fln::ClosedVmValueError> for SourceValueProjectionError {
    fn from(error: fln::ClosedVmValueError) -> Self {
        Self::Runtime(error)
    }
}

/// The most list cells and leaves a `List` result is read through.
const MAX_SOURCE_LIST_NODES: usize = 1 << 20;
/// The most `List` constructors a result type may nest.
const MAX_SOURCE_LIST_DEPTH: usize = 64;

/// `List (… (List T))` with `T` a `Nat`, `String` or `Bool`, as a value shape; any other type,
/// including a bare `T`, is `None`.
fn source_list_shape(type_: &fln::Expr) -> Option<fln::ClosedValueShape> {
    let list = fln::Name::from_components(["List"]);
    let mut depth = 0usize;
    let mut current = type_;
    while let fln::ExprNode::App { f, a } = current.node() {
        let fln::ExprNode::Const { name, levels } = f.node() else {
            return None;
        };
        if name != &list || levels.len() != 1 || depth == MAX_SOURCE_LIST_DEPTH {
            return None;
        }
        depth += 1;
        current = a;
    }
    if depth == 0 {
        return None;
    }
    let mut shape = match source_result_kind(current)? {
        SourceResultKind::Nat => fln::ClosedValueShape::Nat,
        SourceResultKind::String => fln::ClosedValueShape::String,
        SourceResultKind::Bool => fln::ClosedValueShape::Bool,
    };
    for _ in 0..depth {
        shape = fln::ClosedValueShape::List(Box::new(shape));
    }
    Some(shape)
}

fn source_shaped_value(value: fln::ClosedShapedValue) -> SourceFinalValue {
    match value {
        fln::ClosedShapedValue::Nat(digits) => SourceFinalValue::Nat(digits),
        fln::ClosedShapedValue::String(text) => SourceFinalValue::String(text),
        fln::ClosedShapedValue::Bool(value) => SourceFinalValue::Bool(value),
        fln::ClosedShapedValue::List(items) => {
            SourceFinalValue::List(items.into_iter().map(source_shaped_value).collect())
        }
    }
}

fn closed_source_cli_value(
    runtime_type: &fln::Expr,
    exit: &fln::VmExit,
) -> Result<Option<SourceFinalValue>, SourceValueProjectionError> {
    if let Some(value) = fln::closed_float_value(runtime_type, exit)? {
        return Ok(Some(SourceFinalValue::Float(value)));
    }
    if let Some(shape) = source_list_shape(runtime_type) {
        return fln::closed_vm_shaped_value(exit, &shape, MAX_SOURCE_LIST_NODES)
            .map(|value| Some(source_shaped_value(value)))
            .map_err(SourceValueProjectionError::Shaped);
    }
    let Some(declared) = source_result_kind(runtime_type) else {
        return Ok(None);
    };
    let Some(value) = fln::closed_vm_value(exit)? else {
        return Ok(None);
    };
    project_source_closed_value(declared, value).map(Some)
}

fn project_source_closed_value(
    declared: SourceResultKind,
    value: fln::ClosedVmValue,
) -> Result<SourceFinalValue, SourceValueProjectionError> {
    match (declared, value) {
        (SourceResultKind::Nat, fln::ClosedVmValue::Scalar(value)) => {
            Ok(SourceFinalValue::Nat(value.to_string()))
        }
        (SourceResultKind::Nat, fln::ClosedVmValue::NonnegativeMpz(value)) => {
            Ok(SourceFinalValue::Nat(value))
        }
        (SourceResultKind::String, fln::ClosedVmValue::String(value)) => {
            Ok(SourceFinalValue::String(value))
        }
        (SourceResultKind::Bool, fln::ClosedVmValue::Scalar(0)) => {
            Ok(SourceFinalValue::Bool(false))
        }
        (SourceResultKind::Bool, fln::ClosedVmValue::Scalar(1)) => Ok(SourceFinalValue::Bool(true)),
        (SourceResultKind::Bool, fln::ClosedVmValue::Scalar(value)) => {
            Err(SourceValueProjectionError::InvalidBoolScalar(value))
        }
        (declared, fln::ClosedVmValue::Scalar(_)) => {
            Err(SourceValueProjectionError::RepresentationMismatch {
                declared,
                runtime: "scalar",
            })
        }
        (declared, fln::ClosedVmValue::NonnegativeMpz(_)) => {
            Err(SourceValueProjectionError::RepresentationMismatch {
                declared,
                runtime: "nonnegative mpz",
            })
        }
        (declared, fln::ClosedVmValue::String(_)) => {
            Err(SourceValueProjectionError::RepresentationMismatch {
                declared,
                runtime: "String",
            })
        }
    }
}

fn render_flbc_success(
    bytes: usize,
    returned: &fln::VmExit,
    sidecar: Option<&fln::FlbcProductSidecarV1>,
    json: bool,
) -> MultiplexerOutput {
    let value = match closed_cli_value(returned) {
        Ok(value) => value,
        Err(error) => {
            return flbc_failure("internal-fault", &error.to_string(), false, None, json, 4);
        }
    };
    let fln::VmExit::Returned(returned) = returned else {
        return flbc_failure(
            "internal-fault",
            "non-returning VM exit reached the FLBC success renderer",
            false,
            None,
            json,
            4,
        );
    };
    let kind = vm_value_kind_name(fln::vm_value_kind(&returned.value));
    let usage = (
        returned.usage.steps,
        returned.usage.system_polls,
        returned.usage.peak_stack_depth,
    );
    let stdout = if json {
        let value = value
            .as_ref()
            .map(SourceFinalValue::json)
            .unwrap_or_else(|| "null".to_owned());
        let sidecar = sidecar.map_or_else(
            || "null".to_owned(),
            |sidecar| {
                format!(
                    concat!(
                        "{{\"verified\":true,\"mode\":\"sound\",",
                        "\"profile\":\"standard\",\"closureRoot\":{},",
                        "\"productRoot\":{}}}"
                    ),
                    json_string(&root_hex(sidecar.closure_root())),
                    json_string(&root_hex(sidecar.product_root())),
                )
            },
        );
        format!(
            concat!(
                "{{\"schema\":{},\"outcome\":\"complete\",\"authority\":true,",
                "\"artifactBytes\":{},\"returnKind\":{},\"returnValue\":{},",
                "\"sidecar\":{},",
                "\"execution\":{{\"steps\":{},\"systemPolls\":{},",
                "\"peakStackDepth\":{}}}}}\n"
            ),
            json_string(FLBC_RUN_SCHEMA),
            bytes,
            json_string(&kind),
            value,
            sidecar,
            usage.0,
            usage.1,
            usage.2,
        )
    } else {
        let value = value
            .as_ref()
            .map(ToString::to_string)
            .unwrap_or_else(|| "not a closed scalar or String".to_owned());
        let sidecar = sidecar.map_or_else(String::new, |sidecar| {
            format!(
                concat!(
                    "sidecar: verified sound/standard\n",
                    "closure root: {}\n",
                    "product root: {}\n"
                ),
                root_hex(sidecar.closure_root()),
                root_hex(sidecar.product_root()),
            )
        });
        format!(
            concat!(
                "canonical FLBC execution: complete\n",
                "artifact bytes: {}\n",
                "return kind: {}\n",
                "return value: {}\n",
                "{}",
                "execution: {} steps, {} system polls, peak stack {}\n"
            ),
            bytes, kind, value, sidecar, usage.0, usage.1, usage.2,
        )
    };
    MultiplexerOutput::success(stdout)
}

fn flbc_failure(
    class: &'static str,
    detail: &str,
    authority: bool,
    usage: Option<(u64, u64, u64)>,
    json: bool,
    exit_code: u8,
) -> MultiplexerOutput {
    let detail = BoundedText::new(detail.to_owned());
    let stderr = if json {
        let usage = usage
            .map(|(steps, polls, peak)| {
                format!("{{\"steps\":{steps},\"systemPolls\":{polls},\"peakStackDepth\":{peak}}}")
            })
            .unwrap_or_else(|| "null".to_owned());
        format!(
            concat!(
                "{{\"schema\":{},\"outcome\":\"error\",\"authority\":{},",
                "\"class\":{},\"detail\":{},\"detailTruncated\":{},",
                "\"execution\":{}}}\n"
            ),
            json_string(FLBC_RUN_SCHEMA),
            authority,
            json_string(class),
            json_string(detail.text()),
            detail.truncated(),
            usage,
        )
    } else {
        let usage = usage
            .map(|(steps, polls, peak)| {
                format!("\nexecution: {steps} steps, {polls} system polls, peak stack {peak}")
            })
            .unwrap_or_default();
        let truncation = if detail.truncated() {
            format!("\n[detail truncated after {} bytes]", BoundedText::LIMIT)
        } else {
            String::new()
        };
        format!(
            "fln flbc run: {class}: {}{usage}{truncation}\n",
            detail.text()
        )
    };
    MultiplexerOutput::failure(stderr, exit_code)
}

fn execute_flbc_bytes_with_sidecar(
    bytes: &[u8],
    max_bytes: usize,
    sidecar: Option<&fln::FlbcProductSidecarV1>,
    json: bool,
    vm_limits: fln::VmExecutionLimits,
) -> MultiplexerOutput {
    stdout_capture::json(json, FLBC_RUN_SCHEMA, || {
        execute_flbc_bytes_with_sidecar_uncaptured(bytes, max_bytes, sidecar, json, vm_limits)
    })
}

fn execute_flbc_bytes_with_sidecar_uncaptured(
    bytes: &[u8],
    max_bytes: usize,
    sidecar: Option<&fln::FlbcProductSidecarV1>,
    json: bool,
    vm_limits: fln::VmExecutionLimits,
) -> MultiplexerOutput {
    let mut limits = fln::FlbcExecutionLimits::default();
    limits.codec.max_artifact_bytes = max_bytes;
    // A replayed artifact is the same user program `fln run` executed, so it
    // gets the same VM budget; otherwise a run could emit what replay refuses.
    limits.vm = vm_limits;
    let outcome = match fln::execute_flbc_artifact(bytes, &fln::KVMap::new(), limits) {
        Ok(outcome) => outcome,
        Err(error) => {
            let (class, authority, exit_code) = match error {
                fln::CodecError::ResourceLimit { .. }
                | fln::CodecError::AllocationFailure { .. } => ("resource", false, 3),
                _ => ("codec", true, 1),
            };
            return flbc_failure(class, &error.to_string(), authority, None, json, exit_code);
        }
    };
    match outcome {
        fln::Outcome::Complete(exit @ fln::VmExit::Returned(_)) => {
            render_flbc_success(bytes.len(), &exit, sidecar, json)
        }
        fln::Outcome::Complete(fln::VmExit::Panicked { message, usage }) => flbc_failure(
            "program-panic",
            &message,
            true,
            Some((usage.steps, usage.system_polls, usage.peak_stack_depth)),
            json,
            1,
        ),
        fln::Outcome::Complete(fln::VmExit::Refused { refusal, usage }) => flbc_failure(
            "vm-refusal",
            &refusal.to_string(),
            true,
            Some((usage.steps, usage.system_polls, usage.peak_stack_depth)),
            json,
            1,
        ),
        fln::Outcome::Inconclusive(inconclusive) => flbc_failure(
            "inconclusive",
            &format!("{inconclusive:?}"),
            false,
            None,
            json,
            3,
        ),
        fln::Outcome::InternalFault(fault) => flbc_failure(
            "internal-fault",
            &format!("{fault:?}"),
            false,
            None,
            json,
            4,
        ),
    }
}

#[cfg(test)]
fn execute_flbc_bytes(bytes: &[u8], max_bytes: usize, json: bool) -> MultiplexerOutput {
    execute_flbc_bytes_with_sidecar(
        bytes,
        max_bytes,
        None,
        json,
        fln::VmExecutionLimits::user_program(),
    )
}

fn current_toolchain_image_path() -> Result<PathBuf, BoundedReadFailure> {
    // The v1 producer is registered only for Linux. `/proc/self/exe` keeps the
    // executing inode open even if the pathname returned by `current_exe` is
    // replaced concurrently, so the sidecar binds the producer that is actually
    // running rather than whatever later appeared at the same filesystem name.
    #[cfg(target_os = "linux")]
    let path = PathBuf::from("/proc/self/exe");
    #[cfg(not(target_os = "linux"))]
    let path = std::env::current_exe().map_err(|error| BoundedReadFailure::Input {
        subject: "current toolchain image",
        detail: error.to_string(),
    })?;
    Ok(path)
}

fn read_current_toolchain_image() -> Result<Vec<u8>, BoundedReadFailure> {
    read_bounded(
        &current_toolchain_image_path()?,
        TOOLCHAIN_IMAGE_MAX_BYTES,
        "current toolchain image",
    )
}

fn run_flbc(
    path: &Path,
    max_bytes: usize,
    sidecar_path: Option<&Path>,
    json: bool,
    vm_limits: fln::VmExecutionLimits,
) -> MultiplexerOutput {
    let bytes = match read_bounded(path, max_bytes, "FLBC artifact") {
        Ok(bytes) => bytes,
        Err(error) => {
            let class = error.class();
            return flbc_failure(
                class,
                &error.to_string(),
                false,
                None,
                json,
                if class == "resource" { 3 } else { 1 },
            );
        }
    };
    let verified_sidecar = if let Some(sidecar_path) = sidecar_path {
        let sidecar_bytes = match read_bounded(
            sidecar_path,
            PRODUCT_SIDECAR_MAX_BYTES,
            "FLBC product sidecar",
        ) {
            Ok(bytes) => bytes,
            Err(error) => {
                let class = error.class();
                return flbc_failure(
                    class,
                    &error.to_string(),
                    false,
                    None,
                    json,
                    if class == "resource" { 3 } else { 1 },
                );
            }
        };
        let toolchain_image = match read_current_toolchain_image() {
            Ok(bytes) => bytes,
            Err(error) => {
                return flbc_failure("internal-fault", &error.to_string(), false, None, json, 4);
            }
        };
        match fln::verify_source_run_flbc_sidecar(&sidecar_bytes, &bytes, &toolchain_image) {
            Ok(sidecar) => Some(sidecar),
            Err(error) => {
                return flbc_failure("sidecar", &error.to_string(), true, None, json, 1);
            }
        }
    } else {
        None
    };
    execute_flbc_bytes_with_sidecar(
        &bytes,
        max_bytes,
        verified_sidecar.as_ref(),
        json,
        vm_limits,
    )
}

fn render_olean_human(bytes: usize, decoded: &fln::DecodedOlean, constants: bool) -> String {
    let mut out = format!(
        concat!(
            "pinned .olean audit: complete\n",
            "bytes: {}\n",
            "format version: {}\n",
            "lean version: {}\n",
            "reference commit: {}\n",
            "flags: 0x{:02x}\n",
            "base address: {}\n",
            "module: {}\n",
            "imports: {}\n",
            "constants: {}\n",
            "extension blocks: {}\n",
            "reachable objects: {}\n"
        ),
        bytes,
        decoded.header.version,
        decoded.header.lean_version,
        decoded.header.githash,
        decoded.header.flags,
        decoded.header.base_addr,
        decoded.module.is_module,
        decoded.module.imports.len(),
        decoded.constants.len(),
        decoded.module.extensions.len(),
        decoded.walk.objects,
    );
    if constants {
        out.push_str(&render_constant_sketch(decoded));
    }
    out
}

/// Bounded per-constant diagnostic sketch (`olean inspect --constants`).
///
/// Human-mode only. Renders the declaration order the checker council walks,
/// which is the order `fln check-olean` reports batch indices against, with a
/// depth-and-width-bounded term sketch per constant so admission halts can be
/// diagnosed without another tool.
const CONSTANT_SKETCH_ROWS: usize = 4096;
const CONSTANT_SKETCH_TERM_BYTES: usize = 700;

fn constant_kind_label(info: &fln::ConstantInfo) -> &'static str {
    match info {
        fln::ConstantInfo::Axiom(_) => "axiom",
        fln::ConstantInfo::Defn(_) => "def",
        fln::ConstantInfo::Thm(_) => "thm",
        fln::ConstantInfo::Opaque(_) => "opaque",
        fln::ConstantInfo::Quot(_) => "quot",
        fln::ConstantInfo::Induct(_) => "inductive",
        fln::ConstantInfo::Ctor(_) => "ctor",
        fln::ConstantInfo::Rec(_) => "rec",
    }
}

fn sketch_level(level: &fln::Level, budget: &mut usize, out: &mut String) {
    if *budget == 0 || out.len() > CONSTANT_SKETCH_TERM_BYTES {
        out.push('…');
        return;
    }
    *budget -= 1;
    match level.view() {
        LevelView::Zero => out.push('0'),
        LevelView::Succ(inner) => {
            out.push_str("succ(");
            sketch_level(inner, budget, out);
            out.push(')');
        }
        LevelView::Max(lhs, rhs) => {
            out.push_str("max(");
            sketch_level(lhs, budget, out);
            out.push(',');
            sketch_level(rhs, budget, out);
            out.push(')');
        }
        LevelView::IMax(lhs, rhs) => {
            out.push_str("imax(");
            sketch_level(lhs, budget, out);
            out.push(',');
            sketch_level(rhs, budget, out);
            out.push(')');
        }
        LevelView::Param(name) => out.push_str(&name.to_display_string()),
        LevelView::MVar(_) => out.push_str("?mvar"),
    }
}

fn sketch_expr(expr: &fln::Expr, budget: &mut usize, out: &mut String) {
    if *budget == 0 || out.len() > CONSTANT_SKETCH_TERM_BYTES {
        out.push('…');
        return;
    }
    *budget -= 1;
    match expr.node() {
        fln::ExprNode::BVar { idx } => {
            out.push('#');
            out.push_str(&idx.to_string());
        }
        fln::ExprNode::Sort { level } => {
            out.push_str("Sort{");
            sketch_level(level, budget, out);
            out.push('}');
        }
        fln::ExprNode::Const { name, levels } => {
            out.push_str(&name.to_display_string());
            if !levels.is_empty() {
                out.push_str("@{");
                for (index, level) in levels.iter().enumerate() {
                    if index != 0 {
                        out.push(',');
                    }
                    if *budget == 0 || out.len() > CONSTANT_SKETCH_TERM_BYTES {
                        out.push('…');
                        break;
                    }
                    sketch_level(level, budget, out);
                }
                out.push('}');
            }
        }
        fln::ExprNode::App { f, a } => {
            out.push('(');
            sketch_expr(f, budget, out);
            out.push(' ');
            sketch_expr(a, budget, out);
            out.push(')');
        }
        fln::ExprNode::Lam {
            binder_info,
            binder_type,
            body,
            ..
        } => {
            out.push_str("(λ");
            out.push_str(style_marker(binder_info));
            out.push('#');
            sketch_expr(binder_type, budget, out);
            out.push_str(", ");
            sketch_expr(body, budget, out);
            out.push(')');
        }
        fln::ExprNode::ForallE {
            binder_info,
            binder_type,
            body,
            ..
        } => {
            out.push_str("(Π");
            out.push_str(style_marker(binder_info));
            out.push('#');
            sketch_expr(binder_type, budget, out);
            out.push_str(", ");
            sketch_expr(body, budget, out);
            out.push(')');
        }
        fln::ExprNode::LetE { body, .. } => {
            out.push_str("(let ");
            sketch_expr(body, budget, out);
            out.push(')');
        }
        fln::ExprNode::MData { expr, .. } | fln::ExprNode::Proj { expr, .. } => {
            sketch_expr(expr, budget, out)
        }
        _ => out.push('…'),
    }
}

fn render_constant_sketch(decoded: &fln::DecodedOlean) -> String {
    let mut out = String::new();
    let rendered = decoded.constants.len().min(CONSTANT_SKETCH_ROWS);
    out.push_str(&format!(
        "constant order (first {rendered} of {}):\n",
        decoded.constants.len()
    ));
    for (index, info) in decoded
        .constants
        .iter()
        .enumerate()
        .take(CONSTANT_SKETCH_ROWS)
    {
        let val = info.constant_val();
        let mut term = String::new();
        let mut budget = 64usize;
        sketch_expr(&val.type_, &mut budget, &mut term);
        let truncated = if term.len() > CONSTANT_SKETCH_TERM_BYTES {
            let mut end = CONSTANT_SKETCH_TERM_BYTES;
            while !term.is_char_boundary(end) {
                end -= 1;
            }
            term.truncate(end);
            "…"
        } else {
            ""
        };

        out.push_str(&format!(
            "[{index}] {} {} levels={:?} : {term}{truncated}\n",
            constant_kind_label(info),
            val.name.to_display_string(),
            val.level_params
                .iter()
                .map(|level| level.to_display_string())
                .collect::<Vec<_>>(),
        ));
    }
    if decoded.constants.len() > CONSTANT_SKETCH_ROWS {
        out.push_str(&format!(
            "[…] {} more constants omitted\n",
            decoded.constants.len() - CONSTANT_SKETCH_ROWS
        ));
    }
    out
}

fn style_marker(info: &fln::BinderInfo) -> &'static str {
    match info {
        fln::BinderInfo::Default => "",
        fln::BinderInfo::Implicit => "i",
        fln::BinderInfo::StrictImplicit => "s",
        fln::BinderInfo::InstImplicit => "e",
    }
}

fn render_olean_json(bytes: usize, decoded: &fln::DecodedOlean) -> String {
    format!(
        concat!(
            "{{\"schema\":{},\"outcome\":\"complete\",\"bytes\":{},",
            "\"header\":{{\"version\":{},\"leanVersion\":{},\"githash\":{},",
            "\"flags\":{},\"baseAddress\":{}}},",
            "\"module\":{{\"isModule\":{},\"imports\":{},\"constantNames\":{},",
            "\"constants\":{},\"decodedConstants\":{},\"extraConstantNames\":{},",
            "\"extensionBlocks\":{}}},",
            "\"walk\":{{\"objects\":{},\"constructors\":{},\"arrays\":{},",
            "\"scalarArrays\":{},\"strings\":{},\"bigIntegers\":{},",
            "\"thunks\":{},\"tasks\":{},\"references\":{},\"scalarReferences\":{}}}}}\n"
        ),
        json_string(OLEAN_INSPECT_SCHEMA),
        bytes,
        decoded.header.version,
        json_string(&decoded.header.lean_version),
        json_string(&decoded.header.githash),
        decoded.header.flags,
        decoded.header.base_addr,
        decoded.module.is_module,
        decoded.module.imports.len(),
        decoded.module.const_names.len(),
        decoded.module.constants,
        decoded.constants.len(),
        decoded.module.extra_const_names,
        decoded.module.extensions.len(),
        decoded.walk.objects,
        decoded.walk.ctors,
        decoded.walk.arrays,
        decoded.walk.scalar_arrays,
        decoded.walk.strings,
        decoded.walk.mpz,
        decoded.walk.thunks,
        decoded.walk.tasks,
        decoded.walk.refs,
        decoded.walk.scalar_refs,
    )
}

fn inspect_olean_bytes(
    bytes: &[u8],
    max_bytes: usize,
    json: bool,
    constants: bool,
) -> MultiplexerOutput {
    match fln::decode_olean_artifact(bytes, fln::OleanDecodeLimits::new(max_bytes)) {
        Ok(decoded) => MultiplexerOutput::success(if json {
            render_olean_json(bytes.len(), &decoded)
        } else {
            render_olean_human(bytes.len(), &decoded, constants)
        }),
        Err(error) => inspect_failure(OleanInspectFailure::Decode(error), json),
    }
}

fn inspect_failure(error: OleanInspectFailure, json: bool) -> MultiplexerOutput {
    let detail = error.to_string();
    let class = error.class();
    let stderr = if json {
        format!(
            "{{\"schema\":{},\"outcome\":\"error\",\"class\":{},\"detail\":{}}}\n",
            json_string(OLEAN_INSPECT_SCHEMA),
            json_string(class),
            json_string(&detail),
        )
    } else {
        format!("fln olean inspect: {detail}\n")
    };
    let exit_code = if matches!(class, "resource" | "inconclusive") {
        3
    } else {
        1
    };
    MultiplexerOutput::failure(stderr, exit_code)
}

fn inspect_olean(path: &Path, max_bytes: usize, json: bool, constants: bool) -> MultiplexerOutput {
    match read_bounded(path, max_bytes, ".olean artifact") {
        Ok(bytes) => inspect_olean_bytes(&bytes, max_bytes, json, constants),
        Err(error) => inspect_failure(OleanInspectFailure::Read(error), json),
    }
}

#[derive(Debug)]
enum IleanInspectFailure {
    Read(BoundedReadFailure),
    Codec {
        phase: &'static str,
        error: fln::IleanError,
    },
}

impl IleanInspectFailure {
    const fn class(&self) -> &'static str {
        match self {
            Self::Read(error) => error.class(),
            Self::Codec {
                error: fln::IleanError::Budget { .. },
                ..
            } => "resource",
            Self::Codec { .. } => "codec",
        }
    }
}

impl fmt::Display for IleanInspectFailure {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Read(error) => error.fmt(formatter),
            Self::Codec { phase, error } => write!(formatter, "{phase}: {error}"),
        }
    }
}

fn ilean_inspect_failure(error: IleanInspectFailure, json: bool) -> MultiplexerOutput {
    let class = error.class();
    let detail = BoundedText::new(error.to_string());
    let stderr = if json {
        format!(
            concat!(
                "{{\"schema\":{},\"outcome\":\"error\",\"authority\":false,",
                "\"class\":{},\"detail\":{},\"detailTruncated\":{}}}\n"
            ),
            json_string(ILEAN_INSPECT_SCHEMA),
            json_string(class),
            json_string(detail.text()),
            detail.truncated(),
        )
    } else {
        format!("fln ilean inspect: {class}: {}\n", detail.text())
    };
    MultiplexerOutput::failure(stderr, if class == "resource" { 3 } else { 1 })
}

fn inspect_ilean_bytes(bytes: &[u8], max_bytes: usize, json: bool) -> MultiplexerOutput {
    let budget = fln::IleanBudget {
        max_bytes,
        ..fln::IleanBudget::default()
    };
    let decoded = match fln::decode_ilean(bytes, budget) {
        Ok(decoded) => decoded,
        Err(error) => {
            return ilean_inspect_failure(
                IleanInspectFailure::Codec {
                    phase: "decode",
                    error,
                },
                json,
            );
        }
    };
    let canonical = match fln::encode_ilean(&decoded, budget) {
        Ok(canonical) => canonical,
        Err(error) => {
            return ilean_inspect_failure(
                IleanInspectFailure::Codec {
                    phase: "canonical re-encode",
                    error,
                },
                json,
            );
        }
    };
    let module = BoundedText::new(decoded.module.clone());
    let byte_identity = canonical == bytes;
    let stdout = if json {
        format!(
            concat!(
                "{{\"schema\":{},\"outcome\":\"complete\",\"authority\":false,",
                "\"bytes\":{},\"canonicalBytes\":{},\"byteIdentity\":{},",
                "\"version\":{},\"module\":{},\"moduleTruncated\":{},",
                "\"directImports\":{},\"references\":{},\"declarations\":{}}}\n"
            ),
            json_string(ILEAN_INSPECT_SCHEMA),
            bytes.len(),
            canonical.len(),
            byte_identity,
            decoded.version,
            json_string(module.text()),
            module.truncated(),
            decoded.direct_imports.len(),
            decoded.references.len(),
            decoded.decls.len(),
        )
    } else {
        format!(
            concat!(
                "pinned .ilean audit: complete\n",
                "authority: no\n",
                "bytes: {}\n",
                "canonical bytes: {}\n",
                "byte identity: {}\n",
                "format version: {}\n",
                "module: {}{}\n",
                "direct imports: {}\n",
                "references: {}\n",
                "declarations: {}\n"
            ),
            bytes.len(),
            canonical.len(),
            if byte_identity { "exact" } else { "different" },
            decoded.version,
            module.text(),
            if module.truncated() {
                " [truncated]"
            } else {
                ""
            },
            decoded.direct_imports.len(),
            decoded.references.len(),
            decoded.decls.len(),
        )
    };
    MultiplexerOutput::success(stdout)
}

fn inspect_ilean(path: &Path, max_bytes: usize, json: bool) -> MultiplexerOutput {
    match read_bounded(path, max_bytes, ".ilean artifact") {
        Ok(bytes) => inspect_ilean_bytes(&bytes, max_bytes, json),
        Err(error) => ilean_inspect_failure(IleanInspectFailure::Read(error), json),
    }
}

#[derive(Debug)]
enum IrInspectFailure {
    Read(BoundedReadFailure),
    Artifact(fln::IrArtifactError),
}

impl IrInspectFailure {
    fn class(&self) -> &'static str {
        match self {
            Self::Read(error) => error.class(),
            Self::Artifact(error) if error.is_resource() => "resource",
            Self::Artifact(_) => "codec",
        }
    }
}

impl fmt::Display for IrInspectFailure {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Read(error) => error.fmt(formatter),
            Self::Artifact(error) => error.fmt(formatter),
        }
    }
}

fn ir_inspect_failure(error: IrInspectFailure, json: bool) -> MultiplexerOutput {
    let class = error.class();
    let detail = BoundedText::new(error.to_string());
    let stderr = if json {
        format!(
            concat!(
                "{{\"schema\":{},\"outcome\":\"error\",\"authority\":false,",
                "\"class\":{},\"detail\":{},\"detailTruncated\":{}}}\n"
            ),
            json_string(IR_INSPECT_SCHEMA),
            json_string(class),
            json_string(detail.text()),
            detail.truncated(),
        )
    } else {
        format!("fln ir inspect: {class}: {}\n", detail.text())
    };
    MultiplexerOutput::failure(stderr, if class == "resource" { 3 } else { 1 })
}

/// The first [`IR_INSPECT_LISTED_NAMES`] of `names` as a JSON array, and how
/// many were left out.
fn ir_name_list<'a>(names: impl ExactSizeIterator<Item = &'a fln::Name>) -> (String, usize) {
    let total = names.len();
    let shown: Vec<String> = names
        .take(IR_INSPECT_LISTED_NAMES)
        .map(|name| json_string(&name.to_display_string()))
        .collect();
    (
        format!("[{}]", shown.join(",")),
        total.saturating_sub(IR_INSPECT_LISTED_NAMES),
    )
}

#[cfg(test)]
fn inspect_ir_bytes(
    bytes: &[u8],
    max_bytes: usize,
    json: bool,
    declarations: bool,
) -> MultiplexerOutput {
    inspect_ir_bytes_with_sig(bytes, None, max_bytes, json, declarations)
}

fn inspect_ir_bytes_with_sig(
    bytes: &[u8],
    sig: Option<&[u8]>,
    max_bytes: usize,
    json: bool,
    declarations: bool,
) -> MultiplexerOutput {
    use fln::IrDecl;
    let module = match fln::imported_ir::decode_ir_artifact_with_sig(bytes, sig, max_bytes) {
        Ok(module) => module,
        Err(error) => return ir_inspect_failure(IrInspectFailure::Artifact(error), json),
    };

    let declared: BTreeSet<&fln::Name> = module.decls.iter().map(IrDecl::name).collect();
    let externs: Vec<&fln::Name> = module
        .decls
        .iter()
        .filter(|decl| matches!(decl, IrDecl::Extern { .. }))
        .map(IrDecl::name)
        .collect();
    let mut edges = 0usize;
    let mut targets: BTreeSet<&fln::Name> = BTreeSet::new();
    for decl in &module.decls {
        let callees = decl.callees();
        edges += callees.len();
        targets.extend(callees);
    }
    let outside: Vec<&fln::Name> = targets
        .iter()
        .copied()
        .filter(|target| !declared.contains(target))
        .collect();
    let functions = module.decls.len() - externs.len();

    let stdout = if json {
        let (extern_names, externs_omitted) = ir_name_list(externs.iter().copied());
        let (outside_names, outside_omitted) = ir_name_list(outside.iter().copied());
        let (other_tables, tables_omitted) = ir_name_list(module.uninterpreted.iter());
        let listing = if declarations {
            let (names, omitted) = ir_name_list(module.decls.iter().map(IrDecl::name));
            let keys = module
                .decls
                .iter()
                .take(IR_INSPECT_LISTED_NAMES)
                .map(|decl| {
                    imported_ir::declaration_key(decl.name())
                        .map_or_else(|| "null".to_owned(), |key| json_string(&key))
                })
                .collect::<Vec<_>>()
                .join(",");
            format!(
                ",\"declarationNames\":{names},\"declarationNamesOmitted\":{omitted},\"declarationKeys\":[{keys}]"
            )
        } else {
            String::new()
        };
        format!(
            concat!(
                "{{\"schema\":{},\"outcome\":\"complete\",\"authority\":false,",
                "\"bytes\":{},\"declarations\":{},\"functions\":{},\"externs\":{},",
                "\"directCallEdges\":{},\"distinctCallTargets\":{},",
                "\"targetsDeclaredElsewhere\":{},",
                "\"externNames\":{},\"externNamesOmitted\":{},",
                "\"targetsDeclaredElsewhereNames\":{},\"targetsDeclaredElsewhereOmitted\":{},",
                "\"tablesNotRead\":{},\"tablesNotReadOmitted\":{}{}}}\n"
            ),
            json_string(IR_INSPECT_SCHEMA),
            bytes.len(),
            module.decls.len(),
            functions,
            externs.len(),
            edges,
            targets.len(),
            outside.len(),
            extern_names,
            externs_omitted,
            outside_names,
            outside_omitted,
            other_tables,
            tables_omitted,
            listing,
        )
    } else {
        let mut out = format!(
            concat!(
                "pinned .ir audit: complete\n",
                "authority: no\n",
                "bytes: {}\n",
                "declarations: {}\n",
                "functions: {}\n",
                "externs: {}\n",
                "direct call edges: {}\n",
                "distinct call targets: {}\n",
                "targets declared elsewhere: {}\n",
            ),
            bytes.len(),
            module.decls.len(),
            functions,
            externs.len(),
            edges,
            targets.len(),
            outside.len(),
        );
        let mut group = |label: &str, names: &mut dyn ExactSizeIterator<Item = &fln::Name>| {
            let total = names.len();
            for name in names.take(IR_INSPECT_LISTED_NAMES) {
                out.push_str(label);
                out.push_str(BoundedText::new(name.to_display_string()).text());
                out.push('\n');
            }
            if total > IR_INSPECT_LISTED_NAMES {
                out.push_str(&format!(
                    "{label}[{} more not listed]\n",
                    total - IR_INSPECT_LISTED_NAMES
                ));
            }
        };
        group("extern: ", &mut externs.iter().copied());
        group("table not read: ", &mut module.uninterpreted.iter());
        if declarations {
            group("declaration: ", &mut module.decls.iter().map(IrDecl::name));
        }
        out
    };
    MultiplexerOutput::success(stdout)
}

fn inspect_ir(path: &Path, max_bytes: usize, json: bool, declarations: bool) -> MultiplexerOutput {
    let bytes = match read_bounded(path, max_bytes, ".ir artifact") {
        Ok(bytes) => bytes,
        Err(error) => return ir_inspect_failure(IrInspectFailure::Read(error), json),
    };
    let mut sig_os = path.as_os_str().to_os_string();
    sig_os.push(".sig");
    let sig_path = PathBuf::from(sig_os);
    let sig = match std::fs::symlink_metadata(&sig_path) {
        Ok(metadata) if metadata.is_file() => {
            let mut total = bytes.len();
            match read_bounded_cumulative(&sig_path, &mut total, max_bytes, ".ir.sig artifact") {
                Ok(sig) => Some(sig),
                Err(error) => return ir_inspect_failure(IrInspectFailure::Read(error), json),
            }
        }
        Ok(_) => {
            return ir_inspect_failure(
                IrInspectFailure::Read(BoundedReadFailure::Input {
                    subject: ".ir.sig artifact",
                    detail: format!("{} is not a regular file", sig_path.display()),
                }),
                json,
            );
        }
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => None,
        Err(error) => {
            return ir_inspect_failure(
                IrInspectFailure::Read(BoundedReadFailure::Input {
                    subject: ".ir.sig artifact",
                    detail: format!("cannot inspect {}: {error}", sig_path.display()),
                }),
                json,
            );
        }
    };
    inspect_ir_bytes_with_sig(&bytes, sig.as_deref(), max_bytes, json, declarations)
}

#[derive(Debug)]
enum VerifyCapsuleFailure {
    Read(BoundedReadFailure),
    Refusal(String),
    Resource(String),
    Internal(String),
    IncompleteTransport(CartridgeTransportStateV1),
    Corrupt(String),
}

impl VerifyCapsuleFailure {
    fn class(&self) -> &'static str {
        match self {
            Self::Read(err) => err.class(),
            Self::Resource(_) => "resource",
            Self::Internal(_) => "internal_fault",
            Self::Refusal(_) => "refusal",
            Self::IncompleteTransport(_) => "incomplete_transport",
            Self::Corrupt(_) => "corruption",
        }
    }
}

impl fmt::Display for VerifyCapsuleFailure {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Read(err) => err.fmt(formatter),
            Self::Refusal(msg) => write!(formatter, "capsule refusal: {msg}"),
            Self::Resource(msg) => write!(formatter, "resource limit exceeded: {msg}"),
            Self::Internal(msg) => write!(formatter, "internal fault: {msg}"),
            Self::IncompleteTransport(state) => write!(
                formatter,
                "transport state {state:?} is incomplete; sealed or complete capsule required"
            ),
            Self::Corrupt(msg) => write!(formatter, "corrupt capsule: {msg}"),
        }
    }
}

fn verify_capsule_failure(error: VerifyCapsuleFailure, json: bool) -> MultiplexerOutput {
    let class = error.class();
    let detail = BoundedText::new(error.to_string());
    let stderr = if json {
        format!(
            concat!(
                "{{\"schema\":{},\"outcome\":\"error\",\"authority\":false,",
                "\"class\":{},\"detail\":{},\"detailTruncated\":{}}}\n"
            ),
            json_string(VERIFY_CAPSULE_SCHEMA),
            json_string(class),
            json_string(detail.text()),
            detail.truncated(),
        )
    } else {
        format!("fln verify-capsule: {class}: {}\n", detail.text())
    };
    let exit_code = match class {
        "resource" => 3,
        "internal_fault" => 4,
        _ => 1,
    };
    MultiplexerOutput::failure(stderr, exit_code)
}

fn verify_capsule_bytes(
    path: &Path,
    bytes: &[u8],
    max_bytes: usize,
    json: bool,
) -> MultiplexerOutput {
    let max_nodes = 4 * 1024 * 1024;
    let budgets = CartridgeDecodeBudgetsV1 {
        archive: DecodeBudget::new(bytes.len() as u64, max_nodes),
        manifest: DecodeBudget::new(bytes.len() as u64, max_nodes),
    };
    let archive = match CartridgeArchiveV1::from_canonical_bytes_budgeted(bytes, budgets) {
        fln::Outcome::Complete(Ok(archive)) => archive,
        fln::Outcome::Complete(Err(refusal)) => {
            return verify_capsule_failure(
                VerifyCapsuleFailure::Refusal(format!("{refusal:?}")),
                json,
            );
        }
        fln::Outcome::Inconclusive(inc) => {
            return verify_capsule_failure(
                VerifyCapsuleFailure::Resource(format!("{inc:?}")),
                json,
            );
        }
        fln::Outcome::InternalFault(fault) => {
            return verify_capsule_failure(
                VerifyCapsuleFailure::Internal(format!("{fault:?}")),
                json,
            );
        }
    };

    let state = archive.transport_state();
    if !matches!(
        state,
        CartridgeTransportStateV1::Complete | CartridgeTransportStateV1::Sealed { .. }
    ) {
        return verify_capsule_failure(VerifyCapsuleFailure::IncompleteTransport(state), json);
    }

    let index = match CartridgeIndexV1::from_canonical_bytes(bytes, budgets) {
        fln::Outcome::Complete(Ok(index)) => index,
        fln::Outcome::Complete(Err(refusal)) => {
            return verify_capsule_failure(
                VerifyCapsuleFailure::Refusal(format!("index decode: {refusal:?}")),
                json,
            );
        }
        fln::Outcome::Inconclusive(inc) => {
            return verify_capsule_failure(
                VerifyCapsuleFailure::Resource(format!("index decode: {inc:?}")),
                json,
            );
        }
        fln::Outcome::InternalFault(fault) => {
            return verify_capsule_failure(
                VerifyCapsuleFailure::Internal(format!("index decode: {fault:?}")),
                json,
            );
        }
    };

    let manifest_root = match archive.manifest_root() {
        Ok(root) => root,
        Err(refusal) => {
            return verify_capsule_failure(
                VerifyCapsuleFailure::Refusal(format!("manifest root: {refusal:?}")),
                json,
            );
        }
    };

    if index.manifest_root != manifest_root || index.chunks.len() != archive.frames.len() {
        return verify_capsule_failure(
            VerifyCapsuleFailure::Corrupt(
                "derived index does not match archive frames or manifest root".into(),
            ),
            json,
        );
    }

    for frame in &archive.frames {
        let indexed = match index.read_chunk(bytes, frame.id) {
            Ok(chunk) => chunk,
            Err(err) => {
                return verify_capsule_failure(
                    VerifyCapsuleFailure::Corrupt(format!("indexed chunk read: {err:?}")),
                    json,
                );
            }
        };
        if indexed != frame.bytes {
            return verify_capsule_failure(
                VerifyCapsuleFailure::Corrupt(
                    "chunk bytes mismatch between index and frame".into(),
                ),
                json,
            );
        }
    }

    let mut certificates_decoded = 0usize;
    let mut warm_cache_decoded = false;
    let mut objects_present = 0usize;

    for object in &archive.manifest.objects {
        let assembled = match archive.assemble_object(object.id, max_bytes as u64) {
            fln::Outcome::Complete(Ok(assembled)) => assembled,
            fln::Outcome::Complete(Err(refusal)) => {
                return verify_capsule_failure(
                    VerifyCapsuleFailure::Refusal(format!(
                        "assemble object {:?}: {refusal:?}",
                        object.kind
                    )),
                    json,
                );
            }
            fln::Outcome::Inconclusive(inc) => {
                return verify_capsule_failure(
                    VerifyCapsuleFailure::Resource(format!(
                        "assemble object {:?}: {inc:?}",
                        object.kind
                    )),
                    json,
                );
            }
            fln::Outcome::InternalFault(fault) => {
                return verify_capsule_failure(
                    VerifyCapsuleFailure::Internal(format!(
                        "assemble object {:?}: {fault:?}",
                        object.kind
                    )),
                    json,
                );
            }
        };

        if let Some(object_bytes) = assembled {
            objects_present += 1;
            if object.kind == CartridgeObjectKindV1::Certificate {
                match DeclarationCertificateV1::from_canonical_bytes_budgeted(
                    &object_bytes,
                    DecodeBudget::new(object_bytes.len() as u64, max_nodes),
                ) {
                    fln::Outcome::Complete(Ok(_cert)) => {
                        certificates_decoded += 1;
                    }
                    fln::Outcome::Complete(Err(refusal)) => {
                        return verify_capsule_failure(
                            VerifyCapsuleFailure::Refusal(format!(
                                "certificate codec: {refusal:?}"
                            )),
                            json,
                        );
                    }
                    fln::Outcome::Inconclusive(inc) => {
                        return verify_capsule_failure(
                            VerifyCapsuleFailure::Resource(format!("certificate decode: {inc:?}")),
                            json,
                        );
                    }
                    fln::Outcome::InternalFault(fault) => {
                        return verify_capsule_failure(
                            VerifyCapsuleFailure::Internal(format!(
                                "certificate decode: {fault:?}"
                            )),
                            json,
                        );
                    }
                }
            } else if object.kind == CartridgeObjectKindV1::WarmDefeqCache {
                match WarmDefeqCacheV1::from_canonical_bytes_budgeted(
                    &object_bytes,
                    DecodeBudget::new(object_bytes.len() as u64, max_nodes),
                ) {
                    fln::Outcome::Complete(Ok(_cache)) => {
                        warm_cache_decoded = true;
                    }
                    fln::Outcome::Complete(Err(refusal)) => {
                        return verify_capsule_failure(
                            VerifyCapsuleFailure::Refusal(format!("warm cache codec: {refusal:?}")),
                            json,
                        );
                    }
                    fln::Outcome::Inconclusive(inc) => {
                        return verify_capsule_failure(
                            VerifyCapsuleFailure::Resource(format!("warm cache decode: {inc:?}")),
                            json,
                        );
                    }
                    fln::Outcome::InternalFault(fault) => {
                        return verify_capsule_failure(
                            VerifyCapsuleFailure::Internal(format!("warm cache decode: {fault:?}")),
                            json,
                        );
                    }
                }
            }
        } else if object.requirement == ObjectRequirementV1::Required {
            return verify_capsule_failure(VerifyCapsuleFailure::IncompleteTransport(state), json);
        }
    }

    let archive_digest = match archive.archive_digest() {
        Ok(digest) => digest,
        Err(refusal) => {
            return verify_capsule_failure(
                VerifyCapsuleFailure::Refusal(format!("archive digest: {refusal:?}")),
                json,
            );
        }
    };

    let transport_state_str = match state {
        CartridgeTransportStateV1::Complete => "complete",
        CartridgeTransportStateV1::Sealed { .. } => "sealed",
        CartridgeTransportStateV1::Partial { .. } => "partial",
        CartridgeTransportStateV1::Thin => "thin",
    };

    if json {
        let stdout = format!(
            concat!(
                "{{\"schema\":{},\"outcome\":\"complete\",\"path\":{},",
                "\"status\":\"integrity_verified\",\"manifest_root\":{},\"archive_digest\":{},",
                "\"transport_state\":{},\"objects_present\":{},\"objects_declared\":{},",
                "\"chunk_count\":{},\"bytes\":{},\"certificates_decoded\":{},",
                "\"verification_method\":\"integrity_only\",",
                "\"declarations_verified\":0,\"certificate_replay\":\"not_implemented\",",
                "\"warm_cache_decoded\":{}}}\n"
            ),
            json_string(VERIFY_CAPSULE_SCHEMA),
            json_string(&path.display().to_string()),
            json_string(&manifest_root.to_hex()),
            json_string(&archive_digest.to_hex()),
            json_string(transport_state_str),
            objects_present,
            archive.manifest.objects.len(),
            archive.frames.len(),
            bytes.len(),
            certificates_decoded,
            warm_cache_decoded,
        );
        MultiplexerOutput::success(stdout)
    } else {
        let stdout = format!(
            concat!(
                "fln verify-capsule: integrity verified for capsule at {}\n",
                "  manifest root: {}\n",
                "  archive digest: {}\n",
                "  transport state: {}\n",
                "  objects: {} present ({} declared)\n",
                "  chunks: {}\n",
                "  bytes: {}\n",
                "  certificates decoded: {} (not replayed through a checker)\n",
                "  warm defeq cache: {}\n",
                "capsule integrity verification passed.\n"
            ),
            path.display(),
            manifest_root.to_hex(),
            archive_digest.to_hex(),
            transport_state_str,
            objects_present,
            archive.manifest.objects.len(),
            archive.frames.len(),
            bytes.len(),
            certificates_decoded,
            if warm_cache_decoded {
                "decoded"
            } else {
                "none"
            },
        );
        MultiplexerOutput::success(stdout)
    }
}

#[derive(Clone, Copy)]
enum OleanDiffChange {
    Added,
    Removed,
    Modified,
}

impl OleanDiffChange {
    const fn name(self) -> &'static str {
        match self {
            Self::Added => "added",
            Self::Removed => "removed",
            Self::Modified => "modified",
        }
    }
}

struct OleanDiffEntry {
    name: String,
    name_truncated: bool,
    change: OleanDiffChange,
    left_kinds: Vec<&'static str>,
    left_kinds_omitted: usize,
    right_kinds: Vec<&'static str>,
    right_kinds_omitted: usize,
}

struct OleanDiffSummary {
    byte_identity: bool,
    header_identity: bool,
    module_identity: bool,
    constant_sequence_identity: bool,
    left_bytes: usize,
    right_bytes: usize,
    left_constants: usize,
    right_constants: usize,
    added_constants: usize,
    removed_constants: usize,
    modified_names: usize,
    unchanged_constants: usize,
    changes: Vec<OleanDiffEntry>,
    omitted_changes: usize,
}

impl OleanDiffSummary {
    const fn semantic_identity(&self) -> bool {
        self.module_identity && self.constant_sequence_identity
    }
}

fn bounded_olean_name(name: &fln::Name) -> (String, bool) {
    let full = name.to_display_string();
    let mut characters = full.chars();
    let mut rendered = characters
        .by_ref()
        .take(OLEAN_MAX_RENDERED_NAME_CHARS)
        .collect::<String>();
    let truncated = characters.next().is_some();
    if truncated {
        rendered.push('…');
    }
    (rendered, truncated)
}

fn constant_order(
    constants: &[fln::ConstantInfo],
    side: &'static str,
) -> Result<Vec<usize>, OleanDiffFailure> {
    let mut order = Vec::new();
    order
        .try_reserve_exact(constants.len())
        .map_err(|_| OleanDiffFailure::Allocation {
            resource: side,
            requested: constants.len(),
        })?;
    order.extend(0..constants.len());
    order.sort_unstable_by(|left, right| {
        constants[*left]
            .name()
            .cmp(constants[*right].name())
            .then_with(|| left.cmp(right))
    });
    Ok(order)
}

fn constant_group_end(constants: &[fln::ConstantInfo], order: &[usize], start: usize) -> usize {
    let name = constants[order[start]].name();
    let mut end = start + 1;
    while end < order.len() && constants[order[end]].name() == name {
        end += 1;
    }
    end
}

fn constant_groups_equal(
    left: &[fln::ConstantInfo],
    left_order: &[usize],
    right: &[fln::ConstantInfo],
    right_order: &[usize],
) -> bool {
    left_order.len() == right_order.len()
        && left_order
            .iter()
            .zip(right_order)
            .all(|(left_index, right_index)| left[*left_index] == right[*right_index])
}

fn rendered_constant_kinds(
    constants: &[fln::ConstantInfo],
    order: &[usize],
    side: &'static str,
) -> Result<(Vec<&'static str>, usize), OleanDiffFailure> {
    let shown = order.len().min(OLEAN_DIFF_MAX_RENDERED_KINDS_PER_SIDE);
    let mut kinds = Vec::new();
    kinds
        .try_reserve_exact(shown)
        .map_err(|_| OleanDiffFailure::Allocation {
            resource: side,
            requested: shown,
        })?;
    kinds.extend(
        order
            .iter()
            .take(shown)
            .map(|index| constants[*index].kind_name()),
    );
    Ok((kinds, order.len() - shown))
}

fn record_olean_diff_entry(
    summary: &mut OleanDiffSummary,
    name: &fln::Name,
    change: OleanDiffChange,
    left: &[fln::ConstantInfo],
    left_order: &[usize],
    right: &[fln::ConstantInfo],
    right_order: &[usize],
) -> Result<(), OleanDiffFailure> {
    if summary.changes.len() >= OLEAN_DIFF_MAX_RENDERED_CHANGES {
        summary.omitted_changes = summary.omitted_changes.saturating_add(1);
        return Ok(());
    }
    let (left_kinds, left_kinds_omitted) =
        rendered_constant_kinds(left, left_order, "left diff kind list")?;
    let (right_kinds, right_kinds_omitted) =
        rendered_constant_kinds(right, right_order, "right diff kind list")?;
    let (name, name_truncated) = bounded_olean_name(name);
    summary.changes.push(OleanDiffEntry {
        name,
        name_truncated,
        change,
        left_kinds,
        left_kinds_omitted,
        right_kinds,
        right_kinds_omitted,
    });
    Ok(())
}

fn compare_decoded_oleans(
    left_bytes: &[u8],
    left: &fln::DecodedOlean,
    right_bytes: &[u8],
    right: &fln::DecodedOlean,
) -> Result<OleanDiffSummary, OleanDiffFailure> {
    let left_order = constant_order(&left.constants, "left constant order")?;
    let right_order = constant_order(&right.constants, "right constant order")?;
    let mut summary = OleanDiffSummary {
        byte_identity: left_bytes == right_bytes,
        header_identity: left.header == right.header,
        module_identity: left.module == right.module,
        constant_sequence_identity: left.constants == right.constants,
        left_bytes: left_bytes.len(),
        right_bytes: right_bytes.len(),
        left_constants: left.constants.len(),
        right_constants: right.constants.len(),
        added_constants: 0,
        removed_constants: 0,
        modified_names: 0,
        unchanged_constants: 0,
        changes: Vec::new(),
        omitted_changes: 0,
    };
    summary
        .changes
        .try_reserve_exact(
            left.constants
                .len()
                .saturating_add(right.constants.len())
                .min(OLEAN_DIFF_MAX_RENDERED_CHANGES),
        )
        .map_err(|_| OleanDiffFailure::Allocation {
            resource: ".olean diff change list",
            requested: OLEAN_DIFF_MAX_RENDERED_CHANGES,
        })?;

    let mut left_position = 0;
    let mut right_position = 0;
    while left_position < left_order.len() || right_position < right_order.len() {
        let left_name = left_order
            .get(left_position)
            .map(|index| left.constants[*index].name());
        let right_name = right_order
            .get(right_position)
            .map(|index| right.constants[*index].name());
        match (left_name, right_name) {
            (Some(left_name), Some(right_name)) if left_name < right_name => {
                let left_end = constant_group_end(&left.constants, &left_order, left_position);
                let group = &left_order[left_position..left_end];
                summary.removed_constants = summary.removed_constants.saturating_add(group.len());
                record_olean_diff_entry(
                    &mut summary,
                    left_name,
                    OleanDiffChange::Removed,
                    &left.constants,
                    group,
                    &right.constants,
                    &[],
                )?;
                left_position = left_end;
            }
            (Some(left_name), Some(right_name)) if left_name > right_name => {
                let right_end = constant_group_end(&right.constants, &right_order, right_position);
                let group = &right_order[right_position..right_end];
                summary.added_constants = summary.added_constants.saturating_add(group.len());
                record_olean_diff_entry(
                    &mut summary,
                    right_name,
                    OleanDiffChange::Added,
                    &left.constants,
                    &[],
                    &right.constants,
                    group,
                )?;
                right_position = right_end;
            }
            (Some(name), Some(_)) => {
                let left_end = constant_group_end(&left.constants, &left_order, left_position);
                let right_end = constant_group_end(&right.constants, &right_order, right_position);
                let left_group = &left_order[left_position..left_end];
                let right_group = &right_order[right_position..right_end];
                if constant_groups_equal(&left.constants, left_group, &right.constants, right_group)
                {
                    summary.unchanged_constants =
                        summary.unchanged_constants.saturating_add(left_group.len());
                } else {
                    summary.modified_names = summary.modified_names.saturating_add(1);
                    record_olean_diff_entry(
                        &mut summary,
                        name,
                        OleanDiffChange::Modified,
                        &left.constants,
                        left_group,
                        &right.constants,
                        right_group,
                    )?;
                }
                left_position = left_end;
                right_position = right_end;
            }
            (Some(name), None) => {
                let left_end = constant_group_end(&left.constants, &left_order, left_position);
                let group = &left_order[left_position..left_end];
                summary.removed_constants = summary.removed_constants.saturating_add(group.len());
                record_olean_diff_entry(
                    &mut summary,
                    name,
                    OleanDiffChange::Removed,
                    &left.constants,
                    group,
                    &right.constants,
                    &[],
                )?;
                left_position = left_end;
            }
            (None, Some(name)) => {
                let right_end = constant_group_end(&right.constants, &right_order, right_position);
                let group = &right_order[right_position..right_end];
                summary.added_constants = summary.added_constants.saturating_add(group.len());
                record_olean_diff_entry(
                    &mut summary,
                    name,
                    OleanDiffChange::Added,
                    &left.constants,
                    &[],
                    &right.constants,
                    group,
                )?;
                right_position = right_end;
            }
            (None, None) => break,
        }
    }
    Ok(summary)
}

fn render_olean_diff_kinds(kinds: &[&str]) -> String {
    format!(
        "[{}]",
        kinds
            .iter()
            .map(|kind| json_string(kind))
            .collect::<Vec<_>>()
            .join(",")
    )
}

fn render_olean_diff_success(summary: &OleanDiffSummary, json: bool) -> MultiplexerOutput {
    if json {
        let changes = summary
            .changes
            .iter()
            .map(|entry| {
                format!(
                    concat!(
                        "{{\"name\":{},\"nameTruncated\":{},\"change\":{},",
                        "\"leftKinds\":{},\"leftKindsOmitted\":{},",
                        "\"rightKinds\":{},\"rightKindsOmitted\":{}}}"
                    ),
                    json_string(&entry.name),
                    entry.name_truncated,
                    json_string(entry.change.name()),
                    render_olean_diff_kinds(&entry.left_kinds),
                    entry.left_kinds_omitted,
                    render_olean_diff_kinds(&entry.right_kinds),
                    entry.right_kinds_omitted,
                )
            })
            .collect::<Vec<_>>()
            .join(",");
        return MultiplexerOutput::success(format!(
            concat!(
                "{{\"schema\":{},\"outcome\":\"complete\",\"authority\":false,",
                "\"leftBytes\":{},\"rightBytes\":{},\"byteIdentity\":{},",
                "\"semanticIdentity\":{},\"headerIdentity\":{},",
                "\"moduleIdentity\":{},\"constantSequenceIdentity\":{},",
                "\"constants\":{{\"left\":{},\"right\":{},\"added\":{},",
                "\"removed\":{},\"modifiedNames\":{},\"unchanged\":{}}},",
                "\"changes\":[{}],\"omittedChanges\":{}}}\n"
            ),
            json_string(OLEAN_DIFF_SCHEMA),
            summary.left_bytes,
            summary.right_bytes,
            summary.byte_identity,
            summary.semantic_identity(),
            summary.header_identity,
            summary.module_identity,
            summary.constant_sequence_identity,
            summary.left_constants,
            summary.right_constants,
            summary.added_constants,
            summary.removed_constants,
            summary.modified_names,
            summary.unchanged_constants,
            changes,
            summary.omitted_changes,
        ));
    }

    let mut changes = String::new();
    for entry in &summary.changes {
        let left = if entry.left_kinds.is_empty() {
            "none".to_owned()
        } else {
            entry.left_kinds.join(",")
        };
        let right = if entry.right_kinds.is_empty() {
            "none".to_owned()
        } else {
            entry.right_kinds.join(",")
        };
        changes.push_str(&format!(
            "- {} {}: {} -> {}",
            entry.change.name(),
            entry.name,
            left,
            right
        ));
        if entry.name_truncated || entry.left_kinds_omitted != 0 || entry.right_kinds_omitted != 0 {
            changes.push_str(&format!(
                " [truncated: name={}, left kinds={}, right kinds={}]",
                entry.name_truncated, entry.left_kinds_omitted, entry.right_kinds_omitted
            ));
        }
        changes.push('\n');
    }
    MultiplexerOutput::success(format!(
        concat!(
            "pinned .olean semantic diff: {}\n",
            "bytes: left {} / right {} (identical: {})\n",
            "header identical: {}\n",
            "module metadata identical: {}\n",
            "constant sequence identical: {}\n",
            "constants: left {}, right {}, added {}, removed {}, modified names {}, unchanged {}\n",
            "changes shown: {} ({} omitted)\n",
            "{}"
        ),
        if summary.semantic_identity() {
            "identical"
        } else {
            "different"
        },
        summary.left_bytes,
        summary.right_bytes,
        summary.byte_identity,
        summary.header_identity,
        summary.module_identity,
        summary.constant_sequence_identity,
        summary.left_constants,
        summary.right_constants,
        summary.added_constants,
        summary.removed_constants,
        summary.modified_names,
        summary.unchanged_constants,
        summary.changes.len(),
        summary.omitted_changes,
        changes,
    ))
}

fn olean_diff_failure(error: OleanDiffFailure, json: bool) -> MultiplexerOutput {
    let class = error.class();
    let detail = BoundedText::new(error.to_string());
    let stderr = if json {
        format!(
            concat!(
                "{{\"schema\":{},\"outcome\":\"error\",\"authority\":false,",
                "\"class\":{},\"detail\":{},\"detailTruncated\":{}}}\n"
            ),
            json_string(OLEAN_DIFF_SCHEMA),
            json_string(class),
            json_string(detail.text()),
            detail.truncated(),
        )
    } else {
        format!("fln olean diff: {class}: {}\n", detail.text())
    };
    let exit_code = if matches!(class, "resource" | "inconclusive") {
        3
    } else {
        1
    };
    MultiplexerOutput::failure(stderr, exit_code)
}

fn diff_olean_bytes(
    left_bytes: &[u8],
    right_bytes: &[u8],
    max_bytes: usize,
    json: bool,
) -> MultiplexerOutput {
    let observed = left_bytes.len().checked_add(right_bytes.len());
    let Some(observed) = observed else {
        return olean_diff_failure(
            OleanDiffFailure::Read(BoundedReadFailure::TooLarge {
                subject: ".olean diff inputs",
                observed: usize::MAX,
                limit: max_bytes,
            }),
            json,
        );
    };
    if observed > max_bytes {
        return olean_diff_failure(
            OleanDiffFailure::Read(BoundedReadFailure::TooLarge {
                subject: ".olean diff inputs",
                observed,
                limit: max_bytes,
            }),
            json,
        );
    }
    let left =
        match fln::decode_olean_artifact(left_bytes, fln::OleanDecodeLimits::new(left_bytes.len()))
        {
            Ok(decoded) => decoded,
            Err(error) => {
                return olean_diff_failure(
                    OleanDiffFailure::Decode {
                        side: "left",
                        error,
                    },
                    json,
                );
            }
        };
    let right = match fln::decode_olean_artifact(
        right_bytes,
        fln::OleanDecodeLimits::new(right_bytes.len()),
    ) {
        Ok(decoded) => decoded,
        Err(error) => {
            return olean_diff_failure(
                OleanDiffFailure::Decode {
                    side: "right",
                    error,
                },
                json,
            );
        }
    };
    match compare_decoded_oleans(left_bytes, &left, right_bytes, &right) {
        Ok(summary) => render_olean_diff_success(&summary, json),
        Err(error) => olean_diff_failure(error, json),
    }
}

fn diff_olean(left: &Path, right: &Path, max_bytes: usize, json: bool) -> MultiplexerOutput {
    let left_bytes = match read_bounded(left, max_bytes, "left .olean artifact") {
        Ok(bytes) => bytes,
        Err(error) => return olean_diff_failure(OleanDiffFailure::Read(error), json),
    };
    let mut total = left_bytes.len();
    let right_bytes =
        match read_bounded_cumulative(right, &mut total, max_bytes, "right .olean artifact") {
            Ok(bytes) => bytes,
            Err(error) => return olean_diff_failure(OleanDiffFailure::Read(error), json),
        };
    diff_olean_bytes(&left_bytes, &right_bytes, max_bytes, json)
}

/// The declared-content copy classes the report's `copiedContentBytes` sums.
fn copied_content_bytes(report: &fln::OleanRebuildReport) -> Option<u64> {
    report
        .copied_string_bytes
        .checked_add(report.copied_sarray_bytes)?
        .checked_add(report.copied_ctor_tail_bytes)?
        .checked_add(report.copied_mpz_limb_bytes)
}

fn render_olean_rebuild_success(
    bytes: usize,
    report: &fln::OleanRebuildReport,
    json: bool,
) -> MultiplexerOutput {
    let Some(copied_content_bytes) = copied_content_bytes(report) else {
        return olean_rebuild_failure(
            "internal-fault",
            "rebuild report content-byte accounting overflowed",
            json,
            4,
        );
    };
    let stdout = if json {
        format!(
            concat!(
                "{{\"schema\":{},\"outcome\":\"complete\",\"bytes\":{},",
                "\"byteIdentity\":true,\"objects\":{},",
                "\"accounting\":{{\"rederivedBytes\":{},",
                "\"copiedContentBytes\":{},\"paddingBytes\":{},",
                "\"nonzeroPaddingBytes\":{},\"slackBytes\":{}}},",
                "\"findings\":0}}\n"
            ),
            json_string(OLEAN_REBUILD_SCHEMA),
            bytes,
            report.objects,
            report.rederived_bytes,
            copied_content_bytes,
            report.padding_bytes,
            report.nonzero_padding_bytes,
            report.slack_bytes,
        )
    } else {
        format!(
            concat!(
                "pinned .olean rebuild audit: complete\n",
                "bytes: {}\n",
                "byte identity: exact\n",
                "objects: {}\n",
                "re-derived bytes: {}\n",
                "declared content bytes: {}\n",
                "padding bytes: {} ({} nonzero)\n",
                "capacity slack bytes: {}\n",
                "findings: 0\n"
            ),
            bytes,
            report.objects,
            report.rederived_bytes,
            copied_content_bytes,
            report.padding_bytes,
            report.nonzero_padding_bytes,
            report.slack_bytes,
        )
    };
    MultiplexerOutput::success(stdout)
}

fn olean_rebuild_failure(
    class: &'static str,
    detail: &str,
    json: bool,
    exit_code: u8,
) -> MultiplexerOutput {
    render_olean_rebuild_failure(OLEAN_REBUILD_SCHEMA, None, class, detail, json, exit_code)
}

/// A refusal over a module-system chain. `part` names the part the refusal is
/// about: the one that failed, or for `missing-predecessor` the absent one.
fn olean_rebuild_chain_failure(
    class: &'static str,
    part: Option<fln::OleanModulePart>,
    detail: &str,
    json: bool,
    exit_code: u8,
) -> MultiplexerOutput {
    let part = part.map_or_else(|| "null".to_owned(), |part| json_string(&part.to_string()));
    render_olean_rebuild_failure(
        OLEAN_REBUILD_CHAIN_SCHEMA,
        Some(&part),
        class,
        detail,
        json,
        exit_code,
    )
}

fn render_olean_rebuild_failure(
    schema: &str,
    part_json: Option<&str>,
    class: &'static str,
    detail: &str,
    json: bool,
    exit_code: u8,
) -> MultiplexerOutput {
    let detail = BoundedText::new(detail.to_owned());
    let stderr = if json {
        format!(
            concat!(
                "{{\"schema\":{},\"outcome\":\"error\",\"class\":{},{}",
                "\"detail\":{},\"detailTruncated\":{}}}\n"
            ),
            json_string(schema),
            json_string(class),
            part_json.map_or_else(String::new, |part| format!("\"part\":{part},")),
            json_string(detail.text()),
            detail.truncated(),
        )
    } else {
        let truncation = if detail.truncated() {
            format!("\n[detail truncated after {} bytes]", BoundedText::LIMIT)
        } else {
            String::new()
        };
        format!(
            "fln olean verify-rebuild: {class}: {}{truncation}\n",
            detail.text()
        )
    };
    MultiplexerOutput::failure(stderr, exit_code)
}

fn olean_rebuild_error_class(error: &fln::OleanRebuildError) -> (&'static str, u8) {
    match error {
        _ if error.is_resource_exhaustion() => ("resource", 3),
        fln::OleanRebuildError::ArtifactTooLarge { .. } => ("resource", 3),
        fln::OleanRebuildError::MissingPredecessor { .. } => ("missing-predecessor", 1),
        fln::OleanRebuildError::HeaderNotPinned { .. } => ("header", 1),
        fln::OleanRebuildError::Region(_) | fln::OleanRebuildError::PartRegion { .. } => {
            ("rebuild", 1)
        }
    }
}

fn first_byte_difference(left: &[u8], right: &[u8]) -> Option<usize> {
    left.iter()
        .zip(right)
        .position(|(left, right)| left != right)
        .or_else(|| (left.len() != right.len()).then(|| left.len().min(right.len())))
}

fn verify_olean_rebuild_bytes(bytes: &[u8], max_bytes: usize, json: bool) -> MultiplexerOutput {
    let (rebuilt, report) = match fln::rebuild_olean_artifact(bytes, max_bytes) {
        Ok(rebuilt) => rebuilt,
        Err(error) => {
            let (class, exit_code) = olean_rebuild_error_class(&error);
            return olean_rebuild_failure(class, &error.to_string(), json, exit_code);
        }
    };
    if let Some(offset) = first_byte_difference(bytes, &rebuilt) {
        return olean_rebuild_failure(
            "divergence",
            &format!(
                "re-derived artifact first differs at byte {offset}; input has {} bytes and rebuild has {} bytes",
                bytes.len(),
                rebuilt.len()
            ),
            json,
            1,
        );
    }
    if let Some(first) = report.findings.first() {
        return olean_rebuild_failure(
            "finding",
            &format!(
                "rebuild reported {} codec finding(s); first: {first}",
                report.findings.len()
            ),
            json,
            1,
        );
    }
    render_olean_rebuild_success(bytes.len(), &report, json)
}

/// PATH's module image, resolved from file names before anything is read.
struct OleanChainPaths {
    /// The part PATH itself names.
    named: fln::OleanModulePart,
    /// Every part in load order: its path, and whether anything exists there.
    /// The named part counts as present; reading it reports otherwise.
    parts: [(fln::OleanModulePart, PathBuf, bool); 3],
}

/// Resolve PATH to its module image. `X.olean.server` and `X.olean.private`
/// name companions of `X.olean`, following the Reference's file naming
/// (`OLeanLevel.adjustFileName`); any other PATH names an exported part. An
/// exported PATH with neither companion beside it is a standalone image and
/// resolves to `None`, so the single-file door stays exactly as it was.
fn olean_chain_paths(path: &Path) -> Option<OleanChainPaths> {
    let file_name = path
        .file_name()
        .map(std::ffi::OsStr::as_encoded_bytes)
        .unwrap_or_default();
    let named = if file_name.ends_with(b".olean.server") {
        fln::OleanModulePart::Server
    } else if file_name.ends_with(b".olean.private") {
        fln::OleanModulePart::Private
    } else {
        fln::OleanModulePart::Exported
    };
    let exported = if named == fln::OleanModulePart::Exported {
        path.to_path_buf()
    } else {
        // `X.olean.server` -> `X.olean`: drop exactly the companion suffix.
        path.with_extension("")
    };
    let parts = fln::OleanModulePart::LOAD_ORDER.map(|part| {
        if part == named {
            return (part, path.to_path_buf(), true);
        }
        let mut candidate = exported.clone().into_os_string();
        candidate.push(part.file_suffix());
        let candidate = PathBuf::from(candidate);
        // Anything at the path, even an unreadable or non-regular entry, puts
        // the part in the chain, where reading it refuses typed.
        let present = !matches!(
            std::fs::symlink_metadata(&candidate),
            Err(error) if error.kind() == std::io::ErrorKind::NotFound
        );
        (part, candidate, present)
    });
    let companion_present = parts
        .iter()
        .any(|(part, _, present)| *part != fln::OleanModulePart::Exported && *present);
    (named != fln::OleanModulePart::Exported || companion_present)
        .then_some(OleanChainPaths { named, parts })
}

/// Verify every present part of a module-system chain in load order, each
/// against the parts the Reference loads before it.
fn verify_olean_rebuild_chain(
    chain: &OleanChainPaths,
    max_bytes: usize,
    json: bool,
) -> MultiplexerOutput {
    let failure = |class, part, detail: &str, exit_code| {
        olean_rebuild_chain_failure(class, Some(part), detail, json, exit_code)
    };
    // PATH is read first, exactly as the single-file door reads it, so an
    // unreadable PATH is reported as itself rather than as a missing part.
    let mut named_bytes = None;
    for (part, path, _) in &chain.parts {
        if *part != chain.named {
            continue;
        }
        match read_bounded(path, max_bytes, ".olean artifact chain") {
            Ok(bytes) => named_bytes = Some(bytes),
            Err(error) => {
                return failure(error.class(), *part, &error.to_string(), error.exit_code());
            }
        }
    }
    // A present part whose predecessor is absent cannot be rebuilt: it holds
    // pointers into that predecessor. Absent trailing parts leave a load-order
    // prefix, which the Reference also loads.
    let mut gap: Option<(fln::OleanModulePart, &Path)> = None;
    for (part, path, present) in &chain.parts {
        match (present, gap) {
            (false, None) => gap = Some((*part, path)),
            (true, Some((missing, missing_path))) => {
                let error = fln::OleanRebuildError::MissingPredecessor {
                    part: *part,
                    missing,
                };
                let (class, exit_code) = olean_rebuild_error_class(&error);
                return failure(
                    class,
                    missing,
                    &format!("{error}: {} is absent", missing_path.display()),
                    exit_code,
                );
            }
            _ => {}
        }
    }
    // `--max-bytes` bounds the parts together.
    let mut total = named_bytes.as_ref().map_or(0, Vec::len);
    let mut supplied: Vec<(fln::OleanModulePart, Vec<u8>)> = Vec::with_capacity(3);
    for (part, path, present) in &chain.parts {
        if !present {
            continue;
        }
        let bytes = if *part == chain.named {
            // Already counted in `total` when it was read.
            named_bytes.take()
        } else {
            let remaining = max_bytes.saturating_sub(total);
            match read_optional_olean_companion(path, remaining) {
                Ok(bytes) => {
                    if let Some(bytes) = &bytes {
                        total = total.saturating_add(bytes.len());
                    }
                    bytes
                }
                Err(BoundedReadFailure::TooLarge { observed, .. }) => {
                    return failure(
                        "resource",
                        *part,
                        &format!(
                            "{part} exceeds the module chain's {max_bytes}-byte input limit: \
                             {total} bytes were already read from other parts, leaving \
                             {remaining}, and {observed} bytes were read from {}",
                            path.display()
                        ),
                        3,
                    );
                }
                Err(error) => {
                    return failure(error.class(), *part, &error.to_string(), error.exit_code());
                }
            }
        };
        let Some(bytes) = bytes else {
            return failure(
                "input",
                *part,
                &format!(
                    "could not read .olean artifact chain: {} disappeared before it was read",
                    path.display()
                ),
                1,
            );
        };
        supplied.push((*part, bytes));
    }
    let part_bytes = |wanted: fln::OleanModulePart| {
        supplied
            .iter()
            .find(|(part, _)| *part == wanted)
            .map(|(_, bytes)| bytes.as_slice())
    };
    let Some(exported) = part_bytes(fln::OleanModulePart::Exported) else {
        return failure(
            "internal-fault",
            fln::OleanModulePart::Exported,
            "the resolved module chain has no exported part",
            4,
        );
    };
    let parts = fln::OleanModuleParts {
        exported,
        server: part_bytes(fln::OleanModulePart::Server),
        private: part_bytes(fln::OleanModulePart::Private),
    };
    let rebuilt = match fln::rebuild_olean_module_artifacts(parts, max_bytes) {
        Ok(rebuilt) => rebuilt,
        Err(error) => {
            let (class, exit_code) = olean_rebuild_error_class(&error);
            let part = match &error {
                fln::OleanRebuildError::PartRegion { part, .. }
                | fln::OleanRebuildError::HeaderNotPinned { part, .. } => Some(*part),
                fln::OleanRebuildError::MissingPredecessor { missing, .. } => Some(*missing),
                fln::OleanRebuildError::ArtifactTooLarge { .. }
                | fln::OleanRebuildError::Region(_) => None,
            };
            return olean_rebuild_chain_failure(class, part, &error.to_string(), json, exit_code);
        }
    };
    if rebuilt.len() != supplied.len()
        || rebuilt
            .iter()
            .zip(&supplied)
            .any(|(rebuilt, (part, _))| rebuilt.part != *part)
    {
        return olean_rebuild_chain_failure(
            "internal-fault",
            None,
            "the chain rebuild did not answer once per supplied part, in load order",
            json,
            4,
        );
    }
    if let Some((class, part, detail)) = olean_chain_refusal(&supplied, &rebuilt) {
        return failure(class, part, &detail, 1);
    }
    render_olean_rebuild_chain_success(&rebuilt, json)
}

/// The first divergence or codec finding in load order, or `None` when every
/// rebuilt part is byte-identical to its input with no finding. `rebuilt` must
/// answer `supplied` part for part.
fn olean_chain_refusal(
    supplied: &[(fln::OleanModulePart, Vec<u8>)],
    rebuilt: &[fln::OleanPartRebuild],
) -> Option<(&'static str, fln::OleanModulePart, String)> {
    for (rebuilt, (part, original)) in rebuilt.iter().zip(supplied) {
        if let Some(offset) = first_byte_difference(original, &rebuilt.bytes) {
            return Some((
                "divergence",
                *part,
                format!(
                    "{part} re-derived bytes first differ at byte {offset}; input has {} bytes \
                     and rebuild has {} bytes",
                    original.len(),
                    rebuilt.bytes.len()
                ),
            ));
        }
        if let Some(first) = rebuilt.report.findings.first() {
            return Some((
                "finding",
                *part,
                format!(
                    "{part} rebuild reported {} codec finding(s); first: {first}",
                    rebuilt.report.findings.len()
                ),
            ));
        }
    }
    None
}

/// One part's rebuild accounting, or the sum over a verified chain's parts.
struct OleanChainTotals {
    bytes: usize,
    objects: usize,
    rederived_bytes: u64,
    copied_content_bytes: u64,
    padding_bytes: u64,
    nonzero_padding_bytes: u64,
    slack_bytes: u64,
    dependency_pointers: u64,
}

impl OleanChainTotals {
    fn of_part(rebuilt: &fln::OleanPartRebuild) -> Option<Self> {
        let report = &rebuilt.report;
        Some(Self {
            bytes: rebuilt.bytes.len(),
            objects: report.objects,
            rederived_bytes: report.rederived_bytes,
            copied_content_bytes: copied_content_bytes(report)?,
            padding_bytes: report.padding_bytes,
            nonzero_padding_bytes: report.nonzero_padding_bytes,
            slack_bytes: report.slack_bytes,
            dependency_pointers: report.dependency_pointers,
        })
    }

    fn checked_add(&self, other: &Self) -> Option<Self> {
        Some(Self {
            bytes: self.bytes.checked_add(other.bytes)?,
            objects: self.objects.checked_add(other.objects)?,
            rederived_bytes: self.rederived_bytes.checked_add(other.rederived_bytes)?,
            copied_content_bytes: self
                .copied_content_bytes
                .checked_add(other.copied_content_bytes)?,
            padding_bytes: self.padding_bytes.checked_add(other.padding_bytes)?,
            nonzero_padding_bytes: self
                .nonzero_padding_bytes
                .checked_add(other.nonzero_padding_bytes)?,
            slack_bytes: self.slack_bytes.checked_add(other.slack_bytes)?,
            dependency_pointers: self
                .dependency_pointers
                .checked_add(other.dependency_pointers)?,
        })
    }

    fn json_members(&self) -> String {
        format!(
            concat!(
                "\"bytes\":{},\"byteIdentity\":true,\"objects\":{},",
                "\"accounting\":{{\"rederivedBytes\":{},\"copiedContentBytes\":{},",
                "\"paddingBytes\":{},\"nonzeroPaddingBytes\":{},\"slackBytes\":{},",
                "\"dependencyPointers\":{}}},\"findings\":0"
            ),
            self.bytes,
            self.objects,
            self.rederived_bytes,
            self.copied_content_bytes,
            self.padding_bytes,
            self.nonzero_padding_bytes,
            self.slack_bytes,
            self.dependency_pointers,
        )
    }
}

fn render_olean_rebuild_chain_success(
    rebuilt: &[fln::OleanPartRebuild],
    json: bool,
) -> MultiplexerOutput {
    let mut rows = Vec::with_capacity(rebuilt.len());
    let mut total = OleanChainTotals {
        bytes: 0,
        objects: 0,
        rederived_bytes: 0,
        copied_content_bytes: 0,
        padding_bytes: 0,
        nonzero_padding_bytes: 0,
        slack_bytes: 0,
        dependency_pointers: 0,
    };
    for part in rebuilt {
        let Some(row) = OleanChainTotals::of_part(part) else {
            return olean_rebuild_chain_failure(
                "internal-fault",
                Some(part.part),
                "rebuild report content-byte accounting overflowed",
                json,
                4,
            );
        };
        let Some(sum) = total.checked_add(&row) else {
            return olean_rebuild_chain_failure(
                "internal-fault",
                Some(part.part),
                "module chain rebuild accounting overflowed",
                json,
                4,
            );
        };
        total = sum;
        rows.push((part.part, row));
    }
    let names = rows
        .iter()
        .map(|(part, _)| part.to_string())
        .collect::<Vec<_>>()
        .join(", ");
    let stdout = if json {
        let rows = rows
            .iter()
            .map(|(part, row)| {
                format!(
                    "{{\"part\":{},{}}}",
                    json_string(&part.to_string()),
                    row.json_members()
                )
            })
            .collect::<Vec<_>>()
            .join(",");
        format!(
            "{{\"schema\":{},\"outcome\":\"complete\",\"parts\":{},{},\"rows\":[{}]}}\n",
            json_string(OLEAN_REBUILD_CHAIN_SCHEMA),
            rebuilt.len(),
            total.json_members(),
            rows,
        )
    } else {
        let mut text = format!(
            concat!(
                "pinned .olean rebuild audit: complete\n",
                "module-system chain: {} parts ({}), each rebuilt against the parts loaded before it\n",
                "bytes: {}\n",
                "byte identity: exact\n",
                "objects: {}\n",
                "re-derived bytes: {}\n",
                "declared content bytes: {}\n",
                "padding bytes: {} ({} nonzero)\n",
                "capacity slack bytes: {}\n",
                "dependency pointers: {}\n",
                "findings: 0\n"
            ),
            rebuilt.len(),
            names,
            total.bytes,
            total.objects,
            total.rederived_bytes,
            total.copied_content_bytes,
            total.padding_bytes,
            total.nonzero_padding_bytes,
            total.slack_bytes,
            total.dependency_pointers,
        );
        for (part, row) in &rows {
            text.push_str(&format!(
                "part {part}: {} bytes, byte identity exact, {} objects, {} re-derived, \
                 {} declared content, {} padding ({} nonzero), {} slack, \
                 {} dependency pointers, 0 findings\n",
                row.bytes,
                row.objects,
                row.rederived_bytes,
                row.copied_content_bytes,
                row.padding_bytes,
                row.nonzero_padding_bytes,
                row.slack_bytes,
                row.dependency_pointers,
            ));
        }
        text
    };
    MultiplexerOutput::success(stdout)
}

fn verify_olean_rebuild(path: &Path, max_bytes: usize, json: bool) -> MultiplexerOutput {
    if let Some(chain) = olean_chain_paths(path) {
        return verify_olean_rebuild_chain(&chain, max_bytes, json);
    }
    let bytes = match read_bounded(path, max_bytes, ".olean artifact") {
        Ok(bytes) => bytes,
        Err(error) => {
            let class = error.class();
            return olean_rebuild_failure(
                class,
                &error.to_string(),
                json,
                if class == "resource" { 3 } else { 1 },
            );
        }
    };
    verify_olean_rebuild_bytes(&bytes, max_bytes, json)
}

fn admission_error_disposition(error: &fln::EngineAdmissionError) -> (&'static str, bool, u8) {
    match error {
        fln::EngineAdmissionError::BatchDeclaration { error, .. } => {
            admission_error_disposition(error)
        }
        fln::EngineAdmissionError::AllocationFailure { .. } => ("resource", false, 3),
        fln::EngineAdmissionError::KernelRejected { .. } => ("kernel-rejection", true, 1),
        // A halt is "kernel accepted ∧ some seat objected". The objection may be
        // Disagrees, NoAnswer, Exhausted, or incomparable bounds. `run` already
        // renders the same variant as inconclusive; folding a checker non-answer
        // into checker-disagreement / exit 1 is an FL-INV-07 promotion.
        fln::EngineAdmissionError::CouncilHalted { .. }
        | fln::EngineAdmissionError::CouncilNoAnswer { .. } => ("inconclusive", false, 3),
        fln::EngineAdmissionError::CheckerBridge { .. }
        | fln::EngineAdmissionError::UnexpectedPublication { .. } => ("internal-fault", false, 4),
        fln::EngineAdmissionError::EmptyBatch
        | fln::EngineAdmissionError::UnsupportedDeclaration { .. }
        | fln::EngineAdmissionError::DuplicateName { .. } => ("admission", false, 1),
    }
}

fn check_olean_error_disposition(error: &fln::OleanCheckError) -> (&'static str, bool, u8) {
    match error {
        fln::OleanCheckError::Decode(error) | fln::OleanCheckError::ModuleDecode { error, .. } => {
            let (class, code) = error.disposition();
            (class, false, code)
        }
        fln::OleanCheckError::ModuleLimit { .. }
        | fln::OleanCheckError::TotalBytesLimit { .. }
        | fln::OleanCheckError::DeclarationLimit { .. }
        | fln::OleanCheckError::DependencyPresentationLimit { .. }
        | fln::OleanCheckError::AllocationFailure { .. }
        | fln::OleanCheckError::HostMemory { .. } => ("resource", false, 3),
        fln::OleanCheckError::EmptyModuleSet
        | fln::OleanCheckError::MissingCompanionParts { .. } => ("input", false, 1),
        fln::OleanCheckError::ImportsRequireResolver { .. } => ("unresolved-imports", false, 1),
        fln::OleanCheckError::MissingModuleImports { .. } => ("unresolved-imports", false, 1),
        fln::OleanCheckError::DuplicateModule { .. }
        | fln::OleanCheckError::ModuleImportCycle { .. } => ("module-graph", false, 1),
        fln::OleanCheckError::InternalInvariant { .. } => ("internal-fault", false, 4),
        fln::OleanCheckError::UnsupportedDeclaration { .. }
        | fln::OleanCheckError::MutualEnvelopeUnsupported { .. }
        | fln::OleanCheckError::InductiveEnvelopeUnsupported { .. }
        | fln::OleanCheckError::QuotientEnvelopeUnsupported { .. } => {
            ("unsupported-declaration-unit", false, 1)
        }
        fln::OleanCheckError::DuplicateDeclaration { .. }
        | fln::OleanCheckError::ConflictingModuleDeclaration { .. }
        | fln::OleanCheckError::MissingConstants { .. }
        | fln::OleanCheckError::DependencyCycle { .. } => ("declaration-closure", false, 1),
        // Two decoders read the artifact differently: a fact about a decoder,
        // not the declaration, rendered as a seat's disagreement is (above).
        fln::OleanCheckError::IndependentReadingDiffers { .. } => ("inconclusive", false, 3),
        fln::OleanCheckError::Admission(error) => admission_error_disposition(error),
    }
}

fn check_olean_failure_with_policy(
    class: &'static str,
    detail: &str,
    authority: bool,
    policy: Option<fln::VerificationPolicy>,
    json: bool,
    exit_code: u8,
) -> MultiplexerOutput {
    let detail = BoundedText::new(detail.to_owned());
    let stderr = if json {
        let policy_fields = match policy {
            Some(policy) => format!(
                ",\"policy\":{},\"policySchema\":{},\"attestable\":{},\"g1Eligible\":{}",
                json_string(policy.as_str()),
                json_string(fln::CHECKER_POLICY_SCHEMA),
                policy.is_attestable(),
                policy.is_g1_eligible(),
            ),
            None => String::new(),
        };
        format!(
            concat!(
                "{{\"schema\":{},\"outcome\":\"error\",\"authority\":{},",
                "\"class\":{},\"detail\":{},\"detailTruncated\":{}{}}}\n"
            ),
            json_string(CHECK_OLEAN_SCHEMA),
            authority,
            json_string(class),
            json_string(detail.text()),
            detail.truncated(),
            policy_fields,
        )
    } else {
        let truncation = if detail.truncated() {
            format!("\n[detail truncated after {} bytes]", BoundedText::LIMIT)
        } else {
            String::new()
        };
        format!("fln check-olean: {class}: {}{truncation}\n", detail.text())
    };
    MultiplexerOutput::failure(stderr, exit_code)
}

fn checker_policy_summary_json(summary: &fln::CheckerPolicySummary) -> String {
    format!(
        concat!(
            "{{\"schema\":{},\"policy\":{},\"attestable\":{},\"g1Eligible\":{},",
            "\"k1Checked\":{},\"checkerSelected\":{},\"fullPolicy\":{},",
            "\"highRisk\":{},\"highRiskK1Steps\":{},\"sampled\":{},\"skipped\":{},",
            "\"selectionDigest\":{}}}"
        ),
        json_string(summary.schema),
        json_string(summary.policy.as_str()),
        summary.attestable,
        summary.policy.is_g1_eligible(),
        summary.k1_checked,
        summary.checker_selected,
        summary.checker_full_policy,
        summary.checker_high_risk,
        summary.checker_high_risk_k1_steps,
        summary.checker_sampled,
        summary.checker_skipped,
        json_string(&summary.selection_digest.to_hex()),
    )
}

fn checker_policy_summary_human(summary: &fln::CheckerPolicySummary) -> String {
    format!(
        "verification policy: {} (attestable: {}, g1-eligible: {})\nchecker selection: k1={}, selected={} (full={}, high-risk={}, k1-step-floor={}, sampled={}), skipped={}, selection-digest={}\n",
        summary.policy.as_str(),
        if summary.attestable { "yes" } else { "no" },
        if summary.policy.is_g1_eligible() {
            "yes"
        } else {
            "no"
        },
        summary.k1_checked,
        summary.checker_selected,
        summary.checker_full_policy,
        summary.checker_high_risk,
        summary.checker_high_risk_k1_steps,
        summary.checker_sampled,
        summary.checker_skipped,
        summary.selection_digest.to_hex(),
    )
}

/// Count declarations whose logical name is rooted at Lean's `_private`
/// namespace. Module-system checking decodes these from the authoritative
/// private companion part; this is a report-only observation, not a corpus or
/// G1-completeness claim.
fn decoded_private_auxiliaries(constants: &[fln::ConstantInfo]) -> usize {
    constants
        .iter()
        .filter(|constant| constant.name().to_display_string().starts_with("_private."))
        .count()
}

/// A bounded, deterministic presentation of decoded residual names.
/// `observed` counts every matching declaration while `names` keeps the
/// lexicographically earliest names for a stable, bounded report.
struct DecodedNamedResiduals {
    observed: usize,
    names: Vec<fln::Name>,
}

impl DecodedNamedResiduals {
    fn observe_matching(
        &mut self,
        constants: &[fln::ConstantInfo],
        matches_residual: fn(&str) -> bool,
    ) {
        for constant in constants {
            let name = constant.name();
            if matches_residual(&name.to_display_string()) {
                self.observe_name(name);
            }
        }
    }

    fn observe_name(&mut self, name: &fln::Name) {
        self.observed = self.observed.saturating_add(1);
        if self.names.len() < CHECK_OLEAN_MAX_RENDERED_PRIVATE_LOOP_AUXILIARIES {
            self.names.push(name.clone());
            return;
        }
        let mut greatest = 0;
        for index in 1..self.names.len() {
            if self.names[index] > self.names[greatest] {
                greatest = index;
            }
        }
        if name < &self.names[greatest] {
            self.names[greatest] = name.clone();
        }
    }

    fn omitted(&self) -> usize {
        self.observed.saturating_sub(self.names.len())
    }

    fn sorted_names(&mut self) -> &[fln::Name] {
        self.names.sort();
        &self.names
    }
}

fn is_private_loop_auxiliary(display: &str) -> bool {
    display.starts_with("_private.") && display.split('.').any(|component| component == "loop")
}

fn is_private_companion_residual(display: &str) -> bool {
    display.starts_with("_private.")
}

fn is_private_cli_private_report_loop_residual(display: &str) -> bool {
    display.starts_with("_private.CliPrivateReport.")
        && display.split('.').any(|component| component == "loop")
}

fn is_private_cli_private_report_residual(display: &str) -> bool {
    display.starts_with("_private.CliPrivateReport.")
}

fn is_core_observables_loop_residual(display: &str) -> bool {
    CORE_OBSERVABLES_LOOP_RESIDUAL_PREFIXES
        .iter()
        .any(|prefix| display.starts_with(prefix))
}

fn is_private_eq_def_or_match_residual(display: &str) -> bool {
    display.starts_with("_private.")
        && display.split('.').any(|component| {
            component == "eq_def"
                || component.strip_prefix("match_").is_some_and(|suffix| {
                    !suffix.is_empty() && suffix.bytes().all(|byte| byte.is_ascii_digit())
                })
        })
}

fn is_private_match_n_residual(display: &str) -> bool {
    display.starts_with("_private.")
        && display.split('.').any(|component| {
            component.strip_prefix("match_").is_some_and(|suffix| {
                !suffix.is_empty() && suffix.bytes().all(|byte| byte.is_ascii_digit())
            })
        })
}

fn is_private_cli_private_report_match_residual(display: &str) -> bool {
    display.starts_with("_private.CliPrivateReport.")
        && display.split('.').any(|component| {
            component.strip_prefix("match_").is_some_and(|suffix| {
                !suffix.is_empty() && suffix.bytes().all(|byte| byte.is_ascii_digit())
            })
        })
}

fn is_private_cli_private_report_equation_residual(display: &str) -> bool {
    display.starts_with("_private.CliPrivateReport.")
        && display.split('.').any(|component| {
            component == "eq_def"
                || component.strip_prefix("match_").is_some_and(|suffix| {
                    !suffix.is_empty() && suffix.bytes().all(|byte| byte.is_ascii_digit())
                })
                || component.strip_prefix("eq_").is_some_and(|suffix| {
                    !suffix.is_empty() && suffix.bytes().all(|byte| byte.is_ascii_digit())
                })
        })
}

fn is_private_eq_def_residual(display: &str) -> bool {
    display.starts_with("_private.") && display.split('.').any(|component| component == "eq_def")
}

fn is_private_eq_n_residual(display: &str) -> bool {
    display.starts_with("_private.")
        && display.split('.').any(|component| {
            component.strip_prefix("eq_").is_some_and(|suffix| {
                !suffix.is_empty() && suffix.bytes().all(|byte| byte.is_ascii_digit())
            })
        })
}

fn is_private_unsafe_rec_or_sunfold_residual(display: &str) -> bool {
    display.starts_with("_private.")
        && display
            .split('.')
            .any(|component| matches!(component, "_unsafe_rec" | "_sunfold"))
}

fn is_private_sunfold_or_f_residual(display: &str) -> bool {
    display.starts_with("_private.")
        && display
            .split('.')
            .any(|component| matches!(component, "_sunfold" | "_f"))
}

fn is_private_cli_private_report_sunfold_f_residual(display: &str) -> bool {
    display.starts_with("_private.CliPrivateReport.")
        && display
            .split('.')
            .any(|component| matches!(component, "_sunfold" | "_f"))
}

fn is_private_cli_private_report_f_residual(display: &str) -> bool {
    display.starts_with("_private.CliPrivateReport.") && display.ends_with("._f")
}

fn is_private_cli_private_report_implementation_aux_residual(display: &str) -> bool {
    let Some(suffix) = display.strip_prefix("_private.CliPrivateReport.0.") else {
        return false;
    };

    matches!(suffix, "_f" | "_sunfold" | "_unsafe_rec")
        || suffix.strip_prefix("_proof_").is_some_and(|number| {
            !number.is_empty() && number.bytes().all(|byte| byte.is_ascii_digit())
        })
}

fn is_private_sunfold_residual(display: &str) -> bool {
    display.starts_with("_private.") && display.split('.').any(|component| component == "_sunfold")
}

fn is_private_unsafe_rec_residual(display: &str) -> bool {
    display.starts_with("_private.")
        && display
            .split('.')
            .any(|component| component == "_unsafe_rec")
}

fn is_private_init_unsafe_rec_residual(display: &str) -> bool {
    display.starts_with("_private.Init.")
        && display
            .split('.')
            .any(|component| component == "_unsafe_rec")
}

fn is_private_init_data_unsafe_rec_residual(display: &str) -> bool {
    display.starts_with("_private.Init.Data.")
        && display
            .split('.')
            .any(|component| component == "_unsafe_rec")
}

fn is_private_init_prelude_unsafe_rec_residual(display: &str) -> bool {
    display.starts_with("_private.Init.Prelude.")
        && display
            .split('.')
            .any(|component| component == "_unsafe_rec")
}

fn is_private_cli_private_report_unsafe_rec_residual(display: &str) -> bool {
    display.starts_with("_private.CliPrivateReport.")
        && display
            .split('.')
            .any(|component| component == "_unsafe_rec")
}

fn is_private_cli_private_report_standalone_unsafe_rec_residual(display: &str) -> bool {
    display == "_private.CliPrivateReport.0._unsafe_rec"
}

fn is_private_loop_proof_residual(display: &str) -> bool {
    if !display.starts_with("_private.") {
        return false;
    }

    let mut components = display.split('.');
    while let Some(component) = components.next() {
        if component == "loop"
            && components.next().is_some_and(|next| {
                next.strip_prefix("_proof_")
                    .is_some_and(|suffix| !suffix.is_empty())
            })
        {
            return true;
        }
    }
    false
}

fn is_private_standalone_proof_n_residual(display: &str) -> bool {
    if !display.starts_with("_private.") {
        return false;
    }

    let mut has_proof_n = false;
    for component in display.split('.') {
        if component == "loop" {
            return false;
        }
        has_proof_n |= component.strip_prefix("_proof_").is_some_and(|suffix| {
            !suffix.is_empty() && suffix.bytes().all(|byte| byte.is_ascii_digit())
        });
    }
    has_proof_n
}

fn is_private_proof_n_residual(display: &str) -> bool {
    display.starts_with("_private.")
        && display.split('.').any(|component| {
            component.strip_prefix("_proof_").is_some_and(|suffix| {
                !suffix.is_empty() && suffix.bytes().all(|byte| byte.is_ascii_digit())
            })
        })
}

fn is_private_init_proof_n_residual(display: &str) -> bool {
    display.starts_with("_private.Init.")
        && display.split('.').any(|component| {
            component.strip_prefix("_proof_").is_some_and(|suffix| {
                !suffix.is_empty() && suffix.bytes().all(|byte| byte.is_ascii_digit())
            })
        })
}

fn is_private_init_data_proof_n_residual(display: &str) -> bool {
    display.starts_with("_private.Init.Data.")
        && display.split('.').any(|component| {
            component.strip_prefix("_proof_").is_some_and(|suffix| {
                !suffix.is_empty() && suffix.bytes().all(|byte| byte.is_ascii_digit())
            })
        })
}

fn is_private_init_prelude_proof_n_residual(display: &str) -> bool {
    display.starts_with("_private.Init.Prelude.")
        && display.split('.').any(|component| {
            component.strip_prefix("_proof_").is_some_and(|suffix| {
                !suffix.is_empty() && suffix.bytes().all(|byte| byte.is_ascii_digit())
            })
        })
}

fn is_private_cli_private_report_proof_residual(display: &str) -> bool {
    display.starts_with("_private.CliPrivateReport.")
        && display.split('.').any(|component| {
            component.strip_prefix("_proof_").is_some_and(|suffix| {
                !suffix.is_empty() && suffix.bytes().all(|byte| byte.is_ascii_digit())
            })
        })
}

fn is_private_cli_private_report_standalone_proof_n_residual(display: &str) -> bool {
    is_private_cli_private_report_proof_residual(display) && !display.contains(".loop.")
}

fn is_lean_name_hash_proof_residual(display: &str) -> bool {
    display
        .strip_prefix(LEAN_NAME_HASH_PROOF_RESIDUAL_PREFIX)
        .is_some_and(|suffix| {
            !suffix.is_empty() && suffix.bytes().all(|byte| byte.is_ascii_digit())
        })
}

fn is_lean_name_beq_match_residual(display: &str) -> bool {
    display
        .strip_prefix(LEAN_NAME_BEQ_MATCH_RESIDUAL_PREFIX)
        .is_some_and(|suffix| {
            !suffix.is_empty() && suffix.bytes().all(|byte| byte.is_ascii_digit())
        })
}

fn is_private_lean_name_residual(display: &str) -> bool {
    display.starts_with("_private.Init.Prelude.0.Lean.Name.")
}

fn is_private_init_prelude_residual(display: &str) -> bool {
    display.starts_with("_private.Init.Prelude.")
}

fn is_private_init_residual(display: &str) -> bool {
    display.starts_with("_private.Init.")
}

fn is_list_to_array_aux_match_residual(display: &str) -> bool {
    display
        .strip_prefix(LIST_TO_ARRAY_AUX_MATCH_RESIDUAL_PREFIX)
        .is_some_and(|suffix| {
            !suffix.is_empty() && suffix.bytes().all(|byte| byte.is_ascii_digit())
        })
}

fn is_private_init_data_list_to_array_residual(display: &str) -> bool {
    display.starts_with("_private.Init.Data.List.ToArrayImpl.")
        && display.contains(".List.toArrayAux.match_")
}

fn is_private_init_data_list_residual(display: &str) -> bool {
    display.starts_with("_private.Init.Data.List.")
}

fn is_private_init_data_residual(display: &str) -> bool {
    display.starts_with("_private.Init.Data.")
}

fn is_core_observables_syntax_match_residual(display: &str) -> bool {
    CORE_OBSERVABLES_SYNTAX_MATCH_RESIDUAL_PREFIXES
        .iter()
        .any(|prefix| {
            display.strip_prefix(prefix).is_some_and(|suffix| {
                !suffix.is_empty() && suffix.bytes().all(|byte| byte.is_ascii_digit())
            })
        })
}

fn is_private_lean_syntax_residual(display: &str) -> bool {
    display.starts_with("_private.Init.Prelude.0.Lean.Syntax.")
}

fn is_array_map_m_proof_residual(display: &str) -> bool {
    display
        .strip_prefix(ARRAY_MAP_M_PROOF_RESIDUAL_PREFIX)
        .is_some_and(|suffix| {
            !suffix.is_empty() && suffix.bytes().all(|byte| byte.is_ascii_digit())
        })
}

fn is_array_map_m_go_residual(display: &str) -> bool {
    display == ARRAY_MAP_M_GO_RESIDUAL
}

fn is_private_array_map_m_residual(display: &str) -> bool {
    display.starts_with("_private.Init.Data.Array.BasicAux.0.Array.mapM'")
}

fn is_private_go_residual(display: &str) -> bool {
    display.starts_with("_private.") && display.split('.').any(|component| component == "go")
}

fn is_string_extra_unsafe_rec_residual(display: &str) -> bool {
    STRING_EXTRA_UNSAFE_REC_RESIDUALS.contains(&display)
}

fn is_merge_sort_companion_only_unsafe_rec_residual(display: &str) -> bool {
    MERGE_SORT_COMPANION_ONLY_UNSAFE_REC_RESIDUALS.contains(&display)
}

fn is_merge_sort_internal_merge_unsafe_rec_residual(display: &str) -> bool {
    is_merge_sort_companion_only_unsafe_rec_residual(display) && !display.contains(".splitRevAt.")
}

fn is_private_loop_match_one_residual(display: &str) -> bool {
    if !display.starts_with("_private.") {
        return false;
    }

    let mut components = display.split('.');
    while let Some(component) = components.next() {
        if component == "loop" && components.next() == Some("match_1") {
            return true;
        }
    }
    false
}

fn is_private_loop_match_n_residual(display: &str) -> bool {
    if !display.starts_with("_private.") {
        return false;
    }

    let mut components = display.split('.');
    while let Some(component) = components.next() {
        if component == "loop"
            && components.next().is_some_and(|next| {
                next.strip_prefix("match_").is_some_and(|suffix| {
                    !suffix.is_empty() && suffix.bytes().all(|byte| byte.is_ascii_digit())
                })
            })
        {
            return true;
        }
    }
    false
}

fn is_private_loop_unsafe_rec_residual(display: &str) -> bool {
    if !display.starts_with("_private.") {
        return false;
    }

    let mut components = display.split('.');
    while let Some(component) = components.next() {
        if component == "loop" && components.next() == Some("_unsafe_rec") {
            return true;
        }
    }
    false
}

fn is_private_loop_eq_def_residual(display: &str) -> bool {
    if !display.starts_with("_private.") {
        return false;
    }

    let mut components = display.split('.');
    while let Some(component) = components.next() {
        if component == "loop" && components.next() == Some("eq_def") {
            return true;
        }
    }
    false
}

fn is_private_insert_idx_loop_unary_residual(display: &str) -> bool {
    if !display.starts_with("_private.") {
        return false;
    }

    let mut components = display.split('.');
    while let Some(component) = components.next() {
        if component == "insertIdx"
            && components.next() == Some("loop")
            && components.next() == Some("_unary")
        {
            return true;
        }
    }
    false
}

fn is_private_unary_residual(display: &str) -> bool {
    display.starts_with("_private.") && display.split('.').any(|component| component == "_unary")
}

fn is_private_merge_sort_tr_unsafe_rec_residual(display: &str) -> bool {
    if !display.starts_with("_private.") {
        return false;
    }

    let mut components = display.split('.');
    while let Some(component) = components.next() {
        if component == "mergeSortTR" && components.next() == Some("_unsafe_rec") {
            return true;
        }
    }
    false
}

fn is_private_run_unsafe_rec_residual(display: &str) -> bool {
    if !display.starts_with("_private.") {
        return false;
    }

    let mut components = display.split('.');
    while let Some(component) = components.next() {
        if component == "run" && components.next() == Some("_unsafe_rec") {
            return true;
        }
    }
    false
}

fn is_private_go_unsafe_rec_residual(display: &str) -> bool {
    if !display.starts_with("_private.") {
        return false;
    }

    let mut components = display.split('.');
    while let Some(component) = components.next() {
        if component == "go" && components.next() == Some("_unsafe_rec") {
            return true;
        }
    }
    false
}

fn is_private_merge_tr_go_unsafe_rec_residual(display: &str) -> bool {
    display.starts_with("_private.") && display.contains(".mergeTR.go._unsafe_rec")
}

fn is_private_split_rev_at_go_unsafe_rec_residual(display: &str) -> bool {
    display.starts_with("_private.") && display.contains(".splitRevAt.go._unsafe_rec")
}

fn is_merge_sort_internal_split_traversal_unsafe_rec_residual(display: &str) -> bool {
    display.starts_with("_private.Init.Data.List.Sort.Impl.")
        && display.contains(".List.MergeSort.Internal.splitRevAt.go._unsafe_rec")
}

fn is_private_find_leading_spaces_consume_unsafe_rec_residual(display: &str) -> bool {
    display.starts_with("_private.")
        && display.contains(".String.findLeadingSpacesSize.consumeSpaces._unsafe_rec")
}

fn is_private_find_leading_spaces_next_line_unsafe_rec_residual(display: &str) -> bool {
    display.starts_with("_private.")
        && display.contains(".String.findLeadingSpacesSize.findNextLine._unsafe_rec")
}

fn is_core_observables_loop_unsafe_rec_residual(display: &str) -> bool {
    CORE_OBSERVABLES_LOOP_UNSAFE_REC_RESIDUAL_PREFIXES
        .iter()
        .any(|prefix| display.starts_with(prefix))
}

fn render_named_residuals_json(residuals: &mut DecodedNamedResiduals) -> String {
    format!(
        "[{}]",
        residuals
            .sorted_names()
            .iter()
            .map(|name| {
                let (name, truncated) = bounded_olean_name(name);
                format!(
                    "{{\"name\":{},\"nameTruncated\":{truncated}}}",
                    json_string(&name),
                )
            })
            .collect::<Vec<_>>()
            .join(",")
    )
}

fn render_named_residuals_human(residuals: &mut DecodedNamedResiduals) -> String {
    let names = residuals
        .sorted_names()
        .iter()
        .map(|name| bounded_olean_name(name).0)
        .collect::<Vec<_>>();
    if names.is_empty() {
        "none".to_owned()
    } else {
        names.join(", ")
    }
}

fn render_check_olean_success(
    bytes: usize,
    checked: &fln::CheckedOlean,
    policy: fln::VerificationPolicy,
    json: bool,
) -> MultiplexerOutput {
    let policy_summary = checked.policy_summary(policy);
    let constants = checked.declarations.len();
    let extensions = checked.decoded.module.extensions.len();
    let private_auxiliaries = decoded_private_auxiliaries(&checked.decoded.constants);
    let mut private_loop_auxiliaries = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_loop_auxiliaries
        .observe_matching(&checked.decoded.constants, is_private_loop_auxiliary);
    let mut private_companion_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_companion_residuals
        .observe_matching(&checked.decoded.constants, is_private_companion_residual);
    let mut private_cli_private_report_loop_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_cli_private_report_loop_residuals.observe_matching(
        &checked.decoded.constants,
        is_private_cli_private_report_loop_residual,
    );
    let mut private_cli_private_report_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_cli_private_report_residuals.observe_matching(
        &checked.decoded.constants,
        is_private_cli_private_report_residual,
    );
    let mut core_observables_loop_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    core_observables_loop_residuals.observe_matching(
        &checked.decoded.constants,
        is_core_observables_loop_residual,
    );
    let mut private_equation_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_equation_residuals.observe_matching(
        &checked.decoded.constants,
        is_private_eq_def_or_match_residual,
    );
    let mut private_match_n_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_match_n_residuals
        .observe_matching(&checked.decoded.constants, is_private_match_n_residual);
    let mut private_cli_private_report_match_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_cli_private_report_match_residuals.observe_matching(
        &checked.decoded.constants,
        is_private_cli_private_report_match_residual,
    );
    let mut private_cli_private_report_equation_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_cli_private_report_equation_residuals.observe_matching(
        &checked.decoded.constants,
        is_private_cli_private_report_equation_residual,
    );
    let mut private_eq_def_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_eq_def_residuals
        .observe_matching(&checked.decoded.constants, is_private_eq_def_residual);
    let mut private_eq_n_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_eq_n_residuals.observe_matching(&checked.decoded.constants, is_private_eq_n_residual);
    let mut private_unsafe_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_unsafe_residuals.observe_matching(
        &checked.decoded.constants,
        is_private_unsafe_rec_or_sunfold_residual,
    );
    let mut private_sunfold_f_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_sunfold_f_residuals
        .observe_matching(&checked.decoded.constants, is_private_sunfold_or_f_residual);
    let mut private_cli_private_report_sunfold_f_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_cli_private_report_sunfold_f_residuals.observe_matching(
        &checked.decoded.constants,
        is_private_cli_private_report_sunfold_f_residual,
    );
    let mut private_cli_private_report_f_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_cli_private_report_f_residuals.observe_matching(
        &checked.decoded.constants,
        is_private_cli_private_report_f_residual,
    );
    let mut private_cli_private_report_implementation_aux_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_cli_private_report_implementation_aux_residuals.observe_matching(
        &checked.decoded.constants,
        is_private_cli_private_report_implementation_aux_residual,
    );
    let mut private_sunfold_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_sunfold_residuals
        .observe_matching(&checked.decoded.constants, is_private_sunfold_residual);
    let mut private_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_unsafe_rec_residuals
        .observe_matching(&checked.decoded.constants, is_private_unsafe_rec_residual);
    let mut private_init_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_init_unsafe_rec_residuals.observe_matching(
        &checked.decoded.constants,
        is_private_init_unsafe_rec_residual,
    );
    let mut private_init_data_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_init_data_unsafe_rec_residuals.observe_matching(
        &checked.decoded.constants,
        is_private_init_data_unsafe_rec_residual,
    );
    let mut private_init_prelude_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_init_prelude_unsafe_rec_residuals.observe_matching(
        &checked.decoded.constants,
        is_private_init_prelude_unsafe_rec_residual,
    );
    let mut private_cli_private_report_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_cli_private_report_unsafe_rec_residuals.observe_matching(
        &checked.decoded.constants,
        is_private_cli_private_report_unsafe_rec_residual,
    );
    let mut private_cli_private_report_standalone_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_cli_private_report_standalone_unsafe_rec_residuals.observe_matching(
        &checked.decoded.constants,
        is_private_cli_private_report_standalone_unsafe_rec_residual,
    );
    let mut private_loop_proof_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_loop_proof_residuals
        .observe_matching(&checked.decoded.constants, is_private_loop_proof_residual);
    let mut private_standalone_proof_n_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_standalone_proof_n_residuals.observe_matching(
        &checked.decoded.constants,
        is_private_standalone_proof_n_residual,
    );
    let mut private_proof_n_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_proof_n_residuals
        .observe_matching(&checked.decoded.constants, is_private_proof_n_residual);
    let mut private_init_proof_n_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_init_proof_n_residuals
        .observe_matching(&checked.decoded.constants, is_private_init_proof_n_residual);
    let mut private_init_data_proof_n_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_init_data_proof_n_residuals.observe_matching(
        &checked.decoded.constants,
        is_private_init_data_proof_n_residual,
    );
    let mut private_init_prelude_proof_n_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_init_prelude_proof_n_residuals.observe_matching(
        &checked.decoded.constants,
        is_private_init_prelude_proof_n_residual,
    );
    let mut private_cli_private_report_proof_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_cli_private_report_proof_residuals.observe_matching(
        &checked.decoded.constants,
        is_private_cli_private_report_proof_residual,
    );
    let mut private_cli_private_report_standalone_proof_n_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_cli_private_report_standalone_proof_n_residuals.observe_matching(
        &checked.decoded.constants,
        is_private_cli_private_report_standalone_proof_n_residual,
    );
    let mut lean_name_hash_proof_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    lean_name_hash_proof_residuals
        .observe_matching(&checked.decoded.constants, is_lean_name_hash_proof_residual);
    let mut lean_name_beq_match_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    lean_name_beq_match_residuals
        .observe_matching(&checked.decoded.constants, is_lean_name_beq_match_residual);
    let mut private_lean_name_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_lean_name_residuals
        .observe_matching(&checked.decoded.constants, is_private_lean_name_residual);
    let mut private_init_prelude_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_init_prelude_residuals
        .observe_matching(&checked.decoded.constants, is_private_init_prelude_residual);
    let mut private_init_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_init_residuals.observe_matching(&checked.decoded.constants, is_private_init_residual);
    let mut list_to_array_aux_match_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    list_to_array_aux_match_residuals.observe_matching(
        &checked.decoded.constants,
        is_list_to_array_aux_match_residual,
    );
    let mut private_init_data_list_to_array_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_init_data_list_to_array_residuals.observe_matching(
        &checked.decoded.constants,
        is_private_init_data_list_to_array_residual,
    );
    let mut private_init_data_list_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_init_data_list_residuals.observe_matching(
        &checked.decoded.constants,
        is_private_init_data_list_residual,
    );
    let mut private_init_data_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_init_data_residuals
        .observe_matching(&checked.decoded.constants, is_private_init_data_residual);
    let mut core_observables_syntax_match_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    core_observables_syntax_match_residuals.observe_matching(
        &checked.decoded.constants,
        is_core_observables_syntax_match_residual,
    );
    let mut private_lean_syntax_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_lean_syntax_residuals
        .observe_matching(&checked.decoded.constants, is_private_lean_syntax_residual);
    let mut array_map_m_proof_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    array_map_m_proof_residuals
        .observe_matching(&checked.decoded.constants, is_array_map_m_proof_residual);
    let mut array_map_m_go_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    array_map_m_go_residuals
        .observe_matching(&checked.decoded.constants, is_array_map_m_go_residual);
    let mut private_array_map_m_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_array_map_m_residuals
        .observe_matching(&checked.decoded.constants, is_private_array_map_m_residual);
    let mut private_go_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_go_residuals.observe_matching(&checked.decoded.constants, is_private_go_residual);
    let mut string_extra_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    string_extra_unsafe_rec_residuals.observe_matching(
        &checked.decoded.constants,
        is_string_extra_unsafe_rec_residual,
    );
    let mut merge_sort_companion_only_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    merge_sort_companion_only_unsafe_rec_residuals.observe_matching(
        &checked.decoded.constants,
        is_merge_sort_companion_only_unsafe_rec_residual,
    );
    let mut merge_sort_internal_merge_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    merge_sort_internal_merge_unsafe_rec_residuals.observe_matching(
        &checked.decoded.constants,
        is_merge_sort_internal_merge_unsafe_rec_residual,
    );
    let mut private_loop_match_one_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_loop_match_one_residuals.observe_matching(
        &checked.decoded.constants,
        is_private_loop_match_one_residual,
    );
    let mut private_loop_match_n_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_loop_match_n_residuals
        .observe_matching(&checked.decoded.constants, is_private_loop_match_n_residual);
    let mut private_loop_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_loop_unsafe_rec_residuals.observe_matching(
        &checked.decoded.constants,
        is_private_loop_unsafe_rec_residual,
    );
    let mut private_loop_eq_def_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_loop_eq_def_residuals
        .observe_matching(&checked.decoded.constants, is_private_loop_eq_def_residual);
    let mut private_insert_idx_loop_unary_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_insert_idx_loop_unary_residuals.observe_matching(
        &checked.decoded.constants,
        is_private_insert_idx_loop_unary_residual,
    );
    let mut private_unary_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_unary_residuals.observe_matching(&checked.decoded.constants, is_private_unary_residual);
    let mut private_merge_sort_tr_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_merge_sort_tr_unsafe_rec_residuals.observe_matching(
        &checked.decoded.constants,
        is_private_merge_sort_tr_unsafe_rec_residual,
    );
    let mut private_run_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_run_unsafe_rec_residuals.observe_matching(
        &checked.decoded.constants,
        is_private_run_unsafe_rec_residual,
    );
    let mut private_go_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_go_unsafe_rec_residuals.observe_matching(
        &checked.decoded.constants,
        is_private_go_unsafe_rec_residual,
    );
    let mut private_merge_tr_go_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_merge_tr_go_unsafe_rec_residuals.observe_matching(
        &checked.decoded.constants,
        is_private_merge_tr_go_unsafe_rec_residual,
    );
    let mut private_split_rev_at_go_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_split_rev_at_go_unsafe_rec_residuals.observe_matching(
        &checked.decoded.constants,
        is_private_split_rev_at_go_unsafe_rec_residual,
    );
    let mut merge_sort_internal_split_traversal_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    merge_sort_internal_split_traversal_unsafe_rec_residuals.observe_matching(
        &checked.decoded.constants,
        is_merge_sort_internal_split_traversal_unsafe_rec_residual,
    );
    let mut private_find_leading_spaces_consume_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_find_leading_spaces_consume_unsafe_rec_residuals.observe_matching(
        &checked.decoded.constants,
        is_private_find_leading_spaces_consume_unsafe_rec_residual,
    );
    let mut private_find_leading_spaces_next_line_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    private_find_leading_spaces_next_line_unsafe_rec_residuals.observe_matching(
        &checked.decoded.constants,
        is_private_find_leading_spaces_next_line_unsafe_rec_residual,
    );
    let mut core_observables_loop_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    core_observables_loop_unsafe_rec_residuals.observe_matching(
        &checked.decoded.constants,
        is_core_observables_loop_unsafe_rec_residual,
    );
    let private_loop_observed = private_loop_auxiliaries.observed;
    let private_loop_omitted = private_loop_auxiliaries.omitted();
    let private_loop_missing = private_loop_auxiliaries
        .observed
        .saturating_sub(private_loop_observed);
    let private_loop_names = if json {
        render_named_residuals_json(&mut private_loop_auxiliaries)
    } else {
        render_named_residuals_human(&mut private_loop_auxiliaries)
    };
    let private_companion_observed = private_companion_residuals.observed;
    let private_companion_omitted = private_companion_residuals.omitted();
    let private_companion_missing = private_auxiliaries.saturating_sub(private_companion_observed);
    let private_companion_names = if json {
        render_named_residuals_json(&mut private_companion_residuals)
    } else {
        render_named_residuals_human(&mut private_companion_residuals)
    };
    let private_cli_private_report_loop_observed =
        private_cli_private_report_loop_residuals.observed;
    let private_cli_private_report_loop_omitted =
        private_cli_private_report_loop_residuals.omitted();
    let private_cli_private_report_loop_names = if json {
        render_named_residuals_json(&mut private_cli_private_report_loop_residuals)
    } else {
        render_named_residuals_human(&mut private_cli_private_report_loop_residuals)
    };
    let private_cli_private_report_observed = private_cli_private_report_residuals.observed;
    let private_cli_private_report_omitted = private_cli_private_report_residuals.omitted();
    let private_cli_private_report_names = if json {
        render_named_residuals_json(&mut private_cli_private_report_residuals)
    } else {
        render_named_residuals_human(&mut private_cli_private_report_residuals)
    };
    let core_observables_loop_observed = core_observables_loop_residuals.observed;
    let core_observables_loop_omitted = core_observables_loop_residuals.omitted();
    let core_observables_loop_names = if json {
        render_named_residuals_json(&mut core_observables_loop_residuals)
    } else {
        render_named_residuals_human(&mut core_observables_loop_residuals)
    };
    let private_equation_observed = private_equation_residuals.observed;
    let private_equation_omitted = private_equation_residuals.omitted();
    let private_equation_names = if json {
        render_named_residuals_json(&mut private_equation_residuals)
    } else {
        render_named_residuals_human(&mut private_equation_residuals)
    };
    let private_match_n_observed = private_match_n_residuals.observed;
    let private_match_n_omitted = private_match_n_residuals.omitted();
    let private_match_n_names = if json {
        render_named_residuals_json(&mut private_match_n_residuals)
    } else {
        render_named_residuals_human(&mut private_match_n_residuals)
    };
    let private_cli_private_report_match_observed =
        private_cli_private_report_match_residuals.observed;
    let private_cli_private_report_match_omitted =
        private_cli_private_report_match_residuals.omitted();
    let private_cli_private_report_match_names = if json {
        render_named_residuals_json(&mut private_cli_private_report_match_residuals)
    } else {
        render_named_residuals_human(&mut private_cli_private_report_match_residuals)
    };
    let private_cli_private_report_equation_observed =
        private_cli_private_report_equation_residuals.observed;
    let private_cli_private_report_equation_omitted =
        private_cli_private_report_equation_residuals.omitted();
    let private_cli_private_report_equation_names = if json {
        render_named_residuals_json(&mut private_cli_private_report_equation_residuals)
    } else {
        render_named_residuals_human(&mut private_cli_private_report_equation_residuals)
    };
    let private_eq_def_observed = private_eq_def_residuals.observed;
    let private_eq_def_omitted = private_eq_def_residuals.omitted();
    let private_eq_def_names = if json {
        render_named_residuals_json(&mut private_eq_def_residuals)
    } else {
        render_named_residuals_human(&mut private_eq_def_residuals)
    };
    let private_eq_n_observed = private_eq_n_residuals.observed;
    let private_eq_n_omitted = private_eq_n_residuals.omitted();
    let private_eq_n_names = if json {
        render_named_residuals_json(&mut private_eq_n_residuals)
    } else {
        render_named_residuals_human(&mut private_eq_n_residuals)
    };
    let private_unsafe_observed = private_unsafe_residuals.observed;
    let private_unsafe_omitted = private_unsafe_residuals.omitted();
    let private_unsafe_names = if json {
        render_named_residuals_json(&mut private_unsafe_residuals)
    } else {
        render_named_residuals_human(&mut private_unsafe_residuals)
    };
    let private_sunfold_f_observed = private_sunfold_f_residuals.observed;
    let private_sunfold_f_omitted = private_sunfold_f_residuals.omitted();
    let private_sunfold_f_names = if json {
        render_named_residuals_json(&mut private_sunfold_f_residuals)
    } else {
        render_named_residuals_human(&mut private_sunfold_f_residuals)
    };
    let private_cli_private_report_sunfold_f_observed =
        private_cli_private_report_sunfold_f_residuals.observed;
    let private_cli_private_report_sunfold_f_omitted =
        private_cli_private_report_sunfold_f_residuals.omitted();
    let private_cli_private_report_sunfold_f_names = if json {
        render_named_residuals_json(&mut private_cli_private_report_sunfold_f_residuals)
    } else {
        render_named_residuals_human(&mut private_cli_private_report_sunfold_f_residuals)
    };
    let private_cli_private_report_f_observed = private_cli_private_report_f_residuals.observed;
    let private_cli_private_report_f_omitted = private_cli_private_report_f_residuals.omitted();
    let private_cli_private_report_f_names = if json {
        render_named_residuals_json(&mut private_cli_private_report_f_residuals)
    } else {
        render_named_residuals_human(&mut private_cli_private_report_f_residuals)
    };
    let private_cli_private_report_implementation_aux_observed =
        private_cli_private_report_implementation_aux_residuals.observed;
    let private_cli_private_report_implementation_aux_omitted =
        private_cli_private_report_implementation_aux_residuals.omitted();
    let private_cli_private_report_implementation_aux_names = if json {
        render_named_residuals_json(&mut private_cli_private_report_implementation_aux_residuals)
    } else {
        render_named_residuals_human(&mut private_cli_private_report_implementation_aux_residuals)
    };
    let private_sunfold_observed = private_sunfold_residuals.observed;
    let private_sunfold_omitted = private_sunfold_residuals.omitted();
    let private_sunfold_names = if json {
        render_named_residuals_json(&mut private_sunfold_residuals)
    } else {
        render_named_residuals_human(&mut private_sunfold_residuals)
    };
    let private_unsafe_rec_observed = private_unsafe_rec_residuals.observed;
    let private_unsafe_rec_omitted = private_unsafe_rec_residuals.omitted();
    let private_unsafe_rec_names = if json {
        render_named_residuals_json(&mut private_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut private_unsafe_rec_residuals)
    };
    let private_init_unsafe_rec_observed = private_init_unsafe_rec_residuals.observed;
    let private_init_unsafe_rec_omitted = private_init_unsafe_rec_residuals.omitted();
    let private_init_unsafe_rec_names = if json {
        render_named_residuals_json(&mut private_init_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut private_init_unsafe_rec_residuals)
    };
    let private_init_data_unsafe_rec_observed = private_init_data_unsafe_rec_residuals.observed;
    let private_init_data_unsafe_rec_omitted = private_init_data_unsafe_rec_residuals.omitted();
    let private_init_data_unsafe_rec_names = if json {
        render_named_residuals_json(&mut private_init_data_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut private_init_data_unsafe_rec_residuals)
    };
    let private_init_prelude_unsafe_rec_observed =
        private_init_prelude_unsafe_rec_residuals.observed;
    let private_init_prelude_unsafe_rec_omitted =
        private_init_prelude_unsafe_rec_residuals.omitted();
    let private_init_prelude_unsafe_rec_names = if json {
        render_named_residuals_json(&mut private_init_prelude_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut private_init_prelude_unsafe_rec_residuals)
    };
    let private_cli_private_report_unsafe_rec_observed =
        private_cli_private_report_unsafe_rec_residuals.observed;
    let private_cli_private_report_unsafe_rec_omitted =
        private_cli_private_report_unsafe_rec_residuals.omitted();
    let private_cli_private_report_unsafe_rec_names = if json {
        render_named_residuals_json(&mut private_cli_private_report_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut private_cli_private_report_unsafe_rec_residuals)
    };
    let private_cli_private_report_standalone_unsafe_rec_observed =
        private_cli_private_report_standalone_unsafe_rec_residuals.observed;
    let private_cli_private_report_standalone_unsafe_rec_omitted =
        private_cli_private_report_standalone_unsafe_rec_residuals.omitted();
    let private_cli_private_report_standalone_unsafe_rec_names = if json {
        render_named_residuals_json(&mut private_cli_private_report_standalone_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(
            &mut private_cli_private_report_standalone_unsafe_rec_residuals,
        )
    };
    let private_loop_proof_observed = private_loop_proof_residuals.observed;
    let private_loop_proof_omitted = private_loop_proof_residuals.omitted();
    let private_loop_proof_names = if json {
        render_named_residuals_json(&mut private_loop_proof_residuals)
    } else {
        render_named_residuals_human(&mut private_loop_proof_residuals)
    };
    let private_standalone_proof_n_observed = private_standalone_proof_n_residuals.observed;
    let private_standalone_proof_n_omitted = private_standalone_proof_n_residuals.omitted();
    let private_standalone_proof_n_names = if json {
        render_named_residuals_json(&mut private_standalone_proof_n_residuals)
    } else {
        render_named_residuals_human(&mut private_standalone_proof_n_residuals)
    };
    let private_proof_n_observed = private_proof_n_residuals.observed;
    let private_proof_n_omitted = private_proof_n_residuals.omitted();
    let private_proof_n_names = if json {
        render_named_residuals_json(&mut private_proof_n_residuals)
    } else {
        render_named_residuals_human(&mut private_proof_n_residuals)
    };
    let private_init_proof_n_observed = private_init_proof_n_residuals.observed;
    let private_init_proof_n_omitted = private_init_proof_n_residuals.omitted();
    let private_init_proof_n_names = if json {
        render_named_residuals_json(&mut private_init_proof_n_residuals)
    } else {
        render_named_residuals_human(&mut private_init_proof_n_residuals)
    };
    let private_init_data_proof_n_observed = private_init_data_proof_n_residuals.observed;
    let private_init_data_proof_n_omitted = private_init_data_proof_n_residuals.omitted();
    let private_init_data_proof_n_names = if json {
        render_named_residuals_json(&mut private_init_data_proof_n_residuals)
    } else {
        render_named_residuals_human(&mut private_init_data_proof_n_residuals)
    };
    let private_init_prelude_proof_n_observed = private_init_prelude_proof_n_residuals.observed;
    let private_init_prelude_proof_n_omitted = private_init_prelude_proof_n_residuals.omitted();
    let private_init_prelude_proof_n_names = if json {
        render_named_residuals_json(&mut private_init_prelude_proof_n_residuals)
    } else {
        render_named_residuals_human(&mut private_init_prelude_proof_n_residuals)
    };
    let private_cli_private_report_proof_observed =
        private_cli_private_report_proof_residuals.observed;
    let private_cli_private_report_proof_omitted =
        private_cli_private_report_proof_residuals.omitted();
    let private_cli_private_report_proof_names = if json {
        render_named_residuals_json(&mut private_cli_private_report_proof_residuals)
    } else {
        render_named_residuals_human(&mut private_cli_private_report_proof_residuals)
    };
    let private_cli_private_report_standalone_proof_n_observed =
        private_cli_private_report_standalone_proof_n_residuals.observed;
    let private_cli_private_report_standalone_proof_n_omitted =
        private_cli_private_report_standalone_proof_n_residuals.omitted();
    let private_cli_private_report_standalone_proof_n_names = if json {
        render_named_residuals_json(&mut private_cli_private_report_standalone_proof_n_residuals)
    } else {
        render_named_residuals_human(&mut private_cli_private_report_standalone_proof_n_residuals)
    };
    let lean_name_hash_proof_observed = lean_name_hash_proof_residuals.observed;
    let lean_name_hash_proof_omitted = lean_name_hash_proof_residuals.omitted();
    let lean_name_hash_proof_names = if json {
        render_named_residuals_json(&mut lean_name_hash_proof_residuals)
    } else {
        render_named_residuals_human(&mut lean_name_hash_proof_residuals)
    };
    let lean_name_beq_match_observed = lean_name_beq_match_residuals.observed;
    let lean_name_beq_match_omitted = lean_name_beq_match_residuals.omitted();
    let lean_name_beq_match_names = if json {
        render_named_residuals_json(&mut lean_name_beq_match_residuals)
    } else {
        render_named_residuals_human(&mut lean_name_beq_match_residuals)
    };
    let private_lean_name_observed = private_lean_name_residuals.observed;
    let private_lean_name_omitted = private_lean_name_residuals.omitted();
    let private_lean_name_names = if json {
        render_named_residuals_json(&mut private_lean_name_residuals)
    } else {
        render_named_residuals_human(&mut private_lean_name_residuals)
    };
    let private_init_prelude_observed = private_init_prelude_residuals.observed;
    let private_init_prelude_omitted = private_init_prelude_residuals.omitted();
    let private_init_prelude_names = if json {
        render_named_residuals_json(&mut private_init_prelude_residuals)
    } else {
        render_named_residuals_human(&mut private_init_prelude_residuals)
    };
    let private_init_observed = private_init_residuals.observed;
    let private_init_omitted = private_init_residuals.omitted();
    let private_init_names = if json {
        render_named_residuals_json(&mut private_init_residuals)
    } else {
        render_named_residuals_human(&mut private_init_residuals)
    };
    let list_to_array_aux_match_observed = list_to_array_aux_match_residuals.observed;
    let list_to_array_aux_match_omitted = list_to_array_aux_match_residuals.omitted();
    let list_to_array_aux_match_names = if json {
        render_named_residuals_json(&mut list_to_array_aux_match_residuals)
    } else {
        render_named_residuals_human(&mut list_to_array_aux_match_residuals)
    };
    let private_init_data_list_to_array_observed =
        private_init_data_list_to_array_residuals.observed;
    let private_init_data_list_to_array_omitted =
        private_init_data_list_to_array_residuals.omitted();
    let private_init_data_list_to_array_names = if json {
        render_named_residuals_json(&mut private_init_data_list_to_array_residuals)
    } else {
        render_named_residuals_human(&mut private_init_data_list_to_array_residuals)
    };
    let private_init_data_list_observed = private_init_data_list_residuals.observed;
    let private_init_data_list_omitted = private_init_data_list_residuals.omitted();
    let private_init_data_list_names = if json {
        render_named_residuals_json(&mut private_init_data_list_residuals)
    } else {
        render_named_residuals_human(&mut private_init_data_list_residuals)
    };
    let private_init_data_observed = private_init_data_residuals.observed;
    let private_init_data_omitted = private_init_data_residuals.omitted();
    let private_init_data_names = if json {
        render_named_residuals_json(&mut private_init_data_residuals)
    } else {
        render_named_residuals_human(&mut private_init_data_residuals)
    };
    let core_observables_syntax_match_observed = core_observables_syntax_match_residuals.observed;
    let core_observables_syntax_match_omitted = core_observables_syntax_match_residuals.omitted();
    let core_observables_syntax_match_names = if json {
        render_named_residuals_json(&mut core_observables_syntax_match_residuals)
    } else {
        render_named_residuals_human(&mut core_observables_syntax_match_residuals)
    };
    let private_lean_syntax_observed = private_lean_syntax_residuals.observed;
    let private_lean_syntax_omitted = private_lean_syntax_residuals.omitted();
    let private_lean_syntax_names = if json {
        render_named_residuals_json(&mut private_lean_syntax_residuals)
    } else {
        render_named_residuals_human(&mut private_lean_syntax_residuals)
    };
    let array_map_m_proof_observed = array_map_m_proof_residuals.observed;
    let array_map_m_proof_omitted = array_map_m_proof_residuals.omitted();
    let array_map_m_proof_names = if json {
        render_named_residuals_json(&mut array_map_m_proof_residuals)
    } else {
        render_named_residuals_human(&mut array_map_m_proof_residuals)
    };
    let array_map_m_go_observed = array_map_m_go_residuals.observed;
    let array_map_m_go_omitted = array_map_m_go_residuals.omitted();
    let array_map_m_go_names = if json {
        render_named_residuals_json(&mut array_map_m_go_residuals)
    } else {
        render_named_residuals_human(&mut array_map_m_go_residuals)
    };
    let private_array_map_m_observed = private_array_map_m_residuals.observed;
    let private_array_map_m_omitted = private_array_map_m_residuals.omitted();
    let private_array_map_m_names = if json {
        render_named_residuals_json(&mut private_array_map_m_residuals)
    } else {
        render_named_residuals_human(&mut private_array_map_m_residuals)
    };
    let private_go_observed = private_go_residuals.observed;
    let private_go_omitted = private_go_residuals.omitted();
    let private_go_names = if json {
        render_named_residuals_json(&mut private_go_residuals)
    } else {
        render_named_residuals_human(&mut private_go_residuals)
    };
    let string_extra_unsafe_rec_observed = string_extra_unsafe_rec_residuals.observed;
    let string_extra_unsafe_rec_omitted = string_extra_unsafe_rec_residuals.omitted();
    let string_extra_unsafe_rec_names = if json {
        render_named_residuals_json(&mut string_extra_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut string_extra_unsafe_rec_residuals)
    };
    let merge_sort_companion_only_unsafe_rec_observed =
        merge_sort_companion_only_unsafe_rec_residuals.observed;
    let merge_sort_companion_only_unsafe_rec_omitted =
        merge_sort_companion_only_unsafe_rec_residuals.omitted();
    let merge_sort_companion_only_unsafe_rec_names = if json {
        render_named_residuals_json(&mut merge_sort_companion_only_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut merge_sort_companion_only_unsafe_rec_residuals)
    };
    let merge_sort_internal_merge_unsafe_rec_observed =
        merge_sort_internal_merge_unsafe_rec_residuals.observed;
    let merge_sort_internal_merge_unsafe_rec_omitted =
        merge_sort_internal_merge_unsafe_rec_residuals.omitted();
    let merge_sort_internal_merge_unsafe_rec_names = if json {
        render_named_residuals_json(&mut merge_sort_internal_merge_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut merge_sort_internal_merge_unsafe_rec_residuals)
    };
    let private_loop_match_one_observed = private_loop_match_one_residuals.observed;
    let private_loop_match_one_omitted = private_loop_match_one_residuals.omitted();
    let private_loop_match_one_names = if json {
        render_named_residuals_json(&mut private_loop_match_one_residuals)
    } else {
        render_named_residuals_human(&mut private_loop_match_one_residuals)
    };
    let private_loop_match_n_observed = private_loop_match_n_residuals.observed;
    let private_loop_match_n_omitted = private_loop_match_n_residuals.omitted();
    let private_loop_match_n_names = if json {
        render_named_residuals_json(&mut private_loop_match_n_residuals)
    } else {
        render_named_residuals_human(&mut private_loop_match_n_residuals)
    };
    let private_loop_unsafe_rec_observed = private_loop_unsafe_rec_residuals.observed;
    let private_loop_unsafe_rec_omitted = private_loop_unsafe_rec_residuals.omitted();
    let private_loop_unsafe_rec_names = if json {
        render_named_residuals_json(&mut private_loop_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut private_loop_unsafe_rec_residuals)
    };
    let private_loop_eq_def_observed = private_loop_eq_def_residuals.observed;
    let private_loop_eq_def_omitted = private_loop_eq_def_residuals.omitted();
    let private_loop_eq_def_names = if json {
        render_named_residuals_json(&mut private_loop_eq_def_residuals)
    } else {
        render_named_residuals_human(&mut private_loop_eq_def_residuals)
    };
    let private_insert_idx_loop_unary_observed = private_insert_idx_loop_unary_residuals.observed;
    let private_insert_idx_loop_unary_omitted = private_insert_idx_loop_unary_residuals.omitted();
    let private_insert_idx_loop_unary_names = if json {
        render_named_residuals_json(&mut private_insert_idx_loop_unary_residuals)
    } else {
        render_named_residuals_human(&mut private_insert_idx_loop_unary_residuals)
    };
    let private_unary_observed = private_unary_residuals.observed;
    let private_unary_omitted = private_unary_residuals.omitted();
    let private_unary_names = if json {
        render_named_residuals_json(&mut private_unary_residuals)
    } else {
        render_named_residuals_human(&mut private_unary_residuals)
    };
    let private_merge_sort_tr_unsafe_rec_observed =
        private_merge_sort_tr_unsafe_rec_residuals.observed;
    let private_merge_sort_tr_unsafe_rec_omitted =
        private_merge_sort_tr_unsafe_rec_residuals.omitted();
    let private_merge_sort_tr_unsafe_rec_names = if json {
        render_named_residuals_json(&mut private_merge_sort_tr_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut private_merge_sort_tr_unsafe_rec_residuals)
    };
    let private_run_unsafe_rec_observed = private_run_unsafe_rec_residuals.observed;
    let private_run_unsafe_rec_omitted = private_run_unsafe_rec_residuals.omitted();
    let private_run_unsafe_rec_names = if json {
        render_named_residuals_json(&mut private_run_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut private_run_unsafe_rec_residuals)
    };
    let private_go_unsafe_rec_observed = private_go_unsafe_rec_residuals.observed;
    let private_go_unsafe_rec_omitted = private_go_unsafe_rec_residuals.omitted();
    let private_go_unsafe_rec_names = if json {
        render_named_residuals_json(&mut private_go_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut private_go_unsafe_rec_residuals)
    };
    let private_merge_tr_go_unsafe_rec_observed = private_merge_tr_go_unsafe_rec_residuals.observed;
    let private_merge_tr_go_unsafe_rec_omitted = private_merge_tr_go_unsafe_rec_residuals.omitted();
    let private_merge_tr_go_unsafe_rec_names = if json {
        render_named_residuals_json(&mut private_merge_tr_go_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut private_merge_tr_go_unsafe_rec_residuals)
    };
    let private_split_rev_at_go_unsafe_rec_observed =
        private_split_rev_at_go_unsafe_rec_residuals.observed;
    let private_split_rev_at_go_unsafe_rec_omitted =
        private_split_rev_at_go_unsafe_rec_residuals.omitted();
    let private_split_rev_at_go_unsafe_rec_names = if json {
        render_named_residuals_json(&mut private_split_rev_at_go_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut private_split_rev_at_go_unsafe_rec_residuals)
    };
    let merge_sort_internal_split_traversal_unsafe_rec_observed =
        merge_sort_internal_split_traversal_unsafe_rec_residuals.observed;
    let merge_sort_internal_split_traversal_unsafe_rec_omitted =
        merge_sort_internal_split_traversal_unsafe_rec_residuals.omitted();
    let merge_sort_internal_split_traversal_unsafe_rec_names = if json {
        render_named_residuals_json(&mut merge_sort_internal_split_traversal_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut merge_sort_internal_split_traversal_unsafe_rec_residuals)
    };
    let private_find_leading_spaces_consume_unsafe_rec_observed =
        private_find_leading_spaces_consume_unsafe_rec_residuals.observed;
    let private_find_leading_spaces_consume_unsafe_rec_omitted =
        private_find_leading_spaces_consume_unsafe_rec_residuals.omitted();
    let private_find_leading_spaces_consume_unsafe_rec_names = if json {
        render_named_residuals_json(&mut private_find_leading_spaces_consume_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut private_find_leading_spaces_consume_unsafe_rec_residuals)
    };
    let private_find_leading_spaces_next_line_unsafe_rec_observed =
        private_find_leading_spaces_next_line_unsafe_rec_residuals.observed;
    let private_find_leading_spaces_next_line_unsafe_rec_omitted =
        private_find_leading_spaces_next_line_unsafe_rec_residuals.omitted();
    let private_find_leading_spaces_next_line_unsafe_rec_names = if json {
        render_named_residuals_json(&mut private_find_leading_spaces_next_line_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(
            &mut private_find_leading_spaces_next_line_unsafe_rec_residuals,
        )
    };
    let core_observables_loop_unsafe_rec_observed =
        core_observables_loop_unsafe_rec_residuals.observed;
    let core_observables_loop_unsafe_rec_omitted =
        core_observables_loop_unsafe_rec_residuals.omitted();
    let core_observables_loop_unsafe_rec_names = if json {
        render_named_residuals_json(&mut core_observables_loop_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut core_observables_loop_unsafe_rec_residuals)
    };
    let stdout = if json {
        format!(
            concat!(
                "{{\"schema\":{},\"outcome\":\"complete\",\"authority\":{},\"trust\":\"recheck\",",
                "\"policy\":{},\"policySchema\":{},\"attestable\":{},\"g1Eligible\":{},\"checkerPolicy\":{},",
                "\"scope\":\"decoded-declarations\",\"artifactBytes\":{},",
                "\"declarationsChecked\":{},\"dependencyOrderDerived\":true,",
                "\"decodedPrivateAuxiliaries\":{},",
                "\"decodedPrivateAuxiliaryNames\":{},",
                "\"decodedPrivateLoopAuxiliaries\":{{\"observed\":{},\"names\":{},\"omitted\":{},\"missing\":{}}},",
                "\"privateCompanionResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{},\"missing\":{}}},",
                "\"privateCliPrivateReportLoopResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateCliPrivateReportResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"coreObservablesLoopResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateEqDefMatchResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateMatchNResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateCliPrivateReportMatchResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateCliPrivateReportEquationResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateEqDefResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateEqNResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateUnsafeRecSunfoldResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateSunfoldFResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateCliPrivateReportSunfoldFResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateCliPrivateReportFResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateCliPrivateReportImplementationAuxResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateSunfoldResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateInitUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateInitDataUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateInitPreludeUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateCliPrivateReportUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateCliPrivateReportStandaloneUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateLoopProofResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateStandaloneProofNResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateProofNResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateInitProofNResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateInitDataProofNResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateInitPreludeProofNResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateCliPrivateReportProofResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateCliPrivateReportStandaloneProofNResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"leanNameHashProofResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"leanNameBeqMatchResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateLeanNameResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateInitPreludeResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateInitResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"listToArrayAuxMatchResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateInitDataListToArrayResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateInitDataListResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateInitDataResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"coreObservablesSyntaxMatchResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateLeanSyntaxResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"arrayMapMProofResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"arrayMapMGoResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateArrayMapMResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateGoResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"stringExtraUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"mergeSortCompanionOnlyUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"mergeSortInternalMergeUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateLoopMatchOneResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateLoopMatchNResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateLoopUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateLoopEqDefResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateInsertIdxLoopUnaryResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateUnaryResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateMergeSortTRUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateRunUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateGoUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateMergeTrGoUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateSplitRevAtGoUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"mergeSortInternalSplitTraversalUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateFindLeadingSpacesConsumeUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateFindLeadingSpacesNextLineUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"coreObservablesLoopUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"baseLogicalRoot\":{},\"resultLogicalRoot\":{},",
                "\"module\":{{\"isModulePart\":{},\"imports\":0,",
                "\"extensionBlocksObserved\":{},\"extensionsInterpreted\":false,",
                "\"companionPartsLoaded\":{}}},",
                "\"k2Checked\":false,\"g1Satisfied\":false}}\n"
            ),
            json_string(CHECK_OLEAN_SCHEMA),
            policy_summary.attestable,
            json_string(policy_summary.policy.as_str()),
            json_string(policy_summary.schema),
            policy_summary.attestable,
            policy_summary.policy.is_g1_eligible(),
            checker_policy_summary_json(&policy_summary),
            bytes,
            constants,
            private_auxiliaries,
            private_companion_names,
            private_loop_observed,
            private_loop_names,
            private_loop_omitted,
            private_loop_missing,
            private_companion_observed,
            private_companion_names,
            private_companion_omitted,
            private_companion_missing,
            private_cli_private_report_loop_observed,
            private_cli_private_report_loop_names,
            private_cli_private_report_loop_omitted,
            private_cli_private_report_observed,
            private_cli_private_report_names,
            private_cli_private_report_omitted,
            core_observables_loop_observed,
            core_observables_loop_names,
            core_observables_loop_omitted,
            private_equation_observed,
            private_equation_names,
            private_equation_omitted,
            private_match_n_observed,
            private_match_n_names,
            private_match_n_omitted,
            private_cli_private_report_match_observed,
            private_cli_private_report_match_names,
            private_cli_private_report_match_omitted,
            private_cli_private_report_equation_observed,
            private_cli_private_report_equation_names,
            private_cli_private_report_equation_omitted,
            private_eq_def_observed,
            private_eq_def_names,
            private_eq_def_omitted,
            private_eq_n_observed,
            private_eq_n_names,
            private_eq_n_omitted,
            private_unsafe_observed,
            private_unsafe_names,
            private_unsafe_omitted,
            private_sunfold_f_observed,
            private_sunfold_f_names,
            private_sunfold_f_omitted,
            private_cli_private_report_sunfold_f_observed,
            private_cli_private_report_sunfold_f_names,
            private_cli_private_report_sunfold_f_omitted,
            private_cli_private_report_f_observed,
            private_cli_private_report_f_names,
            private_cli_private_report_f_omitted,
            private_cli_private_report_implementation_aux_observed,
            private_cli_private_report_implementation_aux_names,
            private_cli_private_report_implementation_aux_omitted,
            private_sunfold_observed,
            private_sunfold_names,
            private_sunfold_omitted,
            private_unsafe_rec_observed,
            private_unsafe_rec_names,
            private_unsafe_rec_omitted,
            private_init_unsafe_rec_observed,
            private_init_unsafe_rec_names,
            private_init_unsafe_rec_omitted,
            private_init_data_unsafe_rec_observed,
            private_init_data_unsafe_rec_names,
            private_init_data_unsafe_rec_omitted,
            private_init_prelude_unsafe_rec_observed,
            private_init_prelude_unsafe_rec_names,
            private_init_prelude_unsafe_rec_omitted,
            private_cli_private_report_unsafe_rec_observed,
            private_cli_private_report_unsafe_rec_names,
            private_cli_private_report_unsafe_rec_omitted,
            private_cli_private_report_standalone_unsafe_rec_observed,
            private_cli_private_report_standalone_unsafe_rec_names,
            private_cli_private_report_standalone_unsafe_rec_omitted,
            private_loop_proof_observed,
            private_loop_proof_names,
            private_loop_proof_omitted,
            private_standalone_proof_n_observed,
            private_standalone_proof_n_names,
            private_standalone_proof_n_omitted,
            private_proof_n_observed,
            private_proof_n_names,
            private_proof_n_omitted,
            private_init_proof_n_observed,
            private_init_proof_n_names,
            private_init_proof_n_omitted,
            private_init_data_proof_n_observed,
            private_init_data_proof_n_names,
            private_init_data_proof_n_omitted,
            private_init_prelude_proof_n_observed,
            private_init_prelude_proof_n_names,
            private_init_prelude_proof_n_omitted,
            private_cli_private_report_proof_observed,
            private_cli_private_report_proof_names,
            private_cli_private_report_proof_omitted,
            private_cli_private_report_standalone_proof_n_observed,
            private_cli_private_report_standalone_proof_n_names,
            private_cli_private_report_standalone_proof_n_omitted,
            lean_name_hash_proof_observed,
            lean_name_hash_proof_names,
            lean_name_hash_proof_omitted,
            lean_name_beq_match_observed,
            lean_name_beq_match_names,
            lean_name_beq_match_omitted,
            private_lean_name_observed,
            private_lean_name_names,
            private_lean_name_omitted,
            private_init_prelude_observed,
            private_init_prelude_names,
            private_init_prelude_omitted,
            private_init_observed,
            private_init_names,
            private_init_omitted,
            list_to_array_aux_match_observed,
            list_to_array_aux_match_names,
            list_to_array_aux_match_omitted,
            private_init_data_list_to_array_observed,
            private_init_data_list_to_array_names,
            private_init_data_list_to_array_omitted,
            private_init_data_list_observed,
            private_init_data_list_names,
            private_init_data_list_omitted,
            private_init_data_observed,
            private_init_data_names,
            private_init_data_omitted,
            core_observables_syntax_match_observed,
            core_observables_syntax_match_names,
            core_observables_syntax_match_omitted,
            private_lean_syntax_observed,
            private_lean_syntax_names,
            private_lean_syntax_omitted,
            array_map_m_proof_observed,
            array_map_m_proof_names,
            array_map_m_proof_omitted,
            array_map_m_go_observed,
            array_map_m_go_names,
            array_map_m_go_omitted,
            private_array_map_m_observed,
            private_array_map_m_names,
            private_array_map_m_omitted,
            private_go_observed,
            private_go_names,
            private_go_omitted,
            string_extra_unsafe_rec_observed,
            string_extra_unsafe_rec_names,
            string_extra_unsafe_rec_omitted,
            merge_sort_companion_only_unsafe_rec_observed,
            merge_sort_companion_only_unsafe_rec_names,
            merge_sort_companion_only_unsafe_rec_omitted,
            merge_sort_internal_merge_unsafe_rec_observed,
            merge_sort_internal_merge_unsafe_rec_names,
            merge_sort_internal_merge_unsafe_rec_omitted,
            private_loop_match_one_observed,
            private_loop_match_one_names,
            private_loop_match_one_omitted,
            private_loop_match_n_observed,
            private_loop_match_n_names,
            private_loop_match_n_omitted,
            private_loop_unsafe_rec_observed,
            private_loop_unsafe_rec_names,
            private_loop_unsafe_rec_omitted,
            private_loop_eq_def_observed,
            private_loop_eq_def_names,
            private_loop_eq_def_omitted,
            private_insert_idx_loop_unary_observed,
            private_insert_idx_loop_unary_names,
            private_insert_idx_loop_unary_omitted,
            private_unary_observed,
            private_unary_names,
            private_unary_omitted,
            private_merge_sort_tr_unsafe_rec_observed,
            private_merge_sort_tr_unsafe_rec_names,
            private_merge_sort_tr_unsafe_rec_omitted,
            private_run_unsafe_rec_observed,
            private_run_unsafe_rec_names,
            private_run_unsafe_rec_omitted,
            private_go_unsafe_rec_observed,
            private_go_unsafe_rec_names,
            private_go_unsafe_rec_omitted,
            private_merge_tr_go_unsafe_rec_observed,
            private_merge_tr_go_unsafe_rec_names,
            private_merge_tr_go_unsafe_rec_omitted,
            private_split_rev_at_go_unsafe_rec_observed,
            private_split_rev_at_go_unsafe_rec_names,
            private_split_rev_at_go_unsafe_rec_omitted,
            merge_sort_internal_split_traversal_unsafe_rec_observed,
            merge_sort_internal_split_traversal_unsafe_rec_names,
            merge_sort_internal_split_traversal_unsafe_rec_omitted,
            private_find_leading_spaces_consume_unsafe_rec_observed,
            private_find_leading_spaces_consume_unsafe_rec_names,
            private_find_leading_spaces_consume_unsafe_rec_omitted,
            private_find_leading_spaces_next_line_unsafe_rec_observed,
            private_find_leading_spaces_next_line_unsafe_rec_names,
            private_find_leading_spaces_next_line_unsafe_rec_omitted,
            core_observables_loop_unsafe_rec_observed,
            core_observables_loop_unsafe_rec_names,
            core_observables_loop_unsafe_rec_omitted,
            json_string(&checked.base_logical_root.to_string()),
            json_string(&checked.result_logical_root.to_string()),
            checked.decoded.module.is_module,
            extensions,
            checked.decoded.companion_parts_loaded,
        )
    } else {
        format!(
            concat!(
                "standalone .olean declaration check: complete\n",
                "authority: K1 + independent checker\n",
                "artifact bytes: {}\n",
                "declarations checked: {}\n",
                "decoded _private auxiliaries: {} (reporting only; not a G1 claim)\n",
                "decoded _private.loop auxiliaries: {} (reporting only; not a G1 claim)\n",
                "decoded _private.loop auxiliary names: {}\n",
                "decoded _private.loop auxiliary names omitted: {}\n",
                "decoded _private companion residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private companion residual names: {}\n",
                "decoded _private companion residual names omitted: {}\n",
                "decoded _private CliPrivateReport.loop residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private CliPrivateReport.loop residual names: {}\n",
                "decoded _private CliPrivateReport.loop residual names omitted: {}\n",
                "decoded _private CliPrivateReport residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private CliPrivateReport residual names: {}\n",
                "decoded _private CliPrivateReport residual names omitted: {}\n",
                "core-observables .loop residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "core-observables .loop residual names: {}\n",
                "core-observables .loop residual names omitted: {}\n",
                "decoded _private eq_def/match_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private eq_def/match_N residual names: {}\n",
                "decoded _private eq_def/match_N residual names omitted: {}\n",
                "decoded _private match_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private match_N residual names: {}\n",
                "decoded _private match_N residual names omitted: {}\n",
                "decoded _private CliPrivateReport.match_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private CliPrivateReport.match_N residual names: {}\n",
                "decoded _private CliPrivateReport.match_N residual names omitted: {}\n",
                "decoded _private CliPrivateReport equation residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private CliPrivateReport equation residual names: {}\n",
                "decoded _private CliPrivateReport equation residual names omitted: {}\n",
                "decoded _private eq_def residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private eq_def residual names: {}\n",
                "decoded _private eq_def residual names omitted: {}\n",
                "decoded _private eq_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private eq_N residual names: {}\n",
                "decoded _private eq_N residual names omitted: {}\n",
                "decoded _private _unsafe_rec/_sunfold residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private _unsafe_rec/_sunfold residual names: {}\n",
                "decoded _private _unsafe_rec/_sunfold residual names omitted: {}\n",
                "decoded _private _sunfold/_f residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private _sunfold/_f residual names: {}\n",
                "decoded _private _sunfold/_f residual names omitted: {}\n",
                "decoded _private CliPrivateReport _sunfold/_f residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private CliPrivateReport _sunfold/_f residual names: {}\n",
                "decoded _private CliPrivateReport _sunfold/_f residual names omitted: {}\n",
                "decoded _private CliPrivateReport _f residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private CliPrivateReport _f residual names: {}\n",
                "decoded _private CliPrivateReport _f residual names omitted: {}\n",
                "decoded _private CliPrivateReport direct implementation auxiliary residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private CliPrivateReport direct implementation auxiliary residual names: {}\n",
                "decoded _private CliPrivateReport direct implementation auxiliary residual names omitted: {}\n",
                "decoded _private _sunfold residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private _sunfold residual names: {}\n",
                "decoded _private _sunfold residual names omitted: {}\n",
                "decoded _private _unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private _unsafe_rec residual names: {}\n",
                "decoded _private _unsafe_rec residual names omitted: {}\n",
                "decoded _private Init _unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Init _unsafe_rec residual names: {}\n",
                "decoded _private Init _unsafe_rec residual names omitted: {}\n",
                "decoded _private Init.Data _unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Init.Data _unsafe_rec residual names: {}\n",
                "decoded _private Init.Data _unsafe_rec residual names omitted: {}\n",
                "decoded _private Init.Prelude _unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Init.Prelude _unsafe_rec residual names: {}\n",
                "decoded _private Init.Prelude _unsafe_rec residual names omitted: {}\n",
                "decoded _private CliPrivateReport _unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private CliPrivateReport _unsafe_rec residual names: {}\n",
                "decoded _private CliPrivateReport _unsafe_rec residual names omitted: {}\n",
                "decoded _private CliPrivateReport standalone _unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private CliPrivateReport standalone _unsafe_rec residual names: {}\n",
                "decoded _private CliPrivateReport standalone _unsafe_rec residual names omitted: {}\n",
                "decoded _private .loop._proof_* residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private .loop._proof_* residual names: {}\n",
                "decoded _private .loop._proof_* residual names omitted: {}\n",
                "decoded standalone _private _proof_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded standalone _private _proof_N residual names: {}\n",
                "decoded standalone _private _proof_N residual names omitted: {}\n",
                "decoded _private _proof_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private _proof_N residual names: {}\n",
                "decoded _private _proof_N residual names omitted: {}\n",
                "decoded _private Init _proof_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Init _proof_N residual names: {}\n",
                "decoded _private Init _proof_N residual names omitted: {}\n",
                "decoded _private Init.Data _proof_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Init.Data _proof_N residual names: {}\n",
                "decoded _private Init.Data _proof_N residual names omitted: {}\n",
                "decoded _private Init.Prelude _proof_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Init.Prelude _proof_N residual names: {}\n",
                "decoded _private Init.Prelude _proof_N residual names omitted: {}\n",
                "decoded _private CliPrivateReport _proof_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private CliPrivateReport _proof_N residual names: {}\n",
                "decoded _private CliPrivateReport _proof_N residual names omitted: {}\n",
                "decoded _private CliPrivateReport standalone _proof_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private CliPrivateReport standalone _proof_N residual names: {}\n",
                "decoded _private CliPrivateReport standalone _proof_N residual names omitted: {}\n",
                "decoded _private Lean.Name.hash._proof_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Lean.Name.hash._proof_N residual names: {}\n",
                "decoded _private Lean.Name.hash._proof_N residual names omitted: {}\n",
                "decoded _private Lean.Name.beq.match_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Lean.Name.beq.match_N residual names: {}\n",
                "decoded _private Lean.Name.beq.match_N residual names omitted: {}\n",
                "decoded _private Lean.Name residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Lean.Name residual names: {}\n",
                "decoded _private Lean.Name residual names omitted: {}\n",
                "decoded _private Init.Prelude residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Init.Prelude residual names: {}\n",
                "decoded _private Init.Prelude residual names omitted: {}\n",
                "decoded _private Init residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Init residual names: {}\n",
                "decoded _private Init residual names omitted: {}\n",
                "decoded _private List.toArrayAux.match_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private List.toArrayAux.match_N residual names: {}\n",
                "decoded _private List.toArrayAux.match_N residual names omitted: {}\n",
                "decoded _private Init.Data.List.ToArrayImpl residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Init.Data.List.ToArrayImpl residual names: {}\n",
                "decoded _private Init.Data.List.ToArrayImpl residual names omitted: {}\n",
                "decoded _private Init.Data.List residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Init.Data.List residual names: {}\n",
                "decoded _private Init.Data.List residual names omitted: {}\n",
                "decoded _private Init.Data residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Init.Data residual names: {}\n",
                "decoded _private Init.Data residual names omitted: {}\n",
                "core-observables Lean.Syntax match_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "core-observables Lean.Syntax match_N residual names: {}\n",
                "core-observables Lean.Syntax match_N residual names omitted: {}\n",
                "decoded _private Lean.Syntax residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Lean.Syntax residual names: {}\n",
                "decoded _private Lean.Syntax residual names omitted: {}\n",
                "decoded _private Array.mapM'._proof_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Array.mapM'._proof_N residual names: {}\n",
                "decoded _private Array.mapM'._proof_N residual names omitted: {}\n",
                "decoded _private Array.mapM'.go residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Array.mapM'.go residual names: {}\n",
                "decoded _private Array.mapM'.go residual names omitted: {}\n",
                "decoded _private Array.mapM' residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Array.mapM' residual names: {}\n",
                "decoded _private Array.mapM' residual names omitted: {}\n",
                "decoded _private .go residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private .go residual names: {}\n",
                "decoded _private .go residual names omitted: {}\n",
                "decoded _private String.findLeadingSpacesSize _unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private String.findLeadingSpacesSize _unsafe_rec residual names: {}\n",
                "decoded _private String.findLeadingSpacesSize _unsafe_rec residual names omitted: {}\n",
                "decoded _private List.MergeSort companion-only _unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private List.MergeSort companion-only _unsafe_rec residual names: {}\n",
                "decoded _private List.MergeSort companion-only _unsafe_rec residual names omitted: {}\n",
                "decoded _private List.MergeSort internal merge _unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private List.MergeSort internal merge _unsafe_rec residual names: {}\n",
                "decoded _private List.MergeSort internal merge _unsafe_rec residual names omitted: {}\n",
                "decoded _private .loop.match_1 residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private .loop.match_1 residual names: {}\n",
                "decoded _private .loop.match_1 residual names omitted: {}\n",
                "decoded _private .loop.match_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private .loop.match_N residual names: {}\n",
                "decoded _private .loop.match_N residual names omitted: {}\n",
                "decoded _private .loop._unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private .loop._unsafe_rec residual names: {}\n",
                "decoded _private .loop._unsafe_rec residual names omitted: {}\n",
                "decoded _private .loop.eq_def residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private .loop.eq_def residual names: {}\n",
                "decoded _private .loop.eq_def residual names omitted: {}\n",
                "decoded _private insertIdx.loop._unary residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private insertIdx.loop._unary residual names: {}\n",
                "decoded _private insertIdx.loop._unary residual names omitted: {}\n",
                "decoded _private _unary residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private _unary residual names: {}\n",
                "decoded _private _unary residual names omitted: {}\n",
                "decoded _private mergeSortTR._unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private mergeSortTR._unsafe_rec residual names: {}\n",
                "decoded _private mergeSortTR._unsafe_rec residual names omitted: {}\n",
                "decoded _private .run._unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private .run._unsafe_rec residual names: {}\n",
                "decoded _private .run._unsafe_rec residual names omitted: {}\n",
                "decoded _private .go._unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private .go._unsafe_rec residual names: {}\n",
                "decoded _private .go._unsafe_rec residual names omitted: {}\n",
                "decoded _private mergeTR.go._unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private mergeTR.go._unsafe_rec residual names: {}\n",
                "decoded _private mergeTR.go._unsafe_rec residual names omitted: {}\n",
                "decoded _private splitRevAt.go._unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private splitRevAt.go._unsafe_rec residual names: {}\n",
                "decoded _private splitRevAt.go._unsafe_rec residual names omitted: {}\n",
                "decoded _private List.MergeSort internal split traversal _unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private List.MergeSort internal split traversal _unsafe_rec residual names: {}\n",
                "decoded _private List.MergeSort internal split traversal _unsafe_rec residual names omitted: {}\n",
                "decoded _private String.findLeadingSpacesSize.consumeSpaces._unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private String.findLeadingSpacesSize.consumeSpaces._unsafe_rec residual names: {}\n",
                "decoded _private String.findLeadingSpacesSize.consumeSpaces._unsafe_rec residual names omitted: {}\n",
                "decoded _private String.findLeadingSpacesSize.findNextLine._unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private String.findLeadingSpacesSize.findNextLine._unsafe_rec residual names: {}\n",
                "decoded _private String.findLeadingSpacesSize.findNextLine._unsafe_rec residual names omitted: {}\n",
                "core-observables Lean.Syntax .loop._unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "core-observables Lean.Syntax .loop._unsafe_rec residual names: {}\n",
                "core-observables Lean.Syntax .loop._unsafe_rec residual names omitted: {}\n",
                "dependency order: derived\n",
                "base logical root: {}\n",
                "result logical root: {}\n",
                "extension blocks observed: {} (not interpreted)\n",
                "companion artifact parts loaded: {}\n",
                "{}",
                "K2 checked: no\n",
                "G1 satisfied: no\n"
            ),
            bytes,
            constants,
            private_auxiliaries,
            private_loop_observed,
            private_loop_names,
            private_loop_omitted,
            private_companion_observed,
            private_companion_names,
            private_companion_omitted,
            private_cli_private_report_loop_observed,
            private_cli_private_report_loop_names,
            private_cli_private_report_loop_omitted,
            private_cli_private_report_observed,
            private_cli_private_report_names,
            private_cli_private_report_omitted,
            core_observables_loop_observed,
            core_observables_loop_names,
            core_observables_loop_omitted,
            private_equation_observed,
            private_equation_names,
            private_equation_omitted,
            private_match_n_observed,
            private_match_n_names,
            private_match_n_omitted,
            private_cli_private_report_match_observed,
            private_cli_private_report_match_names,
            private_cli_private_report_match_omitted,
            private_cli_private_report_equation_observed,
            private_cli_private_report_equation_names,
            private_cli_private_report_equation_omitted,
            private_eq_def_observed,
            private_eq_def_names,
            private_eq_def_omitted,
            private_eq_n_observed,
            private_eq_n_names,
            private_eq_n_omitted,
            private_unsafe_observed,
            private_unsafe_names,
            private_unsafe_omitted,
            private_sunfold_f_observed,
            private_sunfold_f_names,
            private_sunfold_f_omitted,
            private_cli_private_report_sunfold_f_observed,
            private_cli_private_report_sunfold_f_names,
            private_cli_private_report_sunfold_f_omitted,
            private_cli_private_report_f_observed,
            private_cli_private_report_f_names,
            private_cli_private_report_f_omitted,
            private_cli_private_report_implementation_aux_observed,
            private_cli_private_report_implementation_aux_names,
            private_cli_private_report_implementation_aux_omitted,
            private_sunfold_observed,
            private_sunfold_names,
            private_sunfold_omitted,
            private_unsafe_rec_observed,
            private_unsafe_rec_names,
            private_unsafe_rec_omitted,
            private_init_unsafe_rec_observed,
            private_init_unsafe_rec_names,
            private_init_unsafe_rec_omitted,
            private_init_data_unsafe_rec_observed,
            private_init_data_unsafe_rec_names,
            private_init_data_unsafe_rec_omitted,
            private_init_prelude_unsafe_rec_observed,
            private_init_prelude_unsafe_rec_names,
            private_init_prelude_unsafe_rec_omitted,
            private_cli_private_report_unsafe_rec_observed,
            private_cli_private_report_unsafe_rec_names,
            private_cli_private_report_unsafe_rec_omitted,
            private_cli_private_report_standalone_unsafe_rec_observed,
            private_cli_private_report_standalone_unsafe_rec_names,
            private_cli_private_report_standalone_unsafe_rec_omitted,
            private_loop_proof_observed,
            private_loop_proof_names,
            private_loop_proof_omitted,
            private_standalone_proof_n_observed,
            private_standalone_proof_n_names,
            private_standalone_proof_n_omitted,
            private_proof_n_observed,
            private_proof_n_names,
            private_proof_n_omitted,
            private_init_proof_n_observed,
            private_init_proof_n_names,
            private_init_proof_n_omitted,
            private_init_data_proof_n_observed,
            private_init_data_proof_n_names,
            private_init_data_proof_n_omitted,
            private_init_prelude_proof_n_observed,
            private_init_prelude_proof_n_names,
            private_init_prelude_proof_n_omitted,
            private_cli_private_report_proof_observed,
            private_cli_private_report_proof_names,
            private_cli_private_report_proof_omitted,
            private_cli_private_report_standalone_proof_n_observed,
            private_cli_private_report_standalone_proof_n_names,
            private_cli_private_report_standalone_proof_n_omitted,
            lean_name_hash_proof_observed,
            lean_name_hash_proof_names,
            lean_name_hash_proof_omitted,
            lean_name_beq_match_observed,
            lean_name_beq_match_names,
            lean_name_beq_match_omitted,
            private_lean_name_observed,
            private_lean_name_names,
            private_lean_name_omitted,
            private_init_prelude_observed,
            private_init_prelude_names,
            private_init_prelude_omitted,
            private_init_observed,
            private_init_names,
            private_init_omitted,
            list_to_array_aux_match_observed,
            list_to_array_aux_match_names,
            list_to_array_aux_match_omitted,
            private_init_data_list_to_array_observed,
            private_init_data_list_to_array_names,
            private_init_data_list_to_array_omitted,
            private_init_data_list_observed,
            private_init_data_list_names,
            private_init_data_list_omitted,
            private_init_data_observed,
            private_init_data_names,
            private_init_data_omitted,
            core_observables_syntax_match_observed,
            core_observables_syntax_match_names,
            core_observables_syntax_match_omitted,
            private_lean_syntax_observed,
            private_lean_syntax_names,
            private_lean_syntax_omitted,
            array_map_m_proof_observed,
            array_map_m_proof_names,
            array_map_m_proof_omitted,
            array_map_m_go_observed,
            array_map_m_go_names,
            array_map_m_go_omitted,
            private_array_map_m_observed,
            private_array_map_m_names,
            private_array_map_m_omitted,
            private_go_observed,
            private_go_names,
            private_go_omitted,
            string_extra_unsafe_rec_observed,
            string_extra_unsafe_rec_names,
            string_extra_unsafe_rec_omitted,
            merge_sort_companion_only_unsafe_rec_observed,
            merge_sort_companion_only_unsafe_rec_names,
            merge_sort_companion_only_unsafe_rec_omitted,
            merge_sort_internal_merge_unsafe_rec_observed,
            merge_sort_internal_merge_unsafe_rec_names,
            merge_sort_internal_merge_unsafe_rec_omitted,
            private_loop_match_one_observed,
            private_loop_match_one_names,
            private_loop_match_one_omitted,
            private_loop_match_n_observed,
            private_loop_match_n_names,
            private_loop_match_n_omitted,
            private_loop_unsafe_rec_observed,
            private_loop_unsafe_rec_names,
            private_loop_unsafe_rec_omitted,
            private_loop_eq_def_observed,
            private_loop_eq_def_names,
            private_loop_eq_def_omitted,
            private_insert_idx_loop_unary_observed,
            private_insert_idx_loop_unary_names,
            private_insert_idx_loop_unary_omitted,
            private_unary_observed,
            private_unary_names,
            private_unary_omitted,
            private_merge_sort_tr_unsafe_rec_observed,
            private_merge_sort_tr_unsafe_rec_names,
            private_merge_sort_tr_unsafe_rec_omitted,
            private_run_unsafe_rec_observed,
            private_run_unsafe_rec_names,
            private_run_unsafe_rec_omitted,
            private_go_unsafe_rec_observed,
            private_go_unsafe_rec_names,
            private_go_unsafe_rec_omitted,
            private_merge_tr_go_unsafe_rec_observed,
            private_merge_tr_go_unsafe_rec_names,
            private_merge_tr_go_unsafe_rec_omitted,
            private_split_rev_at_go_unsafe_rec_observed,
            private_split_rev_at_go_unsafe_rec_names,
            private_split_rev_at_go_unsafe_rec_omitted,
            merge_sort_internal_split_traversal_unsafe_rec_observed,
            merge_sort_internal_split_traversal_unsafe_rec_names,
            merge_sort_internal_split_traversal_unsafe_rec_omitted,
            private_find_leading_spaces_consume_unsafe_rec_observed,
            private_find_leading_spaces_consume_unsafe_rec_names,
            private_find_leading_spaces_consume_unsafe_rec_omitted,
            private_find_leading_spaces_next_line_unsafe_rec_observed,
            private_find_leading_spaces_next_line_unsafe_rec_names,
            private_find_leading_spaces_next_line_unsafe_rec_omitted,
            core_observables_loop_unsafe_rec_observed,
            core_observables_loop_unsafe_rec_names,
            core_observables_loop_unsafe_rec_omitted,
            checked.base_logical_root,
            checked.result_logical_root,
            extensions,
            if checked.decoded.companion_parts_loaded {
                "yes"
            } else {
                "no"
            },
            checker_policy_summary_human(&policy_summary),
        )
    };
    MultiplexerOutput::success(stdout)
}

#[cfg(test)]
fn check_olean_bytes(bytes: Vec<u8>, max_bytes: usize, json: bool) -> MultiplexerOutput {
    check_olean_part_bytes(
        bytes,
        None,
        None,
        check_olean_limits(max_bytes, None, fln::VerificationPolicy::Release),
        json,
    )
}

fn check_olean_part_bytes(
    bytes: Vec<u8>,
    server_bytes: Option<Vec<u8>>,
    private_bytes: Option<Vec<u8>>,
    limits: fln::OleanCheckLimits,
    json: bool,
) -> MultiplexerOutput {
    let policy = limits.admission.policy;
    let total_bytes = [
        Some(bytes.len()),
        server_bytes.as_ref().map(Vec::len),
        private_bytes.as_ref().map(Vec::len),
    ]
    .into_iter()
    .flatten()
    .fold(0_usize, usize::saturating_add);
    let worker = match std::thread::Builder::new()
        .name("fln-check-olean".to_owned())
        .stack_size(OLEAN_CHECK_KERNEL_STACK_BYTES)
        .spawn(move || {
            let engine = fln::Engine::from_environment(fln::Environment::new());
            match engine.check_olean_artifact_parts(
                &bytes,
                server_bytes.as_deref(),
                private_bytes.as_deref(),
                &fln::KVMap::new(),
                limits,
            ) {
                Ok(fln::Outcome::Complete(checked)) => {
                    render_check_olean_success(total_bytes, &checked, policy, json)
                }
                Ok(fln::Outcome::Inconclusive(reason)) => check_olean_failure_with_policy(
                    "inconclusive",
                    &format!("{reason:?}"),
                    false,
                    Some(policy),
                    json,
                    3,
                ),
                Ok(fln::Outcome::InternalFault(fault)) => check_olean_failure_with_policy(
                    "internal-fault",
                    &format!("{fault:?}"),
                    false,
                    Some(policy),
                    json,
                    4,
                ),
                Err(error) => {
                    let (class, authority, exit_code) = check_olean_error_disposition(&error);
                    check_olean_failure_with_policy(
                        class,
                        &error.to_string(),
                        authority && policy.is_attestable(),
                        Some(policy),
                        json,
                        exit_code,
                    )
                }
            }
        }) {
        Ok(worker) => worker,
        Err(error) => {
            return check_olean_failure_with_policy(
                "internal-fault",
                &format!("could not start bounded kernel worker: {error}"),
                false,
                Some(policy),
                json,
                4,
            );
        }
    };
    match worker.join() {
        Ok(output) => output,
        Err(_) => check_olean_failure_with_policy(
            "internal-fault",
            "bounded kernel worker panicked",
            false,
            Some(policy),
            json,
            4,
        ),
    }
}

fn read_optional_olean_companion(
    path: &Path,
    max_bytes: usize,
) -> Result<Option<Vec<u8>>, BoundedReadFailure> {
    let metadata = match std::fs::symlink_metadata(path) {
        Ok(metadata) => metadata,
        Err(error) if matches!(error.kind(), std::io::ErrorKind::NotFound) => return Ok(None),
        Err(error) => {
            return Err(BoundedReadFailure::Input {
                subject: ".olean companion part",
                detail: format!("cannot inspect {}: {error}", path.display()),
            });
        }
    };
    if metadata.file_type().is_symlink() {
        return Err(BoundedReadFailure::Input {
            subject: ".olean companion part",
            detail: format!("refusing symlink {}", path.display()),
        });
    }
    if !metadata.is_file() {
        return Err(BoundedReadFailure::Input {
            subject: ".olean companion part",
            detail: format!("{} is not a regular file", path.display()),
        });
    }
    read_bounded(path, max_bytes, ".olean artifact chain").map(Some)
}

fn read_optional_olean_companion_cumulative(
    path: &Path,
    total_bytes: &mut usize,
    max_bytes: usize,
) -> Result<Option<Vec<u8>>, BoundedReadFailure> {
    let remaining = max_bytes.saturating_sub(*total_bytes);
    let bytes = read_optional_olean_companion(path, remaining).map_err(|error| match error {
        BoundedReadFailure::TooLarge {
            subject, observed, ..
        } => BoundedReadFailure::TooLarge {
            subject,
            observed: total_bytes.saturating_add(observed),
            limit: max_bytes,
        },
        other => other,
    })?;
    if let Some(bytes) = &bytes {
        *total_bytes = total_bytes.saturating_add(bytes.len());
    }
    Ok(bytes)
}

#[derive(Debug)]
struct NamedOleanBytes {
    name: fln::Name,
    bytes: Vec<u8>,
    server_bytes: Option<Vec<u8>>,
    private_bytes: Option<Vec<u8>>,
}

fn module_name_from_relative(path: &Path) -> Result<fln::Name, String> {
    let without_extension = path.with_extension("");
    let mut components = Vec::new();
    for component in without_extension.components() {
        let std::path::Component::Normal(component) = component else {
            return Err(format!(
                "module path {} is not a normalized relative path",
                path.display()
            ));
        };
        let Some(component) = component.to_str() else {
            return Err(format!(
                "module path {} contains a non-UTF-8 component",
                path.display()
            ));
        };
        if component.is_empty() {
            return Err(format!(
                "module path {} contains an empty component",
                path.display()
            ));
        }
        components.push(component.to_owned());
    }
    if components.is_empty() {
        return Err(format!(
            "module path {} has no name components",
            path.display()
        ));
    }
    Ok(fln::Name::from_components(
        components.iter().map(String::as_str),
    ))
}

struct OleanModulePaths {
    name: fln::Name,
    public: PathBuf,
    companions: Option<(PathBuf, PathBuf)>,
}

fn index_olean_directory(root: &Path) -> Result<Vec<OleanModulePaths>, BoundedReadFailure> {
    let mut pending = vec![root.to_path_buf()];
    let mut paths = Vec::new();
    let mut companion_paths = BTreeMap::<PathBuf, (Option<PathBuf>, Option<PathBuf>)>::new();
    while let Some(directory) = pending.pop() {
        let entries = std::fs::read_dir(&directory).map_err(|error| BoundedReadFailure::Input {
            subject: ".olean directory",
            detail: format!("cannot read {}: {error}", directory.display()),
        })?;
        for entry in entries {
            let entry = entry.map_err(|error| BoundedReadFailure::Input {
                subject: ".olean directory",
                detail: format!(
                    "cannot read an entry under {}: {error}",
                    directory.display()
                ),
            })?;
            let file_type = entry
                .file_type()
                .map_err(|error| BoundedReadFailure::Input {
                    subject: ".olean directory",
                    detail: format!("cannot classify {}: {error}", entry.path().display()),
                })?;
            let path = entry.path();
            if file_type.is_symlink() {
                return Err(BoundedReadFailure::Input {
                    subject: ".olean directory",
                    detail: format!(
                        "refusing symlink {} while deriving a closed module set",
                        path.display()
                    ),
                });
            }
            if file_type.is_dir() {
                pending.push(path);
            } else if file_type.is_file() {
                if path.extension() == Some(std::ffi::OsStr::new("olean")) {
                    paths.push(path);
                } else if path
                    .file_name()
                    .is_some_and(|name| name.as_encoded_bytes().ends_with(b".olean.server"))
                {
                    let public_path = path.with_extension("");
                    companion_paths.entry(public_path).or_default().0 = Some(path);
                } else if path
                    .file_name()
                    .is_some_and(|name| name.as_encoded_bytes().ends_with(b".olean.private"))
                {
                    let public_path = path.with_extension("");
                    companion_paths.entry(public_path).or_default().1 = Some(path);
                }
            }
        }
    }
    paths.sort();
    let public_paths = paths.iter().cloned().collect::<BTreeSet<_>>();
    if let Some(orphan) = companion_paths
        .keys()
        .find(|public| !public_paths.contains(*public))
    {
        return Err(BoundedReadFailure::Input {
            subject: ".olean directory",
            detail: format!(
                "companion part has no exported .olean file at {}",
                orphan.display()
            ),
        });
    }
    if paths.is_empty() {
        return Err(BoundedReadFailure::Input {
            subject: ".olean directory",
            detail: format!("{} contains no .olean files", root.display()),
        });
    }
    let mut entries = Vec::new();
    entries
        .try_reserve_exact(paths.len())
        .map_err(|_| BoundedReadFailure::Allocation {
            subject: ".olean module table",
            requested: paths.len(),
        })?;
    for path in paths {
        let relative = path
            .strip_prefix(root)
            .map_err(|error| BoundedReadFailure::Input {
                subject: ".olean directory",
                detail: format!("cannot relativize {}: {error}", path.display()),
            })?;
        let name =
            module_name_from_relative(relative).map_err(|detail| BoundedReadFailure::Input {
                subject: ".olean directory",
                detail,
            })?;
        let (server_path, private_path) = companion_paths.remove(&path).unwrap_or_default();
        let companions = match (server_path, private_path) {
            (Some(server), Some(private)) => Some((server, private)),
            (Some(_), None) => {
                return Err(BoundedReadFailure::Input {
                    subject: ".olean directory",
                    detail: format!("{} has .olean.server but no .olean.private", path.display()),
                });
            }
            (None, Some(_)) => {
                return Err(BoundedReadFailure::Input {
                    subject: ".olean directory",
                    detail: format!("{} has .olean.private but no .olean.server", path.display()),
                });
            }
            (None, None) => None,
        };
        entries.push(OleanModulePaths {
            name,
            public: path,
            companions,
        });
    }
    Ok(entries)
}

fn read_olean_module_bytes(
    entry: &OleanModulePaths,
    total_bytes: &mut usize,
    max_bytes: usize,
) -> Result<NamedOleanBytes, BoundedReadFailure> {
    let bytes =
        read_bounded_cumulative(&entry.public, total_bytes, max_bytes, ".olean module set")?;
    let (server_bytes, private_bytes) = match &entry.companions {
        Some((server, private)) => {
            let server_bytes =
                read_bounded_cumulative(server, total_bytes, max_bytes, ".olean module set")?;
            let private_bytes =
                read_bounded_cumulative(private, total_bytes, max_bytes, ".olean module set")?;
            (Some(server_bytes), Some(private_bytes))
        }
        None => (None, None),
    };
    Ok(NamedOleanBytes {
        name: entry.name.clone(),
        bytes,
        server_bytes,
        private_bytes,
    })
}

fn collect_olean_directory_with_budget(
    root: &Path,
    total_bytes: &mut usize,
    max_bytes: usize,
) -> Result<Vec<NamedOleanBytes>, BoundedReadFailure> {
    let entries = index_olean_directory(root)?;
    let module_limit = fln::OleanCheckLimits::new(
        max_bytes,
        fln::Budget::for_stack_bytes(SOURCE_RUN_KERNEL_STACK_BYTES),
    )
    .max_modules;
    if entries.len() > module_limit {
        return Err(BoundedReadFailure::TooLarge {
            subject: ".olean module count",
            observed: entries.len(),
            limit: module_limit,
        });
    }
    let mut modules = Vec::new();
    modules
        .try_reserve_exact(entries.len())
        .map_err(|_| BoundedReadFailure::Allocation {
            subject: ".olean module table",
            requested: entries.len(),
        })?;
    for entry in &entries {
        modules.push(read_olean_module_bytes(entry, total_bytes, max_bytes)?);
    }
    Ok(modules)
}

fn collect_olean_directory(
    root: &Path,
    max_bytes: usize,
) -> Result<Vec<NamedOleanBytes>, BoundedReadFailure> {
    let mut total_bytes = 0_usize;
    collect_olean_directory_with_budget(root, &mut total_bytes, max_bytes)
}

fn render_check_olean_set_success(
    bytes: usize,
    checked: &fln::CheckedOleanSet,
    policy: fln::VerificationPolicy,
    json: bool,
    receipts: Option<&WrittenReceiptSet>,
) -> MultiplexerOutput {
    let policy_summary = checked.policy_summary(policy);
    let receipts_json_fragment = match receipts {
        Some(written) => format!(",\"receipts\":{}", written.summary_json()),
        None => String::new(),
    };
    let receipts_human_line = match receipts {
        Some(written) => written.human_line(),
        None => String::new(),
    };
    let declarations: usize = checked
        .modules
        .iter()
        .map(|module| module.declarations.len())
        .sum();
    let imports: usize = checked
        .modules
        .iter()
        .map(|module| module.decoded.module.imports.len())
        .sum();
    let extensions: usize = checked
        .modules
        .iter()
        .map(|module| module.decoded.module.extensions.len())
        .sum();
    let private_auxiliaries: usize = checked
        .modules
        .iter()
        .map(|module| decoded_private_auxiliaries(&module.decoded.constants))
        .sum();
    let mut private_loop_auxiliaries = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_loop_auxiliaries
            .observe_matching(&module.decoded.constants, is_private_loop_auxiliary);
    }
    let mut private_companion_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_companion_residuals
            .observe_matching(&module.decoded.constants, is_private_companion_residual);
    }
    let mut private_cli_private_report_loop_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_cli_private_report_loop_residuals.observe_matching(
            &module.decoded.constants,
            is_private_cli_private_report_loop_residual,
        );
    }
    let mut private_cli_private_report_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_cli_private_report_residuals.observe_matching(
            &module.decoded.constants,
            is_private_cli_private_report_residual,
        );
    }
    let mut core_observables_loop_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        core_observables_loop_residuals
            .observe_matching(&module.decoded.constants, is_core_observables_loop_residual);
    }
    let mut private_equation_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_equation_residuals.observe_matching(
            &module.decoded.constants,
            is_private_eq_def_or_match_residual,
        );
    }
    let mut private_match_n_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_match_n_residuals
            .observe_matching(&module.decoded.constants, is_private_match_n_residual);
    }
    let mut private_cli_private_report_match_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_cli_private_report_match_residuals.observe_matching(
            &module.decoded.constants,
            is_private_cli_private_report_match_residual,
        );
    }
    let mut private_cli_private_report_equation_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_cli_private_report_equation_residuals.observe_matching(
            &module.decoded.constants,
            is_private_cli_private_report_equation_residual,
        );
    }
    let mut private_eq_def_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_eq_def_residuals
            .observe_matching(&module.decoded.constants, is_private_eq_def_residual);
    }
    let mut private_eq_n_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_eq_n_residuals
            .observe_matching(&module.decoded.constants, is_private_eq_n_residual);
    }
    let mut private_unsafe_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_unsafe_residuals.observe_matching(
            &module.decoded.constants,
            is_private_unsafe_rec_or_sunfold_residual,
        );
    }
    let mut private_sunfold_f_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_sunfold_f_residuals
            .observe_matching(&module.decoded.constants, is_private_sunfold_or_f_residual);
    }
    let mut private_cli_private_report_sunfold_f_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_cli_private_report_sunfold_f_residuals.observe_matching(
            &module.decoded.constants,
            is_private_cli_private_report_sunfold_f_residual,
        );
    }
    let mut private_cli_private_report_f_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_cli_private_report_f_residuals.observe_matching(
            &module.decoded.constants,
            is_private_cli_private_report_f_residual,
        );
    }
    let mut private_cli_private_report_implementation_aux_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_cli_private_report_implementation_aux_residuals.observe_matching(
            &module.decoded.constants,
            is_private_cli_private_report_implementation_aux_residual,
        );
    }
    let mut private_sunfold_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_sunfold_residuals
            .observe_matching(&module.decoded.constants, is_private_sunfold_residual);
    }
    let mut private_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_unsafe_rec_residuals
            .observe_matching(&module.decoded.constants, is_private_unsafe_rec_residual);
    }
    let mut private_init_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_init_unsafe_rec_residuals.observe_matching(
            &module.decoded.constants,
            is_private_init_unsafe_rec_residual,
        );
    }
    let mut private_init_data_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_init_data_unsafe_rec_residuals.observe_matching(
            &module.decoded.constants,
            is_private_init_data_unsafe_rec_residual,
        );
    }
    let mut private_init_prelude_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_init_prelude_unsafe_rec_residuals.observe_matching(
            &module.decoded.constants,
            is_private_init_prelude_unsafe_rec_residual,
        );
    }
    let mut private_cli_private_report_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_cli_private_report_unsafe_rec_residuals.observe_matching(
            &module.decoded.constants,
            is_private_cli_private_report_unsafe_rec_residual,
        );
    }
    let mut private_cli_private_report_standalone_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_cli_private_report_standalone_unsafe_rec_residuals.observe_matching(
            &module.decoded.constants,
            is_private_cli_private_report_standalone_unsafe_rec_residual,
        );
    }
    let mut private_loop_proof_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_loop_proof_residuals
            .observe_matching(&module.decoded.constants, is_private_loop_proof_residual);
    }
    let mut private_standalone_proof_n_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_standalone_proof_n_residuals.observe_matching(
            &module.decoded.constants,
            is_private_standalone_proof_n_residual,
        );
    }
    let mut private_proof_n_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_proof_n_residuals
            .observe_matching(&module.decoded.constants, is_private_proof_n_residual);
    }
    let mut private_init_proof_n_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_init_proof_n_residuals
            .observe_matching(&module.decoded.constants, is_private_init_proof_n_residual);
    }
    let mut private_init_data_proof_n_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_init_data_proof_n_residuals.observe_matching(
            &module.decoded.constants,
            is_private_init_data_proof_n_residual,
        );
    }
    let mut private_init_prelude_proof_n_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_init_prelude_proof_n_residuals.observe_matching(
            &module.decoded.constants,
            is_private_init_prelude_proof_n_residual,
        );
    }
    let mut private_cli_private_report_proof_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_cli_private_report_proof_residuals.observe_matching(
            &module.decoded.constants,
            is_private_cli_private_report_proof_residual,
        );
    }
    let mut private_cli_private_report_standalone_proof_n_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_cli_private_report_standalone_proof_n_residuals.observe_matching(
            &module.decoded.constants,
            is_private_cli_private_report_standalone_proof_n_residual,
        );
    }
    let mut lean_name_hash_proof_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        lean_name_hash_proof_residuals
            .observe_matching(&module.decoded.constants, is_lean_name_hash_proof_residual);
    }
    let mut lean_name_beq_match_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        lean_name_beq_match_residuals
            .observe_matching(&module.decoded.constants, is_lean_name_beq_match_residual);
    }
    let mut private_lean_name_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_lean_name_residuals
            .observe_matching(&module.decoded.constants, is_private_lean_name_residual);
    }
    let mut private_init_prelude_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_init_prelude_residuals
            .observe_matching(&module.decoded.constants, is_private_init_prelude_residual);
    }
    let mut private_init_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_init_residuals
            .observe_matching(&module.decoded.constants, is_private_init_residual);
    }
    let mut list_to_array_aux_match_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        list_to_array_aux_match_residuals.observe_matching(
            &module.decoded.constants,
            is_list_to_array_aux_match_residual,
        );
    }
    let mut private_init_data_list_to_array_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_init_data_list_to_array_residuals.observe_matching(
            &module.decoded.constants,
            is_private_init_data_list_to_array_residual,
        );
    }
    let mut private_init_data_list_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_init_data_list_residuals.observe_matching(
            &module.decoded.constants,
            is_private_init_data_list_residual,
        );
    }
    let mut private_init_data_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_init_data_residuals
            .observe_matching(&module.decoded.constants, is_private_init_data_residual);
    }
    let mut core_observables_syntax_match_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        core_observables_syntax_match_residuals.observe_matching(
            &module.decoded.constants,
            is_core_observables_syntax_match_residual,
        );
    }
    let mut private_lean_syntax_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_lean_syntax_residuals
            .observe_matching(&module.decoded.constants, is_private_lean_syntax_residual);
    }
    let mut array_map_m_proof_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        array_map_m_proof_residuals
            .observe_matching(&module.decoded.constants, is_array_map_m_proof_residual);
    }
    let mut array_map_m_go_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        array_map_m_go_residuals
            .observe_matching(&module.decoded.constants, is_array_map_m_go_residual);
    }
    let mut private_array_map_m_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_array_map_m_residuals
            .observe_matching(&module.decoded.constants, is_private_array_map_m_residual);
    }
    let mut private_go_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_go_residuals.observe_matching(&module.decoded.constants, is_private_go_residual);
    }
    let mut string_extra_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        string_extra_unsafe_rec_residuals.observe_matching(
            &module.decoded.constants,
            is_string_extra_unsafe_rec_residual,
        );
    }
    let mut merge_sort_companion_only_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        merge_sort_companion_only_unsafe_rec_residuals.observe_matching(
            &module.decoded.constants,
            is_merge_sort_companion_only_unsafe_rec_residual,
        );
    }
    let mut merge_sort_internal_merge_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        merge_sort_internal_merge_unsafe_rec_residuals.observe_matching(
            &module.decoded.constants,
            is_merge_sort_internal_merge_unsafe_rec_residual,
        );
    }
    let mut private_loop_match_one_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_loop_match_one_residuals.observe_matching(
            &module.decoded.constants,
            is_private_loop_match_one_residual,
        );
    }
    let mut private_loop_match_n_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_loop_match_n_residuals
            .observe_matching(&module.decoded.constants, is_private_loop_match_n_residual);
    }
    let mut private_loop_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_loop_unsafe_rec_residuals.observe_matching(
            &module.decoded.constants,
            is_private_loop_unsafe_rec_residual,
        );
    }
    let mut private_loop_eq_def_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_loop_eq_def_residuals
            .observe_matching(&module.decoded.constants, is_private_loop_eq_def_residual);
    }
    let mut private_insert_idx_loop_unary_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_insert_idx_loop_unary_residuals.observe_matching(
            &module.decoded.constants,
            is_private_insert_idx_loop_unary_residual,
        );
    }
    let mut private_unary_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_unary_residuals
            .observe_matching(&module.decoded.constants, is_private_unary_residual);
    }
    let mut private_merge_sort_tr_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_merge_sort_tr_unsafe_rec_residuals.observe_matching(
            &module.decoded.constants,
            is_private_merge_sort_tr_unsafe_rec_residual,
        );
    }
    let mut private_run_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_run_unsafe_rec_residuals.observe_matching(
            &module.decoded.constants,
            is_private_run_unsafe_rec_residual,
        );
    }
    let mut private_go_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_go_unsafe_rec_residuals
            .observe_matching(&module.decoded.constants, is_private_go_unsafe_rec_residual);
    }
    let mut private_merge_tr_go_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_merge_tr_go_unsafe_rec_residuals.observe_matching(
            &module.decoded.constants,
            is_private_merge_tr_go_unsafe_rec_residual,
        );
    }
    let mut private_split_rev_at_go_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_split_rev_at_go_unsafe_rec_residuals.observe_matching(
            &module.decoded.constants,
            is_private_split_rev_at_go_unsafe_rec_residual,
        );
    }
    let mut merge_sort_internal_split_traversal_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        merge_sort_internal_split_traversal_unsafe_rec_residuals.observe_matching(
            &module.decoded.constants,
            is_merge_sort_internal_split_traversal_unsafe_rec_residual,
        );
    }
    let mut private_find_leading_spaces_consume_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_find_leading_spaces_consume_unsafe_rec_residuals.observe_matching(
            &module.decoded.constants,
            is_private_find_leading_spaces_consume_unsafe_rec_residual,
        );
    }
    let mut private_find_leading_spaces_next_line_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        private_find_leading_spaces_next_line_unsafe_rec_residuals.observe_matching(
            &module.decoded.constants,
            is_private_find_leading_spaces_next_line_unsafe_rec_residual,
        );
    }
    let mut core_observables_loop_unsafe_rec_residuals = DecodedNamedResiduals {
        observed: 0,
        names: Vec::new(),
    };
    for module in &checked.modules {
        core_observables_loop_unsafe_rec_residuals.observe_matching(
            &module.decoded.constants,
            is_core_observables_loop_unsafe_rec_residual,
        );
    }
    let private_loop_observed = private_loop_auxiliaries.observed;
    let private_loop_omitted = private_loop_auxiliaries.omitted();
    let private_loop_missing = private_loop_auxiliaries
        .observed
        .saturating_sub(private_loop_observed);
    let private_loop_names = if json {
        render_named_residuals_json(&mut private_loop_auxiliaries)
    } else {
        render_named_residuals_human(&mut private_loop_auxiliaries)
    };
    let private_companion_observed = private_companion_residuals.observed;
    let private_companion_omitted = private_companion_residuals.omitted();
    let private_companion_missing = private_auxiliaries.saturating_sub(private_companion_observed);
    let private_companion_names = if json {
        render_named_residuals_json(&mut private_companion_residuals)
    } else {
        render_named_residuals_human(&mut private_companion_residuals)
    };
    let private_cli_private_report_loop_observed =
        private_cli_private_report_loop_residuals.observed;
    let private_cli_private_report_loop_omitted =
        private_cli_private_report_loop_residuals.omitted();
    let private_cli_private_report_loop_names = if json {
        render_named_residuals_json(&mut private_cli_private_report_loop_residuals)
    } else {
        render_named_residuals_human(&mut private_cli_private_report_loop_residuals)
    };
    let private_cli_private_report_observed = private_cli_private_report_residuals.observed;
    let private_cli_private_report_omitted = private_cli_private_report_residuals.omitted();
    let private_cli_private_report_names = if json {
        render_named_residuals_json(&mut private_cli_private_report_residuals)
    } else {
        render_named_residuals_human(&mut private_cli_private_report_residuals)
    };
    let core_observables_loop_observed = core_observables_loop_residuals.observed;
    let core_observables_loop_omitted = core_observables_loop_residuals.omitted();
    let core_observables_loop_names = if json {
        render_named_residuals_json(&mut core_observables_loop_residuals)
    } else {
        render_named_residuals_human(&mut core_observables_loop_residuals)
    };
    let private_equation_observed = private_equation_residuals.observed;
    let private_equation_omitted = private_equation_residuals.omitted();
    let private_equation_names = if json {
        render_named_residuals_json(&mut private_equation_residuals)
    } else {
        render_named_residuals_human(&mut private_equation_residuals)
    };
    let private_match_n_observed = private_match_n_residuals.observed;
    let private_match_n_omitted = private_match_n_residuals.omitted();
    let private_match_n_names = if json {
        render_named_residuals_json(&mut private_match_n_residuals)
    } else {
        render_named_residuals_human(&mut private_match_n_residuals)
    };
    let private_cli_private_report_match_observed =
        private_cli_private_report_match_residuals.observed;
    let private_cli_private_report_match_omitted =
        private_cli_private_report_match_residuals.omitted();
    let private_cli_private_report_match_names = if json {
        render_named_residuals_json(&mut private_cli_private_report_match_residuals)
    } else {
        render_named_residuals_human(&mut private_cli_private_report_match_residuals)
    };
    let private_cli_private_report_equation_observed =
        private_cli_private_report_equation_residuals.observed;
    let private_cli_private_report_equation_omitted =
        private_cli_private_report_equation_residuals.omitted();
    let private_cli_private_report_equation_names = if json {
        render_named_residuals_json(&mut private_cli_private_report_equation_residuals)
    } else {
        render_named_residuals_human(&mut private_cli_private_report_equation_residuals)
    };
    let private_eq_def_observed = private_eq_def_residuals.observed;
    let private_eq_def_omitted = private_eq_def_residuals.omitted();
    let private_eq_def_names = if json {
        render_named_residuals_json(&mut private_eq_def_residuals)
    } else {
        render_named_residuals_human(&mut private_eq_def_residuals)
    };
    let private_eq_n_observed = private_eq_n_residuals.observed;
    let private_eq_n_omitted = private_eq_n_residuals.omitted();
    let private_eq_n_names = if json {
        render_named_residuals_json(&mut private_eq_n_residuals)
    } else {
        render_named_residuals_human(&mut private_eq_n_residuals)
    };
    let private_unsafe_observed = private_unsafe_residuals.observed;
    let private_unsafe_omitted = private_unsafe_residuals.omitted();
    let private_unsafe_names = if json {
        render_named_residuals_json(&mut private_unsafe_residuals)
    } else {
        render_named_residuals_human(&mut private_unsafe_residuals)
    };
    let private_sunfold_f_observed = private_sunfold_f_residuals.observed;
    let private_sunfold_f_omitted = private_sunfold_f_residuals.omitted();
    let private_sunfold_f_names = if json {
        render_named_residuals_json(&mut private_sunfold_f_residuals)
    } else {
        render_named_residuals_human(&mut private_sunfold_f_residuals)
    };
    let private_cli_private_report_sunfold_f_observed =
        private_cli_private_report_sunfold_f_residuals.observed;
    let private_cli_private_report_sunfold_f_omitted =
        private_cli_private_report_sunfold_f_residuals.omitted();
    let private_cli_private_report_sunfold_f_names = if json {
        render_named_residuals_json(&mut private_cli_private_report_sunfold_f_residuals)
    } else {
        render_named_residuals_human(&mut private_cli_private_report_sunfold_f_residuals)
    };
    let private_cli_private_report_f_observed = private_cli_private_report_f_residuals.observed;
    let private_cli_private_report_f_omitted = private_cli_private_report_f_residuals.omitted();
    let private_cli_private_report_f_names = if json {
        render_named_residuals_json(&mut private_cli_private_report_f_residuals)
    } else {
        render_named_residuals_human(&mut private_cli_private_report_f_residuals)
    };
    let private_cli_private_report_implementation_aux_observed =
        private_cli_private_report_implementation_aux_residuals.observed;
    let private_cli_private_report_implementation_aux_omitted =
        private_cli_private_report_implementation_aux_residuals.omitted();
    let private_cli_private_report_implementation_aux_names = if json {
        render_named_residuals_json(&mut private_cli_private_report_implementation_aux_residuals)
    } else {
        render_named_residuals_human(&mut private_cli_private_report_implementation_aux_residuals)
    };
    let private_sunfold_observed = private_sunfold_residuals.observed;
    let private_sunfold_omitted = private_sunfold_residuals.omitted();
    let private_sunfold_names = if json {
        render_named_residuals_json(&mut private_sunfold_residuals)
    } else {
        render_named_residuals_human(&mut private_sunfold_residuals)
    };
    let private_unsafe_rec_observed = private_unsafe_rec_residuals.observed;
    let private_unsafe_rec_omitted = private_unsafe_rec_residuals.omitted();
    let private_unsafe_rec_names = if json {
        render_named_residuals_json(&mut private_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut private_unsafe_rec_residuals)
    };
    let private_init_unsafe_rec_observed = private_init_unsafe_rec_residuals.observed;
    let private_init_unsafe_rec_omitted = private_init_unsafe_rec_residuals.omitted();
    let private_init_unsafe_rec_names = if json {
        render_named_residuals_json(&mut private_init_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut private_init_unsafe_rec_residuals)
    };
    let private_init_data_unsafe_rec_observed = private_init_data_unsafe_rec_residuals.observed;
    let private_init_data_unsafe_rec_omitted = private_init_data_unsafe_rec_residuals.omitted();
    let private_init_data_unsafe_rec_names = if json {
        render_named_residuals_json(&mut private_init_data_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut private_init_data_unsafe_rec_residuals)
    };
    let private_init_prelude_unsafe_rec_observed =
        private_init_prelude_unsafe_rec_residuals.observed;
    let private_init_prelude_unsafe_rec_omitted =
        private_init_prelude_unsafe_rec_residuals.omitted();
    let private_init_prelude_unsafe_rec_names = if json {
        render_named_residuals_json(&mut private_init_prelude_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut private_init_prelude_unsafe_rec_residuals)
    };
    let private_cli_private_report_unsafe_rec_observed =
        private_cli_private_report_unsafe_rec_residuals.observed;
    let private_cli_private_report_unsafe_rec_omitted =
        private_cli_private_report_unsafe_rec_residuals.omitted();
    let private_cli_private_report_unsafe_rec_names = if json {
        render_named_residuals_json(&mut private_cli_private_report_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut private_cli_private_report_unsafe_rec_residuals)
    };
    let private_cli_private_report_standalone_unsafe_rec_observed =
        private_cli_private_report_standalone_unsafe_rec_residuals.observed;
    let private_cli_private_report_standalone_unsafe_rec_omitted =
        private_cli_private_report_standalone_unsafe_rec_residuals.omitted();
    let private_cli_private_report_standalone_unsafe_rec_names = if json {
        render_named_residuals_json(&mut private_cli_private_report_standalone_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(
            &mut private_cli_private_report_standalone_unsafe_rec_residuals,
        )
    };
    let private_loop_proof_observed = private_loop_proof_residuals.observed;
    let private_loop_proof_omitted = private_loop_proof_residuals.omitted();
    let private_loop_proof_names = if json {
        render_named_residuals_json(&mut private_loop_proof_residuals)
    } else {
        render_named_residuals_human(&mut private_loop_proof_residuals)
    };
    let private_standalone_proof_n_observed = private_standalone_proof_n_residuals.observed;
    let private_standalone_proof_n_omitted = private_standalone_proof_n_residuals.omitted();
    let private_standalone_proof_n_names = if json {
        render_named_residuals_json(&mut private_standalone_proof_n_residuals)
    } else {
        render_named_residuals_human(&mut private_standalone_proof_n_residuals)
    };
    let private_proof_n_observed = private_proof_n_residuals.observed;
    let private_proof_n_omitted = private_proof_n_residuals.omitted();
    let private_proof_n_names = if json {
        render_named_residuals_json(&mut private_proof_n_residuals)
    } else {
        render_named_residuals_human(&mut private_proof_n_residuals)
    };
    let private_init_proof_n_observed = private_init_proof_n_residuals.observed;
    let private_init_proof_n_omitted = private_init_proof_n_residuals.omitted();
    let private_init_proof_n_names = if json {
        render_named_residuals_json(&mut private_init_proof_n_residuals)
    } else {
        render_named_residuals_human(&mut private_init_proof_n_residuals)
    };
    let private_init_data_proof_n_observed = private_init_data_proof_n_residuals.observed;
    let private_init_data_proof_n_omitted = private_init_data_proof_n_residuals.omitted();
    let private_init_data_proof_n_names = if json {
        render_named_residuals_json(&mut private_init_data_proof_n_residuals)
    } else {
        render_named_residuals_human(&mut private_init_data_proof_n_residuals)
    };
    let private_init_prelude_proof_n_observed = private_init_prelude_proof_n_residuals.observed;
    let private_init_prelude_proof_n_omitted = private_init_prelude_proof_n_residuals.omitted();
    let private_init_prelude_proof_n_names = if json {
        render_named_residuals_json(&mut private_init_prelude_proof_n_residuals)
    } else {
        render_named_residuals_human(&mut private_init_prelude_proof_n_residuals)
    };
    let private_cli_private_report_proof_observed =
        private_cli_private_report_proof_residuals.observed;
    let private_cli_private_report_proof_omitted =
        private_cli_private_report_proof_residuals.omitted();
    let private_cli_private_report_proof_names = if json {
        render_named_residuals_json(&mut private_cli_private_report_proof_residuals)
    } else {
        render_named_residuals_human(&mut private_cli_private_report_proof_residuals)
    };
    let private_cli_private_report_standalone_proof_n_observed =
        private_cli_private_report_standalone_proof_n_residuals.observed;
    let private_cli_private_report_standalone_proof_n_omitted =
        private_cli_private_report_standalone_proof_n_residuals.omitted();
    let private_cli_private_report_standalone_proof_n_names = if json {
        render_named_residuals_json(&mut private_cli_private_report_standalone_proof_n_residuals)
    } else {
        render_named_residuals_human(&mut private_cli_private_report_standalone_proof_n_residuals)
    };
    let lean_name_hash_proof_observed = lean_name_hash_proof_residuals.observed;
    let lean_name_hash_proof_omitted = lean_name_hash_proof_residuals.omitted();
    let lean_name_hash_proof_names = if json {
        render_named_residuals_json(&mut lean_name_hash_proof_residuals)
    } else {
        render_named_residuals_human(&mut lean_name_hash_proof_residuals)
    };
    let lean_name_beq_match_observed = lean_name_beq_match_residuals.observed;
    let lean_name_beq_match_omitted = lean_name_beq_match_residuals.omitted();
    let lean_name_beq_match_names = if json {
        render_named_residuals_json(&mut lean_name_beq_match_residuals)
    } else {
        render_named_residuals_human(&mut lean_name_beq_match_residuals)
    };
    let private_lean_name_observed = private_lean_name_residuals.observed;
    let private_lean_name_omitted = private_lean_name_residuals.omitted();
    let private_lean_name_names = if json {
        render_named_residuals_json(&mut private_lean_name_residuals)
    } else {
        render_named_residuals_human(&mut private_lean_name_residuals)
    };
    let private_init_prelude_observed = private_init_prelude_residuals.observed;
    let private_init_prelude_omitted = private_init_prelude_residuals.omitted();
    let private_init_prelude_names = if json {
        render_named_residuals_json(&mut private_init_prelude_residuals)
    } else {
        render_named_residuals_human(&mut private_init_prelude_residuals)
    };
    let private_init_observed = private_init_residuals.observed;
    let private_init_omitted = private_init_residuals.omitted();
    let private_init_names = if json {
        render_named_residuals_json(&mut private_init_residuals)
    } else {
        render_named_residuals_human(&mut private_init_residuals)
    };
    let list_to_array_aux_match_observed = list_to_array_aux_match_residuals.observed;
    let list_to_array_aux_match_omitted = list_to_array_aux_match_residuals.omitted();
    let list_to_array_aux_match_names = if json {
        render_named_residuals_json(&mut list_to_array_aux_match_residuals)
    } else {
        render_named_residuals_human(&mut list_to_array_aux_match_residuals)
    };
    let private_init_data_list_to_array_observed =
        private_init_data_list_to_array_residuals.observed;
    let private_init_data_list_to_array_omitted =
        private_init_data_list_to_array_residuals.omitted();
    let private_init_data_list_to_array_names = if json {
        render_named_residuals_json(&mut private_init_data_list_to_array_residuals)
    } else {
        render_named_residuals_human(&mut private_init_data_list_to_array_residuals)
    };
    let private_init_data_list_observed = private_init_data_list_residuals.observed;
    let private_init_data_list_omitted = private_init_data_list_residuals.omitted();
    let private_init_data_list_names = if json {
        render_named_residuals_json(&mut private_init_data_list_residuals)
    } else {
        render_named_residuals_human(&mut private_init_data_list_residuals)
    };
    let private_init_data_observed = private_init_data_residuals.observed;
    let private_init_data_omitted = private_init_data_residuals.omitted();
    let private_init_data_names = if json {
        render_named_residuals_json(&mut private_init_data_residuals)
    } else {
        render_named_residuals_human(&mut private_init_data_residuals)
    };
    let core_observables_syntax_match_observed = core_observables_syntax_match_residuals.observed;
    let core_observables_syntax_match_omitted = core_observables_syntax_match_residuals.omitted();
    let core_observables_syntax_match_names = if json {
        render_named_residuals_json(&mut core_observables_syntax_match_residuals)
    } else {
        render_named_residuals_human(&mut core_observables_syntax_match_residuals)
    };
    let private_lean_syntax_observed = private_lean_syntax_residuals.observed;
    let private_lean_syntax_omitted = private_lean_syntax_residuals.omitted();
    let private_lean_syntax_names = if json {
        render_named_residuals_json(&mut private_lean_syntax_residuals)
    } else {
        render_named_residuals_human(&mut private_lean_syntax_residuals)
    };
    let array_map_m_proof_observed = array_map_m_proof_residuals.observed;
    let array_map_m_proof_omitted = array_map_m_proof_residuals.omitted();
    let array_map_m_proof_names = if json {
        render_named_residuals_json(&mut array_map_m_proof_residuals)
    } else {
        render_named_residuals_human(&mut array_map_m_proof_residuals)
    };
    let array_map_m_go_observed = array_map_m_go_residuals.observed;
    let array_map_m_go_omitted = array_map_m_go_residuals.omitted();
    let array_map_m_go_names = if json {
        render_named_residuals_json(&mut array_map_m_go_residuals)
    } else {
        render_named_residuals_human(&mut array_map_m_go_residuals)
    };
    let private_array_map_m_observed = private_array_map_m_residuals.observed;
    let private_array_map_m_omitted = private_array_map_m_residuals.omitted();
    let private_array_map_m_names = if json {
        render_named_residuals_json(&mut private_array_map_m_residuals)
    } else {
        render_named_residuals_human(&mut private_array_map_m_residuals)
    };
    let private_go_observed = private_go_residuals.observed;
    let private_go_omitted = private_go_residuals.omitted();
    let private_go_names = if json {
        render_named_residuals_json(&mut private_go_residuals)
    } else {
        render_named_residuals_human(&mut private_go_residuals)
    };
    let string_extra_unsafe_rec_observed = string_extra_unsafe_rec_residuals.observed;
    let string_extra_unsafe_rec_omitted = string_extra_unsafe_rec_residuals.omitted();
    let string_extra_unsafe_rec_names = if json {
        render_named_residuals_json(&mut string_extra_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut string_extra_unsafe_rec_residuals)
    };
    let merge_sort_companion_only_unsafe_rec_observed =
        merge_sort_companion_only_unsafe_rec_residuals.observed;
    let merge_sort_companion_only_unsafe_rec_omitted =
        merge_sort_companion_only_unsafe_rec_residuals.omitted();
    let merge_sort_companion_only_unsafe_rec_names = if json {
        render_named_residuals_json(&mut merge_sort_companion_only_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut merge_sort_companion_only_unsafe_rec_residuals)
    };
    let merge_sort_internal_merge_unsafe_rec_observed =
        merge_sort_internal_merge_unsafe_rec_residuals.observed;
    let merge_sort_internal_merge_unsafe_rec_omitted =
        merge_sort_internal_merge_unsafe_rec_residuals.omitted();
    let merge_sort_internal_merge_unsafe_rec_names = if json {
        render_named_residuals_json(&mut merge_sort_internal_merge_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut merge_sort_internal_merge_unsafe_rec_residuals)
    };
    let private_loop_match_one_observed = private_loop_match_one_residuals.observed;
    let private_loop_match_one_omitted = private_loop_match_one_residuals.omitted();
    let private_loop_match_one_names = if json {
        render_named_residuals_json(&mut private_loop_match_one_residuals)
    } else {
        render_named_residuals_human(&mut private_loop_match_one_residuals)
    };
    let private_loop_match_n_observed = private_loop_match_n_residuals.observed;
    let private_loop_match_n_omitted = private_loop_match_n_residuals.omitted();
    let private_loop_match_n_names = if json {
        render_named_residuals_json(&mut private_loop_match_n_residuals)
    } else {
        render_named_residuals_human(&mut private_loop_match_n_residuals)
    };
    let private_loop_unsafe_rec_observed = private_loop_unsafe_rec_residuals.observed;
    let private_loop_unsafe_rec_omitted = private_loop_unsafe_rec_residuals.omitted();
    let private_loop_unsafe_rec_names = if json {
        render_named_residuals_json(&mut private_loop_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut private_loop_unsafe_rec_residuals)
    };
    let private_loop_eq_def_observed = private_loop_eq_def_residuals.observed;
    let private_loop_eq_def_omitted = private_loop_eq_def_residuals.omitted();
    let private_loop_eq_def_names = if json {
        render_named_residuals_json(&mut private_loop_eq_def_residuals)
    } else {
        render_named_residuals_human(&mut private_loop_eq_def_residuals)
    };
    let private_insert_idx_loop_unary_observed = private_insert_idx_loop_unary_residuals.observed;
    let private_insert_idx_loop_unary_omitted = private_insert_idx_loop_unary_residuals.omitted();
    let private_insert_idx_loop_unary_names = if json {
        render_named_residuals_json(&mut private_insert_idx_loop_unary_residuals)
    } else {
        render_named_residuals_human(&mut private_insert_idx_loop_unary_residuals)
    };
    let private_unary_observed = private_unary_residuals.observed;
    let private_unary_omitted = private_unary_residuals.omitted();
    let private_unary_names = if json {
        render_named_residuals_json(&mut private_unary_residuals)
    } else {
        render_named_residuals_human(&mut private_unary_residuals)
    };
    let private_merge_sort_tr_unsafe_rec_observed =
        private_merge_sort_tr_unsafe_rec_residuals.observed;
    let private_merge_sort_tr_unsafe_rec_omitted =
        private_merge_sort_tr_unsafe_rec_residuals.omitted();
    let private_merge_sort_tr_unsafe_rec_names = if json {
        render_named_residuals_json(&mut private_merge_sort_tr_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut private_merge_sort_tr_unsafe_rec_residuals)
    };
    let private_run_unsafe_rec_observed = private_run_unsafe_rec_residuals.observed;
    let private_run_unsafe_rec_omitted = private_run_unsafe_rec_residuals.omitted();
    let private_run_unsafe_rec_names = if json {
        render_named_residuals_json(&mut private_run_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut private_run_unsafe_rec_residuals)
    };
    let private_go_unsafe_rec_observed = private_go_unsafe_rec_residuals.observed;
    let private_go_unsafe_rec_omitted = private_go_unsafe_rec_residuals.omitted();
    let private_go_unsafe_rec_names = if json {
        render_named_residuals_json(&mut private_go_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut private_go_unsafe_rec_residuals)
    };
    let private_merge_tr_go_unsafe_rec_observed = private_merge_tr_go_unsafe_rec_residuals.observed;
    let private_merge_tr_go_unsafe_rec_omitted = private_merge_tr_go_unsafe_rec_residuals.omitted();
    let private_merge_tr_go_unsafe_rec_names = if json {
        render_named_residuals_json(&mut private_merge_tr_go_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut private_merge_tr_go_unsafe_rec_residuals)
    };
    let private_split_rev_at_go_unsafe_rec_observed =
        private_split_rev_at_go_unsafe_rec_residuals.observed;
    let private_split_rev_at_go_unsafe_rec_omitted =
        private_split_rev_at_go_unsafe_rec_residuals.omitted();
    let private_split_rev_at_go_unsafe_rec_names = if json {
        render_named_residuals_json(&mut private_split_rev_at_go_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut private_split_rev_at_go_unsafe_rec_residuals)
    };
    let merge_sort_internal_split_traversal_unsafe_rec_observed =
        merge_sort_internal_split_traversal_unsafe_rec_residuals.observed;
    let merge_sort_internal_split_traversal_unsafe_rec_omitted =
        merge_sort_internal_split_traversal_unsafe_rec_residuals.omitted();
    let merge_sort_internal_split_traversal_unsafe_rec_names = if json {
        render_named_residuals_json(&mut merge_sort_internal_split_traversal_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut merge_sort_internal_split_traversal_unsafe_rec_residuals)
    };
    let private_find_leading_spaces_consume_unsafe_rec_observed =
        private_find_leading_spaces_consume_unsafe_rec_residuals.observed;
    let private_find_leading_spaces_consume_unsafe_rec_omitted =
        private_find_leading_spaces_consume_unsafe_rec_residuals.omitted();
    let private_find_leading_spaces_consume_unsafe_rec_names = if json {
        render_named_residuals_json(&mut private_find_leading_spaces_consume_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut private_find_leading_spaces_consume_unsafe_rec_residuals)
    };
    let private_find_leading_spaces_next_line_unsafe_rec_observed =
        private_find_leading_spaces_next_line_unsafe_rec_residuals.observed;
    let private_find_leading_spaces_next_line_unsafe_rec_omitted =
        private_find_leading_spaces_next_line_unsafe_rec_residuals.omitted();
    let private_find_leading_spaces_next_line_unsafe_rec_names = if json {
        render_named_residuals_json(&mut private_find_leading_spaces_next_line_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(
            &mut private_find_leading_spaces_next_line_unsafe_rec_residuals,
        )
    };
    let core_observables_loop_unsafe_rec_observed =
        core_observables_loop_unsafe_rec_residuals.observed;
    let core_observables_loop_unsafe_rec_omitted =
        core_observables_loop_unsafe_rec_residuals.omitted();
    let core_observables_loop_unsafe_rec_names = if json {
        render_named_residuals_json(&mut core_observables_loop_unsafe_rec_residuals)
    } else {
        render_named_residuals_human(&mut core_observables_loop_unsafe_rec_residuals)
    };
    let companion_modules = checked
        .modules
        .iter()
        .filter(|module| module.decoded.companion_parts_loaded)
        .count();
    let stdout = if json {
        format!(
            concat!(
                "{{\"schema\":{},\"outcome\":\"complete\",\"authority\":{},\"trust\":\"recheck\",",
                "\"policy\":{},\"policySchema\":{},\"attestable\":{},\"g1Eligible\":{},\"checkerPolicy\":{},",
                "\"scope\":\"closed-module-set-declarations\",\"artifactBytes\":{},",
                "\"modulesChecked\":{},\"importsResolved\":{},",
                "\"declarationsChecked\":{},\"dependencyOrderDerived\":true,",
                "\"decodedPrivateAuxiliaries\":{},",
                "\"decodedPrivateAuxiliaryNames\":{},",
                "\"decodedPrivateLoopAuxiliaries\":{{\"observed\":{},\"names\":{},\"omitted\":{},\"missing\":{}}},",
                "\"privateCompanionResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{},\"missing\":{}}},",
                "\"privateCliPrivateReportLoopResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateCliPrivateReportResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"coreObservablesLoopResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateEqDefMatchResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateMatchNResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateCliPrivateReportMatchResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateCliPrivateReportEquationResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateEqDefResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateEqNResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateUnsafeRecSunfoldResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateSunfoldFResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateCliPrivateReportSunfoldFResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateCliPrivateReportFResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateCliPrivateReportImplementationAuxResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateSunfoldResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateInitUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateInitDataUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateInitPreludeUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateCliPrivateReportUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateCliPrivateReportStandaloneUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateLoopProofResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateStandaloneProofNResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateProofNResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateInitProofNResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateInitDataProofNResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateInitPreludeProofNResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateCliPrivateReportProofResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateCliPrivateReportStandaloneProofNResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"leanNameHashProofResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"leanNameBeqMatchResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateLeanNameResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateInitPreludeResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateInitResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"listToArrayAuxMatchResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateInitDataListToArrayResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateInitDataListResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateInitDataResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"coreObservablesSyntaxMatchResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateLeanSyntaxResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"arrayMapMProofResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"arrayMapMGoResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateArrayMapMResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateGoResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"stringExtraUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"mergeSortCompanionOnlyUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"mergeSortInternalMergeUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateLoopMatchOneResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateLoopMatchNResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateLoopUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateLoopEqDefResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateInsertIdxLoopUnaryResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateUnaryResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateMergeSortTRUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateRunUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateGoUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateMergeTrGoUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateSplitRevAtGoUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"mergeSortInternalSplitTraversalUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateFindLeadingSpacesConsumeUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"privateFindLeadingSpacesNextLineUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"coreObservablesLoopUnsafeRecResiduals\":{{\"observed\":{},\"names\":{},\"omitted\":{}}},",
                "\"baseLogicalRoot\":{},\"resultLogicalRoot\":{},",
                "\"extensionBlocksObserved\":{},\"extensionsInterpreted\":false,",
                "\"companionPartsLoaded\":{},\"companionModulesLoaded\":{},",
                "\"k2Checked\":false,\"g1Satisfied\":false{}}}\n"
            ),
            json_string(CHECK_OLEAN_SCHEMA),
            policy_summary.attestable,
            json_string(policy_summary.policy.as_str()),
            json_string(policy_summary.schema),
            policy_summary.attestable,
            policy_summary.policy.is_g1_eligible(),
            checker_policy_summary_json(&policy_summary),
            bytes,
            checked.modules.len(),
            imports,
            declarations,
            private_auxiliaries,
            private_companion_names,
            private_loop_observed,
            private_loop_names,
            private_loop_omitted,
            private_loop_missing,
            private_companion_observed,
            private_companion_names,
            private_companion_omitted,
            private_companion_missing,
            private_cli_private_report_loop_observed,
            private_cli_private_report_loop_names,
            private_cli_private_report_loop_omitted,
            private_cli_private_report_observed,
            private_cli_private_report_names,
            private_cli_private_report_omitted,
            core_observables_loop_observed,
            core_observables_loop_names,
            core_observables_loop_omitted,
            private_equation_observed,
            private_equation_names,
            private_equation_omitted,
            private_match_n_observed,
            private_match_n_names,
            private_match_n_omitted,
            private_cli_private_report_match_observed,
            private_cli_private_report_match_names,
            private_cli_private_report_match_omitted,
            private_cli_private_report_equation_observed,
            private_cli_private_report_equation_names,
            private_cli_private_report_equation_omitted,
            private_eq_def_observed,
            private_eq_def_names,
            private_eq_def_omitted,
            private_eq_n_observed,
            private_eq_n_names,
            private_eq_n_omitted,
            private_unsafe_observed,
            private_unsafe_names,
            private_unsafe_omitted,
            private_sunfold_f_observed,
            private_sunfold_f_names,
            private_sunfold_f_omitted,
            private_cli_private_report_sunfold_f_observed,
            private_cli_private_report_sunfold_f_names,
            private_cli_private_report_sunfold_f_omitted,
            private_cli_private_report_f_observed,
            private_cli_private_report_f_names,
            private_cli_private_report_f_omitted,
            private_cli_private_report_implementation_aux_observed,
            private_cli_private_report_implementation_aux_names,
            private_cli_private_report_implementation_aux_omitted,
            private_sunfold_observed,
            private_sunfold_names,
            private_sunfold_omitted,
            private_unsafe_rec_observed,
            private_unsafe_rec_names,
            private_unsafe_rec_omitted,
            private_init_unsafe_rec_observed,
            private_init_unsafe_rec_names,
            private_init_unsafe_rec_omitted,
            private_init_data_unsafe_rec_observed,
            private_init_data_unsafe_rec_names,
            private_init_data_unsafe_rec_omitted,
            private_init_prelude_unsafe_rec_observed,
            private_init_prelude_unsafe_rec_names,
            private_init_prelude_unsafe_rec_omitted,
            private_cli_private_report_unsafe_rec_observed,
            private_cli_private_report_unsafe_rec_names,
            private_cli_private_report_unsafe_rec_omitted,
            private_cli_private_report_standalone_unsafe_rec_observed,
            private_cli_private_report_standalone_unsafe_rec_names,
            private_cli_private_report_standalone_unsafe_rec_omitted,
            private_loop_proof_observed,
            private_loop_proof_names,
            private_loop_proof_omitted,
            private_standalone_proof_n_observed,
            private_standalone_proof_n_names,
            private_standalone_proof_n_omitted,
            private_proof_n_observed,
            private_proof_n_names,
            private_proof_n_omitted,
            private_init_proof_n_observed,
            private_init_proof_n_names,
            private_init_proof_n_omitted,
            private_init_data_proof_n_observed,
            private_init_data_proof_n_names,
            private_init_data_proof_n_omitted,
            private_init_prelude_proof_n_observed,
            private_init_prelude_proof_n_names,
            private_init_prelude_proof_n_omitted,
            private_cli_private_report_proof_observed,
            private_cli_private_report_proof_names,
            private_cli_private_report_proof_omitted,
            private_cli_private_report_standalone_proof_n_observed,
            private_cli_private_report_standalone_proof_n_names,
            private_cli_private_report_standalone_proof_n_omitted,
            lean_name_hash_proof_observed,
            lean_name_hash_proof_names,
            lean_name_hash_proof_omitted,
            lean_name_beq_match_observed,
            lean_name_beq_match_names,
            lean_name_beq_match_omitted,
            private_lean_name_observed,
            private_lean_name_names,
            private_lean_name_omitted,
            private_init_prelude_observed,
            private_init_prelude_names,
            private_init_prelude_omitted,
            private_init_observed,
            private_init_names,
            private_init_omitted,
            list_to_array_aux_match_observed,
            list_to_array_aux_match_names,
            list_to_array_aux_match_omitted,
            private_init_data_list_to_array_observed,
            private_init_data_list_to_array_names,
            private_init_data_list_to_array_omitted,
            private_init_data_list_observed,
            private_init_data_list_names,
            private_init_data_list_omitted,
            private_init_data_observed,
            private_init_data_names,
            private_init_data_omitted,
            core_observables_syntax_match_observed,
            core_observables_syntax_match_names,
            core_observables_syntax_match_omitted,
            private_lean_syntax_observed,
            private_lean_syntax_names,
            private_lean_syntax_omitted,
            array_map_m_proof_observed,
            array_map_m_proof_names,
            array_map_m_proof_omitted,
            array_map_m_go_observed,
            array_map_m_go_names,
            array_map_m_go_omitted,
            private_array_map_m_observed,
            private_array_map_m_names,
            private_array_map_m_omitted,
            private_go_observed,
            private_go_names,
            private_go_omitted,
            string_extra_unsafe_rec_observed,
            string_extra_unsafe_rec_names,
            string_extra_unsafe_rec_omitted,
            merge_sort_companion_only_unsafe_rec_observed,
            merge_sort_companion_only_unsafe_rec_names,
            merge_sort_companion_only_unsafe_rec_omitted,
            merge_sort_internal_merge_unsafe_rec_observed,
            merge_sort_internal_merge_unsafe_rec_names,
            merge_sort_internal_merge_unsafe_rec_omitted,
            private_loop_match_one_observed,
            private_loop_match_one_names,
            private_loop_match_one_omitted,
            private_loop_match_n_observed,
            private_loop_match_n_names,
            private_loop_match_n_omitted,
            private_loop_unsafe_rec_observed,
            private_loop_unsafe_rec_names,
            private_loop_unsafe_rec_omitted,
            private_loop_eq_def_observed,
            private_loop_eq_def_names,
            private_loop_eq_def_omitted,
            private_insert_idx_loop_unary_observed,
            private_insert_idx_loop_unary_names,
            private_insert_idx_loop_unary_omitted,
            private_unary_observed,
            private_unary_names,
            private_unary_omitted,
            private_merge_sort_tr_unsafe_rec_observed,
            private_merge_sort_tr_unsafe_rec_names,
            private_merge_sort_tr_unsafe_rec_omitted,
            private_run_unsafe_rec_observed,
            private_run_unsafe_rec_names,
            private_run_unsafe_rec_omitted,
            private_go_unsafe_rec_observed,
            private_go_unsafe_rec_names,
            private_go_unsafe_rec_omitted,
            private_merge_tr_go_unsafe_rec_observed,
            private_merge_tr_go_unsafe_rec_names,
            private_merge_tr_go_unsafe_rec_omitted,
            private_split_rev_at_go_unsafe_rec_observed,
            private_split_rev_at_go_unsafe_rec_names,
            private_split_rev_at_go_unsafe_rec_omitted,
            merge_sort_internal_split_traversal_unsafe_rec_observed,
            merge_sort_internal_split_traversal_unsafe_rec_names,
            merge_sort_internal_split_traversal_unsafe_rec_omitted,
            private_find_leading_spaces_consume_unsafe_rec_observed,
            private_find_leading_spaces_consume_unsafe_rec_names,
            private_find_leading_spaces_consume_unsafe_rec_omitted,
            private_find_leading_spaces_next_line_unsafe_rec_observed,
            private_find_leading_spaces_next_line_unsafe_rec_names,
            private_find_leading_spaces_next_line_unsafe_rec_omitted,
            core_observables_loop_unsafe_rec_observed,
            core_observables_loop_unsafe_rec_names,
            core_observables_loop_unsafe_rec_omitted,
            json_string(&checked.base_logical_root.to_string()),
            json_string(&checked.result_logical_root.to_string()),
            extensions,
            companion_modules > 0,
            companion_modules,
            receipts_json_fragment,
        )
    } else {
        format!(
            concat!(
                "closed .olean module-set declaration check: complete\n",
                "authority: K1 + independent checker\n",
                "artifact bytes: {}\n",
                "modules checked: {}\n",
                "imports resolved: {}\n",
                "declarations checked: {}\n",
                "decoded _private auxiliaries: {} (reporting only; not a G1 claim)\n",
                "decoded _private.loop auxiliaries: {} (reporting only; not a G1 claim)\n",
                "decoded _private.loop auxiliary names: {}\n",
                "decoded _private.loop auxiliary names omitted: {}\n",
                "decoded _private companion residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private companion residual names: {}\n",
                "decoded _private companion residual names omitted: {}\n",
                "decoded _private CliPrivateReport.loop residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private CliPrivateReport.loop residual names: {}\n",
                "decoded _private CliPrivateReport.loop residual names omitted: {}\n",
                "decoded _private CliPrivateReport residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private CliPrivateReport residual names: {}\n",
                "decoded _private CliPrivateReport residual names omitted: {}\n",
                "core-observables .loop residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "core-observables .loop residual names: {}\n",
                "core-observables .loop residual names omitted: {}\n",
                "decoded _private eq_def/match_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private eq_def/match_N residual names: {}\n",
                "decoded _private eq_def/match_N residual names omitted: {}\n",
                "decoded _private match_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private match_N residual names: {}\n",
                "decoded _private match_N residual names omitted: {}\n",
                "decoded _private CliPrivateReport.match_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private CliPrivateReport.match_N residual names: {}\n",
                "decoded _private CliPrivateReport.match_N residual names omitted: {}\n",
                "decoded _private CliPrivateReport equation residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private CliPrivateReport equation residual names: {}\n",
                "decoded _private CliPrivateReport equation residual names omitted: {}\n",
                "decoded _private eq_def residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private eq_def residual names: {}\n",
                "decoded _private eq_def residual names omitted: {}\n",
                "decoded _private eq_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private eq_N residual names: {}\n",
                "decoded _private eq_N residual names omitted: {}\n",
                "decoded _private _unsafe_rec/_sunfold residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private _unsafe_rec/_sunfold residual names: {}\n",
                "decoded _private _unsafe_rec/_sunfold residual names omitted: {}\n",
                "decoded _private _sunfold/_f residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private _sunfold/_f residual names: {}\n",
                "decoded _private _sunfold/_f residual names omitted: {}\n",
                "decoded _private CliPrivateReport _sunfold/_f residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private CliPrivateReport _sunfold/_f residual names: {}\n",
                "decoded _private CliPrivateReport _sunfold/_f residual names omitted: {}\n",
                "decoded _private CliPrivateReport _f residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private CliPrivateReport _f residual names: {}\n",
                "decoded _private CliPrivateReport _f residual names omitted: {}\n",
                "decoded _private CliPrivateReport direct implementation auxiliary residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private CliPrivateReport direct implementation auxiliary residual names: {}\n",
                "decoded _private CliPrivateReport direct implementation auxiliary residual names omitted: {}\n",
                "decoded _private _sunfold residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private _sunfold residual names: {}\n",
                "decoded _private _sunfold residual names omitted: {}\n",
                "decoded _private _unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private _unsafe_rec residual names: {}\n",
                "decoded _private _unsafe_rec residual names omitted: {}\n",
                "decoded _private Init _unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Init _unsafe_rec residual names: {}\n",
                "decoded _private Init _unsafe_rec residual names omitted: {}\n",
                "decoded _private Init.Data _unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Init.Data _unsafe_rec residual names: {}\n",
                "decoded _private Init.Data _unsafe_rec residual names omitted: {}\n",
                "decoded _private Init.Prelude _unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Init.Prelude _unsafe_rec residual names: {}\n",
                "decoded _private Init.Prelude _unsafe_rec residual names omitted: {}\n",
                "decoded _private CliPrivateReport _unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private CliPrivateReport _unsafe_rec residual names: {}\n",
                "decoded _private CliPrivateReport _unsafe_rec residual names omitted: {}\n",
                "decoded _private CliPrivateReport standalone _unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private CliPrivateReport standalone _unsafe_rec residual names: {}\n",
                "decoded _private CliPrivateReport standalone _unsafe_rec residual names omitted: {}\n",
                "decoded _private .loop._proof_* residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private .loop._proof_* residual names: {}\n",
                "decoded _private .loop._proof_* residual names omitted: {}\n",
                "decoded standalone _private _proof_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded standalone _private _proof_N residual names: {}\n",
                "decoded standalone _private _proof_N residual names omitted: {}\n",
                "decoded _private _proof_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private _proof_N residual names: {}\n",
                "decoded _private _proof_N residual names omitted: {}\n",
                "decoded _private Init _proof_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Init _proof_N residual names: {}\n",
                "decoded _private Init _proof_N residual names omitted: {}\n",
                "decoded _private Init.Data _proof_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Init.Data _proof_N residual names: {}\n",
                "decoded _private Init.Data _proof_N residual names omitted: {}\n",
                "decoded _private Init.Prelude _proof_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Init.Prelude _proof_N residual names: {}\n",
                "decoded _private Init.Prelude _proof_N residual names omitted: {}\n",
                "decoded _private CliPrivateReport _proof_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private CliPrivateReport _proof_N residual names: {}\n",
                "decoded _private CliPrivateReport _proof_N residual names omitted: {}\n",
                "decoded _private CliPrivateReport standalone _proof_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private CliPrivateReport standalone _proof_N residual names: {}\n",
                "decoded _private CliPrivateReport standalone _proof_N residual names omitted: {}\n",
                "decoded _private Lean.Name.hash._proof_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Lean.Name.hash._proof_N residual names: {}\n",
                "decoded _private Lean.Name.hash._proof_N residual names omitted: {}\n",
                "decoded _private Lean.Name.beq.match_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Lean.Name.beq.match_N residual names: {}\n",
                "decoded _private Lean.Name.beq.match_N residual names omitted: {}\n",
                "decoded _private Lean.Name residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Lean.Name residual names: {}\n",
                "decoded _private Lean.Name residual names omitted: {}\n",
                "decoded _private Init.Prelude residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Init.Prelude residual names: {}\n",
                "decoded _private Init.Prelude residual names omitted: {}\n",
                "decoded _private Init residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Init residual names: {}\n",
                "decoded _private Init residual names omitted: {}\n",
                "decoded _private List.toArrayAux.match_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private List.toArrayAux.match_N residual names: {}\n",
                "decoded _private List.toArrayAux.match_N residual names omitted: {}\n",
                "decoded _private Init.Data.List.ToArrayImpl residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Init.Data.List.ToArrayImpl residual names: {}\n",
                "decoded _private Init.Data.List.ToArrayImpl residual names omitted: {}\n",
                "decoded _private Init.Data.List residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Init.Data.List residual names: {}\n",
                "decoded _private Init.Data.List residual names omitted: {}\n",
                "decoded _private Init.Data residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Init.Data residual names: {}\n",
                "decoded _private Init.Data residual names omitted: {}\n",
                "core-observables Lean.Syntax match_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "core-observables Lean.Syntax match_N residual names: {}\n",
                "core-observables Lean.Syntax match_N residual names omitted: {}\n",
                "decoded _private Lean.Syntax residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Lean.Syntax residual names: {}\n",
                "decoded _private Lean.Syntax residual names omitted: {}\n",
                "decoded _private Array.mapM'._proof_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Array.mapM'._proof_N residual names: {}\n",
                "decoded _private Array.mapM'._proof_N residual names omitted: {}\n",
                "decoded _private Array.mapM'.go residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Array.mapM'.go residual names: {}\n",
                "decoded _private Array.mapM'.go residual names omitted: {}\n",
                "decoded _private Array.mapM' residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private Array.mapM' residual names: {}\n",
                "decoded _private Array.mapM' residual names omitted: {}\n",
                "decoded _private .go residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private .go residual names: {}\n",
                "decoded _private .go residual names omitted: {}\n",
                "decoded _private String.findLeadingSpacesSize _unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private String.findLeadingSpacesSize _unsafe_rec residual names: {}\n",
                "decoded _private String.findLeadingSpacesSize _unsafe_rec residual names omitted: {}\n",
                "decoded _private List.MergeSort companion-only _unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private List.MergeSort companion-only _unsafe_rec residual names: {}\n",
                "decoded _private List.MergeSort companion-only _unsafe_rec residual names omitted: {}\n",
                "decoded _private List.MergeSort internal merge _unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private List.MergeSort internal merge _unsafe_rec residual names: {}\n",
                "decoded _private List.MergeSort internal merge _unsafe_rec residual names omitted: {}\n",
                "decoded _private .loop.match_1 residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private .loop.match_1 residual names: {}\n",
                "decoded _private .loop.match_1 residual names omitted: {}\n",
                "decoded _private .loop.match_N residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private .loop.match_N residual names: {}\n",
                "decoded _private .loop.match_N residual names omitted: {}\n",
                "decoded _private .loop._unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private .loop._unsafe_rec residual names: {}\n",
                "decoded _private .loop._unsafe_rec residual names omitted: {}\n",
                "decoded _private .loop.eq_def residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private .loop.eq_def residual names: {}\n",
                "decoded _private .loop.eq_def residual names omitted: {}\n",
                "decoded _private insertIdx.loop._unary residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private insertIdx.loop._unary residual names: {}\n",
                "decoded _private insertIdx.loop._unary residual names omitted: {}\n",
                "decoded _private _unary residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private _unary residual names: {}\n",
                "decoded _private _unary residual names omitted: {}\n",
                "decoded _private mergeSortTR._unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private mergeSortTR._unsafe_rec residual names: {}\n",
                "decoded _private mergeSortTR._unsafe_rec residual names omitted: {}\n",
                "decoded _private .run._unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private .run._unsafe_rec residual names: {}\n",
                "decoded _private .run._unsafe_rec residual names omitted: {}\n",
                "decoded _private .go._unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private .go._unsafe_rec residual names: {}\n",
                "decoded _private .go._unsafe_rec residual names omitted: {}\n",
                "decoded _private mergeTR.go._unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private mergeTR.go._unsafe_rec residual names: {}\n",
                "decoded _private mergeTR.go._unsafe_rec residual names omitted: {}\n",
                "decoded _private splitRevAt.go._unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private splitRevAt.go._unsafe_rec residual names: {}\n",
                "decoded _private splitRevAt.go._unsafe_rec residual names omitted: {}\n",
                "decoded _private List.MergeSort internal split traversal _unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private List.MergeSort internal split traversal _unsafe_rec residual names: {}\n",
                "decoded _private List.MergeSort internal split traversal _unsafe_rec residual names omitted: {}\n",
                "decoded _private String.findLeadingSpacesSize.consumeSpaces._unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private String.findLeadingSpacesSize.consumeSpaces._unsafe_rec residual names: {}\n",
                "decoded _private String.findLeadingSpacesSize.consumeSpaces._unsafe_rec residual names omitted: {}\n",
                "decoded _private String.findLeadingSpacesSize.findNextLine._unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "decoded _private String.findLeadingSpacesSize.findNextLine._unsafe_rec residual names: {}\n",
                "decoded _private String.findLeadingSpacesSize.findNextLine._unsafe_rec residual names omitted: {}\n",
                "core-observables Lean.Syntax .loop._unsafe_rec residuals: {} (decoded companion names; reporting only; not a G1 claim)\n",
                "core-observables Lean.Syntax .loop._unsafe_rec residual names: {}\n",
                "core-observables Lean.Syntax .loop._unsafe_rec residual names omitted: {}\n",
                "module and declaration dependency order: derived\n",
                "base logical root: {}\n",
                "result logical root: {}\n",
                "extension blocks observed: {} (not interpreted)\n",
                "complete module companion chains loaded: {}\n",
                "{}",
                "K2 checked: no\n",
                "G1 satisfied: no\n{}"
            ),
            bytes,
            checked.modules.len(),
            imports,
            declarations,
            private_auxiliaries,
            private_loop_observed,
            private_loop_names,
            private_loop_omitted,
            private_companion_observed,
            private_companion_names,
            private_companion_omitted,
            private_cli_private_report_loop_observed,
            private_cli_private_report_loop_names,
            private_cli_private_report_loop_omitted,
            private_cli_private_report_observed,
            private_cli_private_report_names,
            private_cli_private_report_omitted,
            core_observables_loop_observed,
            core_observables_loop_names,
            core_observables_loop_omitted,
            private_equation_observed,
            private_equation_names,
            private_equation_omitted,
            private_match_n_observed,
            private_match_n_names,
            private_match_n_omitted,
            private_cli_private_report_match_observed,
            private_cli_private_report_match_names,
            private_cli_private_report_match_omitted,
            private_cli_private_report_equation_observed,
            private_cli_private_report_equation_names,
            private_cli_private_report_equation_omitted,
            private_eq_def_observed,
            private_eq_def_names,
            private_eq_def_omitted,
            private_eq_n_observed,
            private_eq_n_names,
            private_eq_n_omitted,
            private_unsafe_observed,
            private_unsafe_names,
            private_unsafe_omitted,
            private_sunfold_f_observed,
            private_sunfold_f_names,
            private_sunfold_f_omitted,
            private_cli_private_report_sunfold_f_observed,
            private_cli_private_report_sunfold_f_names,
            private_cli_private_report_sunfold_f_omitted,
            private_cli_private_report_f_observed,
            private_cli_private_report_f_names,
            private_cli_private_report_f_omitted,
            private_cli_private_report_implementation_aux_observed,
            private_cli_private_report_implementation_aux_names,
            private_cli_private_report_implementation_aux_omitted,
            private_sunfold_observed,
            private_sunfold_names,
            private_sunfold_omitted,
            private_unsafe_rec_observed,
            private_unsafe_rec_names,
            private_unsafe_rec_omitted,
            private_init_unsafe_rec_observed,
            private_init_unsafe_rec_names,
            private_init_unsafe_rec_omitted,
            private_init_data_unsafe_rec_observed,
            private_init_data_unsafe_rec_names,
            private_init_data_unsafe_rec_omitted,
            private_init_prelude_unsafe_rec_observed,
            private_init_prelude_unsafe_rec_names,
            private_init_prelude_unsafe_rec_omitted,
            private_cli_private_report_unsafe_rec_observed,
            private_cli_private_report_unsafe_rec_names,
            private_cli_private_report_unsafe_rec_omitted,
            private_cli_private_report_standalone_unsafe_rec_observed,
            private_cli_private_report_standalone_unsafe_rec_names,
            private_cli_private_report_standalone_unsafe_rec_omitted,
            private_loop_proof_observed,
            private_loop_proof_names,
            private_loop_proof_omitted,
            private_standalone_proof_n_observed,
            private_standalone_proof_n_names,
            private_standalone_proof_n_omitted,
            private_proof_n_observed,
            private_proof_n_names,
            private_proof_n_omitted,
            private_init_proof_n_observed,
            private_init_proof_n_names,
            private_init_proof_n_omitted,
            private_init_data_proof_n_observed,
            private_init_data_proof_n_names,
            private_init_data_proof_n_omitted,
            private_init_prelude_proof_n_observed,
            private_init_prelude_proof_n_names,
            private_init_prelude_proof_n_omitted,
            private_cli_private_report_proof_observed,
            private_cli_private_report_proof_names,
            private_cli_private_report_proof_omitted,
            private_cli_private_report_standalone_proof_n_observed,
            private_cli_private_report_standalone_proof_n_names,
            private_cli_private_report_standalone_proof_n_omitted,
            lean_name_hash_proof_observed,
            lean_name_hash_proof_names,
            lean_name_hash_proof_omitted,
            lean_name_beq_match_observed,
            lean_name_beq_match_names,
            lean_name_beq_match_omitted,
            private_lean_name_observed,
            private_lean_name_names,
            private_lean_name_omitted,
            private_init_prelude_observed,
            private_init_prelude_names,
            private_init_prelude_omitted,
            private_init_observed,
            private_init_names,
            private_init_omitted,
            list_to_array_aux_match_observed,
            list_to_array_aux_match_names,
            list_to_array_aux_match_omitted,
            private_init_data_list_to_array_observed,
            private_init_data_list_to_array_names,
            private_init_data_list_to_array_omitted,
            private_init_data_list_observed,
            private_init_data_list_names,
            private_init_data_list_omitted,
            private_init_data_observed,
            private_init_data_names,
            private_init_data_omitted,
            core_observables_syntax_match_observed,
            core_observables_syntax_match_names,
            core_observables_syntax_match_omitted,
            private_lean_syntax_observed,
            private_lean_syntax_names,
            private_lean_syntax_omitted,
            array_map_m_proof_observed,
            array_map_m_proof_names,
            array_map_m_proof_omitted,
            array_map_m_go_observed,
            array_map_m_go_names,
            array_map_m_go_omitted,
            private_array_map_m_observed,
            private_array_map_m_names,
            private_array_map_m_omitted,
            private_go_observed,
            private_go_names,
            private_go_omitted,
            string_extra_unsafe_rec_observed,
            string_extra_unsafe_rec_names,
            string_extra_unsafe_rec_omitted,
            merge_sort_companion_only_unsafe_rec_observed,
            merge_sort_companion_only_unsafe_rec_names,
            merge_sort_companion_only_unsafe_rec_omitted,
            merge_sort_internal_merge_unsafe_rec_observed,
            merge_sort_internal_merge_unsafe_rec_names,
            merge_sort_internal_merge_unsafe_rec_omitted,
            private_loop_match_one_observed,
            private_loop_match_one_names,
            private_loop_match_one_omitted,
            private_loop_match_n_observed,
            private_loop_match_n_names,
            private_loop_match_n_omitted,
            private_loop_unsafe_rec_observed,
            private_loop_unsafe_rec_names,
            private_loop_unsafe_rec_omitted,
            private_loop_eq_def_observed,
            private_loop_eq_def_names,
            private_loop_eq_def_omitted,
            private_insert_idx_loop_unary_observed,
            private_insert_idx_loop_unary_names,
            private_insert_idx_loop_unary_omitted,
            private_unary_observed,
            private_unary_names,
            private_unary_omitted,
            private_merge_sort_tr_unsafe_rec_observed,
            private_merge_sort_tr_unsafe_rec_names,
            private_merge_sort_tr_unsafe_rec_omitted,
            private_run_unsafe_rec_observed,
            private_run_unsafe_rec_names,
            private_run_unsafe_rec_omitted,
            private_go_unsafe_rec_observed,
            private_go_unsafe_rec_names,
            private_go_unsafe_rec_omitted,
            private_merge_tr_go_unsafe_rec_observed,
            private_merge_tr_go_unsafe_rec_names,
            private_merge_tr_go_unsafe_rec_omitted,
            private_split_rev_at_go_unsafe_rec_observed,
            private_split_rev_at_go_unsafe_rec_names,
            private_split_rev_at_go_unsafe_rec_omitted,
            merge_sort_internal_split_traversal_unsafe_rec_observed,
            merge_sort_internal_split_traversal_unsafe_rec_names,
            merge_sort_internal_split_traversal_unsafe_rec_omitted,
            private_find_leading_spaces_consume_unsafe_rec_observed,
            private_find_leading_spaces_consume_unsafe_rec_names,
            private_find_leading_spaces_consume_unsafe_rec_omitted,
            private_find_leading_spaces_next_line_unsafe_rec_observed,
            private_find_leading_spaces_next_line_unsafe_rec_names,
            private_find_leading_spaces_next_line_unsafe_rec_omitted,
            core_observables_loop_unsafe_rec_observed,
            core_observables_loop_unsafe_rec_names,
            core_observables_loop_unsafe_rec_omitted,
            checked.base_logical_root,
            checked.result_logical_root,
            extensions,
            companion_modules,
            checker_policy_summary_human(&policy_summary),
            receipts_human_line,
        )
    };
    MultiplexerOutput::success(stdout)
}

const CHECK_OLEAN_FRONTIER_SCHEMA: &str = "fln.check-olean-frontier/1";

/// Join the modules under each further root to `modules`, in root order, for a
/// frontier over a library together with the libraries it imports. A root must
/// be a real directory, a module name found under two roots is refused (the
/// set would not say which artifact it checked), and `max_bytes` bounds the
/// whole set, not each root.
fn add_module_set_roots(
    mut modules: Vec<NamedOleanBytes>,
    roots: &[PathBuf],
    max_bytes: usize,
) -> Result<Vec<NamedOleanBytes>, (&'static str, String)> {
    if roots.is_empty() {
        return Ok(modules);
    }
    let module_bytes = |module: &NamedOleanBytes| {
        module.bytes.len()
            + module.server_bytes.as_ref().map_or(0, Vec::len)
            + module.private_bytes.as_ref().map_or(0, Vec::len)
    };
    let mut used = modules.iter().map(module_bytes).sum::<usize>();
    let mut names = modules
        .iter()
        .map(|module| module.name.clone())
        .collect::<BTreeSet<_>>();
    for root in roots {
        match std::fs::symlink_metadata(root) {
            Ok(metadata) if !metadata.file_type().is_symlink() && metadata.is_dir() => {}
            Ok(_) => {
                return Err((
                    "input",
                    format!(
                        "module-set root {} must be a real directory, not a symlink or a file",
                        root.display()
                    ),
                ));
            }
            Err(error) => {
                return Err((
                    "input",
                    format!("cannot inspect {}: {error}", root.display()),
                ));
            }
        }
        let added = collect_olean_directory_with_budget(root, &mut used, max_bytes)
            .map_err(|error| (error.class(), error.to_string()))?;
        for module in added {
            if !names.insert(module.name.clone()) {
                return Err((
                    "input",
                    format!(
                        "module {} is found under more than one root; the last was {}",
                        module.name.to_display_string(),
                        root.display()
                    ),
                ));
            }
            modules.push(module);
        }
    }
    let limit = fln::OleanCheckLimits::new(
        max_bytes,
        fln::Budget::for_stack_bytes(SOURCE_RUN_KERNEL_STACK_BYTES),
    )
    .max_modules;
    if modules.len() > limit {
        return Err((
            "resource",
            format!(
                ".olean module count {} exceeds the limit {limit}",
                modules.len()
            ),
        ));
    }
    Ok(modules)
}

/// `fln check-olean --continue DIR`: one verdict row per module instead of an
/// all-or-nothing answer. Exit 0 only when every module is accepted; 4 on any
/// internal fault; 1 when any module failed or was blocked; 3 when the only
/// non-acceptances are inconclusive.
#[allow(clippy::too_many_arguments)]
fn check_olean_module_frontier(
    modules: Vec<NamedOleanBytes>,
    receipts: Option<ReceiptRequest>,
    max_bytes: usize,
    max_steps: Option<u64>,
    policy: fln::VerificationPolicy,
    olean_epoch: Option<String>,
    json: bool,
    provisional: Option<std::num::NonZeroUsize>,
    progress: bool,
    jobs: std::num::NonZeroUsize,
) -> MultiplexerOutput {
    let worker = match std::thread::Builder::new()
        .name("fln-check-olean-frontier".to_owned())
        .stack_size(OLEAN_CHECK_KERNEL_STACK_BYTES)
        .spawn(move || {
            let inputs: Vec<fln::OleanModuleInput<'_>> = modules
                .iter()
                .map(|module| fln::OleanModuleInput {
                    name: &module.name,
                    artifact: &module.bytes,
                    server_artifact: module.server_bytes.as_deref(),
                    private_artifact: module.private_bytes.as_deref(),
                })
                .collect();
            let engine = fln::Engine::from_environment(fln::Environment::new());
            let mut stream = |event: fln::OleanFrontierEvent<'_>| {
                if progress {
                    let line = match event {
                        fln::OleanFrontierEvent::Started {
                            position,
                            total,
                            module,
                        } => format!(
                            "{{\"schema\":\"fln.check-olean-frontier-progress/2\",\"event\":\"started\",\"position\":{position},\"total\":{total},\"module\":{}}}\n",
                            json_string(&module.to_display_string()),
                        ),
                        fln::OleanFrontierEvent::Retrying {
                            position,
                            total,
                            module,
                            previous,
                        } => {
                            let detail = BoundedText::new(format!("{:?}", previous.first_refusal));
                            format!(
                                concat!(
                                    "{{\"schema\":\"fln.check-olean-frontier-progress/2\",",
                                    "\"event\":\"retrying\",\"position\":{position},\"total\":{total},",
                                    "\"module\":{},\"attempt\":2,\"isolated\":true,",
                                    "\"firstElapsedMs\":{},\"firstRefusal\":{},\"detailTruncated\":{}}}\n"
                                ),
                                json_string(&module.to_display_string()),
                                previous.first_elapsed.as_millis(),
                                json_string(detail.text()),
                                detail.truncated(),
                                position = position,
                                total = total,
                            )
                        },
                        // In completion order, so a crash keeps every row that
                        // exists; `decided` repeats it in frontier order.
                        fln::OleanFrontierEvent::Settled {
                            position,
                            total,
                            row,
                        } => format!(
                            "{{\"schema\":\"fln.check-olean-frontier-progress/2\",\"event\":\"settled\",\"position\":{position},\"total\":{total},{}}}\n",
                            frontier_row_fields(row).json_members(),
                        ),
                        fln::OleanFrontierEvent::Decided {
                            position,
                            total,
                            row,
                        } => format!(
                            "{{\"schema\":\"fln.check-olean-frontier-progress/2\",\"event\":\"decided\",\"position\":{position},\"total\":{total},{}}}\n",
                            frontier_row_fields(row).json_members(),
                        ),
                    };
                    use std::io::Write as _;
                    let mut stderr = std::io::stderr().lock();
                    // A progress line that cannot be written must not change the
                    // verdicts, which the final document still carries in full.
                    let _ = stderr.write_all(line.as_bytes());
                    let _ = stderr.flush();
                }
            };
            let limits = check_olean_limits_with_epoch(
                max_bytes,
                max_steps,
                policy,
                olean_epoch.as_deref(),
            );
            let frontier_jobs = check_olean_jobs(jobs);
            if let Some(cap) = provisional {
                let mut phase2_stream = |completed: usize,
                                         total: usize,
                                         row: &fln::ProvisionalFrontierRow| {
                    if !progress {
                        return;
                    }
                    let verdict = match &row.verdict {
                        fln::ProvisionalModuleVerdict::Accepted { .. } => "accepted",
                        fln::ProvisionalModuleVerdict::AcceptedUnderAssumptions { .. } => {
                            "accepted-under-assumptions"
                        }
                        fln::ProvisionalModuleVerdict::Failed(_) => "failed",
                        fln::ProvisionalModuleVerdict::Inconclusive { .. } => "inconclusive",
                        fln::ProvisionalModuleVerdict::InternalFault(_) => "internal-fault",
                        fln::ProvisionalModuleVerdict::Blocked { .. } => "blocked",
                    };
                    let line = format!(
                        "{{\"schema\":\"fln.check-olean-frontier-progress/2\",\"event\":\"phase2_decided\",\"position\":{completed},\"total\":{total},\"module\":{},\"verdict\":{},\"assumedDeclarations\":{},\"k1Steps\":{},\"elapsedMs\":{}}}\n",
                        json_string(&row.name.to_display_string()),
                        json_string(verdict),
                        row.assumed_declarations,
                        row.k1_steps,
                        row.elapsed.as_millis(),
                    );
                    use std::io::Write as _;
                    let mut stderr = std::io::stderr().lock();
                    let _ = stderr.write_all(line.as_bytes());
                    let _ = stderr.flush();
                };
                match engine.check_olean_frontier_provisional_rows_scheduled_with_progress(
                    &inputs,
                    &fln::KVMap::new(),
                    limits,
                    frontier_jobs.with_provisional_cap(cap),
                    None,
                    &mut stream,
                    Some(&mut phase2_stream),
                ) {
                    Ok(frontier) => {
                        if frontier.has_phase2_rows {
                            return render_check_olean_provisional_frontier(&frontier, json, None);
                        }
                        with_frontier_receipts(
                            receipts.as_ref().and_then(|request| match request {
                                ReceiptRequest::Write(path) => Some(ReceiptTarget::Publish(path)),
                                ReceiptRequest::Verify(_) => None,
                            }),
                            &modules,
                            limits,
                            frontier.policy_summary,
                            &frontier.phase1_rows,
                            json,
                            |written| {
                                render_check_olean_provisional_frontier(&frontier, json, written)
                            },
                        )
                    }
                    Err(error) => {
                        let (class, authority, exit_code) = check_olean_error_disposition(&error);
                        check_olean_failure_with_policy(
                            class,
                            &error.to_string(),
                            authority && policy.is_attestable(),
                            Some(policy),
                            json,
                            exit_code,
                        )
                    }
                }
            } else {
                let evidence = receipt_coverage::FrontierEvidence::default();
                let observe = |module: &fln::Name, before: &fln::Environment, decoded: &fln::DecodedOlean,
                               rows: &[fln::OleanCheckedDeclaration]| {
                    evidence.observe(module, before, decoded, rows);
                };
                let verify = matches!(receipts, Some(ReceiptRequest::Verify(_)));
                match engine.check_olean_frontier_rows_scheduled(
                    &inputs,
                    &fln::KVMap::new(),
                    limits,
                    frontier_jobs,
                    &mut stream,
                    verify.then_some(&observe as &fln::FrontierAdmissionObserver<'_>),
                ) {
                    Ok(frontier) => with_frontier_receipts(
                        receipts.as_ref().map(|request| match request {
                            ReceiptRequest::Write(path) => ReceiptTarget::Publish(path),
                            ReceiptRequest::Verify(path) => ReceiptTarget::CompareFrontier(path, evidence),
                        }),
                        &modules,
                        limits,
                        frontier.policy_summary,
                        &frontier.rows,
                        json,
                        |written| render_check_olean_frontier(&frontier, json, written),
                    ),
                    Err(error) => {
                        let (class, authority, exit_code) = check_olean_error_disposition(&error);
                        check_olean_failure_with_policy(
                            class,
                            &error.to_string(),
                            authority && policy.is_attestable(),
                            Some(policy),
                            json,
                            exit_code,
                        )
                    }
                }
            }
        }) {
        Ok(worker) => worker,
        Err(error) => {
            return check_olean_failure_with_policy(
                "internal-fault",
                &format!("could not start bounded kernel worker: {error}"),
                false,
                Some(policy),
                json,
                4,
            );
        }
    };
    match worker.join() {
        Ok(output) => output,
        Err(_) => check_olean_failure_with_policy(
            "internal-fault",
            "bounded kernel worker panicked",
            false,
            Some(policy),
            json,
            4,
        ),
    }
}

/// One frontier row's reported fields, shared by the final document and the
/// `--progress` stream so the two can never describe a row differently.
struct FrontierRowFields {
    module: String,
    verdict: &'static str,
    count: usize,
    elapsed_ms: u128,
    detail: BoundedText,
    blocked_by: String,
    memory_retry: Option<(u128, BoundedText)>,
    decode_memory_retry: Option<FrontierDecodeRetryFields>,
    memory: fln::OleanFrontierMemoryAttribution,
    policy_summary: fln::CheckerPolicySummary,
}

struct FrontierDecodeRetryFields {
    first_elapsed_ms: u128,
    first_error: BoundedText,
    retry_elapsed_ms: u128,
    retry_class: Option<&'static str>,
    retry_error: BoundedText,
}

impl FrontierRowFields {
    fn attempt_number(&self) -> u8 {
        if self.memory_retry.is_some() || self.decode_memory_retry.is_some() {
            2
        } else {
            1
        }
    }

    fn memory_json_object(&self) -> String {
        format!(
            concat!(
                "{{\"estimatedBytes\":{},\"peakBytes\":{},\"estimateErrorBytes\":{},",
                "\"estimateDirection\":{},\"k1EnvironmentDeltaBytes\":{},\"checkerBytes\":{},",
                "\"decodedOleanBytes\":{},\"admittedEntriesBytes\":{},\"admissionDeferrals\":{}}}"
            ),
            self.memory.estimated_bytes,
            self.memory.peak_bytes,
            self.memory.estimate_error_bytes,
            json_string(self.memory.estimate_direction.as_str()),
            self.memory.k1_environment_delta_bytes,
            self.memory.checker_bytes,
            self.memory.decoded_olean_bytes,
            self.memory.admitted_entries_bytes,
            self.memory.admission_deferrals,
        )
    }

    fn json_members(&self) -> String {
        let mut members = format!(
            concat!(
                "\"module\":{},\"verdict\":{},\"declarations\":{},\"elapsedMs\":{},",
                "\"attempt\":{},\"detail\":{},\"detailTruncated\":{},\"blockedBy\":{},\"memory\":{},",
                "\"checkerPolicy\":{}"
            ),
            json_string(&self.module),
            json_string(self.verdict),
            self.count,
            self.elapsed_ms,
            self.attempt_number(),
            json_string(self.detail.text()),
            self.detail.truncated(),
            if self.blocked_by.is_empty() {
                "null".to_owned()
            } else {
                json_string(&self.blocked_by)
            },
            self.memory_json_object(),
            checker_policy_summary_json(&self.policy_summary),
        );
        if let Some((first_elapsed_ms, first_refusal)) = &self.memory_retry {
            members.push_str(&format!(
                concat!(
                    ",\"attempts\":[{{\"attempt\":1,\"isolated\":false,",
                    "\"verdict\":\"inconclusive\",\"elapsedMs\":{},\"detail\":{},",
                    "\"detailTruncated\":{}}},{{\"attempt\":2,\"isolated\":true,",
                    "\"verdict\":{},\"elapsedMs\":{}}}]"
                ),
                first_elapsed_ms,
                json_string(first_refusal.text()),
                first_refusal.truncated(),
                json_string(self.verdict),
                self.elapsed_ms.saturating_sub(*first_elapsed_ms),
            ));
        }
        if let Some(retry) = &self.decode_memory_retry {
            members.push_str(&format!(
                concat!(
                    ",\"decodeAttempts\":[{{\"attempt\":1,\"isolated\":false,",
                    "\"result\":\"error\",\"class\":\"resource\",\"elapsedMs\":{},",
                    "\"detail\":{},\"detailTruncated\":{}}},",
                    "{{\"attempt\":2,\"isolated\":true,\"result\":{},\"class\":{},",
                    "\"elapsedMs\":{},\"detail\":{},\"detailTruncated\":{}}}]"
                ),
                retry.first_elapsed_ms,
                json_string(retry.first_error.text()),
                retry.first_error.truncated(),
                json_string(if retry.retry_class.is_some() {
                    "error"
                } else {
                    "decoded"
                }),
                retry
                    .retry_class
                    .map_or_else(|| "null".to_owned(), json_string),
                retry.retry_elapsed_ms,
                json_string(retry.retry_error.text()),
                retry.retry_error.truncated(),
            ));
        }
        members
    }
}

fn frontier_row_fields(row: &fln::OleanFrontierRow) -> FrontierRowFields {
    let (verdict, count, detail, blocked_by) = match &row.verdict {
        fln::OleanModuleVerdict::Accepted { declarations } => {
            ("accepted", *declarations, String::new(), String::new())
        }
        fln::OleanModuleVerdict::Failed(error) => ("failed", 0, error.to_string(), String::new()),
        fln::OleanModuleVerdict::Inconclusive(reason) => {
            ("inconclusive", 0, format!("{reason:?}"), String::new())
        }
        fln::OleanModuleVerdict::InternalFault(fault) => {
            ("internal-fault", 0, format!("{fault:?}"), String::new())
        }
        fln::OleanModuleVerdict::Blocked { by } => {
            ("blocked", 0, String::new(), by.to_display_string())
        }
    };
    FrontierRowFields {
        module: row.name.to_display_string(),
        verdict,
        count,
        elapsed_ms: row.elapsed.as_millis(),
        detail: BoundedText::new(detail),
        blocked_by,
        memory_retry: row.memory_retry.as_ref().map(|retry| {
            (
                retry.first_elapsed.as_millis(),
                BoundedText::new(format!("{:?}", retry.first_refusal)),
            )
        }),
        decode_memory_retry: row.decode_memory_retry.as_ref().map(|retry| {
            let (retry_class, retry_error) = match &retry.retry_result {
                Ok(()) => (None, String::new()),
                Err(error) => (
                    Some(check_olean_error_disposition(error).0),
                    error.to_string(),
                ),
            };
            FrontierDecodeRetryFields {
                first_elapsed_ms: retry.first_elapsed.as_millis(),
                first_error: BoundedText::new(retry.first_error.to_string()),
                retry_elapsed_ms: retry.retry_elapsed.as_millis(),
                retry_class,
                retry_error: BoundedText::new(retry_error),
            }
        }),
        memory: row.memory,
        policy_summary: row.policy_summary,
    }
}

fn render_check_olean_frontier<E>(
    frontier: &fln::OleanFrontier<E>,
    json: bool,
    written: Option<&WrittenReceiptSet>,
) -> MultiplexerOutput {
    let (mut accepted, mut failed, mut inconclusive, mut faulted, mut blocked) = (0, 0, 0, 0, 0);
    let mut declarations = 0_usize;
    let mut rendered_fields = Vec::with_capacity(frontier.rows.len());
    let mut rows = Vec::with_capacity(frontier.rows.len());
    let mut lines = Vec::new();
    for row in &frontier.rows {
        let fields = frontier_row_fields(row);
        match fields.verdict {
            "accepted" => {
                accepted += 1;
                declarations += fields.count;
            }
            "failed" => failed += 1,
            "inconclusive" => inconclusive += 1,
            "internal-fault" => faulted += 1,
            _ => blocked += 1,
        }
        rows.push(format!("{{{}}}", fields.json_members()));
        let (module, verdict, count, elapsed_ms, detail, blocked_by) = (
            &fields.module,
            fields.verdict,
            fields.count,
            fields.elapsed_ms,
            &fields.detail,
            &fields.blocked_by,
        );
        lines.push(match verdict {
            "accepted" => {
                format!("  accepted      {module}: {count} declarations in {elapsed_ms} ms")
            }
            "blocked" => {
                format!("  blocked       {module}: import {blocked_by} has no accepted verdict")
            }
            other => format!("  {other:<13} {module}: {}", detail.text()),
        });
        lines.push(format!(
            "    memory: attempt={} wall={} ms estimate={} B peak={} B error={} ({}) (k1Delta={} B, checker={} B, decodedOlean={} B, admittedEntries={} B, deferrals={})",
            fields.attempt_number(),
            elapsed_ms,
            fields.memory.estimated_bytes,
            fields.memory.peak_bytes,
            fields.memory.estimate_error_bytes,
            fields.memory.estimate_direction.as_str(),
            fields.memory.k1_environment_delta_bytes,
            fields.memory.checker_bytes,
            fields.memory.decoded_olean_bytes,
            fields.memory.admitted_entries_bytes,
            fields.memory.admission_deferrals,
        ));
        if let Some((first_elapsed_ms, first_refusal)) = &fields.memory_retry {
            lines.push(format!(
                "    isolated retry after host-memory refusal in {first_elapsed_ms} ms: {}",
                first_refusal.text(),
            ));
        }
        if let Some(retry) = &fields.decode_memory_retry {
            lines.push(format!(
                "    isolated decode retry after host-memory refusal in {} ms: {}",
                retry.first_elapsed_ms,
                retry.first_error.text(),
            ));
            lines.push(match retry.retry_class {
                None => format!(
                    "    retry decoded in {} ms; council verdict: {verdict}",
                    retry.retry_elapsed_ms
                ),
                Some(class) => format!(
                    "    decode retry {class} in {} ms: {}",
                    retry.retry_elapsed_ms,
                    retry.retry_error.text()
                ),
            });
        }
        rendered_fields.push(fields);
    }
    let mut ranked: Vec<usize> = (0..rendered_fields.len()).collect();
    ranked.sort_by(|left, right| {
        rendered_fields[*right]
            .memory
            .peak_bytes
            .cmp(&rendered_fields[*left].memory.peak_bytes)
            .then_with(|| left.cmp(right))
    });
    ranked.truncate(20);
    let top_memory_json: Vec<String> = ranked
        .iter()
        .map(|&index| {
            let fields = &rendered_fields[index];
            format!(
                "{{\"module\":{},\"verdict\":{},\"attempt\":{},\"elapsedMs\":{},\"memory\":{}}}",
                json_string(&fields.module),
                json_string(fields.verdict),
                fields.attempt_number(),
                fields.elapsed_ms,
                fields.memory_json_object(),
            )
        })
        .collect();
    if !ranked.is_empty() {
        lines.push("top memory rows (up to 20 by peak bytes):".to_owned());
        for (rank, &index) in ranked.iter().enumerate() {
            let fields = &rendered_fields[index];
            lines.push(format!(
                "  {:>2}. {} ({}, attempt {}, {} ms): peak={} B estimate={} B (k1Delta={} B, checker={} B, decodedOlean={} B, admittedEntries={} B)",
                rank + 1,
                fields.module,
                fields.verdict,
                fields.attempt_number(),
                fields.elapsed_ms,
                fields.memory.peak_bytes,
                fields.memory.estimated_bytes,
                fields.memory.k1_environment_delta_bytes,
                fields.memory.checker_bytes,
                fields.memory.decoded_olean_bytes,
                fields.memory.admitted_entries_bytes,
            ));
        }
    }
    let total = frontier.rows.len();
    let exit_code = if faulted > 0 {
        4
    } else if failed > 0 || blocked > 0 {
        1
    } else if inconclusive > 0 {
        3
    } else {
        0
    };
    let policy_summary = &frontier.policy_summary;
    let summary = format!(
        "council modules: {accepted}/{total} accepted, {declarations} declarations; {failed} failed, {inconclusive} inconclusive, {faulted} internal-fault, {blocked} blocked"
    );
    let output = if json {
        let receipts = written.map_or_else(String::new, |set| {
            format!(",\"receipts\":{}", set.summary_json())
        });
        format!(
            concat!(
                "{{\"schema\":{},\"outcome\":{},\"authority\":{},\"trust\":\"recheck\",",
                "\"policy\":{},\"policySchema\":{},\"attestable\":{},\"g1Eligible\":{},\"checkerPolicy\":{},",
                "\"modules\":{},\"accepted\":{},\"failed\":{},\"inconclusive\":{},\"internalFault\":{},",
                "\"blocked\":{},\"acceptedDeclarations\":{},\"topMemoryRows\":[{}],\"rows\":[{}]{}}}\n"
            ),
            json_string(CHECK_OLEAN_FRONTIER_SCHEMA),
            json_string(if exit_code == 0 {
                "complete"
            } else {
                "frontier"
            }),
            policy_summary.attestable,
            json_string(policy_summary.policy.as_str()),
            json_string(policy_summary.schema),
            policy_summary.attestable,
            policy_summary.policy.is_g1_eligible(),
            checker_policy_summary_json(policy_summary),
            total,
            accepted,
            failed,
            inconclusive,
            faulted,
            blocked,
            declarations,
            top_memory_json.join(","),
            rows.join(","),
            receipts,
        )
    } else {
        format!(
            "fln check-olean --continue: {summary}\n{}{}\n{}",
            checker_policy_summary_human(policy_summary),
            lines.join("\n"),
            written.map_or_else(String::new, WrittenReceiptSet::human_line),
        )
    };
    if exit_code == 0 {
        MultiplexerOutput::success(output)
    } else {
        MultiplexerOutput {
            stdout: output,
            stderr: String::new(),
            exit_code,
        }
    }
}

fn json_name_array(names: &[fln::Name]) -> String {
    let items: Vec<String> = names
        .iter()
        .map(|name| json_string(&name.to_display_string()))
        .collect();
    format!("[{}]", items.join(","))
}

fn render_check_olean_provisional_frontier<E>(
    frontier: &fln::ProvisionalFrontier<E>,
    json: bool,
    written: Option<&WrittenReceiptSet>,
) -> MultiplexerOutput {
    let counts = frontier.counts();
    let authority = frontier.is_authoritative();
    let exit_code = frontier.exit_code();
    let policy_summary = &frontier.policy_summary;

    let mut rows_json = Vec::with_capacity(frontier.rows.len());
    let mut ranked_rows = Vec::with_capacity(frontier.rows.len());
    let mut lines = Vec::new();
    for row in &frontier.rows {
        let module = row.name.to_display_string();
        let elapsed_ms = row.elapsed.as_millis();
        let (verdict, decls, total_decls, detail_text, blocked_by, blocked_reason, assumed_names) =
            match &row.verdict {
                fln::ProvisionalModuleVerdict::Accepted { declarations } => (
                    "accepted",
                    *declarations,
                    *declarations,
                    String::new(),
                    String::new(),
                    String::new(),
                    Vec::new(),
                ),
                fln::ProvisionalModuleVerdict::AcceptedUnderAssumptions { declarations } => (
                    "accepted-under-assumptions",
                    *declarations,
                    *declarations,
                    String::new(),
                    String::new(),
                    String::new(),
                    Vec::new(),
                ),
                fln::ProvisionalModuleVerdict::Failed(err) => (
                    "failed",
                    0,
                    0,
                    err.to_string(),
                    String::new(),
                    String::new(),
                    Vec::new(),
                ),
                fln::ProvisionalModuleVerdict::Inconclusive {
                    reason,
                    accepted_declarations,
                    total_declarations,
                    assumed_declaration_names,
                } => (
                    "inconclusive",
                    *accepted_declarations,
                    *total_declarations,
                    format!("{reason:?}"),
                    String::new(),
                    String::new(),
                    assumed_declaration_names.clone(),
                ),
                fln::ProvisionalModuleVerdict::InternalFault(fault) => (
                    "internal-fault",
                    0,
                    0,
                    format!("{fault:?}"),
                    String::new(),
                    String::new(),
                    Vec::new(),
                ),
                fln::ProvisionalModuleVerdict::Blocked { by, reason } => (
                    "blocked",
                    0,
                    0,
                    String::new(),
                    by.to_display_string(),
                    (*reason).to_owned(),
                    Vec::new(),
                ),
            };
        let detail = BoundedText::new(detail_text);
        let attempt: u8 = if row.memory_retry.is_some() || row.decode_memory_retry.is_some() {
            2
        } else {
            1
        };
        let memory_json = format!(
            concat!(
                "{{\"estimatedBytes\":{},\"peakBytes\":{},\"estimateErrorBytes\":{},",
                "\"estimateDirection\":{},\"k1EnvironmentDeltaBytes\":{},\"checkerBytes\":{},",
                "\"decodedOleanBytes\":{},\"admittedEntriesBytes\":{},\"admissionDeferrals\":{}}}"
            ),
            row.memory.estimated_bytes,
            row.memory.peak_bytes,
            row.memory.estimate_error_bytes,
            json_string(row.memory.estimate_direction.as_str()),
            row.memory.k1_environment_delta_bytes,
            row.memory.checker_bytes,
            row.memory.decoded_olean_bytes,
            row.memory.admitted_entries_bytes,
            row.memory.admission_deferrals,
        );
        rows_json.push(format!(
            concat!(
                "{{\"phase\":{},\"module\":{},\"verdict\":{},\"declarations\":{},",
                "\"totalDeclarations\":{},\"assumes\":{},\"assumedDeclarations\":{},",
                "\"assumedDeclarationNames\":{},\"k1Steps\":{},\"elapsedMs\":{},\"attempt\":{},",
                "\"detail\":{},\"detailTruncated\":{},\"blockedBy\":{},\"blockedReason\":{},",
                "\"memory\":{},\"checkerPolicy\":{}}}"
            ),
            row.phase,
            json_string(&module),
            json_string(verdict),
            decls,
            total_decls,
            json_name_array(&row.assumes),
            row.assumed_declarations,
            json_name_array(&assumed_names),
            row.k1_steps,
            elapsed_ms,
            attempt,
            json_string(detail.text()),
            detail.truncated(),
            if blocked_by.is_empty() {
                "null".to_owned()
            } else {
                json_string(&blocked_by)
            },
            if blocked_reason.is_empty() {
                "null".to_owned()
            } else {
                json_string(&blocked_reason)
            },
            memory_json,
            checker_policy_summary_json(&row.policy_summary),
        ));
        ranked_rows.push((
            module.clone(),
            verdict,
            attempt,
            elapsed_ms,
            row.memory,
            memory_json,
        ));

        let assumes_str = if row.assumes.is_empty() {
            "[]".to_owned()
        } else {
            let names: Vec<String> = row
                .assumes
                .iter()
                .map(fln::Name::to_display_string)
                .collect();
            format!("[{}]", names.join(", "))
        };
        lines.push(match verdict {
            "accepted" => format!(
                "  [p{}] accepted                   {module}: {decls} decls, {} k1_steps, {elapsed_ms} ms",
                row.phase, row.k1_steps
            ),
            "accepted-under-assumptions" => format!(
                "  [p{}] accepted-under-assumptions {module}: {decls} decls, assumes={assumes_str} ({} assumed decls), {} k1_steps, {elapsed_ms} ms",
                row.phase, row.assumed_declarations, row.k1_steps
            ),
            "inconclusive" if total_decls > 0 => {
                let names: Vec<String> = assumed_names
                    .iter()
                    .map(fln::Name::to_display_string)
                    .collect();
                format!(
                    "  [p{}] inconclusive               {module}: {decls} of {total_decls} declarations accepted, {} assumed [{}], {} k1_steps, {elapsed_ms} ms",
                    row.phase,
                    names.len(),
                    names.join(", "),
                    row.k1_steps
                )
            }
            "blocked" => format!(
                "  [p{}] blocked                    {module}: import {blocked_by} ({blocked_reason})",
                row.phase
            ),
            other => format!(
                "  [p{}] {other:<26} {module}: assumes={assumes_str}, {} k1_steps, {elapsed_ms} ms: {}",
                row.phase,
                row.k1_steps,
                detail.text()
            ),
        });
    }

    let roots_json: Vec<String> = frontier
        .roots
        .iter()
        .map(|root| {
            format!(
                concat!(
                    "{{\"module\":{},\"unlockValue\":{},\"firstBlockerCount\":{},",
                    "\"acceptedDeclarations\":{},\"totalDeclarations\":{},",
                    "\"assumedDeclarations\":{},\"assumedDeclarationNames\":{}}}"
                ),
                json_string(&root.module.to_display_string()),
                root.unlock_value,
                root.first_blocker_count,
                root.accepted_declarations,
                root.total_declarations,
                root.assumed_declarations,
                json_name_array(&root.assumed_declaration_names),
            )
        })
        .collect();
    if !frontier.roots.is_empty() {
        lines.push("inconclusive roots (dominator unlockValue vs firstBlockerCount):".to_owned());
        for root in &frontier.roots {
            let names: Vec<String> = root
                .assumed_declaration_names
                .iter()
                .map(fln::Name::to_display_string)
                .collect();
            lines.push(format!(
                "  root {}: unlockValue={}, firstBlockerCount={}, {}/{} declarations accepted, {} assumed [{}]",
                root.module.to_display_string(),
                root.unlock_value,
                root.first_blocker_count,
                root.accepted_declarations,
                root.total_declarations,
                root.assumed_declarations,
                names.join(", "),
            ));
        }
    }

    let mut ranked: Vec<usize> = (0..ranked_rows.len()).collect();
    ranked.sort_by(|left, right| {
        ranked_rows[*right]
            .4
            .peak_bytes
            .cmp(&ranked_rows[*left].4.peak_bytes)
            .then_with(|| left.cmp(right))
    });
    ranked.truncate(20);
    let top_memory_json: Vec<String> = ranked
        .iter()
        .map(|&index| {
            let (module, verdict, attempt, elapsed_ms, _, memory_json) = &ranked_rows[index];
            format!(
                "{{\"module\":{},\"verdict\":{},\"attempt\":{},\"elapsedMs\":{},\"memory\":{}}}",
                json_string(module),
                json_string(verdict),
                attempt,
                elapsed_ms,
                memory_json,
            )
        })
        .collect();
    if !ranked.is_empty() {
        lines.push("top memory rows (up to 20 by peak bytes):".to_owned());
        for (rank, &index) in ranked.iter().enumerate() {
            let (module, verdict, attempt, elapsed_ms, memory, _) = &ranked_rows[index];
            lines.push(format!(
                "  {:>2}. {} ({}, attempt {}, {} ms): peak={} B estimate={} B (k1Delta={} B, checker={} B, decodedOlean={} B, admittedEntries={} B)",
                rank + 1,
                module,
                verdict,
                attempt,
                elapsed_ms,
                memory.peak_bytes,
                memory.estimated_bytes,
                memory.k1_environment_delta_bytes,
                memory.checker_bytes,
                memory.decoded_olean_bytes,
                memory.admitted_entries_bytes,
            ));
        }
    }

    let summary = format!(
        "provisional modules: {}/{} accepted, {} accepted-under-assumptions, {} failed, {} inconclusive, {} internal-fault, {} blocked (eligibleBlocked={}, ineligibleBlocked={}, authority={})",
        counts.accepted,
        counts.modules,
        counts.accepted_under_assumptions,
        counts.failed,
        counts.inconclusive,
        counts.internal_fault,
        counts.blocked,
        frontier.eligible_blocked.len(),
        frontier.ineligible_blocked.len(),
        authority,
    );
    let output = if json {
        let receipts = written.map_or_else(String::new, |set| {
            format!(",\"receipts\":{}", set.summary_json())
        });
        format!(
            concat!(
                "{{\"schema\":{},\"outcome\":{},\"provisional\":true,\"authority\":{},\"trust\":\"recheck\",",
                "\"policy\":{},\"policySchema\":{},\"attestable\":{},\"g1Eligible\":{},\"checkerPolicy\":{},",
                "\"modules\":{},\"accepted\":{},\"acceptedUnderAssumptions\":{},\"failed\":{},",
                "\"inconclusive\":{},\"internalFault\":{},\"blocked\":{},",
                "\"acceptedDeclarations\":{},\"acceptedUnderAssumptionsDeclarations\":{},",
                "\"eligibleBlocked\":{},\"ineligibleBlocked\":{},\"eligibleModules\":{},\"ineligibleModules\":{},",
                "\"topMemoryRows\":[{}],\"roots\":[{}],\"rows\":[{}]{}}}\n"
            ),
            json_string(CHECK_OLEAN_FRONTIER_SCHEMA),
            json_string(if exit_code == 0 {
                "complete"
            } else {
                "frontier"
            }),
            authority,
            json_string(policy_summary.policy.as_str()),
            json_string(policy_summary.schema),
            policy_summary.attestable && !frontier.has_phase2_rows,
            policy_summary.policy.is_g1_eligible() && !frontier.has_phase2_rows,
            checker_policy_summary_json(policy_summary),
            counts.modules,
            counts.accepted,
            counts.accepted_under_assumptions,
            counts.failed,
            counts.inconclusive,
            counts.internal_fault,
            counts.blocked,
            counts.accepted_declarations,
            counts.accepted_under_assumptions_declarations,
            frontier.eligible_blocked.len(),
            frontier.ineligible_blocked.len(),
            json_name_array(&frontier.eligible_blocked),
            json_name_array(&frontier.ineligible_blocked),
            top_memory_json.join(","),
            roots_json.join(","),
            rows_json.join(","),
            receipts,
        )
    } else {
        format!(
            "fln check-olean --continue --provisional: {summary}\n{}{}\n{}",
            checker_policy_summary_human(policy_summary),
            lines.join("\n"),
            written.map_or_else(String::new, WrittenReceiptSet::human_line),
        )
    };
    if exit_code == 0 {
        MultiplexerOutput::success(output)
    } else {
        MultiplexerOutput {
            stdout: output,
            stderr: String::new(),
            exit_code,
        }
    }
}

#[cfg(test)]
fn check_olean_limits(
    max_bytes: usize,
    max_steps: Option<u64>,
    policy: fln::VerificationPolicy,
) -> fln::OleanCheckLimits {
    check_olean_limits_with_epoch(max_bytes, max_steps, policy, None)
}

fn check_olean_limits_with_epoch(
    max_bytes: usize,
    max_steps: Option<u64>,
    policy: fln::VerificationPolicy,
    olean_epoch: Option<&str>,
) -> fln::OleanCheckLimits {
    let budget = fln::Budget::for_stack_bytes(OLEAN_CHECK_KERNEL_STACK_BYTES);
    let mut limits = fln::OleanCheckLimits::new(max_bytes, budget).with_policy(policy);
    if let Some(steps) = max_steps {
        limits = limits.with_max_steps(steps);
    }
    match olean_epoch {
        Some(tag) => limits
            .with_olean_epoch_tag(tag)
            .expect("validated olean epoch tag"),
        None => limits,
    }
}

fn check_olean_jobs(threads: std::num::NonZeroUsize) -> fln::OleanFrontierJobs {
    fln::OleanFrontierJobs {
        threads,
        worker_stack_bytes: OLEAN_CHECK_KERNEL_STACK_BYTES,
    }
}

fn check_olean_module_bytes(
    modules: Vec<NamedOleanBytes>,
    limits: fln::OleanCheckLimits,
    jobs: fln::OleanFrontierJobs,
    json: bool,
    receipts: Option<ReceiptRequest>,
) -> MultiplexerOutput {
    let policy = limits.admission.policy;
    let total_bytes = modules.iter().fold(0_usize, |total, module| {
        [
            Some(module.bytes.len()),
            module.server_bytes.as_ref().map(Vec::len),
            module.private_bytes.as_ref().map(Vec::len),
        ]
        .into_iter()
        .flatten()
        .fold(total, usize::saturating_add)
    });
    let worker = match std::thread::Builder::new()
        .name("fln-check-olean-set".to_owned())
        .stack_size(OLEAN_CHECK_KERNEL_STACK_BYTES)
        .spawn(move || {
            let inputs: Vec<fln::OleanModuleInput<'_>> = modules
                .iter()
                .map(|module| fln::OleanModuleInput {
                    name: &module.name,
                    artifact: &module.bytes,
                    server_artifact: module.server_bytes.as_deref(),
                    private_artifact: module.private_bytes.as_deref(),
                })
                .collect();
            let engine = fln::Engine::from_environment(fln::Environment::new());
            match engine.check_olean_modules_scheduled(
                &inputs,
                &fln::KVMap::new(),
                limits,
                jobs,
                None,
            ) {
                Ok(fln::Outcome::Complete(checked)) => {
                    let written = match receipts {
                        Some(request) => {
                            match finish_receipt_set(&request, &modules, &checked, limits) {
                                Ok(written) => Some(written),
                                Err(error) => {
                                    let (class, exit_code) = error.disposition();
                                    return check_olean_failure_with_policy(
                                        class,
                                        &error.to_string(),
                                        false,
                                        Some(policy),
                                        json,
                                        exit_code,
                                    );
                                }
                            }
                        }
                        None => None,
                    };
                    render_check_olean_set_success(
                        total_bytes,
                        &checked,
                        policy,
                        json,
                        written.as_ref(),
                    )
                }
                Ok(fln::Outcome::Inconclusive(reason)) => check_olean_failure_with_policy(
                    "inconclusive",
                    &format!("{reason:?}"),
                    false,
                    Some(policy),
                    json,
                    3,
                ),
                Ok(fln::Outcome::InternalFault(fault)) => check_olean_failure_with_policy(
                    "internal-fault",
                    &format!("{fault:?}"),
                    false,
                    Some(policy),
                    json,
                    4,
                ),
                Err(error) => {
                    let (class, authority, exit_code) = check_olean_error_disposition(&error);
                    check_olean_failure_with_policy(
                        class,
                        &error.to_string(),
                        authority && policy.is_attestable(),
                        Some(policy),
                        json,
                        exit_code,
                    )
                }
            }
        }) {
        Ok(worker) => worker,
        Err(error) => {
            return check_olean_failure_with_policy(
                "internal-fault",
                &format!("could not start bounded kernel worker: {error}"),
                false,
                Some(policy),
                json,
                4,
            );
        }
    };
    match worker.join() {
        Ok(output) => output,
        Err(_) => check_olean_failure_with_policy(
            "internal-fault",
            "bounded kernel worker panicked",
            false,
            Some(policy),
            json,
            4,
        ),
    }
}

#[allow(clippy::too_many_arguments)]
fn check_olean(
    roots: &[PathBuf],
    max_bytes: usize,
    max_steps: Option<u64>,
    policy: fln::VerificationPolicy,
    olean_epoch: Option<String>,
    json: bool,
    receipts: Option<ReceiptRequest>,
    continue_on_failure: bool,
    provisional: Option<std::num::NonZeroUsize>,
    progress: bool,
    jobs: std::num::NonZeroUsize,
) -> MultiplexerOutput {
    let Some((path, extra_roots)) = roots.split_first() else {
        return check_olean_failure_with_policy(
            "input",
            "no input path",
            false,
            Some(policy),
            json,
            1,
        );
    };
    let metadata = match std::fs::symlink_metadata(path) {
        Ok(metadata) => metadata,
        Err(error) => {
            return check_olean_failure_with_policy(
                "input",
                &format!("cannot inspect {}: {error}", path.display()),
                false,
                Some(policy),
                json,
                1,
            );
        }
    };
    if metadata.file_type().is_symlink() {
        return check_olean_failure_with_policy(
            "input",
            &format!("refusing symlink {} as a check root", path.display()),
            false,
            Some(policy),
            json,
            1,
        );
    }
    if !metadata.is_dir() && (!extra_roots.is_empty() || jobs.get() > 1) {
        return check_olean_failure_with_policy(
            "input",
            "multiple roots or parallel jobs require directory inputs",
            false,
            Some(policy),
            json,
            1,
        );
    }
    if let Some(request) = &receipts
        && !metadata.is_dir()
    {
        let (key, path) = match request {
            ReceiptRequest::Write(path) => ("--receipts", path),
            ReceiptRequest::Verify(path) => ("--verify-receipts", path),
        };
        return check_olean_failure_with_policy(
            "input",
            &format!(
                "{key} {} requires a closed module-set root (a directory); a single import-free artifact writes no receipt set",
                path.display()
            ),
            false,
            Some(policy),
            json,
            1,
        );
    }
    if metadata.is_dir() {
        let modules = match collect_olean_directory(path, max_bytes) {
            Ok(modules) => modules,
            Err(error) => {
                let class = error.class();
                return check_olean_failure_with_policy(
                    class,
                    &error.to_string(),
                    false,
                    Some(policy),
                    json,
                    if class == "resource" { 3 } else { 1 },
                );
            }
        };
        let modules = match add_module_set_roots(modules, extra_roots, max_bytes) {
            Ok(modules) => modules,
            Err((class, detail)) => {
                return check_olean_failure_with_policy(
                    class,
                    &detail,
                    false,
                    Some(policy),
                    json,
                    if class == "resource" { 3 } else { 1 },
                );
            }
        };
        if continue_on_failure {
            return check_olean_module_frontier(
                modules,
                receipts,
                max_bytes,
                max_steps,
                policy,
                olean_epoch,
                json,
                provisional,
                progress,
                jobs,
            );
        }
        return check_olean_module_bytes(
            modules,
            check_olean_limits_with_epoch(max_bytes, max_steps, policy, olean_epoch.as_deref()),
            check_olean_jobs(jobs),
            json,
            receipts,
        );
    }
    if continue_on_failure {
        return check_olean_failure_with_policy(
            "input",
            &format!(
                "--continue requires a closed module-set root (a directory); {} is a single artifact",
                path.display()
            ),
            false,
            Some(policy),
            json,
            1,
        );
    }
    if !metadata.is_file() {
        return check_olean_failure_with_policy(
            "input",
            &format!(
                "{} is neither a regular file nor a directory",
                path.display()
            ),
            false,
            Some(policy),
            json,
            1,
        );
    }
    let bytes = match read_bounded(path, max_bytes, ".olean artifact") {
        Ok(bytes) => bytes,
        Err(error) => {
            let class = error.class();
            return check_olean_failure_with_policy(
                class,
                &error.to_string(),
                false,
                Some(policy),
                json,
                if class == "resource" { 3 } else { 1 },
            );
        }
    };
    let mut total_bytes = bytes.len();
    let mut read_companion = |companion: &Path| {
        read_optional_olean_companion_cumulative(companion, &mut total_bytes, max_bytes)
    };
    let server_path = path.with_extension("olean.server");
    let server_bytes = match read_companion(&server_path) {
        Ok(bytes) => bytes,
        Err(error) => {
            let class = error.class();
            return check_olean_failure_with_policy(
                class,
                &error.to_string(),
                false,
                Some(policy),
                json,
                if class == "resource" { 3 } else { 1 },
            );
        }
    };
    let private_path = path.with_extension("olean.private");
    let private_bytes = match read_companion(&private_path) {
        Ok(bytes) => bytes,
        Err(error) => {
            let class = error.class();
            return check_olean_failure_with_policy(
                class,
                &error.to_string(),
                false,
                Some(policy),
                json,
                if class == "resource" { 3 } else { 1 },
            );
        }
    };
    check_olean_part_bytes(
        bytes,
        server_bytes,
        private_bytes,
        check_olean_limits_with_epoch(max_bytes, max_steps, policy, olean_epoch.as_deref()),
        json,
    )
}

// ---- trust surfaces: identity, audit --tcb, why-trusts, run receipts -----

const RECEIPT_SET_SCHEMA: &str = "fln.check-olean.run-receipt/3";
const AUDIT_TCB_SCHEMA: &str = "fln.audit-tcb/1";
const AUDIT_RECEIPT_SCHEMA: &str = "fln.audit-receipt/1";
const AUDIT_TRANSPARENCY_LOG_SCHEMA: &str = "fln.audit-transparency-log/1";
const AUDIT_TRANSPARENCY_BUNDLE_SCHEMA: &str = "fln.audit-transparency-bundle/1";
const WHY_TRUSTS_SCHEMA: &str = "fln.why-trusts/1";
const IDENTITY_SCHEMA: &str = "fln.identity/1";
const DOCTOR_SCHEMA: &str = "fln.doctor/2";
const CAPABILITY_NOTICE_SCHEMA: &str = "fln.capability-notice/2";
/// Documented exit code for a verb whose capability is planned but not built.
const CAPABILITY_NOT_IMPLEMENTED_EXIT: u8 = 5;
const WHY_TRUSTS_MAX_UNRESOLVED_SAMPLE: usize = 16;

/// Baked, compile-time build facts for `fln identity`. Every value is derived
/// by `build.rs` from SUITE.lock or this crate's own provenance comment; a
/// missing source bakes as `unavailable` rather than being probed at runtime.
fn render_identity(json: bool) -> MultiplexerOutput {
    let reference_tag = env!("FLN_IDENTITY_REFERENCE_TAG");
    let reference_commit = env!("FLN_IDENTITY_REFERENCE_COMMIT");
    let corpus_tag = env!("FLN_IDENTITY_CORPUS_TAG");
    let corpus_commit = env!("FLN_IDENTITY_CORPUS_COMMIT");
    let rust_channel = env!("FLN_IDENTITY_RUST_CHANNEL");
    let product_root = env!("FLN_IDENTITY_PRODUCT_ROOT");
    if json {
        MultiplexerOutput::success(format!(
            concat!(
                "{{\"schema\":{},\"version\":{},\"productRoot\":{},",
                "\"modes\":[\"faithful\",\"sound\",\"frontier\"],",
                "\"reference\":{{\"tag\":{},\"commit\":{}}},",
                "\"corpus\":{{\"tag\":{},\"commit\":{}}},",
                "\"rustChannel\":{}}}\n"
            ),
            json_string(IDENTITY_SCHEMA),
            json_string(env!("CARGO_PKG_VERSION")),
            json_string(product_root),
            json_string(reference_tag),
            json_string(reference_commit),
            json_string(corpus_tag),
            json_string(corpus_commit),
            json_string(rust_channel),
        ))
    } else {
        MultiplexerOutput::success(format!(
            concat!(
                "fln identity\n",
                "schema: {}\n",
                "version: {}\n",
                "product root: {}\n",
                "modes: faithful, sound, frontier\n",
                "reference pin: {} ({})\n",
                "corpus pin: {} ({})\n",
                "rust channel: {}\n"
            ),
            IDENTITY_SCHEMA,
            env!("CARGO_PKG_VERSION"),
            product_root,
            reference_tag,
            reference_commit,
            corpus_tag,
            corpus_commit,
            rust_channel,
        ))
    }
}

/// One probed fact reported by `fln doctor`. Only `required` checks decide the
/// exit code; informational checks describe the environment without failing it.
struct DoctorCheck {
    name: &'static str,
    required: bool,
    status: &'static str,
    detail: String,
}

/// Parse representative invocations with the installed command dispatcher.
/// A help response or capability notice does not establish availability.
/// No command runs here. Only the separate health checks affect the exit code.
fn doctor_commands() -> Vec<(&'static str, &'static str)> {
    [
        "serve-mcp",
        "docs --format both FILE.lean",
        "goals --tui FILE.lean",
        "search --text QUERY FILE.lean",
        "search --pattern QUERY FILE.lean",
        "cache stats",
        "replay PATH",
        "diff --source LEFT.lean RIGHT.lean",
        "serve-lsp",
    ]
    .into_iter()
    .filter_map(|args| {
        let command = parse_command(args.split_ascii_whitespace().map(OsString::from)).ok()?;
        let detail = match command {
            MultiplexerCommand::ServeMcp(_) => "Envoy MCP over stdin and stdout pipes",
            MultiplexerCommand::Docs(_) => "Folio HTML and PDF from checked source",
            MultiplexerCommand::Goals {
                output_mode: source_check::GoalsOutputMode::Tui { .. },
                ..
            } => "terminal InfoView for a source position",
            MultiplexerCommand::Search(_) => "Bloodhound lexical and type-pattern search",
            MultiplexerCommand::Cache(_) => "local content-addressed cache statistics",
            MultiplexerCommand::Replay(_) => "Palimpsest replay bundles and trace streams",
            MultiplexerCommand::SemanticDiff(_) => "semantic diff of checked sources",
            MultiplexerCommand::ServeLsp => "language server over stdio",
            _ => return None,
        };
        Some((args, detail))
    })
    .collect()
}

/// Missing portions of the registered commands and their owning beads.
const DOCTOR_NOT_IMPLEMENTED: &[(&str, &str)] = &[
    ("complete Native Mirror API coverage", "franken_lean-epx"),
    (
        "Lantern multi-client daemon with cross-process shared import heap",
        "franken_lean-v2p",
    ),
    (
        "Ledger declaration-level build invalidation",
        "franken_lean-xy6",
    ),
    (
        "atp CAS cache federation and cross-epoch reuse",
        "franken_lean-kna",
    ),
    (
        "Palimpsest re-elaboration from a source position",
        "franken_lean-0tn",
    ),
    (
        "serve-mcp --listen and MCP file writes",
        "franken_lean-87av",
    ),
    ("Bloodhound semantic premise ranking", "franken_lean-xqb"),
    (
        "Lake-integrated Folio documentation facet",
        "franken_lean-8de",
    ),
    ("live daemon-backed terminal InfoView", "fln-in1"),
    ("Iron native codegen and JIT backend", "fln-o0j"),
    ("doctor --sql build database", "franken_lean-05g"),
];

/// The K2 row of `fln doctor`'s not-implemented list, derived from the engines the
/// kernel crate says it implements rather than written down beside them.
const DOCTOR_K2: (&str, &str) = ("kernel engine K2 (NbE accelerator)", "franken_lean-g3k");

fn doctor_not_implemented() -> Vec<(&'static str, &'static str)> {
    let single_engine = fln::EngineId::IMPLEMENTED
        .iter()
        .all(|engine| engine.is(fln::EngineId::K1));
    let mut planned = Vec::with_capacity(DOCTOR_NOT_IMPLEMENTED.len() + 1);
    if single_engine {
        planned.push(DOCTOR_K2);
    }
    planned.extend_from_slice(DOCTOR_NOT_IMPLEMENTED);
    planned
}

fn render_doctor(json: bool, probe: &[u8]) -> MultiplexerOutput {
    let reference_tag = env!("FLN_IDENTITY_REFERENCE_TAG");
    let reference_commit = env!("FLN_IDENTITY_REFERENCE_COMMIT");
    let corpus_commit = env!("FLN_IDENTITY_CORPUS_COMMIT");
    let rust_channel = env!("FLN_IDENTITY_RUST_CHANNEL");

    let mut checks = vec![doctor_pipeline_smoke(probe)];
    let checkout_root = std::env::current_dir()
        .ok()
        .and_then(|dir| doctor_checkout_root(&dir));
    match checkout_root.as_deref() {
        Some(root) => {
            checks.push(doctor_pin_agreement(
                root,
                reference_commit,
                corpus_commit,
                rust_channel,
            ));
            checks.push(doctor_census_shards(root));
        }
        None => checks.push(DoctorCheck {
            name: "checkout_pins",
            required: false,
            status: "not_applicable",
            detail: "not run inside a franken_lean checkout (no SUITE.lock in any ancestor)"
                .to_owned(),
        }),
    }
    checks.push(doctor_reference_toolchain(reference_tag));
    checks.push(doctor_mathlib_corpus(
        checkout_root.as_deref(),
        corpus_commit,
        reference_tag,
    ));
    checks.push(doctor_path_tool("cc", "optional D2 tool for --backend c"));
    checks.push(doctor_path_tool(
        "git",
        "optional D2 tool for Lake dependency fetching",
    ));

    let failed = checks
        .iter()
        .any(|check| check.required && check.status != "ok");
    let status = if failed { "failed" } else { "ok" };
    let exit_code = u8::from(failed);
    let commands = doctor_commands();

    let stdout = if json {
        let rows: Vec<String> = checks
            .iter()
            .map(|check| {
                format!(
                    "{{\"name\":{},\"required\":{},\"status\":{},\"detail\":{}}}",
                    json_string(check.name),
                    check.required,
                    json_string(check.status),
                    json_string(&check.detail),
                )
            })
            .collect();
        let registered: Vec<String> = commands
            .iter()
            .map(|(args, detail)| {
                format!(
                    "{{\"invocation\":{},\"detail\":{}}}",
                    json_string(&format!("fln {args}")),
                    json_string(detail)
                )
            })
            .collect();
        let planned: Vec<String> = doctor_not_implemented()
            .iter()
            .map(|(subsystem, bead)| {
                format!(
                    "{{\"subsystem\":{},\"bead\":{}}}",
                    json_string(subsystem),
                    json_string(bead)
                )
            })
            .collect();
        format!(
            "{{\"schema\":{},\"status\":{},\"version\":{},\"reference\":{{\"tag\":{},\"commit\":{}}},\"checks\":[{}],\"registered_commands\":[{}],\"not_implemented\":[{}]}}\n",
            json_string(DOCTOR_SCHEMA),
            json_string(status),
            json_string(env!("CARGO_PKG_VERSION")),
            json_string(reference_tag),
            json_string(reference_commit),
            rows.join(","),
            registered.join(","),
            planned.join(","),
        )
    } else {
        let mut text = format!(
            "fln doctor: environment probe (package {}, reference {reference_tag})\n",
            env!("CARGO_PKG_VERSION")
        );
        for check in &checks {
            let kind = if check.required { "required" } else { "info" };
            text.push_str(&format!(
                "[{}] {} ({kind}): {}\n",
                check.status, check.name, check.detail
            ));
        }
        text.push_str("registered commands (examples only)\n");
        for (args, detail) in commands {
            text.push_str(&format!("  fln {args}  —  {detail}\n"));
        }
        text.push_str("not implemented yet:\n");
        for (subsystem, bead) in doctor_not_implemented() {
            text.push_str(&format!("  - {subsystem} (bead {bead})\n"));
        }
        text.push_str(if failed {
            "doctor: a required check failed.\n"
        } else {
            "doctor: all required checks passed.\n"
        });
        text
    };
    MultiplexerOutput {
        stdout,
        stderr: String::new(),
        exit_code,
    }
}

/// Runs one definition through the real source pipeline: parser, elaborator,
/// K1, the independent checker, compiler, canonical FLBC, and Golem.
fn doctor_pipeline_smoke(probe: &[u8]) -> DoctorCheck {
    let name = "source_pipeline_smoke";
    let budget = fln::Budget::for_stack_bytes(SOURCE_RUN_KERNEL_STACK_BYTES);
    let failed = |detail: String| DoctorCheck {
        name,
        required: true,
        status: "failed",
        detail,
    };
    let engine = match fln::Engine::with_source_seed(fln::EngineAdmissionLimits::new(budget)) {
        Ok(fln::Outcome::Complete(engine)) => engine,
        Ok(other) => return failed(format!("source seed did not complete: {other:?}")),
        Err(error) => return failed(format!("source seed refused: {error}")),
    };
    let completed = match engine.execute_source_definitions(
        &[probe],
        &fln::KVMap::new(),
        fln::EngineExecutionLimits::new(budget),
    ) {
        Ok(fln::Outcome::Complete(completed)) => completed,
        Ok(other) => return failed(format!("probe execution did not complete: {other:?}")),
        Err(error) => return failed(format!("probe execution refused: {error}")),
    };
    let returned = completed
        .executions
        .last()
        .map(|execution| fln::closed_vm_value(&execution.exit));
    let admitted = completed
        .engine
        .environment()
        .find(&fln::Name::from_components(["doctorProbe"]))
        .is_some();
    match returned {
        Some(Ok(Some(fln::ClosedVmValue::Scalar(42)))) if admitted => DoctorCheck {
            name,
            required: true,
            status: "ok",
            detail: "def doctorProbe : Nat := 6 * 7 admitted by K1 and the independent checker and returned 42 on Golem".to_owned(),
        },
        other => failed(format!(
            "probe returned {other:?} (admitted: {admitted}); expected Nat 42"
        )),
    }
}

fn doctor_checkout_root(start: &Path) -> Option<PathBuf> {
    start
        .ancestors()
        .take(64)
        .find(|dir| dir.join("SUITE.lock").is_file() && dir.join("Cargo.toml").is_file())
        .map(Path::to_path_buf)
}

/// A binary built for one pin but run inside a checkout pinned elsewhere answers
/// for the wrong epoch; that is a required failure.
fn doctor_pin_agreement(
    root: &Path,
    reference_commit: &str,
    corpus_commit: &str,
    rust_channel: &str,
) -> DoctorCheck {
    let name = "checkout_pins";
    let lock = match std::fs::read_to_string(root.join("SUITE.lock")) {
        Ok(text) => text,
        Err(error) => {
            return DoctorCheck {
                name,
                required: true,
                status: "failed",
                detail: format!("cannot read {}: {error}", root.join("SUITE.lock").display()),
            };
        }
    };
    let field = |row: &str, key: &str| -> Option<String> {
        lock.lines()
            .map(str::trim)
            .find(|line| line.starts_with(row))
            .and_then(|line| {
                line.split_whitespace()
                    .find_map(|word| word.strip_prefix(key))
                    .map(str::to_owned)
            })
    };
    let lock_reference = field("reference ", "commit=");
    let lock_corpus = field("corpus ", "commit=");
    let lock_rust = lock
        .lines()
        .map(str::trim)
        .find_map(|line| line.strip_prefix("rust-nightly "))
        .map(|rest| rest.trim().to_owned());
    let toolchain_channel = std::fs::read_to_string(root.join("rust-toolchain.toml"))
        .ok()
        .and_then(|text| {
            text.lines()
                .map(str::trim)
                .find_map(|line| line.strip_prefix("channel"))
                .map(|rest| {
                    rest.trim_start_matches([' ', '='])
                        .trim()
                        .trim_matches('"')
                        .to_owned()
                })
        });
    let mut mismatches = Vec::new();
    if lock_reference.as_deref() != Some(reference_commit) {
        mismatches.push(format!(
            "reference commit: binary {reference_commit}, SUITE.lock {lock_reference:?}"
        ));
    }
    if lock_corpus.as_deref() != Some(corpus_commit) {
        mismatches.push(format!(
            "corpus commit: binary {corpus_commit}, SUITE.lock {lock_corpus:?}"
        ));
    }
    if lock_rust.as_deref() != Some(rust_channel) {
        mismatches.push(format!(
            "rust channel: binary {rust_channel}, SUITE.lock {lock_rust:?}"
        ));
    }
    if toolchain_channel.is_some() && toolchain_channel != lock_rust {
        mismatches.push(format!(
            "rust-toolchain.toml channel {toolchain_channel:?} differs from SUITE.lock {lock_rust:?}"
        ));
    }
    if mismatches.is_empty() {
        DoctorCheck {
            name,
            required: true,
            status: "ok",
            detail: format!("binary pins match {}", root.join("SUITE.lock").display()),
        }
    } else {
        DoctorCheck {
            name,
            required: true,
            status: "mismatch",
            detail: mismatches.join("; "),
        }
    }
}

fn doctor_census_shards(root: &Path) -> DoctorCheck {
    let shards = [
        "contracts/builtin_partition.tsv",
        "contracts/builtin_environment.tsv",
        "contracts/extern_census.tsv",
    ];
    let missing: Vec<&str> = shards
        .iter()
        .copied()
        .filter(|shard| !root.join(shard).is_file())
        .collect();
    DoctorCheck {
        name: "census_shards",
        required: false,
        status: if missing.is_empty() { "ok" } else { "missing" },
        detail: if missing.is_empty() {
            "builtin and extern census shards present".to_owned()
        } else {
            format!(
                "absent (untracked shards are regenerated by the census extractor): {}",
                missing.join(", ")
            )
        },
    }
}

/// The Reference is Tribunal oracle apparatus, never a product dependency, so
/// its absence is reported but never fails the product.
fn doctor_reference_toolchain(tag: &str) -> DoctorCheck {
    let elan_home = std::env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|home| PathBuf::from(home).join(".elan")));
    let Some(elan_home) = elan_home else {
        return DoctorCheck {
            name: "reference_oracle_toolchain",
            required: false,
            status: "missing",
            detail: "neither ELAN_HOME nor HOME is set".to_owned(),
        };
    };
    let root = elan_home
        .join("toolchains")
        .join(format!("leanprover--lean4---{tag}"));
    let lean = root.join("bin").join("lean");
    let prelude = root
        .join("lib")
        .join("lean")
        .join("Init")
        .join("Prelude.olean");
    let present = lean.is_file() && prelude.is_file();
    DoctorCheck {
        name: "reference_oracle_toolchain",
        required: false,
        status: if present { "ok" } else { "missing" },
        detail: if present {
            format!(
                "{} (Tribunal oracle only; never executed by the product)",
                root.display()
            )
        } else {
            format!(
                "{} not found; pin-dependent Tribunal rigs will skip",
                root.display()
            )
        },
    }
}

fn doctor_receipt_corpus_hint(checkout_root: &Path, reference_tag: &str) -> Option<PathBuf> {
    let receipt_path = checkout_root
        .join("crates/fln-conformance/evidence/mathlib_corpus")
        .join(format!("{reference_tag}.json"));
    let text = std::fs::read_to_string(receipt_path).ok()?;
    let after = text.split("\"root\"").nth(1)?.trim_start();
    let after = after.strip_prefix(':')?.trim_start().strip_prefix('"')?;
    let raw = after.split('"').next()?;
    if raw.is_empty() || raw.contains('\\') {
        return None;
    }
    let path = PathBuf::from(raw);
    let meta = std::fs::symlink_metadata(&path).ok()?;
    (!meta.file_type().is_symlink()
        && meta.is_dir()
        && path.join(".fln-corpus-receipt.json").is_file())
    .then_some(path)
}

/// The Mathlib Corpus is Tribunal measurement/differential apparatus (bead
/// `franken_lean-z8j.1.15`), never a product runtime dependency: absence is
/// reported as `missing`, while a present-but-tampered or mismatched root is
/// surfaced as `misprovisioned`.
fn doctor_mathlib_corpus(
    checkout_root: Option<&Path>,
    corpus_commit: &str,
    reference_tag: &str,
) -> DoctorCheck {
    let name = "mathlib_corpus";
    let explicit_override = std::env::var_os("FLN_MATHLIB_CORPUS").map(PathBuf::from);
    let has_override = explicit_override.is_some();
    let root = explicit_override.unwrap_or_else(|| PathBuf::from("/data/tmp/mathlib4-corpus"));
    let misprovisioned = |reason: String| DoctorCheck {
        name,
        required: false,
        status: "misprovisioned",
        detail: format!("{}: {reason}", root.display()),
    };
    let meta = match std::fs::symlink_metadata(&root) {
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
            let hint = (!has_override)
                .then(|| {
                    checkout_root
                        .and_then(|checkout| doctor_receipt_corpus_hint(checkout, reference_tag))
                })
                .flatten()
                .filter(|candidate| candidate != &root)
                .map(|candidate| {
                    format!(
                        "; checkout receipt records {} (set FLN_MATHLIB_CORPUS={})",
                        candidate.display(),
                        candidate.display()
                    )
                })
                .unwrap_or_default();
            return DoctorCheck {
                name,
                required: false,
                status: "missing",
                detail: format!(
                    "{} not found (override with FLN_MATHLIB_CORPUS){hint}; corpus-dependent Tribunal rigs will skip",
                    root.display()
                ),
            };
        }
        Err(error) => return misprovisioned(format!("cannot inspect corpus root: {error}")),
        Ok(meta) => meta,
    };
    if meta.file_type().is_symlink() || !meta.is_dir() {
        return misprovisioned("must be a real directory, not a symlink or file".to_owned());
    }
    let expected_toolchain = format!("leanprover/lean4:{reference_tag}");
    match std::fs::read_to_string(root.join("lean-toolchain")) {
        Ok(contents) if contents.trim() == expected_toolchain => {}
        Ok(contents) => {
            return misprovisioned(format!(
                "lean-toolchain `{}` != `{expected_toolchain}`",
                contents.trim()
            ));
        }
        Err(error) => return misprovisioned(format!("cannot read lean-toolchain: {error}")),
    }
    let library = root.join(".lake/build/lib/lean/Mathlib");
    match std::fs::symlink_metadata(&library) {
        Ok(lib_meta) if !lib_meta.file_type().is_symlink() && lib_meta.is_dir() => {}
        Ok(_) => {
            return misprovisioned(
                "built .lake/build/lib/lean/Mathlib must be a real directory".to_owned(),
            );
        }
        Err(error) => {
            return misprovisioned(format!(
                "missing built .lake/build/lib/lean/Mathlib: {error}"
            ));
        }
    }
    let receipt_path = root.join(".fln-corpus-receipt.json");
    match std::fs::symlink_metadata(&receipt_path) {
        Ok(r_meta) if !r_meta.file_type().is_symlink() && r_meta.is_file() => {}
        Ok(_) => {
            return misprovisioned(
                ".fln-corpus-receipt.json must be a regular file, not a symlink".to_owned(),
            );
        }
        Err(error) => {
            return misprovisioned(format!("missing .fln-corpus-receipt.json: {error}"));
        }
    }
    let receipt = match std::fs::read_to_string(&receipt_path) {
        Ok(text) => text,
        Err(error) => {
            return misprovisioned(format!("cannot read .fln-corpus-receipt.json: {error}"));
        }
    };
    for required_fragment in [
        "\"schema\":\"fln-mathlib-corpus/1\"".to_owned(),
        format!("\"corpus_commit\":\"{corpus_commit}\""),
        format!("\"reference_tag\":\"{reference_tag}\""),
    ] {
        if !receipt.contains(&required_fragment) {
            return misprovisioned(format!("receipt does not match `{required_fragment}`"));
        }
    }
    let protected = root.join(".sbh-protect").is_file()
        || root
            .parent()
            .is_some_and(|parent| parent.join(".sbh-protect").is_file());
    if !protected {
        return misprovisioned("missing .sbh-protect scratch-reclamation marker".to_owned());
    }
    DoctorCheck {
        name,
        required: false,
        status: "ok",
        detail: format!(
            "{} (commit {corpus_commit}, reference {reference_tag}; Tribunal corpus only, never a product dependency)",
            root.display()
        ),
    }
}

fn doctor_path_tool(tool: &'static str, role: &str) -> DoctorCheck {
    let found = std::env::var_os("PATH").and_then(|path| {
        std::env::split_paths(&path)
            .map(|dir| dir.join(tool))
            .find(|candidate| candidate.is_file())
    });
    DoctorCheck {
        name: tool,
        required: false,
        status: if found.is_some() { "ok" } else { "missing" },
        detail: match found {
            Some(path) => format!("{} ({role})", path.display()),
            None => format!("not on PATH ({role})"),
        },
    }
}

fn render_capability_notice(command: &str, json: bool) -> MultiplexerOutput {
    if command == "doctor" {
        return render_doctor(json, b"def doctorProbe : Nat := 6 * 7");
    }
    // Plain `doctor` returns above; only `doctor --sql` and `build` without `explain` reach this
    // notice. Every other verb has its own parser and implementation.
    let (gate, description) = match command {
        "doctor --sql" => (
            "G5",
            "SQL surface over the build database (plan §15.5; bead franken_lean-05g)",
        ),
        "build" => (
            "G2",
            "Ledger build fabric and dependency planner (plan §13)",
        ),
        _ => ("G0", "Planned FrankenLean capability"),
    };
    if json {
        MultiplexerOutput::failure(
            format!(
                "{{\"schema\":{},\"command\":{},\"status\":\"not_implemented\",\"gate\":{},\"description\":{},\"exit_code\":{}}}\n",
                json_string(CAPABILITY_NOTICE_SCHEMA),
                json_string(command),
                json_string(gate),
                json_string(description),
                CAPABILITY_NOT_IMPLEMENTED_EXIT,
            ),
            CAPABILITY_NOT_IMPLEMENTED_EXIT,
        )
    } else {
        MultiplexerOutput::failure(
            format!(
                "fln {command}: not implemented; planned under {gate} ({description})\nSee COMPREHENSIVE_PLAN_FOR_THE_DESIGN_OF_FRANKEN_LEAN.md\n"
            ),
            CAPABILITY_NOT_IMPLEMENTED_EXIT,
        )
    }
}

#[derive(Debug)]
enum TrustSurfaceError {
    Read(BoundedReadFailure),
    Decode(fln::OleanCheckError),
    MissingImports {
        module: String,
        missing: Vec<String>,
    },
    DuplicateModule(String),
    DuplicateConstant {
        name: String,
        first_module: String,
        second_module: String,
    },
    EmptySet,
    ConstantNotFound(String),
}

impl TrustSurfaceError {
    fn class(&self) -> &'static str {
        match self {
            Self::Read(error) => error.class(),
            // Trust queries cannot decode the dependency graph without the
            // complete module. Keep their wire class for missing parts even
            // though check-olean reports this as an input error.
            Self::Decode(fln::OleanCheckError::MissingCompanionParts { .. })
            | Self::MissingImports { .. } => "decode",
            Self::Decode(error) => check_olean_error_disposition(error).0,
            Self::DuplicateModule(_)
            | Self::DuplicateConstant { .. }
            | Self::EmptySet
            | Self::ConstantNotFound(_) => "input",
        }
    }
    fn exit_code(&self) -> u8 {
        match self.class() {
            "resource" | "inconclusive" => 3,
            "internal-fault" => 4,
            _ => 1,
        }
    }
}

impl fmt::Display for TrustSurfaceError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Read(error) => error.fmt(formatter),
            Self::Decode(error) => error.fmt(formatter),
            Self::MissingImports { module, missing } => {
                let list = missing.join(", ");
                write!(
                    formatter,
                    "module {module}: imports outside the supplied set: {list}"
                )
            }
            Self::DuplicateModule(module) => {
                write!(formatter, "module {module} appears more than once")
            }
            Self::DuplicateConstant {
                name,
                first_module,
                second_module,
            } => write!(
                formatter,
                "constant {name} is declared more than once (modules {first_module} and {second_module})"
            ),
            Self::ConstantNotFound(name) => {
                write!(
                    formatter,
                    "constant {name} is not present in the supplied set"
                )
            }
            Self::EmptySet => formatter.write_str("the supplied set contains no .olean artifact"),
        }
    }
}

fn checker_ground_name(ground: fln::CheckerAdmissionGround) -> &'static str {
    match ground {
        fln::CheckerAdmissionGround::AxiomPreamble => "axiom-preamble",
        fln::CheckerAdmissionGround::BodyCheckedAgainstDeclaredType => {
            "body-checked-against-declared-type"
        }
        fln::CheckerAdmissionGround::QuotientPrimitiveChecked => "quotient-primitive-checked",
        fln::CheckerAdmissionGround::InductiveNonrecursiveChecked => {
            "inductive-nonrecursive-checked"
        }
        fln::CheckerAdmissionGround::UnsafeQuarantine => "unsafe-quarantine",
        fln::CheckerAdmissionGround::PartialQuarantine => "partial-quarantine",
    }
}

/// Decode a supplied `.olean` set (no kernel admission) and require that its
/// import graph closes within the set, so trust queries answer over exactly
/// the bytes the caller supplied.
struct DecodedTrustModule {
    name: fln::Name,
    decoded: fln::DecodedOlean,
}

fn decode_one_trust_module(
    module: &NamedOleanBytes,
    olean_epoch: Option<&str>,
) -> Result<DecodedTrustModule, TrustSurfaceError> {
    let mut limits = fln::OleanCheckLimits::new(
        usize::MAX,
        fln::Budget::for_stack_bytes(SOURCE_RUN_KERNEL_STACK_BYTES),
    );
    if let Some(tag) = olean_epoch {
        limits = limits
            .with_olean_epoch_tag(tag)
            .expect("validated olean epoch tag");
    }
    let decoded = fln::decode_olean_module_input(
        &fln::OleanModuleInput {
            name: &module.name,
            artifact: &module.bytes,
            server_artifact: module.server_bytes.as_deref(),
            private_artifact: module.private_bytes.as_deref(),
        },
        limits,
    )
    .map_err(TrustSurfaceError::Decode)?;
    Ok(DecodedTrustModule {
        name: module.name.clone(),
        decoded,
    })
}

fn decode_trust_surface(
    modules: Vec<NamedOleanBytes>,
    olean_epoch: Option<&str>,
) -> Result<Vec<DecodedTrustModule>, TrustSurfaceError> {
    if modules.is_empty() {
        return Err(TrustSurfaceError::EmptySet);
    }
    let mut decoded_modules: Vec<DecodedTrustModule> = Vec::with_capacity(modules.len());
    let mut seen: BTreeSet<String> = BTreeSet::new();
    for module in &modules {
        let name = module.name.to_display_string();
        if !seen.insert(name.clone()) {
            return Err(TrustSurfaceError::DuplicateModule(name));
        }
        decoded_modules.push(decode_one_trust_module(module, olean_epoch)?);
    }
    for module in &decoded_modules {
        let mut missing: BTreeSet<String> = BTreeSet::new();
        for import in &module.decoded.module.imports {
            let imported = import.module.to_display_string();
            if !seen.contains(&imported) {
                missing.insert(imported);
            }
        }
        if !missing.is_empty() {
            return Err(TrustSurfaceError::MissingImports {
                module: module.name.to_display_string(),
                missing: missing.into_iter().collect(),
            });
        }
    }
    Ok(decoded_modules)
}

/// Deterministic probe order for `fln why-trusts NAME DIR`: try exact dotted
/// prefixes of `target` first, then core `Init` roots, then modules whose
/// dotted components overlap `target`'s namespace, then the rest sorted.
fn why_trusts_probe_order(
    target: &str,
    by_name: &BTreeMap<String, OleanModulePaths>,
) -> Vec<String> {
    let mut order = Vec::with_capacity(by_name.len());
    let mut queued = BTreeSet::new();
    let push_candidate =
        |order: &mut Vec<String>, queued: &mut BTreeSet<String>, candidate: &str| {
            if by_name.contains_key(candidate) && queued.insert(candidate.to_owned()) {
                order.push(candidate.to_owned());
            }
        };

    let parts: Vec<&str> = target.split('.').filter(|part| !part.is_empty()).collect();
    for len in (1..=parts.len()).rev() {
        let candidate = parts[..len].join(".");
        push_candidate(&mut order, &mut queued, &candidate);
    }
    for core in [
        "Init.Prelude",
        "Init.Core",
        "Init.Classical",
        "Init.PropLemmas",
    ] {
        push_candidate(&mut order, &mut queued, core);
    }
    if parts.len() >= 2 {
        let namespace_parts: BTreeSet<&str> = parts[..parts.len() - 1].iter().copied().collect();
        let mut matches: Vec<(std::cmp::Reverse<usize>, usize, &str)> = by_name
            .keys()
            .filter(|name| !queued.contains(*name))
            .filter_map(|name| {
                let hits = name
                    .split('.')
                    .filter(|segment| namespace_parts.contains(segment))
                    .count();
                (hits > 0).then_some((
                    std::cmp::Reverse(hits),
                    name.split('.').count(),
                    name.as_str(),
                ))
            })
            .collect();
        matches.sort();
        for (_, _, name) in matches {
            push_candidate(&mut order, &mut queued, name);
        }
    }
    for name in by_name.keys() {
        push_candidate(&mut order, &mut queued, name);
    }
    order
}

/// Resolve `target` lazily inside an `.olean` directory, then read and decode
/// only its owning module and transitive import closure instead of loading
/// every unrelated `.olean` in the tree.
fn decode_why_trusts_directories<'a>(
    target: &fln::Name,
    roots: impl IntoIterator<Item = &'a Path>,
    artifact: Option<&Path>,
    max_bytes: usize,
    olean_epoch: Option<&str>,
) -> Result<Vec<DecodedTrustModule>, TrustSurfaceError> {
    let module_limit = fln::OleanCheckLimits::new(
        max_bytes,
        fln::Budget::for_stack_bytes(SOURCE_RUN_KERNEL_STACK_BYTES),
    )
    .max_modules;
    decode_why_trusts_directories_with_limit_and_epoch(
        target,
        roots,
        artifact,
        max_bytes,
        module_limit,
        olean_epoch,
    )
}

#[cfg(test)]
fn decode_why_trusts_directory_with_limit(
    target_display: &str,
    root: &Path,
    max_bytes: usize,
    module_limit: usize,
) -> Result<Vec<DecodedTrustModule>, TrustSurfaceError> {
    let target = fln::Name::from_components(target_display.split('.'));
    decode_why_trusts_directories_with_limit_and_epoch(
        &target,
        [root],
        None,
        max_bytes,
        module_limit,
        None,
    )
}

fn decode_why_trusts_directories_with_limit_and_epoch<'a>(
    target: &fln::Name,
    roots: impl IntoIterator<Item = &'a Path>,
    artifact: Option<&Path>,
    max_bytes: usize,
    module_limit: usize,
    olean_epoch: Option<&str>,
) -> Result<Vec<DecodedTrustModule>, TrustSurfaceError> {
    const MAX_PROBE_CACHE: usize = 16;
    let canonical = |path: &Path| {
        path.canonicalize().map_err(|error| {
            TrustSurfaceError::Read(BoundedReadFailure::Input {
                subject: "trust-surface root",
                detail: format!("cannot resolve {}: {error}", path.display()),
            })
        })
    };
    let artifact = artifact.map(canonical).transpose()?;
    let mut indexed_artifact = None;

    let mut by_name = BTreeMap::new();
    for root in roots {
        let metadata = std::fs::symlink_metadata(root).map_err(|error| {
            TrustSurfaceError::Read(BoundedReadFailure::Input {
                subject: "trust-surface root",
                detail: format!("cannot inspect {}: {error}", root.display()),
            })
        })?;
        if !metadata.is_dir() {
            return Err(TrustSurfaceError::Read(BoundedReadFailure::Input {
                subject: "trust-surface root",
                detail: format!(
                    "{} must be a real directory in a module set",
                    root.display()
                ),
            }));
        }
        // Resolve roots once so an explicitly selected artifact inside a root
        // receives its full module name, even with relative command-line paths.
        let root = canonical(root)?;
        for entry in index_olean_directory(&root).map_err(TrustSurfaceError::Read)? {
            let name = entry.name.to_display_string();
            if artifact.as_ref() == Some(&entry.public)
                && let Some(previous) = indexed_artifact.replace(name.clone())
                && previous != name
            {
                return Err(TrustSurfaceError::Read(BoundedReadFailure::Input {
                    subject: "trust-surface root",
                    detail: format!(
                        "{} has conflicting module names {previous} and {name}",
                        entry.public.display()
                    ),
                }));
            }
            if by_name.insert(name.clone(), entry).is_some() {
                return Err(TrustSurfaceError::DuplicateModule(name));
            }
        }
    }

    let mut total_bytes = 0_usize;
    let mut probed = 0_usize;
    let mut probe_cache: BTreeMap<String, DecodedTrustModule> = BTreeMap::new();
    let mut owner: Option<(String, DecodedTrustModule)> = None;
    let target_display = target.to_display_string();
    // An explicit artifact anchors the import closure. Never substitute an
    // unrelated root's module just because it defines the queried constant.
    let candidates = match (artifact.as_deref(), indexed_artifact) {
        (_, Some(indexed)) => vec![indexed],
        (Some(path), None) => {
            probed = probed.saturating_add(1);
            if probed > module_limit {
                return Err(TrustSurfaceError::Read(BoundedReadFailure::TooLarge {
                    subject: ".olean module count",
                    observed: probed,
                    limit: module_limit,
                }));
            }
            let raw = read_trust_artifact(path, &mut total_bytes, max_bytes)
                .map_err(TrustSurfaceError::Read)?;
            let name = raw.name.to_display_string();
            if by_name.contains_key(&name) {
                return Err(TrustSurfaceError::DuplicateModule(name));
            }
            owner = Some((name, decode_one_trust_module(&raw, olean_epoch)?));
            Vec::new()
        }
        (None, None) => why_trusts_probe_order(&target_display, &by_name),
    };
    for candidate in candidates {
        probed = probed.saturating_add(1);
        if probed > module_limit {
            return Err(TrustSurfaceError::Read(BoundedReadFailure::TooLarge {
                subject: ".olean module count",
                observed: probed,
                limit: module_limit,
            }));
        }
        let entry = &by_name[&candidate];
        let raw = read_olean_module_bytes(entry, &mut total_bytes, max_bytes)
            .map_err(TrustSurfaceError::Read)?;
        let decoded = decode_one_trust_module(&raw, olean_epoch)?;
        if artifact.is_some()
            || decoded
                .decoded
                .constants
                .iter()
                .any(|info| info.name() == target)
        {
            owner = Some((candidate, decoded));
            break;
        }
        if probe_cache.len() < MAX_PROBE_CACHE {
            probe_cache.insert(candidate, decoded);
        }
    }
    let Some((owner_name, owner_decoded)) = owner else {
        return Err(TrustSurfaceError::ConstantNotFound(
            target_display.to_owned(),
        ));
    };

    let mut closure = Vec::new();
    let mut closure_seen = BTreeSet::new();
    let mut queue = std::collections::VecDeque::new();
    closure_seen.insert(owner_name);
    queue.push_back(owner_decoded);
    while let Some(current) = queue.pop_front() {
        let mut missing = BTreeSet::new();
        let mut to_load = Vec::new();
        for import in &current.decoded.module.imports {
            let imported = import.module.to_display_string();
            if !by_name.contains_key(&imported) {
                missing.insert(imported);
            } else if closure_seen.insert(imported.clone()) {
                to_load.push(imported);
            }
        }
        if !missing.is_empty() {
            return Err(TrustSurfaceError::MissingImports {
                module: current.name.to_display_string(),
                missing: missing.into_iter().collect(),
            });
        }
        if closure_seen.len() > module_limit {
            return Err(TrustSurfaceError::Read(BoundedReadFailure::TooLarge {
                subject: ".olean module count",
                observed: closure_seen.len(),
                limit: module_limit,
            }));
        }
        closure.push(current);
        for imported in to_load {
            let next = if let Some(cached) = probe_cache.remove(&imported) {
                cached
            } else {
                let entry = &by_name[&imported];
                let raw = read_olean_module_bytes(entry, &mut total_bytes, max_bytes)
                    .map_err(TrustSurfaceError::Read)?;
                decode_one_trust_module(&raw, olean_epoch)?
            };
            queue.push_back(next);
        }
    }
    Ok(closure)
}

/// Load the `.olean` bytes behind a trust-surface root: a directory holding a
/// closed import set, or one artifact whose companions are loaded when present.
fn load_trust_modules(
    path: &Path,
    max_bytes: usize,
) -> Result<Vec<NamedOleanBytes>, BoundedReadFailure> {
    let metadata = std::fs::symlink_metadata(path).map_err(|error| BoundedReadFailure::Input {
        subject: "trust-surface root",
        detail: format!("cannot inspect {}: {error}", path.display()),
    })?;
    if metadata.file_type().is_symlink() {
        return Err(BoundedReadFailure::Input {
            subject: "trust-surface root",
            detail: format!("refusing symlink {}", path.display()),
        });
    }
    if metadata.is_dir() {
        return collect_olean_directory(path, max_bytes);
    }
    if !metadata.is_file() {
        return Err(BoundedReadFailure::Input {
            subject: "trust-surface root",
            detail: format!(
                "{} is neither a regular file nor a directory",
                path.display()
            ),
        });
    }
    let mut total = 0;
    Ok(vec![read_trust_artifact(path, &mut total, max_bytes)?])
}

fn read_trust_artifact(
    path: &Path,
    total: &mut usize,
    max_bytes: usize,
) -> Result<NamedOleanBytes, BoundedReadFailure> {
    let bytes = read_bounded_cumulative(path, total, max_bytes, ".olean artifact")?;
    let server_path = path.with_extension("olean.server");
    let server_bytes = read_optional_olean_companion_cumulative(&server_path, total, max_bytes)?;
    let private_path = path.with_extension("olean.private");
    let private_bytes = read_optional_olean_companion_cumulative(&private_path, total, max_bytes)?;
    let stem = path
        .file_stem()
        .and_then(std::ffi::OsStr::to_str)
        .ok_or_else(|| BoundedReadFailure::Input {
            subject: "trust-surface root",
            detail: format!("module name from {} is not UTF-8", path.display()),
        })?;
    let name = fln::Name::from_components(stem.split('.'));
    Ok(NamedOleanBytes {
        name,
        bytes,
        server_bytes,
        private_bytes,
    })
}

fn run_trust_surface_failure(error: &TrustSurfaceError, json: bool) -> MultiplexerOutput {
    if !json {
        return MultiplexerOutput::failure(format!("fln: {error}\n"), error.exit_code());
    }
    MultiplexerOutput::failure(
        format!(
            "{{\"schema\":{},\"class\":{},\"detail\":{}}}\n",
            json_string("fln.error/1"),
            json_string(error.class()),
            json_string(&error.to_string()),
        ),
        error.exit_code(),
    )
}

struct TrustAxiomRow {
    name: String,
    is_unsafe: bool,
}

fn inventory_module(decoded: &DecodedTrustModule) -> (usize, Vec<TrustAxiomRow>, usize, usize) {
    let mut axioms = Vec::new();
    let mut unsafe_definitions = 0_usize;
    let mut partial_definitions = 0_usize;
    for info in &decoded.decoded.constants {
        match info {
            fln::ConstantInfo::Axiom(axiom) => axioms.push(TrustAxiomRow {
                name: axiom.base.name.to_display_string(),
                is_unsafe: axiom.is_unsafe,
            }),
            fln::ConstantInfo::Defn(definition) => match definition.safety {
                fln::DefinitionSafety::Unsafe => unsafe_definitions += 1,
                fln::DefinitionSafety::Partial => partial_definitions += 1,
                fln::DefinitionSafety::Safe => {}
            },
            _ => {}
        }
    }
    axioms.sort_by(|left, right| left.name.cmp(&right.name));
    (
        decoded.decoded.constants.len(),
        axioms,
        unsafe_definitions,
        partial_definitions,
    )
}

fn audit_tcb(
    path: &Path,
    max_bytes: usize,
    olean_epoch: Option<&str>,
    json: bool,
) -> MultiplexerOutput {
    let execution = || -> Result<MultiplexerOutput, TrustSurfaceError> {
        let modules = load_trust_modules(path, max_bytes).map_err(TrustSurfaceError::Read)?;
        let decoded = decode_trust_surface(modules, olean_epoch)?;
        let mut total_axioms = 0_usize;
        let mut rows: Vec<(String, usize, Vec<TrustAxiomRow>, usize, usize)> =
            Vec::with_capacity(decoded.len());
        for module in &decoded {
            let (constants, axioms, unsafe_definitions, partial_definitions) =
                inventory_module(module);
            total_axioms += axioms.len();
            rows.push((
                module.name.to_display_string(),
                constants,
                axioms,
                unsafe_definitions,
                partial_definitions,
            ));
        }
        if json {
            let mut stdout = format!(
                "{{\"schema\":{},\"modules\":{},\"axioms\":{},\"rows\":[",
                json_string(AUDIT_TCB_SCHEMA),
                rows.len(),
                total_axioms,
            );
            for (index, (name, constants, axioms, unsafe_definitions, partial_definitions)) in
                rows.iter().enumerate()
            {
                if index > 0 {
                    stdout.push(',');
                }
                stdout.push_str(&format!(
                    "{{\"module\":{},\"constants\":{},\"unsafeDefinitions\":{},\"partialDefinitions\":{},\"axioms\":[",
                    json_string(name),
                    constants,
                    unsafe_definitions,
                    partial_definitions,
                ));
                for (position, axiom) in axioms.iter().enumerate() {
                    if position > 0 {
                        stdout.push(',');
                    }
                    stdout.push_str(&format!(
                        "{{\"name\":{},\"unsafe\":{}}}",
                        json_string(&axiom.name),
                        axiom.is_unsafe,
                    ));
                }
                stdout.push_str("]}");
            }
            stdout.push_str("]}\n");
            return Ok(MultiplexerOutput::success(stdout));
        }
        let mut stdout = format!(
            concat!(
                "trust surface inventory: complete\n",
                "modules decoded: {}\n",
                "axiom declarations: {}\n",
            ),
            rows.len(),
            total_axioms,
        );
        for (name, constants, axioms, unsafe_definitions, partial_definitions) in &rows {
            stdout.push_str(&format!(
                "{name}: {constants} constants, {} axioms, {unsafe_definitions} unsafe defs, {partial_definitions} partial defs\n",
                axioms.len(),
            ));
            for axiom in axioms {
                let marker = if axiom.is_unsafe { " (unsafe)" } else { "" };
                stdout.push_str(&format!("  axiom {}{}\n", axiom.name, marker));
            }
        }
        stdout.push_str(
            "scope: decoded declarations only; plugins and façade classes are not yet tracked\n",
        );
        Ok(MultiplexerOutput::success(stdout))
    };
    match execution() {
        Ok(output) => output,
        Err(error) => run_trust_surface_failure(&error, json),
    }
}

fn audit_error_output(
    schema: &str,
    class: &str,
    detail: &str,
    exit_code: u8,
    json: bool,
) -> MultiplexerOutput {
    if json {
        MultiplexerOutput {
            stdout: format!(
                "{{\"schema\":{},\"ok\":false,\"errorClass\":{},\"detail\":{}}}\n",
                json_string(schema),
                json_string(class),
                json_string(detail),
            ),
            stderr: String::new(),
            exit_code,
        }
    } else {
        MultiplexerOutput::failure(format!("fln audit: {class}: {detail}\n"), exit_code)
    }
}

fn seat_kind_label(kind: fln_hash::receipt::ReceiptSeatKindV1) -> &'static str {
    match kind {
        fln_hash::receipt::ReceiptSeatKindV1::KernelK1 => "kernel_k1",
        fln_hash::receipt::ReceiptSeatKindV1::KernelK2 => "kernel_k2",
        fln_hash::receipt::ReceiptSeatKindV1::IndependentChecker => "independent_checker",
        fln_hash::receipt::ReceiptSeatKindV1::SimpleCertificateVerifier => {
            "simple_certificate_verifier"
        }
        fln_hash::receipt::ReceiptSeatKindV1::ExternalWitness => "external_witness",
    }
}

fn consensus_policy_label(policy: fln_hash::certificate::ConsensusPolicyV1) -> &'static str {
    match policy {
        fln_hash::certificate::ConsensusPolicyV1::Standard => "standard",
        fln_hash::certificate::ConsensusPolicyV1::Release => "release",
        fln_hash::certificate::ConsensusPolicyV1::Paranoid => "paranoid",
        fln_hash::certificate::ConsensusPolicyV1::CompatibilityBenchmark => "compat-bench",
    }
}

fn seat_outcome_label(outcome: &fln_hash::receipt::SeatOutcomeV1) -> String {
    match outcome {
        fln_hash::receipt::SeatOutcomeV1::Accepted { .. } => "accepted".to_owned(),
        fln_hash::receipt::SeatOutcomeV1::Rejected { reason } => format!("rejected:{reason:?}"),
        fln_hash::receipt::SeatOutcomeV1::Exhausted {
            kind,
            limit,
            observed,
            ..
        } => format!("exhausted:{kind:?}({observed}/{limit})"),
        fln_hash::receipt::SeatOutcomeV1::NoAnswer { reason } => format!("no_answer:{reason:?}"),
    }
}

fn consensus_status_label(status: &fln_hash::receipt::ConsensusStatusV1) -> String {
    match status {
        fln_hash::receipt::ConsensusStatusV1::AgreedAccepted => "agreed_accepted".to_owned(),
        fln_hash::receipt::ConsensusStatusV1::AgreedRejected { reason } => {
            format!("agreed_rejected:{reason:?}")
        }
        fln_hash::receipt::ConsensusStatusV1::Halted(reason) => format!("halted:{reason:?}"),
    }
}

fn audit_receipt(path: &Path, max_bytes: usize, json: bool) -> MultiplexerOutput {
    let bytes = match read_bounded(path, max_bytes, "consensus receipt") {
        Ok(b) => b,
        Err(err) => {
            let exit = if err.class() == "resource" { 3 } else { 1 };
            let detail = match &err {
                BoundedReadFailure::Input { detail, .. } => detail.clone(),
                BoundedReadFailure::TooLarge {
                    subject,
                    observed,
                    limit,
                } => format!("{subject} exceeds {limit} byte limit ({observed} bytes)"),
                BoundedReadFailure::Allocation { subject, requested } => {
                    format!("cannot allocate {requested} bytes for {subject}")
                }
                BoundedReadFailure::Resource { detail } => detail.clone(),
            };
            return audit_error_output(AUDIT_RECEIPT_SCHEMA, err.class(), &detail, exit, json);
        }
    };
    let budget = fln_hash::canon::DecodeBudget::new(max_bytes as u64, 1_000_000);
    let receipt = match fln_hash::receipt::ConsensusReceiptV1::from_canonical_bytes_budgeted(
        &bytes, budget,
    ) {
        fln_core::outcome::Outcome::Complete(Ok(r)) => r,
        fln_core::outcome::Outcome::Complete(Err(refusal)) => {
            return audit_error_output(
                AUDIT_RECEIPT_SCHEMA,
                "invalid_receipt",
                &format!("{refusal:?}"),
                1,
                json,
            );
        }
        fln_core::outcome::Outcome::Inconclusive(inc) => {
            return audit_error_output(
                AUDIT_RECEIPT_SCHEMA,
                "inconclusive",
                &format!("{inc:?}"),
                3,
                json,
            );
        }
        fln_core::outcome::Outcome::InternalFault(fault) => {
            return audit_error_output(
                AUDIT_RECEIPT_SCHEMA,
                "internal_fault",
                &format!("{fault:?}"),
                4,
                json,
            );
        }
    };
    let (semantic_root, publication_root) =
        match (receipt.semantic_root(), receipt.publication_root()) {
            (Ok(s), Ok(p)) => (s, p),
            (Err(err), _) | (_, Err(err)) => {
                return audit_error_output(
                    AUDIT_RECEIPT_SCHEMA,
                    "invalid_receipt",
                    &format!("{err:?}"),
                    1,
                    json,
                );
            }
        };
    let halted = receipt.consensus_status.is_halted();
    let agreed = !halted;
    let status_text = consensus_status_label(&receipt.consensus_status);
    let policy_text = consensus_policy_label(receipt.consensus_policy);
    let exit_code = if agreed { 0 } else { 1 };

    if json {
        let mut stdout = format!(
            "{{\"schema\":{},\"ok\":{},\"authority\":\"observational_only\",\"policy\":{},\"consensusStatus\":{},\"agreed\":{},\"halted\":{},\"semanticRoot\":{},\"publicationRoot\":{},\"environmentRoot\":{},\"declarationRoot\":{},\"seatCount\":{},\"seats\":[",
            json_string(AUDIT_RECEIPT_SCHEMA),
            agreed,
            json_string(policy_text),
            json_string(&status_text),
            agreed,
            halted,
            json_string(&semantic_root.to_hex()),
            json_string(&publication_root.to_hex()),
            json_string(&root_hex(receipt.provenance.environment_root)),
            json_string(&root_hex(receipt.provenance.declaration_root)),
            receipt.seats.len(),
        );
        for (idx, seat) in receipt.seats.iter().enumerate() {
            if idx > 0 {
                stdout.push(',');
            }
            stdout.push_str(&format!(
                "{{\"seat\":{},\"engineId\":{},\"engineVersion\":{},\"outcome\":{}}}",
                json_string(seat_kind_label(seat.seat)),
                json_string(&seat.engine_id),
                seat.engine_version,
                json_string(&seat_outcome_label(&seat.outcome)),
            ));
        }
        stdout.push_str("]}\n");
        MultiplexerOutput {
            stdout,
            stderr: String::new(),
            exit_code,
        }
    } else {
        let mut stdout = format!(
            "consensus receipt audit: {}\nauthority: observational_only\npolicy: {policy_text}\nsemantic root: {}\npublication root: {}\nseats ({}):\n",
            status_text,
            semantic_root.to_hex(),
            publication_root.to_hex(),
            receipt.seats.len(),
        );
        for seat in &receipt.seats {
            stdout.push_str(&format!(
                "  {} ({} v{}): {}\n",
                seat_kind_label(seat.seat),
                seat.engine_id,
                seat.engine_version,
                seat_outcome_label(&seat.outcome),
            ));
        }
        MultiplexerOutput {
            stdout,
            stderr: String::new(),
            exit_code,
        }
    }
}

fn audit_transparency_log(path: &Path, json: bool) -> MultiplexerOutput {
    let mut never_cancel = || false;
    let info = match fln_hash::transparency::TransparencyLogStoreV1::inspect_read_only(
        path,
        fln_hash::transparency::TransparencyStorageLimits::default(),
        &mut never_cancel,
    ) {
        fln_core::outcome::Outcome::Complete(Ok(i)) => i,
        fln_core::outcome::Outcome::Complete(Err(err)) => {
            return audit_error_output(
                AUDIT_TRANSPARENCY_LOG_SCHEMA,
                "corrupt_or_unreadable_log",
                &format!("{err:?}"),
                1,
                json,
            );
        }
        fln_core::outcome::Outcome::Inconclusive(inc) => {
            return audit_error_output(
                AUDIT_TRANSPARENCY_LOG_SCHEMA,
                "inconclusive",
                &format!("{inc:?}"),
                3,
                json,
            );
        }
        fln_core::outcome::Outcome::InternalFault(fault) => {
            return audit_error_output(
                AUDIT_TRANSPARENCY_LOG_SCHEMA,
                "internal_fault",
                &format!("{fault:?}"),
                4,
                json,
            );
        }
    };
    let clean = info.torn_tail_bytes == 0 && (!info.checkpoint_present || info.checkpoint_verified);
    let exit_code = if clean { 0 } else { 1 };
    if json {
        let cp_log_id = info
            .checkpoint_log_id
            .as_deref()
            .map_or_else(|| "null".to_owned(), json_string);
        let cp_size = info
            .checkpoint_tree_size
            .map_or_else(|| "null".to_owned(), |n| n.to_string());
        MultiplexerOutput {
            stdout: format!(
                "{{\"schema\":{},\"ok\":{},\"clean\":{},\"readOnly\":true,\"authority\":\"history_attestation_only\",\"treeSize\":{},\"rootHash\":{},\"tornTailBytes\":{},\"walPresent\":{},\"checkpointPresent\":{},\"checkpointLogId\":{cp_log_id},\"checkpointTreeSize\":{cp_size},\"checkpointSignaturesPresent\":{},\"checkpointVerified\":{}}}\n",
                json_string(AUDIT_TRANSPARENCY_LOG_SCHEMA),
                clean,
                clean,
                info.tree_size,
                json_string(&info.root_hash.to_hex()),
                info.torn_tail_bytes,
                info.wal_present,
                info.checkpoint_present,
                info.checkpoint_signatures,
                info.checkpoint_verified,
            ),
            stderr: String::new(),
            exit_code,
        }
    } else {
        let stdout = format!(
            "transparency log audit (read-only): {}\nauthority: history_attestation_only\ntree size: {}\nroot hash: {}\ntorn tail bytes: {}\ncheckpoint present: {} (verified={}, signatures_present={})\n",
            if clean { "clean" } else { "unclean" },
            info.tree_size,
            info.root_hash.to_hex(),
            info.torn_tail_bytes,
            info.checkpoint_present,
            info.checkpoint_verified,
            info.checkpoint_signatures,
        );
        MultiplexerOutput {
            stdout,
            stderr: String::new(),
            exit_code,
        }
    }
}

fn audit_transparency_bundle(path: &Path, max_bytes: usize, json: bool) -> MultiplexerOutput {
    let bytes = match read_bounded(path, max_bytes, "transparency audit bundle") {
        Ok(b) => b,
        Err(err) => {
            let exit = if err.class() == "resource" { 3 } else { 1 };
            let detail = match &err {
                BoundedReadFailure::Input { detail, .. } => detail.clone(),
                BoundedReadFailure::TooLarge {
                    subject,
                    observed,
                    limit,
                } => format!("{subject} exceeds {limit} byte limit ({observed} bytes)"),
                BoundedReadFailure::Allocation { subject, requested } => {
                    format!("cannot allocate {requested} bytes for {subject}")
                }
                BoundedReadFailure::Resource { detail } => detail.clone(),
            };
            return audit_error_output(
                AUDIT_TRANSPARENCY_BUNDLE_SCHEMA,
                err.class(),
                &detail,
                exit,
                json,
            );
        }
    };
    let budget = fln_hash::canon::DecodeBudget::new(max_bytes as u64, 1_000_000);
    let bundle =
        match fln_hash::transparency::TransparencyAuditBundleV1::from_canonical_bytes_budgeted(
            &bytes, budget,
        ) {
            fln_core::outcome::Outcome::Complete(Ok(b)) => b,
            fln_core::outcome::Outcome::Complete(Err(refusal)) => {
                return audit_error_output(
                    AUDIT_TRANSPARENCY_BUNDLE_SCHEMA,
                    "invalid_bundle",
                    &format!("{refusal:?}"),
                    1,
                    json,
                );
            }
            fln_core::outcome::Outcome::Inconclusive(inc) => {
                return audit_error_output(
                    AUDIT_TRANSPARENCY_BUNDLE_SCHEMA,
                    "inconclusive",
                    &format!("{inc:?}"),
                    3,
                    json,
                );
            }
            fln_core::outcome::Outcome::InternalFault(fault) => {
                return audit_error_output(
                    AUDIT_TRANSPARENCY_BUNDLE_SCHEMA,
                    "internal_fault",
                    &format!("{fault:?}"),
                    4,
                    json,
                );
            }
        };

    if let Err(err) = fln_hash::transparency::verify_inclusion_proof(
        bundle.entry.leaf_hash(),
        &bundle.inclusion_proof,
        bundle.checkpoint.root_hash,
    ) {
        return audit_error_output(
            AUDIT_TRANSPARENCY_BUNDLE_SCHEMA,
            "inclusion_proof_invalid",
            &format!("{err:?}"),
            1,
            json,
        );
    }
    let consistency_verified = if let Some((prev, cproof)) = &bundle.consistency {
        if let Err(err) =
            fln_hash::transparency::check_checkpoint_pair(prev, &bundle.checkpoint, Some(cproof))
        {
            return audit_error_output(
                AUDIT_TRANSPARENCY_BUNDLE_SCHEMA,
                "consistency_proof_invalid",
                &format!("{err:?}"),
                1,
                json,
            );
        }
        true
    } else {
        false
    };

    if json {
        MultiplexerOutput::success(format!(
            "{{\"schema\":{},\"ok\":true,\"authority\":\"history_attestation_only\",\"logId\":{},\"treeSize\":{},\"rootHash\":{},\"entryLogIndex\":{},\"receiptRoot\":{},\"declarationRoot\":{},\"inclusionProofVerified\":true,\"consistencyProofPresent\":{},\"consistencyProofVerified\":{},\"witnessSignaturesPresent\":{},\"witnessSignaturesVerified\":false}}\n",
            json_string(AUDIT_TRANSPARENCY_BUNDLE_SCHEMA),
            json_string(&bundle.checkpoint.log_id),
            bundle.checkpoint.tree_size,
            json_string(&bundle.checkpoint.root_hash.to_hex()),
            bundle.entry.log_index,
            json_string(&bundle.entry.receipt_root.to_hex()),
            json_string(&root_hex(bundle.entry.declaration_root)),
            bundle.consistency.is_some(),
            consistency_verified,
            bundle.checkpoint.signatures.len(),
        ))
    } else {
        MultiplexerOutput::success(format!(
            "transparency audit bundle: merkle proofs verified\nauthority: history_attestation_only\nlog id: {}\ntree size: {}\nroot hash: {}\nentry index: {}\nreceipt root: {}\ninclusion proof: verified\nconsistency proof: {}\nwitness signatures present: {} (not verified without trusted witness registry)\n",
            bundle.checkpoint.log_id,
            bundle.checkpoint.tree_size,
            bundle.checkpoint.root_hash.to_hex(),
            bundle.entry.log_index,
            bundle.entry.receipt_root.to_hex(),
            if consistency_verified {
                "verified"
            } else {
                "absent"
            },
            bundle.checkpoint.signatures.len(),
        ))
    }
}

struct WhyTrustsReport {
    target: String,
    module: String,
    kind: &'static str,
    axioms: Vec<String>,
    visited: usize,
    unresolved_sample: Vec<String>,
    unresolved_total: usize,
    truncated: bool,
}

fn why_trusts(
    target: &str,
    path: &Path,
    roots: &[PathBuf],
    max_bytes: usize,
    max_nodes: usize,
    olean_epoch: Option<&str>,
    json: bool,
) -> MultiplexerOutput {
    let execution = || -> Result<MultiplexerOutput, TrustSurfaceError> {
        let wanted = fln::Name::from_components(target.split('.'));
        let wanted_display = wanted.to_display_string();
        let metadata = std::fs::symlink_metadata(path).map_err(|error| {
            TrustSurfaceError::Read(BoundedReadFailure::Input {
                subject: "trust-surface root",
                detail: format!("cannot inspect {}: {error}", path.display()),
            })
        })?;
        if metadata.file_type().is_symlink() {
            return Err(TrustSurfaceError::Read(BoundedReadFailure::Input {
                subject: "trust-surface root",
                detail: format!("refusing symlink {}", path.display()),
            }));
        }
        let decoded = if metadata.is_dir() || metadata.is_file() && !roots.is_empty() {
            decode_why_trusts_directories(
                &wanted,
                metadata
                    .is_dir()
                    .then_some(path)
                    .into_iter()
                    .chain(roots.iter().map(PathBuf::as_path)),
                metadata.is_file().then_some(path),
                max_bytes,
                olean_epoch,
            )?
        } else {
            let modules = load_trust_modules(path, max_bytes).map_err(TrustSurfaceError::Read)?;
            decode_trust_surface(modules, olean_epoch)?
        };
        let mut index: BTreeMap<&fln::Name, (&fln::Name, &fln::ConstantInfo)> = BTreeMap::new();
        for module in &decoded {
            for info in &module.decoded.constants {
                match index.entry(info.name()) {
                    std::collections::btree_map::Entry::Vacant(entry) => {
                        entry.insert((&module.name, info));
                    }
                    std::collections::btree_map::Entry::Occupied(entry) => {
                        return Err(TrustSurfaceError::DuplicateConstant {
                            name: info.name().to_display_string(),
                            first_module: entry.get().0.to_display_string(),
                            second_module: module.name.to_display_string(),
                        });
                    }
                }
            }
        }
        let Some(&(target_module, target_info)) = index.get(&wanted) else {
            return Err(TrustSurfaceError::ConstantNotFound(wanted_display));
        };
        let closure = fln::axioms::collect(
            &wanted,
            |name| index.get(name).map(|&(_, info)| info),
            max_nodes,
            usize::MAX,
        );
        let mut axioms: Vec<_> = closure
            .axioms
            .iter()
            .map(fln::Name::to_display_string)
            .collect();
        axioms.sort();
        let report = WhyTrustsReport {
            target: wanted_display,
            module: target_module.to_display_string(),
            kind: target_info.kind_name(),
            axioms,
            visited: closure.visited,
            unresolved_total: closure.unresolved.len(),
            unresolved_sample: closure
                .unresolved
                .iter()
                .take(WHY_TRUSTS_MAX_UNRESOLVED_SAMPLE)
                .map(fln::Name::to_display_string)
                .collect(),
            truncated: closure.truncated,
        };
        Ok(render_why_trusts(&report, json))
    };
    match execution() {
        Ok(output) => output,
        Err(error) => run_trust_surface_failure(&error, json),
    }
}

fn render_why_trusts(report: &WhyTrustsReport, json: bool) -> MultiplexerOutput {
    if json {
        return why_trusts_output(
            report,
            format!(
                concat!(
                    "{{\"schema\":{},\"target\":{},\"module\":{},\"kind\":{},",
                    "\"axioms\":[{}],\"visited\":{},",
                    "\"unresolvedTotal\":{},\"unresolvedSample\":[{}],",
                    "\"truncated\":{}}}\n"
                ),
                json_string(WHY_TRUSTS_SCHEMA),
                json_string(&report.target),
                json_string(&report.module),
                json_string(report.kind),
                report
                    .axioms
                    .iter()
                    .map(|axiom| json_string(axiom))
                    .collect::<Vec<_>>()
                    .join(","),
                report.visited,
                report.unresolved_total,
                report
                    .unresolved_sample
                    .iter()
                    .map(|name| json_string(name))
                    .collect::<Vec<_>>()
                    .join(","),
                report.truncated,
            ),
        );
    }
    let mut stdout = format!(
        concat!("why-trusts: {}\n", "module: {}\n", "kind: {}\n",),
        report.target, report.module, report.kind,
    );
    let axioms_label = if report.truncated || report.unresolved_total > 0 {
        "axioms (partial)"
    } else {
        "axioms"
    };
    if report.axioms.is_empty() {
        stdout.push_str(&format!("{axioms_label}: none\n"));
    } else {
        stdout.push_str(&format!("{axioms_label}: {}\n", report.axioms.join(", ")));
    }
    stdout.push_str(&format!(
        "reachable constants: {}{}\n",
        report.visited,
        if report.truncated {
            " (truncated by --max-nodes)"
        } else {
            ""
        },
    ));
    stdout.push_str(&format!(
        "unresolved references: {}\n",
        report.unresolved_total
    ));
    stdout.push_str(
        "scope: decoded types, definition/theorem/opaque bodies, and inductive constructors; recursor rules, instance selections, and rewrite provenance are not traversed\n",
    );
    why_trusts_output(report, stdout)
}

/// A walk that stopped at `--max-nodes` has not seen the whole closure, so its
/// axiom list is a lower bound. The report is still printed, but the exit is
/// the inconclusive one: "axioms: none" from a partial walk is not an answer
/// (bead `fln-front-door-residuals-0f6x`).
fn why_trusts_output(report: &WhyTrustsReport, stdout: String) -> MultiplexerOutput {
    let reason = if report.truncated {
        format!(
            "the walk stopped at --max-nodes after {} constants",
            report.visited
        )
    } else if report.unresolved_total > 0 {
        format!(
            "{} referenced constants could not be resolved",
            report.unresolved_total
        )
    } else {
        return MultiplexerOutput::success(stdout);
    };
    MultiplexerOutput {
        stdout,
        stderr: format!("fln why-trusts: inconclusive: {reason}; the axiom list is partial\n"),
        exit_code: 3,
    }
}

// ---- check-olean run receipts -------------------------------------------

#[derive(Debug)]
enum ReceiptWriteError {
    Input { detail: String },
    Coverage { detail: String },
    Resource { detail: String },
}

impl ReceiptWriteError {
    const fn disposition(&self) -> (&'static str, u8) {
        match self {
            Self::Input { .. } => ("input", 1),
            Self::Coverage { .. } => ("receipt-coverage", 1),
            Self::Resource { .. } => ("resource", 3),
        }
    }
}

impl fmt::Display for ReceiptWriteError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Input { detail } | Self::Resource { detail } => formatter.write_str(detail),
            Self::Coverage { detail } => write!(
                formatter,
                "release recheck accepted, receipt coverage failed: {detail}"
            ),
        }
    }
}

/// Length-prefixed field, so canonical bytes never depend on separator choices.
fn receipt_field(buffer: &mut Vec<u8>, bytes: &[u8]) {
    buffer.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
    buffer.extend_from_slice(bytes);
}

fn receipt_u64(buffer: &mut Vec<u8>, value: u64) {
    buffer.extend_from_slice(&value.to_le_bytes());
}

/// Commit to the roles, presence, lengths, and bytes of all three module parts.
/// Hash in place so a receipt does not allocate a second copy of a large artifact.
fn receipt_artifact_root(module: &NamedOleanBytes) -> Digest {
    let mut hasher = DomainHasher::new(Domain::ArtifactClosureComponent);
    hasher.update(b"fln.check-olean.module-parts/1");
    for part in [
        Some(module.bytes.as_slice()),
        module.server_bytes.as_deref(),
        module.private_bytes.as_deref(),
    ] {
        match part {
            Some(bytes) => {
                hasher.update(&[1]);
                hasher.update(&(bytes.len() as u64).to_le_bytes());
                hasher.update(bytes);
            }
            None => {
                hasher.update(&[0]);
            }
        }
    }
    hasher.finalize()
}

/// Stream the running executable into the artifact-product domain. Debug binaries
/// can exceed the in-memory image budget used by the product sidecar producer.
fn receipt_executable_digest() -> Result<Digest, ReceiptWriteError> {
    let path = current_toolchain_image_path().map_err(|error| ReceiptWriteError::Input {
        detail: error.to_string(),
    })?;
    let read_error = |error| ReceiptWriteError::Resource {
        detail: format!(
            "could not read the checking executable {}: {error}",
            path.display()
        ),
    };
    let mut image = std::fs::File::open(path.as_path()).map_err(read_error)?;
    let mut hasher = DomainHasher::new(Domain::ArtifactProduct);
    let mut buffer = [0_u8; 16 * 1024];
    loop {
        match image.read(&mut buffer) {
            Ok(0) => return Ok(hasher.finalize()),
            Ok(read) => {
                hasher.update(&buffer[..read]);
            }
            Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(error) => return Err(read_error(error)),
        }
    }
}

const FRONTIER_RECEIPT_SCHEMA: &str = "fln.check-olean.frontier-receipt/1";

struct WrittenReceiptSet {
    schema: &'static str,
    path: PathBuf,
    policy: fln::VerificationPolicy,
    attestable: bool,
    module_rows: usize,
    declarations_checked: usize,
    chain: Digest,
    coverage: Option<receipt_coverage::Coverage>,
}

impl WrittenReceiptSet {
    fn summary_json(&self) -> String {
        let verification = self.coverage.as_ref().map_or_else(String::new, |coverage| {
            format!(",\"coverage\":{}", coverage.json())
        });
        format!(
            "{{\"path\":{},\"schema\":{},\"policy\":{},\"policySchema\":{},\"attestable\":{},\"g1Eligible\":{},\"moduleRows\":{},\"declarationsChecked\":{},\"chain\":{}{verification}}}",
            json_string(&self.path.to_string_lossy()),
            json_string(self.schema),
            json_string(self.policy.as_str()),
            json_string(fln::CHECKER_POLICY_SCHEMA),
            self.attestable,
            self.policy.is_g1_eligible(),
            self.module_rows,
            self.declarations_checked,
            json_string(&self.chain.to_hex()),
        )
    }

    fn human_line(&self) -> String {
        let prefix = if self.schema == FRONTIER_RECEIPT_SCHEMA {
            "per-module frontier "
        } else {
            ""
        };
        if let Some(coverage) = &self.coverage {
            return format!(
                "verified release {prefix}receipts for {} modules, {} fresh decisions, {} identical prior admissions, chain {}, read from {}\n",
                self.module_rows,
                coverage.fresh,
                coverage.prior.len(),
                self.chain.to_hex(),
                self.path.display()
            );
        }
        format!(
            "{prefix}receipts: policy={} (attestable={}), {} module rows, {} declarations checked, chained to {}, written to {}\n",
            self.policy.as_str(),
            if self.attestable { "yes" } else { "no" },
            self.module_rows,
            self.declarations_checked,
            self.chain.to_hex(),
            self.path.display(),
        )
    }
}

/// Produce or reproduce one hash-chained JSONL receipt set for a completed closed-set check.
///
/// Every row is `row = H(TransparencyLeaf, prev || canonical_fields)` under
/// fln-hash's registered domains, with the first `prev` at zero. Rows carry NO
/// clock values, so an identical module set and byte content reproduce the
/// receipt file byte-for-byte; wall-clock timing belongs to the caller's
/// telemetry, not to a verifiable chain. Every row binds the active plan §8.3c
/// verification policy and attestability into the hash chain. The set is
/// bound to the checking executable and the actual kernel and input limits, then
/// atomically published without replacing any existing destination.
fn finish_receipt_set(
    request: &ReceiptRequest,
    modules: &[NamedOleanBytes],
    checked: &fln::CheckedOleanSet,
    limits: fln::OleanCheckLimits,
) -> Result<WrittenReceiptSet, ReceiptWriteError> {
    let policy = limits.admission.policy;
    if checked.engine.environment().has_assumptions() {
        return Err(ReceiptWriteError::Input {
            detail: "refusing to write receipts from an assumption-bearing environment".to_owned(),
        });
    }
    let rows = checked.modules.iter().map(|module| {
        let mut grounds = BTreeMap::new();
        for declaration in &module.declarations {
            let label = match declaration.checker {
                Some(agreement) => checker_ground_name(agreement.ground),
                None => "policy-skipped",
            };
            *grounds.entry(label).or_insert(0) += 1;
        }
        (
            &module.name,
            ReceiptModule {
                declarations: module.declarations.len(),
                summary: module.policy_summary(policy),
                grounds: Some(grounds),
            },
        )
    });
    let target = match request {
        ReceiptRequest::Write(path) => ReceiptTarget::Publish(path),
        ReceiptRequest::Verify(path) => ReceiptTarget::Compare(path, checked),
    };
    finish_receipt_rows(
        target,
        modules,
        limits,
        checked.policy_summary(policy),
        rows.collect(),
        RECEIPT_SET_SCHEMA,
    )
}

struct ReceiptModule {
    declarations: usize,
    summary: fln::CheckerPolicySummary,
    // The row-only frontier retains checker selection but drops per-declaration grounds.
    grounds: Option<BTreeMap<&'static str, usize>>,
}

/// Retain only unconditional Phase-1 observations. A frontier can accept two
/// independent modules that declare incompatible constants under the same name.
/// Its receipt speaks only for each module checked in its own import closure.
fn with_frontier_receipts(
    target: Option<ReceiptTarget<'_>>,
    modules: &[NamedOleanBytes],
    limits: fln::OleanCheckLimits,
    summary: fln::CheckerPolicySummary,
    phase1_rows: &[fln::OleanFrontierRow],
    json: bool,
    render: impl FnOnce(Option<&WrittenReceiptSet>) -> MultiplexerOutput,
) -> MultiplexerOutput {
    let Some(target) = target else {
        return render(None);
    };
    let mut rows = BTreeMap::new();
    for row in phase1_rows {
        let fln::OleanModuleVerdict::Accepted { declarations } = &row.verdict else {
            return render(None);
        };
        rows.insert(
            &row.name,
            ReceiptModule {
                declarations: *declarations,
                summary: row.policy_summary,
                grounds: None,
            },
        );
    }
    match finish_receipt_rows(
        target,
        modules,
        limits,
        summary,
        rows,
        FRONTIER_RECEIPT_SCHEMA,
    ) {
        Ok(written) => render(Some(&written)),
        Err(error) => {
            let (class, code) = error.disposition();
            check_olean_failure_with_policy(
                class,
                &error.to_string(),
                false,
                Some(limits.admission.policy),
                json,
                code,
            )
        }
    }
}

enum ReceiptTarget<'a> {
    Publish(&'a Path),
    Compare(&'a Path, &'a fln::CheckedOleanSet),
    CompareFrontier(&'a Path, receipt_coverage::FrontierEvidence),
}

fn finish_receipt_rows(
    target: ReceiptTarget<'_>,
    modules: &[NamedOleanBytes],
    limits: fln::OleanCheckLimits,
    set_policy_summary: fln::CheckerPolicySummary,
    mut rows: BTreeMap<&fln::Name, ReceiptModule>,
    schema: &'static str,
) -> Result<WrittenReceiptSet, ReceiptWriteError> {
    let policy = limits.admission.policy;
    if rows.len() != modules.len() {
        return Err(ReceiptWriteError::Input {
            detail: "input and completed receipt module counts differ".to_owned(),
        });
    }
    let path = match target {
        ReceiptTarget::Publish(path)
        | ReceiptTarget::Compare(path, _)
        | ReceiptTarget::CompareFrontier(path, _) => path,
    };
    if matches!(target, ReceiptTarget::Publish(_)) && path.exists() {
        return Err(ReceiptWriteError::Input {
            detail: format!(
                "refusing to overwrite existing receipt set {}",
                path.display()
            ),
        });
    }
    let parent = match path.parent() {
        Some(parent) if !parent.as_os_str().is_empty() => parent.to_path_buf(),
        _ => std::path::PathBuf::from("."),
    };
    if !parent.is_dir() {
        return Err(ReceiptWriteError::Input {
            detail: format!(
                "receipt parent directory {} does not exist",
                parent.display()
            ),
        });
    }

    let mut jsonl = String::new();
    let mut prev = [0u8; 32];
    let mut declarations_checked = 0_usize;
    // Canonical name order makes root argument order and worker scheduling immaterial.
    let mut ordered: Vec<_> = modules.iter().collect();
    ordered.sort_unstable_by(|left, right| left.name.cmp(&right.name));
    for &module in &ordered {
        let Some(ReceiptModule {
            declarations,
            summary: module_policy_summary,
            grounds,
        }) = rows.remove(&module.name)
        else {
            return Err(ReceiptWriteError::Input {
                detail: format!(
                    "module {} is missing from the checked set",
                    module.name.to_display_string()
                ),
            });
        };
        declarations_checked += declarations;
        let artifact_root = receipt_artifact_root(module);

        let mut canon = Vec::new();
        if schema == FRONTIER_RECEIPT_SCHEMA {
            receipt_field(&mut canon, schema.as_bytes());
        }
        receipt_u64(&mut canon, 1); // row kind: module
        receipt_field(&mut canon, prev.as_slice());
        receipt_field(&mut canon, policy.as_str().as_bytes());
        receipt_u64(&mut canon, u64::from(policy.is_attestable()));
        let canonical_name = module.name.to_canonical_bytes();
        receipt_field(&mut canon, &canonical_name);
        receipt_field(&mut canon, artifact_root.to_hex().as_bytes());
        receipt_u64(&mut canon, declarations as u64);
        receipt_u64(&mut canon, module_policy_summary.checker_selected);
        receipt_u64(&mut canon, module_policy_summary.checker_skipped);
        receipt_field(
            &mut canon,
            module_policy_summary.selection_digest.to_hex().as_bytes(),
        );
        for (ground, count) in grounds.iter().flatten() {
            receipt_field(&mut canon, ground.as_bytes());
            receipt_u64(&mut canon, *count as u64);
        }
        let row_hash = DomainHasher::new(Domain::TransparencyLeaf)
            .update(&canon)
            .finalize();

        let grounds_json = grounds.map_or_else(
            || "null".to_owned(),
            |grounds| {
                let items = grounds
                    .iter()
                    .map(|(ground, count)| format!("{}:{}", json_string(ground), count))
                    .collect::<Vec<_>>()
                    .join(",");
                format!("{{{items}}}")
            },
        );
        jsonl.push_str(&format!(
            "{{\"schema\":{schema},\"kind\":\"module\",\"prev\":\"{prev}\",\"policy\":{policy},\"policySchema\":{policy_schema},\"attestable\":{attestable},\"g1Eligible\":{g1_eligible},\"module\":{module},\"moduleNameCanonicalHex\":\"{name_bytes}\",\"artifactRoot\":\"{root}\",\"declarationsChecked\":{decls},\"checkerPolicy\":{checker_policy},\"agreementGrounds\":{grounds},\"rowHash\":\"{hash}\"}}\n",
            schema = json_string(schema),
            prev = Digest(prev).to_hex(),
            policy = json_string(policy.as_str()),
            policy_schema = json_string(fln::CHECKER_POLICY_SCHEMA),
            attestable = policy.is_attestable(),
            g1_eligible = policy.is_g1_eligible(),
            module = json_string(&module.name.to_display_string()),
            name_bytes = bytes_hex(&canonical_name),
            root = artifact_root.to_hex(),
            decls = declarations,
            checker_policy = checker_policy_summary_json(&module_policy_summary),
            grounds = grounds_json,
            hash = row_hash.to_hex(),
        ));
        prev = row_hash.0;
    }

    let executable = receipt_executable_digest()?;
    let kernel = limits.admission.kernel;
    let mut summary_canon = Vec::new();
    receipt_field(&mut summary_canon, schema.as_bytes());
    receipt_field(&mut summary_canon, fln::CHECKER_POLICY_SCHEMA.as_bytes());
    receipt_field(&mut summary_canon, &executable.0);
    receipt_u64(&mut summary_canon, kernel.steps);
    receipt_u64(&mut summary_canon, u64::from(kernel.depth));
    receipt_u64(&mut summary_canon, limits.max_total_bytes as u64);
    receipt_u64(&mut summary_canon, 2); // row kind: summary
    receipt_field(&mut summary_canon, prev.as_slice());
    receipt_field(&mut summary_canon, policy.as_str().as_bytes());
    receipt_u64(&mut summary_canon, u64::from(policy.is_attestable()));
    receipt_u64(&mut summary_canon, modules.len() as u64);
    receipt_u64(&mut summary_canon, declarations_checked as u64);
    receipt_u64(&mut summary_canon, set_policy_summary.checker_selected);
    receipt_u64(&mut summary_canon, set_policy_summary.checker_skipped);
    receipt_field(
        &mut summary_canon,
        set_policy_summary.selection_digest.to_hex().as_bytes(),
    );
    let chain = DomainHasher::new(Domain::TransparencyLeaf)
        .update(&summary_canon)
        .finalize();
    let scope = if schema == FRONTIER_RECEIPT_SCHEMA {
        "per-module-import-closure"
    } else {
        "combined-environment"
    };
    jsonl.push_str(&format!(
        "{{\"schema\":{},\"kind\":\"summary\",\"scope\":{},\"executableDigest\":\"{}\",\"kernelSteps\":{},\"kernelDepth\":{},\"maxTotalBytes\":{},\"prev\":\"{}\",\"policy\":{},\"policySchema\":{},\"attestable\":{},\"g1Eligible\":{},\"moduleRows\":{},\"declarationsChecked\":{},\"checkerPolicy\":{},\"chain\":\"{}\"}}\n",
        json_string(schema),
        json_string(scope),
        executable.to_hex(),
        kernel.steps,
        kernel.depth,
        limits.max_total_bytes,
        Digest(prev).to_hex(),
        json_string(policy.as_str()),
        json_string(fln::CHECKER_POLICY_SCHEMA),
        policy.is_attestable(),
        policy.is_g1_eligible(),
        modules.len(),
        declarations_checked,
        checker_policy_summary_json(&set_policy_summary),
        chain.to_hex(),
    ));

    let coverage = match target {
        ReceiptTarget::Compare(path, checked) => {
            Some(receipt_coverage::verify(path, &jsonl, checked, policy)?)
        }
        ReceiptTarget::CompareFrontier(path, evidence) => {
            Some(evidence.verify(path, &jsonl, policy, &ordered)?)
        }
        ReceiptTarget::Publish(path) => {
            fln::publish_file_atomic_new(jsonl.as_bytes(), path).map_err(|error| {
                if error.primary_io_error_kind() == Some(std::io::ErrorKind::AlreadyExists) {
                    ReceiptWriteError::Input {
                        detail: format!(
                            "refusing to overwrite existing receipt set {}",
                            path.display()
                        ),
                    }
                } else {
                    ReceiptWriteError::Resource {
                        detail: format!("could not publish {}: {error}", path.display()),
                    }
                }
            })?;
            None
        }
    };
    Ok(WrittenReceiptSet {
        schema,
        path: path.to_path_buf(),
        policy,
        attestable: policy.is_attestable(),
        module_rows: modules.len(),
        declarations_checked,
        chain,
        coverage,
    })
}

#[derive(Clone, Copy)]
enum SourcePresentation {
    Fln { json: bool },
    Lean,
}

impl SourcePresentation {
    const fn json(self) -> bool {
        matches!(self, Self::Fln { json: true })
    }
}

#[derive(Debug)]
enum SourcePublication {
    None,
    LeanArtifacts {
        olean: Option<PathBuf>,
        ilean: Option<PathBuf>,
    },
    Flbc {
        path: PathBuf,
        sidecar: Option<SourceSidecarPublication>,
    },
    OleanSnapshot {
        path: PathBuf,
    },
}

#[derive(Debug)]
struct SourceSidecarPublication {
    path: PathBuf,
    toolchain_image: Option<Vec<u8>>,
}

struct SourceSuccess<'a> {
    commands: usize,
    checked_admissions: usize,
    definitions: usize,
    evaluations: usize,
    evaluation_results: Vec<SourceEvaluationResult>,
    source_bytes: usize,
    final_value: SourceFinalValue,
    flbc_bytes: usize,
    base_root: &'a str,
    result_root: &'a str,
    checker_schema: &'a str,
    checker_ground: &'a str,
    emitted_flbc: Option<(&'a Path, usize)>,
    emitted_sidecar: Option<(&'a Path, usize, fln::ContentRoot, fln::ContentRoot)>,
    emitted_olean_snapshot: Option<(&'a Path, usize, usize)>,
    steps: u64,
    system_polls: u64,
    peak_stack_depth: u64,
}

#[derive(Debug)]
enum SourceFinalValue {
    /// The pin does not print the unit result of an explicitly evaluated IO action.
    IoUnit,
    Float(fln::ClosedFloatValue),
    Nat(String),
    String(String),
    Bool(bool),
    /// A `List` of these, nested at most `MAX_SOURCE_LIST_DEPTH` deep.
    List(Vec<SourceFinalValue>),
}

#[derive(Debug)]
struct SourceEvaluationResult {
    command: usize,
    value: SourceFinalValue,
}

impl SourceFinalValue {
    const fn kind(&self) -> &'static str {
        match self {
            Self::IoUnit => "unit",
            Self::Float(fln::ClosedFloatValue::Float(_)) => "float",
            Self::Float(fln::ClosedFloatValue::Float32(_)) => "float32",
            Self::Nat(_) => "nat",
            Self::String(_) => "string",
            Self::Bool(_) => "bool",
            Self::List(_) => "list",
        }
    }

    fn json(&self) -> String {
        match self {
            Self::IoUnit => "null".to_owned(),
            Self::Float(value) => {
                let decimal = value.to_string();
                if matches!(decimal.as_str(), "NaN" | "inf" | "-inf") {
                    json_string(&decimal)
                } else {
                    decimal
                }
            }
            Self::Nat(value) => value.clone(),
            Self::String(value) => json_string(value),
            Self::Bool(value) => value.to_string(),
            Self::List(items) => format!(
                "[{}]",
                items.iter().map(Self::json).collect::<Vec<_>>().join(",")
            ),
        }
    }
}

/// The pin's `String.quote` (`Init/Data/Repr.lean:400`), which `#eval` prints a `String` with:
/// each character through `Char.quoteCore` with `inString := true`. `\n`, `\t`, `\\` and `"`
/// take a backslash escape; any other character up to U+001F, and U+007F, is `\x` and two
/// lowercase hex digits; everything else, non-ASCII included, is written as itself. Rust's
/// `{:?}` differs on `\r`, `\0`, the other control characters and some non-ASCII characters.
fn lean_string_quote(text: &str) -> String {
    let mut quoted = String::with_capacity(text.len() + 2);
    quoted.push('"');
    for character in text.chars() {
        match character {
            '\n' => quoted.push_str("\\n"),
            '\t' => quoted.push_str("\\t"),
            '\\' => quoted.push_str("\\\\"),
            '"' => quoted.push_str("\\\""),
            control if u32::from(control) <= 31 || control == '\x7f' => {
                quoted.push_str(&format!("\\x{:02x}", u32::from(control)));
            }
            other => quoted.push(other),
        }
    }
    quoted.push('"');
    quoted
}

/// The pin's `#eval` prints a `List` through `List.repr`, a fill layout at width 120: flat when
/// the whole rendering fits in 120 columns (measured at 118 through 122), wrapped otherwise.
/// Only the flat layout is implemented, so a wider list is refused rather than printed in a
/// layout the pin would not use.
const LEAN_EVAL_LIST_WIDTH: usize = 120;

impl std::fmt::Display for SourceFinalValue {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::IoUnit => formatter.write_str("()"),
            Self::Float(value) => write!(formatter, "{value}"),
            Self::Nat(value) => write!(formatter, "{value}"),
            Self::String(value) => formatter.write_str(&lean_string_quote(value)),
            Self::Bool(value) => write!(formatter, "{value}"),
            // `List.repr`'s flat layout: `[a, b, c]`.
            Self::List(items) => {
                formatter.write_str("[")?;
                for (index, item) in items.iter().enumerate() {
                    if index > 0 {
                        formatter.write_str(", ")?;
                    }
                    write!(formatter, "{item}")?;
                }
                formatter.write_str("]")
            }
        }
    }
}

fn render_source_success(
    result: SourceSuccess<'_>,
    presentation: SourcePresentation,
) -> MultiplexerOutput {
    if matches!(presentation, SourcePresentation::Lean) {
        return render_lean_evaluation_results(&result.evaluation_results);
    }
    let json = presentation.json();
    let evaluation_results_json = format!(
        "[{}]",
        result
            .evaluation_results
            .iter()
            .map(|evaluation| {
                format!(
                    "{{\"command\":{},\"kind\":{},\"value\":{}}}",
                    evaluation.command,
                    json_string(evaluation.value.kind()),
                    evaluation.value.json(),
                )
            })
            .collect::<Vec<_>>()
            .join(",")
    );
    let evaluation_results_human = if result.evaluation_results.is_empty() {
        "evaluation results: none\n".to_owned()
    } else {
        let rows = result
            .evaluation_results
            .iter()
            .map(|evaluation| {
                format!(
                    "  command {} ({}): {}\n",
                    evaluation.command,
                    evaluation.value.kind(),
                    evaluation.value,
                )
            })
            .collect::<String>();
        format!("evaluation results:\n{rows}")
    };
    let emitted_flbc_json = result.emitted_flbc.map_or_else(
        || "null".to_owned(),
        |(path, bytes)| {
            format!(
                "{{\"path\":{},\"bytes\":{bytes}}}",
                json_string(&path.to_string_lossy())
            )
        },
    );
    let emitted_sidecar_json = result.emitted_sidecar.map_or_else(
        || "null".to_owned(),
        |(path, bytes, closure_root, product_root)| {
            format!(
                concat!(
                    "{{\"path\":{},\"bytes\":{},\"mode\":\"sound\",",
                    "\"profile\":\"standard\",\"closureRoot\":{},",
                    "\"productRoot\":{}}}"
                ),
                json_string(&path.to_string_lossy()),
                bytes,
                json_string(&root_hex(closure_root)),
                json_string(&root_hex(product_root)),
            )
        },
    );
    let emitted_olean_snapshot_json = result.emitted_olean_snapshot.map_or_else(
        || "null".to_owned(),
        |(path, bytes, constants)| {
            format!(
                "{{\"path\":{},\"bytes\":{bytes},\"constants\":{constants},\"module\":false}}",
                json_string(&path.to_string_lossy())
            )
        },
    );
    let stdout = if json {
        format!(
            concat!(
                "{{\"schema\":{},\"outcome\":\"complete\",\"authority\":true,",
                "\"commands\":{},\"definitions\":{},\"evaluations\":{},",
                "\"evaluationResults\":{},",
                "\"sourceBytes\":{},\"finalKind\":{},\"finalValue\":{},",
                "\"flbcBytes\":{},\"emittedFlbc\":{},\"emittedSidecar\":{},",
                "\"emittedOleanSnapshot\":{},",
                "\"baseLogicalRoot\":{},\"resultLogicalRoot\":{},",
                "\"checker\":{{\"admissions\":{},\"finalSchema\":{},",
                "\"finalGround\":{}}},",
                "\"finalExecution\":{{\"steps\":{},\"systemPolls\":{},",
                "\"peakStackDepth\":{}}}}}\n"
            ),
            json_string(SOURCE_RUN_SCHEMA),
            result.commands,
            result.definitions,
            result.evaluations,
            evaluation_results_json,
            result.source_bytes,
            json_string(result.final_value.kind()),
            result.final_value.json(),
            result.flbc_bytes,
            emitted_flbc_json,
            emitted_sidecar_json,
            emitted_olean_snapshot_json,
            json_string(result.base_root),
            json_string(result.result_root),
            result.checked_admissions,
            json_string(result.checker_schema),
            json_string(result.checker_ground),
            result.steps,
            result.system_polls,
            result.peak_stack_depth,
        )
    } else {
        let emitted_flbc = result
            .emitted_flbc
            .map_or_else(String::new, |(path, bytes)| {
                format!("emitted FLBC: {bytes} bytes to {}\n", path.display())
            });
        let emitted_sidecar = result.emitted_sidecar.map_or_else(
            String::new,
            |(path, bytes, closure_root, product_root)| {
                format!(
                    concat!(
                        "emitted sidecar: {} bytes to {}\n",
                        "closure root: {}\n",
                        "product root: {}\n"
                    ),
                    bytes,
                    path.display(),
                    root_hex(closure_root),
                    root_hex(product_root),
                )
            },
        );
        let emitted_olean_snapshot = result.emitted_olean_snapshot.map_or_else(
            String::new,
            |(path, bytes, constants)| {
                format!(
                    "emitted standalone .olean snapshot: {bytes} bytes, {constants} constants to {}\n",
                    path.display()
                )
            },
        );
        format!(
            concat!(
                "native source batch: complete\n",
                "commands: {}\n",
                "definitions: {}\n",
                "evaluations: {}\n",
                "{}",
                "final value: {}\n",
                "source bytes: {}\n",
                "canonical FLBC bytes: {} total\n",
                "{}",
                "{}",
                "{}",
                "base logical root: {}\n",
                "result logical root: {}\n",
                "independent checker: {} admissions agreed; final {} ({})\n",
                "final execution: {} steps, {} system polls, peak stack {}\n"
            ),
            result.commands,
            result.definitions,
            result.evaluations,
            evaluation_results_human,
            result.final_value,
            result.source_bytes,
            result.flbc_bytes,
            emitted_flbc,
            emitted_sidecar,
            emitted_olean_snapshot,
            result.base_root,
            result.result_root,
            result.checked_admissions,
            result.checker_schema,
            result.checker_ground,
            result.steps,
            result.system_polls,
            result.peak_stack_depth,
        )
    };
    MultiplexerOutput::success(stdout)
}

fn render_lean_evaluation_results(
    evaluation_results: &[SourceEvaluationResult],
) -> MultiplexerOutput {
    let mut stdout = String::new();
    for evaluation in evaluation_results {
        match lean_evaluation_line(evaluation.command, &evaluation.value) {
            Ok(line) => stdout.push_str(&line),
            Err(refused) => return refused,
        }
    }
    MultiplexerOutput::success(stdout)
}

/// One `#eval` line as the pin's `lean` prints it, newline included, or the typed refusal for
/// a `List` wider than `LEAN_EVAL_LIST_WIDTH`, whose wrapped layout is not implemented.
fn lean_evaluation_line(
    command: usize,
    value: &SourceFinalValue,
) -> Result<String, MultiplexerOutput> {
    if matches!(value, SourceFinalValue::IoUnit) {
        return Ok(String::new());
    }
    let line = value.to_string();
    if matches!(value, SourceFinalValue::List(_)) && line.chars().count() > LEAN_EVAL_LIST_WIDTH {
        return Err(source_failure(
            "capability",
            &format!(
                "evaluation command {command} printed a List wider than {LEAN_EVAL_LIST_WIDTH} \
                 columns; the pin wraps it with List.repr's fill layout, which is not implemented"
            ),
            false,
            SourcePresentation::Lean,
            CAPABILITY_NOT_IMPLEMENTED_EXIT,
        ));
    }
    Ok(format!("{line}\n"))
}

fn render_lean_source_check_line(
    checked: &fln::SourceCheck,
    observations: fln::SourceCommandObservation<'_>,
    printer: &mut fln::pretty::Printer<'_>,
) -> Result<String, MultiplexerOutput> {
    let Some(term) = checked.parsed.query_term_normalized() else {
        return Err(source_failure(
            "internal-fault",
            "completed source check did not retain its query term",
            false,
            SourcePresentation::Lean,
            4,
        ));
    };
    let term = term.trim_ascii();
    if term.is_empty() {
        return Err(source_failure(
            "internal-fault",
            "completed source check retained an empty query term",
            false,
            SourcePresentation::Lean,
            4,
        ));
    }
    let kind = checked
        .parsed
        .syntax()
        .kind()
        .map(fln::Name::to_display_string);
    let unprintable = |what: &str| {
        source_failure(
            "capability",
            &format!("#check cannot print {what} the way the pin does"),
            false,
            SourcePresentation::Lean,
            CAPABILITY_NOT_IMPLEMENTED_EXIT,
        )
    };
    // The candidate is closed over the section variables its term uses; the pin prints the
    // term with them free, so their binders are entered first.
    let opened = match &checked.declaration {
        fln::Declaration::Defn(definition) => Some(
            printer
                .open_query_variables(
                    checked.scope.variables.declared(),
                    &checked.section_variables,
                    checked.query_metavariables,
                    &definition.value,
                    &checked.checked_type,
                )
                .map_err(|fln::pretty::Unsupported(what)| unprintable(what))?,
        ),
        _ => None,
    };
    // `#synth C` prints the instance it found and nothing else (`logInfo val`), and `#reduce e`
    // its normal form (`logInfoAt tk e`).
    if matches!(
        kind.as_deref(),
        Some("Lean.Parser.Command.synth" | "Lean.reduceCmd")
    ) {
        let Some((value, _)) = &opened else {
            return Err(source_failure(
                "internal-fault",
                "a #synth query did not produce a definition candidate",
                false,
                SourcePresentation::Lean,
                4,
            ));
        };
        return match printer.expr(value, 0) {
            Ok(line) => Ok(format!("{line}\n")),
            Err(fln::pretty::Unsupported(what)) => Err(source_failure(
                "capability",
                &format!("#synth cannot print {what} the way the pin does"),
                false,
                SourcePresentation::Lean,
                CAPABILITY_NOT_IMPLEMENTED_EXIT,
            )),
        };
    }
    if let Some(form) = kind
        .as_deref()
        .and_then(|kind| kind.strip_prefix("Lean.Parser.Command."))
        .filter(|form| matches!(*form, "print" | "printSig" | "printAxioms" | "printEqns"))
    {
        return render_lean_print(form, checked, observations, printer);
    }
    // `#check c` for an identifier naming a constant prints its signature
    // (`delabConstWithSignature`); any other term, a notation's use among them, prints as
    // `term : type`.
    let constant = match &opened {
        Some((value, _)) if checked.parsed.query_is_identifier() => match value.node() {
            fln::ExprNode::Const { name, .. } => observations
                .constant_type(name)
                .map(|type_| (name.clone(), type_.clone())),
            _ => None,
        },
        _ => None,
    };
    let rendered = match (&constant, &opened) {
        (Some((name, type_)), _) => printer.signature(name, type_),
        // The pin prints the elaborated term, not its source spelling.
        // The pin lays out the whole `e : type` line at its width, so the two are composed
        // before rendering.
        (None, Some((value, type_))) => printer.typed(value, type_),
        (None, None) => printer.typed_text(term, &checked.checked_type),
    };
    match rendered {
        Ok(line) => Ok(format!("{line}\n")),
        Err(fln::pretty::Unsupported(what)) => Err(unprintable(what)),
    }
}

/// `#print` (vendored `Lean/Elab/Print.lean`). `#print "text"` prints the text. `#print c` and
/// `#print sig c` handle local constants and imported definitions in legacy files.
/// `#print axioms c` prints the axioms `c` reaches. `#print equations` is refused.
fn render_lean_print(
    form: &str,
    checked: &fln::SourceCheck,
    observations: fln::SourceCommandObservation<'_>,
    printer: &mut fln::pretty::Printer<'_>,
) -> Result<String, MultiplexerOutput> {
    let refuse = |what: &str| {
        Err(source_failure(
            "capability",
            &format!("#print cannot print {what} the way the pin does"),
            false,
            SourcePresentation::Lean,
            CAPABILITY_NOT_IMPLEMENTED_EXIT,
        ))
    };
    let fln::Declaration::Defn(definition) = &checked.declaration else {
        return Err(source_failure(
            "internal-fault",
            "a #print query did not produce a definition candidate",
            false,
            SourcePresentation::Lean,
            4,
        ));
    };
    if form == "printEqns" {
        return refuse("equation theorems");
    }
    if let fln::ExprNode::Lit {
        literal: fln::Literal::Str(text),
    } = definition.value.node()
    {
        // `logInfoAt tk s.getString`; a message ends with a newline.
        return if form == "print" {
            Ok(if text.ends_with('\n') {
                text.clone()
            } else {
                format!("{text}\n")
            })
        } else {
            refuse("a string")
        };
    }
    let fln::ExprNode::Const { name, .. } = definition.value.node() else {
        return refuse("a term that is not a constant");
    };
    let printed = if form == "printAxioms" {
        printer.print_axioms(name)
    } else if observations.is_local_constant(name) {
        printer.print_constant(name, form == "printSig")
    } else {
        printer.print_imported_definition(name, form == "printSig")
    };
    match printed {
        Ok(text) => Ok(format!("{text}\n")),
        Err(fln::pretty::Unsupported(what)) => refuse(what),
    }
}

fn source_uses_mixed_lean_commands(source: &[u8]) -> bool {
    // Every source stream can include admission-only commands. Use the common
    // adapter even without #check so a structure/theorem-only file is silent.
    fln::partition_source_module(source).is_ok()
}

fn source_execution_exit_failure<'a>(
    command_index: usize,
    execution: impl Into<fln::SourceEvaluationObservation<'a>>,
    presentation: SourcePresentation,
) -> Option<MultiplexerOutput> {
    let execution = execution.into();
    match execution.exit() {
        fln::VmExit::Returned(_) => source_evaluation::check(execution)
            .err()
            .map(|error| error.failure(command_index, presentation)),
        fln::VmExit::Panicked { message, usage } => Some(source_terminal(
            "program-panic",
            &format!("source command {command_index} panicked: {message}"),
            usage.steps,
            usage.system_polls,
            usage.peak_stack_depth,
            presentation,
        )),
        fln::VmExit::Refused { refusal, usage } => Some(source_terminal(
            "vm-refusal",
            &format!("source command {command_index} was refused: {refusal}"),
            usage.steps,
            usage.system_polls,
            usage.peak_stack_depth,
            presentation,
        )),
    }
}

fn render_lean_source_module_commands(
    completed: &fln::SourceModuleCommandBatchExecution,
) -> MultiplexerOutput {
    if completed.dependency_prefix.is_none()
        && !completed.dependency_execution_command_indices.is_empty()
    {
        return source_failure(
            "internal-fault",
            "dependency source execution indices existed without a retained prefix",
            false,
            SourcePresentation::Lean,
            4,
        );
    }
    if let Some(prefix) = &completed.dependency_prefix {
        if completed.dependency_execution_command_indices.len() != prefix.executions.len() {
            return source_failure(
                "internal-fault",
                "dependency source execution index table did not cover every execution",
                false,
                SourcePresentation::Lean,
                4,
            );
        }
        let mut previous_command = None;
        for (command_index, execution) in completed
            .dependency_execution_command_indices
            .iter()
            .copied()
            .zip(&prefix.executions)
        {
            if command_index >= completed.dependency_command_count
                || previous_command.is_some_and(|previous| previous >= command_index)
            {
                return source_failure(
                    "internal-fault",
                    "dependency source execution command indices were not strictly increasing in range",
                    false,
                    SourcePresentation::Lean,
                    4,
                );
            }
            previous_command = Some(command_index);
            if let Some(failure) =
                source_execution_exit_failure(command_index, execution, SourcePresentation::Lean)
            {
                return failure;
            }
        }
    }
    render_lean_source_commands(&completed.entry, WarningSink::Unreachable)
}

/// One message as the pin's `GuardMsgs.messageToString` renders it without positions: the
/// severity, a space unless the text starts a new line, and a final line break.
fn guard_message(severity: &str, text: &str) -> String {
    let mut message = format!("{severity}:");
    if !text.starts_with('\n') {
        message.push(' ');
    }
    message.push_str(text);
    if !message.ends_with('\n') {
        message.push('\n');
    }
    message
}

fn io_guard_refusal(command_index: usize) -> MultiplexerOutput {
    source_failure(
        "capability",
        &format!(
            "evaluation command {command_index}: `#guard_msgs` over an IO \
             action requires a retained isolated command-output transcript"
        ),
        false,
        SourcePresentation::Lean,
        CAPABILITY_NOT_IMPLEMENTED_EXIT,
    )
}

/// Where a rendering sends a command's warning that no `#guard_msgs` collects. A guarded
/// command's warning is always judged with its other messages.
#[derive(Debug, Clone, Copy)]
pub(crate) enum WarningSink<'a> {
    /// The entry file's: printed as the pin prints it, `FILE:LINE:COL: warning: MESSAGE`, with
    /// `file` as the command line named it (`<stdin>` for standard input).
    Print { file: &'a str, source: &'a [u8] },
    /// An imported module's, or a rendering that only judges guards: the pin compiled the
    /// module on its own and prints nothing of it here.
    Discard,
    /// A world without `Lean.Name` and `sorryAx`, where no warning can arise; one that does is
    /// an internal fault, never dropped.
    Unreachable,
}

/// Send one warning to its guard's messages or to `sink`.
fn emit_lean_warning(
    warning: &fln::SourceWarning,
    sink: WarningSink<'_>,
    guarded: &mut guard_messages::Guards<'_>,
    stdout: &mut String,
) -> Result<(), MultiplexerOutput> {
    if warning.severity == fln::SourceSeverity::Error {
        // The engine logs an error only for a command whose guard checks errors.
        let judged = guarded
            .get_mut(&warning.command_index)
            .is_some_and(|guard| guard.error(&warning.message));
        return match judged {
            true => Ok(()),
            false => Err(source_failure(
                "internal-fault",
                "a source error was logged outside a guard that checks errors",
                false,
                SourcePresentation::Lean,
                4,
            )),
        };
    }
    if let fln::SourceSeverity::CommandError(tag) = warning.severity {
        return match sink {
            WarningSink::Print { file, source } => {
                let mut clamped = warning.at.0.min(source.len());
                while clamped > 0 && source_position_at(source, clamped).is_none() {
                    clamped -= 1;
                }
                let Some(position) = source_position_at(source, clamped) else {
                    return Err(source_failure(
                        "internal-fault",
                        "a source diagnostic's offset is not a character position of its file",
                        false,
                        SourcePresentation::Lean,
                        4,
                    ));
                };
                let message = BoundedText::new(warning.message.clone());
                stdout.push_str(&format!(
                    "{file}:{}:{}: {tag}: {}{}\n",
                    position.line,
                    position.column,
                    message.text(),
                    if message.truncated() {
                        " [detail truncated]"
                    } else {
                        ""
                    },
                ));
                Ok(())
            }
            WarningSink::Discard => Ok(()),
            WarningSink::Unreachable => Err(source_failure(
                "internal-fault",
                "a source command error arose where no diagnostic can",
                false,
                SourcePresentation::Lean,
                4,
            )),
        };
    }
    if let Some(guard) = guarded.get_mut(&warning.command_index)
        && guard.warning(&warning.message)
    {
        return Ok(());
    }
    match sink {
        WarningSink::Print { file, source } => {
            let Some(position) = source_position_at(source, warning.at.0) else {
                return Err(source_failure(
                    "internal-fault",
                    "a source warning's offset is not a character position of its file",
                    false,
                    SourcePresentation::Lean,
                    4,
                ));
            };
            stdout.push_str(&format!(
                "{file}:{}:{}: warning: {}\n",
                position.line, position.column, warning.message
            ));
            Ok(())
        }
        WarningSink::Discard => Ok(()),
        WarningSink::Unreachable => Err(source_failure(
            "internal-fault",
            "a source warning arose where no warning can",
            false,
            SourcePresentation::Lean,
            4,
        )),
    }
}

fn render_lean_source_commands(
    completed: &fln::SourceCommandBatchExecution,
    sink: WarningSink<'_>,
) -> MultiplexerOutput {
    render_lean_source_observation(completed.observation(), sink)
}

fn source_observation_failure(
    completed: fln::SourceCommandObservation<'_>,
    sink: WarningSink<'_>,
    command: usize,
    mut failure: MultiplexerOutput,
) -> MultiplexerOutput {
    let prefix = render_lean_source_observation(completed.before_command(command), sink);
    if prefix.exit_code != 0 {
        return prefix;
    }
    if prefix
        .stdout
        .len()
        .checked_add(failure.stdout.len())
        .is_none_or(|bytes| bytes > 16 * 1024 * 1024)
        || failure.stdout.try_reserve(prefix.stdout.len()).is_err()
    {
        return source_failure(
            "resource",
            "could not retain the bounded source output prefix",
            false,
            SourcePresentation::Lean,
            3,
        );
    }
    failure.stdout.insert_str(0, &prefix.stdout);
    failure
}

fn render_lean_source_observation(
    completed: fln::SourceCommandObservation<'_>,
    sink: WarningSink<'_>,
) -> MultiplexerOutput {
    if completed.execution_command_indices.len() != completed.executions().len() {
        return source_failure(
            "internal-fault",
            "mixed source execution index table did not cover every execution",
            false,
            SourcePresentation::Lean,
            4,
        );
    }
    let mut previous_execution_command = None;
    for (command_index, execution) in completed
        .execution_command_indices
        .iter()
        .copied()
        .zip(completed.executions())
    {
        if command_index >= completed.command_count
            || previous_execution_command.is_some_and(|previous| previous >= command_index)
        {
            return source_failure(
                "internal-fault",
                "mixed source execution command indices were not strictly increasing in range",
                false,
                SourcePresentation::Lean,
                4,
            );
        }
        previous_execution_command = Some(command_index);
        if let Some(mut failure) =
            source_execution_exit_failure(command_index, execution, SourcePresentation::Lean)
        {
            let prefix =
                render_lean_source_observation(completed.before_command(command_index), sink);
            if prefix.exit_code != 0 && !(prefix.exit_code == 1 && prefix.stderr.is_empty()) {
                return prefix;
            }
            failure.stdout = prefix.stdout;
            // A guarded command owns all of its captured messages. In
            // particular an exception cannot leak its unchecked inner output.
            if !completed
                .guards
                .iter()
                .any(|guard| guard.command_index == command_index)
            {
                let mut budget = source_evaluation::FormattedOutputBudget::new(16 * 1024 * 1024);
                let mut output = String::new();
                if !failure.stdout.is_empty()
                    && let Err(error) = budget.append(&failure.stdout, &mut output, None)
                {
                    return error.failure(command_index, SourcePresentation::Lean);
                }
                let capture = execution
                    .evaluation_output()
                    .filter(|text| !text.is_empty())
                    .map(Ok)
                    .or_else(|| {
                        execution
                            .captured_stdout()
                            .filter(|bytes| !bytes.is_empty())
                            .map(std::str::from_utf8)
                    });
                if let Some(capture) = capture {
                    let text = match capture {
                        Ok(text) => text,
                        Err(_) => {
                            return source_failure(
                                "internal-fault",
                                "an evaluation's captured output was not UTF-8",
                                false,
                                SourcePresentation::Lean,
                                4,
                            );
                        }
                    };
                    if let Err(error) = budget.append(text, &mut output, None) {
                        return error.failure(command_index, SourcePresentation::Lean);
                    }
                }
                failure.stdout = output;
            }
            return failure;
        }
    }

    let mut stdout = String::new();
    let mut formatted_output = source_evaluation::FormattedOutputBudget::new(16 * 1024 * 1024);
    let mut previous_output_command = None;
    let mut evaluation_output_position = 0_usize;
    let mut check_output_position = 0_usize;
    // `#guard_msgs` (bead `fln-guard-msgs-lls1`): a guarded command's messages are collected
    // as the pin's `messageToString` renders them and judged below, never printed.
    // Each guard's messages, and whether a `#check` rendering is among them.
    let mut guarded = guard_messages::Guards::new();
    for guard in completed.guards {
        if guard.command_index >= completed.command_count
            || guarded.contains_key(&guard.command_index)
        {
            return source_failure(
                "internal-fault",
                "duplicate or out-of-range message guard",
                false,
                SourcePresentation::Lean,
                4,
            );
        }
        // Defensive checks for callers retaining or constructing public batches.
        if guard.spec.positions
            || guard
                .spec
                .action(fln_parse::command_scope::guard_spec::Severity::Error)
                == fln_parse::command_scope::guard_spec::Action::Drop
        {
            return source_failure(
                "capability",
                "message positions and dropping error messages are not implemented",
                false,
                SourcePresentation::Lean,
                CAPABILITY_NOT_IMPLEMENTED_EXIT,
            );
        }
        guarded.insert(
            guard.command_index,
            guard_messages::Buffer::new(&guard.spec),
        );
    }
    let messages = match goal_traces::ordered(completed) {
        Ok(messages) => messages,
        Err(failure) => return failure,
    };
    let mut messages = messages.iter().peekable();
    for output in completed.outputs {
        let command_index = match output {
            fln::SourceCommandOutput::Evaluation { command_index, .. }
            | fln::SourceCommandOutput::Check { command_index, .. }
            | fln::SourceCommandOutput::Example { command_index, .. } => *command_index,
        };
        // A command's linter warnings follow its output; they go out with the next output's
        // messages, or after the last output.
        while let Some(message) = messages.next_if(|message| {
            message.command() < command_index
                || (message.command() == command_index && !message.follows_output())
        }) {
            if let Err(failure) =
                message.emit(sink, &mut guarded, &mut stdout, &mut formatted_output)
            {
                return failure;
            }
        }
        if command_index >= completed.command_count
            || previous_output_command.is_some_and(|previous| previous >= command_index)
        {
            return source_failure(
                "internal-fault",
                "mixed source output command indices were not strictly increasing in range",
                false,
                SourcePresentation::Lean,
                4,
            );
        }
        previous_output_command = Some(command_index);
        match output {
            fln::SourceCommandOutput::Evaluation {
                execution_index, ..
            } => {
                let Some(execution) = completed.execution(*execution_index) else {
                    return source_failure(
                        "internal-fault",
                        "mixed source evaluation index escaped the execution table",
                        false,
                        SourcePresentation::Lean,
                        4,
                    );
                };
                if completed
                    .execution_command_indices
                    .get(*execution_index)
                    .copied()
                    != Some(command_index)
                    || completed
                        .evaluation_indices
                        .get(evaluation_output_position)
                        .copied()
                        != Some(*execution_index)
                {
                    return source_failure(
                        "internal-fault",
                        "mixed source evaluation output disagreed with its command index",
                        false,
                        SourcePresentation::Lean,
                        4,
                    );
                }
                evaluation_output_position += 1;
                let captured = execution.captured_stdout();
                // Raw retained batches have no isolated effect transcript.
                // A formatted IO value alone cannot authorize guard messages.
                // The pin also logs ordered stdout, stderr, and native diagnostics
                // ahead of the result. An uncaptured action was already written
                // while it ran, so it cannot be guarded here.
                if guarded.contains_key(&command_index)
                    && captured.is_none()
                    && execution.evaluation_output().is_none()
                    && matches!(
                        execution.evaluation_presentation(),
                        Some(
                            fln::EvaluationResultPresentation::IoFormat { .. }
                                | fln::EvaluationResultPresentation::IoExpr { .. }
                                | fln::EvaluationResultPresentation::IoUnit
                        )
                    )
                {
                    return io_guard_refusal(command_index);
                }
                let owned_capture_text: String;
                let text = if let Some(text) = execution
                    .evaluation_output()
                    .filter(|text| !text.is_empty())
                {
                    Some(text)
                } else if let Some(bytes) = captured.filter(|bytes| !bytes.is_empty()) {
                    let Ok(decoded) = std::str::from_utf8(bytes) else {
                        return source_failure(
                            "internal-fault",
                            "an evaluation's captured output was not UTF-8",
                            false,
                            SourcePresentation::Lean,
                            4,
                        );
                    };
                    owned_capture_text = decoded.to_string();
                    Some(owned_capture_text.as_str())
                } else {
                    None
                };
                if let Some(text) = text {
                    let mut discarded = Vec::new();
                    let messages = match guarded.get_mut(&command_index) {
                        Some(guard) => guard.evaluation_target(&mut discarded),
                        None => None,
                    };
                    if let Err(error) = formatted_output.append(text, &mut stdout, messages) {
                        return error.failure(command_index, SourcePresentation::Lean);
                    }
                }
                let formatted = match source_evaluation::formatted(execution) {
                    Ok(formatted) => formatted,
                    Err(error) => {
                        let mut failed = error.failure(command_index, SourcePresentation::Lean);
                        // A captured action that then raised keeps what was printed before it,
                        // its own output included, as the pin's earlier messages stay printed.
                        if !guarded.contains_key(&command_index)
                            && let Some(text) = text
                        {
                            let mut budget =
                                source_evaluation::FormattedOutputBudget::new(16 * 1024 * 1024);
                            if let Err(error) = budget.append(text, &mut failed.stdout, None) {
                                return error.failure(command_index, SourcePresentation::Lean);
                            }
                        }
                        return source_observation_failure(completed, sink, command_index, failed);
                    }
                };
                match formatted {
                    Some(source_evaluation::PresentedEvaluation::Text(text)) => {
                        // Repr/ToString already constructed the pure or IO result
                        // Format. Apply the same bounded exact-text presentation.
                        let mut discarded = Vec::new();
                        let messages = match guarded.get_mut(&command_index) {
                            Some(guard) => guard.evaluation_target(&mut discarded),
                            None => None,
                        };
                        if let Err(error) = formatted_output.append(&text, &mut stdout, messages) {
                            return error.failure(command_index, SourcePresentation::Lean);
                        }
                        continue;
                    }
                    Some(source_evaluation::PresentedEvaluation::IoUnit) => continue,
                    None => {}
                }
                let value = match source_evaluation::value(execution) {
                    Ok(Some(value)) => value,
                    Ok(None) => {
                        return source_failure(
                            "capability",
                            &format!(
                                "evaluation command {command_index} did not produce a closed Nat, String, or Bool value"
                            ),
                            false,
                            SourcePresentation::Lean,
                            CAPABILITY_NOT_IMPLEMENTED_EXIT,
                        );
                    }
                    Err(error) => return error.failure(command_index, SourcePresentation::Lean),
                };
                if let Some(guard) = guarded.get_mut(&command_index) {
                    // PreferRaw projects IO Unit without a formatted result.
                    // A retained isolated transcript or lean capture authorizes
                    // judging silent Unit; Unit contributes no separate message.
                    if matches!(value, SourceFinalValue::IoUnit) {
                        if execution.evaluation_output().is_none() && captured.is_none() {
                            return io_guard_refusal(command_index);
                        }
                        continue;
                    }
                    let line = match lean_evaluation_line(command_index, &value) {
                        Ok(line) => match execution
                            .render_scalar_with_eval_type(line.trim_end_matches('\n'))
                        {
                            Ok(Some(typed)) => format!("{typed}\n"),
                            Ok(None) => line,
                            Err(error) => {
                                return source_evaluation::Error::Format(error)
                                    .failure(command_index, SourcePresentation::Lean);
                            }
                        },
                        Err(refused) => return refused,
                    };
                    guard.info(&line, false, &mut stdout);
                    continue;
                }
                let line = match lean_evaluation_line(command_index, &value) {
                    Ok(line) => {
                        match execution.render_scalar_with_eval_type(line.trim_end_matches('\n')) {
                            Ok(Some(typed)) => format!("{typed}\n"),
                            Ok(None) => line,
                            Err(error) => {
                                return source_evaluation::Error::Format(error)
                                    .failure(command_index, SourcePresentation::Lean);
                            }
                        }
                    }
                    Err(refused) => return refused,
                };
                stdout.push_str(&line);
            }
            fln::SourceCommandOutput::Check { check_index, .. }
            | fln::SourceCommandOutput::Example { check_index, .. } => {
                if *check_index != check_output_position {
                    return source_failure(
                        "internal-fault",
                        "mixed source check outputs did not cover the check table in order",
                        false,
                        SourcePresentation::Lean,
                        4,
                    );
                }
                let Some(check) = completed.checks.get(*check_index) else {
                    return source_failure(
                        "internal-fault",
                        "mixed source check index escaped the check table",
                        false,
                        SourcePresentation::Lean,
                        4,
                    );
                };
                check_output_position += 1;
                if matches!(output, fln::SourceCommandOutput::Example { .. }) {
                    if check.parsed.kind() != fln::SourceCommandKind::Example {
                        return source_failure(
                            "internal-fault",
                            "silent example did not refer to an example candidate",
                            false,
                            SourcePresentation::Lean,
                            4,
                        );
                    }
                    continue;
                }
                let line = match render_lean_source_check_line(
                    check,
                    completed,
                    // The scope at the `#check`, not at the end of the file: its namespace and
                    // `open`s decide how a constant is named.
                    &mut completed.printer_for(check),
                ) {
                    Ok(line) => line,
                    Err(error) => {
                        return source_observation_failure(completed, sink, command_index, error);
                    }
                };
                // A guarded `#check` contributes the line this door prints for it.
                if let Some(guard) = guarded.get_mut(&command_index) {
                    guard.info(&line, true, &mut stdout);
                    continue;
                }
                stdout.push_str(&line);
            }
        }
    }
    for message in messages {
        if let Err(failure) = message.emit(sink, &mut guarded, &mut stdout, &mut formatted_output) {
            return failure;
        }
    }
    // The pin sorts individual messages before joining and trimming, then applies the
    // selected whitespace and substring policy. No policy changes execution authority.
    for guard in completed.guards {
        let Some(messages) = guarded.remove(&guard.command_index) else {
            return source_failure(
                "internal-fault",
                "message guard lost its collector",
                false,
                SourcePresentation::Lean,
                4,
            );
        };
        // Literal traces are exact; goal displays retain their printer uncertainty.
        // An expected trace without a checked producer may name an unsupported trace
        // class, so its mismatch remains a non-answer. Expected errors do too: this
        // engine may word the error otherwise, or accept the command the pin rejects.
        let from_check = messages.from_check
            || guard.expected.lines().any(|line| {
                let line = line.trim_start();
                (line.starts_with("trace:") && !messages.has_trace) || line.starts_with("error:")
            });
        let produced = guard.spec.combine(messages.checked);
        if !guard.spec.matches(&guard.expected, &produced) {
            let feedback = if guard.diff {
                guard_messages::diff_lines(&guard.expected, &produced)
            } else {
                produced.clone()
            };
            let feedback = feedback.trim_end_matches('\n');
            // This door's `#check` line is the pin's on the shapes measured, but its pretty
            // printer is not proven equal to the pin's in general: a mismatch there may be
            // this rendering, so it is a non-answer, never a rejection.
            if from_check {
                return source_observation_failure(
                    completed,
                    sink,
                    guard.command_index,
                    source_failure(
                        "capability",
                        &format!(
                            "command {}: `#guard_msgs` over `#check`, a raw goal trace or an expected error produced a \
                         message that differs from the docstring, and this door's goal/`#check`/error rendering \
                         is not proven to be the pin's:\n\n{feedback}",
                            guard.command_index
                        ),
                        false,
                        SourcePresentation::Lean,
                        CAPABILITY_NOT_IMPLEMENTED_EXIT,
                    ),
                );
            }
            return source_observation_failure(
                completed,
                sink,
                guard.command_index,
                source_failure(
                    "guard-msgs",
                    &format!(
                        "command {}: ❌️ Docstring on `#guard_msgs` does not match generated \
                     message:\n\n{feedback}",
                        guard.command_index
                    ),
                    false,
                    SourcePresentation::Lean,
                    1,
                ),
            );
        }
    }
    if evaluation_output_position != completed.evaluation_indices.len() {
        return source_failure(
            "internal-fault",
            "mixed source evaluation index had no output row",
            false,
            SourcePresentation::Lean,
            4,
        );
    }
    if check_output_position != completed.checks.len() {
        return source_failure(
            "internal-fault",
            "mixed source check table had no output row",
            false,
            SourcePresentation::Lean,
            4,
        );
    }
    if completed
        .warnings
        .iter()
        .any(|warning| matches!(warning.severity, fln::SourceSeverity::CommandError(_)))
    {
        return MultiplexerOutput {
            stdout,
            stderr: String::new(),
            exit_code: 1,
        };
    }
    MultiplexerOutput::success(stdout)
}

fn source_failure(
    class: &'static str,
    detail: &str,
    authority: bool,
    presentation: SourcePresentation,
    exit_code: u8,
) -> MultiplexerOutput {
    let detail = BoundedText::new(detail.to_owned());
    let stderr = if presentation.json() {
        format!(
            concat!(
                "{{\"schema\":{},\"outcome\":\"error\",\"authority\":{},",
                "\"class\":{},\"detail\":{},\"detailTruncated\":{}}}\n"
            ),
            json_string(SOURCE_RUN_SCHEMA),
            authority,
            json_string(class),
            json_string(detail.text()),
            detail.truncated(),
        )
    } else if matches!(presentation, SourcePresentation::Lean) {
        let truncation = if detail.truncated() {
            format!("\n[detail truncated after {} bytes]", BoundedText::LIMIT)
        } else {
            String::new()
        };
        format!("lean: {class}: {}{truncation}\n", detail.text())
    } else {
        let truncation = if detail.truncated() {
            format!("\n[detail truncated after {} bytes]", BoundedText::LIMIT)
        } else {
            String::new()
        };
        format!("fln run: {class}: {}{truncation}\n", detail.text())
    };
    MultiplexerOutput::failure(stderr, exit_code)
}

fn source_terminal(
    class: &'static str,
    detail: &str,
    steps: u64,
    system_polls: u64,
    peak_stack_depth: u64,
    presentation: SourcePresentation,
) -> MultiplexerOutput {
    let detail = format!(
        "{detail}; execution used {} steps, {} system polls, peak stack {}",
        steps, system_polls, peak_stack_depth
    );
    source_failure(class, &detail, true, presentation, 1)
}

fn execution_error_disposition(error: &fln::EngineExecutionError) -> (&'static str, bool, u8) {
    if let Some(kind) = error.eliminator_tag_error_kind() {
        return match kind {
            fln::EliminatorTagErrorKind::UnsupportedEliminator => {
                ("capability", false, CAPABILITY_NOT_IMPLEMENTED_EXIT)
            }
            fln::EliminatorTagErrorKind::Limit => ("resource", false, 3),
            fln::EliminatorTagErrorKind::Malformed => ("internal-fault", false, 4),
            fln::EliminatorTagErrorKind::Execution => ("execution", true, 1),
        };
    }
    match error {
        fln::EngineExecutionError::BatchCommand { error, .. } => execution_error_disposition(error),
        fln::EngineExecutionError::AllocationFailure { .. }
        | fln::EngineExecutionError::SourceScopeLimit { .. }
        | fln::EngineExecutionError::SourceModuleLimit { .. }
        | fln::EngineExecutionError::SourceImportLimit { .. }
        | fln::EngineExecutionError::SourceDependencyPresentationLimit { .. }
        | fln::EngineExecutionError::SourceModuleNameLimit { .. } => ("resource", false, 3),
        fln::EngineExecutionError::ImportsRequireResolver { .. }
        | fln::EngineExecutionError::DuplicateSourceModule { .. }
        | fln::EngineExecutionError::MissingSourceEntry { .. }
        | fln::EngineExecutionError::EmptySourceEntry { .. }
        | fln::EngineExecutionError::MissingSourceImports { .. }
        | fln::EngineExecutionError::UnreachableSourceModules { .. }
        | fln::EngineExecutionError::SourceModuleCycle { .. }
        | fln::EngineExecutionError::SourceModuleVisibility { .. }
        | fln::EngineExecutionError::InvalidSourceModuleName { .. } => ("module-graph", false, 1),
        fln::EngineExecutionError::Ingress(error) if error.is_resource_exhaustion() => {
            ("resource", false, 3)
        }
        fln::EngineExecutionError::Codec(error) if error.is_resource_exhaustion() => {
            ("resource", false, 3)
        }
        fln::EngineExecutionError::Lowering(error) => {
            if error.is_resource_exhaustion() {
                ("resource", false, 3)
            } else if error.is_internal_fault() {
                ("internal-fault", false, 4)
            } else {
                ("execution", true, 1)
            }
        }
        fln::EngineExecutionError::CouncilHalted { .. }
        | fln::EngineExecutionError::CouncilNoAnswer { .. } => ("inconclusive", false, 3),
        fln::EngineExecutionError::CheckerBridge { .. }
        | fln::EngineExecutionError::UnexpectedPublication { .. } => ("internal-fault", false, 4),
        fln::EngineExecutionError::NotImplemented { .. } => {
            ("capability", false, CAPABILITY_NOT_IMPLEMENTED_EXIT)
        }
        // `classify` already declares which engine errors are nonanswers
        // (options, parse/elaboration capability stops, imported-macro
        // nonanswers, resource limits, inconclusive/internal faults). Adopt
        // any nonanswer verdict; rejections keep this route's `execution` class.
        other => {
            let classified = fln::source_check::classify(other);
            if !classified.1 && classified.2 != 1 {
                classified
            } else {
                ("execution", true, 1)
            }
        }
    }
}

trait SourcePublicationFailure: std::fmt::Display {
    fn target_created(&self) -> Option<bool> {
        None
    }

    fn is_resource_exhaustion(&self) -> bool {
        false
    }
}

const fn publication_io_kind_is_resource(kind: std::io::ErrorKind) -> bool {
    matches!(
        kind,
        std::io::ErrorKind::StorageFull
            | std::io::ErrorKind::QuotaExceeded
            | std::io::ErrorKind::OutOfMemory
    )
}

impl SourcePublicationFailure for std::io::Error {
    fn is_resource_exhaustion(&self) -> bool {
        publication_io_kind_is_resource(self.kind())
    }
}

impl SourcePublicationFailure for fln::AtomicCreateError<std::convert::Infallible> {
    fn target_created(&self) -> Option<bool> {
        Some(self.target_created())
    }

    fn is_resource_exhaustion(&self) -> bool {
        self.primary_io_error_kind()
            .is_some_and(publication_io_kind_is_resource)
    }
}

fn publication_state(error: &impl SourcePublicationFailure) -> &'static str {
    match error.target_created() {
        Some(true) => {
            "the complete target already exists, but later cleanup or directory durability did not complete"
        }
        Some(false) => "the target was not created",
        None => "the injected publisher did not report whether the target was created",
    }
}

fn publication_failure_disposition(
    error: &impl SourcePublicationFailure,
) -> (&'static str, bool, u8) {
    if error.is_resource_exhaustion() {
        ("resource", false, 3)
    } else {
        ("output", true, 1)
    }
}

fn olean_write_error_disposition(error: &fln::OleanWriteError) -> (&'static str, bool, u8) {
    match error {
        fln::OleanWriteError::Budget { .. } => ("resource", false, 3),
        fln::OleanWriteError::Unsupported { .. }
        | fln::OleanWriteError::Contract { .. }
        | fln::OleanWriteError::Region(_) => ("internal-fault", false, 4),
    }
}

fn source_run_seed_engine(
    kernel_budget: fln::Budget,
    presentation: SourcePresentation,
) -> Result<fln::Engine, MultiplexerOutput> {
    static CACHED: std::sync::OnceLock<fln::Engine> = std::sync::OnceLock::new();
    if let Some(engine) = CACHED.get() {
        return Ok(engine.clone());
    }
    let admission_limits = fln::EngineAdmissionLimits::new(kernel_budget);
    let engine = match fln::Engine::with_source_seed(admission_limits) {
        Ok(fln::Outcome::Complete(engine)) => engine,
        Ok(fln::Outcome::Inconclusive(inconclusive)) => {
            return Err(source_failure(
                "inconclusive",
                &format!("{inconclusive:?}"),
                false,
                presentation,
                3,
            ));
        }
        Ok(fln::Outcome::InternalFault(fault)) => {
            return Err(source_failure(
                "internal-fault",
                &format!("{fault:?}"),
                false,
                presentation,
                4,
            ));
        }
        Err(error) => {
            // Seed admission is ordinary declaration admission. A second
            // catch-all here used to promote AllocationFailure to an
            // authoritative `seed` rejection (FL-INV-07).
            let (class, authority, exit_code) = admission_error_disposition(&error);
            return Err(source_failure(
                class,
                &error.to_string(),
                authority,
                presentation,
                exit_code,
            ));
        }
    };
    let checked = match engine.admit_auto_param_quotations(admission_limits) {
        Ok(fln::Outcome::Complete(checked)) => checked,
        Ok(fln::Outcome::Inconclusive(inconclusive)) => {
            return Err(source_failure(
                "inconclusive",
                &format!("{inconclusive:?}"),
                false,
                presentation,
                3,
            ));
        }
        Ok(fln::Outcome::InternalFault(fault)) => {
            return Err(source_failure(
                "internal-fault",
                &format!("{fault:?}"),
                false,
                presentation,
                4,
            ));
        }
        Err(error) => {
            let (class, authority, exit_code) = error.disposition();
            return Err(source_failure(
                class,
                &error.to_string(),
                authority,
                presentation,
                exit_code,
            ));
        }
    };
    let _ = CACHED.set(checked.clone());
    Ok(checked)
}

fn execute_source_bytes_with_publisher_and_presentation<P, E>(
    sources: Vec<Vec<u8>>,
    module_plan: Option<SourceModulePlan>,
    publication: SourcePublication,
    presentation: SourcePresentation,
    vm_limits: fln::VmExecutionLimits,
    publish: P,
) -> MultiplexerOutput
where
    P: FnMut(&[u8], &Path) -> Result<(), E>,
    E: SourcePublicationFailure,
{
    stdout_capture::json(presentation.json(), SOURCE_RUN_SCHEMA, || {
        execute_source_bytes_uncaptured(
            sources,
            module_plan,
            publication,
            presentation,
            vm_limits,
            publish,
        )
    })
}

fn execute_source_bytes_uncaptured<P, E>(
    sources: Vec<Vec<u8>>,
    module_plan: Option<SourceModulePlan>,
    publication: SourcePublication,
    presentation: SourcePresentation,
    vm_limits: fln::VmExecutionLimits,
    mut publish: P,
) -> MultiplexerOutput
where
    P: FnMut(&[u8], &Path) -> Result<(), E>,
    E: SourcePublicationFailure,
{
    if matches!(presentation, SourcePresentation::Lean)
        && !matches!(&publication, SourcePublication::None)
    {
        return source_failure(
            "internal-fault",
            "the native lean presentation cannot publish fln-specific artifacts",
            false,
            presentation,
            4,
        );
    }
    let (emit_flbc, emit_sidecar, emit_olean_snapshot) = match &publication {
        SourcePublication::None => (None, None, None),
        SourcePublication::LeanArtifacts { .. } => {
            return source_failure(
                "internal-fault",
                "Lean module output requires its retained import context",
                false,
                presentation,
                4,
            );
        }
        SourcePublication::Flbc { path, sidecar } => (
            Some(path.as_path()),
            sidecar
                .as_ref()
                .map(|sidecar| (sidecar.path.as_path(), sidecar.toolchain_image.as_deref())),
            None,
        ),
        SourcePublication::OleanSnapshot { path } => (None, None, Some(path.as_path())),
    };
    let Some(source_bytes) = sources
        .iter()
        .try_fold(0_usize, |total, source| total.checked_add(source.len()))
    else {
        return source_failure(
            "resource",
            "aggregate source byte count exceeded this platform",
            false,
            presentation,
            3,
        );
    };
    let mut source_refs = Vec::new();
    if source_refs.try_reserve_exact(sources.len()).is_err() {
        return source_failure(
            "resource",
            "could not reserve the bounded source batch table",
            false,
            presentation,
            3,
        );
    }
    source_refs.extend(sources.iter().map(Vec::as_slice));
    let kernel_budget = fln::Budget::for_stack_bytes(SOURCE_RUN_KERNEL_STACK_BYTES);
    let engine = match source_run_seed_engine(kernel_budget, presentation) {
        Ok(engine) => engine,
        Err(output) => return output,
    };
    let options = fln::KVMap::new();
    // A user's program, not a probe: no instruction ceiling, real recursion depth.
    let mut limits = fln::EngineExecutionLimits::for_user_program(kernel_budget);
    limits.vm = vm_limits;
    if matches!(presentation, SourcePresentation::Lean)
        && module_plan.is_none()
        && source_refs.len() == 1
        && let Some(source) = source_refs.last().copied()
        && source_uses_mixed_lean_commands(source)
    {
        let completed = match engine.execute_source_commands_with_presentation(
            source,
            &options,
            limits,
            fln::EvaluationPresentation::PreferRaw,
        ) {
            Ok(completed) => completed,
            Err(error) => {
                let (class, authority, exit_code) = execution_error_disposition(&error);
                return source_failure(
                    class,
                    &error.to_string(),
                    authority,
                    presentation,
                    exit_code,
                );
            }
        };
        return match completed {
            fln::Outcome::Complete(completed) => {
                render_lean_source_commands(&completed, WarningSink::Unreachable)
            }
            fln::Outcome::Inconclusive(inconclusive) => source_failure(
                "inconclusive",
                &format!("{inconclusive:?}"),
                false,
                presentation,
                3,
            ),
            fln::Outcome::InternalFault(fault) => source_failure(
                "internal-fault",
                &format!("{fault:?}"),
                false,
                presentation,
                4,
            ),
        };
    }
    if matches!(presentation, SourcePresentation::Lean)
        && let Some(plan) = module_plan.as_ref()
    {
        let modules = plan
            .names
            .iter()
            .zip(source_refs.iter().copied())
            .map(|(name, source)| fln::SourceModuleInput { name, source })
            .collect::<Vec<_>>();
        let completed = match engine.execute_source_modules_with_entry_checks(
            &modules,
            &plan.entry,
            &options,
            limits,
        ) {
            Ok(completed) => completed,
            Err(error) => {
                let (class, authority, exit_code) = execution_error_disposition(&error);
                return source_failure(
                    class,
                    &error.to_string(),
                    authority,
                    presentation,
                    exit_code,
                );
            }
        };
        return match completed {
            fln::Outcome::Complete(completed) => render_lean_source_module_commands(&completed),
            fln::Outcome::Inconclusive(inconclusive) => source_failure(
                "inconclusive",
                &format!("{inconclusive:?}"),
                false,
                presentation,
                3,
            ),
            fln::Outcome::InternalFault(fault) => source_failure(
                "internal-fault",
                &format!("{fault:?}"),
                false,
                presentation,
                4,
            ),
        };
    }
    let execution = match module_plan.as_ref() {
        Some(plan) => {
            let modules = plan
                .names
                .iter()
                .zip(source_refs.iter().copied())
                .map(|(name, source)| fln::SourceModuleInput { name, source })
                .collect::<Vec<_>>();
            engine.execute_source_modules(&modules, &plan.entry, &options, limits)
        }
        None => engine.execute_source_definitions(&source_refs, &options, limits),
    };
    let execution = match execution {
        Ok(execution) => execution,
        Err(error) => {
            let (class, authority, exit_code) = execution_error_disposition(&error);
            return source_failure(
                class,
                &error.to_string(),
                authority,
                presentation,
                exit_code,
            );
        }
    };
    let completed = match execution {
        fln::Outcome::Complete(completed) => completed,
        fln::Outcome::Inconclusive(inconclusive) => {
            return source_failure(
                "inconclusive",
                &format!("{inconclusive:?}"),
                false,
                presentation,
                3,
            );
        }
        fln::Outcome::InternalFault(fault) => {
            return source_failure(
                "internal-fault",
                &format!("{fault:?}"),
                false,
                presentation,
                4,
            );
        }
    };
    if let Some(plan) = module_plan.as_ref() {
        let owners = plan
            .names
            .iter()
            .cloned()
            .enumerate()
            .map(|(index, name)| (name, index))
            .collect::<BTreeMap<_, _>>();
        let mut ordered = Vec::new();
        if ordered
            .try_reserve_exact(completed.source_module_order.len())
            .is_err()
        {
            return source_failure(
                "resource",
                "could not reserve the canonical source module closure",
                false,
                presentation,
                3,
            );
        }
        for name in &completed.source_module_order {
            let Some(index) = owners.get(name).copied() else {
                return source_failure(
                    "internal-fault",
                    "engine returned a source module absent from the input plan",
                    false,
                    presentation,
                    4,
                );
            };
            ordered.push(source_refs[index]);
        }
        if ordered.len() != source_refs.len() {
            return source_failure(
                "internal-fault",
                "engine returned an incomplete canonical source module order",
                false,
                presentation,
                4,
            );
        }
        source_refs = ordered;
    }
    let Some(commands) = completed
        .executions
        .len()
        .checked_add(completed.source_admissions.len())
    else {
        return source_failure(
            "internal-fault",
            "source command count overflowed",
            false,
            presentation,
            4,
        );
    };
    let Some(checked_admissions) = completed
        .source_admissions
        .iter()
        .try_fold(completed.executions.len(), |total, command| {
            total.checked_add(command.admission.admissions.len())
        })
    else {
        return source_failure(
            "internal-fault",
            "source admission count overflowed",
            false,
            presentation,
            4,
        );
    };
    let evaluations = completed.source_evaluation_indices.len();
    let Some(definitions) = commands.checked_sub(evaluations) else {
        return source_failure(
            "internal-fault",
            "source evaluation count exceeded completed command count",
            false,
            presentation,
            4,
        );
    };
    let Some(final_execution) = completed.executions.last() else {
        return source_failure(
            "usage",
            "source contains only declarations; use check-source when no execution is requested",
            false,
            presentation,
            2,
        );
    };
    let Some(flbc_bytes) = completed
        .executions
        .iter()
        .try_fold(0_usize, |total, execution| {
            total.checked_add(execution.flbc_artifact.len())
        })
    else {
        return source_failure(
            "internal-fault",
            "completed source batch artifact byte count overflowed",
            false,
            presentation,
            4,
        );
    };
    for (index, execution) in completed.executions.iter().enumerate() {
        match &execution.exit {
            fln::VmExit::Returned(_) => {
                if let Err(error) = source_evaluation::check(execution) {
                    return error.failure(index, presentation);
                }
            }
            fln::VmExit::Panicked { message, usage } => {
                return source_terminal(
                    "program-panic",
                    &format!("definition batch command {index} panicked: {message}"),
                    usage.steps,
                    usage.system_polls,
                    usage.peak_stack_depth,
                    presentation,
                );
            }
            fln::VmExit::Refused { refusal, usage } => {
                return source_terminal(
                    "vm-refusal",
                    &format!("definition batch command {index} was refused: {refusal}"),
                    usage.steps,
                    usage.system_polls,
                    usage.peak_stack_depth,
                    presentation,
                );
            }
        }
    }
    let mut evaluation_results = Vec::new();
    if evaluation_results.try_reserve_exact(evaluations).is_err() {
        return source_failure(
            "resource",
            "could not reserve the source evaluation result table",
            false,
            presentation,
            3,
        );
    }
    let mut previous_evaluation = None;
    for &index in &completed.source_evaluation_indices {
        if index >= commands || previous_evaluation.is_some_and(|previous| previous >= index) {
            return source_failure(
                "internal-fault",
                "engine returned invalid source evaluation command indices",
                false,
                presentation,
                4,
            );
        }
        previous_evaluation = Some(index);
        let Some(execution) = completed.executions.get(index) else {
            return source_failure(
                "internal-fault",
                "engine returned a source evaluation index outside the execution table",
                false,
                presentation,
                4,
            );
        };
        let value = match source_evaluation::value(execution) {
            Ok(Some(value)) => value,
            Ok(None) => {
                return source_failure(
                    "capability",
                    &format!(
                        "evaluation command {index} did not produce a closed Nat, String, or Bool value"
                    ),
                    false,
                    presentation,
                    CAPABILITY_NOT_IMPLEMENTED_EXIT,
                );
            }
            Err(error) => return error.failure(index, presentation),
        };
        let Some(&command) = completed.source_execution_command_indices.get(index) else {
            return source_failure(
                "internal-fault",
                "source execution omitted its command index",
                false,
                presentation,
                4,
            );
        };
        evaluation_results.push(SourceEvaluationResult { command, value });
    }
    if matches!(presentation, SourcePresentation::Lean) {
        // Lean definitions are declarations, not requests to print or project
        // their zero-argument runtime value. Requiring the final definition to
        // be a closed scalar incorrectly rejects checked function declarations,
        // whose faithful VM result is a closure. All commands have completed
        // above, so evaluation output remains whole-batch atomic.
        return render_lean_evaluation_results(&evaluation_results);
    }
    let base_root = completed.base_logical_root.to_string();
    let result_root = completed.result_logical_root.to_string();
    let final_checker = completed
        .source_admissions
        .last()
        .filter(|admitted| {
            completed
                .source_execution_command_indices
                .last()
                .is_some_and(|index| admitted.command_index > *index)
        })
        .and_then(|command| command.admission.admissions.last())
        .map_or(final_execution.checker, |admission| admission.checker);
    let checker_ground = checker_ground_name(final_checker.ground);
    let fln::VmExit::Returned(returned) = &final_execution.exit else {
        return source_failure(
            "internal-fault",
            "non-returning final execution escaped source batch refusal handling",
            false,
            presentation,
            4,
        );
    };
    let final_value = match source_evaluation::value(final_execution) {
        Ok(Some(value)) => value,
        Ok(None) => {
            return source_failure(
                "capability",
                "final command did not produce a closed Nat, String, or Bool value",
                false,
                presentation,
                CAPABILITY_NOT_IMPLEMENTED_EXIT,
            );
        }
        Err(error) => return error.failure(commands - 1, presentation),
    };
    let encoded_olean_snapshot = if emit_olean_snapshot.is_some() {
        let environment = completed.engine.environment();
        let constant_count = environment.len();
        let mut constants = Vec::new();
        if constants.try_reserve_exact(constant_count).is_err() {
            return source_failure(
                "resource",
                &format!(
                    "could not reserve {constant_count} checked constants for the standalone .olean snapshot"
                ),
                false,
                presentation,
                3,
            );
        }
        constants.extend(
            environment
                .constants()
                .map(|(_, constant)| constant.clone()),
        );
        let Some(version) = fln::OLEAN_ACCEPTED_VERSIONS.first().copied() else {
            return source_failure(
                "internal-fault",
                "the pinned .olean contract exposes no accepted writer version",
                false,
                presentation,
                4,
            );
        };
        let Some(lean_version) = fln::OLEAN_PIN_TAG.strip_prefix('v') else {
            return source_failure(
                "internal-fault",
                "the pinned Lean tag cannot become an .olean version string",
                false,
                presentation,
                4,
            );
        };
        let base_addr = match u64::try_from(fln::OLEAN_REGION_ALIGN)
            .ok()
            .and_then(|alignment| alignment.checked_mul(2))
        {
            Some(base_addr) => base_addr,
            None => {
                return source_failure(
                    "internal-fault",
                    "the pinned .olean region alignment cannot become a base address",
                    false,
                    presentation,
                    4,
                );
            }
        };
        let encoded = match fln::encode_olean_module(
            fln::OleanModuleWriteInput {
                is_module: false,
                imports: &[],
                constants: &constants,
                extra_const_names: &[],
            },
            fln::OleanWriteHeader {
                version,
                flags: 1,
                lean_version,
                githash: fln::OLEAN_PIN_COMMIT,
                base_addr,
            },
            fln::OleanWriteBudget::default(),
        ) {
            Ok(encoded) => encoded,
            Err(error) => {
                let (class, authority, exit_code) = olean_write_error_disposition(&error);
                return source_failure(
                    class,
                    &format!("could not encode the standalone .olean snapshot: {error}"),
                    authority,
                    presentation,
                    exit_code,
                );
            }
        };
        Some((encoded.bytes, constant_count))
    } else {
        None
    };
    let emitted_sidecar = if let Some((path, configured_toolchain_image)) = emit_sidecar {
        let loaded_toolchain_image;
        let toolchain_image = match configured_toolchain_image {
            Some(image) => image,
            None => match read_current_toolchain_image() {
                Ok(image) => {
                    loaded_toolchain_image = image;
                    &loaded_toolchain_image
                }
                Err(error) => {
                    return source_failure(
                        "internal-fault",
                        &error.to_string(),
                        false,
                        presentation,
                        4,
                    );
                }
            },
        };
        let sidecar = match fln::build_source_run_flbc_sidecar(
            &source_refs,
            &options,
            toolchain_image,
            &completed,
        ) {
            Ok(sidecar) => sidecar,
            Err(error) => {
                return source_failure("sidecar", &error.to_string(), false, presentation, 1);
            }
        };
        let bytes = fln::encode_flbc_product_sidecar(&sidecar);
        if let Err(error) = publish(&bytes, path) {
            let state = publication_state(&error);
            let (class, authority, exit_code) = publication_failure_disposition(&error);
            return source_failure(
                class,
                &format!(
                    "could not complete durable FLBC sidecar publication to {}: {error}; {state}; the FLBC product was not published",
                    path.display()
                ),
                authority,
                presentation,
                exit_code,
            );
        }
        Some((
            path,
            bytes.len(),
            sidecar.closure_root(),
            sidecar.product_root(),
        ))
    } else {
        None
    };
    let emitted_flbc = if let Some(path) = emit_flbc {
        if let Err(error) = publish(&final_execution.flbc_artifact, path) {
            let state = publication_state(&error);
            let (class, authority, exit_code) = publication_failure_disposition(&error);
            return source_failure(
                class,
                &format!(
                    "could not complete durable FLBC artifact publication to {}: {error}; {state}",
                    path.display()
                ),
                authority,
                presentation,
                exit_code,
            );
        }
        Some((path, final_execution.flbc_artifact.len()))
    } else {
        None
    };
    let emitted_olean_snapshot = if let Some(path) = emit_olean_snapshot {
        let Some((bytes, constant_count)) = encoded_olean_snapshot.as_ref() else {
            return source_failure(
                "internal-fault",
                "standalone .olean snapshot output had no encoded bytes",
                false,
                presentation,
                4,
            );
        };
        if let Err(error) = publish(bytes, path) {
            let state = publication_state(&error);
            let (class, authority, exit_code) = publication_failure_disposition(&error);
            return source_failure(
                class,
                &format!(
                    "could not complete durable standalone .olean snapshot publication to {}: {error}; {state}",
                    path.display()
                ),
                authority,
                presentation,
                exit_code,
            );
        }
        Some((path, bytes.len(), *constant_count))
    } else {
        None
    };
    render_source_success(
        SourceSuccess {
            commands,
            checked_admissions,
            definitions,
            evaluations,
            evaluation_results,
            source_bytes,
            final_value,
            flbc_bytes,
            base_root: &base_root,
            result_root: &result_root,
            checker_schema: final_checker.schema,
            checker_ground,
            emitted_flbc,
            emitted_sidecar,
            emitted_olean_snapshot,
            steps: returned.usage.steps,
            system_polls: returned.usage.system_polls,
            peak_stack_depth: returned.usage.peak_stack_depth,
        },
        presentation,
    )
}

#[cfg(test)]
fn execute_source_bytes_with_publisher<P, E>(
    sources: Vec<Vec<u8>>,
    module_plan: Option<SourceModulePlan>,
    publication: SourcePublication,
    json: bool,
    publish: P,
) -> MultiplexerOutput
where
    P: FnMut(&[u8], &Path) -> Result<(), E>,
    E: SourcePublicationFailure,
{
    execute_source_bytes_with_publisher_and_presentation(
        sources,
        module_plan,
        publication,
        SourcePresentation::Fln { json },
        fln::VmExecutionLimits::user_program(),
        publish,
    )
}

#[cfg(test)]
fn execute_source_bytes(sources: Vec<Vec<u8>>, json: bool) -> MultiplexerOutput {
    execute_source_bytes_with_publisher(
        sources,
        None,
        SourcePublication::None,
        json,
        fln::publish_file_atomic,
    )
}

fn read_source_batch(
    paths: &[PathBuf],
    max_bytes: usize,
) -> Result<Vec<Vec<u8>>, BoundedReadFailure> {
    let mut sources = Vec::new();
    let mut source_bytes = 0_usize;
    for path in paths {
        let remaining = max_bytes.saturating_sub(source_bytes);
        let source = match read_bounded(path, remaining, "source batch") {
            Ok(source) => source,
            Err(BoundedReadFailure::TooLarge { observed, .. }) => {
                return Err(BoundedReadFailure::TooLarge {
                    subject: "source batch",
                    observed: source_bytes.saturating_add(observed),
                    limit: max_bytes,
                });
            }
            Err(BoundedReadFailure::Allocation { requested, .. }) => {
                return Err(BoundedReadFailure::Allocation {
                    subject: "source batch",
                    requested: source_bytes.saturating_add(requested),
                });
            }
            Err(error) => return Err(error),
        };
        source_bytes = source_bytes.saturating_add(source.len());
        sources.push(source);
    }
    Ok(sources)
}

#[derive(Debug)]
struct DiscoveredSourceClosure {
    paths: Vec<PathBuf>,
    sources: Vec<Vec<u8>>,
}

fn source_import_relative_path(name: &fln::Name) -> Result<PathBuf, BoundedReadFailure> {
    let components = source_module_components(name).ok_or_else(|| BoundedReadFailure::Input {
        subject: "source import closure",
        detail: format!(
            "import `{}` is not a nonempty string-component module name",
            name.to_display_string()
        ),
    })?;
    let mut path = PathBuf::new();
    for component in components {
        let component_path = Path::new(&component);
        let mut path_components = component_path.components();
        let normalized = matches!(
            (path_components.next(), path_components.next()),
            (Some(std::path::Component::Normal(value)), None) if value == component.as_str()
        );
        if !normalized {
            return Err(BoundedReadFailure::Input {
                subject: "source import closure",
                detail: format!(
                    "import `{}` contains a component that is not one normalized path segment",
                    name.to_display_string()
                ),
            });
        }
        path.push(component);
    }
    path.set_extension("lean");
    Ok(path)
}

fn source_import_candidate_is_file(path: &Path) -> Result<bool, BoundedReadFailure> {
    let metadata = match std::fs::symlink_metadata(path) {
        Ok(metadata) => metadata,
        Err(error) if matches!(error.kind(), std::io::ErrorKind::NotFound) => return Ok(false),
        Err(error) => {
            return Err(BoundedReadFailure::Input {
                subject: "source import closure",
                detail: format!("cannot inspect {}: {error}", path.display()),
            });
        }
    };
    if metadata.file_type().is_symlink() {
        return Err(BoundedReadFailure::Input {
            subject: "source import closure",
            detail: format!("refusing symlink source import {}", path.display()),
        });
    }
    if !metadata.is_file() {
        return Err(BoundedReadFailure::Input {
            subject: "source import closure",
            detail: format!("source import {} is not a regular file", path.display()),
        });
    }
    Ok(true)
}

fn discover_source_root(
    entry: &Path,
    first_import: &fln::Name,
    max_depth: usize,
) -> Result<PathBuf, BoundedReadFailure> {
    let relative = source_import_relative_path(first_import)?;
    let mut selected: Option<PathBuf> = None;
    let parent = entry.parent().unwrap_or_else(|| Path::new(""));
    for root in parent.ancestors().take(max_depth) {
        let candidate = root.join(&relative);
        if source_import_candidate_is_file(&candidate)? {
            if let Some(previous) = selected {
                return Err(BoundedReadFailure::Input {
                    subject: "source import closure",
                    detail: format!(
                        "import `{}` is ambiguous: both {} and {} exist above entry {}",
                        first_import.to_display_string(),
                        previous.join(&relative).display(),
                        candidate.display(),
                        entry.display()
                    ),
                });
            }
            selected = Some(root.to_path_buf());
        }
    }
    selected.ok_or_else(|| BoundedReadFailure::Input {
        subject: "source import closure",
        detail: format!(
            "cannot resolve import `{}` as {} below any bounded ancestor of entry {}",
            first_import.to_display_string(),
            relative.display(),
            entry.display()
        ),
    })
}

fn discover_direct_source_dependencies(
    entry: &Path,
    max_bytes: usize,
) -> Result<Vec<PathBuf>, BoundedReadFailure> {
    let limits = fln::SourceModuleLimits::default();
    let source = read_source_closure_member(entry, 0, max_bytes)?;
    let module =
        fln::partition_source_module(&source).map_err(|error| BoundedReadFailure::Input {
            subject: "source dependency header",
            detail: format!("{}: {error}", entry.display()),
        })?;
    if module.imports.is_empty() {
        return Ok(Vec::new());
    }
    if module.imports.len() > limits.max_imports {
        return Err(BoundedReadFailure::Resource {
            detail: format!(
                "source entry presents {} imports; planning limit is {}",
                module.imports.len(),
                limits.max_imports
            ),
        });
    }
    let first_import = &module.imports[0];
    let first_components =
        source_module_components(first_import).ok_or_else(|| BoundedReadFailure::Input {
            subject: "source dependency header",
            detail: format!(
                "import `{}` is not a nonempty string-component module name",
                first_import.to_display_string()
            ),
        })?;
    if first_components.len() > limits.max_name_depth {
        return Err(BoundedReadFailure::Resource {
            detail: format!(
                "source import `{}` has {} components; planning limit is {}",
                first_import.to_display_string(),
                first_components.len(),
                limits.max_name_depth
            ),
        });
    }
    let root = discover_source_root(entry, first_import, limits.max_name_depth)?;
    let mut dependencies = Vec::new();
    dependencies
        .try_reserve_exact(module.imports.len())
        .map_err(|_| BoundedReadFailure::Allocation {
            subject: "source dependency path table",
            requested: module.imports.len(),
        })?;
    for name in module.imports {
        let components =
            source_module_components(&name).ok_or_else(|| BoundedReadFailure::Input {
                subject: "source dependency header",
                detail: format!(
                    "import `{}` is not a nonempty string-component module name",
                    name.to_display_string()
                ),
            })?;
        if components.len() > limits.max_name_depth {
            return Err(BoundedReadFailure::Resource {
                detail: format!(
                    "source import `{}` has {} components; planning limit is {}",
                    name.to_display_string(),
                    components.len(),
                    limits.max_name_depth
                ),
            });
        }
        let path = root.join(source_import_relative_path(&name)?);
        if !source_import_candidate_is_file(&path)? {
            return Err(BoundedReadFailure::Input {
                subject: "source dependency header",
                detail: format!(
                    "cannot resolve import `{}` below source root {}",
                    name.to_display_string(),
                    root.display()
                ),
            });
        }
        dependencies.push(path);
    }
    Ok(dependencies)
}

fn run_lean_source_dependencies(path: &Path, max_bytes: usize) -> MultiplexerOutput {
    let dependencies = match discover_direct_source_dependencies(path, max_bytes) {
        Ok(dependencies) => dependencies,
        Err(error) => {
            return source_failure(
                error.class(),
                &error.to_string(),
                false,
                SourcePresentation::Lean,
                error.exit_code(),
            );
        }
    };
    let mut rendered_dependencies = Vec::new();
    if rendered_dependencies
        .try_reserve_exact(dependencies.len())
        .is_err()
    {
        return source_failure(
            "resource",
            &format!(
                "could not reserve {} entries for source dependency output",
                dependencies.len()
            ),
            false,
            SourcePresentation::Lean,
            3,
        );
    }
    let mut requested = 0_usize;
    for dependency in &dependencies {
        let Some(rendered) = dependency.to_str() else {
            return source_failure(
                "input",
                &format!(
                    "source dependency path is not valid UTF-8: {}",
                    dependency.display()
                ),
                false,
                SourcePresentation::Lean,
                1,
            );
        };
        let Some(next_requested) = requested
            .checked_add(rendered.len())
            .and_then(|total| total.checked_add(1))
        else {
            return source_failure(
                "resource",
                "source dependency output size exceeded this platform",
                false,
                SourcePresentation::Lean,
                3,
            );
        };
        requested = next_requested;
        rendered_dependencies.push(rendered);
    }
    let mut stdout = String::new();
    if stdout.try_reserve_exact(requested).is_err() {
        return source_failure(
            "resource",
            &format!("could not reserve {requested} bytes for source dependency output"),
            false,
            SourcePresentation::Lean,
            3,
        );
    }
    for dependency in rendered_dependencies {
        stdout.push_str(dependency);
        stdout.push('\n');
    }
    MultiplexerOutput::success(stdout)
}

fn read_source_closure_member(
    path: &Path,
    consumed: usize,
    max_bytes: usize,
) -> Result<Vec<u8>, BoundedReadFailure> {
    let remaining = max_bytes.saturating_sub(consumed);
    match read_bounded(path, remaining, "source import closure") {
        Ok(source) => Ok(source),
        Err(BoundedReadFailure::TooLarge { observed, .. }) => Err(BoundedReadFailure::TooLarge {
            subject: "source import closure",
            observed: consumed.saturating_add(observed),
            limit: max_bytes,
        }),
        Err(BoundedReadFailure::Allocation { requested, .. }) => {
            Err(BoundedReadFailure::Allocation {
                subject: "source import closure",
                requested: consumed.saturating_add(requested),
            })
        }
        Err(error) => Err(error),
    }
}

fn discover_source_closure(
    entry: PathBuf,
    max_bytes: usize,
) -> Result<DiscoveredSourceClosure, BoundedReadFailure> {
    let limits = fln::SourceModuleLimits::default();
    let entry_source = read_source_closure_member(&entry, 0, max_bytes)?;
    let entry_module = match fln::partition_source_module(&entry_source) {
        Ok(module) => module,
        Err(_) => {
            return Ok(DiscoveredSourceClosure {
                paths: vec![entry],
                sources: vec![entry_source],
            });
        }
    };
    if entry_module.imports.is_empty() {
        return Ok(DiscoveredSourceClosure {
            paths: vec![entry],
            sources: vec![entry_source],
        });
    }
    if entry_module.imports.len() > limits.max_imports {
        return Err(BoundedReadFailure::Resource {
            detail: format!(
                "source entry presents {} imports; planning limit is {}",
                entry_module.imports.len(),
                limits.max_imports
            ),
        });
    }
    let first_import = &entry_module.imports[0];
    let first_components =
        source_module_components(first_import).ok_or_else(|| BoundedReadFailure::Input {
            subject: "source import closure",
            detail: format!(
                "import `{}` is not a nonempty string-component module name",
                first_import.to_display_string()
            ),
        })?;
    if first_components.len() > limits.max_name_depth {
        return Err(BoundedReadFailure::Resource {
            detail: format!(
                "source import `{}` has {} components; planning limit is {}",
                first_import.to_display_string(),
                first_components.len(),
                limits.max_name_depth
            ),
        });
    }
    let root = discover_source_root(&entry, first_import, limits.max_name_depth)?;
    let mut pending = BTreeSet::new();
    pending.extend(entry_module.imports.iter().cloned());
    let mut discovered = BTreeMap::<fln::Name, (PathBuf, Vec<u8>)>::new();
    let mut import_presentations = entry_module.imports.len();
    let mut source_bytes = entry_source.len();

    while let Some(name) = pending.pop_first() {
        if discovered.contains_key(&name) {
            continue;
        }
        let components =
            source_module_components(&name).ok_or_else(|| BoundedReadFailure::Input {
                subject: "source import closure",
                detail: format!(
                    "import `{}` is not a nonempty string-component module name",
                    name.to_display_string()
                ),
            })?;
        if components.len() > limits.max_name_depth {
            return Err(BoundedReadFailure::Resource {
                detail: format!(
                    "source import `{}` has {} components; planning limit is {}",
                    name.to_display_string(),
                    components.len(),
                    limits.max_name_depth
                ),
            });
        }
        if discovered.len().saturating_add(1) >= limits.max_modules {
            return Err(BoundedReadFailure::Resource {
                detail: format!(
                    "source import closure contains at least {} modules; planning limit is {}",
                    discovered.len().saturating_add(2),
                    limits.max_modules
                ),
            });
        }
        let relative = source_import_relative_path(&name)?;
        let path = root.join(relative);
        if path == entry {
            continue;
        }
        if !source_import_candidate_is_file(&path)? {
            return Err(BoundedReadFailure::Input {
                subject: "source import closure",
                detail: format!(
                    "cannot resolve import `{}` below source root {}",
                    name.to_display_string(),
                    root.display()
                ),
            });
        }
        let source = read_source_closure_member(&path, source_bytes, max_bytes)?;
        source_bytes = source_bytes.saturating_add(source.len());
        if let Ok(module) = fln::partition_source_module(&source) {
            import_presentations = import_presentations
                .checked_add(module.imports.len())
                .ok_or_else(|| BoundedReadFailure::Resource {
                    detail: "source import presentation count exceeded this platform".to_owned(),
                })?;
            if import_presentations > limits.max_imports {
                return Err(BoundedReadFailure::Resource {
                    detail: format!(
                        "source import closure presents {import_presentations} imports; planning limit is {}",
                        limits.max_imports
                    ),
                });
            }
            pending.extend(module.imports);
        }
        discovered.insert(name, (path, source));
    }

    let mut paths = Vec::new();
    let mut sources = Vec::new();
    let closure_len = discovered.len().saturating_add(1);
    paths
        .try_reserve_exact(closure_len)
        .map_err(|_| BoundedReadFailure::Allocation {
            subject: "source import path table",
            requested: closure_len,
        })?;
    sources
        .try_reserve_exact(closure_len)
        .map_err(|_| BoundedReadFailure::Allocation {
            subject: "source import byte table",
            requested: closure_len,
        })?;
    for (_, (path, source)) in discovered {
        paths.push(path);
        sources.push(source);
    }
    paths.push(entry);
    sources.push(entry_source);
    Ok(DiscoveredSourceClosure { paths, sources })
}

#[derive(Debug)]
struct SourceModulePlan {
    names: Vec<fln::Name>,
    entry: fln::Name,
}

#[derive(Debug)]
enum SourceModulePlanFailure {
    Input(String),
    Resource(String),
}

impl SourceModulePlanFailure {
    fn detail(&self) -> &str {
        match self {
            Self::Input(detail) | Self::Resource(detail) => detail,
        }
    }

    fn disposition(&self) -> (&'static str, bool, u8) {
        match self {
            Self::Input(_) => ("input", true, 1),
            Self::Resource(_) => ("resource", false, 3),
        }
    }
}

fn source_module_components(name: &fln::Name) -> Option<Vec<String>> {
    let mut reversed = Vec::new();
    let mut cursor = name.clone();
    while !cursor.is_anonymous() {
        match cursor.leaf_view() {
            fln::LeafView::Str(component) if !component.is_empty() => {
                reversed.push(component.to_owned());
            }
            fln::LeafView::Anonymous | fln::LeafView::Num(_) | fln::LeafView::Str(_) => {
                return None;
            }
        }
        cursor = cursor.parent();
    }
    reversed.reverse();
    (!reversed.is_empty()).then_some(reversed)
}

fn bounded_source_path_components(path: &Path, max_depth: usize) -> Option<Vec<String>> {
    let stem = path.file_stem().and_then(|stem| stem.to_str())?;
    if path.extension().and_then(|extension| extension.to_str()) != Some("lean") {
        return None;
    }
    let mut reversed = Vec::new();
    reversed.push(stem.to_owned());
    let mut parent = path.parent();
    while reversed.len() < max_depth {
        let Some(component) = parent
            .and_then(Path::file_name)
            .and_then(|component| component.to_str())
        else {
            break;
        };
        reversed.push(component.to_owned());
        parent = parent.and_then(Path::parent);
    }
    reversed.reverse();
    Some(reversed)
}

fn source_entry_name(path: &Path) -> Result<fln::Name, String> {
    if path.extension().and_then(|extension| extension.to_str()) != Some("lean") {
        return Err(format!(
            "source module path {} must end in .lean",
            path.display()
        ));
    }
    let stem = path
        .file_stem()
        .and_then(|stem| stem.to_str())
        .filter(|stem| !stem.is_empty())
        .ok_or_else(|| {
            format!(
                "source module path {} has no UTF-8 module stem",
                path.display()
            )
        })?;
    if stem.contains('.') {
        return Err(format!(
            "source module path {} has a dotted file stem; use directories for module components",
            path.display()
        ));
    }
    Ok(fln::Name::from_components([stem]))
}

fn derive_source_module_plan(
    paths: &[PathBuf],
    sources: &[Vec<u8>],
) -> Result<Option<SourceModulePlan>, SourceModulePlanFailure> {
    let limits = fln::SourceModuleLimits::default();
    if paths.len() > limits.max_modules {
        return Err(SourceModulePlanFailure::Resource(format!(
            "source set contains {} modules; planning limit is {}",
            paths.len(),
            limits.max_modules
        )));
    }
    let mut imports = BTreeMap::new();
    let mut import_presentations = 0_usize;
    for source in sources {
        if let Ok(module) = fln::partition_source_module(source) {
            import_presentations = import_presentations
                .checked_add(module.imports.len())
                .ok_or_else(|| {
                    SourceModulePlanFailure::Resource(
                        "source import presentation count exceeded this platform".to_owned(),
                    )
                })?;
            if import_presentations > limits.max_imports {
                return Err(SourceModulePlanFailure::Resource(format!(
                    "source set presents {import_presentations} imports; planning limit is {}",
                    limits.max_imports
                )));
            }
            for import in module.imports {
                let components = source_module_components(&import).ok_or_else(|| {
                    SourceModulePlanFailure::Input(format!(
                        "import `{}` is not a nonempty string-component module name",
                        import.to_display_string()
                    ))
                })?;
                if components.len() > limits.max_name_depth {
                    return Err(SourceModulePlanFailure::Resource(format!(
                        "source module name `{}` has {} components; planning limit is {}",
                        import.to_display_string(),
                        components.len(),
                        limits.max_name_depth
                    )));
                }
                imports.entry(components).or_insert(import);
            }
        }
    }
    if imports.is_empty() {
        return Ok(None);
    }

    let depths = imports.keys().map(Vec::len).collect::<BTreeSet<usize>>();
    let mut candidates = imports
        .keys()
        .cloned()
        .map(|components| (components, Vec::new()))
        .collect::<BTreeMap<Vec<String>, Vec<usize>>>();
    for (index, path) in paths.iter().enumerate() {
        let Some(components) = bounded_source_path_components(path, limits.max_name_depth) else {
            continue;
        };
        for depth in &depths {
            if *depth > components.len() {
                continue;
            }
            let suffix = &components[components.len() - depth..];
            if let Some(matches) = candidates.get_mut(suffix)
                && matches.len() < 2
            {
                matches.push(index);
            }
        }
    }

    let mut names: Vec<Option<fln::Name>> = vec![None; paths.len()];
    for (components, import) in imports {
        let matches = candidates
            .get(components.as_slice())
            .map(Vec::as_slice)
            .unwrap_or_default();
        match matches {
            [] => {}
            [index] => {
                if let Some(existing) = &names[*index]
                    && existing != &import
                {
                    return Err(SourceModulePlanFailure::Input(format!(
                        "source path {} ambiguously names both `{}` and `{}`",
                        paths[*index].display(),
                        existing.to_display_string(),
                        import.to_display_string()
                    )));
                }
                if names[*index].is_none() {
                    names[*index] = Some(import);
                }
            }
            _ => {
                return Err(SourceModulePlanFailure::Input(format!(
                    "import `{}` matches more than one supplied source path",
                    import.to_display_string()
                )));
            }
        }
    }
    for (index, path) in paths.iter().enumerate() {
        if names[index].is_none() {
            names[index] = Some(source_entry_name(path).map_err(SourceModulePlanFailure::Input)?);
        }
    }
    let names = names
        .into_iter()
        .collect::<Option<Vec<_>>>()
        .ok_or_else(|| {
            SourceModulePlanFailure::Resource(
                "source module identity table was incomplete".to_owned(),
            )
        })?;
    let entry = names.last().cloned().ok_or_else(|| {
        SourceModulePlanFailure::Input("source module set has no entry path".to_owned())
    })?;
    Ok(Some(SourceModulePlan { names, entry }))
}

fn run_loaded_sources_with_presentation(
    paths: &[PathBuf],
    sources: Vec<Vec<u8>>,
    emit_flbc: Option<PathBuf>,
    emit_sidecar: Option<PathBuf>,
    emit_olean_snapshot: Option<PathBuf>,
    presentation: SourcePresentation,
    vm_limits: fln::VmExecutionLimits,
) -> MultiplexerOutput {
    let publication = match (emit_flbc, emit_sidecar, emit_olean_snapshot) {
        (Some(path), sidecar, None) => SourcePublication::Flbc {
            path,
            sidecar: sidecar.map(|path| SourceSidecarPublication {
                path,
                toolchain_image: None,
            }),
        },
        (None, None, Some(path)) => SourcePublication::OleanSnapshot { path },
        (None, None, None) => SourcePublication::None,
        _ => {
            return source_failure(
                "internal-fault",
                "mutually exclusive source publication options reached execution together",
                false,
                presentation,
                4,
            );
        }
    };
    let module_plan = match derive_source_module_plan(paths, &sources) {
        Ok(plan) => plan,
        Err(error) => {
            let (class, authority, exit_code) = error.disposition();
            return source_failure(class, error.detail(), authority, presentation, exit_code);
        }
    };
    let worker = match std::thread::Builder::new()
        .name("fln-source-run".to_owned())
        .stack_size(SOURCE_RUN_KERNEL_STACK_BYTES)
        .spawn(move || {
            execute_source_bytes_with_publisher_and_presentation(
                sources,
                module_plan,
                publication,
                presentation,
                vm_limits,
                fln::publish_file_atomic_new,
            )
        }) {
        Ok(worker) => worker,
        Err(error) => {
            return source_failure(
                "internal-fault",
                &format!("could not start bounded kernel worker: {error}"),
                false,
                presentation,
                4,
            );
        }
    };
    match worker.join() {
        Ok(output) => output,
        Err(_) => source_failure(
            "internal-fault",
            "bounded kernel worker panicked",
            false,
            presentation,
            4,
        ),
    }
}

fn run_sources_with_presentation(
    paths: &[PathBuf],
    max_bytes: usize,
    emit_flbc: Option<PathBuf>,
    emit_sidecar: Option<PathBuf>,
    emit_olean_snapshot: Option<PathBuf>,
    presentation: SourcePresentation,
    vm_limits: fln::VmExecutionLimits,
) -> MultiplexerOutput {
    if let [entry] = paths {
        let discovered = match discover_source_closure(entry.clone(), max_bytes) {
            Ok(discovered) => discovered,
            Err(error) => {
                return source_failure(
                    error.class(),
                    &error.to_string(),
                    false,
                    presentation,
                    error.exit_code(),
                );
            }
        };
        for output in [
            emit_flbc.as_deref(),
            emit_sidecar.as_deref(),
            emit_olean_snapshot.as_deref(),
        ]
        .into_iter()
        .flatten()
        {
            if let Some(source) = discovered
                .paths
                .iter()
                .find(|source| output_paths_alias(output, source))
            {
                return source_failure(
                    "output",
                    &format!(
                        "output path {} aliases discovered source input {}",
                        output.display(),
                        source.display()
                    ),
                    true,
                    presentation,
                    1,
                );
            }
        }
        let DiscoveredSourceClosure { paths, sources } = discovered;
        return run_loaded_sources_with_presentation(
            &paths,
            sources,
            emit_flbc,
            emit_sidecar,
            emit_olean_snapshot,
            presentation,
            vm_limits,
        );
    }
    let sources = match read_source_batch(paths, max_bytes) {
        Ok(sources) => sources,
        Err(error) => {
            return source_failure(
                error.class(),
                &error.to_string(),
                false,
                presentation,
                error.exit_code(),
            );
        }
    };
    run_loaded_sources_with_presentation(
        paths,
        sources,
        emit_flbc,
        emit_sidecar,
        emit_olean_snapshot,
        presentation,
        vm_limits,
    )
}

fn run_lean_source(
    path: PathBuf,
    max_bytes: usize,
    import_jobs: std::num::NonZeroUsize,
    vm_limits: fln::VmExecutionLimits,
) -> MultiplexerOutput {
    source_check::run_imported_lean(&path, max_bytes, import_jobs, vm_limits)
}

fn run_lean_stdin(
    input: &mut dyn Read,
    max_bytes: usize,
    import_jobs: std::num::NonZeroUsize,
    vm_limits: fln::VmExecutionLimits,
) -> MultiplexerOutput {
    let source = match read_bounded_from(input, max_bytes, "standard input source") {
        Ok(source) => source,
        Err(error) => {
            return source_failure(
                error.class(),
                &error.to_string(),
                false,
                SourcePresentation::Lean,
                error.exit_code(),
            );
        }
    };
    source_check::run_imported_lean_stdin(source, max_bytes, import_jobs, vm_limits)
}

fn run_sources(
    paths: &[PathBuf],
    max_bytes: usize,
    json: bool,
    emit_flbc: Option<PathBuf>,
    emit_sidecar: Option<PathBuf>,
    emit_olean_snapshot: Option<PathBuf>,
    vm_limits: fln::VmExecutionLimits,
) -> MultiplexerOutput {
    run_sources_with_presentation(
        paths,
        max_bytes,
        emit_flbc,
        emit_sidecar,
        emit_olean_snapshot,
        SourcePresentation::Fln { json },
        vm_limits,
    )
}

/// Run the shared native proof-checking LSP session on process standard streams,
/// backed by an `asupersync` `Cx`-region effect plane with active generation
/// cancellation on superseding edits (bead `fln-otk7`).
pub fn serve_lsp() -> MultiplexerOutput {
    use std::io::{BufReader, BufWriter, Write};
    let reader = BufReader::new(std::io::stdin());
    let stdout = std::io::stdout();
    let mut writer = BufWriter::new(stdout.lock());
    let counters = std::sync::Arc::new(runtime_plane::RegionCounters::new());
    let sink = runtime_plane::RuntimeEventSink::from_env();

    let outcome = serve_lsp_with_streams(reader, &mut writer, counters, sink);
    if let Err(error) = writer.flush() {
        return MultiplexerOutput::failure(
            format!("fln serve-lsp: transport flush error: {error}\n"),
            1,
        );
    }
    match outcome {
        Ok(outcome) => {
            if outcome.clean {
                MultiplexerOutput::success(String::new())
            } else {
                MultiplexerOutput::failure(
                    "fln serve-lsp: server exited without clean shutdown\n".to_owned(),
                    1,
                )
            }
        }
        Err(error) => {
            MultiplexerOutput::failure(format!("fln serve-lsp: transport error: {error}\n"), 1)
        }
    }
}

/// Run the native `asupersync`-backed LSP session against caller-supplied streams
/// with explicit region counters and structured runtime event sink.
pub fn serve_lsp_with_streams<R, W>(
    reader: R,
    writer: &mut W,
    counters: std::sync::Arc<runtime_plane::RegionCounters>,
    sink: runtime_plane::RuntimeEventSink,
) -> std::io::Result<fln_server::dispatch::ServerOutcome>
where
    R: std::io::BufRead + Send + 'static,
    W: std::io::Write,
{
    let stack_bytes = OLEAN_CHECK_KERNEL_STACK_BYTES.max(SOURCE_RUN_KERNEL_STACK_BYTES);
    let runtime = std::sync::Arc::new(
        runtime_plane::build_effect_runtime("fln-lsp-asupersync", 2, stack_bytes)
            .map_err(std::io::Error::other)?,
    );
    let (transport, reader_handle) = runtime_plane::IncomingTransport::spawn_reader(reader)?;
    let mut source = runtime_plane::AsupersyncMessageSource::new(
        std::sync::Arc::clone(&transport),
        std::sync::Arc::clone(&runtime),
    );
    let mut checker = source_check::lsp::Checker::with_runtime(
        std::sync::Arc::clone(&runtime),
        Some(std::sync::Arc::clone(&transport)),
        counters,
        sink,
    );
    let outcome =
        fln_server::dispatch::serve_workspace_with_source(&mut source, writer, &mut checker);
    drop(checker);
    drop(source);
    drop(transport);
    if let Ok(owned) = std::sync::Arc::try_unwrap(runtime) {
        runtime_plane::shutdown_runtime(owned);
    }
    // The reader thread exits cleanly on EOF or channel disconnect once the
    // server finishes; detach only if stdin remains blocked after clean exit.
    if reader_handle.is_finished() {
        let _ = reader_handle.join();
    }
    outcome
}

/// Run a Lake module build inside an owned `asupersync` `ChildRegion`, exposing
/// cooperative cancellation, region accounting, and structured runtime logs for
/// production and integration verification (bead `fln-otk7`).
pub fn run_lake_build_in_region(
    directory: PathBuf,
    targets: Vec<String>,
    json: bool,
    jobs: std::num::NonZeroUsize,
    cancel_rx: Option<asupersync::channel::oneshot::Receiver<()>>,
    counters: &runtime_plane::RegionCounters,
    sink: &runtime_plane::RuntimeEventSink,
) -> MultiplexerOutput {
    lake_build::run_in_asupersync_region(
        directory,
        targets,
        json,
        jobs,
        ImportPosture::ReuseVerified,
        lake_build::BuildCommand::Build {
            quiet: false,
            allow_empty: false,
        },
        cancel_rx,
        counters,
        sink,
    )
}

/// Convert a byte offset in the UTF-8 document into a Lean 1-based-line,
/// 0-based-codepoint-column position, or `None` when the source is not valid
/// UTF-8, or the offset is out of range or not on a character boundary — in
/// which case a codepoint column cannot be trusted and the caller falls back to
/// the file-level position.
fn source_position_at(source: &[u8], offset: usize) -> Option<fln_core::pos::Position> {
    let text = std::str::from_utf8(source).ok()?;
    if offset > text.len() || !text.is_char_boundary(offset) {
        return None;
    }
    Some(fln_core::pos::FileMap::of_string(text).to_position(fln_core::pos::RawPos::new(offset)))
}

/// Run the native `fln` multiplexer without touching process-global arguments
/// or streams. The binary is a thin adapter over this testable entry point.
pub fn run(arguments: impl IntoIterator<Item = OsString>) -> MultiplexerOutput {
    match parse_command(arguments) {
        Ok(MultiplexerCommand::Help) => MultiplexerOutput::success(USAGE.to_owned()),
        Ok(MultiplexerCommand::Version) => {
            MultiplexerOutput::success(format!("fln {}\n", env!("CARGO_PKG_VERSION")))
        }
        Ok(MultiplexerCommand::CheckOlean {
            roots,
            max_bytes,
            max_steps,
            json,
            policy,
            receipts,
            continue_on_failure,
            provisional,
            progress,
            jobs,
            olean_epoch,
        }) => check_olean(
            &roots,
            max_bytes,
            max_steps,
            policy,
            olean_epoch,
            json,
            receipts,
            continue_on_failure,
            provisional,
            progress,
            jobs,
        ),
        Ok(MultiplexerCommand::Identity { json }) => render_identity(json),
        Ok(MultiplexerCommand::AuditTcb {
            path,
            max_bytes,
            json,
            olean_epoch,
        }) => audit_tcb(&path, max_bytes, olean_epoch.as_deref(), json),
        Ok(MultiplexerCommand::AuditReceipt {
            path,
            max_bytes,
            json,
        }) => audit_receipt(&path, max_bytes, json),
        Ok(MultiplexerCommand::AuditTransparencyLog { path, json }) => {
            audit_transparency_log(&path, json)
        }
        Ok(MultiplexerCommand::AuditTransparencyBundle {
            path,
            max_bytes,
            json,
        }) => audit_transparency_bundle(&path, max_bytes, json),
        Ok(MultiplexerCommand::WhyTrusts {
            name,
            path,
            roots,
            max_bytes,
            max_nodes,
            json,
            olean_epoch,
        }) => why_trusts(
            &name,
            &path,
            &roots,
            max_bytes,
            max_nodes,
            olean_epoch.as_deref(),
            json,
        ),
        Ok(MultiplexerCommand::SourceCheck {
            paths,
            max_bytes,
            json,
            jobs,
            import_posture,
            imported_macros,
        }) => source_check::run(
            paths,
            max_bytes,
            json,
            jobs.unwrap_or_else(default_import_jobs),
            import_posture,
            imported_macros,
        ),
        Ok(MultiplexerCommand::SourceRun {
            paths,
            max_bytes,
            json,
            vm_limits,
            jobs,
            import_posture,
            emit_flbc,
            emit_sidecar,
            emit_olean_snapshot,
        }) => source_check::run_imported(
            &paths,
            max_bytes,
            json,
            match (&emit_flbc, &emit_sidecar, &emit_olean_snapshot) {
                (Some(path), sidecar, None) => SourcePublication::Flbc {
                    path: path.clone(),
                    sidecar: sidecar.as_ref().map(|path| SourceSidecarPublication {
                        path: path.clone(),
                        toolchain_image: None,
                    }),
                },
                (None, None, Some(path)) => SourcePublication::OleanSnapshot { path: path.clone() },
                (None, None, None) => SourcePublication::None,
                _ => {
                    return source_failure(
                        "internal-fault",
                        "mutually exclusive source publication options reached execution together",
                        false,
                        SourcePresentation::Fln { json },
                        4,
                    );
                }
            },
            jobs.unwrap_or_else(default_import_jobs),
            import_posture,
            vm_limits,
        )
        .unwrap_or_else(|| {
            run_sources(
                &paths,
                max_bytes,
                json,
                emit_flbc,
                emit_sidecar,
                emit_olean_snapshot,
                vm_limits,
            )
        }),
        Ok(MultiplexerCommand::FlbcRun {
            path,
            max_bytes,
            json,
            sidecar,
            vm_limits,
        }) => run_flbc(&path, max_bytes, sidecar.as_deref(), json, vm_limits),
        Ok(MultiplexerCommand::OleanInspect {
            path,
            max_bytes,
            json,
            constants,
        }) => inspect_olean(&path, max_bytes, json, constants),
        Ok(MultiplexerCommand::OleanDiff {
            left,
            right,
            max_bytes,
            json,
        }) => diff_olean(&left, &right, max_bytes, json),
        Ok(MultiplexerCommand::OleanVerifyRebuild {
            path,
            max_bytes,
            json,
        }) => verify_olean_rebuild(&path, max_bytes, json),
        Ok(MultiplexerCommand::IleanInspect {
            path,
            max_bytes,
            json,
        }) => inspect_ilean(&path, max_bytes, json),
        Ok(MultiplexerCommand::IrInspect {
            path,
            max_bytes,
            json,
            declarations,
        }) => inspect_ir(&path, max_bytes, json, declarations),
        Ok(MultiplexerCommand::IrRun(arguments)) => imported_ir::run(arguments),
        Ok(MultiplexerCommand::ServeLsp) => serve_lsp(),
        Ok(MultiplexerCommand::ServeMcp(config)) => mcp_server::run(config),
        Ok(MultiplexerCommand::Replay(command)) => replay_cli::run(command),
        Ok(MultiplexerCommand::Cache(command)) => cache_cli::run(command),
        Ok(MultiplexerCommand::Docs(command)) => docs_cli::run(command),
        Ok(MultiplexerCommand::SemanticDiff(command)) => semantic_diff_cli::run(command),
        Ok(MultiplexerCommand::Search(command)) => search_cli::run(command),
        Ok(MultiplexerCommand::Goals {
            path,
            line,
            col,
            offset,
            max_bytes,
            output_mode,
        }) => source_check::run_goals(path, line, col, offset, max_bytes, output_mode),
        Ok(MultiplexerCommand::CapabilityNotice { command, json }) => {
            render_capability_notice(&command, json)
        }
        Ok(MultiplexerCommand::VerifyCapsule {
            path,
            max_bytes,
            json,
            require_semantic,
        }) => capsule::verify(path, max_bytes, json, require_semantic),
        Ok(MultiplexerCommand::SealCapsule {
            directory,
            output,
            max_bytes,
            json,
        }) => capsule::seal(directory, output, max_bytes, json),
        Ok(MultiplexerCommand::BuildExplain {
            target,
            dir,
            faithful_invalidation,
            json,
        }) => run_build_explain(
            target.as_deref(),
            dir.as_deref(),
            faithful_invalidation,
            json,
        ),
        Err(error) => MultiplexerOutput::failure(format!("fln: {error}\n\n{USAGE}"), 2),
    }
}

fn run_build_explain(
    target: Option<&str>,
    dir: Option<&Path>,
    // The Reference decision is already the faithful file-cone model; the flag
    // selects nothing further (bead `franken_lean-z8j.1.2`).
    _faithful_invalidation: bool,
    json: bool,
) -> MultiplexerOutput {
    lake_build::explain(dir, target, json)
}

/// The pinned CLI census (`scripts/extract/gen_cli_lake_census.py`), embedded so
/// the option set below is read from the extraction and never listed by hand.
const CLI_LAKE_CENSUS: &str = include_str!("../../../contracts/CLI_LAKE_INVENTORY.txt");

/// Every option spelling the pinned `lake` defines (`--wfail`, `-K`, …), with
/// whether the pin requires it to carry a value.
fn lake_pinned_options() -> &'static BTreeMap<&'static str, bool> {
    static OPTIONS: std::sync::OnceLock<BTreeMap<&'static str, bool>> = std::sync::OnceLock::new();
    OPTIONS.get_or_init(|| {
        CLI_LAKE_CENSUS
            .lines()
            .filter(|line| line.starts_with("surface key=option:lake:"))
            .filter_map(|line| {
                let field = |name: &str| line.split(' ').find_map(|field| field.strip_prefix(name));
                Some((field("spelling=")?, field("argument=")? == "required"))
            })
            .collect()
    })
}

/// Every top-level command spelling the pinned `lake` defines (`build`,
/// `check-test`, `upgrade`, …), read directly from the mechanical census so
/// unimplemented pinned commands never masquerade as unknown commands.
fn lake_pinned_top_commands() -> &'static BTreeSet<&'static str> {
    static COMMANDS: std::sync::OnceLock<BTreeSet<&'static str>> = std::sync::OnceLock::new();
    COMMANDS.get_or_init(|| {
        CLI_LAKE_CENSUS
            .lines()
            .filter(|line| line.starts_with("surface key=command:lake:"))
            .filter_map(|line| {
                let field = |name: &str| line.split(' ').find_map(|field| field.strip_prefix(name));
                (field("namespace=")? == "top").then_some(field("spelling=")?)
            })
            .collect()
    })
}

/// The pinned spelling an argument uses: a long option's name up to any `=`,
/// or a short option's first flag letter. The flag says whether a value is
/// already attached (`--dir=x`, `-Kk=v`).
fn lake_option_spelling(argument: &str) -> (&str, bool) {
    if let Some(long) = argument.strip_prefix("--") {
        let name_len = long.find('=').unwrap_or(long.len());
        return (&argument[..2 + name_len], name_len < long.len());
    }
    let end = argument
        .char_indices()
        .nth(2)
        .map_or(argument.len(), |(index, _)| index);
    (&argument[..end], end < argument.len())
}

/// The pin's refusal for a `lake` option it does not define, in its words, or
/// `None` when the pin defines the option (whether or not this build acts on it).
///
/// A long option is judged by its name up to any `=`; a short one by its first
/// flag letter. This used to answer only the CLI census's own probe string and
/// accept every other unknown option (bead `fln-front-door-residuals-0f6x`).
fn lake_unknown_option(argument: &str) -> Option<String> {
    if argument == "-" || !argument.starts_with('-') {
        return None;
    }
    let (name, _) = lake_option_spelling(argument);
    if lake_pinned_options().contains_key(name) {
        return None;
    }
    let kind = if argument.starts_with("--") {
        "long"
    } else {
        "short"
    };
    Some(format!("error: unknown {kind} option '{name}'\n"))
}

/// Whether the pin makes this option take the next argument as its value.
fn lake_option_takes_next_argument(argument: &str) -> bool {
    let (name, attached) = lake_option_spelling(argument);
    !attached && lake_pinned_options().get(name).copied().unwrap_or(false)
}

/// A `lake` command the pin has and this build does not: the typed
/// not-implemented exit, never a message that blames the user's workspace.
fn lake_not_implemented(command: &str, what: &str, json: bool) -> MultiplexerOutput {
    let stderr = if json {
        format!(
            "{{\"schema\":{},\"command\":{},\"status\":\"not_implemented\",\"description\":{},\"exit_code\":{}}}\n",
            json_string(CAPABILITY_NOTICE_SCHEMA),
            json_string(&format!("lake {command}")),
            json_string(what),
            CAPABILITY_NOT_IMPLEMENTED_EXIT,
        )
    } else {
        format!("lake {command}: not implemented: {what}\n")
    };
    MultiplexerOutput::failure(stderr, CAPABILITY_NOT_IMPLEMENTED_EXIT)
}

fn lake_operation_failure(
    schema: &str,
    detail: &str,
    unsupported: bool,
    json: bool,
) -> MultiplexerOutput {
    let stderr = if json {
        format!(
            "{{\"schema\":{},\"status\":{},\"detail\":{}}}\n",
            json_string(schema),
            json_string(if unsupported { "unsupported" } else { "error" }),
            json_string(detail),
        )
    } else {
        format!("{detail}\n")
    };
    MultiplexerOutput::failure(
        stderr,
        if unsupported {
            CAPABILITY_NOT_IMPLEMENTED_EXIT
        } else {
            1
        },
    )
}

fn run_lean_with_optional_input(
    arguments: impl IntoIterator<Item = OsString>,
    input: Option<&mut dyn Read>,
) -> MultiplexerOutput {
    match parse_lean_command(arguments) {
        Ok(LeanCommand::Help) => MultiplexerOutput::success(LEAN_USAGE.to_owned()),
        Ok(LeanCommand::Version) => MultiplexerOutput::success(format!(
            "Lean (version {}, FrankenLean bounded native source personality {})\n",
            fln::OLEAN_PIN_TAG
                .strip_prefix('v')
                .unwrap_or(fln::OLEAN_PIN_TAG),
            env!("CARGO_PKG_VERSION")
        )),
        Ok(LeanCommand::ShortVersion) => MultiplexerOutput::success(format!(
            "{}\n",
            fln::OLEAN_PIN_TAG
                .strip_prefix('v')
                .unwrap_or(fln::OLEAN_PIN_TAG)
        )),
        Ok(LeanCommand::GitHash) => {
            MultiplexerOutput::success(format!("{}\n", fln::OLEAN_PIN_COMMIT))
        }
        Ok(LeanCommand::Features) => MultiplexerOutput::success("[]\n".to_owned()),
        Ok(LeanCommand::PrintPrefix) => lean_installation_path_output(|paths| paths.prefix),
        Ok(LeanCommand::PrintLibdir) => lean_installation_path_output(|paths| paths.libdir),
        Ok(LeanCommand::Server) => serve_lsp(),
        Ok(LeanCommand::ImportHeaders {
            paths,
            stdin,
            max_bytes,
        }) => lean_deps::run(paths, stdin, input, max_bytes),
        Ok(LeanCommand::Stdin {
            max_bytes,
            import_jobs,
            vm_limits,
        }) => match input {
            Some(input) => run_lean_stdin(input, max_bytes, import_jobs, vm_limits),
            None => MultiplexerOutput::failure(
                format!(
                    "lean: --stdin requires an explicit input handle; use run_lean_with_input\n\n{LEAN_USAGE}"
                ),
                2,
            ),
        },
        Ok(LeanCommand::SourceDependencies { path, max_bytes }) => {
            run_lean_source_dependencies(&path, max_bytes)
        }
        Ok(LeanCommand::ObjectDependencies { path, max_bytes }) => {
            lean_deps::objects(path.as_deref(), input, max_bytes)
        }
        Ok(LeanCommand::Source {
            path,
            max_bytes,
            import_jobs,
            vm_limits,
        }) => run_lean_source(path, max_bytes, import_jobs, vm_limits),
        Ok(LeanCommand::Compile {
            path,
            olean,
            ilean,
            max_bytes,
            import_jobs,
            vm_limits,
        }) => source_check::compile_imported_lean(
            &path,
            olean,
            ilean,
            max_bytes,
            import_jobs,
            vm_limits,
        ),
        Ok(LeanCommand::Run {
            path,
            arguments,
            max_bytes,
            import_jobs,
            vm_limits,
        }) => source_main::run(path, arguments, max_bytes, import_jobs, vm_limits),
        Err(error) => MultiplexerOutput::failure(format!("lean: {error}\n\n{LEAN_USAGE}"), 2),
    }
}

/// Run FrankenLean's bounded native `lean` personality without touching
/// process-global arguments or streams.
///
/// This is intentionally a presentation adapter over the same source pipeline
/// as [`run`]'s `fln run` command. It does not widen the supported source
/// language, bypass either checker, or emulate unsupported Reference options.
/// The `--stdin` mode is refused here because this entry point owns no input
/// handle; callers using that mode must call [`run_lean_with_input`].
pub fn run_lean(arguments: impl IntoIterator<Item = OsString>) -> MultiplexerOutput {
    run_lean_with_optional_input(arguments, None)
}

/// One checked source module captured from the exact production `lean` front
/// door (bead `fln-file-scale-t2-differential-5f1b`). Read-only inspection data;
/// grants no kernel or cache authority.
#[derive(Debug, Clone)]
pub struct CapturedLeanModule {
    pub module: fln::Name,
    pub constants: Vec<fln::ConstantInfo>,
    pub attributes: BTreeMap<fln::Name, BTreeSet<String>>,
}

/// Typed classification of a front-door `lean` capture run (FL-INV-07:
/// resource/capability/inconclusive stops are never promoted to rejection).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LeanSourceCaptureOutcome {
    Accepted,
    Rejected,
    Inconclusive { exit_code: u8 },
    InternalFault { exit_code: u8 },
}

/// Complete output and checked module deltas from running the exact production
/// `lean` front door on a single entry file (including any local imports).
#[derive(Debug)]
pub struct LeanSourceCapture {
    pub output: MultiplexerOutput,
    pub outcome: LeanSourceCaptureOutcome,
    pub modules: Vec<CapturedLeanModule>,
}

pub use source_check::LeanImportBaseCache;

/// Run the exact production `lean` front-door pipeline on `path` and return
/// both its process output and the checked declaration/attribute deltas for
/// every local source module elaborated during the run.
pub fn capture_lean_source(
    path: &Path,
    max_bytes: usize,
    import_jobs: std::num::NonZeroUsize,
    vm_limits: fln::VmExecutionLimits,
) -> LeanSourceCapture {
    capture_lean_source_impl(path, max_bytes, import_jobs, vm_limits, None)
}

/// Same exact production `lean` front-door capture as [`capture_lean_source`],
/// sharing council-admitted `.olean` import receipts across calls whose
/// `.olean` closure digest matches identically.
pub fn capture_lean_source_with_cache(
    path: &Path,
    max_bytes: usize,
    import_jobs: std::num::NonZeroUsize,
    vm_limits: fln::VmExecutionLimits,
    base_cache: &std::sync::Arc<LeanImportBaseCache>,
) -> LeanSourceCapture {
    capture_lean_source_impl(
        path,
        max_bytes,
        import_jobs,
        vm_limits,
        Some(std::sync::Arc::clone(base_cache)),
    )
}

fn capture_lean_source_impl(
    path: &Path,
    max_bytes: usize,
    import_jobs: std::num::NonZeroUsize,
    vm_limits: fln::VmExecutionLimits,
    base_cache: Option<std::sync::Arc<LeanImportBaseCache>>,
) -> LeanSourceCapture {
    let (output, modules) =
        source_check::capture_imported_lean(path, max_bytes, import_jobs, vm_limits, base_cache);
    let outcome = match output.exit_code {
        0 => LeanSourceCaptureOutcome::Accepted,
        1 => LeanSourceCaptureOutcome::Rejected,
        4 => LeanSourceCaptureOutcome::InternalFault { exit_code: 4 },
        code => LeanSourceCaptureOutcome::Inconclusive { exit_code: code },
    };
    LeanSourceCapture {
        output,
        outcome,
        modules,
    }
}

/// Run the bounded native `lean` personality with an explicit standard-input
/// source. The reader is touched only when `arguments` selects `--stdin`.
pub fn run_lean_with_input(
    arguments: impl IntoIterator<Item = OsString>,
    input: &mut dyn Read,
) -> MultiplexerOutput {
    run_lean_with_optional_input(arguments, Some(input))
}

const LEANC_USAGE: &str = concat!(
    "Usage: leanc [options] <files>...\n",
    "\n",
    "FrankenLean C-driver personality (plan §17.1). Drives the host C compiler\n",
    "for `--backend c` artifact emission.\n",
    "\n",
    "Options:\n",
    "  --help       display this help and exit\n",
    "  --version    display compiler version information\n",
    "  -v           display the programs invoked by the compiler\n",
);

/// Run FrankenLean's bounded native `leanc` personality (plan §17.1).
///
/// Drives the host C compiler for `--backend c` artifact emission, or explains
/// its absence when unavailable (constitutional Rule D2).
pub fn run_leanc(arguments: impl IntoIterator<Item = OsString>) -> MultiplexerOutput {
    let arguments: Vec<OsString> = arguments.into_iter().collect();
    if arguments.is_empty() {
        return MultiplexerOutput::failure("leanc: no input files\n".to_owned(), 1);
    }
    for arg in &arguments {
        if arg == "--help" || arg == "-h" {
            return MultiplexerOutput::success(LEANC_USAGE.to_owned());
        }
        if arg == "--version" {
            return MultiplexerOutput::success(format!(
                "leanc (FrankenLean bounded native C-driver personality {}, Lean version {})\n",
                env!("CARGO_PKG_VERSION"),
                fln::OLEAN_PIN_TAG
                    .strip_prefix('v')
                    .unwrap_or(fln::OLEAN_PIN_TAG),
            ));
        }
        if arg == "--print-cflags" {
            let executable = match std::env::current_exe() {
                Ok(executable) => executable,
                Err(error) => {
                    return MultiplexerOutput::failure(
                        format!(
                            "leanc: installation: cannot locate the running executable: {error}\n"
                        ),
                        1,
                    );
                }
            };
            let paths = match derive_lean_installation_paths(&executable) {
                Ok(paths) => paths,
                Err(error) => {
                    return MultiplexerOutput::failure(
                        format!("leanc: installation: {error}\n"),
                        1,
                    );
                }
            };
            return MultiplexerOutput::success(leanc_cflags(&paths.prefix));
        }
        if arg == "--print-ldflags" {
            let executable = match std::env::current_exe() {
                Ok(executable) => executable,
                Err(error) => {
                    return MultiplexerOutput::failure(
                        format!(
                            "leanc: installation: cannot locate the running executable: {error}\n"
                        ),
                        1,
                    );
                }
            };
            let paths = match derive_lean_installation_paths(&executable) {
                Ok(paths) => paths,
                Err(error) => {
                    return MultiplexerOutput::failure(
                        format!("leanc: installation: {error}\n"),
                        1,
                    );
                }
            };
            return MultiplexerOutput::success(leanc_ldflags(&paths.prefix));
        }
    }
    // Every other argument belongs to the C compiler, as at the pin, whose
    // `leanc` hands its arguments to its bundled clang: an option the compiler
    // does not know is the compiler's refusal, in the compiler's words. All
    // spawns go through the single sanctioned Rule-D2 subprocess capsule
    // (`fln_lake::d2_capsule`, bead `fln-7k0`).
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let cc_override = std::env::var_os("LEAN_CC")
        .filter(|value| !value.is_empty())
        .map(PathBuf::from);
    let mut request = fln_lake::d2_capsule::D2JobRequest::new(
        fln_lake::d2_capsule::D2ToolKind::SystemCCompiler,
        cwd.clone(),
        arguments.clone(),
    );
    request.executable_override = cc_override;
    if request.executable_override.is_none() {
        request.invoked_arg0 = Some("cc".to_owned());
    }
    request.inherit_safe_locale = true;
    for key in [
        "CPATH",
        "C_INCLUDE_PATH",
        "LIBRARY_PATH",
        "SOURCE_DATE_EPOCH",
    ] {
        if let Some(value) = std::env::var_os(key) {
            request.extra_allowlisted_env.push((key.to_owned(), value));
        }
    }
    request.atomic_output = detect_leanc_atomic_output(&arguments, &cwd);

    let mut never_cancel = || false;
    match fln_lake::d2_capsule::D2SubprocessCapsule::run(&request, &mut never_cancel) {
        fln_core::outcome::Outcome::Complete(Ok(result)) => {
            let exit_code = if result.success {
                0
            } else {
                match result.status_code {
                    Some(code) => u8::try_from(code).ok().filter(|&c| c != 0).unwrap_or(1),
                    None => 1,
                }
            };
            MultiplexerOutput {
                stdout: String::from_utf8_lossy(&result.stdout).into_owned(),
                stderr: String::from_utf8_lossy(&result.stderr).into_owned(),
                exit_code,
            }
        }
        fln_core::outcome::Outcome::Complete(Err(error)) => {
            MultiplexerOutput::failure(format!("leanc: {error}\n"), 1)
        }
        fln_core::outcome::Outcome::Inconclusive(reason) => {
            MultiplexerOutput::failure(format!("leanc: inconclusive: {reason:?}\n"), 1)
        }
        fln_core::outcome::Outcome::InternalFault(fault) => {
            MultiplexerOutput::failure(format!("leanc: internal fault: {fault:?}\n"), 1)
        }
    }
}

/// Detect a single unambiguous `-o <file>` output path for atomic same-filesystem
/// staging via [`fln_lake::d2_capsule::D2AtomicOutput`]. Skips staging when
/// depfile or temp-file generation (`-MD`/`-MMD`/`-M`/`-MM` without explicit
/// `-MF`, or `-save-temps`) derives sidecar paths from `-o`, when `-o` targets
/// `-` or `/dev/*`, when multiple `-o` flags or existing non-regular files
/// (symlinks, devices, directories) are present, or when the destination parent
/// does not exist (so the compiler itself emits its normal diagnostic).
fn detect_leanc_atomic_output(
    arguments: &[OsString],
    cwd: &Path,
) -> Option<fln_lake::d2_capsule::D2AtomicOutput> {
    let has_save_temps = arguments.iter().any(|arg| {
        arg.to_str()
            .is_some_and(|s| s == "-save-temps" || s.starts_with("-save-temps="))
    });
    if has_save_temps {
        return None;
    }
    let has_implicit_depfile = arguments
        .iter()
        .any(|arg| matches!(arg.to_str(), Some("-M" | "-MM" | "-MD" | "-MMD")))
        && !arguments.iter().any(|arg| {
            arg.to_str()
                .is_some_and(|s| s == "-MF" || s.starts_with("-MF"))
        });
    if has_implicit_depfile {
        return None;
    }
    let mut found: Option<(usize, &OsString)> = None;
    let mut i = 0;
    while i < arguments.len() {
        let Some(arg) = arguments[i].to_str() else {
            i += 1;
            continue;
        };
        if arg == "--" {
            break;
        }
        if matches!(
            arg,
            "-I" | "-L"
                | "-D"
                | "-U"
                | "-include"
                | "-imacros"
                | "-isystem"
                | "-idirafter"
                | "-iprefix"
                | "-iwithprefix"
                | "-iquote"
                | "-MF"
                | "-MT"
                | "-MQ"
                | "-Xlinker"
                | "-Xpreprocessor"
                | "-Xassembler"
                | "-x"
                | "-arch"
                | "-target"
                | "--target"
                | "-B"
        ) {
            i += 2;
            continue;
        }
        if arg == "-o" {
            let dest_idx = i + 1;
            let dest = arguments.get(dest_idx)?;
            if found.is_some() {
                return None;
            }
            found = Some((dest_idx, dest));
            i += 2;
            continue;
        }
        if arg.starts_with("-o") && arg.len() > 2 {
            // Attached `-o<path>`: leave verbatim.
            return None;
        }
        i += 1;
    }
    let (dest_idx, dest_os) = found?;
    let dest_str = dest_os.to_str()?;
    if dest_str.is_empty() || dest_str == "-" || dest_str.starts_with("/dev/") {
        return None;
    }
    let dest_path = PathBuf::from(dest_os);
    let resolved = if dest_path.is_absolute() {
        dest_path.clone()
    } else {
        cwd.join(&dest_path)
    };
    if let Ok(meta) = std::fs::symlink_metadata(&resolved)
        && (!meta.is_file() || meta.file_type().is_symlink())
    {
        return None;
    }
    if !resolved.parent().is_some_and(Path::is_dir) {
        return None;
    }
    Some(fln_lake::d2_capsule::D2AtomicOutput {
        flag: None,
        replace_arg_index: Some(dest_idx),
        final_destination: dest_path,
    })
}

fn leanc_cflags(prefix: &Path) -> String {
    #[cfg(target_os = "linux")]
    {
        format!(
            "-I {}/include -fstack-clash-protection -fPIC -fvisibility=hidden\n",
            prefix.display()
        )
    }
    #[cfg(target_os = "macos")]
    {
        format!(
            "-I {}/include -fPIC -fvisibility=hidden\n",
            prefix.display()
        )
    }
    #[cfg(windows)]
    {
        format!("-I {}/include\n", prefix.display())
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
    {
        format!("-I {}/include -fPIC\n", prefix.display())
    }
}

fn leanc_ldflags(prefix: &Path) -> String {
    let cflags = leanc_cflags(prefix);
    let cflags_trimmed = cflags.trim_end_matches(['\n', '\r']);
    #[cfg(target_os = "linux")]
    {
        format!(
            "{cflags_trimmed} -L {}/lib/lean -Wl,--start-group -lleancpp -lLean -Wl,--end-group -Wl,--start-group -lInit -lleanrt -Wl,--end-group -Wl,-Bstatic -lc++ -lc++abi -Wl,-Bdynamic -lLake -Wl,--as-needed -lgmp -Wl,--no-as-needed -lm -ldl -pthread\n",
            prefix.display()
        )
    }
    #[cfg(target_os = "macos")]
    {
        format!(
            "{cflags_trimmed} -L {}/lib/lean -lleancpp -lLean -lInit -lleanrt -lc++ -lLake -lgmp -lm -ldl -pthread\n",
            prefix.display()
        )
    }
    #[cfg(windows)]
    {
        format!(
            "{cflags_trimmed} -L {}/lib/lean -lleancpp -lLean -lInit -lleanrt -lLake -lgmp -lm -ldl -Wl,--whole-archive -lleanmanifest -Wl,--no-whole-archive\n",
            prefix.display()
        )
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
    {
        format!(
            "{cflags_trimmed} -L {}/lib/lean -lleancpp -lLean -lInit -lleanrt -lLake -lgmp -lm -ldl -pthread\n",
            prefix.display()
        )
    }
}

const LAKE_USAGE: &str = concat!(
    "Lake version 5.0.0-src (Lean version 4.36.0, FrankenLean personality)\n",
    "\n",
    "USAGE:\n",
    "  lake [OPTIONS] <COMMAND>\n",
    "\n",
    "COMMANDS:\n",
    "  new <name> <temp>     create a Lean package in a new directory\n",
    "  init <name> <temp>    create a Lean package in the current directory\n",
    "  build <targets>...    build targets\n",
    "  query <targets>...    build targets and output results\n",
    "  exe <exe> <args>...   execute a declared Lean program on Golem\n",
    "  check-build           check if any default build targets are configured\n",
    "  test                  test the package using the configured test driver\n",
    "  check-test            check if there is a properly configured test driver\n",
    "  lint                  lint the package\n",
    "  check-lint            check if there is a properly configured lint driver\n",
    "  clean                 remove build outputs\n",
    "  shake                 minimize imports in source files\n",
    "  env <cmd> <args>...   execute a command in Lake's environment\n",
    "  lean <file>           elaborate a Lean file in Lake's context\n",
    "  update                update dependencies and save them to the manifest\n",
    "  pack                  pack build artifacts into an archive for distribution\n",
    "  unpack                unpack build artifacts from an distributed archive\n",
    "  upload <tag>          upload build artifacts to a GitHub release\n",
    "  cache                 manage the Lake cache\n",
    "  script                manage and run workspace scripts\n",
    "  scripts               shorthand for `lake script list`\n",
    "  run <script>          shorthand for `lake script run`\n",
    "  translate-config      change language of the package configuration\n",
    "  serve                 start the Lean language server\n",
    "\n",
    "BASIC OPTIONS:\n",
    "  --version             print version and exit\n",
    "  --help, -h            print help of the program or a command and exit\n",
    "  --dir, -d=file        use the package configuration in a specific directory\n",
    "  --file, -f=file       use a specific file for the package configuration\n",
    "  -K key[=value]        set the configuration file option named key\n",
    "  --old                 only rebuild modified modules (ignore transitive deps)\n",
    "  --rehash, -H          hash all files for traces (do not trust `.hash` files)\n",
    "  --update              update dependencies on load (e.g., before a build)\n",
    "  --packages=file       JSON file of package entries that override the manifest\n",
    "  --reconfigure, -R     elaborate configuration files instead of using OLeans\n",
    "  --keep-toolchain      do not update toolchain on workspace update\n",
    "  --allow-empty         accept bare builds with no default targets configured\n",
    "  --no-build            exit immediately if a build target is not up-to-date\n",
    "  --no-cache            build packages locally; do not download build caches\n",
    "  --try-cache           attempt to download build caches for supported packages\n",
    "  --json, -J            output JSON-formatted results (in `lake query`)\n",
    "  --text                output results as plain text (in `lake query`)\n",
    "\n",
    "OUTPUT OPTIONS:\n",
    "  --quiet, -q           hide informational logs and the progress indicator\n",
    "  --verbose, -v         show trace logs (command invocations) and built targets\n",
    "  --ansi, --no-ansi     toggle the use of ANSI escape codes to prettify output\n",
    "  --log-level=lv        minimum log level to output on success\n",
    "                        (levels: trace, info, warning, error)\n",
    "  --fail-level=lv       minimum log level to fail a build (default: error)\n",
    "  --iofail              fail build if any I/O or other info is logged\n",
    "                        (same as --fail-level=info)\n",
    "  --wfail               fail build if warnings are logged\n",
    "                        (same as --fail-level=warning)\n",
    "\n",
    "\n",
    "See `lake help <command>` for more information on a specific command.\n",
    "\nFrankenLean builds checked +Module:olean and +Module:ilean facets,\n",
    "and supported +Module:ir facets. Module-system sources also provide\n",
    "+Module:olean.server, +Module:olean.private and +Module:ir.sig.\n",
    "Supported TOML/Lean fields cover package paths, library roots and executable\n",
    "roots. Lean terms are checked against real Init and evaluated by Golem.\n",
    "Default library, native executable and other build facets remain unavailable.\n",
    "lake exe runs configured roots and local Lean/TOML package libraries on Golem.\n",
    "lake test and lake lint run configured executable drivers with args after --.\n",
    "lake query builds supported module facets and prints their artifact paths.\n",
    "lake update resolves the local dependency graph and atomically writes its manifest.\n",
    "Builds recheck source. Imports default to --import-posture reuse-verified:\n",
    "a record of an earlier admission of the identical .olean bytes by the same\n",
    "admission authority is rebuilt and re-proved by logical root;\n",
    "--import-posture recheck admits them again. No built output is ever\n",
    "reused from disk.\n",
    "`check-build` loads the configuration and checks default-target presence.\n",
);

const LAKE_HELP_BUILD: &str = concat!(
    "Build targets\n",
    "\n",
    "USAGE:\n",
    "  lake build [<targets>...] [-o <mappings>]\n",
    "\n",
    "A target is specified with a string of the form:\n",
    "\n",
    "  [@[<package>]/][<target>|[+]<module>][:<facet>]\n",
    "\n",
    "See `lake help <command>` for more information on a specific command.\n",
    "\n+Module:lean checks the source path without compiling the module.\n",
    "With no target or default, --allow-empty suppresses the empty build warning.\n",
    "FrankenLean supports +Module:olean, +Module:ilean and supported +Module:ir\n",
    "exports for modules owned by a declared lean_lib.\n",
    "Module-system files also support +Module:olean.server, +Module:olean.private\n",
    "and +Module:ir.sig. Both IR facets build the matching IR family.\n",
    "The ilean facet emits checked editor metadata with its matching olean family;\n",
    "unsupported reference forms are reported before any output is replaced.\n",
    "A native lakefile.lean may define checked helpers, package srcDir/buildDir\n",
    "and lean_lib srcDir/roots, with @[default_target] and computed module names.\n",
    "lean_exe root/srcDir configure source execution through lake exe/exec.\n",
    "Local require paths may be checked FilePath terms. Mixed Lean/TOML\n",
    "dependencies build into their own output directories; a root manifest\n",
    "locks their selection. Remote dependencies and other build fields remain unavailable.\n",
    "Local source imports are built first; external imports (including implicit\n",
    "Init) are read from LEAN_PATH and the toolchain library and admitted by K1\n",
    "and the independent checker, or under the default --import-posture\n",
    "reuse-verified rebuilt from an earlier admission of the same bytes by the\n",
    "same admission authority and re-proved by logical root. Outputs are in\n",
    "buildDir/lib/lean.\n",
    "All selected sources must check and encode before any output is replaced.\n",
    "Source is bounded to 1 MiB and 256 modules; artifacts to 64 MiB.\n",
    "Default leanArts, executable facets, custom build\n",
    "settings and distinct external-import scopes remain unavailable.\n",
    "--jobs N checks up to N external modules at once (default: available\n",
    "cores, at most 8); the build does not depend on N.\n",
);

const LAKE_HELP_QUERY: &str = concat!(
    "Build targets and output results\n",
    "\n",
    "USAGE:\n",
    "  lake query [<targets>...]\n",
    "\n",
    "Builds a set of targets, reporting progress on standard error and outputting\n",
    "the results on standard out. Target results are output in the same order they\n",
    "are listed and end with a newline. If `--json` is set, results are formatted as\n",
    "JSON. Otherwise, they are printed as raw strings. Targets which do not have\n",
    "output configured will be printed as an empty string or `null`.\n",
    "\n",
    "See `lake help build` for information on and examples of targets.\n",
    "\nFrankenLean queries checked +Module:olean, +Module:ilean and supported\n",
    "+Module:ir facets and module-system +Module:olean.server, +Module:olean.private\n",
    "and +Module:ir.sig facets,\n",
    "including package-qualified modules. Results retain request order and\n",
    "duplicates. +Module:lean returns the source path. +Module:imports and\n",
    "+Module:transImports list direct and transitive workspace imports.\n",
    "Library:modules lists the library's modules in dependency order for\n",
    "declared roots and exact module globs. Directory globs are unavailable.\n",
    "JSON emits one path string or module name array per request.\n",
);

const LAKE_HELP_EXE: &str = concat!(
    "Execute a declared Lean program\n",
    "\n",
    "USAGE:\n",
    "  lake [--dir DIR] [--fln-max-steps N] [--fln-max-frames N] exe TARGET [ARG...]\n",
    "\n",
    "FrankenLean checks the configured root and its declared library imports,\n",
    "then runs main once on Golem. Every word after TARGET is a program argument,\n",
    "including options and --. Program output and its exit status are preserved.\n",
    "This executes checked source; it does not emit a native binary or satisfy\n",
    "the executable build facet. Lean/TOML local-path requirements are resolved\n",
    "transitively; each library source stays within its owning package.\n",
    "A root manifest locks dependency paths and configuration filenames.\n",
    "Package overrides, remote dependencies and custom build settings remain unavailable. Ordinary\n",
    "import admission and resource limits apply.\n",
    "Golem inherits the caller's environment; Lake's augmented subprocess\n",
    "environment is not installed by this source-execution route.\n",
);

const LAKE_HELP_LEAN: &str = concat!(
    "Elaborate a Lean file in Lake's context\n",
    "\nUSAGE:\n  lake [--dir DIR] lean FILE [-- LEAN-OPTIONS...]\n\n",
    "FrankenLean checks the file and its transitive declared package imports\n",
    "with the native source engine. Source commands such as #check and #eval\n",
    "retain their ordinary Lean output; a definition of main is not invoked.\n",
    "FILE is relative to the caller's directory, including when --dir selects\n",
    "a different workspace. Library and executable source directories, local\n",
    "dependencies and materialized locked Git dependencies use the same\n",
    "configuration and ownership rules as lake build and lake exe.\n",
    "Forwarded --threads/-j, --quiet/-q, --max-bytes, --fln-max-steps and\n",
    "--fln-max-frames are supported. Other forwarded Lean modes and options\n",
    "are rejected before configuration evaluation. Source checking does not\n",
    "publish build artifacts or launch an upstream Lean process.\n",
);

const LAKE_HELP_TEST: &str = concat!(
    "Test the workspace's root package using its configured test driver\n",
    "\nUSAGE:\n  lake test [-- <args>...]\n\n",
    "Set testDriver in lakefile.toml or lakefile.lean, or mark a Lean executable\n",
    "@[test_driver]. testDriverArgs are prepended to the arguments after --.\n",
    "An unqualified driver belongs to the root package; package/name selects\n",
    "a dependency's executable. Main is checked and executed once on Golem;\n",
    "its stdout, stderr and exit status are preserved. No native binary is emitted.\n",
    "Script drivers and default library build facets remain unavailable.\n",
    "The source execution, environment and resource bounds of lake exe apply.\n",
);

const LAKE_HELP_LINT: &str = concat!(
    "Lint the workspace's root package using its configured lint driver\n",
    "\nUSAGE:\n  lake lint [-- <args>...]\n\n",
    "Set lintDriver in lakefile.toml or lakefile.lean, or mark a Lean executable\n",
    "@[lint_driver]. lintDriverArgs are prepended to the arguments after --.\n",
    "An unqualified driver belongs to the root package; package/name selects\n",
    "a dependency's executable. Main is checked and executed once on Golem;\n",
    "its stdout, stderr and exit status are preserved. No native binary is emitted.\n",
    "Script drivers and builtin environment linting remain unavailable.\n",
    "The source execution, environment and resource bounds of lake exe apply.\n",
);

const LAKE_HELP_ENV: &str = concat!(
    "Execute a command in Lake's environment\n",
    "\n",
    "USAGE:\n",
    "  lake env [<cmd>] [<args>...]\n",
    "\n",
    "Spawns a new process executing `cmd` with the given `args` and with\n",
    "the environment set based on the detected Lean/Lake installations and\n",
    "the workspace configuration (if it exists).\n",
    "Checked local and materialized locked dependencies contribute their build\n",
    "and library source directories in Lake's workspace order. Existing search\n",
    "paths are retained. Every argument after cmd belongs to that command,\n",
    "including options; its stdin, stdout, stderr and exit status are preserved.\n",
);

/// Separate a program's argv before any Lake option pre-pass. The pin
/// processes leading options before the command and before its target, then
/// gives every remaining word to the executable or explicit env command unchanged.
fn lake_forwarded_arguments(arguments: &mut Vec<OsString>) -> (Vec<OsString>, Vec<OsString>) {
    let mut command = None;
    let mut options = true;
    let mut index = 0usize;
    while index < arguments.len() {
        let argument = arguments[index].to_string_lossy();
        if options && argument == "--" {
            if command == Some("env") {
                // Lake stores these as subArgs. `env` has no command before
                // this separator and does not consume subArgs, so it lists.
                arguments.truncate(index);
                return (Vec::new(), Vec::new());
            }
            options = false;
            index += 1;
            continue;
        }
        if options && argument.starts_with('-') && argument != "-" {
            let takes_value = matches!(
                argument.as_ref(),
                "--import-posture" | "--jobs" | "--fln-max-steps" | "--fln-max-frames"
            ) || lake_option_takes_next_argument(&argument);
            index += 1 + usize::from(takes_value);
            continue;
        }
        if let Some(command) = command {
            return if command == "env" {
                (Vec::new(), arguments.split_off(index))
            } else {
                (arguments.split_off(index + 1), Vec::new())
            };
        }
        command = match argument.as_ref() {
            "exe" | "exec" => Some("exe"),
            "env" => Some("env"),
            _ => return (Vec::new(), Vec::new()),
        };
        options = true;
        index += 1;
    }
    (Vec::new(), Vec::new())
}

/// Run FrankenLean's bounded native `lake` personality (plan §17.1).
pub fn run_lake(arguments: impl IntoIterator<Item = OsString>) -> MultiplexerOutput {
    let mut arguments: Vec<OsString> = arguments.into_iter().collect();
    if arguments.is_empty() {
        return MultiplexerOutput::success(LAKE_USAGE.to_owned());
    }
    let (executable_arguments, environment_arguments) = lake_forwarded_arguments(&mut arguments);
    // Parse posture only at actual Lake option positions. A pre-pass would
    // steal option-like directory values and miss options after a global `--`.
    let mut import_posture = None;
    let mut dir: Option<PathBuf> = None;
    let mut iter = arguments.into_iter();
    let mut command: Option<String> = None;
    let mut command_args: Vec<String> = Vec::new();
    let mut lean_arguments = Vec::new();
    let mut driver_arguments = Vec::new();
    let mut is_json = false;
    let mut allow_empty = false;
    let mut quiet = None;
    let mut ignored_options = Vec::new();
    // `lake build --jobs N`: external `.olean` closure modules checked at once.
    let mut jobs: Option<std::num::NonZeroUsize> = None;
    let mut vm_options = VmLimitOptions::default();
    let mut options = true;

    while let Some(arg) = iter.next() {
        let Some(s) = arg.to_str() else {
            return lake_operation_failure(
                "fln.lake-exe/1",
                "Lake options and target names must be valid UTF-8",
                false,
                is_json,
            );
        };
        if options && s == "--" {
            if command.as_deref() == Some("lean") {
                lean_arguments.extend(iter);
                break;
            }
            if matches!(command.as_deref(), Some("test" | "lint")) {
                driver_arguments.extend(iter);
                break;
            }
            options = false;
            continue;
        }
        if !options {
            if command.is_none() {
                command = Some(s.to_owned());
                // Lake also processes leading options after its command.
                options = true;
            } else {
                command_args.push(s.to_owned());
            }
            continue;
        }
        let posture_value = if s == "--import-posture" {
            let Some(value) = iter.next() else {
                return lake_operation_failure(
                    "fln.lake-build/2",
                    "--import-posture requires `recheck` or `reuse-verified`",
                    false,
                    is_json,
                );
            };
            Some(value)
        } else {
            s.strip_prefix("--import-posture=").map(OsString::from)
        };
        if let Some(value) = posture_value {
            if import_posture.is_some() {
                return lake_operation_failure(
                    "fln.lake-build/2",
                    "--import-posture may be supplied at most once",
                    false,
                    is_json,
                );
            }
            let parsed = value
                .to_str()
                .ok_or_else(|| "--import-posture is not UTF-8".to_owned())
                .and_then(ImportPosture::parse);
            match parsed {
                Ok(posture) => import_posture = Some(posture),
                Err(detail) => {
                    return lake_operation_failure("fln.lake-build/2", &detail, false, is_json);
                }
            }
            continue;
        }
        match vm_options.take(&arg, &mut iter) {
            Ok(true) => continue,
            Ok(false) => {}
            Err(UsageError(detail)) => {
                return lake_operation_failure("fln.lake-exe/1", &detail, false, is_json);
            }
        }
        let jobs_value = if s == "--jobs" {
            let Some(value) = iter.next() else {
                return lake_operation_failure(
                    "fln.lake-build/2",
                    "--jobs requires a following thread count",
                    false,
                    is_json,
                );
            };
            Some(value)
        } else {
            s.strip_prefix("--jobs=").map(OsString::from)
        };
        if let Some(value) = jobs_value {
            let parsed = if jobs.is_some() {
                Err(UsageError("--jobs may be supplied at most once".to_owned()))
            } else {
                parse_jobs_count(&value)
            };
            match parsed {
                Ok(count) => jobs = Some(count),
                Err(UsageError(detail)) => {
                    return lake_operation_failure("fln.lake-build/2", &detail, false, is_json);
                }
            }
            continue;
        }
        if s == "--help" || s == "-h" {
            let help = match command.as_deref() {
                Some("exe" | "exec") => LAKE_HELP_EXE,
                Some("lean") => LAKE_HELP_LEAN,
                Some("query") => LAKE_HELP_QUERY,
                Some("env") => LAKE_HELP_ENV,
                Some("test") => LAKE_HELP_TEST,
                Some("lint") => LAKE_HELP_LINT,
                _ => LAKE_USAGE,
            };
            return MultiplexerOutput::success(help.to_owned());
        }
        if s == "--version" {
            return MultiplexerOutput::success(format!(
                "Lake version 5.0.0-src (Lean version {}, FrankenLean personality {})\n",
                fln::OLEAN_PIN_TAG
                    .strip_prefix('v')
                    .unwrap_or(fln::OLEAN_PIN_TAG),
                env!("CARGO_PKG_VERSION"),
            ));
        }
        if s == "--json" || s == "-J" {
            is_json = true;
            continue;
        }
        if s == "--text" {
            is_json = false;
            continue;
        }
        if s == "--dir" || s == "-d" {
            let Some(dir_val) = iter.next() else {
                return MultiplexerOutput::failure(
                    "error: missing directory value\n".to_owned(),
                    1,
                );
            };
            dir = Some(PathBuf::from(dir_val));
            continue;
        }
        if let Some(rest) = s.strip_prefix("--dir=") {
            dir = Some(PathBuf::from(rest));
            continue;
        }
        if let Some(rest) = s.strip_prefix("-d=") {
            dir = Some(PathBuf::from(rest));
            continue;
        }
        if matches!(s, "--quiet" | "-q") {
            quiet = Some(s.to_owned());
            continue;
        }
        if s == "--allow-empty" {
            allow_empty = true;
            continue;
        }
        if let Some(refusal) = lake_unknown_option(s) {
            return MultiplexerOutput::failure(refusal, 1);
        }
        if s.starts_with('-') {
            if let Some(operation @ ("build" | "query")) = command.as_deref() {
                return lake_operation_failure(
                    if operation == "query" {
                        "fln.lake-query/1"
                    } else {
                        "fln.lake-build/2"
                    },
                    &format!("{operation} option `{s}` is unavailable"),
                    true,
                    is_json,
                );
            }
            // An option the pin defines and this build does not act on. If
            // the pin gives it a value, that value is not a command.
            if lake_option_takes_next_argument(s) {
                iter.next();
            }
            ignored_options.push(s.to_owned());
            continue;
        }
        if command.is_none() {
            command = Some(s.to_owned());
        } else {
            command_args.push(s.to_owned());
        }
    }

    if let Some(d) = &dir
        && !d.exists()
    {
        return MultiplexerOutput::failure(
            format!(
                "error: package directory '{}' does not exist\n",
                d.display()
            ),
            1,
        );
    }

    let Some(cmd) = command else {
        return MultiplexerOutput::success(LAKE_USAGE.to_owned());
    };
    // Executables and drivers already emit only diagnostics and user streams.
    // Keep rejecting unsupported options on the other personalities.
    if !matches!(
        cmd.as_str(),
        "build" | "query" | "exe" | "exec" | "test" | "lint"
    ) && let Some(flag) = quiet.take()
    {
        ignored_options.push(flag);
    }
    let import_posture = import_posture.unwrap_or(ImportPosture::ReuseVerified);

    if cmd == "help" {
        if let Some(sub) = command_args.first() {
            match sub.as_str() {
                "build" => return MultiplexerOutput::success(LAKE_HELP_BUILD.to_owned()),
                "query" => return MultiplexerOutput::success(LAKE_HELP_QUERY.to_owned()),
                "env" => return MultiplexerOutput::success(LAKE_HELP_ENV.to_owned()),
                "exe" | "exec" => return MultiplexerOutput::success(LAKE_HELP_EXE.to_owned()),
                "lean" => return MultiplexerOutput::success(LAKE_HELP_LEAN.to_owned()),
                "test" => return MultiplexerOutput::success(LAKE_HELP_TEST.to_owned()),
                "lint" => return MultiplexerOutput::success(LAKE_HELP_LINT.to_owned()),
                _ => return MultiplexerOutput::success(format!("Help for lake {sub}\n")),
            }
        }
        return MultiplexerOutput::success(LAKE_USAGE.to_owned());
    }

    if vm_options.supplied() && !matches!(cmd.as_str(), "exe" | "exec" | "lean" | "test" | "lint") {
        return lake_operation_failure(
            "fln.lake-exe/1",
            "Golem execution limits require lake exe, lake lean, lake test or lake lint",
            false,
            is_json,
        );
    }

    match cmd.as_str() {
        "serve" => serve_lsp(),
        "build" | "query" => {
            if let Some(option) = ignored_options.first() {
                return lake_operation_failure(
                    if cmd == "query" {
                        "fln.lake-query/1"
                    } else {
                        "fln.lake-build/2"
                    },
                    &format!("{cmd} option `{option}` is unavailable"),
                    true,
                    is_json,
                );
            }
            let target_dir = dir.unwrap_or_else(|| PathBuf::from("."));
            lake_build::run(
                target_dir,
                command_args,
                is_json,
                jobs.unwrap_or_else(default_import_jobs),
                import_posture,
                if cmd == "query" {
                    lake_build::BuildCommand::Query
                } else {
                    lake_build::BuildCommand::Build {
                        quiet: quiet.is_some(),
                        allow_empty,
                    }
                },
            )
        }
        "clean" => {
            let target_dir = dir.unwrap_or_else(|| PathBuf::from("."));
            match fln_lake::clean(&target_dir) {
                Err(err) if err.is_unavailable() => {
                    lake_not_implemented("clean", &err.to_string(), is_json)
                }
                Ok(report) => {
                    if is_json {
                        MultiplexerOutput::success(format!(
                            "{{\"schema\":\"fln.lake-clean/1\",\"status\":\"success\",\"dir\":{},\"build_dir_removed\":{}}}\n",
                            json_string(&target_dir.display().to_string()),
                            report.build_dir_removed
                        ))
                    } else {
                        MultiplexerOutput::success(String::new())
                    }
                }
                Err(err) => {
                    if is_json {
                        MultiplexerOutput::failure(
                            format!(
                                "{{\"schema\":\"fln.lake-clean/1\",\"status\":\"error\",\"error\":{}}}\n",
                                json_string(&err.to_string())
                            ),
                            1,
                        )
                    } else {
                        MultiplexerOutput::failure(format!("{err}\n"), 1)
                    }
                }
            }
        }
        "init" => {
            let target_dir = dir.unwrap_or_else(|| PathBuf::from("."));
            let pkg_name = if let Some(name) = command_args.first() {
                name.clone()
            } else {
                target_dir
                    .file_name()
                    .and_then(|n| n.to_str())
                    .unwrap_or("pkg")
                    .to_owned()
            };
            let template = command_args.get(1).map(|s| s.as_str());
            match fln_lake::init_package(
                &target_dir,
                &pkg_name,
                template,
                fln_lake::LakeConfigFormat::Toml,
            ) {
                Err(err) if err.is_unavailable() => {
                    lake_not_implemented("init", &err.to_string(), is_json)
                }
                Ok(()) => {
                    if is_json {
                        MultiplexerOutput::success(format!(
                            "{{\"schema\":\"fln.lake-init/1\",\"status\":\"success\",\"package\":{},\"dir\":{}}}\n",
                            json_string(&pkg_name),
                            json_string(&target_dir.display().to_string())
                        ))
                    } else {
                        MultiplexerOutput::success(String::new())
                    }
                }
                Err(err) => {
                    if is_json {
                        MultiplexerOutput::failure(
                            format!(
                                "{{\"schema\":\"fln.lake-init/1\",\"status\":\"error\",\"error\":{}}}\n",
                                json_string(&err.to_string())
                            ),
                            1,
                        )
                    } else {
                        MultiplexerOutput::failure(format!("{err}\n"), 1)
                    }
                }
            }
        }
        "new" => {
            let parent_dir = dir.unwrap_or_else(|| PathBuf::from("."));
            let Some(pkg_name) = command_args.first() else {
                return MultiplexerOutput::failure(
                    "error: missing package name for lake new\n".to_owned(),
                    1,
                );
            };
            let template = command_args.get(1).map(|s| s.as_str());
            match fln_lake::new_package(
                &parent_dir,
                pkg_name,
                template,
                fln_lake::LakeConfigFormat::Toml,
            ) {
                Err(err) if err.is_unavailable() => {
                    lake_not_implemented("new", &err.to_string(), is_json)
                }
                Ok(created_dir) => {
                    if is_json {
                        MultiplexerOutput::success(format!(
                            "{{\"schema\":\"fln.lake-new/1\",\"status\":\"success\",\"package\":{},\"dir\":{}}}\n",
                            json_string(pkg_name),
                            json_string(&created_dir.display().to_string())
                        ))
                    } else {
                        MultiplexerOutput::success(String::new())
                    }
                }
                Err(err) => {
                    if is_json {
                        MultiplexerOutput::failure(
                            format!(
                                "{{\"schema\":\"fln.lake-new/1\",\"status\":\"error\",\"error\":{}}}\n",
                                json_string(&err.to_string())
                            ),
                            1,
                        )
                    } else {
                        MultiplexerOutput::failure(format!("{err}\n"), 1)
                    }
                }
            }
        }
        "update" | "upgrade" => {
            if let Some(option) = ignored_options.first() {
                return lake_not_implemented(
                    &cmd,
                    &format!("update option `{option}` is unavailable"),
                    is_json,
                );
            }
            if !command_args.is_empty() {
                return lake_not_implemented(
                    &cmd,
                    "selective dependency updates are unavailable; omit package names to refresh the whole local dependency graph",
                    is_json,
                );
            }
            let target_dir = dir.unwrap_or_else(|| PathBuf::from("."));
            lake_build::update_manifest(
                target_dir,
                is_json,
                jobs.unwrap_or_else(default_import_jobs),
                import_posture,
                &cmd,
            )
        }
        "exe" | "exec" => {
            let Some(target) = command_args.first() else {
                return MultiplexerOutput::failure(
                    "error: missing executable target\n".to_owned(),
                    1,
                );
            };
            if let Some(option) = ignored_options.first() {
                return lake_operation_failure(
                    "fln.lake-exe/1",
                    &format!("executable option `{option}` is unavailable"),
                    true,
                    is_json,
                );
            }
            lake_build::run_executable(
                dir.unwrap_or_else(|| PathBuf::from(".")),
                lake_build::ExecutableSelection::Named(target.clone()),
                executable_arguments,
                is_json,
                jobs.unwrap_or(std::num::NonZeroUsize::MIN),
                import_posture,
                vm_options.limits,
            )
        }
        "test" | "lint" => {
            let (kind, schema) = if cmd == "test" {
                (lake_build::DriverKind::Test, "fln.lake-test/1")
            } else {
                (lake_build::DriverKind::Lint, "fln.lake-lint/1")
            };
            if let Some(option) = ignored_options.first() {
                return lake_operation_failure(
                    schema,
                    &format!("{cmd} option `{option}` is unavailable"),
                    true,
                    is_json,
                );
            }
            if !command_args.is_empty() {
                return lake_operation_failure(
                    schema,
                    &format!(
                        "unexpected arguments: {} (driver arguments must follow --)",
                        command_args.join(" ")
                    ),
                    false,
                    is_json,
                );
            }
            lake_build::run_executable(
                dir.unwrap_or_else(|| PathBuf::from(".")),
                lake_build::ExecutableSelection::Driver(kind),
                driver_arguments,
                is_json,
                jobs.unwrap_or(std::num::NonZeroUsize::MIN),
                import_posture,
                vm_options.limits,
            )
        }
        "lean" => {
            if let Some(option) = ignored_options.first() {
                return lake_operation_failure(
                    "fln.lake-lean/1",
                    &format!("source-check option `{option}` is unavailable"),
                    true,
                    is_json,
                );
            }
            if command_args.len() != 1 {
                return lake_operation_failure(
                    "fln.lake-lean/1",
                    "lake lean requires exactly one Lean file before --",
                    false,
                    is_json,
                );
            }
            // Reuse the ordinary Lean option parser, so unsupported flags,
            // conflicting modes and invalid limits fail before a Lean package
            // configuration can execute. Arguments after -- belong to Lean.
            let mut arguments: Vec<OsString> =
                command_args.into_iter().map(OsString::from).collect();
            if let Some(jobs) = jobs {
                arguments.push(format!("--threads={jobs}").into());
            }
            if vm_options.steps_seen {
                arguments.push(format!("--fln-max-steps={}", vm_options.limits.max_steps).into());
            }
            if vm_options.frames_seen {
                arguments
                    .push(format!("--fln-max-frames={}", vm_options.limits.max_stack_depth).into());
            }
            arguments.extend(lean_arguments);
            match parse_lean_command(arguments) {
                Ok(LeanCommand::Source {
                    path,
                    max_bytes,
                    import_jobs,
                    vm_limits,
                }) => lake_build::run_source(
                    dir.unwrap_or_else(|| PathBuf::from(".")),
                    path,
                    is_json,
                    max_bytes,
                    import_jobs,
                    import_posture,
                    vm_limits,
                ),
                Ok(_) => lake_operation_failure(
                    "fln.lake-lean/1",
                    "lake lean requires source checking; forwarded Lean modes are unavailable",
                    true,
                    is_json,
                ),
                Err(UsageError(detail)) => {
                    lake_operation_failure("fln.lake-lean/1", &detail, false, is_json)
                }
            }
        }
        "env" => {
            if let Some(option) = ignored_options.first() {
                return lake_operation_failure(
                    "fln.lake-env/1",
                    &format!("environment option `{option}` is unavailable"),
                    true,
                    is_json,
                );
            }
            lake_build::run_environment(
                dir.unwrap_or_else(|| PathBuf::from(".")),
                environment_arguments,
                is_json,
                jobs.unwrap_or(std::num::NonZeroUsize::MIN),
                import_posture,
            )
        }
        "check-build" => {
            if !command_args.is_empty() {
                return lake_operation_failure(
                    "fln.lake-check-build/1",
                    "lake check-build accepts no target arguments",
                    false,
                    is_json,
                );
            }
            let target_dir = dir.unwrap_or_else(|| PathBuf::from("."));
            // The pinned Lake command tests only default-target presence. It is
            // neither a dry build nor a source/type/target validity check.
            let mut configuration_imports = None;
            let discovered = match fln_lake::LakeConfig::discover(&target_dir) {
                Err(fln_lake::LakeDiscoveryError::LeanConfigUnsupported(_)) => {
                    if let Some(option) = ignored_options.first() {
                        return lake_operation_failure(
                            "fln.lake-check-build/1",
                            &format!("configuration option `{option}` is unavailable"),
                            true,
                            is_json,
                        );
                    }
                    match lake_build::lean_configuration_for_presence(
                        target_dir,
                        is_json,
                        jobs.unwrap_or_else(default_import_jobs),
                        import_posture,
                    ) {
                        Ok((config, report)) => {
                            configuration_imports = Some(report);
                            Ok(config)
                        }
                        Err(output) => return output,
                    }
                }
                other => other,
            };
            match discovered {
                Ok(config) => {
                    if config.default_targets.is_empty() {
                        return lake_operation_failure(
                            "fln.lake-check-build/1",
                            "no default build targets are configured",
                            false,
                            is_json,
                        );
                    }
                    if is_json {
                        let targets_json = config
                            .default_targets
                            .iter()
                            .map(|s| json_string(s))
                            .collect::<Vec<_>>()
                            .join(",");
                        let configuration_imports = configuration_imports
                            .as_ref()
                            .map(|report| {
                                format!(
                                    ",\"configuration_imports\":[{{{}}}]",
                                    source_check::posture_json(report)
                                )
                            })
                            .unwrap_or_default();
                        MultiplexerOutput::success(format!(
                            "{{\"schema\":\"fln.lake-check-build/1\",\"status\":\"success\",\"check\":\"default-target-presence\",\"package\":{},\"targets\":[{targets_json}]{configuration_imports}}}\n",
                            json_string(&config.name)
                        ))
                    } else {
                        MultiplexerOutput::success(String::new())
                    }
                }
                Err(fln_lake::LakeDiscoveryError::NotFound(p)) => MultiplexerOutput::failure(
                    format!(
                        "error: no such file or directory (error code: 2)\n  file: {}\n",
                        p.join("lakefile.lean").display()
                    ),
                    1,
                ),
                Err(err) => lake_operation_failure(
                    "fln.lake-check-build/1",
                    &err.to_string(),
                    matches!(err, fln_lake::LakeDiscoveryError::LeanConfigUnsupported(_)),
                    is_json,
                ),
            }
        }
        other if lake_pinned_top_commands().contains(other) => lake_not_implemented(
            other,
            "this pinned Lake command is not implemented in this build (plan §13.3)",
            is_json,
        ),
        unknown => MultiplexerOutput::failure(format!("error: unknown command '{unknown}'\n"), 1),
    }
}

/// Rendered C-family streams plus the exact structured value that authorized them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CliProjection {
    pub stdout: String,
    pub stderr: String,
    pub exit: ExitClass,
    pub semantic: ProjectionSnapshot,
}

fn mode_name(mode: Mode) -> &'static str {
    match mode {
        Mode::Faithful => "faithful",
        Mode::Sound => "sound",
        Mode::Frontier => "frontier",
    }
}

fn projected_path(path: &str, policy: DiagnosticPathPolicy) -> &str {
    match policy {
        DiagnosticPathPolicy::Preserve => path,
        DiagnosticPathPolicy::Basename => path
            .rsplit(['/', '\\'])
            .find(|component| !component.is_empty())
            .unwrap_or(path),
    }
}

fn validate_request(request: ProjectionRequest) -> Result<(), ProjectionRefusal> {
    request
        .validated_product_class()
        .map_err(ProjectionRefusal::Mode)?;
    match request.frontend {
        DiagnosticFrontend::Cli => {
            if request.format != DiagnosticFormat::Human {
                return Err(ProjectionRefusal::UnsupportedFormat {
                    frontend: request.frontend,
                    format: request.format,
                });
            }
        }
        DiagnosticFrontend::Json => {
            if !matches!(
                request.format,
                DiagnosticFormat::Json | DiagnosticFormat::Ndjson
            ) {
                return Err(ProjectionRefusal::UnsupportedFormat {
                    frontend: request.frontend,
                    format: request.format,
                });
            }
            if request.color != DiagnosticColorPolicy::Never {
                return Err(ProjectionRefusal::UnsupportedColor {
                    frontend: request.frontend,
                    color: request.color,
                });
            }
        }
        actual => {
            return Err(ProjectionRefusal::Frontend {
                expected: DiagnosticFrontend::Cli,
                actual,
            });
        }
    }
    if !matches!(
        request.channel,
        DiagnosticChannel::Stdout | DiagnosticChannel::Stderr
    ) {
        return Err(ProjectionRefusal::UnsupportedChannel {
            frontend: request.frontend,
            channel: request.channel,
        });
    }
    Ok(())
}

fn append_bounded(target: &mut String, value: &BoundedText, label: &str) {
    target.push_str(value.text());
    if value.truncated() {
        target.push_str(&format!(
            "\n[{label} truncated after {} bytes; typed links retained]",
            BoundedText::LIMIT
        ));
    }
}

fn colored_kind(kind: &str, severity: Severity, color: DiagnosticColorPolicy) -> String {
    if color == DiagnosticColorPolicy::Never {
        return kind.to_string();
    }
    let code = match severity {
        Severity::Error => 31,
        Severity::Warning => 33,
        Severity::Information => 36,
    };
    format!("\u{1b}[{code}m{kind}\u{1b}[0m")
}

fn append_sound_links(text: &mut String, diagnostic: &StructuredDiagnostic) {
    text.push_str(&format!(
        "\n[behavior note: {DIAGNOSTIC_SOUND_BEHAVIOR_NOTE_NAME}]"
    ));
    text.push_str(&format!("\n[typed cause: {}]", diagnostic.cause_class));
    for related in &diagnostic.related {
        text.push_str("\n[related: ");
        text.push_str(related.file_name.text());
        text.push_str(&format!(
            ":{}:{}-{}:{} ",
            related.start.line, related.start.column, related.end.line, related.end.column
        ));
        append_bounded(text, &related.label, "related label");
        text.push(']');
    }
    for evidence in &diagnostic.evidence {
        text.push_str("\n[evidence: ");
        append_bounded(text, evidence, "evidence");
        text.push(']');
    }
    if diagnostic.omitted_related > 0 {
        text.push_str(&format!(
            "\n[related spans omitted: {}]",
            diagnostic.omitted_related
        ));
    }
    if diagnostic.omitted_evidence > 0 {
        text.push_str(&format!(
            "\n[evidence links omitted: {}]",
            diagnostic.omitted_evidence
        ));
    }
}

/// `mkErrorStringWithPos` plus `SerialMessage.toString` for v4.32.0.
///
/// Faithful mode adds no local wording. Sound/frontier wording is an explicit
/// projection trailer and cannot alter the frame, severity, or typed cause.
pub fn render_human_diagnostic(
    diagnostic: &StructuredDiagnostic,
    request: ProjectionRequest,
) -> String {
    let mut body = String::new();
    append_bounded(&mut body, &diagnostic.body, "diagnostic body");
    if !matches!(request.mode, Mode::Faithful) {
        append_sound_links(&mut body, diagnostic);
    }
    let mut text = body;
    if !diagnostic.caption.text().is_empty() {
        let mut captioned = String::new();
        append_bounded(&mut captioned, &diagnostic.caption, "caption");
        captioned.push_str(":\n");
        captioned.push_str(&text);
        text = captioned;
    }
    if diagnostic.severity != Severity::Information {
        let path = projected_path(diagnostic.file_name.text(), request.path);
        let end = diagnostic
            .end_pos
            .map(|position| format!("-{}:{}", position.line, position.column))
            .unwrap_or_default();
        let kind = colored_kind(
            diagnostic.severity.as_str(),
            diagnostic.severity,
            request.color,
        );
        let label = diagnostic
            .error_name
            .as_ref()
            .map(|name| format!(" {kind}({name}):"))
            .unwrap_or_else(|| format!(" {kind}:"));
        text = format!(
            "{path}:{}:{}{end}:{label} {text}",
            diagnostic.pos.line, diagnostic.pos.column
        );
    }
    if text.is_empty() || !text.ends_with('\n') {
        text.push('\n');
    }
    text
}

fn render_inconclusive(value: &StructuredInconclusive) -> String {
    let mut text = format!("inconclusive ({}): ", value.cause_class);
    append_bounded(&mut text, &value.detail, "inconclusive detail");
    if let Some(diagnostic) = &value.diagnostic {
        text.push_str(&format!("\n[typed cause: {}] ", diagnostic.class_name));
        append_bounded(&mut text, &diagnostic.body, "diagnostic cause");
    }
    if let Some(progress) = &value.progress {
        text.push_str("\n[progress: ");
        append_bounded(&mut text, progress, "progress");
        text.push(']');
    }
    text.push('\n');
    text
}

fn render_internal_fault(value: &StructuredInternalFault) -> String {
    let mut text = format!("internal fault ({}): ", value.invariant);
    append_bounded(&mut text, &value.detail, "internal fault detail");
    if let Some(evidence) = &value.evidence {
        text.push_str("\n[evidence: ");
        append_bounded(&mut text, evidence, "internal fault evidence");
        text.push(']');
    }
    text.push('\n');
    text
}

fn render_human(snapshot: &ProjectionSnapshot, request: ProjectionRequest) -> String {
    match snapshot {
        ProjectionSnapshot::Complete { diagnostics } => diagnostics
            .iter()
            .map(|diagnostic| render_human_diagnostic(diagnostic, request))
            .collect(),
        ProjectionSnapshot::Inconclusive(value) => render_inconclusive(value),
        ProjectionSnapshot::InternalFault(value) => render_internal_fault(value),
    }
}

fn json_string(value: &str) -> String {
    let mut encoded = String::with_capacity(value.len() + 2);
    encoded.push('"');
    for character in value.chars() {
        match character {
            '"' => encoded.push_str("\\\""),
            '\\' => encoded.push_str("\\\\"),
            '\n' => encoded.push_str("\\n"),
            '\r' => encoded.push_str("\\r"),
            '\t' => encoded.push_str("\\t"),
            '\u{08}' => encoded.push_str("\\b"),
            '\u{0c}' => encoded.push_str("\\f"),
            character if character <= '\u{1f}' => {
                encoded.push_str(&format!("\\u{:04x}", u32::from(character)));
            }
            character => encoded.push(character),
        }
    }
    encoded.push('"');
    encoded
}

fn bounded_json(value: &BoundedText) -> String {
    format!(
        "{{\"text\":{},\"truncated\":{}}}",
        json_string(value.text()),
        value.truncated()
    )
}

fn related_json(span: &RelatedSpan, path: DiagnosticPathPolicy) -> String {
    format!(
        concat!(
            "{{\"file\":{},\"start\":{{\"line\":{},\"column\":{}}},",
            "\"end\":{{\"line\":{},\"column\":{}}},\"label\":{}}}"
        ),
        json_string(projected_path(span.file_name.text(), path)),
        span.start.line,
        span.start.column,
        span.end.line,
        span.end.column,
        bounded_json(&span.label)
    )
}

fn diagnostic_json(diagnostic: &StructuredDiagnostic, request: ProjectionRequest) -> String {
    let end = diagnostic
        .end_pos
        .map(|position| {
            format!(
                "{{\"line\":{},\"column\":{}}}",
                position.line, position.column
            )
        })
        .unwrap_or_else(|| "null".to_string());
    let error_name = diagnostic
        .error_name
        .as_deref()
        .map(json_string)
        .unwrap_or_else(|| "null".to_string());
    let related = diagnostic
        .related
        .iter()
        .map(|span| related_json(span, request.path))
        .collect::<Vec<_>>()
        .join(",");
    let evidence = diagnostic
        .evidence
        .iter()
        .map(bounded_json)
        .collect::<Vec<_>>()
        .join(",");
    format!(
        concat!(
            "{{\"file\":{},\"position\":{{\"line\":{},\"column\":{}}},",
            "\"endPosition\":{},\"severity\":{},\"errorName\":{},\"caption\":{},",
            "\"body\":{},\"causeClass\":{},\"related\":[{}],\"evidence\":[{}],",
            "\"omittedRelated\":{},\"omittedEvidence\":{}}}"
        ),
        json_string(projected_path(diagnostic.file_name.text(), request.path)),
        diagnostic.pos.line,
        diagnostic.pos.column,
        end,
        json_string(diagnostic.severity.as_str()),
        error_name,
        bounded_json(&diagnostic.caption),
        bounded_json(&diagnostic.body),
        json_string(diagnostic.cause_class),
        related,
        evidence,
        diagnostic.omitted_related,
        diagnostic.omitted_evidence
    )
}

fn inconclusive_json(value: &StructuredInconclusive) -> String {
    let diagnostic = value
        .diagnostic
        .as_ref()
        .map(|diagnostic| {
            format!(
                "{{\"causeClass\":{},\"body\":{}}}",
                json_string(diagnostic.class_name),
                bounded_json(&diagnostic.body)
            )
        })
        .unwrap_or_else(|| "null".to_string());
    let progress = value
        .progress
        .as_ref()
        .map(bounded_json)
        .unwrap_or_else(|| "null".to_string());
    format!(
        "{{\"causeClass\":{},\"detail\":{},\"diagnostic\":{},\"progress\":{}}}",
        json_string(value.cause_class),
        bounded_json(&value.detail),
        diagnostic,
        progress
    )
}

fn internal_fault_json(value: &StructuredInternalFault) -> String {
    let evidence = value
        .evidence
        .as_ref()
        .map(bounded_json)
        .unwrap_or_else(|| "null".to_string());
    format!(
        "{{\"invariant\":{},\"detail\":{},\"evidence\":{}}}",
        json_string(value.invariant),
        bounded_json(&value.detail),
        evidence
    )
}

/// Canonical semantic JSON. No host, time, PID, duration, or absolute scratch path
/// is admitted to this representation; telemetry belongs in a separately rooted
/// stream.
pub fn render_semantic_json(snapshot: &ProjectionSnapshot, request: ProjectionRequest) -> String {
    let behavior_note = if matches!(request.mode, Mode::Faithful) {
        "null".to_string()
    } else {
        json_string(DIAGNOSTIC_SOUND_BEHAVIOR_NOTE_NAME)
    };
    let payload = match snapshot {
        ProjectionSnapshot::Complete { diagnostics } => format!(
            "\"diagnostics\":[{}]",
            diagnostics
                .iter()
                .map(|diagnostic| diagnostic_json(diagnostic, request))
                .collect::<Vec<_>>()
                .join(",")
        ),
        ProjectionSnapshot::Inconclusive(value) => {
            format!("\"inconclusive\":{}", inconclusive_json(value))
        }
        ProjectionSnapshot::InternalFault(value) => {
            format!("\"internalFault\":{}", internal_fault_json(value))
        }
    };
    format!(
        concat!(
            "{{\"schema\":{},\"epoch\":{},\"mode\":{},\"frontend\":{},",
            "\"format\":{},\"channel\":{},\"ordering\":{},\"outcome\":{},",
            "\"authority\":{},\"exitClass\":{},\"behaviorNote\":{},{}",
            "}}\n"
        ),
        json_string(DIAGNOSTIC_PROJECTION_SCHEMA),
        json_string(request.epoch.as_str()),
        json_string(mode_name(request.mode)),
        json_string(request.frontend.as_str()),
        json_string(request.format.as_str()),
        json_string(request.channel.as_str()),
        json_string(request.ordering.as_str()),
        json_string(snapshot.outcome_class()),
        snapshot.authority().as_bool(),
        json_string(snapshot.exit_class().as_str()),
        behavior_note,
        payload
    )
}

/// Project one already-ordered typed snapshot to CLI or robot bytes.
pub fn project(
    request: ProjectionRequest,
    snapshot: &ProjectionSnapshot,
) -> Result<CliProjection, ProjectionRefusal> {
    validate_request(request)?;
    let rendered = match request.frontend {
        DiagnosticFrontend::Cli => render_human(snapshot, request),
        DiagnosticFrontend::Json => render_semantic_json(snapshot, request),
        DiagnosticFrontend::Lsp | DiagnosticFrontend::Library => {
            unreachable!("validated frontend")
        }
    };
    let (stdout, stderr) = match request.channel {
        DiagnosticChannel::Stdout => (rendered, String::new()),
        DiagnosticChannel::Stderr => (String::new(), rendered),
        DiagnosticChannel::Protocol | DiagnosticChannel::ReturnValue => {
            unreachable!("validated channel")
        }
    };
    Ok(CliProjection {
        stdout,
        stderr,
        exit: snapshot.exit_class(),
        semantic: snapshot.clone(),
    })
}

#[cfg(test)]
mod tests {
    use super::{
        CHECK_OLEAN_SCHEMA, FLBC_RUN_SCHEMA, ILEAN_INSPECT_SCHEMA, IR_INSPECT_SCHEMA,
        NamedOleanBytes, OLEAN_DIFF_SCHEMA, OLEAN_INSPECT_SCHEMA, OLEAN_REBUILD_SCHEMA,
        RECEIPT_SET_SCHEMA, SOURCE_RUN_KERNEL_STACK_BYTES, SOURCE_RUN_SCHEMA, SourcePresentation,
        SourcePublication, SourceSidecarPublication, admission_error_disposition, audit_tcb,
        check_olean_bytes, check_olean_module_bytes, derive_lean_installation_paths,
        diff_olean_bytes, execute_flbc_bytes, execute_source_bytes,
        execute_source_bytes_with_publisher, execution_error_disposition, inspect_ilean_bytes,
        inspect_ir_bytes, inspect_olean_bytes, module_name_from_relative,
        olean_write_error_disposition, parse_source_run, read_bounded_from,
        render_lean_source_commands, render_lean_source_module_commands, run, run_lean,
        run_lean_with_input, source_failure, source_import_relative_path,
        verify_olean_rebuild_bytes, why_trusts,
    };
    use std::ffi::OsString;
    use std::io::Cursor;
    use std::path::{Path, PathBuf};

    const BINDER_HINT: &str = "Init.BinderNameHint.olean";
    const SIZE_LEMMAS: &str = "Init.SizeOfLemmas.olean";
    const PINNED_ILEAN_HEX: &str = include_str!("../../fln-olean/tests/corpus/ilean_probe.hex");
    const OLD_STRING_FLBC: &[u8] = b"FLNFLBC\0\x08\0\x0d\0\0\0\0\0\x01\0\0\0\0\0\0\0\0\0\x01\0\0\0\0\0\0\x02\0\0\0\x01\0\0\x02\0\0\0hi\x0d\0\0";

    #[test]
    fn doctor_fails_when_the_admitted_probe_returns_the_wrong_value() {
        // Change only the source fed to the real pipeline. The command registry
        // stays available even when a required health check fails.
        let probe = b"def doctorProbe : Nat := 6 * 8";
        for json in [true, false] {
            let output = super::render_doctor(json, probe);
            let report = output.stdout;
            assert_eq!(output.exit_code, 1, "{report}");
            assert!(report.contains("Scalar(48)"), "{report}");
            assert!(report.contains("admitted: true"), "{report}");
            assert!(report.contains("expected Nat 42"), "{report}");
            assert!(report.contains("fln serve-mcp"), "{report}");
            if json {
                assert!(
                    report.contains(r#""schema":"fln.doctor/2","status":"failed""#),
                    "{report}"
                );
                assert!(
                    report.contains(
                        r#""name":"source_pipeline_smoke","required":true,"status":"failed""#
                    ),
                    "{report}"
                );
            } else {
                assert!(
                    report.contains("[failed] source_pipeline_smoke (required)"),
                    "{report}"
                );
                assert!(report.contains("a required check failed"), "{report}");
            }
        }
    }

    fn repository_path(relative: &str) -> PathBuf {
        let invoked_from = std::env::current_dir().expect("the test has an invocation directory");
        let root = invoked_from
            .ancestors()
            .find(|candidate| candidate.join("crates/fln-cli/Cargo.toml").is_file())
            .expect("the test is invoked from inside the FrankenLean workspace");
        root.join(relative)
    }

    // The unversioned C3 directory holds historical inputs. Use the same
    // release for in-memory and path-based tests, including directory walks.
    fn pinned_c3() -> PathBuf {
        repository_path("tribunal/fixtures/c3").join(fln::OLEAN_PIN_TAG)
    }

    fn pinned_olean(name: &str) -> Vec<u8> {
        let path = pinned_c3().join(name);
        std::fs::read(&path).unwrap_or_else(|error| panic!("{}: {error}", path.display()))
    }

    fn pinned_ilean_bytes() -> Vec<u8> {
        let hex = PINNED_ILEAN_HEX.trim().as_bytes();
        let (pairs, remainder) = hex.as_chunks::<2>();
        assert!(
            remainder.is_empty(),
            "the pinned .ilean hex has whole bytes"
        );
        pairs
            .iter()
            .map(|pair| {
                let nibble = |byte| match byte {
                    b'0'..=b'9' => byte - b'0',
                    b'a'..=b'f' => byte - b'a' + 10,
                    b'A'..=b'F' => byte - b'A' + 10,
                    _ => u8::MAX,
                };
                let high = nibble(pair[0]);
                let low = nibble(pair[1]);
                assert!(high < 16 && low < 16, "the pinned .ilean fixture is hex");
                (high << 4) | low
            })
            .collect()
    }

    fn scalar_flbc_fixture(value: u64) -> Vec<u8> {
        let kernel = fln::Budget::for_stack_bytes(SOURCE_RUN_KERNEL_STACK_BYTES);
        let engine = fln::Engine::with_nat_seed(fln::EngineAdmissionLimits::new(kernel))
            .expect("the Nat seed council does not reject")
            .into_complete()
            .expect("the Nat seed council answers completely");
        let source = format!("def flbcFixture : Nat := {value}");
        let outcome = engine
            .execute_nat_definition(
                source.as_bytes(),
                &fln::KVMap::new(),
                fln::EngineExecutionLimits::new(kernel),
            )
            .expect("the fixture source reaches the engine");
        assert!(
            matches!(&outcome, fln::Outcome::Complete(_)),
            "the fixture source must execute authoritatively: {outcome:?}"
        );
        match outcome {
            fln::Outcome::Complete(execution) => execution.flbc_artifact,
            fln::Outcome::Inconclusive(_) | fln::Outcome::InternalFault(_) => Vec::new(),
        }
    }

    fn string_flbc_fixture() -> Vec<u8> {
        let kernel = fln::Budget::for_stack_bytes(SOURCE_RUN_KERNEL_STACK_BYTES);
        let engine = fln::Engine::with_source_seed(fln::EngineAdmissionLimits::new(kernel))
            .expect("the source seed council does not reject")
            .into_complete()
            .expect("the source seed council answers completely");
        engine
            .execute_source_definition(
                b"def flbcFixture : String := \"hi\"",
                &fln::KVMap::new(),
                fln::EngineExecutionLimits::new(kernel),
            )
            .expect("the fixture source reaches the engine")
            .into_complete()
            .expect("the fixture executes authoritatively")
            .flbc_artifact
    }

    fn encode_checkable_olean(constants: &[fln::ConstantInfo]) -> Vec<u8> {
        let lean_version = fln::OLEAN_PIN_TAG
            .strip_prefix('v')
            .expect("the pin tag starts with v");
        fln::encode_olean_module(
            fln::OleanModuleWriteInput {
                is_module: false,
                imports: &[],
                constants,
                extra_const_names: &[],
            },
            fln::OleanWriteHeader {
                version: fln::OLEAN_ACCEPTED_VERSIONS[0],
                flags: 1,
                lean_version,
                githash: fln::OLEAN_PIN_COMMIT,
                base_addr: (fln::OLEAN_REGION_ALIGN as u64) * 2,
            },
            fln::OleanWriteBudget::default(),
        )
        .expect("the CLI check fixture encodes")
        .bytes
    }

    fn checkable_olean_fixture() -> Vec<u8> {
        let proposition = fln::Name::from_components(["CliFixture", "P"]);
        let witness = fln::Name::from_components(["CliFixture", "p"]);
        let theorem = fln::Name::from_components(["CliFixture", "t"]);
        let proposition_expr = fln::Expr::const_(proposition.clone(), Vec::new());
        encode_checkable_olean(&[
            fln::ConstantInfo::Thm(fln::TheoremVal {
                base: fln::ConstantVal {
                    name: theorem,
                    level_params: Vec::new(),
                    type_: proposition_expr.clone(),
                },
                value: fln::Expr::const_(witness.clone(), Vec::new()),
                all: Vec::new(),
            }),
            fln::ConstantInfo::Axiom(fln::AxiomVal {
                base: fln::ConstantVal {
                    name: witness,
                    level_params: Vec::new(),
                    type_: proposition_expr,
                },
                is_unsafe: false,
            }),
            fln::ConstantInfo::Axiom(fln::AxiomVal {
                base: fln::ConstantVal {
                    name: proposition,
                    level_params: Vec::new(),
                    type_: fln::Expr::sort(fln::Level::zero()),
                },
                is_unsafe: false,
            }),
        ])
    }

    fn mutual_checkable_olean_fixture() -> Vec<u8> {
        let base = fln::Name::from_components(["CliFixture", "mutualBase"]);
        let left = fln::Name::from_components(["CliFixture", "mutualLeft"]);
        let right = fln::Name::from_components(["CliFixture", "mutualRight"]);
        let members = vec![left.clone(), right.clone()];
        encode_checkable_olean(&[
            fln::ConstantInfo::Defn(fln::DefinitionVal {
                base: fln::ConstantVal {
                    name: right.clone(),
                    level_params: Vec::new(),
                    type_: fln::Expr::const_(base.clone(), Vec::new()),
                },
                value: fln::Expr::const_(left.clone(), Vec::new()),
                hints: fln::ReducibilityHints::Regular(1),
                safety: fln::DefinitionSafety::Partial,
                all: members.clone(),
            }),
            fln::ConstantInfo::Defn(fln::DefinitionVal {
                base: fln::ConstantVal {
                    name: left,
                    level_params: Vec::new(),
                    type_: fln::Expr::const_(base.clone(), Vec::new()),
                },
                value: fln::Expr::const_(right, Vec::new()),
                hints: fln::ReducibilityHints::Regular(1),
                safety: fln::DefinitionSafety::Partial,
                all: members,
            }),
            fln::ConstantInfo::Axiom(fln::AxiomVal {
                base: fln::ConstantVal {
                    name: base,
                    level_params: Vec::new(),
                    type_: fln::Expr::sort(fln::Level::zero()),
                },
                is_unsafe: false,
            }),
        ])
    }

    fn empty_olean_fixture(imports: &[fln::OleanModuleImport]) -> Vec<u8> {
        let lean_version = fln::OLEAN_PIN_TAG
            .strip_prefix('v')
            .expect("the pin tag starts with v");
        fln::encode_olean_module(
            fln::OleanModuleWriteInput {
                is_module: false,
                imports,
                constants: &[],
                extra_const_names: &[],
            },
            fln::OleanWriteHeader {
                version: fln::OLEAN_ACCEPTED_VERSIONS[0],
                flags: 1,
                lean_version,
                githash: fln::OLEAN_PIN_COMMIT,
                base_addr: (fln::OLEAN_REGION_ALIGN as u64) * 2,
            },
            fln::OleanWriteBudget::default(),
        )
        .expect("the empty module fixture encodes")
        .bytes
    }

    #[test]
    fn flbc_run_executes_canonical_bytes_and_preserves_typed_stops() {
        let artifact = scalar_flbc_fixture(73);
        let robot = execute_flbc_bytes(&artifact, artifact.len(), true);
        assert_eq!(robot.exit_code, 0, "{}", robot.stderr);
        assert!(robot.stderr.is_empty());
        assert!(
            robot
                .stdout
                .contains(&format!("\"schema\":\"{FLBC_RUN_SCHEMA}\""))
        );
        assert!(robot.stdout.contains("\"authority\":true"));
        assert!(robot.stdout.contains("\"returnKind\":\"scalar\""));
        assert!(robot.stdout.contains("\"returnValue\":73"));

        let human = execute_flbc_bytes(&artifact, artifact.len(), false);
        assert_eq!(human.exit_code, 0, "{}", human.stderr);
        assert!(human.stdout.contains("canonical FLBC execution: complete"));
        assert!(human.stdout.contains("return value: 73"));

        // The positive fixture comes from the native producer, not a stale
        // hand-written envelope with yesterday's wire/schema versions.
        let string = string_flbc_fixture();
        let non_scalar = execute_flbc_bytes(&string, string.len(), true);
        assert_eq!(non_scalar.exit_code, 0, "{}", non_scalar.stderr);
        assert!(non_scalar.stdout.contains("\"returnKind\":\"string\""));
        assert!(non_scalar.stdout.contains("\"returnValue\":\"hi\""));

        let obsolete = execute_flbc_bytes(OLD_STRING_FLBC, OLD_STRING_FLBC.len(), true);
        assert_eq!(obsolete.exit_code, 1);
        assert!(obsolete.stdout.is_empty());
        assert!(obsolete.stderr.contains("unsupported FLBC wire version 8"));

        let mut malformed = artifact.clone();
        malformed[0] ^= u8::MAX;
        let invalid = execute_flbc_bytes(&malformed, malformed.len(), true);
        assert_eq!(invalid.exit_code, 1);
        assert!(invalid.stdout.is_empty());
        assert!(invalid.stderr.contains("\"authority\":true"));
        assert!(invalid.stderr.contains("\"class\":\"codec\""));
        assert!(invalid.stderr.contains("FLBC artifact magic mismatch"));

        let exhausted = execute_flbc_bytes(&artifact, artifact.len() - 1, true);
        assert_eq!(exhausted.exit_code, 3);
        assert!(exhausted.stdout.is_empty());
        assert!(exhausted.stderr.contains("\"authority\":false"));
        assert!(exhausted.stderr.contains("\"class\":\"resource\""));
    }

    #[test]
    fn flbc_run_requires_exactly_one_path() {
        let missing = run([OsString::from("flbc"), OsString::from("run")]);
        assert_eq!(missing.exit_code, 2);
        assert!(missing.stderr.contains("flbc run requires PATH"));

        let extra = run([
            OsString::from("flbc"),
            OsString::from("run"),
            OsString::from("first.flbc"),
            OsString::from("second.flbc"),
        ]);
        assert_eq!(extra.exit_code, 2);
        assert!(
            extra
                .stderr
                .contains("flbc run accepts exactly one input path")
        );

        let parsed = super::parse_flbc_run(vec![
            OsString::from("--sidecar=product.sidecar"),
            OsString::from("product.flbc"),
        ])
        .expect("one explicit sidecar is valid");
        assert!(matches!(
            parsed,
            super::MultiplexerCommand::FlbcRun {
                path,
                sidecar: Some(sidecar),
                ..
            } if path == std::path::Path::new("product.flbc")
                && sidecar == std::path::Path::new("product.sidecar")
        ));

        let duplicate = super::parse_flbc_run(vec![
            OsString::from("--sidecar=one.sidecar"),
            OsString::from("--sidecar"),
            OsString::from("two.sidecar"),
            OsString::from("product.flbc"),
        ])
        .expect_err("duplicate sidecars are ambiguous");
        assert!(duplicate.to_string().contains("at most once"));
    }

    #[test]
    fn archived_c3_inputs_stop_at_the_header_before_inspection_or_rebuild() {
        for name in ["Init.olean", BINDER_HINT, SIZE_LEMMAS] {
            let archived = repository_path("tribunal/fixtures/c3").join(name);
            let bytes = std::fs::read(archived).unwrap();
            for (output, class) in [
                (
                    inspect_olean_bytes(&bytes, bytes.len(), true, false),
                    "decode",
                ),
                (
                    verify_olean_rebuild_bytes(&bytes, bytes.len(), true),
                    "header",
                ),
            ] {
                assert_eq!(output.exit_code, 1, "{name}: {}", output.stderr);
                assert!(output.stdout.is_empty());
                assert!(output.stderr.contains(&format!(r#""class":"{class}""#)));
                assert!(output.stderr.contains("incompatible .olean header"));
                assert!(output.stderr.contains("4.32.0"));
                assert!(output.stderr.contains(fln::OLEAN_PIN_TAG));
            }
        }
    }

    #[test]
    fn olean_inspect_reports_a_real_pinned_artifact_in_human_and_robot_forms() {
        let bytes = pinned_olean(BINDER_HINT);
        let human = inspect_olean_bytes(&bytes, bytes.len(), false, false);
        assert_eq!(human.exit_code, 0, "{}", human.stderr);
        assert!(human.stderr.is_empty());
        assert!(human.stdout.contains("pinned .olean audit: complete"));
        assert!(human.stdout.contains("constants: 2\n"));

        let robot = inspect_olean_bytes(&bytes, bytes.len(), true, false);
        assert_eq!(robot.exit_code, 0, "{}", robot.stderr);
        assert!(robot.stderr.is_empty());
        assert!(
            robot
                .stdout
                .contains(&format!("\"schema\":\"{OLEAN_INSPECT_SCHEMA}\""))
        );
        assert!(robot.stdout.contains("\"outcome\":\"complete\""));
        assert!(robot.stdout.contains("\"decodedConstants\":2"));
    }

    #[test]
    fn ilean_inspect_reaches_the_pinned_codec_and_separates_canonical_bytes() {
        let bytes = pinned_ilean_bytes();
        let robot = inspect_ilean_bytes(&bytes, bytes.len(), true);
        assert_eq!(robot.exit_code, 0, "{}", robot.stderr);
        assert!(robot.stderr.is_empty());
        assert!(
            robot
                .stdout
                .contains(&format!("\"schema\":\"{ILEAN_INSPECT_SCHEMA}\""))
        );
        assert!(robot.stdout.contains("\"authority\":false"));
        assert!(robot.stdout.contains("\"byteIdentity\":true"));
        assert!(robot.stdout.contains("\"version\":5"));
        assert!(robot.stdout.contains("\"module\":\"IleanProbe\""));
        assert!(robot.stdout.contains("\"directImports\":0"));
        assert!(robot.stdout.contains("\"references\":2"));
        assert!(robot.stdout.contains("\"declarations\":1"));

        let human = inspect_ilean_bytes(&bytes, bytes.len(), false);
        assert_eq!(human.exit_code, 0, "{}", human.stderr);
        assert!(human.stderr.is_empty());
        assert!(human.stdout.contains("pinned .ilean audit: complete"));
        assert!(human.stdout.contains("byte identity: exact"));

        let mut noncanonical = b" \n".to_vec();
        noncanonical.extend_from_slice(&bytes);
        let semantic_only = inspect_ilean_bytes(&noncanonical, noncanonical.len(), true);
        assert_eq!(semantic_only.exit_code, 0, "{}", semantic_only.stderr);
        assert!(semantic_only.stdout.contains("\"byteIdentity\":false"));
        assert!(
            semantic_only
                .stdout
                .contains(&format!("\"canonicalBytes\":{}", bytes.len()))
        );
    }

    #[test]
    fn ilean_inspect_preserves_codec_and_budget_failures_as_non_authority() {
        let bytes = pinned_ilean_bytes();
        let mut corrupt = bytes.clone();
        corrupt[0] = b'!';
        let malformed = inspect_ilean_bytes(&corrupt, corrupt.len(), true);
        assert_eq!(malformed.exit_code, 1);
        assert!(malformed.stdout.is_empty());
        assert!(malformed.stderr.contains("\"authority\":false"));
        assert!(malformed.stderr.contains("\"class\":\"codec\""));
        assert!(malformed.stderr.contains("decode:"));

        let exhausted = inspect_ilean_bytes(&bytes, bytes.len() - 1, true);
        assert_eq!(exhausted.exit_code, 3);
        assert!(exhausted.stdout.is_empty());
        assert!(exhausted.stderr.contains("\"authority\":false"));
        assert!(exhausted.stderr.contains("\"class\":\"resource\""));

        let wired = run([
            OsString::from("ilean"),
            OsString::from("inspect"),
            OsString::from("--json"),
            repository_path("crates/fln-olean/tests/corpus/ilean_probe.hex").into_os_string(),
        ]);
        assert_eq!(wired.exit_code, 1);
        assert!(wired.stderr.contains("\"schema\":\"fln.ilean-inspect/1\""));
        assert!(wired.stderr.contains("\"class\":\"codec\""));

        let missing = run([OsString::from("ilean"), OsString::from("inspect")]);
        assert_eq!(missing.exit_code, 2);
        assert!(missing.stderr.contains("ilean inspect requires PATH"));

        let extra = run([
            OsString::from("ilean"),
            OsString::from("inspect"),
            OsString::from("one.ilean"),
            OsString::from("two.ilean"),
        ]);
        assert_eq!(extra.exit_code, 2);
        assert!(
            extra
                .stderr
                .contains("ilean inspect accepts exactly one input path")
        );
    }

    /// `Lean/Util/Profile.ir` of the pinned toolchain. Every figure asserted
    /// below was counted from the pin's own printout of that file
    /// (`fln-olean/fixtures/ir/Lean.Util.Profile.irdump`), not from this reader.
    use super::inspect_ir_bytes_with_sig;
    const PINNED_IR: &[u8] = include_bytes!("../../fln-olean/fixtures/ir/Lean.Util.Profile.ir");
    const PINNED_IR_SIG: &[u8] =
        include_bytes!("../../fln-olean/fixtures/ir/Lean.Util.Profile.ir.sig");

    #[test]
    fn ir_inspect_reports_a_real_pinned_ir_file_in_human_and_robot_forms() {
        let robot =
            inspect_ir_bytes_with_sig(PINNED_IR, Some(PINNED_IR_SIG), PINNED_IR.len(), true, false);
        assert_eq!(robot.exit_code, 0, "{}", robot.stderr);
        assert!(robot.stderr.is_empty());
        for expected in [
            format!("\"schema\":\"{IR_INSPECT_SCHEMA}\""),
            "\"outcome\":\"complete\",\"authority\":false".to_owned(),
            format!("\"bytes\":{}", PINNED_IR.len()),
            "\"declarations\":45,\"functions\":43,\"externs\":2".to_owned(),
            "\"directCallEdges\":56,\"distinctCallTargets\":40".to_owned(),
            "\"targetsDeclaredElsewhere\":8".to_owned(),
            "\"externNames\":[\"Lean.profileit\",\"Lean.displayCumulativeProfilingTimes\"]"
                .to_owned(),
            "\"externNamesOmitted\":0".to_owned(),
            "\"tablesNotReadOmitted\":0".to_owned(),
        ] {
            assert!(
                robot.stdout.contains(&expected),
                "missing {expected} in {}",
                robot.stdout
            );
        }
        // Without --declarations the listing is absent, not empty.
        assert!(!robot.stdout.contains("declarationNames"));
        assert!(!robot.stdout.contains("declarationKeys"));

        let listed =
            inspect_ir_bytes_with_sig(PINNED_IR, Some(PINNED_IR_SIG), PINNED_IR.len(), true, true);
        assert_eq!(listed.exit_code, 0, "{}", listed.stderr);
        assert!(
            listed
                .stdout
                .contains("\"declarationNames\":[\"Lean.profileit\",")
        );
        assert!(listed.stdout.contains("\"declarationNamesOmitted\":0"));
        assert!(
            listed
                .stdout
                .contains(r#""declarationKeys":["a/s\"Lean\"/s\"profileit\"","#)
        );

        let human = inspect_ir_bytes_with_sig(
            PINNED_IR,
            Some(PINNED_IR_SIG),
            PINNED_IR.len(),
            false,
            false,
        );
        assert_eq!(human.exit_code, 0, "{}", human.stderr);
        assert!(
            human
                .stdout
                .starts_with("pinned .ir audit: complete\nauthority: no\n")
        );
        assert!(
            human
                .stdout
                .contains("declarations: 45\nfunctions: 43\nexterns: 2\n")
        );
        assert!(human.stdout.contains("direct call edges: 56\n"));
        assert!(human.stdout.contains("extern: Lean.profileit\n"));
        assert!(!human.stdout.contains("declaration: "));
        let human_listed =
            inspect_ir_bytes_with_sig(PINNED_IR, Some(PINNED_IR_SIG), PINNED_IR.len(), false, true);
        assert_eq!(human_listed.stdout.matches("declaration: ").count(), 45);
    }

    #[test]
    fn ir_inspect_preserves_malformed_input_and_budget_stops_as_non_authority() {
        // An .olean written outside the module system carries its own compiled
        // declarations in the same entries: 17 here, by the pin's own count.
        let olean = include_bytes!("../../fln-olean/fixtures/g05_pilot.olean");
        let carried = inspect_ir_bytes(olean, olean.len(), true, false);
        assert_eq!(carried.exit_code, 0, "{}", carried.stderr);
        assert!(
            carried
                .stdout
                .contains("\"declarations\":17,\"functions\":17,\"externs\":0")
        );
        assert!(
            carried
                .stdout
                .contains("\"directCallEdges\":13,\"distinctCallTargets\":9")
        );

        let malformed = inspect_ir_bytes(b"not a compacted region", 1 << 20, true, false);
        assert_eq!(malformed.exit_code, 1);
        assert!(malformed.stdout.is_empty());
        assert!(malformed.stderr.contains("\"authority\":false"));
        assert!(malformed.stderr.contains("\"class\":\"codec\""));

        // The capture allowance is 64 times the byte allowance: one byte of the
        // latter cannot hold this file's entries.
        let exhausted = inspect_ir_bytes_with_sig(PINNED_IR, Some(PINNED_IR_SIG), 1, true, false);
        assert_eq!(exhausted.exit_code, 3, "{}", exhausted.stderr);
        assert!(exhausted.stdout.is_empty());
        assert!(exhausted.stderr.contains("\"class\":\"resource\""));
        let human = inspect_ir_bytes_with_sig(PINNED_IR, Some(PINNED_IR_SIG), 1, false, false);
        assert_eq!(human.exit_code, 3);
        assert!(human.stderr.starts_with("fln ir inspect: resource: "));

        let path = repository_path("crates/fln-olean/fixtures/ir/Init.Data.Nat.Basic.ir");
        let wired = run([
            OsString::from("ir"),
            OsString::from("inspect"),
            OsString::from("--json"),
            OsString::from("--declarations"),
            path.clone().into_os_string(),
        ]);
        assert_eq!(wired.exit_code, 0, "{}", wired.stderr);
        assert!(
            wired
                .stdout
                .contains("\"declarations\":34,\"functions\":34,\"externs\":0")
        );
        assert!(
            wired
                .stdout
                .contains("\"directCallEdges\":39,\"distinctCallTargets\":20")
        );
        assert!(wired.stdout.contains("\"targetsDeclaredElsewhere\":5"));
        assert!(wired.stdout.contains("\"declarationNames\":[\"Nat.blt\","));

        let too_small = run([
            OsString::from("ir"),
            OsString::from("inspect"),
            OsString::from("--max-bytes"),
            OsString::from("16"),
            path.into_os_string(),
        ]);
        assert_eq!(too_small.exit_code, 3);
        assert!(too_small.stdout.is_empty());

        let missing = run([OsString::from("ir"), OsString::from("inspect")]);
        assert_eq!(missing.exit_code, 2);
        assert!(missing.stderr.contains("ir inspect requires PATH"));
        let unknown = run([OsString::from("ir"), OsString::from("unknown")]);
        assert_eq!(unknown.exit_code, 2);
        assert!(unknown.stderr.contains("unknown ir subcommand \"unknown\""));
        let bare = run([OsString::from("ir")]);
        assert_eq!(bare.exit_code, 2);
        assert!(
            bare.stderr
                .contains("ir requires the `inspect` or `run` subcommand")
        );
    }

    #[test]
    fn olean_diff_separates_byte_identity_from_decoded_semantic_changes() {
        let first = pinned_olean(BINDER_HINT);
        let second = pinned_olean(SIZE_LEMMAS);
        let identical = diff_olean_bytes(&first, &first, first.len() * 2, true);
        assert_eq!(identical.exit_code, 0, "{}", identical.stderr);
        assert!(identical.stderr.is_empty());
        assert!(
            identical
                .stdout
                .contains(&format!("\"schema\":\"{OLEAN_DIFF_SCHEMA}\""))
        );
        assert!(identical.stdout.contains("\"authority\":false"));
        assert!(identical.stdout.contains("\"byteIdentity\":true"));
        assert!(identical.stdout.contains("\"semanticIdentity\":true"));
        assert!(identical.stdout.contains("\"changes\":[]"));
        assert!(identical.stdout.contains("\"omittedChanges\":0"));

        let changed = diff_olean_bytes(&first, &second, first.len() + second.len(), true);
        assert_eq!(changed.exit_code, 0, "{}", changed.stderr);
        assert!(changed.stderr.is_empty());
        assert!(changed.stdout.contains("\"byteIdentity\":false"));
        assert!(changed.stdout.contains("\"semanticIdentity\":false"));
        assert!(!changed.stdout.contains("\"changes\":[]"));

        let human = diff_olean_bytes(&first, &second, first.len() + second.len(), false);
        assert_eq!(human.exit_code, 0, "{}", human.stderr);
        assert!(human.stderr.is_empty());
        assert!(
            human
                .stdout
                .contains("pinned .olean semantic diff: different")
        );
        assert!(human.stdout.contains("changes shown:"));

        let wired = run([
            OsString::from("olean"),
            OsString::from("diff"),
            OsString::from("--json"),
            pinned_c3().join(BINDER_HINT).into_os_string(),
            pinned_c3().join(SIZE_LEMMAS).into_os_string(),
        ]);
        assert_eq!(wired.exit_code, 0, "{}", wired.stderr);
        assert!(wired.stderr.is_empty());
        assert!(wired.stdout.contains("\"schema\":\"fln.olean-diff/1\""));

        let missing_side = run([
            OsString::from("olean"),
            OsString::from("diff"),
            OsString::from("only-one.olean"),
        ]);
        assert_eq!(missing_side.exit_code, 2);
        assert!(missing_side.stdout.is_empty());
        assert!(
            missing_side
                .stderr
                .contains("olean diff accepts exactly two input paths")
        );
    }

    #[test]
    fn independent_header_disagreement_is_inconclusive_across_olean_commands() {
        use super::{
            OleanDiffFailure, OleanInspectFailure, TrustSurfaceError,
            check_olean_error_disposition, inspect_failure, olean_diff_failure,
        };

        for (part, class, code) in [
            (None, "inconclusive", 3),
            (Some(fln::OleanCompanionPart::Private), "decode", 1),
        ] {
            let raw = fln::OleanDecodeError::ModuleImportsMismatch { part };
            let module = fln::Name::from_components(["Header"]);
            for error in [
                fln::OleanCheckError::Decode(raw.clone()),
                fln::OleanCheckError::ModuleDecode {
                    module,
                    error: raw.clone(),
                },
            ] {
                assert_eq!(check_olean_error_disposition(&error), (class, false, code));
                assert_eq!(
                    fln::capsule::CapsuleError::from(error).disposition(),
                    (class, false, code)
                );
            }
            let trust = TrustSurfaceError::Decode(fln::OleanCheckError::ModuleDecode {
                module: fln::Name::from_components(["Header"]),
                error: raw.clone(),
            });
            assert_eq!((trust.class(), trust.exit_code()), (class, code));
            for out in [
                inspect_failure(OleanInspectFailure::Decode(raw.clone()), true),
                olean_diff_failure(
                    OleanDiffFailure::Decode {
                        side: "left",
                        error: raw,
                    },
                    true,
                ),
            ] {
                assert_eq!(out.exit_code, code);
                assert!(out.stderr.contains(&format!("\"class\":\"{class}\"")));
            }
        }
    }

    #[test]
    fn olean_diff_preserves_side_and_resource_failures_as_non_authority() {
        let first = pinned_olean(BINDER_HINT);
        let second = pinned_olean(SIZE_LEMMAS);
        let mut corrupt = second.clone();
        corrupt[0] ^= 0xff;
        let malformed = diff_olean_bytes(&first, &corrupt, first.len() + corrupt.len(), true);
        assert_eq!(malformed.exit_code, 1);
        assert!(malformed.stdout.is_empty());
        assert!(malformed.stderr.contains("\"authority\":false"));
        assert!(malformed.stderr.contains("\"class\":\"decode\""));
        assert!(malformed.stderr.contains("right artifact"));

        let exhausted = diff_olean_bytes(&first, &second, first.len() + second.len() - 1, true);
        assert_eq!(exhausted.exit_code, 3);
        assert!(exhausted.stdout.is_empty());
        assert!(exhausted.stderr.contains("\"authority\":false"));
        assert!(exhausted.stderr.contains("\"class\":\"resource\""));
    }

    #[test]
    fn olean_diff_detects_same_name_changes_and_observable_constant_order() {
        let bytes = pinned_olean(BINDER_HINT);
        let left = fln::decode_olean_artifact(&bytes, fln::OleanDecodeLimits::new(bytes.len()))
            .expect("decode the real pinned diff fixture");
        let mut changed = left.clone();
        let first = changed.constants.first_mut();
        assert!(
            first.is_some(),
            "the real diff fixture must remain nonempty"
        );
        let Some(first) = first else {
            return;
        };
        assert!(
            matches!(first, fln::ConstantInfo::Defn(_)),
            "the real fixture's first row must remain a definition"
        );
        let fln::ConstantInfo::Defn(definition) = first else {
            return;
        };
        definition.safety = fln::DefinitionSafety::Unsafe;
        let summary = super::compare_decoded_oleans(&bytes, &left, &bytes, &changed)
            .expect("compare the planted same-name semantic change");
        assert!(summary.byte_identity);
        assert!(!summary.semantic_identity());
        assert_eq!(summary.modified_names, 1);
        assert_eq!(summary.changes.len(), 1);
        assert!(matches!(
            summary.changes[0].change,
            super::OleanDiffChange::Modified
        ));

        let mut reordered = left.clone();
        reordered.constants.swap(0, 1);
        let order_summary = super::compare_decoded_oleans(&bytes, &left, &bytes, &reordered)
            .expect("compare the planted constant-order change");
        assert!(!order_summary.constant_sequence_identity);
        assert!(!order_summary.semantic_identity());
        assert!(order_summary.changes.is_empty());
        assert_eq!(order_summary.unchanged_constants, left.constants.len());
    }

    #[test]
    fn check_olean_reaches_k1_and_the_independent_checker_in_human_and_robot_forms() {
        let artifact = checkable_olean_fixture();
        let human = check_olean_bytes(artifact.clone(), artifact.len(), false);
        assert_eq!(human.exit_code, 0, "{}", human.stderr);
        assert!(human.stderr.is_empty());
        assert!(
            human
                .stdout
                .contains("standalone .olean declaration check: complete")
        );
        assert!(human.stdout.contains("authority: K1 + independent checker"));
        assert!(human.stdout.contains("declarations checked: 3"));
        assert!(human.stdout.contains("K2 checked: no"));
        assert!(human.stdout.contains("G1 satisfied: no"));

        let robot = check_olean_bytes(artifact.clone(), artifact.len(), true);
        assert_eq!(robot.exit_code, 0, "{}", robot.stderr);
        assert!(robot.stderr.is_empty());
        assert!(
            robot
                .stdout
                .contains(&format!("\"schema\":\"{CHECK_OLEAN_SCHEMA}\""))
        );
        assert!(robot.stdout.contains("\"outcome\":\"complete\""));
        assert!(robot.stdout.contains("\"authority\":true"));
        assert!(robot.stdout.contains("\"declarationsChecked\":3"));
        assert!(robot.stdout.contains("\"extensionsInterpreted\":false"));
        assert!(robot.stdout.contains("\"k2Checked\":false"));
        assert!(robot.stdout.contains("\"g1Satisfied\":false"));

        let exhausted = check_olean_bytes(artifact.clone(), artifact.len() - 1, true);
        assert_eq!(exhausted.exit_code, 3);
        assert!(exhausted.stdout.is_empty());
        assert!(exhausted.stderr.contains("\"class\":\"resource\""));
        assert!(exhausted.stderr.contains("\"authority\":false"));

        let mut corrupted = artifact;
        corrupted[0] ^= u8::MAX;
        let malformed = check_olean_bytes(corrupted.clone(), corrupted.len(), true);
        assert_eq!(malformed.exit_code, 1);
        assert!(malformed.stdout.is_empty());
        assert!(malformed.stderr.contains("\"class\":\"decode\""));
        assert!(malformed.stderr.contains("bad magic"));
    }

    #[test]
    fn check_olean_frontier_reports_both_memory_attempts_without_counting_twice() {
        let row = |verdict| fln::OleanFrontierRow {
            name: fln::Name::from_components(["RetryFixture"]),
            verdict,
            elapsed: std::time::Duration::from_millis(30),
            memory_retry: Some(fln::OleanFrontierMemoryRetry {
                first_refusal: fln::Inconclusive::dependency_unavailable("host memory: fixture"),
                first_elapsed: std::time::Duration::from_millis(10),
            }),
            decode_memory_retry: None,
            memory: fln::OleanFrontierMemoryAttribution::from_components(
                1024, 200, 500, 400, 150, 1,
            ),
            policy_summary: fln::CheckerPolicySummary::empty(fln::VerificationPolicy::Release),
        };
        for (verdict, expected_exit, expected_count) in [
            (
                fln::OleanModuleVerdict::Accepted { declarations: 2 },
                0,
                "\"accepted\":1",
            ),
            (
                fln::OleanModuleVerdict::Inconclusive(fln::Inconclusive::dependency_unavailable(
                    "host memory: again",
                )),
                3,
                "\"inconclusive\":1",
            ),
        ] {
            let frontier = fln::OleanFrontier {
                engine: Ok(fln::Engine::from_environment(fln::Environment::new())),
                rows: vec![row(verdict)],
                policy_summary: fln::CheckerPolicySummary::empty(fln::VerificationPolicy::Release),
            };
            let output = super::render_check_olean_frontier(&frontier, true, None);
            assert_eq!(output.exit_code, expected_exit);
            assert!(output.stdout.contains("\"modules\":1"));
            assert!(output.stdout.contains(expected_count));
            assert!(
                output
                    .stdout
                    .contains("\"attempts\":[{\"attempt\":1,\"isolated\":false")
            );
            assert!(output.stdout.contains("\"attempt\":2,\"isolated\":true"));
            assert!(output.stdout.contains("\"elapsedMs\":10"));
            assert!(output.stdout.contains("\"elapsedMs\":20"));
            let human = super::render_check_olean_frontier(&frontier, false, None);
            assert_eq!(human.exit_code, expected_exit);
            assert!(
                human
                    .stdout
                    .contains("isolated retry after host-memory refusal in 10 ms")
            );
        }
        let mut ordinary = row(fln::OleanModuleVerdict::Accepted { declarations: 2 });
        ordinary.memory_retry = None;
        assert!(
            !super::frontier_row_fields(&ordinary)
                .json_members()
                .contains("attempts")
        );
    }

    #[test]
    fn check_olean_frontier_reports_decode_retries_without_promoting_decoding_to_acceptance() {
        use fln::{OleanCheckError, OleanModuleVerdict};
        let name = fln::Name::from_components(["DecodeRetryFixture"]);
        for (retry_result, verdict, exit_code, result_text, count_text) in [
            (
                Ok(()),
                OleanModuleVerdict::Accepted { declarations: 2 },
                0,
                "decoded",
                "\"accepted\":1",
            ),
            (
                Ok(()),
                OleanModuleVerdict::Failed(OleanCheckError::MissingConstants {
                    declaration: name.clone(),
                    names: vec![fln::Name::from_components(["Missing"])],
                }),
                1,
                "decoded",
                "\"failed\":1",
            ),
            (
                Ok(()),
                OleanModuleVerdict::Blocked {
                    by: fln::Name::from_components(["Parent"]),
                },
                1,
                "decoded",
                "\"blocked\":1",
            ),
            (
                Err(OleanCheckError::HostMemory { requested: 8192 }),
                OleanModuleVerdict::Inconclusive(fln::Inconclusive::dependency_unavailable(
                    "host memory: again",
                )),
                3,
                "error",
                "\"inconclusive\":1",
            ),
            (
                Err(OleanCheckError::InternalInvariant {
                    detail: "decoder invariant fixture",
                }),
                OleanModuleVerdict::InternalFault(fln::InternalFault::new(
                    "decode",
                    "decoder invariant fixture",
                )),
                4,
                "error",
                "\"internalFault\":1",
            ),
        ] {
            let frontier = fln::OleanFrontier {
                engine: Ok(fln::Engine::from_environment(fln::Environment::new())),
                rows: vec![fln::OleanFrontierRow {
                    name: name.clone(),
                    verdict,
                    elapsed: std::time::Duration::from_millis(7),
                    memory_retry: None,
                    decode_memory_retry: Some(fln::OleanDecodeMemoryRetry {
                        first_error: OleanCheckError::HostMemory { requested: 4096 },
                        first_elapsed: std::time::Duration::from_millis(10),
                        retry_elapsed: std::time::Duration::from_millis(20),
                        retry_result,
                    }),
                    memory: fln::OleanFrontierMemoryAttribution::default(),
                    policy_summary: fln::CheckerPolicySummary::empty(
                        fln::VerificationPolicy::Release,
                    ),
                }],
                policy_summary: fln::CheckerPolicySummary::empty(fln::VerificationPolicy::Release),
            };
            let output = super::render_check_olean_frontier(&frontier, true, None);
            assert_eq!(output.exit_code, exit_code);
            assert!(output.stdout.contains("\"modules\":1"));
            assert!(output.stdout.contains(count_text));
            assert!(
                output.stdout.contains("\"elapsedMs\":7"),
                "checking time excludes initial decoding"
            );
            assert!(output.stdout.contains("\"decodeAttempts\":[{\"attempt\":1,\"isolated\":false,\"result\":\"error\",\"class\":\"resource\",\"elapsedMs\":10"));
            assert!(output.stdout.contains(&format!(
                "\"attempt\":2,\"isolated\":true,\"result\":\"{result_text}\""
            )));
            assert!(output.stdout.contains("\"elapsedMs\":20"));
            assert!(
                !output.stdout.contains("\"attempts\":"),
                "no council retry was performed"
            );
            if exit_code != 0 {
                assert!(output.stdout.contains("\"accepted\":0"));
            }
            let human = super::render_check_olean_frontier(&frontier, false, None);
            assert_eq!(human.exit_code, exit_code);
            assert!(
                human
                    .stdout
                    .contains("isolated decode retry after host-memory refusal in 10 ms")
            );
            if result_text == "decoded" {
                assert!(
                    human
                        .stdout
                        .contains("retry decoded in 20 ms; council verdict:")
                );
            }
        }
    }

    #[test]
    fn check_olean_frontier_renders_top_twenty_memory_rows_and_conserves_counts() {
        let mut rows = Vec::new();
        for index in 0..25_u64 {
            let retried = index == 24;
            rows.push(fln::OleanFrontierRow {
                name: fln::Name::from_components([format!("Mod{index:02}").as_str()]),
                verdict: if index == 3 {
                    fln::OleanModuleVerdict::Inconclusive(
                        fln::Inconclusive::dependency_unavailable("host memory: solo refusal"),
                    )
                } else {
                    fln::OleanModuleVerdict::Accepted { declarations: 1 }
                },
                elapsed: std::time::Duration::from_millis(10 + index),
                memory_retry: retried.then(|| fln::OleanFrontierMemoryRetry {
                    first_refusal: fln::Inconclusive::dependency_unavailable(
                        "host memory: concurrent refusal",
                    ),
                    first_elapsed: std::time::Duration::from_millis(4),
                }),
                decode_memory_retry: None,
                memory: fln::OleanFrontierMemoryAttribution::from_components(
                    (index + 1) * 500,
                    (index + 1) * 100,
                    (index + 1) * 200,
                    (index + 1) * 300,
                    (index + 1) * 400,
                    u64::from(retried),
                ),
                policy_summary: fln::CheckerPolicySummary::empty(fln::VerificationPolicy::Release),
            });
        }
        let frontier = fln::OleanFrontier {
            engine: Ok(fln::Engine::from_environment(fln::Environment::new())),
            rows,
            policy_summary: fln::CheckerPolicySummary::empty(fln::VerificationPolicy::Release),
        };
        let json_out = super::render_check_olean_frontier(&frontier, true, None);
        assert_eq!(json_out.exit_code, 3);
        assert!(json_out.stdout.contains("\"modules\":25"));
        assert!(json_out.stdout.contains("\"accepted\":24"));
        assert!(json_out.stdout.contains("\"inconclusive\":1"));
        assert_eq!(
            json_out.stdout.matches("\"topMemoryRows\":[").count(),
            1,
            "{}",
            json_out.stdout
        );
        let top_section = json_out
            .stdout
            .split("\"topMemoryRows\":[")
            .nth(1)
            .and_then(|rest| rest.split("],\"rows\":[").next())
            .expect("topMemoryRows slice");
        // Exactly 20 entries: Mod24 (peak 25,000) down to Mod05 (peak 6,000); Mod00..Mod04 excluded.
        assert_eq!(top_section.matches("\"module\":\"Mod").count(), 20);
        assert!(
            top_section.starts_with("{\"module\":\"Mod24\",\"verdict\":\"accepted\",\"attempt\":2")
        );
        assert!(top_section.contains("\"module\":\"Mod05\""));
        assert!(!top_section.contains("\"module\":\"Mod04\""));

        let human_out = super::render_check_olean_frontier(&frontier, false, None);
        assert_eq!(human_out.exit_code, 3);
        assert!(
            human_out
                .stdout
                .contains("top memory rows (up to 20 by peak bytes):")
        );
        assert!(
            human_out
                .stdout
                .contains("1. Mod24 (accepted, attempt 2, 34 ms): peak=25000 B estimate=12500 B")
        );
        assert!(human_out.stdout.contains("20. Mod05 (accepted, attempt 1"));
        assert!(!human_out.stdout.contains("21. Mod04"));
    }

    #[test]
    fn check_olean_cli_reaches_reconstructed_non_safe_mutual_units() {
        let artifact = mutual_checkable_olean_fixture();
        let robot = check_olean_bytes(artifact.clone(), artifact.len(), true);
        assert_eq!(robot.exit_code, 0, "{}", robot.stderr);
        assert!(robot.stderr.is_empty());
        assert!(robot.stdout.contains("\"authority\":true"));
        assert!(robot.stdout.contains("\"declarationsChecked\":3"));
        assert!(robot.stdout.contains("\"dependencyOrderDerived\":true"));
        assert!(robot.stdout.contains("\"g1Satisfied\":false"));

        let human = check_olean_bytes(artifact.clone(), artifact.len(), false);
        assert_eq!(human.exit_code, 0, "{}", human.stderr);
        assert!(human.stderr.is_empty());
        assert!(human.stdout.contains("declarations checked: 3"));
        assert!(human.stdout.contains("authority: K1 + independent checker"));
    }

    #[test]
    fn check_olean_path_wiring_refuses_a_module_system_public_part_without_companions() {
        let artifact = pinned_c3().join(BINDER_HINT);
        let imported = run([
            OsString::from("check-olean"),
            OsString::from("--json"),
            artifact.into_os_string(),
        ]);
        assert_eq!(imported.exit_code, 1);
        assert!(imported.stdout.is_empty());
        assert!(imported.stderr.contains("\"class\":\"input\""));
        assert!(
            imported
                .stderr
                .contains("missing .olean.server and .olean.private")
        );

        let missing = run([OsString::from("check-olean")]);
        assert_eq!(missing.exit_code, 2);
        assert!(missing.stderr.contains("check-olean requires PATH"));
        let extra = run([
            OsString::from("check-olean"),
            pinned_c3().join(BINDER_HINT).into_os_string(),
            OsString::from("second.olean"),
        ]);
        assert_eq!(extra.exit_code, 1);
        assert!(extra.stderr.contains("require directory inputs"));
    }

    #[test]
    fn check_olean_closed_module_set_and_directory_traversal_are_live() {
        let base_name = fln::Name::from_components(["Fixture", "Base"]);
        let child_name = fln::Name::from_components(["Fixture", "Child"]);
        let base = empty_olean_fixture(&[]);
        let child = empty_olean_fixture(&[fln::OleanModuleImport {
            module: base_name.clone(),
            import_all: false,
            is_exported: false,
            is_meta: false,
        }]);
        let total = base.len() + child.len();
        let output = check_olean_module_bytes(
            vec![
                NamedOleanBytes {
                    name: child_name,
                    bytes: child,
                    server_bytes: None,
                    private_bytes: None,
                },
                NamedOleanBytes {
                    name: base_name,
                    bytes: base,
                    server_bytes: None,
                    private_bytes: None,
                },
            ],
            super::check_olean_limits(total, None, fln::VerificationPolicy::Release),
            fln::OleanFrontierJobs::SERIAL,
            true,
            None,
        );
        assert_eq!(output.exit_code, 0, "{}", output.stderr);
        assert!(output.stderr.is_empty());
        assert!(output.stdout.contains("\"modulesChecked\":2"));
        assert!(output.stdout.contains("\"importsResolved\":1"));
        assert!(output.stdout.contains("\"declarationsChecked\":0"));
        assert!(
            output
                .stdout
                .contains("\"scope\":\"closed-module-set-declarations\"")
        );

        assert_eq!(
            module_name_from_relative(std::path::Path::new("Init/Prelude.olean"))
                .expect("normalized module path")
                .to_display_string(),
            "Init.Prelude"
        );

        let fixture_directory = pinned_c3();
        let traversed = run([
            OsString::from("check-olean"),
            OsString::from("--json"),
            fixture_directory.into_os_string(),
        ]);
        assert_eq!(traversed.exit_code, 1);
        assert!(traversed.stdout.is_empty());
        assert!(traversed.stderr.contains("\"class\":\"input\""));
        assert!(
            traversed
                .stderr
                .contains("is missing .olean.server and .olean.private")
        );
    }

    #[test]
    fn olean_inspect_preserves_corruption_as_a_typed_robot_error() {
        let mut bytes = pinned_olean(BINDER_HINT);
        bytes[0] ^= u8::MAX;

        let output = inspect_olean_bytes(&bytes, bytes.len(), true, false);
        assert_eq!(output.exit_code, 1);
        assert!(output.stdout.is_empty());
        assert!(output.stderr.contains("\"outcome\":\"error\""));
        assert!(output.stderr.contains("\"class\":\"decode\""));
        assert!(output.stderr.contains("bad magic (not an olean file)"));
    }

    #[test]
    fn olean_verify_rebuild_rederives_real_bytes_in_human_and_robot_forms() {
        let artifact = pinned_c3().join(BINDER_HINT);
        let human = run([
            OsString::from("olean"),
            OsString::from("verify-rebuild"),
            artifact.clone().into_os_string(),
        ]);
        assert_eq!(human.exit_code, 0, "{}", human.stderr);
        assert!(human.stderr.is_empty());
        assert!(
            human
                .stdout
                .contains("pinned .olean rebuild audit: complete")
        );
        assert!(human.stdout.contains("byte identity: exact"));
        assert!(human.stdout.contains("findings: 0"));

        let robot = run([
            OsString::from("olean"),
            OsString::from("verify-rebuild"),
            OsString::from("--json"),
            artifact.into_os_string(),
        ]);
        assert_eq!(robot.exit_code, 0, "{}", robot.stderr);
        assert!(robot.stderr.is_empty());
        assert!(
            robot
                .stdout
                .contains(&format!("\"schema\":\"{OLEAN_REBUILD_SCHEMA}\""))
        );
        assert!(robot.stdout.contains("\"outcome\":\"complete\""));
        assert!(robot.stdout.contains("\"byteIdentity\":true"));
        assert!(robot.stdout.contains("\"findings\":0"));
    }

    #[test]
    fn olean_verify_rebuild_preserves_corruption_and_resource_stops() {
        let bytes = pinned_olean(BINDER_HINT);
        let mut corrupted = bytes.clone();
        corrupted[0] ^= u8::MAX;
        let invalid = verify_olean_rebuild_bytes(&corrupted, corrupted.len(), true);
        assert_eq!(invalid.exit_code, 1);
        assert!(invalid.stdout.is_empty());
        assert!(invalid.stderr.contains("\"class\":\"rebuild\""));
        assert!(invalid.stderr.contains("bad magic (not an olean file)"));

        let exhausted = verify_olean_rebuild_bytes(&bytes, bytes.len() - 1, true);
        assert_eq!(exhausted.exit_code, 3);
        assert!(exhausted.stdout.is_empty());
        assert!(exhausted.stderr.contains("\"class\":\"resource\""));
        assert!(exhausted.stderr.contains("\"detailTruncated\":false"));
    }

    /// The chain verdict's divergence and finding branches. A correct rebuild
    /// never diverges on real input, because every byte it re-derives is a
    /// function of parsed semantics; only a rebuild defect reaches these
    /// branches. So the cells perturb a real rebuild of the committed pinned
    /// `Init/Prelude` chain, standing in for that defect.
    #[test]
    fn olean_chain_verdict_names_the_first_refusing_part_in_load_order() {
        let supplied: Vec<(fln::OleanModulePart, Vec<u8>)> = fln::OleanModulePart::LOAD_ORDER
            .into_iter()
            .map(|part| {
                let path = repository_path(&format!(
                    "crates/fln-conformance/fixtures/tag_attributes/prelude{part}"
                ));
                (part, std::fs::read(&path).expect("pinned chain part"))
            })
            .collect();
        let rebuilt = fln::rebuild_olean_module_artifacts(
            fln::OleanModuleParts {
                exported: &supplied[0].1,
                server: Some(&supplied[1].1),
                private: Some(&supplied[2].1),
            },
            usize::MAX,
        )
        .expect("the pinned chain rebuilds");
        assert_eq!(super::olean_chain_refusal(&supplied, &rebuilt), None);

        let mut diverged = rebuilt.clone();
        diverged[1].bytes[200] ^= 1;
        let (class, part, detail) =
            super::olean_chain_refusal(&supplied, &diverged).expect("a divergence");
        assert_eq!((class, part), ("divergence", fln::OleanModulePart::Server));
        assert!(
            detail.starts_with(".olean.server re-derived bytes first differ at byte 200;"),
            "{detail}"
        );

        let mut found = rebuilt.clone();
        found[2].report.findings.push("planted finding".to_owned());
        let (class, part, detail) =
            super::olean_chain_refusal(&supplied, &found).expect("a finding");
        assert_eq!((class, part), ("finding", fln::OleanModulePart::Private));
        assert!(detail.ends_with("first: planted finding"), "{detail}");

        // Load order decides: an earlier part's finding outranks a later
        // part's divergence.
        let mut both = rebuilt;
        both[2].bytes[200] ^= 1;
        both[1].report.findings.push("planted finding".to_owned());
        let (class, part, _) = super::olean_chain_refusal(&supplied, &both).expect("a refusal");
        assert_eq!((class, part), ("finding", fln::OleanModulePart::Server));
    }

    #[test]
    fn olean_input_is_bounded_before_the_decoder_runs() {
        let mut input = Cursor::new(vec![0_u8; 17]);
        let error = read_bounded_from(&mut input, 16, ".olean artifact")
            .expect_err("the seventeenth byte must refuse");
        assert_eq!(error.class(), "resource");
        assert!(error.to_string().contains("16-byte input limit"));
        assert!(error.to_string().contains("17 bytes"));

        let bytes = pinned_olean(BINDER_HINT);
        let output = inspect_olean_bytes(&bytes, bytes.len() - 1, true, false);
        assert_eq!(output.exit_code, 3);
        assert!(output.stdout.is_empty());
        assert!(output.stderr.contains("\"class\":\"resource\""));
    }

    #[test]
    fn source_run_reaches_the_native_pipeline_in_human_and_robot_forms() {
        let source = repository_path("vendor/lean4-src/tests/lake/examples/deps/root/Root.lean");
        let human = run([OsString::from("run"), source.clone().into_os_string()]);
        assert_eq!(human.exit_code, 0, "{}", human.stderr);
        assert!(human.stderr.is_empty());
        assert!(human.stdout.contains("native source batch: complete"));
        assert!(human.stdout.contains("definitions: 1\n"));
        assert!(human.stdout.contains("final value: 0\n"));
        assert!(human.stdout.contains("independent checker:"));

        let robot = run([
            OsString::from("run"),
            OsString::from("--json"),
            source.into_os_string(),
        ]);
        assert_eq!(robot.exit_code, 0, "{}", robot.stderr);
        assert!(robot.stderr.is_empty());
        assert!(
            robot
                .stdout
                .contains(&format!("\"schema\":\"{SOURCE_RUN_SCHEMA}\""))
        );
        assert!(robot.stdout.contains("\"outcome\":\"complete\""));
        assert!(robot.stdout.contains("\"authority\":true"));
        assert!(robot.stdout.contains("\"commands\":1"));
        assert!(robot.stdout.contains("\"definitions\":1"));
        assert!(robot.stdout.contains("\"evaluations\":0"));
        assert!(robot.stdout.contains("\"finalValue\":0"));
        assert!(
            robot
                .stdout
                .contains("\"finalGround\":\"body-checked-against-declared-type\"")
        );
    }

    #[test]
    fn source_run_reports_an_option_it_cannot_honor_as_a_capability_stop() {
        // The pin prints 42 for the first two programs and refuses the third (v4.32.0, measured
        // 2026-12-11): only the mistyped value is a verdict on the program.
        let root = unique_scratch_root("option-refusal");
        for (name, program, class, authority, exit_code, detail) in [
            (
                "Lowered.lean",
                "set_option maxRecDepth 64\n#eval 6 * 7\n",
                "capability",
                false,
                super::CAPABILITY_NOT_IMPLEMENTED_EXIT,
                "a limit below the pin's default",
            ),
            (
                "Traced.lean",
                "set_option trace.Meta.synthInstance true\n#eval 6 * 7\n",
                "capability",
                false,
                super::CAPABILITY_NOT_IMPLEMENTED_EXIT,
                "no option row",
            ),
            (
                "Mistyped.lean",
                "set_option maxRecDepth true\n#eval 6 * 7\n",
                "execution",
                true,
                1,
                r"set_option value type mismatch: The value\n  true\nhas type\n  Bool\nbut the option `maxRecDepth` expects a value of type\n  Nat",
            ),
        ] {
            let source = root.join(name);
            std::fs::write(&source, program).expect("write the program");
            let output = run([
                OsString::from("run"),
                OsString::from("--json"),
                source.into_os_string(),
            ]);
            assert_eq!(output.exit_code, exit_code, "{name}: {}", output.stderr);
            assert!(output.stdout.is_empty(), "{name}: {}", output.stdout);
            let stderr = &output.stderr;
            assert!(
                stderr.contains(&format!("\"class\":\"{class}\"")),
                "{name}: {stderr}"
            );
            assert!(
                stderr.contains(&format!("\"authority\":{authority}")),
                "{name}: {stderr}"
            );
            assert!(stderr.contains(detail), "{name}: {stderr}");
        }
    }

    #[test]
    fn lean_installation_queries_require_the_conventional_bin_layout() {
        let executable = PathBuf::from("toolchain").join("bin").join("lean");
        let paths = derive_lean_installation_paths(&executable)
            .expect("a conventional installed executable has a toolchain root");
        assert_eq!(paths.prefix, PathBuf::from("toolchain"));
        assert_eq!(
            paths.libdir,
            PathBuf::from("toolchain").join("lib").join("lean")
        );

        let development = PathBuf::from("target").join("debug").join("lean");
        let error = derive_lean_installation_paths(&development)
            .expect_err("a development binary must not report a false toolchain root");
        assert!(error.contains("not located at <prefix>/bin/lean"));
    }

    #[test]
    fn lean_thread_options_reach_sources_and_stop_before_script_arguments() {
        for (flags, expected) in [
            (vec![], 1),
            (vec!["-j", "0"], 1),
            (vec!["-j3"], 3),
            (vec!["--threads", "2"], 2),
            (vec!["--threads=4"], 4),
            (vec!["-j8", "--threads=2"], 2),
        ] {
            for stdin in [false, true] {
                let mut args = flags.iter().map(OsString::from).collect::<Vec<_>>();
                args.push(if stdin { "--stdin" } else { "Main.lean" }.into());
                let parsed = super::parse_lean_command(args).unwrap();
                let jobs = match parsed {
                    super::LeanCommand::Source { import_jobs, .. }
                    | super::LeanCommand::Stdin { import_jobs, .. } => import_jobs,
                    other => panic!("wrong source mode: {other:?}"),
                };
                assert_eq!(jobs.get(), expected);
            }
        }
        let super::LeanCommand::Run {
            import_jobs,
            arguments,
            ..
        } = super::parse_lean_command(
            ["-j2", "--run", "Main.lean", "--threads=8"].map(OsString::from),
        )
        .unwrap()
        else {
            panic!("script mode");
        };
        assert_eq!(import_jobs.get(), 2);
        assert_eq!(arguments.unwrap(), ["--threads=8"]);
        for flags in [
            vec!["--threads"],
            vec!["-j"],
            vec!["--threads="],
            vec!["--threads=-1", "Main.lean"],
            vec!["--threads=+1", "Main.lean"],
            vec!["--threads=4294967296", "Main.lean"],
            vec!["-junk", "Main.lean"],
        ] {
            assert!(super::parse_lean_command(flags.into_iter().map(OsString::from)).is_err());
        }
    }

    #[test]
    fn lean_personality_help_version_and_usage_are_explicitly_bounded() {
        let help = run_lean(std::iter::empty());
        assert_eq!(help.exit_code, 0);
        assert!(help.stderr.is_empty());
        assert!(help.stdout.starts_with(
            "Usage:\n  lean [-o OUTPUT.olean] [-i OUTPUT.ilean] [--max-bytes BYTES] [--fln-max-steps N] [--fln-max-frames N] PATH"
        ));
        assert!(help.stdout.contains("bounded native `lean` personality"));
        assert!(
            help.stdout
                .contains("does not implement the Reference CLI's option set")
        );
        assert!(help.stdout.contains("complete local A/B.lean closure"));
        assert!(help.stdout.contains("lean --stdin"));
        assert!(
            help.stdout
                .contains("bounded source module with the same import semantics")
        );
        assert!(
            help.stdout
                .contains("Import-free #check commands may appear anywhere")
        );
        assert!(help.stdout.contains("transitive dependency closure"));
        assert!(
            help.stdout
                .contains("empty --stdin stream succeeds silently")
        );
        assert!(
            help.stdout
                .contains("Dependency definitions, #eval, and scratch-only #check run silently")
        );
        assert!(help.stdout.contains(
            "Every dependency query is checked against that module's transitive imports"
        ));
        assert!(help.stdout.contains("import-only entry succeeds silently"));
        assert!(help.stdout.contains("lean --src-deps"));
        assert!(help.stdout.contains("lean --print-prefix"));
        assert!(help.stdout.contains("lean --print-libdir"));
        assert!(
            help.stdout
                .contains("validated direct local source imports in source order")
        );
        // Compiled imports are discovered now; package discovery still is not.
        assert!(
            help.stdout
                .contains("loaded as a compiled module from\nLEAN_PATH")
        );
        assert!(help.stdout.contains("option set, package\ndiscovery"));
        assert!(!help.stdout.contains(".olean discovery"));

        let pin_version = fln::OLEAN_PIN_TAG
            .strip_prefix('v')
            .expect("the governed Lean tag carries the conventional v prefix");
        let expected_version = format!(
            "Lean (version {pin_version}, FrankenLean bounded native source personality {})\n",
            env!("CARGO_PKG_VERSION")
        );
        for option in ["--version", "-v"] {
            let version = run_lean([OsString::from(option)]);
            assert_eq!(version.exit_code, 0);
            assert_eq!(version.stdout, expected_version);
            assert!(version.stderr.is_empty());
        }
        for option in ["--short-version", "-V"] {
            let version = run_lean([OsString::from(option)]);
            assert_eq!(version.exit_code, 0);
            assert_eq!(version.stdout, format!("{pin_version}\n"));
            assert!(version.stderr.is_empty());
        }
        for option in ["--githash", "-g"] {
            let githash = run_lean([OsString::from(option)]);
            assert_eq!(githash.exit_code, 0);
            assert_eq!(githash.stdout, format!("{}\n", fln::OLEAN_PIN_COMMIT));
            assert!(githash.stderr.is_empty());
        }
        let features = run_lean([OsString::from("--features")]);
        assert_eq!(features.exit_code, 0);
        assert_eq!(features.stdout, "[]\n");
        assert!(features.stderr.is_empty());

        for option in ["--print-prefix", "--print-libdir"] {
            let refused = run_lean([OsString::from(option)]);
            assert_eq!(refused.exit_code, 1);
            assert!(refused.stdout.is_empty());
            assert!(refused.stderr.starts_with("lean: installation: "));
            assert!(refused.stderr.contains("<prefix>/bin/lean"));
        }

        let missing_input_handle = run_lean([OsString::from("--stdin")]);
        assert_eq!(missing_input_handle.exit_code, 2);
        assert!(missing_input_handle.stdout.is_empty());
        assert!(
            missing_input_handle
                .stderr
                .contains("requires an explicit input handle")
        );
        let source = b"prelude\ninductive Local where\n  | value\n#check Local\n";
        let mut input = std::io::Cursor::new(source.as_slice());
        let piped = run_lean_with_input([OsString::from("--stdin")], &mut input);
        assert_eq!(piped.exit_code, 0);
        assert_eq!(piped.stdout, "Local : Type\n");
        assert!(piped.stderr.is_empty());
        let mut check_input = std::io::Cursor::new(source.as_slice());
        let checked = run_lean_with_input([OsString::from("--stdin")], &mut check_input);
        assert_eq!(checked.exit_code, 0, "{}", checked.stderr);
        assert_eq!(checked.stdout, "Local : Type\n");
        assert!(checked.stderr.is_empty());
        let mut quiet_input = std::io::Cursor::new(source.as_slice());
        let quiet_piped = run_lean_with_input(
            [
                OsString::from("-q"),
                OsString::from("--quiet"),
                OsString::from("--stdin"),
            ],
            &mut quiet_input,
        );
        assert_eq!(quiet_piped.exit_code, 0);
        assert_eq!(quiet_piped.stdout, "Local : Type\n");
        assert!(quiet_piped.stderr.is_empty());
        let mut unselected_input = std::io::Cursor::new(b"must remain unread".as_slice());
        let short_version =
            run_lean_with_input([OsString::from("--short-version")], &mut unselected_input);
        assert_eq!(short_version.exit_code, 0);
        assert_eq!(unselected_input.position(), 0);

        for arguments in [
            vec![OsString::from("--json")],
            vec![OsString::from("One.lean"), OsString::from("Two.lean")],
            vec![OsString::from("--help"), OsString::from("One.lean")],
            vec![
                OsString::from("--max-bytes=1"),
                OsString::from("--max-bytes=2"),
                OsString::from("One.lean"),
            ],
            vec![
                OsString::from("--src-deps"),
                OsString::from("--src-deps"),
                OsString::from("One.lean"),
            ],
            vec![OsString::from("--stdin"), OsString::from("One.lean")],
            vec![OsString::from("--stdin"), OsString::from("--stdin")],
            vec![OsString::from("--stdin"), OsString::from("--src-deps")],
            vec![OsString::from("--githash"), OsString::from("One.lean")],
            vec![OsString::from("--features"), OsString::from("One.lean")],
            vec![OsString::from("--print-prefix"), OsString::from("One.lean")],
            vec![OsString::from("--print-libdir"), OsString::from("One.lean")],
            vec![OsString::from("--quiet")],
        ] {
            let refused = run_lean(arguments);
            assert_eq!(refused.exit_code, 2);
            assert!(refused.stdout.is_empty());
            assert!(refused.stderr.starts_with("lean: "));
            assert!(refused.stderr.contains("\n\nUsage:\n  lean "));
        }

        let source = repository_path("vendor/lean4-src/tests/lake/examples/deps/root/Root.lean");
        let exhausted = run_lean([OsString::from("--max-bytes=0"), source.into_os_string()]);
        assert_eq!(exhausted.exit_code, 3);
        assert!(exhausted.stdout.is_empty());
        assert!(exhausted.stderr.starts_with("lean: resource: "));
        assert!(exhausted.stderr.contains("0-byte input limit"));
    }

    /// Doc comments are the pin's syntax: a module doc and a declaration's doc change nothing,
    /// and one that nothing can carry is refused. Verdicts measured at the pin on 2026-10-07.
    #[test]
    fn source_doc_comments_follow_the_pin_syntax() {
        let lean = |source: &str| {
            super::execute_source_bytes_with_publisher_and_presentation(
                vec![source.as_bytes().to_vec()],
                None,
                SourcePublication::None,
                SourcePresentation::Lean,
                fln::VmExecutionLimits::user_program(),
                |_, _| Ok::<(), std::io::Error>(()),
            )
        };
        // Pin: `43`.
        let documented = lean(
            "/-! A module doc with `code`; it's prose.\nSecond line. -/\n/-- The answer. -/\ndef answer : Nat := 42\n/-- Inline. -/ def other : Nat := 1\n#eval answer + other\n",
        );
        assert_eq!(documented.exit_code, 0, "{}", documented.stderr);
        assert_eq!(documented.stdout, "43\n");
        // Pin: "unexpected token '#eval'; expected ..." and "unexpected end of input; expected ...".
        // The seed command parser stops with `OutsideSeedGrammar` here, which classifies as a
        // capability nonanswer (exit 5, FL-INV-07, fln-parse-gaps-reported-as-rejections-9d6n).
        for source in ["/-- d -/\n#eval 1\n", "def x : Nat := 1\n/-- dangling -/\n"] {
            let refused = lean(source);
            assert_eq!(
                refused.exit_code,
                crate::CAPABILITY_NOT_IMPLEMENTED_EXIT,
                "{source:?}: {refused:?}"
            );
            assert!(refused.stdout.is_empty(), "{source:?}");
            assert!(
                refused.stderr.starts_with("lean: capability: "),
                "{source:?}"
            );
        }
    }

    #[test]
    fn lean_source_import_names_map_only_to_normalized_lean_paths() {
        let name = fln::Name::from_components(["Project", "Foundation", "Nat"]);
        assert_eq!(
            source_import_relative_path(&name).expect("string components map to a source path"),
            PathBuf::from("Project/Foundation/Nat.lean")
        );

        let numeric = fln::Name::num(fln::Name::anonymous(), 1);
        let error = source_import_relative_path(&numeric)
            .expect_err("numeric module components cannot become filesystem authority");
        assert_eq!(error.class(), "input");
        assert!(error.to_string().contains("nonempty string-component"));

        let traversal = fln::Name::from_components(["..", "Secret"]);
        let error = source_import_relative_path(&traversal)
            .expect_err("a forged name cannot escape the selected source root");
        assert_eq!(error.class(), "input");
        assert!(error.to_string().contains("one normalized path segment"));
    }

    #[test]
    fn lean_personality_quotes_strings_as_the_pin_does() {
        // Each expected line is the pinned lean v4.32.0's stdout for the same one-command file,
        // captured 2026-10-06 (`String.quote`, `Init/Data/Repr.lean:400`).
        for (source, quoted) in [
            (r#"#eval "a\nb""#, r#""a\nb""#),
            (r#"#eval "a\tb""#, r#""a\tb""#),
            (r#"#eval "a\\b""#, r#""a\\b""#),
            (r#"#eval "a\"b""#, r#""a\"b""#),
            ("#eval \"λé\"", "\"λé\""),
            (r#"#eval "a\x01b""#, r#""a\x01b""#),
            (r#"#eval "a\rb""#, r#""a\x0db""#),
            (r#"#eval "a\x7fb""#, r#""a\x7fb""#),
            (r#"#eval "a\x00b""#, r#""a\x00b""#),
            ("#eval \"a\u{200b}b\"", "\"a\u{200b}b\""),
            (r#"#eval "it's""#, r#""it's""#),
            (r#"#eval ["a\nb", "c\x1fd"]"#, r#"["a\nb", "c\x1fd"]"#),
        ] {
            let evaluated = super::execute_source_bytes_with_publisher_and_presentation(
                vec![source.as_bytes().to_vec()],
                None,
                SourcePublication::None,
                SourcePresentation::Lean,
                fln::VmExecutionLimits::user_program(),
                |_, _| Ok::<(), std::io::Error>(()),
            );
            assert_eq!(evaluated.exit_code, 0, "{source}: {}", evaluated.stderr);
            assert_eq!(evaluated.stdout, format!("{quoted}\n"), "{source}");
        }
    }

    #[test]
    fn lean_personality_prints_lists_as_the_pin_does() {
        // Each expected line is the pinned lean v4.32.0's stdout for the same one-command file,
        // captured 2026-10-06.
        let lean = |source: &str| {
            super::execute_source_bytes_with_publisher_and_presentation(
                vec![source.as_bytes().to_vec()],
                None,
                SourcePublication::None,
                SourcePresentation::Lean,
                fln::VmExecutionLimits::user_program(),
                |_, _| Ok::<(), std::io::Error>(()),
            )
        };
        let nine = "100000000";
        let tenth = |last: &str| format!("[{}, {last}]", [nine; 10].join(", "));
        for (source, stdout) in [
            (
                "#eval List.map (fun x => x * 2) [1, 2, 3]".to_owned(),
                "[2, 4, 6]\n".to_owned(),
            ),
            ("#eval ([] : List Nat)".to_owned(), "[]\n".to_owned()),
            (
                "#eval [true, false]".to_owned(),
                "[true, false]\n".to_owned(),
            ),
            (
                "#eval [[1, 2], [], [3]]".to_owned(),
                "[[1, 2], [], [3]]\n".to_owned(),
            ),
            (
                "#eval [\"a\", \"b\"]".to_owned(),
                "[\"a\", \"b\"]\n".to_owned(),
            ),
            (
                "#eval [1000000000000000000000, 2]".to_owned(),
                "[1000000000000000000000, 2]\n".to_owned(),
            ),
            (
                "def xs : List Nat := [4, 5]\n#eval xs".to_owned(),
                "[4, 5]\n".to_owned(),
            ),
            // 118 and 120 columns: the pin prints them flat.
            (
                format!("#eval {}", tenth("100000")),
                format!("{}\n", tenth("100000")),
            ),
            (
                format!("#eval {}", tenth("10000000")),
                format!("{}\n", tenth("10000000")),
            ),
        ] {
            let evaluated = lean(&source);
            assert_eq!(evaluated.exit_code, 0, "{source}: {}", evaluated.stderr);
            assert_eq!(evaluated.stdout, stdout, "{source}");
        }
        assert_eq!(tenth("10000000").chars().count(), 120);
        // 121 columns: the pin wraps the list (`…, 100000000,\n 100000000]`), a layout this
        // renderer does not produce, so it refuses instead of printing a different one.
        let wide = lean(&format!("#eval {}", tenth(nine)));
        assert_eq!(tenth(nine).chars().count(), 121);
        assert_eq!(
            wide.exit_code,
            super::CAPABILITY_NOT_IMPLEMENTED_EXIT,
            "{}",
            wide.stderr
        );
        assert!(wide.stdout.is_empty(), "{}", wide.stdout);
        assert!(
            wide.stderr.contains("wider than 120 columns"),
            "{}",
            wide.stderr
        );
    }

    #[test]
    fn lean_personality_prints_only_evaluations_and_keeps_definitions_silent() {
        let evaluated = super::execute_source_bytes_with_publisher_and_presentation(
            vec![
                b"#eval \"native\"\n#eval 40 + 2\ndef keep : Nat := 7\n#eval keep == 7\ndef answer : Nat := keep + 2"
                    .to_vec(),
            ],
            None,
            SourcePublication::None,
            SourcePresentation::Lean,
            fln::VmExecutionLimits::user_program(),
            |_, _| Ok::<(), std::io::Error>(()),
        );
        assert_eq!(evaluated.exit_code, 0, "{}", evaluated.stderr);
        assert_eq!(evaluated.stdout, "\"native\"\n42\ntrue\n");
        assert!(evaluated.stderr.is_empty());

        let source = repository_path("vendor/lean4-src/tests/lake/examples/deps/root/Root.lean");
        // This test exercises presentation against the same explicit seed as
        // the adjacent cases. Actual file import worlds have installed tests.
        let definition_only = super::execute_source_bytes_with_publisher_and_presentation(
            vec![std::fs::read(source).unwrap()],
            None,
            SourcePublication::None,
            SourcePresentation::Lean,
            fln::VmExecutionLimits::user_program(),
            |_, _| Ok::<(), std::io::Error>(()),
        );
        assert_eq!(definition_only.exit_code, 0, "{}", definition_only.stderr);
        assert!(definition_only.stdout.is_empty());
        assert!(definition_only.stderr.is_empty());

        let function_only = super::execute_source_bytes_with_publisher_and_presentation(
            vec![b"def add (x : Nat) : Nat := x + 1".to_vec()],
            None,
            SourcePublication::None,
            SourcePresentation::Lean,
            fln::VmExecutionLimits::user_program(),
            |_, _| Ok::<(), std::io::Error>(()),
        );
        assert_eq!(function_only.exit_code, 0, "{}", function_only.stderr);
        assert!(function_only.stdout.is_empty());
        assert!(function_only.stderr.is_empty());

        let final_function_after_evaluation =
            super::execute_source_bytes_with_publisher_and_presentation(
                vec![
                    b"def add (x : Nat) : Nat := x + 1\n#eval add 41\ndef keep (x : Nat) : Nat := x"
                        .to_vec(),
                ],
                None,
                SourcePublication::None,
                SourcePresentation::Lean,
                fln::VmExecutionLimits::user_program(),
                |_, _| Ok::<(), std::io::Error>(()),
            );
        assert_eq!(
            final_function_after_evaluation.exit_code, 0,
            "{}",
            final_function_after_evaluation.stderr
        );
        assert_eq!(final_function_after_evaluation.stdout, "42\n");
        assert!(final_function_after_evaluation.stderr.is_empty());

        let fln_contract =
            execute_source_bytes(vec![b"def add (x : Nat) : Nat := x + 1".to_vec()], true);
        assert_eq!(
            fln_contract.exit_code,
            crate::CAPABILITY_NOT_IMPLEMENTED_EXIT
        );
        assert!(fln_contract.stdout.is_empty());
        assert!(fln_contract.stderr.contains("\"authority\":false"));
        assert!(fln_contract.stderr.contains("\"class\":\"capability\""));
        assert!(
            fln_contract
                .stderr
                .contains("final command did not produce a closed Nat, String, or Bool value")
        );

        let fln_check = execute_source_bytes(vec![b"#check Nat".to_vec()], true);
        assert_eq!(fln_check.exit_code, 1);
        assert!(fln_check.stdout.is_empty());
        assert!(fln_check.stderr.contains("\"class\":\"execution\""));
        assert!(
            fln_check
                .stderr
                .contains("ordered import-free native lean command stream")
        );
    }

    #[test]
    fn lean_personality_preserves_typed_source_failures_without_fln_framing() {
        // A source the pin itself refuses at its lexer. (This used g04_reference_fixture.lean,
        // which the hand-written token table refused; with the derived table every byte of it
        // lexes, and it is refused at `import Lean` as a module-graph input instead.)
        let source = repository_path("crates/fln-cli/tests/fixtures/lexical_refusal.lean");
        // Explicit prelude keeps the lexer witness independent of whether
        // the pinned library is installed; no Init lookup can mask its error.
        let mut bytes = b"prelude\n".to_vec();
        bytes.extend(std::fs::read(source).unwrap());
        let refused = run_lean_with_input(
            [OsString::from("--stdin")],
            &mut std::io::Cursor::new(bytes),
        );
        assert_eq!(refused.exit_code, crate::CAPABILITY_NOT_IMPLEMENTED_EXIT);
        assert!(refused.stdout.is_empty());
        assert!(
            refused.stderr.starts_with("lean: capability: "),
            "{refused:?}"
        );
        assert!(refused.stderr.contains("frontend refused source"));
        assert!(!refused.stderr.contains(SOURCE_RUN_SCHEMA));
        assert!(!refused.stderr.contains("native source batch"));
    }

    #[test]
    fn source_run_executes_multiple_real_paths_in_order() {
        let root = repository_path("vendor/lean4-src/tests/lake/examples/deps/root/Root.lean");
        let same = repository_path("vendor/lean4-src/tests/pkg/mod_clash/depA/Same.lean");
        let output = run([
            OsString::from("run"),
            OsString::from("--json"),
            root.clone().into_os_string(),
            same.clone().into_os_string(),
        ]);

        assert_eq!(output.exit_code, 0, "{}", output.stderr);
        assert!(output.stderr.is_empty());
        assert!(output.stdout.contains("\"commands\":2"));
        assert!(output.stdout.contains("\"definitions\":2"));
        assert!(output.stdout.contains("\"evaluations\":0"));
        assert!(output.stdout.contains("\"sourceBytes\":28"));
        assert!(output.stdout.contains("\"finalValue\":0"));
        assert!(output.stdout.contains("\"admissions\":2,\"finalSchema\""));

        let exhausted = run([
            OsString::from("run"),
            OsString::from("--json"),
            OsString::from("--max-bytes=14"),
            root.into_os_string(),
            same.into_os_string(),
        ]);
        assert_eq!(exhausted.exit_code, 3);
        assert!(exhausted.stdout.is_empty());
        assert!(exhausted.stderr.contains("\"authority\":false"));
        assert!(exhausted.stderr.contains("14-byte input limit"));
        assert!(exhausted.stderr.contains("28 bytes"));
    }

    #[test]
    fn source_run_worker_executes_a_dependent_definition_batch() {
        let output = execute_source_bytes(
            vec![
                b"def first (x y : Nat) : Nat := x".to_vec(),
                b"def selected : Nat := first 17 29".to_vec(),
            ],
            true,
        );

        assert_eq!(output.exit_code, 0, "{}", output.stderr);
        assert!(output.stderr.is_empty());
        assert!(output.stdout.contains("\"definitions\":2"));
        assert!(output.stdout.contains("\"finalValue\":17"));
        assert!(output.stdout.contains("\"authority\":true"));
    }

    #[test]
    fn source_module_plan_binds_import_names_to_exact_path_suffixes() {
        let paths = vec![
            PathBuf::from("/workspace/Project/Base.lean"),
            PathBuf::from("/workspace/Project/Middle.lean"),
            PathBuf::from("/workspace/Main.lean"),
        ];
        let sources = vec![
            b"def base := 20".to_vec(),
            b"import Project.Base\ndef middle := base".to_vec(),
            b"import Project.Middle\ndef answer := middle".to_vec(),
        ];
        let plan = super::derive_source_module_plan(&paths, &sources)
            .expect("the exact suffix mapping is unambiguous")
            .expect("imports select closed-module execution");

        assert_eq!(
            plan.names,
            vec![
                fln::Name::from_components(["Project", "Base"]),
                fln::Name::from_components(["Project", "Middle"]),
                fln::Name::from_components(["Main"]),
            ]
        );
        assert_eq!(plan.entry, fln::Name::from_components(["Main"]));
    }

    #[test]
    fn source_module_plan_refuses_ambiguous_suffixes_and_dotted_entry_stems() {
        let ambiguous_paths = vec![
            PathBuf::from("/one/Project/Base.lean"),
            PathBuf::from("/two/Project/Base.lean"),
            PathBuf::from("/workspace/Main.lean"),
        ];
        let ambiguous_sources = vec![
            b"def first := 1".to_vec(),
            b"def second := 2".to_vec(),
            b"import Project.Base\ndef answer := first".to_vec(),
        ];
        let ambiguity = super::derive_source_module_plan(&ambiguous_paths, &ambiguous_sources)
            .expect_err("one import cannot select two byte inputs");
        assert!(
            ambiguity
                .detail()
                .contains("matches more than one supplied source path")
        );

        let dotted_paths = vec![
            PathBuf::from("/workspace/Dependency.lean"),
            PathBuf::from("/workspace/Main.Entry.lean"),
        ];
        let dotted_sources = vec![
            b"def dependency := 1".to_vec(),
            b"import Missing\ndef answer := dependency".to_vec(),
        ];
        let dotted = super::derive_source_module_plan(&dotted_paths, &dotted_sources)
            .expect_err("a dotted file stem cannot invent a module hierarchy");
        assert!(dotted.detail().contains("dotted file stem"));

        let too_many_paths = (0..=fln::SourceModuleLimits::default().max_modules)
            .map(|index| PathBuf::from(format!("Module{index}.lean")))
            .collect::<Vec<_>>();
        let exhausted = super::derive_source_module_plan(&too_many_paths, &[])
            .expect_err("module planning is bounded before suffix matching");
        assert_eq!(exhausted.disposition(), ("resource", false, 3));
        assert!(exhausted.detail().contains("planning limit"));
    }

    #[test]
    fn source_run_projects_checked_bool_results_as_json_booleans() {
        let output =
            execute_source_bytes(vec![b"def answer : Bool := 40 + 2 == 42".to_vec()], true);

        assert_eq!(output.exit_code, 0, "{}", output.stderr);
        assert!(output.stderr.is_empty());
        assert!(output.stdout.contains("\"schema\":\"fln.source-run/9\""));
        assert!(output.stdout.contains("\"finalKind\":\"bool\""));
        assert!(output.stdout.contains("\"finalValue\":true"));
        assert!(!output.stdout.contains("\"finalValue\":1"));
    }

    #[test]
    fn source_run_reports_every_interleaved_evaluation_in_command_order() {
        let source =
            b"#eval 40 + 2\ndef keep : Nat := 7\n#eval keep == 7\ndef answer : Nat := keep + 2"
                .to_vec();
        let robot = execute_source_bytes(vec![source.clone()], true);

        assert_eq!(robot.exit_code, 0, "{}", robot.stderr);
        assert!(robot.stderr.is_empty());
        assert!(robot.stdout.contains("\"schema\":\"fln.source-run/9\""));
        assert!(robot.stdout.contains("\"commands\":4"));
        assert!(robot.stdout.contains("\"definitions\":2"));
        assert!(robot.stdout.contains("\"evaluations\":2"));
        assert!(robot.stdout.contains(concat!(
            "\"evaluationResults\":[",
            "{\"command\":0,\"kind\":\"nat\",\"value\":42},",
            "{\"command\":2,\"kind\":\"bool\",\"value\":true}]"
        )));
        assert!(robot.stdout.contains("\"finalKind\":\"nat\""));
        assert!(robot.stdout.contains("\"finalValue\":9"));

        let human = execute_source_bytes(vec![source], false);
        assert_eq!(human.exit_code, 0, "{}", human.stderr);
        assert!(human.stderr.is_empty());
        assert!(human.stdout.contains(concat!(
            "evaluation results:\n",
            "  command 0 (nat): 42\n",
            "  command 2 (bool): true\n"
        )));
        assert!(human.stdout.contains("final value: 9\n"));
    }

    #[test]
    fn source_bool_projection_refuses_non_bool_runtime_scalars() {
        let error = super::project_source_closed_value(
            super::SourceResultKind::Bool,
            fln::ClosedVmValue::Scalar(2),
        )
        .expect_err("a checked Bool cannot use a scalar other than 0 or 1");

        assert!(matches!(
            &error,
            super::SourceValueProjectionError::InvalidBoolScalar(2)
        ));
        assert_eq!(
            error.to_string(),
            "checked Bool result used invalid runtime scalar 2; expected 0 or 1"
        );
    }

    #[test]
    fn source_run_executes_checked_string_batches_and_publishes_the_executed_product() {
        let output = execute_source_bytes(
            vec![
                b"def copy (value : String) := value".to_vec(),
                b"def message : String := copy \"cli\\nconnected\"".to_vec(),
            ],
            true,
        );

        assert_eq!(output.exit_code, 0, "{}", output.stderr);
        assert!(output.stderr.is_empty());
        assert!(output.stdout.contains("\"schema\":\"fln.source-run/9\""));
        assert!(output.stdout.contains("\"definitions\":2"));
        assert!(output.stdout.contains("\"finalKind\":\"string\""));
        assert!(output.stdout.contains("\"finalValue\":\"cli\\nconnected\""));
        assert!(output.stdout.contains("\"authority\":true"));

        let target = PathBuf::from("string.flbc");
        let mut publications = Vec::new();
        let published = execute_source_bytes_with_publisher(
            vec![b"def message : String := \"published\\nstring\"".to_vec()],
            None,
            SourcePublication::Flbc {
                path: PathBuf::from("string.flbc"),
                sidecar: None,
            },
            true,
            |bytes, path| {
                publications.push((path.to_path_buf(), bytes.to_vec()));
                Ok::<(), std::io::Error>(())
            },
        );
        assert_eq!(published.exit_code, 0, "{}", published.stderr);
        assert!(published.stderr.is_empty());
        assert_eq!(publications.len(), 1);
        assert_eq!(publications[0].0, target);
        let replay = execute_flbc_bytes(&publications[0].1, publications[0].1.len(), true);
        assert_eq!(replay.exit_code, 0, "{}", replay.stderr);
        assert!(replay.stderr.is_empty());
        assert!(replay.stdout.contains("\"returnKind\":\"string\""));
        assert!(
            replay
                .stdout
                .contains("\"returnValue\":\"published\\nstring\"")
        );

        let mut failed_publications = 0;
        let refused = execute_source_bytes_with_publisher(
            vec![b"def opened (value : String) : String := value".to_vec()],
            None,
            SourcePublication::Flbc {
                path: PathBuf::from("open.flbc"),
                sidecar: None,
            },
            true,
            |_bytes, _path| {
                failed_publications += 1;
                Ok::<(), std::io::Error>(())
            },
        );
        assert_eq!(refused.exit_code, crate::CAPABILITY_NOT_IMPLEMENTED_EXIT);
        assert_eq!(failed_publications, 0);
        assert!(refused.stdout.is_empty());
        assert!(refused.stderr.contains("\"authority\":false"));
        assert!(refused.stderr.contains("\"class\":\"capability\""));
        assert!(
            refused
                .stderr
                .contains("did not produce a closed Nat, String, or Bool value")
        );
    }

    #[test]
    fn source_run_emits_only_the_final_executed_artifact_after_success() {
        let target = PathBuf::from("retained-final.flbc");
        let expected = scalar_flbc_fixture(17);
        let mut publications = Vec::new();
        let output = execute_source_bytes_with_publisher(
            vec![
                b"def earlier : Nat := 11".to_vec(),
                b"def emitted : Nat := 17".to_vec(),
            ],
            None,
            SourcePublication::Flbc {
                path: target.clone(),
                sidecar: None,
            },
            true,
            |bytes, path| {
                publications.push((path.to_path_buf(), bytes.to_vec()));
                Ok::<(), std::io::Error>(())
            },
        );

        assert_eq!(output.exit_code, 0, "{}", output.stderr);
        assert!(output.stderr.is_empty());
        assert_eq!(publications, vec![(target, expected.clone())]);
        assert!(output.stdout.contains("\"schema\":\"fln.source-run/9\""));
        assert!(
            output
                .stdout
                .contains(&format!("\"bytes\":{}", expected.len()))
        );
        assert!(output.stdout.contains("\"path\":\"retained-final.flbc\""));

        let mut failed_batch_publications = 0;
        let failed_batch = execute_source_bytes_with_publisher(
            vec![
                b"def earlier : Nat := 11".to_vec(),
                b"def opened (x : Nat) : Nat := x".to_vec(),
            ],
            None,
            SourcePublication::Flbc {
                path: PathBuf::from("must-not-publish.flbc"),
                sidecar: None,
            },
            true,
            |_bytes, _path| {
                failed_batch_publications += 1;
                Ok::<(), std::io::Error>(())
            },
        );
        assert_eq!(
            failed_batch.exit_code,
            crate::CAPABILITY_NOT_IMPLEMENTED_EXIT
        );
        assert!(failed_batch.stderr.contains("\"authority\":false"));
        assert!(failed_batch.stderr.contains("\"class\":\"capability\""));
        assert_eq!(failed_batch_publications, 0);

        let publication_failure = execute_source_bytes_with_publisher(
            vec![b"def emitted : Nat := 17".to_vec()],
            None,
            SourcePublication::Flbc {
                path: PathBuf::from("refused.flbc"),
                sidecar: None,
            },
            true,
            |_bytes, _path| Err(std::io::Error::other("injected output refusal")),
        );
        assert_eq!(publication_failure.exit_code, 1);
        assert!(publication_failure.stdout.is_empty());
        assert!(publication_failure.stderr.contains("\"authority\":true"));
        assert!(publication_failure.stderr.contains("\"class\":\"output\""));
        assert!(
            publication_failure
                .stderr
                .contains("injected output refusal")
        );
    }

    #[test]
    fn source_run_emits_one_checkable_standalone_olean_environment_after_success() {
        let target = PathBuf::from("checked-environment.olean");
        let mut publications = Vec::new();
        let output = execute_source_bytes_with_publisher(
            vec![
                b"def base : Nat := 40\n#eval base + 2\ndef answer : Bool := base + 2 == 42"
                    .to_vec(),
            ],
            None,
            SourcePublication::OleanSnapshot {
                path: target.clone(),
            },
            true,
            |bytes, path| {
                publications.push((path.to_path_buf(), bytes.to_vec()));
                Ok::<(), std::io::Error>(())
            },
        );

        assert_eq!(output.exit_code, 0, "{}", output.stderr);
        assert!(output.stderr.is_empty());
        assert_eq!(publications.len(), 1);
        assert_eq!(publications[0].0, target);
        assert!(output.stdout.contains("\"schema\":\"fln.source-run/9\""));
        assert!(output.stdout.contains("\"emittedOleanSnapshot\":{"));
        assert!(output.stdout.contains("\"module\":false"));

        let artifact = &publications[0].1;
        let decoded =
            fln::decode_olean_artifact(artifact, fln::OleanDecodeLimits::new(artifact.len()))
                .expect("the emitted standalone snapshot decodes through the public door");
        assert!(!decoded.module.is_module);
        assert!(
            decoded.constants.len() > 3,
            "the checked seed is closed inside the snapshot"
        );
        let checked = check_olean_bytes(artifact.clone(), artifact.len(), true);
        assert_eq!(checked.exit_code, 0, "{}", checked.stderr);
        assert!(checked.stderr.is_empty());
        assert!(checked.stdout.contains("\"outcome\":\"complete\""));
        assert!(checked.stdout.contains("\"authority\":true"));

        let mut late_publications = 0;
        let late_failure = execute_source_bytes_with_publisher(
            vec![b"#eval 40 + 2\ndef broken : Nat := missing".to_vec()],
            None,
            SourcePublication::OleanSnapshot {
                path: PathBuf::from("must-not-exist.olean"),
            },
            true,
            |_bytes, _path| {
                late_publications += 1;
                Ok::<(), std::io::Error>(())
            },
        );
        assert_eq!(late_failure.exit_code, 1);
        assert!(late_failure.stdout.is_empty());
        assert_eq!(late_publications, 0);

        let collision = execute_source_bytes_with_publisher(
            vec![b"def answer : Nat := 42".to_vec()],
            None,
            SourcePublication::OleanSnapshot {
                path: PathBuf::from("existing.olean"),
            },
            true,
            |_bytes, _path| Err(std::io::Error::from(std::io::ErrorKind::AlreadyExists)),
        );
        assert_eq!(collision.exit_code, 1);
        assert!(collision.stdout.is_empty());
        assert!(collision.stderr.contains("\"class\":\"output\""));
        assert!(collision.stderr.contains("\"authority\":true"));
    }

    #[test]
    fn olean_snapshot_writer_budget_is_a_nonanswer_and_contract_faults_are_internal() {
        let budget = fln::OleanWriteError::Budget {
            resource: fln::OleanWriteResource::Bytes,
            limit: 1,
            attempted: 2,
        };
        assert_eq!(
            olean_write_error_disposition(&budget),
            ("resource", false, 3)
        );

        let contract = fln::OleanWriteError::Contract {
            what: "planted writer contract fault",
        };
        assert_eq!(
            olean_write_error_disposition(&contract),
            ("internal-fault", false, 4)
        );
    }

    #[test]
    fn source_run_publication_exhaustion_is_a_nonanswer_on_both_sides_of_link() {
        let cases = [
            (
                false,
                fln::AtomicCreateStep::WriteChunk {
                    offset: 0,
                    chunk_len: 1,
                    total_len: 1,
                },
                "the target was not created",
            ),
            (
                true,
                fln::AtomicCreateStep::SyncDirectoryAfterLink,
                "the complete target already exists",
            ),
        ];

        for (target_created, step, state) in cases {
            let output = execute_source_bytes_with_publisher(
                vec![b"def emitted : Nat := 17".to_vec()],
                None,
                SourcePublication::Flbc {
                    path: PathBuf::from("resource-exhausted.flbc"),
                    sidecar: None,
                },
                true,
                |_bytes, _path| {
                    Err::<(), _>(fln::AtomicCreateError::<std::convert::Infallible>::Io {
                        step,
                        target_created,
                        source: std::io::Error::from(std::io::ErrorKind::StorageFull),
                    })
                },
            );

            assert_eq!(output.exit_code, 3, "{}", output.stderr);
            assert!(output.stdout.is_empty());
            assert!(output.stderr.contains("\"authority\":false"));
            assert!(output.stderr.contains("\"class\":\"resource\""));
            assert!(output.stderr.contains("publication I/O failed at"));
            assert!(output.stderr.contains(state));
        }

        let compound = execute_source_bytes_with_publisher(
            vec![b"def emitted : Nat := 17".to_vec()],
            None,
            SourcePublication::Flbc {
                path: PathBuf::from("resource-exhausted-compound.flbc"),
                sidecar: None,
            },
            true,
            |_bytes, _path| {
                Err::<(), _>(
                    fln::AtomicCreateError::<std::convert::Infallible>::Cleanup {
                        primary: Box::new(fln::AtomicCreateError::Io {
                            step: fln::AtomicCreateStep::WriteChunk {
                                offset: 0,
                                chunk_len: 1,
                                total_len: 1,
                            },
                            target_created: false,
                            source: std::io::Error::from(std::io::ErrorKind::StorageFull),
                        }),
                        cleanup: Box::new(fln::AtomicCreateError::Io {
                            step: fln::AtomicCreateStep::RemoveStaging,
                            target_created: false,
                            source: std::io::Error::from(std::io::ErrorKind::PermissionDenied),
                        }),
                    },
                )
            },
        );
        assert_eq!(compound.exit_code, 3, "{}", compound.stderr);
        assert!(compound.stdout.is_empty());
        assert!(compound.stderr.contains("\"authority\":false"));
        assert!(compound.stderr.contains("\"class\":\"resource\""));
        assert!(compound.stderr.contains("publication I/O failed at write"));
        assert!(compound.stderr.contains("staging cleanup also failed"));
        assert!(compound.stderr.contains("remove staging link"));
        assert!(compound.stderr.contains("the target was not created"));
    }

    #[test]
    fn source_run_sidecar_is_exact_and_published_before_its_product() {
        let flbc_path = PathBuf::from("bound-product.flbc");
        let sidecar_path = PathBuf::from("bound-product.flbc.sidecar");
        let expected_product = scalar_flbc_fixture(23);
        let mut publications = Vec::new();
        let output = execute_source_bytes_with_publisher(
            vec![b"def emitted : Nat := 23".to_vec()],
            None,
            SourcePublication::Flbc {
                path: flbc_path.clone(),
                sidecar: Some(SourceSidecarPublication {
                    path: sidecar_path.clone(),
                    toolchain_image: Some(b"injected toolchain image".to_vec()),
                }),
            },
            true,
            |bytes, path| {
                publications.push((path.to_path_buf(), bytes.to_vec()));
                Ok::<(), std::io::Error>(())
            },
        );

        assert_eq!(output.exit_code, 0, "{}", output.stderr);
        assert_eq!(publications.len(), 2);
        assert_eq!(publications[0].0, sidecar_path);
        assert_eq!(publications[1], (flbc_path, expected_product.clone()));
        let verified = fln::verify_source_run_flbc_sidecar(
            &publications[0].1,
            &expected_product,
            b"injected toolchain image",
        )
        .expect("the emitted sidecar binds the exact emitted product");
        let replay = super::execute_flbc_bytes_with_sidecar(
            &expected_product,
            expected_product.len(),
            Some(&verified),
            true,
            fln::VmExecutionLimits::user_program(),
        );
        assert_eq!(replay.exit_code, 0, "{}", replay.stderr);
        assert!(replay.stdout.contains("\"sidecar\":{\"verified\":true"));
        assert!(output.stdout.contains("\"emittedSidecar\":{"));
        assert!(output.stdout.contains("\"profile\":\"standard\""));

        let mut failed_publications = 0;
        let failed = execute_source_bytes_with_publisher(
            vec![b"def opened (x : Nat) : Nat := x".to_vec()],
            None,
            SourcePublication::Flbc {
                path: PathBuf::from("not-published.flbc"),
                sidecar: Some(SourceSidecarPublication {
                    path: PathBuf::from("not-published.sidecar"),
                    toolchain_image: Some(b"injected toolchain image".to_vec()),
                }),
            },
            true,
            |_bytes, _path| {
                failed_publications += 1;
                Ok::<(), std::io::Error>(())
            },
        );
        assert_eq!(failed.exit_code, crate::CAPABILITY_NOT_IMPLEMENTED_EXIT);
        assert!(failed.stderr.contains("\"authority\":false"));
        assert!(failed.stderr.contains("\"class\":\"capability\""));
        assert_eq!(failed_publications, 0);
    }

    #[test]
    fn execution_limit_options_share_strict_parsing_across_the_three_doors() {
        for args in [
            vec!["--fln-max-steps=17", "--fln-max-frames", "23", "Main.lean"],
            vec!["Main.lean", "--fln-max-steps", "17", "--fln-max-frames=23"],
        ] {
            let args = args.into_iter().map(OsString::from).collect::<Vec<_>>();
            let super::MultiplexerCommand::SourceRun { vm_limits, .. } =
                super::parse_source_run(args.clone()).unwrap()
            else {
                panic!("source command")
            };
            assert_eq!((vm_limits.max_steps, vm_limits.max_stack_depth), (17, 23));
            let super::MultiplexerCommand::FlbcRun { vm_limits, .. } =
                super::parse_flbc_run(args.clone()).unwrap()
            else {
                panic!("artifact command")
            };
            assert_eq!((vm_limits.max_steps, vm_limits.max_stack_depth), (17, 23));
            let super::LeanCommand::Source { vm_limits, .. } =
                super::parse_lean_command(args).unwrap()
            else {
                panic!("lean command")
            };
            assert_eq!((vm_limits.max_steps, vm_limits.max_stack_depth), (17, 23));
        }
        for flag in ["--fln-max-steps", "--fln-max-frames"] {
            for value in ["", "-1", "+1", "1.5", " 1", "١", "18446744073709551616"] {
                let args = vec![format!("{flag}={value}").into(), "Main.lean".into()];
                assert!(
                    super::parse_source_run(args.clone()).is_err(),
                    "{flag}={value}"
                );
                assert!(
                    super::parse_flbc_run(args.clone()).is_err(),
                    "{flag}={value}"
                );
                assert!(super::parse_lean_command(args).is_err(), "{flag}={value}");
            }
            let duplicate = vec![
                flag.into(),
                "3".into(),
                format!("{flag}=4").into(),
                "Main.lean".into(),
            ];
            assert!(super::parse_source_run(duplicate.clone()).is_err());
            assert!(super::parse_flbc_run(duplicate.clone()).is_err());
            assert!(super::parse_lean_command(duplicate).is_err());
            let missing = vec![flag.into()];
            assert!(super::parse_source_run(missing.clone()).is_err());
            assert!(super::parse_flbc_run(missing.clone()).is_err());
            assert!(super::parse_lean_command(missing).is_err());
            for value in [0, u64::MAX] {
                let args = vec![format!("{flag}={value}").into(), "Main.lean".into()];
                assert!(super::parse_source_run(args.clone()).is_ok());
                assert!(super::parse_flbc_run(args.clone()).is_ok());
                assert!(super::parse_lean_command(args).is_ok());
            }
        }
        let stopped = vec!["--".into(), "--fln-max-steps=7".into()];
        let super::LeanCommand::Source {
            path, vm_limits, ..
        } = super::parse_lean_command(stopped.clone()).unwrap()
        else {
            panic!("literal source path")
        };
        assert_eq!(path, PathBuf::from("--fln-max-steps=7"));
        assert_eq!(vm_limits, fln::VmExecutionLimits::user_program());
        let super::MultiplexerCommand::SourceRun {
            paths, vm_limits, ..
        } = super::parse_source_run(stopped.clone()).unwrap()
        else {
            panic!("literal source paths")
        };
        assert_eq!(paths, vec![path.clone()]);
        assert_eq!(vm_limits, fln::VmExecutionLimits::user_program());
        let super::MultiplexerCommand::FlbcRun {
            path: actual,
            vm_limits,
            ..
        } = super::parse_flbc_run(stopped).unwrap()
        else {
            panic!("literal artifact path")
        };
        assert_eq!(actual, path);
        assert_eq!(vm_limits, fln::VmExecutionLimits::user_program());
        assert!(
            super::parse_lean_command([
                "--src-deps".into(),
                "--fln-max-steps=1".into(),
                "Main.lean".into(),
            ])
            .is_err()
        );
    }

    #[test]
    fn execution_limit_options_preserve_operand_boundaries() {
        for args in [
            vec!["--max-bytes", "--fln-max-steps=0", "12", "Main.lean"],
            vec!["--max-bytes", "--fln-max-frames=0", "12", "Main.lean"],
            vec!["--fln-max-steps", "--jobs=1", "12", "Main.lean"],
            vec!["--fln-max-frames", "--jobs=1", "12", "Main.lean"],
            vec![
                "--fln-max-steps",
                "--import-posture=recheck",
                "12",
                "Main.lean",
            ],
            vec![
                "--fln-max-frames",
                "--import-posture=recheck",
                "12",
                "Main.lean",
            ],
            vec!["--jobs", "--fln-max-steps=0", "2", "Main.lean"],
            vec![
                "--import-posture",
                "--fln-max-steps=0",
                "recheck",
                "Main.lean",
            ],
            vec!["--fln-max-steps", "--", "12", "Main.lean"],
        ] {
            let args = args.into_iter().map(OsString::from).collect::<Vec<_>>();
            assert!(super::parse_source_run(args.clone()).is_err(), "{args:?}");
            assert!(super::parse_flbc_run(args.clone()).is_err(), "{args:?}");
            assert!(super::parse_lean_command(args.clone()).is_err(), "{args:?}");
        }

        let super::MultiplexerCommand::SourceRun {
            jobs,
            import_posture,
            emit_flbc,
            emit_sidecar,
            vm_limits,
            ..
        } = super::parse_source_run(
            [
                "--jobs=2",
                "--import-posture",
                "recheck",
                "--emit-flbc",
                "--fln-max-steps=17",
                "--emit-sidecar",
                "--jobs=3",
                "Main.lean",
            ]
            .into_iter()
            .map(OsString::from)
            .collect(),
        )
        .unwrap()
        else {
            panic!("source command")
        };
        assert_eq!(jobs.unwrap().get(), 2);
        assert_eq!(import_posture, super::ImportPosture::Recheck);
        assert_eq!(emit_flbc, Some(PathBuf::from("--fln-max-steps=17")));
        assert_eq!(emit_sidecar, Some(PathBuf::from("--jobs=3")));
        assert_eq!(vm_limits, fln::VmExecutionLimits::user_program());

        let super::MultiplexerCommand::FlbcRun {
            sidecar, vm_limits, ..
        } = super::parse_flbc_run(
            ["--sidecar", "--fln-max-frames=17", "product.flbc"]
                .into_iter()
                .map(OsString::from)
                .collect(),
        )
        .unwrap()
        else {
            panic!("artifact command")
        };
        assert_eq!(sidecar, Some(PathBuf::from("--fln-max-frames=17")));
        assert_eq!(vm_limits, fln::VmExecutionLimits::user_program());
    }

    #[test]
    fn source_run_emit_option_is_single_and_respects_the_option_terminator() {
        let parsed = parse_source_run(vec![
            OsString::from("--emit-flbc=product.flbc"),
            OsString::from("input.lean"),
        ])
        .expect("one emission path is valid");
        assert!(matches!(
            parsed,
            super::MultiplexerCommand::SourceRun {
                emit_flbc: Some(path),
                paths,
                ..
            } if path.as_path() == std::path::Path::new("product.flbc")
                && paths.len() == 1
                && paths[0].as_path() == std::path::Path::new("input.lean")
        ));

        let duplicate = parse_source_run(vec![
            OsString::from("--emit-flbc"),
            OsString::from("one.flbc"),
            OsString::from("--emit-flbc=two.flbc"),
            OsString::from("input.lean"),
        ])
        .expect_err("duplicate emission paths are ambiguous");
        assert!(duplicate.to_string().contains("at most once"));

        let sidecar_without_product = parse_source_run(vec![
            OsString::from("--emit-sidecar=product.sidecar"),
            OsString::from("input.lean"),
        ])
        .expect_err("a sidecar without a product is ambiguous");
        assert!(
            sidecar_without_product
                .to_string()
                .contains("requires --emit-flbc")
        );

        let same_path = parse_source_run(vec![
            OsString::from("--emit-flbc=product.flbc"),
            OsString::from("--emit-sidecar=product.flbc"),
            OsString::from("input.lean"),
        ])
        .expect_err("one path cannot carry two schemas");
        assert!(same_path.to_string().contains("different paths"));

        let aliased_path = parse_source_run(vec![
            OsString::from("--emit-flbc=product.flbc"),
            OsString::from("--emit-sidecar=./product.flbc"),
            OsString::from("input.lean"),
        ])
        .expect_err("lexical aliases cannot carry two schemas");
        assert!(aliased_path.to_string().contains("different paths"));

        let both = parse_source_run(vec![
            OsString::from("--emit-flbc=product.flbc"),
            OsString::from("--emit-sidecar=product.sidecar"),
            OsString::from("input.lean"),
        ])
        .expect("the product and sidecar pair is explicit");
        assert!(matches!(
            both,
            super::MultiplexerCommand::SourceRun {
                emit_flbc: Some(flbc),
                emit_sidecar: Some(sidecar),
                ..
            } if flbc == std::path::Path::new("product.flbc")
                && sidecar == std::path::Path::new("product.sidecar")
        ));

        let snapshot = parse_source_run(vec![
            OsString::from("--emit-olean-snapshot=environment.olean"),
            OsString::from("input.lean"),
        ])
        .expect("one standalone snapshot path is valid");
        assert!(matches!(
            snapshot,
            super::MultiplexerCommand::SourceRun {
                emit_flbc: None,
                emit_sidecar: None,
                emit_olean_snapshot: Some(path),
                ..
            } if path == std::path::Path::new("environment.olean")
        ));

        let duplicate_snapshot = parse_source_run(vec![
            OsString::from("--emit-olean-snapshot=one.olean"),
            OsString::from("--emit-olean-snapshot"),
            OsString::from("two.olean"),
            OsString::from("input.lean"),
        ])
        .expect_err("duplicate standalone snapshot paths are ambiguous");
        assert!(duplicate_snapshot.to_string().contains("at most once"));

        let mixed_products = parse_source_run(vec![
            OsString::from("--emit-flbc=product.flbc"),
            OsString::from("--emit-olean-snapshot=environment.olean"),
            OsString::from("input.lean"),
        ])
        .expect_err("independently durable products cannot imply one transaction");
        assert!(mixed_products.to_string().contains("mutually exclusive"));

        let snapshot_alias = parse_source_run(vec![
            OsString::from("--emit-olean-snapshot=./input.lean"),
            OsString::from("input.lean"),
        ])
        .expect_err("a snapshot must not overwrite or alias its source");
        assert!(snapshot_alias.to_string().contains("aliases source input"));

        let terminated = parse_source_run(vec![
            OsString::from("--"),
            OsString::from("--emit-flbc=ordinary-source-name"),
        ])
        .expect("the option terminator makes the spelling an input path");
        assert!(matches!(
            terminated,
            super::MultiplexerCommand::SourceRun {
                emit_flbc: None,
                paths,
                ..
            } if paths.len() == 1
                && paths[0].as_path()
                    == std::path::Path::new("--emit-flbc=ordinary-source-name")
        ));
    }

    #[test]
    fn source_run_executes_dependent_commands_from_one_file() {
        let output = execute_source_bytes(
            vec![b"-- def hidden\r\ndef first (x y : Nat) : Nat := x\r\ndef selected : Nat := first 17 29".to_vec()],
            true,
        );

        assert_eq!(output.exit_code, 0, "{}", output.stderr);
        assert!(output.stderr.is_empty());
        assert!(output.stdout.contains("\"definitions\":2"));
        assert!(output.stdout.contains("\"finalValue\":17"));
        assert!(output.stdout.contains("\"authority\":true"));
    }

    #[test]
    fn source_run_reports_nonclosed_final_definition_as_capability_stop_without_panicking() {
        let output = execute_source_bytes(vec![b"def first (x y : Nat) : Nat := x".to_vec()], true);

        assert_eq!(output.exit_code, crate::CAPABILITY_NOT_IMPLEMENTED_EXIT);
        assert!(output.stdout.is_empty());
        assert!(output.stderr.contains("\"authority\":false"));
        assert!(output.stderr.contains("\"class\":\"capability\""));
        assert!(
            output
                .stderr
                .contains("final command did not produce a closed Nat, String, or Bool value")
        );
    }

    #[test]
    fn source_run_reports_declarations_only_as_usage_and_adopts_nonanswer_dispositions() {
        let decls_only = execute_source_bytes(
            vec![b"theorem t (P : Prop) (h : P) : P := h".to_vec()],
            true,
        );
        assert_eq!(decls_only.exit_code, 2, "{}", decls_only.stderr);
        assert!(decls_only.stdout.is_empty());
        assert!(decls_only.stderr.contains("\"authority\":false"));
        assert!(decls_only.stderr.contains("\"class\":\"usage\""));
        assert!(
            decls_only
                .stderr
                .contains("source contains only declarations")
        );

        let unprintable_eval = execute_source_bytes(
            vec![b"structure R where\n  x : Nat\n#eval R.mk 3".to_vec()],
            true,
        );
        assert_eq!(
            unprintable_eval.exit_code,
            crate::CAPABILITY_NOT_IMPLEMENTED_EXIT,
            "{}",
            unprintable_eval.stderr
        );
        assert!(unprintable_eval.stdout.is_empty());
        assert!(unprintable_eval.stderr.contains("\"authority\":false"));
        assert!(unprintable_eval.stderr.contains("\"class\":\"capability\""));

        let imported_macro_capability = fln::EngineExecutionError::ImportedMacro {
            disposition: ("capability", false, crate::CAPABILITY_NOT_IMPLEMENTED_EXIT),
            message: "imported macro stopped at capability boundary".to_owned(),
        };
        assert_eq!(
            execution_error_disposition(&imported_macro_capability),
            ("capability", false, crate::CAPABILITY_NOT_IMPLEMENTED_EXIT)
        );
        let imported_macro_resource = fln::EngineExecutionError::ImportedMacro {
            disposition: ("resource", false, 3),
            message: "imported macro hit budget".to_owned(),
        };
        assert_eq!(
            execution_error_disposition(&imported_macro_resource),
            ("resource", false, 3)
        );
        let imported_macro_rejection = fln::EngineExecutionError::ImportedMacro {
            disposition: ("macro", false, 1),
            message: "imported macro threw user error".to_owned(),
        };
        assert_eq!(
            execution_error_disposition(&imported_macro_rejection),
            ("execution", true, 1)
        );
    }

    #[test]
    fn check_olean_renders_a_council_halt_as_inconclusive() {
        let halted = fln::EngineAdmissionError::BatchDeclaration {
            index: 0,
            error: Box::new(fln::EngineAdmissionError::CouncilHalted {
                summary: "independent checker did not answer".to_owned(),
            }),
        };
        assert_eq!(
            admission_error_disposition(&halted),
            ("inconclusive", false, 3)
        );
    }

    #[test]
    fn source_run_preserves_nested_nonanswers_and_internal_faults() {
        let inconclusive = fln::EngineExecutionError::BatchCommand {
            index: 1,
            error: Box::new(fln::EngineExecutionError::CouncilHalted {
                summary: "independent checker did not answer".to_owned(),
            }),
            at: None,
        };
        assert_eq!(
            execution_error_disposition(&inconclusive),
            ("inconclusive", false, 3)
        );

        let internal = fln::EngineExecutionError::BatchCommand {
            index: 1,
            error: Box::new(fln::EngineExecutionError::CheckerBridge {
                detail: "projection mismatch".to_owned(),
            }),
            at: None,
        };
        assert_eq!(
            execution_error_disposition(&internal),
            ("internal-fault", false, 4)
        );

        let exhausted = fln::EngineExecutionError::AllocationFailure {
            resource: "definition batch results",
            requested: usize::MAX,
        };
        assert_eq!(
            execution_error_disposition(&exhausted),
            ("resource", false, 3)
        );

        // Compiler-stage budgets are FL-INV-07 too. Folding them into
        // `execution` / exit 1 would promote exhaustion to a source verdict.
        let lowering_budget = fln::EngineExecutionError::BatchCommand {
            index: 0,
            error: Box::new(fln::EngineExecutionError::Lowering(
                fln::LoweringError::AllocationFailure {
                    table: "functions",
                    requested: usize::MAX,
                },
            )),
            at: None,
        };
        assert_eq!(
            execution_error_disposition(&lowering_budget),
            ("resource", false, 3)
        );

        let lowering_fault =
            fln::EngineExecutionError::Lowering(fln::LoweringError::InternalInvariant {
                reason: "register file shrank",
            });
        assert_eq!(
            execution_error_disposition(&lowering_fault),
            ("internal-fault", false, 4)
        );

        // with_source_seed is ordinary admission. The old seed catch-all
        // rendered this as `seed` / exit 1.
        let seed_exhausted = fln::EngineAdmissionError::AllocationFailure {
            resource: "seed declaration table",
            requested: usize::MAX,
        };
        assert_eq!(
            admission_error_disposition(&seed_exhausted),
            ("resource", false, 3)
        );

        let open_graph = fln::EngineExecutionError::MissingSourceImports {
            module: fln::Name::from_components(["Main"]),
            imports: vec![fln::Name::from_components(["Missing"])],
        };
        assert_eq!(
            execution_error_disposition(&open_graph),
            ("module-graph", false, 1)
        );
        let empty_entry = fln::EngineExecutionError::EmptySourceEntry {
            module: fln::Name::from_components(["Main"]),
        };
        assert_eq!(
            execution_error_disposition(&empty_entry),
            ("module-graph", false, 1)
        );
        let module_budget = fln::EngineExecutionError::SourceModuleLimit {
            observed: 2,
            limit: 1,
        };
        assert_eq!(
            execution_error_disposition(&module_budget),
            ("resource", false, 3)
        );
        let visibility = fln::EngineExecutionError::SourceModuleVisibility {
            module: fln::Name::from_components(["B"]),
            declaration: fln::Name::from_components(["borrowed"]),
            referenced: fln::Name::from_components(["leaked"]),
            owner: fln::Name::from_components(["A"]),
        };
        assert_eq!(
            execution_error_disposition(&visibility),
            ("module-graph", false, 1)
        );
        let visibility_budget = fln::EngineExecutionError::SourceDependencyPresentationLimit {
            observed: 2,
            limit: 1,
        };
        assert_eq!(
            execution_error_disposition(&visibility_budget),
            ("resource", false, 3)
        );
    }

    #[test]
    fn source_run_preserves_frontend_refusal_as_an_authoritative_error() {
        // See lean_personality_preserves_typed_source_failures_without_fln_framing for why
        // this is not g04_reference_fixture.lean any more.
        let source = repository_path("crates/fln-cli/tests/fixtures/lexical_refusal.lean");
        let output = run([
            OsString::from("run"),
            OsString::from("--json"),
            source.into_os_string(),
        ]);
        assert_eq!(output.exit_code, crate::CAPABILITY_NOT_IMPLEMENTED_EXIT);
        assert!(output.stdout.is_empty());
        assert!(output.stderr.contains("\"outcome\":\"error\""));
        assert!(output.stderr.contains("\"authority\":false"));
        assert!(output.stderr.contains("\"class\":\"capability\""));
        assert!(output.stderr.contains("frontend refused source"));
        assert!(output.stderr.contains("lexical analysis reported"));
        assert!(output.stderr.contains("\"detailTruncated\":false"));
    }

    #[test]
    fn mixed_lean_source_never_prints_checks_before_a_prefix_vm_failure() {
        let kernel = fln::Budget::for_stack_bytes(SOURCE_RUN_KERNEL_STACK_BYTES);
        let engine = fln::Engine::with_source_seed(fln::EngineAdmissionLimits::new(kernel))
            .expect("the source seed reaches both checker seats")
            .into_complete()
            .expect("the source seed answers completely");
        let outcome = engine
            .execute_source_commands_with_checks(
                b"def pfx : Nat := 7\n#check pfx",
                &fln::KVMap::new(),
                fln::EngineExecutionLimits::new(kernel),
            )
            .expect("the real mixed source pipeline completes before the planted VM exit");
        let fln::Outcome::Complete(mut completed) = outcome else {
            panic!("the real mixed source pipeline must answer completely"); // ubs:ignore — test-only diagnostic.
        };
        let usage = match &completed.batch.executions[0].exit {
            fln::VmExit::Returned(returned) => returned.usage,
            fln::VmExit::Panicked { .. } | fln::VmExit::Refused { .. } => {
                panic!("the planted prefix begins as a normal return"); // ubs:ignore — test-only diagnostic.
            }
        };
        completed.batch.executions[0].exit = fln::VmExit::Panicked {
            message: "planted prefix panic".to_owned(),
            usage,
        };

        let output = render_lean_source_commands(&completed, super::WarningSink::Unreachable);
        assert_eq!(output.exit_code, 1);
        assert!(output.stdout.is_empty());
        assert!(output.stderr.starts_with("lean: program-panic: "));
        assert!(output.stderr.contains("source command 0 panicked"));
        assert!(output.stderr.contains("planted prefix panic"));
        assert!(!output.stderr.contains("pfx : Nat"));
    }

    #[test]
    fn imported_entry_never_prints_after_a_module_prefix_vm_failure() {
        let kernel = fln::Budget::for_stack_bytes(SOURCE_RUN_KERNEL_STACK_BYTES);
        let engine = fln::Engine::with_source_seed(fln::EngineAdmissionLimits::new(kernel))
            .expect("the source seed reaches both checker seats")
            .into_complete()
            .expect("the source seed answers completely");
        let base = fln::Name::from_components(["Base"]);
        let main = fln::Name::from_components(["Main"]);
        let modules = [
            fln::SourceModuleInput {
                name: &base,
                source: b"#check Nat\n#eval 7\ndef imported : Nat := 7",
            },
            fln::SourceModuleInput {
                name: &main,
                source: b"import Base\n#check imported",
            },
        ];
        let outcome = engine
            .execute_source_modules_with_entry_checks(
                &modules,
                &main,
                &fln::KVMap::new(),
                fln::EngineExecutionLimits::new(kernel),
            )
            .expect("the imported entry completes before the planted VM exit");
        let fln::Outcome::Complete(mut completed) = outcome else {
            panic!("the imported entry must answer completely"); // ubs:ignore — test-only diagnostic.
        };
        assert_eq!(completed.dependency_command_count, 3);
        assert_eq!(completed.dependency_execution_command_indices, [1, 2]);

        let exact_indices = completed.dependency_execution_command_indices.clone();
        completed.dependency_execution_command_indices.pop();
        let mismatch = render_lean_source_module_commands(&completed);
        assert_eq!(mismatch.exit_code, 4);
        assert!(mismatch.stdout.is_empty());
        assert!(mismatch.stderr.starts_with("lean: internal-fault: "));
        assert!(
            mismatch
                .stderr
                .contains("index table did not cover every execution")
        );
        completed.dependency_execution_command_indices = exact_indices;

        completed.dependency_execution_command_indices[0] = completed.dependency_command_count;
        let out_of_range = render_lean_source_module_commands(&completed);
        assert_eq!(out_of_range.exit_code, 4);
        assert!(out_of_range.stdout.is_empty());
        assert!(out_of_range.stderr.starts_with("lean: internal-fault: "));
        assert!(
            out_of_range
                .stderr
                .contains("not strictly increasing in range")
        );
        completed.dependency_execution_command_indices[0] = 1;

        let prefix = completed
            .dependency_prefix
            .as_mut()
            .expect("the imported evaluation is the real query prefix");
        let usage = match &prefix.executions[0].exit {
            fln::VmExit::Returned(returned) => returned.usage,
            fln::VmExit::Panicked { .. } | fln::VmExit::Refused { .. } => {
                panic!("the planted imported evaluation begins as a normal return"); // ubs:ignore — test-only diagnostic.
            }
        };
        prefix.executions[0].exit = fln::VmExit::Panicked {
            message: "planted imported panic".to_owned(),
            usage,
        };

        let output = render_lean_source_module_commands(&completed);
        assert_eq!(output.exit_code, 1);
        assert!(output.stdout.is_empty());
        assert!(output.stderr.starts_with("lean: program-panic: "));
        assert!(output.stderr.contains("source command 1 panicked"));
        assert!(!output.stderr.contains("source command 0 panicked"));
        assert!(output.stderr.contains("planted imported panic"));
        assert!(!output.stderr.contains("imported : Nat"));
    }

    #[test]
    fn source_run_failure_details_are_bounded_and_marked() {
        let output = source_failure(
            "execution",
            &"x".repeat(5000),
            true,
            SourcePresentation::Fln { json: true },
            1,
        );
        assert_eq!(output.exit_code, 1);
        assert!(output.stdout.is_empty());
        assert!(output.stderr.contains("\"detailTruncated\":true"));
        assert!(output.stderr.len() < 5000);
    }

    #[test]
    fn source_run_input_exhaustion_is_a_nonanswer_not_a_rejection() {
        let source = repository_path("vendor/lean4-src/tests/lake/examples/deps/root/Root.lean");
        let output = run([
            OsString::from("run"),
            OsString::from("--json"),
            OsString::from("--max-bytes=0"),
            source.into_os_string(),
        ]);
        assert_eq!(output.exit_code, 3);
        assert!(output.stdout.is_empty());
        assert!(output.stderr.contains("\"authority\":false"));
        assert!(output.stderr.contains("\"class\":\"resource\""));
        assert!(output.stderr.contains("0-byte input limit"));
    }

    #[test]
    fn goals_coordinates_keep_colons_inside_paths() {
        for (input, path, line, col) in [
            ("a:b.lean:7", "a:b.lean", 7, None),
            (r"C:\work\A.lean:2:3", r"C:\work\A.lean", 2, Some(3)),
            ("12:4", "12", 4, None),
        ] {
            assert_eq!(super::parse_path_line_col(input), Some((path, line, col)));
        }
        for input in ["A.lean:0", "A.lean:3:0"] {
            assert!(super::parse_goals(vec![input.into()]).is_err());
        }
    }

    #[test]
    fn multiplexer_help_and_usage_errors_have_distinct_exit_codes() {
        let help = run(std::iter::empty());
        assert_eq!(help.exit_code, 0);
        assert!(help.stdout.starts_with("Usage:\n  fln check-olean"));
        assert!(help.stdout.contains("\n  fln run"));
        assert!(help.stdout.contains("ordered bounded #eval commands"));
        assert!(
            help.stdout
                .contains("final command's exact executed artifact")
        );
        assert!(help.stdout.contains("fln olean diff"));
        assert!(help.stdout.contains("fln ilean inspect"));
        assert!(help.stdout.contains("fln ir inspect"));

        let error = run([OsString::from("olean"), OsString::from("decode")]);
        assert_eq!(error.exit_code, 2);
        assert!(error.stdout.is_empty());
        assert!(error.stderr.contains("unknown olean subcommand"));
    }

    // ---- trust surfaces ----------------------------------------------------

    fn unique_scratch_root(label: &str) -> PathBuf {
        let unique = format!(
            "fln-cli-trust-surface-{label}-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .expect("system time is after the Unix epoch")
                .as_nanos()
        );
        let root = std::env::var_os("CARGO_TARGET_TMPDIR")
            .map(Into::into)
            .unwrap_or_else(std::env::temp_dir)
            .join(unique);
        std::fs::create_dir_all(&root).expect("create trust-surface scratch root");
        root
    }

    /// One real checked environment, emitted through the product door, as an
    /// import-free non-module snapshot: the same artifact class the bounded
    /// check-olean and trust surfaces consume.
    /// A source axiom, a theorem that uses it, and a definition whose closure is
    /// axiom-free: `Nat` addition is a checked definition in this seed, not an
    /// axiom. The pin accepts the file and prints `42`.
    fn checked_snapshot_fixture(root: &std::path::Path) -> PathBuf {
        let source = root.join("answer_source.lean");
        std::fs::write(
            &source,
            "axiom answerAx : 40 + 2 = 42\ntheorem answer_eq : 40 + 2 = 42 := answerAx\n\
             def answer : Nat := 40 + 2\n#eval answer\n",
        )
        .expect("write trust-surface source fixture");
        let snapshot = root.join("answer_snapshot.olean");
        let output = run([
            OsString::from("run"),
            OsString::from("--emit-olean-snapshot"),
            snapshot.clone().into_os_string(),
            source.clone().into_os_string(),
        ]);
        assert_eq!(output.exit_code, 0, "{}", output.stderr);
        assert!(snapshot.is_file(), "the snapshot must be published");
        snapshot
    }

    #[test]
    fn identity_reports_baked_suite_lock_facts() {
        let robot = run([OsString::from("identity"), OsString::from("--json")]);
        assert_eq!(robot.exit_code, 0, "{}", robot.stderr);
        assert!(robot.stderr.is_empty());
        assert!(robot.stdout.contains("\"schema\":\"fln.identity/1\""));
        assert!(
            robot
                .stdout
                .contains("\"modes\":[\"faithful\",\"sound\",\"frontier\"]")
        );

        // The baked reference pin must equal the SUITE.lock row this tree
        // carries — identity derives, it never transcribes.
        let lock = std::fs::read_to_string(repository_path("SUITE.lock")).expect("read SUITE.lock");
        let tag = lock
            .lines()
            .find_map(|line| {
                let rest = line.strip_prefix("reference ")?;
                rest.split_ascii_whitespace()
                    .find_map(|word| word.strip_prefix("tag="))
            })
            .expect("SUITE.lock carries a reference row");
        assert!(
            robot
                .stdout
                .contains(&format!("\"reference\":{{\"tag\":\"{tag}\"")),
            "identity must report the SUITE.lock reference tag {tag}"
        );

        let human = run([OsString::from("identity")]);
        assert_eq!(human.exit_code, 0, "{}", human.stderr);
        assert!(human.stdout.contains("fln identity"));
        assert!(human.stdout.contains(&format!("reference pin: {tag}")));
        assert!(human.stdout.contains("modes: faithful, sound, frontier"));
    }

    #[test]
    fn audit_tcb_inventories_axioms_over_a_closed_set() {
        let root = unique_scratch_root("audit");
        let snapshot = checked_snapshot_fixture(&root);
        let robot = run([
            OsString::from("audit"),
            OsString::from("--tcb"),
            OsString::from("--json"),
            snapshot.clone().into_os_string(),
        ]);
        assert_eq!(robot.exit_code, 0, "{}", robot.stderr);
        assert!(robot.stdout.contains("\"schema\":\"fln.audit-tcb/1\""));
        assert!(robot.stdout.contains("\"modules\":1"));
        assert!(
            robot.stdout.contains("\"name\":\"answerAx\""),
            "the source's own axiom must appear in the inventory: {}",
            robot.stdout
        );
        for checked in ["Nat", "Nat.add", "answer_eq", "answer"] {
            assert!(
                !robot.stdout.contains(&format!("\"name\":\"{checked}\"")),
                "the checked `{checked}` must not be inventoried as an axiom"
            );
        }
        assert!(!robot.stdout.contains("\"unsafe\":true"));

        let human = run([
            OsString::from("audit"),
            OsString::from("--tcb"),
            snapshot.into_os_string(),
        ]);
        assert_eq!(human.exit_code, 0, "{}", human.stderr);
        assert!(human.stdout.contains("trust surface inventory: complete"));
        let listed = |axiom: &str| human.stdout.lines().any(|line| line.trim() == axiom);
        assert!(listed("axiom answerAx"));
        assert!(!listed("axiom Nat"));
        assert!(!listed("axiom Nat.add"));
        assert!(human.stdout.contains("scope: decoded declarations only"));

        let missing_flag = run([
            OsString::from("audit"),
            root.join("x.olean").into_os_string(),
        ]);
        assert_eq!(missing_flag.exit_code, 2);
        assert!(missing_flag.stderr.contains("audit requires --tcb"));
    }

    #[test]
    fn trust_queries_require_the_complete_module_artifact_chain() {
        let root = unique_scratch_root("trust-module-parts");
        let path = root.join("Exported.olean");
        let bytes = fln::encode_olean_module(
            fln::OleanModuleWriteInput {
                is_module: true,
                imports: &[],
                constants: &[],
                extra_const_names: &[],
            },
            fln::OleanWriteHeader {
                version: fln::OLEAN_ACCEPTED_VERSIONS[0],
                flags: 1,
                lean_version: fln::OLEAN_PIN_TAG.trim_start_matches('v'),
                githash: fln::OLEAN_PIN_COMMIT,
                base_addr: fln::OLEAN_REGION_ALIGN as u64,
            },
            fln::OleanWriteBudget::default(),
        )
        .unwrap()
        .bytes;
        std::fs::write(&path, &bytes).unwrap();
        for (server, private, expected) in [
            (false, false, ".olean.server and .olean.private"),
            (true, false, ".olean.private"),
            (false, true, ".olean.server"),
        ] {
            let file = root.join(format!("Parts{server}{private}.olean"));
            std::fs::write(&file, &bytes).unwrap();
            if server {
                std::fs::write(file.with_extension("olean.server"), &bytes).unwrap();
            }
            if private {
                std::fs::write(file.with_extension("olean.private"), &bytes).unwrap();
            }
            for output in [
                audit_tcb(&file, 1_000_000, None, true),
                why_trusts("Absent", &file, &[], 1_000_000, 10, None, true),
            ] {
                assert_eq!(output.exit_code, 1);
                assert!(
                    output.stderr.contains(r#""class":"decode""#),
                    "{}",
                    output.stderr
                );
                assert!(output.stderr.contains(expected), "{}", output.stderr);
                assert!(output.stdout.is_empty());
            }
        }
        let directory = root.join("closed");
        std::fs::create_dir(&directory).unwrap();
        std::fs::write(directory.join("Exported.olean"), &bytes).unwrap();
        let output = why_trusts("Absent", &directory, &[], 1_000_000, 10, None, true);
        assert_eq!(output.exit_code, 1);
        assert!(
            output.stderr.contains(r#""class":"decode""#),
            "{}",
            output.stderr
        );
        assert!(output.stderr.contains(".olean.server and .olean.private"));
    }

    #[test]
    fn why_trusts_traces_a_target_to_its_axioms() {
        let root = unique_scratch_root("why-trusts");
        let snapshot = checked_snapshot_fixture(&root);
        let robot = run([
            OsString::from("why-trusts"),
            OsString::from("--json"),
            OsString::from("answer_eq"),
            snapshot.clone().into_os_string(),
        ]);
        assert_eq!(robot.exit_code, 0, "{}", robot.stderr);
        assert!(robot.stdout.contains("\"schema\":\"fln.why-trusts/1\""));
        assert!(robot.stdout.contains("\"target\":\"answer_eq\""));
        assert!(robot.stdout.contains("\"kind\":\"theorem\""));
        assert!(
            robot.stdout.contains("\"axioms\":[\"answerAx\"]"),
            "the trust closure must reach the source axiom and invent no Nat axiom: {}",
            robot.stdout
        );
        assert!(robot.stdout.contains("\"truncated\":false"));

        // Addition is checked, so a definition built from it trusts nothing.
        let free = run([
            OsString::from("why-trusts"),
            OsString::from("--json"),
            OsString::from("answer"),
            snapshot.clone().into_os_string(),
        ]);
        assert_eq!(free.exit_code, 0, "{}", free.stderr);
        assert!(free.stdout.contains("\"kind\":\"definition\""));
        assert!(free.stdout.contains("\"axioms\":[]"), "{}", free.stdout);

        let human = run([
            OsString::from("why-trusts"),
            OsString::from("answer_eq"),
            snapshot.into_os_string(),
        ]);
        assert_eq!(human.exit_code, 0, "{}", human.stderr);
        assert!(human.stdout.contains("why-trusts: answer_eq"));
        assert!(human.stdout.contains("axioms: answerAx\n"));
        assert!(human.stdout.contains(
            "recursor rules, instance selections, and rewrite provenance are not traversed"
        ));

        let absent = run([
            OsString::from("why-trusts"),
            OsString::from("NoSuch.Constant"),
            root.join("answer_snapshot.olean").into_os_string(),
        ]);
        assert_eq!(absent.exit_code, 1);
        assert!(absent.stderr.contains("is not present in the supplied set"));
    }

    #[test]
    fn why_trusts_directory_loads_only_target_import_closure_and_ignores_oversized_bystander() {
        let lean_version = fln::OLEAN_PIN_TAG
            .strip_prefix('v')
            .expect("the pin tag starts with v");
        let encode_module = |imports: &[fln::OleanModuleImport],
                             constants: &[fln::ConstantInfo]| {
            fln::encode_olean_module(
                fln::OleanModuleWriteInput {
                    is_module: false,
                    imports,
                    constants,
                    extra_const_names: &[],
                },
                fln::OleanWriteHeader {
                    version: fln::OLEAN_ACCEPTED_VERSIONS[0],
                    flags: 1,
                    lean_version,
                    githash: fln::OLEAN_PIN_COMMIT,
                    base_addr: (fln::OLEAN_REGION_ALIGN as u64) * 2,
                },
                fln::OleanWriteBudget::default(),
            )
            .expect("synthetic module encodes")
            .bytes
        };

        let base_prop = fln::Name::from_components(["Base", "P"]);
        let base_ax = fln::Name::from_components(["Base", "ax"]);
        let mid_thm = fln::Name::from_components(["Mid", "thm"]);
        let base_bytes = encode_module(
            &[],
            &[
                fln::ConstantInfo::Axiom(fln::AxiomVal {
                    base: fln::ConstantVal {
                        name: base_prop.clone(),
                        level_params: Vec::new(),
                        type_: fln::Expr::sort(fln::Level::zero()),
                    },
                    is_unsafe: false,
                }),
                fln::ConstantInfo::Axiom(fln::AxiomVal {
                    base: fln::ConstantVal {
                        name: base_ax.clone(),
                        level_params: Vec::new(),
                        type_: fln::Expr::const_(base_prop.clone(), Vec::new()),
                    },
                    is_unsafe: false,
                }),
            ],
        );
        let witness = fln::Name::from_components(["Mid", "Witness"]);
        let constructor = fln::Name::from_components(["Mid", "Witness", "mk"]);
        let mid_bytes = encode_module(
            &[fln::OleanModuleImport {
                module: fln::Name::from_components(["Base"]),
                import_all: false,
                is_exported: false,
                is_meta: false,
            }],
            &[
                fln::ConstantInfo::Thm(fln::TheoremVal {
                    base: fln::ConstantVal {
                        name: mid_thm,
                        level_params: Vec::new(),
                        type_: fln::Expr::const_(base_prop.clone(), Vec::new()),
                    },
                    value: fln::Expr::const_(base_ax, Vec::new()),
                    all: Vec::new(),
                }),
                fln::ConstantInfo::Induct(fln::InductiveVal {
                    base: fln::ConstantVal {
                        name: witness.clone(),
                        level_params: vec![],
                        type_: fln::Expr::sort(fln::Level::zero()),
                    },
                    num_params: 0,
                    num_indices: 0,
                    all: vec![witness.clone()],
                    ctors: vec![constructor.clone()],
                    num_nested: 0,
                    is_rec: false,
                    is_unsafe: false,
                    is_reflexive: false,
                }),
                fln::ConstantInfo::Ctor(fln::ConstructorVal {
                    base: fln::ConstantVal {
                        name: constructor,
                        level_params: vec![],
                        type_: fln::Expr::forall_e(
                            fln::Name::anonymous(),
                            fln::Expr::const_(base_prop.clone(), vec![]),
                            fln::Expr::const_(witness.clone(), vec![]),
                            fln::BinderInfo::Default,
                        ),
                    },
                    induct: witness,
                    cidx: 0,
                    num_params: 0,
                    num_fields: 1,
                    is_unsafe: false,
                }),
                fln::ConstantInfo::Axiom(fln::AxiomVal {
                    base: fln::ConstantVal {
                        name: fln::Name::from_components(["Mid", "incomplete"]),
                        level_params: vec![],
                        type_: fln::Expr::const_(
                            fln::Name::from_components(["MissingType"]),
                            vec![],
                        ),
                    },
                    is_unsafe: false,
                }),
            ],
        );
        let broken_bytes = encode_module(
            &[fln::OleanModuleImport {
                module: fln::Name::from_components(["MissingDep"]),
                import_all: false,
                is_exported: false,
                is_meta: false,
            }],
            &[fln::ConstantInfo::Axiom(fln::AxiomVal {
                base: fln::ConstantVal {
                    name: fln::Name::from_components(["Broken", "sym"]),
                    level_params: Vec::new(),
                    type_: fln::Expr::sort(fln::Level::zero()),
                },
                is_unsafe: false,
            })],
        );

        let dir = unique_scratch_root("why-trusts-lazy-dir");
        std::fs::write(dir.join("Base.olean"), &base_bytes).expect("write Base.olean");
        std::fs::write(dir.join("Mid.olean"), &mid_bytes).expect("write Mid.olean");
        std::fs::write(dir.join("Broken.olean"), &broken_bytes).expect("write Broken.olean");
        // Oversized and invalid bystander: would fail both byte-limit and decode if touched.
        let bystander_bytes = vec![0xFF_u8; base_bytes.len() + mid_bytes.len() + 32_768];
        std::fs::write(dir.join("Bystander.olean"), &bystander_bytes)
            .expect("write Bystander.olean");

        let tight_limit = base_bytes.len() + mid_bytes.len();
        let robot = run([
            OsString::from("why-trusts"),
            OsString::from("--json"),
            OsString::from("--max-bytes"),
            OsString::from(tight_limit.to_string()),
            OsString::from("Mid.thm"),
            dir.clone().into_os_string(),
        ]);
        assert_eq!(robot.exit_code, 0, "stderr: {}", robot.stderr);
        assert!(
            robot.stdout.contains("\"module\":\"Mid\""),
            "{}",
            robot.stdout
        );
        assert!(
            robot.stdout.contains("\"axioms\":[\"Base.P\",\"Base.ax\"]"),
            "{}",
            robot.stdout
        );
        assert!(
            robot.stdout.contains("\"truncated\":false"),
            "{}",
            robot.stdout
        );

        // The constructor is the only route to Base.P from the inductive;
        // the axiom's own type is the only route from Base.ax.
        for (target, expected) in [
            ("Mid.Witness", r#""axioms":["Base.P"]"#),
            ("Base.ax", r#""axioms":["Base.P","Base.ax"]"#),
        ] {
            let output = why_trusts(target, &dir, &[], tight_limit, 16, None, true);
            assert_eq!(output.exit_code, 0, "{}", output.stderr);
            assert!(output.stdout.contains(expected), "{}", output.stdout);
        }
        let incomplete = why_trusts("Mid.incomplete", &dir, &[], tight_limit, 16, None, true);
        assert_eq!(incomplete.exit_code, 3, "{}", incomplete.stdout);
        assert!(
            incomplete
                .stdout
                .contains(r#""unresolvedSample":["MissingType"]"#)
        );
        assert!(incomplete.stderr.contains("inconclusive"));

        let package = unique_scratch_root("why-trusts-package");
        let toolchain = unique_scratch_root("why-trusts-library");
        std::fs::write(package.join("Mid.olean"), &mid_bytes).unwrap();
        std::fs::write(toolchain.join("Base.olean"), &base_bytes).unwrap();
        let query = |first: &Path, second: &Path, limit: usize| {
            run([
                OsString::from("why-trusts"),
                OsString::from("--json"),
                OsString::from("--max-bytes"),
                OsString::from(limit.to_string()),
                OsString::from("Mid.Witness"),
                first.as_os_str().to_owned(),
                second.as_os_str().to_owned(),
            ])
        };
        for (first, second) in [(&package, &toolchain), (&toolchain, &package)] {
            let output = query(first, second, tight_limit);
            assert_eq!(output.exit_code, 0, "{}", output.stderr);
            assert!(
                output.stdout.contains(r#""axioms":["Base.P"]"#),
                "{}",
                output.stdout
            );
        }
        // A file anchors the closure even when a dependency root contains a
        // different module which also defines the target. Only reachable
        // module parts consume the shared byte budget.
        let artifact = package.join("Mid.olean");
        std::fs::write(toolchain.join("Unrelated.olean"), &mid_bytes).unwrap();
        let explicit = query(&artifact, &toolchain, tight_limit);
        assert_eq!(explicit.exit_code, 0, "{}", explicit.stderr);
        assert_eq!(
            explicit.stdout,
            query(&package, &toolchain, tight_limit).stdout
        );
        assert_eq!(query(&artifact, &toolchain, tight_limit - 1).exit_code, 3);
        let indexed = why_trusts(
            "Base.P",
            &artifact,
            &[package.clone(), toolchain.clone()],
            tight_limit,
            16,
            None,
            true,
        );
        assert_eq!(indexed.exit_code, 0, "{}", indexed.stderr);
        assert!(indexed.stdout.contains(r#""module":"Base""#));
        let isolated = unique_scratch_root("why-trusts-isolated").join("Isolated.olean");
        std::fs::write(&isolated, empty_olean_fixture(&[])).unwrap();
        let absent = query(&isolated, &toolchain, tight_limit);
        assert_eq!(absent.exit_code, 1);
        assert!(absent.stderr.contains("is not present in the supplied set"));
        let conflicting = unique_scratch_root("why-trusts-conflicting-module");
        std::fs::write(conflicting.join("Mid.olean"), &mid_bytes).unwrap();
        let collision = query(&artifact, &conflicting, tight_limit);
        assert_eq!(collision.exit_code, 1);
        assert!(
            collision
                .stderr
                .contains("module Mid appears more than once")
        );
        #[cfg(unix)]
        {
            let link = isolated.with_file_name("Linked.olean");
            std::os::unix::fs::symlink(&artifact, &link).unwrap();
            let linked = query(&link, &toolchain, tight_limit);
            assert_eq!(linked.exit_code, 1);
            assert!(linked.stderr.contains("refusing symlink"));
            std::os::unix::fs::symlink(&artifact, isolated.with_extension("olean.server")).unwrap();
            let linked = query(&isolated, &toolchain, tight_limit);
            assert_eq!(linked.exit_code, 1);
            assert!(linked.stderr.contains("refusing symlink"));
        }
        let parent = unique_scratch_root("why-trusts-overlapping-roots");
        let nested = parent.join("Nested");
        std::fs::create_dir(&nested).unwrap();
        let file = nested.join("Mid.olean");
        std::fs::write(&file, &mid_bytes).unwrap();
        for roots in [
            [parent.clone(), nested.clone()],
            [nested.clone(), parent.clone()],
        ] {
            let ambiguous = why_trusts("Mid.Witness", &file, &roots, tight_limit, 16, None, true);
            assert_eq!(ambiguous.exit_code, 1);
            assert!(ambiguous.stderr.contains("conflicting module names"));
        }
        let short = query(&package, &toolchain, tight_limit - 1);
        assert_eq!(short.exit_code, 3, "{}", short.stderr);
        let duplicate = query(&package, &package, tight_limit);
        assert_eq!(duplicate.exit_code, 1, "{}", duplicate.stdout);
        assert!(
            duplicate
                .stderr
                .contains("module Mid appears more than once")
        );

        // Reject an owner-module definition that masks an imported axiom
        // with the same structural name. Previously first-wins indexing
        // reported Shadow.target's closure as complete and axiom-free.
        let shadow = unique_scratch_root("why-trusts-duplicate-constant");
        let definition = |name: fln::Name, value: fln::Expr| {
            fln::ConstantInfo::Defn(fln::DefinitionVal {
                all: vec![name.clone()],
                base: fln::ConstantVal {
                    name,
                    level_params: vec![],
                    type_: fln::Expr::sort(fln::Level::zero()),
                },
                value,
                hints: fln::ReducibilityHints::Regular(1),
                safety: fln::DefinitionSafety::Safe,
            })
        };
        let shadow_bytes = encode_module(
            &[fln::OleanModuleImport {
                module: fln::Name::from_components(["Base"]),
                import_all: false,
                is_exported: false,
                is_meta: false,
            }],
            &[
                definition(
                    base_prop.clone(),
                    fln::Expr::forall_e(
                        fln::Name::from_components(["A"]),
                        fln::Expr::sort(fln::Level::zero()),
                        fln::Expr::bvar(0).unwrap(),
                        fln::BinderInfo::Default,
                    ),
                ),
                definition(
                    fln::Name::from_components(["Shadow", "target"]),
                    fln::Expr::const_(base_prop, vec![]),
                ),
            ],
        );
        std::fs::write(shadow.join("Shadow.olean"), &shadow_bytes).unwrap();
        for (first, second) in [(&shadow, &toolchain), (&toolchain, &shadow)] {
            for json in [false, true] {
                let output = why_trusts(
                    "Shadow.target",
                    first,
                    std::slice::from_ref(second),
                    shadow_bytes.len() + base_bytes.len(),
                    16,
                    None,
                    json,
                );
                assert_eq!(output.exit_code, 1, "{}", output.stdout);
                assert!(output.stdout.is_empty());
                assert!(
                    output
                        .stderr
                        .contains("constant Base.P is declared more than once")
                );
                assert!(output.stderr.contains("modules Shadow and Base"));
                if json {
                    assert!(output.stderr.contains(r#""class":"input""#));
                }
            }
        }

        // A missing transitive import inside the target's closure is still refused.
        let missing = run([
            OsString::from("why-trusts"),
            OsString::from("--json"),
            OsString::from("--max-bytes"),
            OsString::from((broken_bytes.len() + 1024).to_string()),
            OsString::from("Broken.sym"),
            dir.into_os_string(),
        ]);
        assert_eq!(missing.exit_code, 1, "stdout: {}", missing.stdout);
        assert!(
            missing
                .stderr
                .contains("imports outside the supplied set: MissingDep"),
            "stderr: {}",
            missing.stderr
        );
    }

    #[test]
    fn cumulative_directory_byte_limit_reports_configured_limit_not_remainder() {
        let dir = unique_scratch_root("cumulative-limit");
        let a_bytes = empty_olean_fixture(&[]);
        let b_bytes = empty_olean_fixture(&[]);
        assert!(a_bytes.len() > 64 && b_bytes.len() > 64);
        std::fs::write(dir.join("A.olean"), &a_bytes).expect("write A.olean");
        std::fs::write(dir.join("B.olean"), &b_bytes).expect("write B.olean");

        // Strictly larger than A.olean alone, strictly smaller than A + B.
        let limit = a_bytes.len() + 16;
        let expected_fragment = format!("exceeded the {limit}-byte input limit");

        let compare = |limit: usize| {
            run([
                OsString::from("olean"),
                OsString::from("diff"),
                OsString::from("--json"),
                OsString::from("--max-bytes"),
                OsString::from(limit.to_string()),
                dir.join("A.olean").into_os_string(),
                dir.join("B.olean").into_os_string(),
            ])
        };
        let total = a_bytes.len() + b_bytes.len();
        let diff = compare(total - 1);
        assert_eq!(diff.exit_code, 3, "{}", diff.stderr);
        assert!(diff.stdout.is_empty());
        let expected = format!(
            "right .olean artifact exceeded the {}-byte input limit after reading {total} bytes",
            total - 1
        );
        assert!(diff.stderr.contains(&expected), "{}", diff.stderr);
        let exact = compare(total);
        assert_eq!(exact.exit_code, 0, "{}", exact.stderr);
        assert!(exact.stdout.contains("\"byteIdentity\":true"));

        let audit = run([
            OsString::from("audit"),
            OsString::from("--tcb"),
            OsString::from("--json"),
            OsString::from("--max-bytes"),
            OsString::from(limit.to_string()),
            dir.clone().into_os_string(),
        ]);
        assert_eq!(audit.exit_code, 3, "stderr: {}", audit.stderr);
        assert!(
            audit.stderr.contains("\"class\":\"resource\""),
            "{}",
            audit.stderr
        );
        assert!(
            audit.stderr.contains(&expected_fragment),
            "must report configured limit {limit}, not leftover remainder: {}",
            audit.stderr
        );

        // Scanning for a nonexistent symbol under an insufficient byte limit
        // must stop with resource/inconclusive (exit 3), never ConstantNotFound.
        let scan = run([
            OsString::from("why-trusts"),
            OsString::from("--json"),
            OsString::from("--max-bytes"),
            OsString::from(limit.to_string()),
            OsString::from("NoSuch.Constant"),
            dir.into_os_string(),
        ]);
        assert_eq!(scan.exit_code, 3, "stderr: {}", scan.stderr);
        assert!(
            scan.stderr.contains("\"class\":\"resource\""),
            "{}",
            scan.stderr
        );
        assert!(
            scan.stderr.contains(&expected_fragment),
            "must report configured limit {limit}, not leftover remainder: {}",
            scan.stderr
        );
    }

    #[test]
    fn why_trusts_probe_loop_enforces_module_limit_before_unbounded_scan() {
        let dir = unique_scratch_root("why-trusts-module-limit");
        let empty = empty_olean_fixture(&[]);
        std::fs::write(dir.join("A.olean"), &empty).expect("write A.olean");
        std::fs::write(dir.join("B.olean"), &empty).expect("write B.olean");

        let Err(err) = super::decode_why_trusts_directory_with_limit(
            "NoSuch.Constant",
            &dir,
            empty.len() * 16,
            1,
        ) else {
            panic!("probing past module_limit must fail with TooLarge");
        };
        assert_eq!(err.class(), "resource");
        assert_eq!(err.exit_code(), 3);
        assert!(
            err.to_string().contains(".olean module count"),
            "unexpected error: {err}"
        );
    }

    #[test]
    fn trust_surface_refuses_incomplete_module_system_and_stray_companion_parts() {
        let incomplete = pinned_c3().join(BINDER_HINT);
        let why_missing = run([
            OsString::from("why-trusts"),
            OsString::from("--json"),
            OsString::from("Init.BinderNameHint.binderNameHint"),
            incomplete.clone().into_os_string(),
        ]);
        assert_eq!(why_missing.exit_code, 1, "stderr: {}", why_missing.stderr);
        assert!(
            why_missing.stderr.contains("\"class\":\"decode\"")
                && why_missing.stderr.contains(".olean.server")
                && why_missing.stderr.contains(".olean.private"),
            "why-trusts must fail closed on missing module-system companions: {}",
            why_missing.stderr
        );

        let audit_missing = run([
            OsString::from("audit"),
            OsString::from("--tcb"),
            OsString::from("--json"),
            incomplete.into_os_string(),
        ]);
        assert_eq!(
            audit_missing.exit_code, 1,
            "stderr: {}",
            audit_missing.stderr
        );
        assert!(
            audit_missing.stderr.contains("\"class\":\"decode\"")
                && audit_missing.stderr.contains(".olean.server")
                && audit_missing.stderr.contains(".olean.private"),
            "audit --tcb must fail closed on missing module-system companions: {}",
            audit_missing.stderr
        );

        let dir = unique_scratch_root("why-trusts-stray-companion");
        let empty = empty_olean_fixture(&[]);
        std::fs::write(dir.join("Legacy.olean"), &empty).expect("write Legacy.olean");
        std::fs::write(dir.join("Legacy.olean.server"), &empty).expect("write stray server part");
        let stray = run([
            OsString::from("audit"),
            OsString::from("--tcb"),
            OsString::from("--json"),
            dir.join("Legacy.olean").into_os_string(),
        ]);
        assert_eq!(stray.exit_code, 1, "stderr: {}", stray.stderr);
        assert!(
            stray.stderr.contains("\"class\":\"decode\""),
            "non-module artifact with stray single companion must fail closed: {}",
            stray.stderr
        );
    }

    #[test]
    fn receipt_artifact_roots_distinguish_companion_roles_and_absence() {
        let mut module = NamedOleanBytes {
            name: fln::Name::from_components(["Fixture"]),
            bytes: vec![1],
            server_bytes: Some(vec![2]),
            private_bytes: None,
        };
        let server = super::receipt_artifact_root(&module);
        module.private_bytes = module.server_bytes.take();
        assert_ne!(server, super::receipt_artifact_root(&module));
        module.private_bytes = None;
        let absent = super::receipt_artifact_root(&module);
        module.private_bytes = Some(Vec::new());
        assert_ne!(absent, super::receipt_artifact_root(&module));
    }

    #[test]
    fn check_olean_receipts_chain_and_refuse_overwrite() {
        let base_name = fln::Name::from_components(["Fixture", "RcptBase"]);
        let child_name = fln::Name::from_components(["Fixture", "RcptChild"]);
        let base = empty_olean_fixture(&[]);
        let child = empty_olean_fixture(&[fln::OleanModuleImport {
            module: base_name.clone(),
            import_all: false,
            is_exported: false,
            is_meta: false,
        }]);
        let total = base.len() + child.len();
        let root = unique_scratch_root("receipts");
        let receipts = root.join("run.receipts.jsonl");
        let output = check_olean_module_bytes(
            vec![
                NamedOleanBytes {
                    name: child_name,
                    bytes: child,
                    server_bytes: None,
                    private_bytes: None,
                },
                NamedOleanBytes {
                    name: base_name,
                    bytes: base,
                    server_bytes: None,
                    private_bytes: None,
                },
            ],
            super::check_olean_limits(total, None, fln::VerificationPolicy::Release),
            fln::OleanFrontierJobs::SERIAL,
            false,
            Some(super::ReceiptRequest::Write(receipts.clone())),
        );
        assert_eq!(output.exit_code, 0, "{}", output.stderr);
        assert!(
            output
                .stdout
                .contains("receipts: policy=release (attestable=yes), 2 module rows")
        );
        assert!(receipts.is_file(), "the receipt set must be published");

        let text = std::fs::read_to_string(&receipts).expect("read the receipt set");
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(lines.len(), 3, "two module rows plus one summary row");
        assert!(lines[0].contains(
            "\"prev\":\"0000000000000000000000000000000000000000000000000000000000000000\""
        ));
        let row_hash = |line: &str| {
            line.split("\"rowHash\":\"")
                .nth(1)
                .and_then(|rest| rest.split('"').next())
                .expect("module rows carry rowHash")
                .to_owned()
        };
        assert_eq!(
            lines[1]
                .split("\"prev\":\"")
                .nth(1)
                .and_then(|rest| rest.split('"').next()),
            Some(row_hash(lines[0]).as_str()),
            "row two must chain to row one"
        );
        assert!(lines[2].contains("\"kind\":\"summary\""));
        assert!(lines[2].contains("\"executableDigest\":\""));
        assert!(lines[2].contains(&format!("\"maxTotalBytes\":{total},")));
        let budget = fln::Budget::for_stack_bytes(super::OLEAN_CHECK_KERNEL_STACK_BYTES);
        assert!(lines[2].contains(&format!("\"kernelSteps\":{},", budget.steps)));
        assert!(lines[2].contains(&format!("\"kernelDepth\":{},", budget.depth)));
        assert!(lines[2].contains(&format!("\"prev\":\"{}\"", row_hash(lines[1]))));
        assert!(lines.iter().all(|line| line.contains(RECEIPT_SET_SCHEMA)));

        let again = check_olean_module_bytes(
            vec![
                NamedOleanBytes {
                    name: fln::Name::from_components(["Fixture", "RcptChild"]),
                    bytes: empty_olean_fixture(&[fln::OleanModuleImport {
                        module: fln::Name::from_components(["Fixture", "RcptBase"]),
                        import_all: false,
                        is_exported: false,
                        is_meta: false,
                    }]),
                    server_bytes: None,
                    private_bytes: None,
                },
                NamedOleanBytes {
                    name: fln::Name::from_components(["Fixture", "RcptBase"]),
                    bytes: empty_olean_fixture(&[]),
                    server_bytes: None,
                    private_bytes: None,
                },
            ],
            super::check_olean_limits(total, None, fln::VerificationPolicy::Release),
            fln::OleanFrontierJobs::SERIAL,
            true,
            Some(super::ReceiptRequest::Write(receipts)),
        );
        assert_eq!(again.exit_code, 1);
        assert!(
            again
                .stderr
                .contains("refusing to overwrite existing receipt set")
        );
    }

    /// fln-s97y, as the CLI renders it: the real frontier over a real pinned module
    /// (the checked-in C3 fixture) with a planted decode budget gives an `inconclusive`
    /// row naming the allowance and the overrun, a non-answer exit of 3, and no
    /// `failed` count.
    #[test]
    fn a_decode_budget_stop_renders_as_inconclusive_with_its_allowance() {
        let bytes = pinned_olean(SIZE_LEMMAS);
        let name = fln::Name::from_components(["Init", "SizeOfLemmas"]);
        let inputs = [fln::OleanModuleInput {
            name: &name,
            artifact: &bytes,
            server_artifact: None,
            private_artifact: None,
        }];
        let mut limits = fln::OleanCheckLimits::new(
            bytes.len(),
            fln::Budget::for_stack_bytes(super::OLEAN_CHECK_KERNEL_STACK_BYTES),
        );
        limits.decode.declarations = fln::OleanWalkBudget { max_objects: 5 };
        let frontier = fln::Engine::from_environment(fln::Environment::new())
            .check_olean_frontier(&inputs, &fln::KVMap::new(), limits)
            .expect("a one-module set is a frontier");

        let row = super::frontier_row_fields(&frontier.rows[0]);
        assert_eq!(row.verdict, "inconclusive", "{}", row.detail.text());
        assert!(
            row.detail.text().contains("allowed: 5") && row.detail.text().contains("observed: 6"),
            "the row must name the allowance and the overrun: {}",
            row.detail.text()
        );

        let rendered = super::render_check_olean_frontier(&frontier, true, None);
        assert_eq!(rendered.exit_code, 3, "{}", rendered.stdout);
        assert!(
            rendered.stdout.contains("\"failed\":0,\"inconclusive\":1,"),
            "{}",
            rendered.stdout
        );
    }

    #[test]
    fn receipt_coverage_refuses_unexplained_or_unselected_declarations() {
        let name = fln::Name::from_components(["Fixture"]);
        let bytes = checkable_olean_fixture();
        let policy = fln::VerificationPolicy::Release;
        let limits = super::check_olean_limits(bytes.len(), None, policy);
        let input = fln::OleanModuleInput {
            name: &name,
            artifact: &bytes,
            server_artifact: None,
            private_artifact: None,
        };
        let mut checked = fln::Engine::from_environment(fln::Environment::new())
            .check_olean_modules(&[input], &fln::KVMap::new(), limits)
            .unwrap()
            .into_complete()
            .unwrap();
        let file = unique_scratch_root("coverage").join("run.jsonl");
        super::finish_receipt_set(
            &super::ReceiptRequest::Write(file.clone()),
            &[NamedOleanBytes {
                name,
                bytes,
                server_bytes: None,
                private_bytes: None,
            }],
            &checked,
            limits,
        )
        .unwrap();
        let canonical = std::fs::read_to_string(&file).unwrap();
        // Hold the original receipt fixed so these changes specifically test
        // decision accounting after the byte comparison succeeds.
        let verify = |set: &fln::CheckedOleanSet| {
            super::receipt_coverage::verify(&file, &canonical, set, policy)
        };
        assert_eq!(verify(&checked).unwrap().fresh, 3);
        let original = checked.modules[0].declarations.clone();
        for (mutation, expected) in [
            ("missing", "missing decision"),
            ("duplicate", "unexpected or repeated decision"),
            ("unexplained", "missing prior admission"),
            ("skipped", "differs from release policy"),
            ("unreviewed", "no checker agreement"),
        ] {
            let rows = &mut checked.modules[0].declarations;
            match mutation {
                "missing" => {
                    rows.pop();
                }
                "duplicate" => rows[1] = rows[0].clone(),
                "unexplained" => rows[0].policy_decision = None,
                "skipped" => rows[0].policy_decision.as_mut().unwrap().selected = false,
                "unreviewed" => rows[0].checker = None,
                _ => unreachable!(),
            }
            let Err(super::ReceiptWriteError::Coverage { detail }) = verify(&checked) else {
                panic!("expected the coverage check to refuse {mutation}");
            };
            assert!(detail.contains(expected), "{mutation}: {detail}");
            checked.modules[0].declarations.clone_from(&original);
        }
        assert_eq!(verify(&checked).unwrap().fresh, 3);
    }

    #[test]
    fn write_receipt_set_refuses_assumption_bearing_environment() {
        let base_name = fln::Name::from_components(["Fixture", "AssumedRcpt"]);
        let base = empty_olean_fixture(&[]);
        let inputs = [fln::OleanModuleInput {
            name: &base_name,
            artifact: &base,
            server_artifact: None,
            private_artifact: None,
        }];
        let limits = fln::OleanCheckLimits::new(
            base.len(),
            fln::Budget::for_stack_bytes(super::OLEAN_CHECK_KERNEL_STACK_BYTES),
        );
        let fln::Outcome::Complete(mut checked) =
            fln::Engine::from_environment(fln::Environment::new())
                .check_olean_modules(&inputs, &fln::KVMap::new(), limits)
                .expect("empty module checks cleanly")
        else {
            panic!("empty module must check to Outcome::Complete");
        };
        let provisional =
            fln::ProvisionalEnvironment::from_admitted(checked.engine.environment().clone());
        let assumed_constant = fln::ConstantInfo::Axiom(fln::AxiomVal {
            base: fln::ConstantVal {
                name: fln::Name::from_components(["Fixture", "AssumedRcpt", "ax"]),
                level_params: Vec::new(),
                type_: fln::Expr::sort(fln::Level::zero()),
            },
            is_unsafe: false,
        });
        let provisional = provisional
            .assume_constants(&[assumed_constant])
            .expect("assume constant");
        let env = provisional.as_check_environment().clone();
        assert!(env.has_assumptions());
        checked.engine = fln::Engine::from_environment(env);
        let root = unique_scratch_root("assumed_receipt_refusal");
        let receipts = root.join("assumed.receipts.jsonl");
        let err = match super::finish_receipt_set(
            &super::ReceiptRequest::Write(receipts.clone()),
            &[NamedOleanBytes {
                name: base_name,
                bytes: base,
                server_bytes: None,
                private_bytes: None,
            }],
            &checked,
            limits,
        ) {
            Err(err) => err,
            Ok(_) => panic!("writer must refuse assumption-bearing environments"),
        };
        match err {
            super::ReceiptWriteError::Input { detail } => {
                assert!(
                    detail.contains("assumption-bearing"),
                    "unexpected detail: {detail}"
                );
            }
            other => panic!("expected ReceiptWriteError::Input, got {other:?}"),
        }
        assert!(
            !receipts.exists(),
            "refused receipt writer must not create a receipt file"
        );
    }
}
