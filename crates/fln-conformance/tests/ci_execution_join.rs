//! **A terminal coverage row whose evidence CI never executed** — the hollow-green guard
//! (bead `fln-rgha`; AGENTS.md "Evidence & Census Pins" item 7).
//!
//! Item 7's law is that every level, digest, capture and delegation must name the thing
//! that produces it and must fail when that thing changes. The original census found
//! terminal `complete` rows citing conformance suites that CI ran **without the pinned
//! Reference toolchain installed**, so each pin-dependent rig inside them took an early
//! return and reported `ok`.
//!
//! This is a harder instance than `franken_lean-worktree-gitdir-refusal-hugg`, and the
//! reason is worth stating before the code. hugg shouted three wrong causes over one
//! correct line, so there was something to notice. Here the message is *right* —
//! `pin::RigRun::typed_skip` says outright that nothing was established — and its human
//! line goes to stderr, which cargo captures and discards for a **passing** test. There is
//! no misleading text and no failure to investigate. A green run looks identical whether
//! the rig ran or not.
//!
//! # What this guard is, and what it is not
//!
//! It is a **join** check and makes no claim that any row is false. The source half binds
//! the population of pin-reaching evidence to a shrink-only allowance. The runtime half
//! reads exact-unit records emitted by the compiled [`PinRig`] registry and refuses unless
//! every non-ignored rig in the pin-bearing workflow reached its assertion-bearing end.
//!
//! The static derivation measures **reach**, not decline: whether a cited surface's code
//! can consult the pinned Reference. The structured record measures decline versus
//! execution separately. Neither substitutes for the other: one prevents a new surface
//! from escaping the population, and the other proves what happened in one concrete run.
//!
//! # Why the scope is derived
//!
//! hugg is criticised in item 7's own table because its affected-surface list is
//! *hand-listed*, so a new lane that starts refusing goes unnamed and nothing notices.
//! Everything here is resolved from the artefacts themselves: workspace members from the
//! root manifest's `members` globs, CI jobs from the workflow files, the workspace suite
//! from `scripts/check.sh`, the e2e registry from `E2E_STEP_ORDERS`, the terminal state
//! from the tracker. A surface added tomorrow is in scope the day it lands.
//!
//! Two things *are* declared, both bounded and both checked in both directions so each can
//! only shrink: the population allowance, and a short exclusion list for files whose text
//! carries a pin coordinate for some reason other than reaching the pin. See
//! [`PIN_REACH_SCAN_EXCLUSIONS`] for why that is not the same defect as hugg's hand-list.
//!
//! Measured at `7b1af002`. The derivation found **three rows a careful hand-list missed** —
//! `fln-ffam`, `franken_lean-2jht`, `franken_lean-c24a` — each citing a pin-reaching
//! surface outside `fln-conformance`. `crates/fln-kernel/tests/reference_differential.rs`
//! is the sharpest: it carries its own `PIN_TAG` and its own locator, imports nothing from
//! [`fln_conformance::pin`], and *cannot* — `fln-kernel` sits below `fln-conformance` in
//! the §21 crate map, so any design premised on one sanctioned skip type that every rig
//! constructs is structurally impossible for it.
//!
//! # What could not be derived — the residue, where the next instance will hide
//!
//! Stated here rather than discovered again, because item 7's whole complaint is claims
//! whose limits live somewhere other than the claim.
//!
//! 1. ~~**The `E2E_STEP_ORDERS` key → shell script binding is nowhere declared.**~~ Still
//!    undeclared, now **derived** — see [`judge_lane_binding`]. The sentence this residue
//!    item used to carry was measured false at `ad2b9207`: it said keys match
//!    `scripts/e2e/<key>.sh` "by shared filename", which holds for eight of thirteen and
//!    for none of the interesting ones. `env_snapshots.sh` alone hosts **six** registered
//!    scenarios, five of them named nothing like it, so renaming that one file orphans five
//!    registrations at once. Of 21 lane scripts only **8** carry the `fln.e2e/2` schema, and
//!    one of those eight — `kernel_replay.sh` — was dispatched by **no workflow at all**,
//!    while sitting in `E2E_STEP_ORDERS` and `check.sh`'s shellcheck stage looking exactly
//!    as authoritative as the twelve that ran. The scheduled/on-demand pin-bearing workflow
//!    now executes the real lane and retains its committed child bundle; the empty
//!    [`UNDISPATCHED_GOVERNED_LANES`] declaration is the mechanical proof that no governed
//!    lane remains in that state.
//!
//!    What remains underived is **dispatch at runtime**: configured workflow and `check.sh`
//!    commands are not proof that a run occurred. The retained bundle is the per-run receipt,
//!    exactly as `uagk` records for its cron.
//! 2. **Cargo's real target set.** Text cannot yield it; `bkw6` already paid for the
//!    text-only version by counting `[[bench]]` sections while cargo auto-discovered the
//!    rest. Member globs and directory layout are resolved here; `[[test]]` sections,
//!    `required-features` and auto-discovery beyond `tests/*.rs` are not modelled.
//! 3. **`check.sh` sub-modes.** `--self-test` and `--tribunal-manifest-inventory` are read
//!    as reaching the workspace suite because they invoke the same script. Today the same
//!    job also runs the plain gate, so the answer is unchanged; a job that ran *only* a
//!    sub-mode would be over-credited.
//! 4. ~~**The five `#[ignore]`d tests.**~~ **This item's stated reason for being residue was
//!    retired by this guard's own repair, and nobody re-read it.** It said: "Artifact
//!    citations are file-granular, so the manifest cannot express which test a row rests on
//!    and this guard cannot check it." True when written, false from `f24b6670`, which added
//!    the `test:<pkg>::<target>::<path>` kind — the manifest can now name one function, and
//!    the first thing it can name is a function CI never runs. Measured green at `5f7e44ad`:
//!    a row citing an `#[ignore]`d function left `FILE_GRANULAR_EVIDENCE_ALLOWANCE` as a
//!    **repair** and lowered the ceiling with it. Ten terminal rows cite one of the four
//!    ignored-producer surfaces and all ten are declared in that allowance, so every one is
//!    queued for the migration that opens it; for `fln-7odd` and `93te` the ignored function
//!    is the only honest answer, because its `#[ignore]` reason names their bead. Now joined
//!    in [`judge_granularity`] — `granularity-ignored` for either citation shape,
//!    `granularity-hollow-surface` for a cited file whose every test is ignored, and
//!    `granularity-ignored-scan` when the producing scan collapses. Four mutants, each
//!    gutted independently at `5f7e44ad` and each killing exactly the one that names it.
//!
//!    **What is still residue.** A file-granular row citing a surface where *some* tests are
//!    ignored still cannot say which test it rests on — that is the 67-row debt, not this
//!    join. And `#[ignore]` is only one way a compiled test does not run.
//!
//!    **This item's own repair then rotted the same way the item did, which is the lesson
//!    twice over.** It closed saying "`#[cfg]` gating and an early `return` are not modelled"
//!    and bound that to a premise reading *properties of a run, not of the source layout*.
//!    False for the half that matters, and false in the direction that keeps a debt: a
//!    `#[cfg(feature = "…")]` on a `mod` declaration is resolved at **compile** time from the
//!    manifest's `[features]` table and the attribute, both of which are source. Measured at
//!    `c0f2ace5` — one such gate exists, `fln-conformance`'s `oracle-fallback-dev` over
//!    `poison`, and nothing in `scripts/check.sh`, `.github/workflows/ci.yml` or the 21 lane
//!    scripts passes `--features` or `--all-features`, so its one `#[test]` is never compiled.
//!    A row citing it resolved **clean**: not `#[ignore]`d, so `granularity-ignored` was
//!    silent, and present in `lib_tests`, so the existence check passed. Now joined by
//!    `granularity-cfg-gated`, with the gate population bound by `judge_cfg_gated`. What stays
//!    undecidable is an early `return` and a `#[cfg]` on a property of the **host** — `unix`,
//!    `target_arch` — which genuinely is a fact about a run. The lib half of this join no
//!    longer rests on a planted instance; it has a real one.
//!
//!    `--skip` is item 5. Measured at `974fcc5a`, all
//!    five instances are compensated — `fln-8zsq` went source-level *because* its producer is
//!    ignored, `93te` carries a mechanically-expiring PG-5 waiver, `uagk` a retention receipt,
//!    `4o3n` the private `Calibration` field — and `golden_vellum.rs`'s only prints for a
//!    human. **What was unguarded is the class, not the instances**
//!    (bead `franken_lean-ignored-producer-class-unguarded-t4u1`). Count the ATTRIBUTE, never
//!    the token: this paragraph said "fifteen" until `974fcc5a` because `rg -c '#\[ignore'`
//!    returns 22 *mentions*, `kernel_replay.rs` being full of guards that discuss it —
//!    the same mentions-vs-construct error `bkw6` paid for by counting `[[bench]]`
//!    sections, committed here inside the guard written about that defect.
//! 5. **`--skip` at `scripts/check.sh:1586-1590`.** Treated as workspace-wide because
//!    `--skip` filters test *names*, not targets — true today, and a libtest filter that
//!    matches nothing exits 0 (`uagk`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};

use fln_conformance::execution::{
    CiJob, ELAN_ROOTS, ELAN_TOOLCHAINS_SEGMENT, Field, GOVERNED_E2E_SCHEMA, PIN_COORDINATES,
    autodiscovery_overrides, check_sh_reaches_workspace, ci_jobs, code_only, e2e_scenario_keys,
    feature_gated_modules, features_off_by_default, file_module_declarations, ignored_tests,
    installs_reference_pin, invokes_check_sh, is_terminal, logical_lines, module_path_prefix,
    names_scenario_in_code, reach_covers, reaches_the_pinned_reference, record_field,
    scenario_assignments, shell_code_only, test_function_citation, test_functions, test_reach,
    unmodelled_feature_cfgs, workspace_member_patterns,
};
use fln_conformance::pin::{
    self, PinRig, RIG_EXECUTION_DIR_ENV, RigDisposition, RigExecutionRecord,
};

macro_rules! fixture_panic {
    ($($arg:tt)*) => {
        panic!(/* ubs:ignore — test-only diagnostic. */ $($arg)*)
    };
}

const RIG_EXECUTION_SUMMARY_ENV: &str = "FLN_RIG_EXECUTION_SUMMARY";
const RIG_EXECUTION_SUMMARY_SCHEMA: &str = "fln.rig-execution-summary/1";

// ---------------------------------------------------------------------------
// The two declarations
// ---------------------------------------------------------------------------

/// Terminal rows whose cited evidence CI runs **without** the pinned Reference, so the
/// repository cannot show that the pin-dependent half of that evidence ever executed.
///
/// **This is not a budget and not a judgement.** It is the count of rows whose evidence
/// cannot be *shown* to have run, not a count anyone has decided is acceptable. Declaring
/// a population converts unmeasured into accepted if nobody says otherwise
/// (`fln-bench-apparatus-empty-referent-bkw6`), and freezing one repeats `3s8w`'s complaint
/// about the 105 exempt rows. Every entry here is a debt.
///
/// It exists at all because a guard that reddened on day one for twelve pre-existing rows
/// is a gate people bypass with `--no-verify`, which AGENTS.md already records as a real
/// limit on the projection guard.
///
/// **The only legitimate edit is a deletion**, and the equality check below forces one the
/// moment a row leaves the population — see [`judge`].
const UNEXECUTED_EVIDENCE_ALLOWANCE: &[&str] = &[];

/// The high-water mark of [`UNEXECUTED_EVIDENCE_ALLOWANCE`], asserted by **equality**.
///
/// `<=` would leave headroom: a shrink to eleven would let the next hollow row be silenced
/// by growing back to twelve with no visible change to a literal. Equality makes the
/// ceiling a ratchet whose only legitimate edit is downward, and makes any upward edit a
/// deliberate, reviewable change to a constant that says what it is.
///
/// 4 -> 6 at `8a78e4fd` (the G0-3 door test): `door_loads_a_reference_built_plugin_end_to_end`
/// landed in `crates/fln-unsafe-abi/src/tests.rs` with a code-level `.elan/toolchains`
/// coordinate, making that surface pin-reaching the day it landed. The two rows that cite
/// the surface — fln-0bw5's four membrane tests and uagk's dropped-retain killer — rest on
/// tests that are NOT the pin-gated one: each cited test runs pinless in CI and passes,
/// while the door test alone takes the typed skip the project's pinless-CI design intends.
/// The guard is surface-granular and cannot see that; these declarations name it. The debt
/// shrinks the day either row migrates off the surface, or CI runs the surface with the
/// pin installed.
///
/// 6 -> 7 at fln-7li's close (2026-08-01): the row cites
/// `reference_parse_tree::actual_pratt_trees_match_every_frozen_reference_tree`, a
/// pin-FREE test on a surface that also carries one env-gated pin test
/// (`installed_reference_identity_matches_the_frozen_provenance_or_skips_typed`, which
/// builds the elan path in code). The cited evidence runs pinless and passes; the
/// surface-level classification cannot see that. Measured: the pin coordinate lives at
/// reference_parse_tree.rs:1391, inside the sibling test only.
///
/// 7 -> 8 at fln-lld's close (2026-08-01): the row's remaining fln-unsafe-abi
/// citations (layout mirrors, RC balance, the shadow kills, replay) are pin-FREE tests
/// on the same surface as the pin-gated door test (`crates/fln-unsafe-abi/src/tests.rs`,
/// code-level `.elan/toolchains` at the door test only). The direct door-test citation
/// was REMOVED from the row in the same change (that one was the pin-gated test itself,
/// correctly not declarable); these siblings run pinless and pass. Measured.
///
/// 8 -> 10 at franken_lean-shgs's repair landing (2026-08-23), and the root cause is
/// THIS GUARD'S OWN SURFACE GRANULARITY meeting a late-measured close. l8bj's work
/// added pin-gated tests under `crates/fln-olean`'s decl_decode surface and measured
/// its closure BOTH ways — with the pin (510 passed) and pinless via
/// HOME=/data/tmp/nohome (same 510, skips verified loud under --nocapture). That made
/// the surface pin-reaching retroactively, sweeping in sv7x's month-old citation of
/// `real_declarations_decode_to_shared_dags_not_expanded_trees` from the same target.
/// Both rows' cited tests run pinless and pass. Re-measured fresh at this edit, one
/// variable per cell: pinless 97 passed / 0.05s against with-pin 97 passed / 2.76s
/// over the whole decl_decode target. The debt shrinks when CI installs the pin or
/// the rows migrate off the surface.
///
/// 11 -> 10 at franken_lean-zht's closure: migrated to pin-independent k1_judgments + kernel_contract suites.
///
/// 10 -> 13 on 2026-10-05, when the scan stopped missing elan paths built in two pieces
/// (`execution::reaches_the_elan_layout_in_pieces`, bead franken_lean-z8j.1.22). That made two
/// fln-cli surfaces pin-reaching that always had been: `crates/fln-cli/src/lib.rs`
/// (`doctor_reference_toolchain`, the doctor's informational oracle check) and
/// `crates/fln-cli/tests/cli_personalities_and_verbs.rs` (the `#[ignore]`d
/// `check_olean_continue_resolves_imports_across_roots`). The second also became pin-reaching
/// under the contiguous rule the same day, when `ec3a213c` (merged by `f3037037`) added
/// `olean_verify_rebuild_chain_fixture_is_the_pinned_init_prelude` with a literal
/// `.elan/toolchains`. Three closed rows cite tests on those surfaces: rgsg (`lib::tests::source_run_sidecar_is_exact_and_published_before_its_
/// product`), z8j.1.3 (the doctor tests) and z8j.1.4 (verify-capsule, the reserved verbs,
/// doctor's argument refusal). None of the cited tests is the pin-gated one. Measured
/// 2026-10-05 on an rch worker with `ELAN_HOME` pointing nowhere: 9 of the 10 distinct cited
/// tests pass. The tenth, `doctor_reports_a_missing_reference_toolchain_without_failing`,
/// reports the Reference missing as intended and fails only its outside-a-checkout
/// assertion (`checkout_pins` found the synced `SUITE.lock`, because that worker's temp
/// directory sits inside the checkout), which is not a pin dependence. They are the same
/// surface-granularity debt as fln-7li and fln-lld, newly visible rather than newly
/// created; it shrinks when CI runs those surfaces with the pin or the rows migrate off
/// them.
///
/// 13 -> 21 on 2026-10-06 (coordinator, session projects-c9). Eighteen terminal rows had joined the
/// population; eight of them left it by repair. Seven left because contract-drift's
/// `pin-gated-differentials` job now runs their pin-gated targets with the pin and
/// FLN_REQUIRE_REFERENCE=1: fln-52qv, fln-vm35, fln-gkhu, fln-export-aliases-ub7i, fln-eq4k, fln-wh2j
/// and franken_lean-etj.1, measured passing locally at 70e6b559. One more, franken_lean-z8j.1.14,
/// left when its row stopped citing an `#[ignore]`d test. The same job runs all of fln-olean with
/// the pin, so the 8 -> 10 entry's decl_decode debt is repaired too: fln-sv7x and franken_lean-l8bj
/// leave, as that entry said they would once CI installed the pin (decl_decode 97/0 with the pin).
///
/// The ten declared here share ONE cause. `crates/fln/src/lib.rs` became pin-reaching at
/// `79b5e477`, and its only pin coordinate sits in the `#[ignore]`d decoder differential
/// `every_declaration_under_the_roots_reads_the_same_to_both_decoders`, which IGNORED_PRODUCER_ALLOWANCE
/// declares. Each of the ten cites that surface:
/// - fln-32rr, fln-5njk, fln-frontier-oom-abort-w9dx and fln-fur.1 through pin-free `fln::lib` unit
///   tests;
/// - the six council rows (…-9m8q, -b443, -kipb, -1yyb, -aiwk, -w4xk) by the file itself. Their
///   pinned_nat_council evidence already runs with the pin in the imported-tags step.
///
/// Measured on an rch worker, which has no pin: all seven cited `fln::lib` tests pass, and none
/// prints a SKIP. This is the fln-7li and fln-lld surface-granularity debt again: no cited test
/// needs the pin, and the pin-reaching test in that file is `#[ignore]`d, so CI never runs it. It
/// shrinks when that differential's locator leaves `lib.rs`, or when these rows migrate off the
/// surface.
/// 21 -> 0 on 2026-11-04: product-gate.yml now configures the whole workspace with the
/// Reference installed. None of its five named skips is one of these cited tests. The real
/// join measures zero after resolving the current library module aliases. This establishes
/// configured reach only; it does not establish that a GitHub Actions run succeeded. The
/// mutation campaign now plants an explicit pinless job, because no real unserved surface
/// remains to use as its control.
const UNEXECUTED_EVIDENCE_CEILING: usize = 0;

/// Files whose text carries a pin coordinate for a reason other than reaching the pin.
///
/// **Why this is not hugg's defect.** hugg hand-lists its *scope*, so a surface that starts
/// refusing tomorrow is never named and nothing notices. Here the scope is derived from the
/// workspace's own member globs, and a new pin-reaching file enters it automatically; what
/// is declared is a bounded *exclusion*, checked in both directions — an entry that stops
/// matching a coordinate is stale and fails, and an entry whose exclusion changes nothing
/// is vacuous and fails. The failure mode hugg has cannot occur here.
///
/// `execution.rs` declares the coordinates this scan searches for.
/// `contract_handoff.rs` is a generated-code leak scanner whose needle *is* the coordinate;
/// it belongs to another domain and is declared rather than edited.
const PIN_REACH_SCAN_EXCLUSIONS: &[(&str, &str)] = &[
    (
        "crates/fln-conformance/src/execution.rs",
        "declares the pin coordinates this scan searches for",
    ),
    (
        "tools/structure-guard/src/contract_handoff.rs",
        "a generated-code leak scanner whose needle is the coordinate itself",
    ),
];

const PIN_REACH_SCAN_EXCLUSION_CEILING: usize = 2;

/// Every `#[ignore]`d test in the workspace, each with the mechanism that compensates for
/// CI compiling it and never running it (bead `franken_lean-ignored-producer-class-unguarded-t4u1`).
///
/// **The instances are fine; the class is what is unguarded.** Measured at `974fcc5a`, all
/// five ignored tests are already compensated — but by five bespoke mechanisms, written by
/// four different people, each invisible from the ignore site. Nothing binds an ignored
/// producer to a compensating mechanism, so a sixth `#[ignore]` added tomorrow gets no
/// scrutiny at all. That is AGENTS.md's own sentence about item 7: instances found by
/// attentive reading are not a mechanism, they are luck with good people, and luck does not
/// survive a context restart.
///
/// This is the same defect as the population above, one granularity finer. A coverage row
/// cites a **file**; cargo runs a **function**. Ten terminal rows cite one of these four
/// surfaces and a file-granular one cannot say which test it rests on — so this guard does
/// not claim those rows are hollow, and measurement said they are not: the ignored fraction
/// was 2/14, 1/15, 1/10 and 1/9 at `974fcc5a`, and no surface has every test ignored.
///
/// **That last clause is the load-bearing one, and it was a measurement transcribed into a
/// doc comment with nothing rechecking it.** It is derived now — `granularity-hollow-surface`
/// in [`judge_granularity`] fails the day a cited surface's last running test is `#[ignore]`d.
/// The four fractions are deliberately *not* pinned: they move whenever a test is added, so
/// pinning them buys churn, and the property that matters is the clause, not the arithmetic.
///
/// **And the sentence above no longer bounds the exposure**, because a row is no longer
/// obliged to be file-granular. From `f24b6670` a row may cite one function, and all ten of
/// these rows are declared debts in [`FILE_GRANULAR_EVIDENCE_ALLOWANCE`] whose sanctioned
/// repair is exactly that migration. See residue item 4 in the module header.
const IGNORED_PRODUCER_ALLOWANCE: &[(&str, &str, &str)] = &[
    (
        "crates/fln-cli/tests/source_check_notations.rs",
        "upstream_notation_printing_regressions_match_the_pin",
        "a whole-Init differential explicitly dispatched with --ignored --exact and \
         FLN_REQUIRE_REFERENCE=1 by contract-drift's upstream notation regression step. \
         Ordinary cargo test does not execute these original upstream programs; the \
         nonignored tests in this target hold the bounded notation cases, not this \
         whole-Init comparison. The configured scheduled route is not a completed run",
    ),
    (
        "crates/fln-cli/tests/source_equality_decisions.rs",
        "installed_command_imports_headerless_init_and_repeated_tag_module_closure",
        "a whole-Init and repeated-tag import regression explicitly dispatched with \
         --ignored --exact and FLN_REQUIRE_REFERENCE=1 by contract-drift's installed Init \
         import step. The nonignored installed natural-equality test holds its four \
         native decisions against the pin, not this whole closure. Ordinary cargo test \
         does not execute this regression and configured dispatch is not a successful run",
    ),
    (
        "crates/fln/src/source_intrinsics/string_bootstrap/tests.rs",
        "extract_pinned_string_dependency_inventory",
        "an explicit data generator requiring FLN_REFERENCE_LIB and a caller-chosen \
         FLN_STRING_INVENTORY_OUTPUT. It must never refresh expected data in ordinary \
         tests. The nonignored actual_string_inventories_close_the_pin_and_share_only_successful_checks \
         rechecks the frozen inventories against the pin's real declarations; checked-text, \
         positioned and substring adapter tests execute and replay the native rows. \
         Generating an inventory itself proves neither execution nor parity",
    ),
    (
        "crates/fln-syntax/tests/pin_syntax_corpus.rs",
        "pin_syntax_corpus_against_the_pin",
        "an on-demand pin-gated lane (bead fln-pin-syntax-corpus-7b5b): the pinned frontend dumps \
         1,077 Init and Std files on first use (about 6 minutes; 6 s from its cache), checks every \
         dump against the checked-in manifest and asserts the lossless round trip over all 72,092 \
         commands; with FLN_PIN_SYNTAX_WRITE=1 it is the manifest's only writer. Per commit, \
         every_vendored_init_and_std_source_has_its_manifest_row holds the population, the \
         source digests and the producer, and fln-syntax's pin_syntax unit tests hold the round \
         trip and its refusals on planted dumps",
    ),
    (
        "crates/fln-parse/tests/pin_syntax_frontier.rs",
        "pin_syntax_frontier_a_measures_the_production_parser",
        "a measurement lane over the pin syntax corpus cache (bead fln-pin-syntax-corpus-7b5b \\
         item 4, the metric franken_lean-z8j.1.10 asks for): FrankenLean's production parser on \\
         all 72,092 commands against the pin's trees, typed SKIP without the cache. It fails \\
         only on a broken scan, so it gates nothing yet; per commit, \\
         the_comparison_names_shape_and_position_differences holds its classification",
    ),
    (
        "crates/fln-cli/tests/source_olean_imports.rs",
        "existential_notation_and_nested_anonymous_constructors",
        "an on-demand council of the 51-module Init.NotationExtra closure (about a minute in \
         release). Nothing per commit elaborates the pin's `∃` macro or nested `⟨…⟩` against \
         the real closure, so no coverage row may cite this test for a per-commit claim",
    ),
    (
        "crates/fln-cli/tests/string_extern_probes.rs",
        "string_extern_probe_programs_agree_with_the_pin_or_refuse_typed",
        "an on-demand lane (bead fln-ingress-string-field-projection-funz): the installed \
         `lean` and the pinned `lean` on nine held-out String programs with their implicit \
         whole Init, whose council admission is far too slow per push. Per commit, the pin-gated \
         fln lib tests `positioned_adapters_execute_checked_source_and_replay_bytecode` and \
         `actual_string_inventories_close_the_pin_and_share_only_successful_checks` hold the \
         native String rows these programs reach against the pin's own values and declaration \
         closures, and fln-vm's `positioned_string_rows_port_the_pin_runtime` holds the rows' \
         runtime semantics. Nothing per commit runs the nine programs end to end, and no \
         coverage row may cite this function as a CI run",
    ),
    (
        "crates/fln-cli/tests/upstream_suite_scoreboard.rs",
        "upstream_suite_scoreboard_measures_the_drop_in_against_the_pin",
        "an on-demand pin-gated lane over 3,379 upstream files, run by contract-drift with \
         FLN_REQUIRE_REFERENCE=1 (bead fln-upstream-suite-scoreboard-n04o); per commit, \
         the_checked_in_tables_name_exactly_the_upstream_suite holds the population, oracle \
         and ledger bijection, and the planted false-accept, ratchet, drift and scan tests hold \
         the scoring law without the pin",
    ),
    (
        "crates/fln-cli/tests/upstream_suite_scoreboard.rs",
        "regenerate_the_upstream_oracle_from_the_pin",
        "the oracle's only writer, run by hand for a pin or vendor change behind \
         FLN_UPSTREAM_ORACLE_WRITE=1 (bead fln-upstream-suite-scoreboard-n04o); the \
         pin-gated scoreboard's drift check holds the recorded oracle to the live pin, and \
         the per-commit bijection check holds it to the vendored population",
    ),
    (
        "crates/fln-conformance/tests/kernel_replay.rs",
        "pinned_present_olean_kernel_differential",
        "fln-8zsq made its census guard SOURCE-level precisely because this producer is \
         ignored: a lane grepping stdout observes silence rather than a missing disclosure",
    ),
    (
        "crates/fln-conformance/tests/kernel_replay.rs",
        "present_olean_corpus_thread_matrix_compares_stream_digests",
        "AGENTS.md's public PG-5 waiver, which expires MECHANICALLY — the receipt path is \
         keyed by pin, so advancing SUITE.lock fails the retention check (fln-corpus-thread-matrix-93te)",
    ),
    (
        "crates/fln-conformance/tests/kernel_replay.rs",
        "chosen_set_replays_and_witnesses",
        "an on-demand probe lane that verifies the pin-keyed semantic receipt at \
         evidence/g02_kernel_verdict/chosen_set_v4.32.0.jsonl without rewriting it; exact \
         FLN_UPDATE_CHOSEN_SET_RECEIPT=1 is the explicit atomic regeneration door. The path \
         remains keyed by pin, so advancing SUITE.lock makes the file absent rather than stale \
         (93te's retention law). Wall-clock telemetry belongs to the retained producing run and \
         is excluded from semantic identity; row order, counts, verdicts, and stream digests are not",
    ),
    (
        "crates/fln-conformance/tests/kernel_replay.rs",
        "fln_4hol_units_accept_within_their_step_ceilings",
        "the whole-stdlib differential catches the accepted-or-not half of the fln-4hol \
         units on demand (subject_no_answer=0 at 0eb03c7b), and the step CEILINGS this lane \
         adds are consumption bands, not verdicts: a recurrence of the e7cdcbbc unfolding \
         pathology also reddens the corpus thread-matrix wall and the frontier runs, which \
         is where it was found the first time. Bead franken_lean-z8j.1.13 comment 3319 \
         records the measured values and this placement decision",
    ),
    (
        "crates/fln-conformance/tests/kernel_replay.rs",
        "bemc_synthetic_module_pin_and_kernel_verdicts_join",
        "the join logic itself runs per commit as bemc_join_cells_classify_and_conserve, \
         where the rig's planted mutants die; the full lane needs a pinned generator run, \
         and the scheduled contract-drift workflow executes it weekly with fixed seeds, \
         failing on any pin=reject/FrankenLean=accept row (bead \
         fln-kernel-reject-side-at-scale-bemc, acceptance 5)",
    ),
    (
        "crates/fln-conformance/tests/kernel_replay.rs",
        "selected_real_module_resource_probe",
        "not evidence for any claim — an operator-selected diagnostic whose output describes \
         only that invocation. NOTHING compensates per commit by design, and no coverage row \
         may cite it; its purpose is to localize one real declaration's resource use without \
         upgrading the observation into corpus-wide evidence",
    ),
    (
        "crates/fln-conformance/tests/kernel_replay.rs",
        "whole_mathlib_corpus_resurrection_preflight",
        "not evidence for any claim — a host-provisioning PRECONDITION for the sweep below, \
         which is why nothing compensates and nothing needs to: a missing or truncated corpus \
         emits a typed BLOCKED row and PANICS rather than reporting a green zero-module scan. \
         Verified rather than assumed: `franken_lean-t6r7`'s coverage row is sparse and no row \
         anywhere cites either surface, so the guard's own `no coverage row may cite it` \
         condition is met at this commit",
    ),
    (
        "crates/fln-conformance/tests/kernel_replay.rs",
        "whole_mathlib_corpus_resurrection_sweep",
        "NOTHING per commit, and saying so is the declaration rather than a gap — the walk needs \
         the pinned built Mathlib corpus this host provisions externally, so it is on demand for \
         `chosen_set_replays_and_witnesses`'s reason two entries up. What it does carry is an \
         anti-vacuity floor: >= 8,000 modules and a non-zero decode count, so a truncated corpus \
         fails instead of passing as a smaller sweep. The first recorded run, a pin-keyed \
         receipt and its retention guard are `franken_lean-t6r7`'s owner's remainder, declared \
         from the lane's own docstring after `e81c57fc` landed it undeclared",
    ),
    (
        "crates/fln-conformance/tests/kernel_replay.rs",
        "closure_free_v2_and_v3_modules_cross_load_with_the_pin_and_reject_bad_semantics",
        "not per-commit evidence — an operator-run bounded two-way Reference cross-load probe \
         requiring a new retained output directory. Its v2 and closure-free-v3 good/bad pairs \
         bind acceptance and rejection to the pin, and its verified pin-produced v3 ModuleData \
         is decoded by our reader; no coverage row may cite the ignored function as a CI run",
    ),
    (
        "crates/fln-conformance/tests/kernel_replay.rs",
        "exact_module_driver_replays_one_real_pinned_module",
        "not per-commit evidence — an operator-run smoke probe for the exact-module Reference \
         driver. Its non-ignored sibling exact_module_completion_join_refuses_missing_duplicate_\
         and_unexpected_rows binds the completion parser, while the live process invocation \
         remains an explicitly bounded observation and no coverage row may cite it as a CI run",
    ),
    (
        "crates/fln-conformance/tests/kernel_replay.rs",
        "exact_module_driver_enforces_the_process_window_before_replay",
        "not per-commit evidence, and no workflow runs it: an operator-run check that \
         scripts/tribunal/exact_leanchecker.lean replays eight modules and refuses a ninth before \
         replaying any. Per commit, finite_leanchecker_batches_are_exact_and_preserve_every_\
         required_module holds the caller's half: our planner never asks for more than \
         EXACT_ORACLE_WINDOW modules (17 split as 8, 8, 1). Nothing per commit holds the driver's \
         own refusal, or that its exactWindowSize still equals our constant",
    ),
    (
        "crates/fln-conformance/tests/kernel_replay.rs",
        "whole_mathlib_kernel_differential",
        "not per-commit evidence — the exact closed 10,000-module-scale differential is an \
         operator-run bounded observation whose oracle and native replay costs are hours. Its \
         output must retain the exact source and corpus pins before it can support even that \
         bounded claim; no coverage row may cite the ignored function as a CI run or promote one \
         observation to an invariant",
    ),
    (
        "crates/fln-conformance/tests/mutation_kill_ledger_model.rs",
        "the_module_apply_mutants_are_killed_for_their_recipe_bound_reasons",
        "its per-commit sibling `module_apply_receipts_are_canonical_current_complete_and_\
         classify_as_kills`, which reads the retained receipt and fails when it is absent, \
         non-canonical, stale or does not classify as kills — and refuses a bead comment as a \
         substitute in as many words. This one is ignored for a reason stronger than cost: it \
         EDITS PRODUCTION SOURCE and additionally refuses to run outside a clean linked worktree, \
         because a panic must never leave a shared pane with a production precondition deleted. \
         Declared from the test's own docstring after it landed undeclared",
    ),
    (
        "crates/fln-conformance/tests/mandated_mutants.rs",
        "the_mandated_mutants_are_planted_and_their_killers_die",
        "fln-mandated-mutant-join-unwatched-uagk's per-commit retention receipt, weekly \
         dispatcher, and a class token DERIVED from what dispatches it",
    ),
    (
        "crates/fln-kernel/tests/depth_stack_calibration.rs",
        "calibrate_stack_bytes_per_depth",
        "franken_lean-4o3n's private Calibration field: no bound can exist without the \
         provenance of the configuration it was measured in",
    ),
    (
        "crates/fln-syntax/tests/golden_vellum.rs",
        "emit_corpus_for_review",
        "not evidence for any claim — a regeneration ceremony that only PRINTS rows for a \
         human to review, and never writes the corpus",
    ),
    (
        "crates/fln-cli/tests/cli_personalities_and_verbs.rs",
        "check_olean_continue_resolves_imports_across_roots",
        "on demand for its cost (Init.Prelude through the council, 108 s in a debug build) and \
         the pin. The root join itself is held per commit by \
         `check_olean_continue_joins_module_set_roots`, and resolution across modules by fln's \
         pin-dependent `olean_frontier` tests. Nothing per commit re-derives resolution ACROSS \
         ROOTS through the CLI, and this declaration does not claim otherwise",
    ),
    (
        "crates/fln-olean/tests/pinned_header_scan.rs",
        "every_pinned_stdlib_part_passes_the_full_surface_audit",
        "an on-demand whole-pin lane: it reads all 1.7 GB of the pinned stdlib's 7,295 parts \
         (5.3 s in release) and needs the pin, so it never runs per push. Run it with `cargo \
         test --release -p fln-olean --test pinned_header_scan -- --ignored`. What holds the \
         same law per commit is a planted case, not the pin: \
         `hostile_input::spare_capacity_is_refused_rather_than_walked_over` refuses spare \
         string and array capacity, and the header half is the non-ignored, header-only \
         `every_pinned_stdlib_part_carries_the_pinned_header`. Nothing per commit re-audits the \
         pin's own parts, and no coverage row may cite this function as a CI run",
    ),
    (
        "crates/fln-olean/tests/pinned_header_scan.rs",
        "every_pinned_constant_decodes_under_the_shape_laws",
        "an on-demand whole-pin lane: it decodes all 215,136 constants of the pin's 2,433 modules \
         (12.7 s in release, 1.7 GB read) and needs the pin, so it never runs per push. Run it \
         with `cargo test --release -p fln-olean --test pinned_header_scan -- --ignored`. The \
         payload-tag law it re-checks over the pin is held per commit on a planted constant by \
         fln-olean's `decl::tests::a_constant_payload_with_a_nonzero_constructor_tag_is_refused`. \
         Nothing per commit re-decodes the pin's constants, and no coverage row may cite this \
         function as a CI run",
    ),
    (
        "crates/fln-olean/tests/pinned_header_scan.rs",
        "every_part_under_the_scan_roots_passes_the_three_laws",
        "not evidence for any per-commit claim: an operator-run scan of the trees named in \
         FLN_OLEAN_SCAN_ROOTS (for example a built Mathlib corpus the host provisions \
         externally), skipped when that variable is unset. Its one recorded run (`e17c8b19`: \
         25,930 parts, 0 refused) is a bounded observation of that corpus at that commit. The \
         laws it applies are the two pin lanes above plus the header pin, each with its \
         per-commit planted case, and no coverage row may cite this function as a CI run",
    ),
    (
        "crates/fln/src/lib.rs",
        "every_declaration_under_the_roots_reads_the_same_to_both_decoders",
        "an on-demand whole-library lane (bead franken_lean-z8j.1.14): it reads every \
         declaration of every module under FLN_READING_DIFF_ROOTS, else the pinned \
         toolchain's lib/lean, through both fln-olean and the checker's own reader. Its \
         recorded runs (79b5e477): pinned stdlib 215,136/215,136 identical, and Mathlib plus \
         packages 587,010/587,010. It needs the pin or a provisioned corpus and walks gigabytes, \
         so it never runs per push. Run it with `cargo test --release -p fln --lib -- \
         --ignored every_declaration_under_the_roots_reads_the_same_to_both_decoders`. What \
         holds the comparison per commit is planted, not the pin: \
         `the_checker_reads_every_fixture_as_the_primary_decodes_it` compares both readings \
         over every fixture shape and framing, and \
         `a_planted_primary_misreading_of_a_binder_is_a_council_disagreement` shows a \
         misreading reaches the council as a disagreement. Nothing per commit re-reads the \
         pin's own modules through both readers, and no coverage row may cite this function \
         as a CI run",
    ),
    (
        "crates/fln-cli/tests/source_import_reuse.rs",
        "nested_nat_comparisons_under_import_init_fit_the_default_budget",
        "an on-demand lane (bead fln-52qv): `fln check-source` on `import Init` with two \
         nested Nat comparisons, which needs the discrimination-tree filter to fit the default \
         elaboration budget. A fresh record store admits the whole pinned Init through the council \
         first (about 16 minutes in release), so it never runs per push. Run it with \
         `FLN_REQUIRE_REFERENCE=1 cargo test --release -p fln-cli --test source_import_reuse -- \
         --ignored --exact nested_nat_comparisons_under_import_init_fit_the_default_budget`, \
         which fails rather than skips without the pin. \
         What holds the filter per commit is a council-admitted Init.Core closure: \
         `decidable_comparisons_on_nat_narrow_to_the_pins_list_under_init_core` (the pin's \
         list) and `the_filter_keeps_every_candidate_the_selection_step_applies_under_init_core` \
         (the superset differential), both pin-gated. Nothing per commit elaborates against \
         the whole Init, and no coverage row may cite this function as a CI run",
    ),
    (
        "crates/fln-olean/tests/ir.rs",
        "every_ir_file_of_the_pinned_toolchain_decodes_to_what_the_pin_prints",
        "an on-demand whole-pin lane (bead fln-ir-decoder-call-graph-sjzl): it decodes every \
         `.ir` file under the pinned toolchain's lib/lean, or under FLN_REFERENCE_LIB, and has \
         the pinned `lean` print each declaration through scripts/tribunal/ir_dump.lean for a \
         character-for-character comparison. Its recorded runs (2026-10-07): pinned toolchain \
         394,720/394,720 declarations equal across 2,431 files (250 s at opt-level 2), and the \
         Mathlib corpus 317,777/317,777 across 8,265. It launches the pin once per 64 files, so \
         it never runs per push, and nothing dispatches it. Run it with `cargo test -p fln-olean \
         --test ir -- --ignored`; the recorded runs set CARGO_PROFILE_TEST_OPT_LEVEL=2, and the \
         unoptimized time was not measured. What holds the comparison per commit is two real \
         `.ir` files committed beside the pin's printout of them: \
         `two_real_ir_files_decode_to_exactly_what_the_pin_prints` (87 declarations, 25 of the \
         28 IR forms the pin stores), with `the_committed_files_and_printouts_are_the_pins_own` \
         re-deriving both where the pin is installed. Nothing per commit re-decodes the pin's \
         other 2,429 files, and no coverage row may cite this function as a CI run",
    ),
    (
        "crates/fln-olean/tests/ir_demand.rs",
        "the_corpus_demand_on_the_toolchain_under_both_readings",
        "an on-demand measurement, not a gate (beads fln-ir-decoder-call-graph-sjzl item 5 and \
         fln-mirror-price-cszo): it decodes every `.ir` file of the pinned toolchain and of a \
         built Mathlib checkout named by FLN_MATHLIB_CORPUS, joins the call graph to the \
         untracked census partition (FLN_BUILTIN_PARTITION), and prints what the corpus's own \
         declarations demand of the toolchain under two readings. It needs three inputs no CI \
         host has, so it never runs per push, and it skips typed without any of them. Its one \
         recorded run (2026-10-07, about 80 s with CARGO_PROFILE_TEST_OPT_LEVEL=2): 755,838 \
         nodes, 1,492,181 edges; 2,008 toolchain-API constants reached directly and 383 \
         externs reached through every body. What holds the graph and both stopping rules per \
         commit is hand-built: `reach_looks_through_exactly_what_descend_accepts`, \
         `the_graph_keeps_the_first_declaration_and_names_what_nothing_declares` and \
         `the_two_readings_stop_at_different_walls`. Nothing per commit re-derives the corpus \
         figures, and no coverage row may cite this function as a CI run",
    ),
    (
        "crates/fln-conformance/tests/kernel_replay.rs",
        "selected_real_module_units_resource_probe",
        "not evidence for any claim — the multi-unit companion to \
         `selected_real_module_resource_probe` so localizing which declaration(s) in a \
         provisioned module cross a step threshold decodes the import closure once rather than \
         `N` times. NOTHING compensates per commit by design, and no coverage row may cite it",
    ),
    (
        "crates/fln-conformance/tests/kernel_replay.rs",
        "s26_k1_step_regression_units_accept_within_their_step_ceilings",
        "an on-demand Mathlib three-closure step-band regression lane (~17 min release across \
         ~2,635..2,905 modules, requires FLN_MATHLIB_CORPUS; bead \
         fln-frontier-k1-step-stops-since-s25-uvm6 comments 12658 and 12659). Compensated per \
         commit by `fln-core::lib::expr::tests::alpha_equiv_matches_pin_expr_eq_fn_false_and_remains_stack_safe` \
         and `fln-kernel::lib::tc::tests::{equiv_manager_closes_transitivity_and_congruence_while_invalidating_stale_scopes, \
         lazy_delta_compares_same_regular_head_arguments_before_unfolding, \
         delta_priority_ranks_regular_zero_strictly_above_theorems_and_opaque_hints}`; no \
         coverage row may cite this ignored function as CI-executed evidence",
    ),
    (
        "crates/fln-admission/tests/pg1_phase_profile.rs",
        "pg1_profile_prelude_and_target_modules",
        "an on-demand PG-1 phase-profiling harness against pinned v4.32.0 stdlib .olean files \
         (bead fln-kfdr): intended for manual release-mode wall-time attribution rather than \
         per-commit CI gating. Compensated per commit for the Wave 1/Wave 2 hot-path invariants \
         by `fln-checker::defeq::a_chain_of_same_head_steps_compares_its_arguments_once`, \
         `fln-checker::defeq::lazy_delta_resources_cancellation_and_recursion_are_typed_and_recoverable`, \
         and `fln-checker::whnf::conversion_normalizes_its_own_results_without_copying_them_again`; \
         no coverage row may cite this ignored profiler as CI-executed evidence",
    ),
    (
        "crates/fln-parse/tests/pin_syntax_frontier.rs",
        "pin_syntax_frontier_stage5_generated_registry",
        "an on-demand Stage 5 measurement lane over the ~/.cache/fln/pin-syntax corpus cache \
         (71,015 Init+Std commands; bead franken_lean-z8j.1.10), matching its sibling \
         `pin_syntax_frontier_a_measures_the_production_parser`. Compensated per commit by \
         `fln-parse::pin_syntax_frontier::generated_registry_parses_scopes_open_in_verso_and_local_syntax` \
         and `fln-parse::pin_syntax_frontier::mutant_changing_builtin_arrow_precedence_fails_reference_tree_comparison`; \
         no coverage row may cite this ignored corpus run as CI-executed evidence",
    ),
    (
        "crates/fln-wasm/tests/verify_capsule.rs",
        "wasm32_wasip1_judge_matches_native_bit_for_bit_in_node_wasi",
        "an explicit-artifact WASI parity test requiring a prebuilt wasm32-wasip1 \
         `fln-wasm-judge.wasm` binary and Node `node:wasi` (bead franken_lean-gii). Actively \
         executed per commit in `product-gate.yml`'s `lint-and-wasm` job via `cargo build \
         --locked --target wasm32-wasip1 -p fln-wasm --bin fln-wasm-judge` followed by \
         `cargo test --locked -p fln-wasm --test verify_capsule \
         wasm32_wasip1_judge_matches_native_bit_for_bit_in_node_wasi -- --ignored --exact`; \
         native in-process capsule verification runs per commit in the non-ignored tests of \
         `crates/fln-wasm/tests/verify_capsule.rs`",
    ),
    (
        "crates/fln-wasm/tests/offline_capsule_qualification.rs",
        "wasm32_wasip1_qualify_parity_and_zero_fs_net_import_audit",
        "needs a prebuilt wasm32-wasip1 Judge and Node. Executed per commit in `product-gate.yml`'s \
         `lint-and-wasm` job, after the Judge build, via `cargo test --locked -p fln-wasm --test \
         offline_capsule_qualification wasm32_wasip1_qualify_parity_and_zero_fs_net_import_audit \
         -- --ignored --exact`. It holds the `--qualify` verdicts on WASI and that the binary \
         imports no filesystem or network call. The non-ignored tests of the same file hold the \
         native verdicts",
    ),
    (
        "crates/fln-wasm/tests/offline_capsule_qualification.rs",
        "upstream_lean_v4_36_0_capsule_family_matches_native_wasm_and_upstream_checkers",
        "not run by any workflow: an operator-run differential needing the pinned toolchain's \
         lean, leanchecker, leanexport and nanoda_bin, the wasm32-wasip1 Judge and Node. The same \
         three native tests of this file hold our verdicts per commit on modules we encode \
         ourselves. Nothing per commit compares them with the upstream checkers or seals a \
         capsule from pin-compiled `.olean`s, so no coverage row may cite this function as a CI \
         run",
    ),
    (
        "crates/fln/tests/independent_checker_publication_paths.rs",
        "at3_pinned_stdlib_closure_native_release_lane",
        "not run by any workflow: an operator-run release lane that admits a 60-module Init \
         closure of the pin's real `.olean`s with fln-checker reviewing every declaration. Per \
         commit, at3_supported_module_lane_records_named_denominators_and_substrate_separation \
         holds the same report and its forged-module refusal on modules we encode ourselves. \
         Nothing per commit runs that closure under the Release policy, so no coverage row may \
         cite this function as a CI run",
    ),
    (
        "crates/fln/tests/independent_checker_publication_paths.rs",
        "at3_pinned_custom_corpus_native_vs_wasm_and_external_checkers",
        "not run by any workflow: an operator-run comparison of native, wasm32-wasip1, \
         leanchecker and nanoda_bin verdicts on three modules the pin compiles. Per commit, \
         at3_supported_module_lane_records_named_denominators_and_substrate_separation holds the \
         native lane and at2_councils_missing_data_stale_witnesses_and_exhausted_budgets_\
         distinguish_dispositions_without_silent_release_approval holds how absent seats are \
         reported. Nothing per commit runs the external checkers, so no coverage row may cite \
         this function as a CI run",
    ),
];

/// The ratchet for [`IGNORED_PRODUCER_ALLOWANCE`], by equality, for the reason
/// [`UNEXECUTED_EVIDENCE_CEILING`] gives.
///
/// 5 -> 6 at the bc4e1b3d sweep: the anonymous commit landed MistyEagle's mid-flight
/// `chosen_set_replays_and_witnesses` — an on-demand, pin-keyed-receipt probe lane
/// whose design is the corpus-matrix retention pattern — with no declaration. The
/// entry is the repair; the ceiling moves with it, disclosed here. The lane now
/// verifies retained semantics by default and requires an exact opt-in for atomic
/// regeneration, so executing evidence no longer silently rewrites its own oracle.
///
/// 6 -> 8 at `e81c57fc`, which landed `franken_lean-t6r7`'s two whole-Mathlib lanes
/// `#[ignore]`d and undeclared, reddening `cargo test` for every pane. Same shape as
/// the `bc4e1b3d` sweep above and the same owner, so it is declared the same way:
/// from the lanes' own docstrings, with the remainder left where it belongs. **Two
/// entries, one commit, and the ceiling is stated as 8 rather than bumped twice** —
/// a ceiling that moves per entry cannot distinguish one author landing two lanes
/// from two authors landing one each.
///
/// 8 -> 9 for as7's module-apply campaign, landed undeclared the same evening. **Three
/// undeclared arrivals in one day is not three careless authors, it is a missing
/// affordance** — the identical shape `sso4` measured for the D3 root attribute, where
/// compliance among existing files was total and every failure was a NEW one. The guard
/// is correct and it fires *after* the commit, in the shared workspace, at whoever runs
/// `cargo test` next rather than at the author. Recorded here rather than filed, because
/// the repair is `sso4`'s — a pre-commit affordance — and the count is the evidence for
/// it.
///
/// 9 -> 10 for `selected_real_module_resource_probe`: a deliberately on-demand,
/// operator-selected diagnostic recovered with the checker resource repair. It
/// carries no per-commit or corpus-wide claim, so the declaration records that
/// absence rather than inventing a compensating ceremony.
///
/// 10 -> 11 for the fresh-v2 outbound Reference probe: it requires an explicitly
/// retained, previously absent output directory and therefore cannot run in the
/// ordinary per-commit suite. The declaration keeps that scope honest; it does not
/// manufacture a replacement gate or a compatibility claim.
///
/// 11 -> 13 for the exact-module smoke probe and the whole-Mathlib differential,
/// both deliberately on demand. The former is a live Reference-process check; the
/// latter is an hours-scale bounded corpus observation. Declaring them prevents an
/// ignored run from masquerading as per-commit evidence without inventing a ceremony
/// that cannot provide equivalent coverage.
///
/// 13 -> 14 for `check_olean_continue_resolves_imports_across_roots`, which `12e358b1`
/// landed `#[ignore]`d and undeclared, reddening this suite for every pane from
/// 2026-09-26. Declared from its own docstring. The remainder (no per-commit
/// cross-root resolution through the CLI) is stated in the entry, not papered over.
///
/// 14 -> 17 for `crates/fln-olean/tests/pinned_header_scan.rs`'s three scans (bead
/// `fln-fur.1`): `26a58548` landed the two whole-pin lanes and `e17c8b19` the scan-roots
/// lane, all `#[ignore]`d and undeclared, which reddened this suite from 2026-10-05.
/// Declared from their own docstrings and commit measurements as on-demand lanes, each
/// with the planted per-commit case that holds its law and the statement that nothing per
/// commit re-reads the pin itself. One commit, three entries, one ceiling move.
///
/// 17 -> 18 for `crates/fln/src/lib.rs`'s decoder differential (bead
/// `franken_lean-z8j.1.14`): `79b5e477` landed it `#[ignore]`d and undeclared, which reddened
/// this suite from 2026-10-05. Declared from its docstring and that commit's measurement as an
/// on-demand lane, with the two planted per-commit cells that hold the comparison.
///
/// 18 -> 19 for `crates/fln-cli/tests/source_import_reuse.rs`'s fln-52qv budget lane, declared
/// in the same commit that adds it: a whole-Init council is too slow per push, and the entry
/// names the pin-gated Init.Core tests that hold the filter per commit.
///
/// 19 -> 21 for two kernel_replay lanes that landed `#[ignore]`d and UNDECLARED, by this
/// author's own earlier commits (`0ce8af8c`, `1bdbe78f`), which reddened this suite until
/// repaired here — the miss disclosed rather than smoothed: the fln-4hol step-ceiling lane
/// (its accepted-or-not half held on demand by the stdlib differential, its consumption
/// bands also visible in the corpus matrix wall; bead `franken_lean-z8j.1.13` comment 3319)
/// and the bemc reject-side join (its join logic running per commit as
/// `bemc_join_cells_classify_and_conserve` where the rig's planted mutants die, the full
/// lane executed weekly with fixed seeds by the scheduled contract-drift workflow, failing
/// on any pin=reject/FrankenLean=accept row; bead `fln-kernel-reject-side-at-scale-bemc`,
/// acceptance 5).
///
/// 21 -> 24 for `crates/fln-cli/tests/upstream_suite_scoreboard.rs`'s two lanes (bead
/// `fln-upstream-suite-scoreboard-n04o`), declared in the commit that adds them: the
/// scoreboard is too slow per push (3,379 pinned elaborations) and the oracle writer runs
/// only for a pin change, each entry naming what holds its law per commit; and
/// `source_olean_imports.rs`'s `existential_notation_and_nested_anonymous_constructors`
/// (`bef21b47`), which landed undeclared and kept this suite red. Declared from its own
/// docstring by the coordinator, stating that nothing per commit compensates, so it may not
/// be cited as per-commit evidence; its author may supply a stronger entry.
///
/// 24 -> 25 for `crates/fln-olean/tests/ir.rs`'s whole-pin `.ir` differential (bead
/// `fln-ir-decoder-call-graph-sjzl`), declared in the commit that adds it: it launches the
/// pinned `lean` over 2,431 files, which is minutes, and the entry names the two committed
/// real files that hold the same comparison per commit.
///
/// 25 -> 26 for `crates/fln-olean/tests/ir_demand.rs`'s corpus demand measurement (beads
/// `fln-ir-decoder-call-graph-sjzl` and `fln-mirror-price-cszo`), declared in the commit that
/// adds it: it needs the pin, a built Mathlib and the untracked census partition, and the
/// entry says it is a measurement, not a gate, and names the hand-built tests that hold its
/// rules per commit.
///
/// 26 -> 27 for `crates/fln-syntax/tests/pin_syntax_corpus.rs`'s pinned lane (bead
/// `fln-pin-syntax-corpus-7b5b`), declared in the commit that adds it: the pinned frontend over
/// 1,077 files is minutes on first use, and the entry names what holds the corpus per commit.
/// 27 -> 28 for `crates/fln-parse/tests/pin_syntax_frontier.rs`'s frontier A, in the same change:
/// a measurement over that corpus's cache, which no CI host holds.
/// 28 -> 29 for `crates/fln-cli/tests/string_extern_probes.rs`'s pin differential over the nine
/// held-out String programs (bead `fln-ingress-string-field-projection-funz`), declared in the
/// commit that adds it: each needs the whole pinned Init admitted, and the entry names the
/// pin-gated unit tests that hold the native String rows per commit.
/// 29 -> 32 on 2026-11-04: disclose two existing scheduled whole-Init regressions and the
/// existing explicit String inventory generator. No test becomes ignored in this change.
/// 32 -> 34 on 2026-11-13: declare the two `kernel_replay` on-demand Mathlib lanes that landed
/// `#[ignore]`d and undeclared during `fln-frontier-k1-step-stops-since-s25-uvm6` diagnosis
/// (`selected_real_module_units_resource_probe` and
/// `s26_k1_step_regression_units_accept_within_their_step_ceilings`), disclosed rather than
/// smoothed, alongside removing the ignored citation from `uvm6`'s coverage row.
///
/// 34 -> 37 on 2026-12-04: declare three `#[ignore]`d lanes that landed undeclared on `main`
/// (`crates/fln-admission/tests/pg1_phase_profile.rs::pg1_profile_prelude_and_target_modules`,
/// `crates/fln-parse/tests/pin_syntax_frontier.rs::pin_syntax_frontier_stage5_generated_registry`,
/// and `crates/fln-wasm/tests/verify_capsule.rs::wasm32_wasip1_judge_matches_native_bit_for_bit_in_node_wasi`,
/// the third actively dispatched per commit in `product-gate.yml`'s `lint-and-wasm` job),
/// alongside migrating `fln-kfdr`'s coverage row off its coarse ignored-only file citation.
///
/// 37 -> 42 on 2026-12-21, in the 4.36 merge: five `#[ignore]`d lanes had landed undeclared.
/// `kernel_replay`'s process-window check came with `7c9d68cfe`; the two WASI and upstream
/// capsule lanes of `offline_capsule_qualification.rs` and the two AT3 lanes of
/// `independent_checker_publication_paths.rs` came with the merged tree. No workflow runs any of
/// the five. Each entry names the per-commit tests that hold part of its claim and states the
/// part nothing holds.
const IGNORED_PRODUCER_CEILING: usize = 42;

/// Scenario tokens that name a gate stage rather than an `fln.e2e/2` lane.
const NON_E2E_SCENARIOS: &[&str] = &["quality_gate", "gate_self_test"];

/// Registered scenarios bound to their lane only by a **bare word in code**, because they
/// reach it as a dispatch helper's argument rather than through a `…SCENARIO=` assignment.
///
/// **Declared as a set, never as a count, and that is `k60n`'s finding applied here.** A
/// count over a population is a budget its own repairs refill: convert one of these to an
/// assignment and the number frees a slot the next weakly-bound scenario spends silently.
/// Set equality in both directions means a repair must name what it repaired and an
/// addition must name what it added.
///
/// All three are `env_snapshots.sh`'s children, dispatched by `run_identity_child <key> …`.
/// The alternative to the word scan is matching that helper by name, which is a hand-list —
/// see [`names_scenario_in_code`] for why this codebase does not get to make that trade
/// again.
const WEAKLY_BOUND_SCENARIOS: &[&str] = &[
    "declaration_membership",
    "declaration_tag_matrix",
    "extension_descriptor_matrix",
];

/// Governed `fln.e2e/2` lanes that neither a workflow nor a non-lint
/// `scripts/check.sh` stage dispatches, each with the reason — and the reason is
/// re-derived, not read.
///
/// **Both halves are live bindings.** Adding a dispatch makes the entry stale and fails;
/// the lane ceasing to reach the pin falsifies the recorded reason and fails. Neither can
/// rot into a bare exemption, which is what `qydn`'s thirteen declared violations earn by
/// being checked in both directions.
///
/// Empty is the repaired state. `kernel_replay.sh` moved out when the pin-bearing
/// contract-drift workflow began executing the actual lane and retaining its committed
/// `fln.e2e/2` child bundle. Registration and shellcheck did not earn that deletion.
const UNDISPATCHED_GOVERNED_LANES: &[(&str, &str)] = &[];

/// Terminal rows whose evidence is stated at a granularity **coarser than the unit that runs**.
///
/// A coverage row cites a *file*; cargo compiles a *target*; libtest runs a *function*. Two
/// shapes, and the second is the worse one:
///
/// - **A** — the row cites an integration target (`tests/*.rs`, or `cargo-test:<stem>`). That
///   names one real cargo target, but the target holds many functions and the row names none.
/// - **B** — the row cites a `src/*.rs` carrying `#[cfg(test)]` tests. There is **no cargo
///   invocation at all** that runs that file's tests: the narrowest selectable unit is
///   `-p <pkg> --lib`, which is every sibling source file's tests too.
///
/// Measured at `29852ec1` over the 166 coverage rows: A is 53 rows (47 terminal), B is 45 (37),
/// and the union is **80 rows, 70 of them terminal**, with **1733 test functions** behind the
/// terminal citations. `crates/fln-env/src/extensions.rs` alone carries 87 functions in a lib
/// target shared with 11 sibling files, and three rows cite it.
///
/// **A and B are one mechanism, and the check that says so is the one that says povo and ywmq
/// are not.** Same producer (the test binary), same repair (name a runnable libtest unit), same
/// change site, one law preventing both recurrences. The first draft of this guard scoped the
/// population to A and would have left 27 terminal B rows outside a guard written to catch
/// them — `franken_lean-worktree-gitdir-refusal-hugg`'s criticism, committed here, caught by
/// re-reading the question rather than by the derivation.
///
/// **What this is not.** No row here is claimed false; several are separately compensated, as
/// [`IGNORED_PRODUCER_ALLOWANCE`] records. This is
/// `fln-bench-apparatus-empty-referent-bkw6`'s move applied to *granularity* — bind the claim
/// to the **cardinality** of what it asserts and let the number fail in both directions — and
/// the fact it binds is exact: **the manifest cannot say which test 70 terminal rows rest on.**
///
/// **The shrink direction is reachable, which is what makes equality honest rather than a
/// wall.** `fln-shrinking-allowance-guard-direction` is this lineage's own finding that an
/// equality check is a wall when a correct repair cannot satisfy it. Not so here: the migration
/// ships with the ratchet — replace the citation with `test:<pkg>::<target>::<path>`, which
/// [`test_function_citation`] parses and [`judge_granularity`] resolves against the target's
/// real function list. Every entry is a debt, not a budget.
///
/// # Who may repair a citation, and how far — three sequencer rulings of 2026-07-27
///
/// All three were made in messages and lived nowhere durable for most of a day. They are recorded
/// here rather than in a handoff because a handoff reaches one successor, while this is the text a
/// pane reads *before* moving the ceiling.
///
/// **The narrow exception.** Every bead in this list is CLOSED, so AGENTS.md's one sanctioned
/// exception — edit your own row in the same commit as your close — cannot reach any of them, and
/// 22 of the 30 repairable rows have no living owner. So **any** pane may narrow a row to the
/// functions **that row's own `unit` field already declares**, under four binding constraints:
///
/// 1. narrow only where the row's own `unit` already names the function — never invent one;
/// 2. verify each function exists and is not `#[ignore]`d, **borrowing** `execution.rs`'s
///    predicate per `fln-rgha` rather than planting a second copy free to drift from it;
/// 3. disclose the exception in every commit message that uses it;
/// 4. rows whose `unit` holds shell commands are a **separate finding** — do not fold them in.
///
/// **The widening is REFUSED.** Copying a citation out of `mutation`, `boundary`, or any of the
/// other eleven evidence fields into `artifacts` is not permitted: it manufactures a *checked*
/// citation resting on an *unchecked* field. Bead `franken_lean-evidence-fields-never-resolved-bs5o`
/// measures that nothing anywhere resolves those twelve fields against a real function, and
/// `franken_lean-tkr2` is the recorded row whose entire evidence set names functions that do not
/// exist while validating clean. `unit` is inside the exception **only** because constraint 2
/// independently re-verifies it against the tree; no other field earns that, and widening the
/// exception to one would be this repository's own defect family arriving inside its repair.
///
/// **So 57 is a debt, not a clean number.** 25 repairable rows remain, plus 18 whose `unit` covers
/// some cited coarse artifacts and not all, and 14 whose `unit` covers none of them.
///
/// **The third ruling: a guard that DISCOVERS rot declares all of it and repairs none of it.** It
/// governs the guard `franken_lean-evidence-fields-never-resolved-bs5o` proposes over the twelve
/// *unchecked* evidence fields — the same twelve the widening refusal above will not let anyone
/// launder into `artifacts`. That guard is not built. The ruling is recorded here anyway, because
/// the two rulings above are the text anyone building it reads first, and because for one rotation
/// it lived only in the doc comment of an **untracked** file, which is to say nowhere.
///
/// Repairing one of those citations means choosing which function a closed bead's author meant.
/// The rows span several panes, three of which are dead until 2026-08-01. A guard that silently
/// corrects rot while discovering it converts every schedulable item into an invisible judgement
/// by whoever happened to write the guard — **unattributable**, since commit authorship is not
/// recoverable in this shared checkout, and **unreviewable**, since the guard's own green is then
/// the only artifact left. Declared-and-unrepaired makes the same rot a queue with owners.
///
/// **It binds hardest on your own rows, which is the only reason it holds.**
/// `franken_lean-claim-matrix-doc-ci-mhew` is this pane's row and its two citations are
/// near-certain renames. Being more confident about a row you own is not a licence: if you would
/// not accept another pane silently repairing your row, do not do it to theirs.
///
/// **The ruling names no count, and re-deriving it is exactly why.** It was made against "eight
/// rotted rows", measured at `8d7c2caf`. Re-derived at `f5359c22` against the same producer it is
/// **21 citations across 9 rows**, of 786 citation-shaped entries with 765 resolving. One of those
/// nine — `fln-env-merge-resource-envelope-9m74` — is the lone `.rs`-path citation no kind in the
/// grammar models, so whether it is *rot* or an *unmodelled subject* is a property of the
/// classifier and not of the tree. The population moved before the ruling reached a file, and the
/// figure that moved it was this repository's ordinary churn. So the ruling is stated over
/// whatever the guard finds rather than over a number, and the guard must model the citation
/// **kinds** — at least five are in use — and build the classifier's negative controls, before it
/// calls anything rot. Every kind it mis-parses is a false accusation against another pane's row.
///
/// **Unenforced, deliberately, and it must land WITH the rig.** Nothing here checks any of this:
/// there is no guard to green and no population to bind in both directions, so this is prose of
/// the kind item 7 of the module header exists to distrust. It is
/// `fln-term-plane-population-differential-wv4u`'s shape on purpose — constraints recorded ahead
/// of a rig nobody has started — and that bead's own R4 is the rule that governs the discharge:
/// the enforcement law lands in the same commit as the rig, never after it.
///
/// A coupled population, recorded because it is invisible from this list. A row leaving here
/// **also** leaves the ignored-producer citation census whenever the surface it cited coarsely
/// carries an `#[ignore]`d producer. Migrating five rows moved that census by three, and the guard
/// refused until both moved; no reader had noticed the coupling. Expect two ratchets, not one.
const FILE_GRANULAR_EVIDENCE_ALLOWANCE: &[&str] = &[
    "fln-22i1",
    "fln-23cz",
    "fln-2bn5",
    "fln-46mw",
    "fln-49c",
    "fln-51y8",
    "fln-7vzi",
    "fln-8138",
    "fln-8gz3",
    "fln-8zsq",
    "fln-9wya",
    "fln-amv.14",
    "fln-bench-apparatus-empty-referent-bkw6",
    "fln-c78c",
    "fln-census-out-of-git-2ya9",
    "fln-env-merge-resource-envelope-9m74",
    "fln-extended-25-modules-council-4974-9m8q",
    "fln-ffam",
    "fln-glml",
    "fln-init-bnh-council-4444-b443",
    "fln-init-chain-council-3116-kipb",
    "fln-init-control-council-4698-1yyb",
    "fln-init-core-council-4442-aiwk",
    "fln-init-sizeof-council-3290-w4xk",
    "fln-judgement-row-not-bound-to-its-closure-iumd",
    "fln-kernel-loc-disclosure-foreign-counter-c118",
    "fln-mandated-mutant-join-unwatched-uagk",
    "fln-okfb",
    "fln-pu6i",
    "fln-q8qt",
    "fln-rwz",
    "fln-sn0w",
    "fln-sr2z",
    "fln-stc1",
    "fln-sv7x",
    "fln-uc44",
    "fln-um4a",
    "fln-uuuz",
    "fln-y0f7",
    "fln-yswb",
    "fln-zti3",
    "franken_lean-2ki4",
    "franken_lean-81oq",
    "franken_lean-admission-tripwire-needles-unbound-en9q",
    "franken_lean-c24a",
    "franken_lean-checker-charter-line-citations-unbound-68ob",
    "franken_lean-e5k7",
    "franken_lean-eh0c",
    "franken_lean-ex54",
    "franken_lean-ext-observable-fixture-drift-gap-vqnu",
    "franken_lean-h5z1",
    "franken_lean-hv9m",
    "franken_lean-kernel-loc-covenant-not-disclosed-t0g7",
    "franken_lean-kxbj",
    "franken_lean-l84f",
    "franken_lean-lu5",
    "franken_lean-mrlo",
    "franken_lean-mvak",
    "franken_lean-oh1j",
    "franken_lean-ome7",
    "franken_lean-oof9",
    "franken_lean-pmap-refusal-outcome-taxonomy-i1z9",
    "franken_lean-pnav",
    "franken_lean-r2st",
    "franken_lean-r4m8",
    "franken_lean-sxsk",
    "franken_lean-tkr2",
    "franken_lean-vui8",
];

/// The ratchet for [`FILE_GRANULAR_EVIDENCE_ALLOWANCE`], by equality, for the reason
/// [`UNEXECUTED_EVIDENCE_CEILING`] gives.
///
/// **58 -> 61, and it is a DEBT rather than a repair — the guard's own message says so and
/// this comment is not going to soften it.** `fln-7vzi`, `fln-census-out-of-git-2ya9` and
/// `fln-y0f7` did not change: their beads were CLOSED, which turned three long-standing
/// file-granular rows terminal all at once. So the population this ceiling counts grew
/// without a single citation moving, which is the one growth vector a set-equality gate
/// cannot distinguish from someone adding a coarse row — worth knowing before reading the
/// number as neglect.
///
/// **Declared here rather than repaired in place, deliberately, and the reason is forty
/// lines up in this file's own ruling:** migrating those rows means authoring, under three
/// other panes' names, the claim that a specific function carries their evidence. *"If you
/// would not accept another pane silently repairing your row, do not do it to theirs."* A
/// declaration is visible, reversible and owned; a silent migration is none of the three.
/// The sanctioned repair is unchanged and belongs to each row's owner: cite the function,
/// delete the id from this list, and lower this number by one.
///
/// **61 -> 62 for `franken_lean-h40t`**, and subsequently **62 -> 68**: `franken_lean-h40t`
/// shrank and was retired from the allowance (-1), while registering the pinned nat council
/// in CI admitted seven companion chain council rows (`fln-51y8`,
/// `fln-extended-25-modules-council-4974-9m8q`, `fln-init-bnh-council-4444-b443`,
/// `fln-init-chain-council-3116-kipb`, `fln-init-control-council-4698-1yyb`,
/// `fln-init-core-council-4442-aiwk`, `fln-init-sizeof-council-3290-w4xk`) into execution
/// where they carry source-level boundary citations in `artifacts` (+7), moving the ceiling
/// to 68.
const FILE_GRANULAR_EVIDENCE_CEILING: usize = 68;

// ---------------------------------------------------------------------------
// The residue list, bound to the premises it rests on
// ---------------------------------------------------------------------------

/// What a disclosed limitation rests on — the thing that must stay true for its stated
/// reason to keep holding.
#[derive(Debug, Clone, Copy)]
enum Premise {
    /// A fact about this tree, re-derived every run. When it flips, the residue item's
    /// stated reason has stopped holding and the item must be re-read.
    Derived(&'static str),
    /// No cheap derivation exists. Declared with why, ceiling-bound below so the set of
    /// unwatched disclosures can only shrink.
    Undecidable(&'static str),
}

/// Every residue item in this module's header, bound to its premise.
///
/// **Why this exists, and it is the twelfth instance's whole lesson.** Item 4 of that list
/// read "artifact citations are file-granular, so … this guard cannot check it". True when
/// written and false from `f24b6670`, which added the `test:` citation kind — *in this file,
/// four commits later, from this pane*. The obstacle a residue item gives as its reason for
/// BEING residue is a claim like any other, and item 7's law applies to it: it must name the
/// thing that produces it and fail when that thing changes. A residue item's producer is the
/// **absence of a capability**, and nothing failed when the capability arrived
/// (`franken_lean-ignored-citation-scored-a-repair-f2t9`).
///
/// So each item names a premise here, the derived ones are evaluated every run, and the
/// cardinality is bound in both directions — a residue item added without a premise fails,
/// and a premise whose item is deleted fails.
///
/// **What this does not earn.** A premise is a *necessary* condition for the item's reason,
/// never a sufficient one: item 2's derivation can be exact and its prose still wrong about
/// something else. This catches the reason evaporating, not the item being badly written.
const RESIDUE_PREMISES: &[(usize, Premise)] = &[
    (
        1,
        Premise::Undecidable(
            "runtime dispatch cannot be observed from inside the repository at all — a \
             workflow naming a script is not a run of it, and a cron GitHub silently disables \
             is invisible here (`fln-mandated-mutant-join-unwatched-uagk`'s cadence limit)",
        ),
    ),
    (2, Premise::Derived("layout-derived-target-set-is-exact")),
    (
        3,
        Premise::Derived("submode-jobs-also-invoke-the-plain-gate"),
    ),
    (
        4,
        Premise::Undecidable(
            "the remaining reasons a test does not run — an early `return`, and a `#[cfg]` on a \
             property of the HOST such as `unix` or `target_arch` — are properties of a run, not \
             of the source layout; the `#[ignore]` half and the `#[cfg(feature = …)]` half are \
             both derived now and joined by `judge_granularity`",
        ),
    ),
    (5, Premise::Derived("skip-filters-names-not-targets")),
];

/// The ratchet for the **undecidable** half of [`RESIDUE_PREMISES`], by equality.
///
/// One-way-plus-floor is wrong here for [`FILE_GRANULAR_EVIDENCE_CEILING`]'s reason inverted:
/// this is a count of disclosures nothing watches, so it is a debt, and a debt that can grow
/// silently is the shape `0ad34e9c` measured — a single ceiling is a budget every repair
/// refills. Equality forces the edit into the commit that earns it.
const RESIDUE_UNDECIDABLE_CEILING: usize = 2;

/// The floor beneath [`judge_granularity`]'s vacuity check.
///
/// A population whose cited surfaces each held **one** test function would be a distinction
/// without a difference — file granularity and function granularity would name the same thing,
/// and the finding would be measuring nothing. 1733 at `29852ec1`; the floor sits an order of
/// magnitude below so ordinary churn never trips it and a collapsed scan always does.
const FILE_GRANULAR_FANOUT_FLOOR: usize = 150;

/// Every module this workspace compiles **out** of a default `cargo test`, as
/// `(package, feature, module path)` — checked by equality in both directions.
///
/// **Why a declared set and not a count.** The live population is one, so a guard that only
/// consulted it would go decorative the day `poison` is deleted, and a broken scan returning
/// empty would look identical to a clean tree — `bkw6`'s empty referent and
/// `fln-cross-tree-baked-root-k60n`'s confident zero, in the same place. Equality both ways
/// separates the two: a scan that collapses no longer matches this list and refuses loudly,
/// while a legitimate removal forces a deliberate edit here in the commit that earns it.
///
/// Equality is the right direction because this is a disclosure of a **measured population**,
/// not a remainder of permitted violations that shrinks as people repair it
/// (`franken_lean-closure-binding-exempt-rows-uninspected-3s8w`). A new gated module must be
/// declared here, and declaring it is what makes someone ask whether a coverage row cites into
/// it.
const FEATURE_GATED_MODULES: &[(&str, &str, &str)] =
    &[("fln-conformance", "oracle-fallback-dev", "poison")];

// ---------------------------------------------------------------------------
// The derivation, gathered from disk
// ---------------------------------------------------------------------------

/// One terminal coverage row, reduced to what the join needs.
#[derive(Debug, Clone)]
struct TerminalRow {
    bead: String,
    surfaces: BTreeSet<String>,
    scenarios: Vec<String>,
    /// Surfaces this row names at a granularity coarser than the unit that runs: an
    /// integration target (shape A) or a `src/*.rs` with unit tests (shape B).
    coarse: BTreeSet<String>,
    /// Raw `test:`-prefixed artifacts, resolved by [`judge_granularity`] rather than here, so
    /// an unresolvable one is a **finding** and not a silently dropped artifact.
    fine: Vec<String>,
}

/// Everything the guard measures, in one value, so [`judge`] is a pure function of it and
/// the mutation campaign can perturb any field without touching the repository.
#[derive(Debug, Clone)]
struct Derivation {
    members: Vec<String>,
    /// Every workspace member source file, workspace-relative, mapped to its raw text.
    surfaces: BTreeMap<String, String>,
    excluded: BTreeSet<String>,
    pin_reaching: BTreeSet<String>,
    jobs: Vec<CiJob>,
    check_sh_workspace: bool,
    /// `scripts/check.sh`, raw. Held so residue premises are pure functions of this value and
    /// the campaign can perturb one without touching the repository.
    check_sh: String,
    /// This test file's own source, for the residue-list scan. Read once here rather than in
    /// the judge for the same reason.
    own_source: String,
    rows: Vec<TerminalRow>,
    e2e_keys: BTreeSet<String>,
    /// Every shell producer in the repository's two governed lane roots,
    /// workspace-relative and mapped to its raw text. All of them, governed or
    /// not: which are governed is derived from the text, never from the name.
    lanes: BTreeMap<String, String>,
    /// The concatenated `.github/workflows/*.yml` text, for the dispatch scan. A workflow
    /// naming a script is not a run of it — see [`judge_lane_binding`] for what that costs.
    workflow_text: String,
    /// `crates/fln-conformance/src/pin.rs`, raw — the coordinate set's positive control.
    pin_module: String,
    /// `(surface, function)` for every `#[ignore]`d test cargo compiles and never runs.
    ignored: BTreeSet<(String, String)>,
    /// `(package, module path prefix, function)` for every lib unit test cargo does not
    /// **compile** at all under default features, because its module is gated behind a feature
    /// nothing turns on. `ignored`'s harsher sibling: an `#[ignore]`d test is in the binary and
    /// `--ignored` runs it, where one of these is absent from the binary entirely, so the
    /// `--exact` filter a citation names matches nothing and libtest exits 0 (`uagk`).
    cfg_gated: BTreeSet<(String, String, String)>,
    /// `(package, feature, module path)` for every module gated out of a default build — the
    /// *declaration* the set above is a consequence of. Held separately because
    /// [`FEATURE_GATED_MODULES`] discloses modules while the finding names functions, and a
    /// module whose tests are all deleted must still be visible to the equality check.
    cfg_gated_modules: BTreeSet<(String, String, String)>,
    /// `<stem>` → path, for every integration target cargo auto-discovers. Replaces the old
    /// stem map, which was **not injective**: it ingested every `.rs` under a `tests/` tree, so
    /// the three `tests/common/mod.rs` modules all claimed the stem `mod` and two vanished
    /// `(<package>, <stem>)` → path, for every integration target cargo auto-discovers.
    targets: BTreeMap<(String, String), String>,
    /// `(<package>, <stem>)` → the `#[test]` functions inside that integration target, a test
    /// in one of its file modules spelled `<module>::<fn>` as libtest runs it.
    target_tests: BTreeMap<(String, String), BTreeSet<String>>,
    /// `(<package>, <stem>)` → module name → file, for each file module the target's root
    /// declares (`#[path = "admit/k_like.rs"] mod k_like;`). It is what the `#[ignore]` join reads
    /// to find the file a `<module>::<fn>` citation's attribute would sit in.
    target_modules: BTreeMap<(String, String), BTreeMap<String, String>>,
    /// `<package>` → `(module path prefix, function)` for every lib unit test.
    lib_tests: BTreeMap<String, BTreeSet<(String, String)>>,
    /// Physical lib source file → its logical module prefix, including literal path aliases.
    lib_prefixes: BTreeMap<(String, String), String>,
    /// member directory → the package name its manifest **declares**. Read, never inferred
    /// from the directory name, which merely happens to match for all 33 members today.
    packages: BTreeMap<String, String>,
    /// Packages OUTSIDE the root workspace whose tests `scripts/check.sh` nonetheless runs,
    /// via `cargo test --manifest-path <dir>/Cargo.toml`. Derived from check.sh, never listed:
    /// admission is exactly "some check.sh stage runs this package's tests", so deleting that
    /// stage makes citations to it unbound again, which is the correct direction.
    ci_manifest_packages: BTreeSet<String>,
    /// `(where, reason)` for everything that makes the layout-derived target set incomplete:
    /// a manifest override, a directory-style target, a stem collision, an unresolved path.
    granularity_preconditions: Vec<(String, String)>,
}

fn read(root: &Path, relative: &str) -> String {
    fs::read_to_string(root.join(relative))
        .unwrap_or_else(|error| fixture_panic!("{relative} must be readable: {error}"))
}

/// The suffix a physical descendant keeps when its ancestor file is aliased.
fn physical_module_suffix(path: &str, ancestor: &str) -> Option<String> {
    if path == ancestor {
        return Some(String::new());
    }
    let directory = ancestor
        .strip_suffix("/mod.rs")
        .or_else(|| ancestor.strip_suffix(".rs"))?;
    let relative = path
        .strip_prefix(&format!("{directory}/"))?
        .strip_suffix(".rs")?;
    let relative = relative.strip_suffix("/mod").unwrap_or(relative);
    Some(relative.replace('/', "::"))
}

/// Resolve literal file-module aliases before binding library test citations.
/// Paths outside an inline module are relative to the declaring file's directory;
/// descendants keep their physical suffix under the alias's logical prefix.
/// Unsupported attributes, missing files, ambiguous aliases and cycles remain refusals.
fn library_module_prefixes(
    member: &str,
    surfaces: &BTreeMap<String, String>,
    preconditions: &mut Vec<(String, String)>,
) -> BTreeMap<String, String> {
    let candidates: BTreeMap<String, String> = surfaces
        .keys()
        .filter_map(|path| module_path_prefix(path).map(|prefix| (path.clone(), prefix)))
        .collect();
    let mut original: BTreeMap<String, String> = candidates
        .iter()
        .filter(|(path, _)| path.starts_with(&format!("{member}/src/")))
        .map(|(path, prefix)| (path.clone(), prefix.clone()))
        .collect();
    let mut aliases = Vec::new();
    let mut pending: Vec<_> = original.keys().cloned().collect();
    let mut visited = BTreeSet::new();
    while let Some(path) = pending.pop() {
        if !visited.insert(path.clone()) {
            continue;
        }
        let text = &surfaces[&path];
        let modules: Vec<_> = file_module_declarations(text)
            .into_iter()
            .filter(|module| module.path.is_some())
            .collect();
        let attributes = text
            .lines()
            .filter(|line| line.trim_start().starts_with("#[path"))
            .count();
        if attributes != modules.len() {
            preconditions.push((
                path.clone(),
                "carries an unmodelled path attribute".to_string(),
            ));
        }
        let (directory, _) = path.rsplit_once('/').expect("a lib source has a directory");
        for module in modules {
            let relative = module.path.expect("only path attributes selected");
            let mut components: Vec<_> = directory.split('/').collect();
            let mut valid = !relative.starts_with('/') && !relative.contains('\\');
            for component in relative.split('/') {
                match component {
                    "" | "." => {}
                    ".." => valid &= components.pop().is_some(),
                    value => components.push(value),
                }
            }
            let target = components.join("/");
            if !valid || !candidates.contains_key(&target) {
                preconditions.push((
                    path.clone(),
                    format!(
                        "path module {} does not resolve to one known lib source: {relative:?}",
                        module.name
                    ),
                ));
                continue;
            }
            // A library can share a source module with another workspace member. Keep its
            // binding local to this package rather than overwriting the defining package's.
            for (candidate, prefix) in &candidates {
                if physical_module_suffix(candidate, &target).is_some()
                    && !original.contains_key(candidate)
                {
                    original.insert(candidate.clone(), prefix.clone());
                    pending.push(candidate.clone());
                }
            }
            aliases.push((path.clone(), module.name, target));
        }
    }
    let mut prefixes = original.clone();
    for _ in 0..=aliases.len() {
        let mut next = original.clone();
        for path in original.keys() {
            let mut chosen: Option<(usize, String)> = None;
            for (parent, module, target) in &aliases {
                let Some(suffix) = physical_module_suffix(path, target) else {
                    continue;
                };
                let parent = &prefixes[parent];
                let mut logical = if parent.is_empty() {
                    module.clone()
                } else {
                    format!("{parent}::{module}")
                };
                if !suffix.is_empty() {
                    logical.push_str("::");
                    logical.push_str(&suffix);
                }
                match &chosen {
                    Some((length, previous)) if *length == target.len() && *previous != logical => {
                        preconditions
                            .push((path.clone(), "has ambiguous module aliases".to_string()));
                    }
                    Some((length, _)) if *length >= target.len() => {}
                    _ => chosen = Some((target.len(), logical)),
                }
            }
            if let Some((_, logical)) = chosen {
                next.insert(path.clone(), logical);
            }
        }
        if next == prefixes {
            return next;
        }
        prefixes = next;
    }
    preconditions.push((
        member.to_string(),
        "module path aliases contain a cycle".to_string(),
    ));
    prefixes
}

#[test]
fn library_path_aliases_resolve_test_modules_and_physical_descendants() {
    let surfaces = BTreeMap::from([
        ("crates/x/src/lib.rs".to_string(), "mod parent;".to_string()),
        (
            "crates/x/src/parent.rs".to_string(),
            "#[path = \"renamed.rs\"]\nmod logical;".to_string(),
        ),
        (
            "crates/x/src/renamed.rs".to_string(),
            "#[cfg(test)]\n#[path = \"renamed/checks.rs\"]\nmod tests;".to_string(),
        ),
        (
            "crates/x/src/renamed/checks.rs".to_string(),
            "#[path = \"../peer.rs\"]\nmod sibling;".to_string(),
        ),
        ("crates/x/src/renamed/child.rs".to_string(), String::new()),
        (
            "crates/x/src/peer.rs".to_string(),
            "#[path = \"../../y/src/shared.rs\"]\nmod shared;".to_string(),
        ),
        ("crates/y/src/lib.rs".to_string(), String::new()),
        ("crates/y/src/shared.rs".to_string(), String::new()),
    ]);
    let mut problems = Vec::new();
    let prefixes = library_module_prefixes("crates/x", &surfaces, &mut problems);
    assert!(problems.is_empty(), "{problems:?}");
    for (file, expected) in [
        ("lib.rs", ""),
        ("parent.rs", "parent"),
        ("renamed.rs", "parent::logical"),
        ("renamed/checks.rs", "parent::logical::tests"),
        ("renamed/child.rs", "parent::logical::child"),
        ("peer.rs", "parent::logical::tests::sibling"),
    ] {
        assert_eq!(prefixes[&format!("crates/x/src/{file}")], expected);
    }
    assert_eq!(
        prefixes["crates/y/src/shared.rs"],
        "parent::logical::tests::sibling::shared"
    );
    let other = library_module_prefixes("crates/y", &surfaces, &mut problems);
    assert_eq!(other["crates/y/src/shared.rs"], "shared");
    assert!(problems.is_empty(), "{problems:?}");
}

/// The shape of `crates/fln/src/source_check/grammar/macros/coercions.rs`: two `#[path]` test
/// children in one file, the second declared `pub(super)` so a sibling module can use it. The
/// scan knew `pub` and `pub(crate)` only, so it counted two attributes against one module and
/// reported the file as unmodelled.
#[test]
fn library_path_aliases_resolve_two_children_and_a_parent_visible_one() {
    let surfaces = BTreeMap::from([
        (
            "crates/x/src/lib.rs".to_string(),
            "mod coercions;".to_string(),
        ),
        (
            "crates/x/src/coercions.rs".to_string(),
            "#[cfg(test)]\n#[path = \"coercions_tests.rs\"]\nmod tests;\n\n\
             #[cfg(test)]\n#[path = \"kinds_tests.rs\"]\npub(super) mod kinds_tests;"
                .to_string(),
        ),
        ("crates/x/src/coercions_tests.rs".to_string(), String::new()),
        ("crates/x/src/kinds_tests.rs".to_string(), String::new()),
    ]);
    let mut problems = Vec::new();
    let prefixes = library_module_prefixes("crates/x", &surfaces, &mut problems);
    assert!(problems.is_empty(), "{problems:?}");
    assert_eq!(
        prefixes["crates/x/src/coercions_tests.rs"],
        "coercions::tests"
    );
    assert_eq!(
        prefixes["crates/x/src/kinds_tests.rs"],
        "coercions::kinds_tests"
    );
}

#[test]
fn library_path_aliases_refuse_missing_unknown_escaping_ambiguous_and_cyclic_shapes() {
    for declaration in [
        "#[path = \"absent.rs\"]\nmod child;",
        "#[cfg(feature = \"unknown\")]\n#[path = \"known.rs\"]\nmod child;",
        "#[path = \"../../../../outside.rs\"]\nmod child;",
        "#[path = \"/crates/x/src/known.rs\"]\nmod child;",
        "#[path = \"known.rs\"]\nmod first;\n#[path = \"known.rs\"]\nmod second;",
        "#[path = \"lib.rs\"]\nmod recursive;",
    ] {
        let surfaces = BTreeMap::from([
            ("crates/x/src/lib.rs".to_string(), declaration.to_string()),
            ("crates/x/src/known.rs".to_string(), String::new()),
        ]);
        let mut problems = Vec::new();
        library_module_prefixes("crates/x", &surfaces, &mut problems);
        assert!(!problems.is_empty(), "{declaration}");
    }
}

/// The package name a manifest **declares**. One definition, read by every site that needs it —
/// a second copy of this parse is `imuu`'s defect shape, and this file already has two callers.
fn package_name(manifest: &str) -> Option<String> {
    manifest.lines().find_map(|line| {
        let rest = line.trim().strip_prefix("name")?.trim_start();
        let value = rest.strip_prefix('=')?.trim();
        value
            .strip_prefix('"')
            .and_then(|v| v.strip_suffix('"'))
            .map(str::to_string)
    })
}

/// Packages that live outside the root workspace but whose tests `scripts/check.sh` runs
/// through an explicit `--manifest-path`.
///
/// `tribunal/epoch-lab` is a nested workspace, so the root `members` globs never reach it and
/// `cargo test --workspace` never builds it — yet `scripts/check.sh` runs
/// `cargo test --locked --manifest-path tribunal/epoch-lab/Cargo.toml` as its own stage. Before
/// this existed, a coverage row citing `test:fln-epoch-lab::…` was reported `granularity-unbound`
/// for naming a package "no workspace member declares", which was true and beside the point: the
/// citation denoted a real function that CI really runs. The guard was short, not the row.
///
/// Admission is **derived from what check.sh actually invokes**, never from a walk for manifests
/// and never from a list of names. A package earns entry only while some `cargo test` line names
/// its manifest; delete that stage and citations to it go unbound again, which is correct — a
/// test nothing runs cannot carry a row's claim. A filesystem walk would instead admit every
/// nested package whether or not anything executes it, which is the weakening this avoids.
fn ci_manifest_packages(check_sh: &str, root: &Path) -> BTreeSet<String> {
    let mut packages = BTreeSet::new();
    for statement in check_sh.split("run_stage ") {
        if !statement.contains("cargo test") {
            continue;
        }
        let Some((_, rest)) = statement.split_once("--manifest-path") else {
            continue;
        };
        let Some(relative) = rest.split_whitespace().next() else {
            continue;
        };
        if !relative.ends_with("Cargo.toml") {
            continue;
        }
        let Ok(manifest) = fs::read_to_string(root.join(relative)) else {
            continue;
        };
        if let Some(name) = package_name(&manifest) {
            packages.insert(name);
        }
    }
    packages
}

/// Resolve the root manifest's `members` globs against the tree.
fn member_dirs(root: &Path) -> Vec<String> {
    let manifest = read(root, "Cargo.toml");
    let patterns = workspace_member_patterns(&manifest)
        .expect("the root Cargo.toml must declare a non-empty [workspace] members array");
    let mut dirs = BTreeSet::new();
    for pattern in patterns {
        match pattern.strip_suffix("/*") {
            Some(prefix) => {
                let Ok(entries) = fs::read_dir(root.join(prefix)) else {
                    continue;
                };
                for entry in entries.flatten() {
                    if entry.path().is_dir() {
                        let name = entry.file_name().to_string_lossy().into_owned();
                        dirs.insert(format!("{prefix}/{name}"));
                    }
                }
            }
            None => {
                if root.join(&pattern).is_dir() {
                    dirs.insert(pattern);
                }
            }
        }
    }
    dirs.into_iter().collect()
}

/// Walk a member's source tree.
///
/// **A node this cannot read is a refusal, never a skip.** A guard that quietly drops a file
/// it could not parse has a hole in the shape of the next instance: the dropped file is
/// exactly the one nobody is looking at. The only silent case left is a directory that does
/// not exist, which is not a member without `tests/` failing to be read — it is a member
/// without `tests/`.
///
/// **Symlinks are not followed.** `path.is_dir()` resolves them, so a symlinked cycle inside
/// a member would recurse until the stack ran out. Cargo does not compile through a
/// directory symlink either, so refusing to descend one costs nothing and removes the only
/// way this walk can fail to terminate.
fn collect_rs(dir: &Path, root: &Path, out: &mut BTreeMap<String, String>) {
    let entries = match fs::read_dir(dir) {
        Ok(entries) => entries,
        // A member with no `src/` or no `tests/` is ordinary; anything else is not.
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return,
        Err(error) => fixture_panic!("scan: {} could not be walked: {error}", dir.display()),
    };
    for entry in entries {
        let entry = entry.unwrap_or_else(|error| {
            fixture_panic!(
                "scan: an entry of {} could not be read: {error}",
                dir.display()
            )
        });
        let kind = entry.file_type().unwrap_or_else(|error| {
            fixture_panic!(
                "scan: {:?} has no readable file type: {error}",
                entry.path()
            )
        });
        if kind.is_symlink() {
            continue;
        }
        let path = entry.path();
        if kind.is_dir() {
            collect_rs(&path, root, out);
            continue;
        }
        if !path.extension().is_some_and(|ext| ext == "rs") {
            continue;
        }
        let text = fs::read_to_string(&path).unwrap_or_else(|error| {
            fixture_panic!(
                "scan: {} is a Rust source file this scan could not read ({error}). A file \
                 dropped here is a file the pin-reach scan never judges — refuse rather than \
                 narrow the scope silently.",
                path.display()
            )
        });
        let relative = path
            .strip_prefix(root)
            .expect("a scanned path lies under the repository")
            .to_string_lossy()
            .replace('\\', "/");
        out.insert(relative, text);
    }
}

/// The pin-reaching subset of `surfaces`. One function, so a planted surface is judged by
/// exactly the filter the real derivation uses.
fn pin_reaching_surfaces(
    surfaces: &BTreeMap<String, String>,
    excluded: &BTreeSet<String>,
) -> BTreeSet<String> {
    surfaces
        .iter()
        .filter(|(path, text)| !excluded.contains(*path) && reaches_the_pinned_reference(text))
        .map(|(path, _)| path.clone())
        .collect()
}

fn derive(root: &Path) -> Derivation {
    let members = member_dirs(root);

    let mut surfaces = BTreeMap::new();
    for member in &members {
        for sub in ["src", "tests"] {
            collect_rs(&root.join(member).join(sub), root, &mut surfaces);
        }
    }

    let excluded: BTreeSet<String> = PIN_REACH_SCAN_EXCLUSIONS
        .iter()
        .map(|(path, _)| (*path).to_string())
        .collect();
    let pin_reaching = pin_reaching_surfaces(&surfaces, &excluded);

    // Every lane script, read by directory listing rather than by any list of names. The
    // Reference-vs-Reference producer lives under scripts/tribunal while the product lanes
    // live under scripts/e2e, so both roots are part of the derived population. A file this
    // cannot read is a refusal: a dropped lane is exactly the lane nobody is looking at.
    let mut lanes = BTreeMap::new();
    let mut lane_paths = Vec::new();
    for lane_root in ["scripts/e2e", "scripts/tribunal"] {
        lane_paths.extend(
            fs::read_dir(root.join(lane_root))
                .unwrap_or_else(|error| fixture_panic!("{lane_root} must be readable: {error}"))
                .flatten()
                .map(|entry| entry.path())
                .filter(|path| path.extension().is_some_and(|ext| ext == "sh")),
        );
    }
    lane_paths.sort();
    for path in lane_paths {
        let text = fs::read_to_string(&path).unwrap_or_else(|error| {
            fixture_panic!("scan: lane {} could not be read: {error}", path.display())
        });
        let relative = path
            .strip_prefix(root)
            .expect("a lane script lies under the repository")
            .to_string_lossy()
            .replace('\\', "/");
        lanes.insert(relative, text);
    }

    let mut jobs = Vec::new();
    let mut workflow_text = String::new();
    let workflows = root.join(".github/workflows");
    let mut names: Vec<PathBuf> = fs::read_dir(&workflows)
        .expect(".github/workflows must be readable")
        .flatten()
        .map(|entry| entry.path())
        .filter(|path| {
            path.extension()
                .is_some_and(|ext| ext == "yml" || ext == "yaml")
        })
        .collect();
    names.sort();
    for path in names {
        let name = path
            .file_name()
            .map(|name| name.to_string_lossy().into_owned())
            .unwrap_or_default();
        // NOT `unwrap_or_default()`. A workflow read as the empty string contributes no
        // jobs, so an unreadable `ci.yml` would look exactly like a CI that runs nothing —
        // and "runs nothing" is a state this guard reports rather than a state it may
        // silently assume.
        let text = fs::read_to_string(&path).unwrap_or_else(|error| {
            fixture_panic!(
                "scan: workflow {} could not be read: {error}",
                path.display()
            )
        });
        workflow_text.push_str(&text);
        workflow_text.push('\n');
        jobs.extend(ci_jobs(&name, &text));
    }

    let check_sh = read(root, "scripts/check.sh");
    let check_sh_workspace = check_sh_reaches_workspace(&check_sh);
    let ci_manifest_packages = ci_manifest_packages(&check_sh, root);
    let e2e_keys = e2e_scenario_keys(&read(root, "scripts/evidence.py"));

    // The tracker decides terminal state; coverage rows never declare it.
    //
    // A line this reader cannot resolve is TYPED INCONCLUSIVE, not skipped. The distinction
    // is not hypothetical: the first version of `record_field` decoded while *skipping*, so
    // it refused on the `§` and `—` in a bead's prose, recovered by advancing one byte, and
    // walked into the string — silently dropping 292 records. Every coverage row naming one
    // of those beads then read as an orphan. Skipping made a reader defect look like a
    // tracker defect; refusing makes it look like what it is.
    let mut status = BTreeMap::new();
    let mut unreadable: Vec<usize> = Vec::new();
    for (number, line) in read(root, ".beads/issues.jsonl").lines().enumerate() {
        if line.trim().is_empty() {
            continue;
        }
        match (record_field(line, "id"), record_field(line, "status")) {
            (Some(Field::Text(id)), Some(Field::Text(state))) => {
                status.insert(id, state);
            }
            _ => unreadable.push(number + 1),
        }
    }
    assert!(
        unreadable.is_empty(),
        "scan: .beads/issues.jsonl lines {unreadable:?} yielded no id/status pair. A tracker \
         record this reader cannot read is a refusal, never a bead that does not exist — \
         dropping it silently would report every coverage row naming it as an orphan."
    );
    assert!(
        !status.is_empty(),
        "scan: the tracker reader resolved no issues at all — a broken reader, not an empty tracker"
    );

    // Every test cargo compiles and never runs, keyed by the attribute rather than the token.
    let ignored: BTreeSet<(String, String)> = surfaces
        .iter()
        .flat_map(|(path, text)| {
            ignored_tests(text)
                .into_iter()
                .map(|(name, _reason)| (path.clone(), name))
        })
        .collect();

    // `cargo-test:<stem>` names an integration target; cargo binds a target's name to its
    // file stem under `tests/`, so unlike the e2e scenario convention this binding is the
    // build system's, not a local habit.
    //
    // **Only what cargo auto-discovers.** The previous version of this map took every `.rs`
    // whose path contained `/tests/`, which ingested the three `tests/common/mod.rs` modules
    // as well — all three claiming the stem `mod`, last insert winning, the other two gone in
    // silence. That key denoted no cargo target at all and collided three ways, at
    // `29852ec1`; no row cited it, so it produced no wrong answer *yet*. Restricting to
    // top-level `tests/*.rs` under a declared member drops exactly that key and moves no
    // terminal row's resolved surface set — measured before the change, not assumed.
    let mut packages: BTreeMap<String, String> = BTreeMap::new();
    let mut preconditions: Vec<(String, String)> = Vec::new();
    for member in &members {
        let manifest = read(root, &format!("{member}/Cargo.toml"));
        let name = package_name(&manifest).unwrap_or_else(|| {
            fixture_panic!(
                "scan: {member}/Cargo.toml declares no package name this reader can find"
            )
        });
        for reason in autodiscovery_overrides(&manifest) {
            preconditions.push((format!("{member}/Cargo.toml"), reason.to_string()));
        }
        if let Ok(entries) = fs::read_dir(root.join(member).join("tests")) {
            for entry in entries.flatten() {
                if entry.path().is_dir() && entry.path().join("main.rs").is_file() {
                    preconditions.push((
                        format!(
                            "{member}/tests/{}/main.rs",
                            entry.file_name().to_string_lossy()
                        ),
                        "is a directory-style integration target this layout rule does not model"
                            .to_string(),
                    ));
                }
            }
        }
        packages.insert(member.clone(), name.clone());
    }

    let mut targets: BTreeMap<(String, String), String> = BTreeMap::new();
    for path in surfaces.keys() {
        let Some((member, file)) = path.rsplit_once("/tests/") else {
            continue;
        };
        if file.contains('/') || !members.iter().any(|m| m == member) {
            continue;
        }
        let Some(stem) = file.strip_suffix(".rs") else {
            continue;
        };
        let Some(package) = packages.get(member) else {
            continue;
        };
        if let Some(previous) = targets.insert((package.clone(), stem.to_string()), path.clone()) {
            preconditions.push((
                path.clone(),
                format!(
                    "shares its package and file stem with {previous}, so `cargo-test:<package>::<stem>` has stopped \
                     denoting one target — a key used as an identity without injectivity"
                ),
            ));
        }
    }
    // A target root's FILE modules compile into the same test binary, and libtest names their
    // tests `<module>::<fn>`. Resolved by rustc's rule for a crate root: relative to the root
    // file's directory, through `#[path]` when present, else `<name>.rs` or `<name>/mod.rs`.
    // Before this, the sixteen `#[path]` children of `crates/fln-checker/tests/admit.rs` were
    // invisible, and seven terminal rows citing `admit::<module>::<fn>` were reported unbound
    // for naming functions `cargo test --test admit -- --exact` runs. A declaration this cannot
    // resolve (a `..` path, a missing file) stays unindexed, so it fails loud, never silent.
    // Modules nest: `source_module_artifacts.rs` declares `classes`, whose file declares
    // `executable`, and libtest runs `classes::executable::<fn>`.
    let target_modules: BTreeMap<(String, String), BTreeMap<String, String>> = targets
        .iter()
        .map(|(key, path)| (key.clone(), nested_file_modules(path, &surfaces)))
        .filter(|(_, modules)| !modules.is_empty())
        .collect();
    let target_tests: BTreeMap<(String, String), BTreeSet<String>> = targets
        .iter()
        .map(|(key, path)| {
            let mut names: BTreeSet<String> = test_functions(&surfaces[path]).into_iter().collect();
            for (module, file) in target_modules.get(key).into_iter().flatten() {
                names.extend(
                    test_functions(&surfaces[file])
                        .into_iter()
                        .map(|function| format!("{module}::{function}")),
                );
            }
            (key.clone(), names)
        })
        .collect();
    let mut by_stem: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for ((_package, stem), path) in &targets {
        by_stem.entry(stem.clone()).or_default().push(path.clone());
    }

    // The lib half: a `src/*.rs`'s unit tests compile into the crate's ONE lib target, so the
    // file is not a selectable unit at all. Keyed by package because that is what `-p` takes.
    let mut lib_tests: BTreeMap<String, BTreeSet<(String, String)>> = BTreeMap::new();
    let mut lib_prefixes = BTreeMap::new();
    let mut cfg_gated: BTreeSet<(String, String, String)> = BTreeSet::new();
    let mut cfg_gated_modules: BTreeSet<(String, String, String)> = BTreeSet::new();
    for member in &members {
        let manifest = read(root, &format!("{member}/Cargo.toml"));
        let name = &packages[member];
        let prefixes = library_module_prefixes(member, &surfaces, &mut preconditions);
        lib_prefixes.extend(
            prefixes
                .iter()
                .map(|(path, prefix)| ((name.clone(), path.clone()), prefix.clone())),
        );

        // A `#[cfg(feature = "…")]` on a `mod` declaration removes that module — and every
        // `#[test]` inside it — from a default `cargo test`, with no `#[ignore]` anywhere.
        // Gathered in its own pass because the gate is declared in the **parent** file:
        // `lib.rs` carries the attribute, `poison.rs` carries the tests.
        let features_off = features_off_by_default(&manifest);
        let mut gated_roots: BTreeSet<String> = BTreeSet::new();
        for (path, prefix) in &prefixes {
            let text = &surfaces[path];
            for attribute in unmodelled_feature_cfgs(text) {
                preconditions.push((
                    path.clone(),
                    format!(
                        "carries {attribute:?}, a feature `#[cfg]` shape this scan does not \
                          decide, so a module it gates would look live"
                    ),
                ));
            }
            for (feature, module) in feature_gated_modules(text) {
                if !features_off.contains(&feature) {
                    continue;
                }
                let path = if prefix.is_empty() {
                    module
                } else {
                    format!("{prefix}::{module}")
                };
                cfg_gated_modules.insert((name.clone(), feature, path.clone()));
                gated_roots.insert(path);
            }
        }

        for (path, prefix) in &prefixes {
            let text = &surfaces[path];
            let gated = gated_roots
                .iter()
                .any(|root| prefix == root || prefix.starts_with(&format!("{root}::")));
            for function in test_functions(text) {
                if gated {
                    cfg_gated.insert((name.clone(), prefix.clone(), function.clone()));
                }
                lib_tests
                    .entry(name.clone())
                    .or_default()
                    .insert((prefix.clone(), function));
            }
        }
    }
    preconditions.sort();
    preconditions.dedup();

    let mut rows = Vec::new();
    for (number, line) in read(root, "ci/VERIFICATION_MANIFEST.jsonl")
        .lines()
        .enumerate()
    {
        if line.trim().is_empty() {
            continue;
        }
        let Some(Field::Text(bead)) = record_field(line, "bead") else {
            continue; // the adoption header and the scenario rows carry no bead
        };
        let (Some(Field::Text(skip)), Some(Field::List(artifacts)), Some(Field::List(scenarios))) = (
            record_field(line, "skip"),
            record_field(line, "artifacts"),
            record_field(line, "scenarios"),
        ) else {
            fixture_panic!(
                "scan: coverage row {} for {bead:?} did not yield skip/artifacts/scenarios — a \
                 record this reader cannot read is a refusal, never a row with no evidence",
                number + 1
            );
        };
        let state = status.get(&bead).unwrap_or_else(|| {
            fixture_panic!(
                "scan: coverage row for {bead:?} names an issue the tracker does not carry"
            )
        });
        if !is_terminal(state, &skip) {
            continue;
        }
        let mut cited = BTreeSet::new();
        let mut coarse = BTreeSet::new();
        let mut fine = Vec::new();
        for artifact in &artifacts {
            if artifact.starts_with("test:") {
                fine.push(artifact.clone());
                // **A function-granular citation still names a surface, and every OTHER
                // population resolves surfaces.** Migrating a row off a file citation must not
                // make it vanish from a neighbouring guard: `franken_lean-2jht` rests on a
                // pin-dependent rig, and when its `reference_differential.rs` citation was
                // replaced by a `test:` one the CI-execution join reported the row as REPAIRED
                // — a granularity fix silently shrinking the pin-dependence population by
                // making its referent unresolvable. Measured, by that guard, on this change.
                // So resolve the citation back to the file it names and feed `cited` too.
                if let Some((package, target, path)) = test_function_citation(artifact) {
                    if target == "lib" {
                        // The lib flavour names a module path; map it back to the source file
                        // whose layout prefix it begins with, longest prefix winning so
                        // `foo::bar` prefers `foo/bar.rs` over `foo.rs`.
                        let mut best: Option<(usize, String)> = None;
                        for ((name, candidate), prefix) in &lib_prefixes {
                            if name != package {
                                continue;
                            }
                            if prefix.is_empty() || path.starts_with(&format!("{prefix}::")) {
                                let score = prefix.len();
                                if best.as_ref().is_none_or(|(best, _)| *best < score) {
                                    best = Some((score, candidate.clone()));
                                }
                            }
                        }
                        if let Some((_, path)) = best {
                            cited.insert(path);
                        }
                    } else if let Some(path) =
                        targets.get(&(package.to_string(), target.to_string()))
                    {
                        cited.insert(path.clone());
                    }
                }
                continue;
            }
            if surfaces.contains_key(artifact) {
                cited.insert(artifact.clone());
                // Shape A: the cited file IS an integration target. Shape B: it is a
                // `src/*.rs` whose unit tests are a fraction of a shared lib target. Shape C —
                // a source file with no tests at all — is an implementation reference, a
                // different claim, and is deliberately NOT folded in.
                let is_target = targets.values().any(|path| path == artifact);
                let has_unit_tests =
                    artifact.contains("/src/") && !test_functions(&surfaces[artifact]).is_empty();
                if is_target || has_unit_tests {
                    coarse.insert(artifact.clone());
                }
            } else if let Some(stem) = artifact.strip_prefix("cargo-test:")
                && let Some(paths) = by_stem.get(stem)
                && paths.len() == 1
            {
                let path = &paths[0];
                cited.insert(path.clone());
                coarse.insert(path.clone());
            }
        }
        rows.push(TerminalRow {
            bead,
            surfaces: cited,
            scenarios,
            coarse,
            fine,
        });
    }

    Derivation {
        members,
        surfaces,
        excluded,
        pin_reaching,
        jobs,
        check_sh_workspace,
        ci_manifest_packages,
        check_sh,
        own_source: read(root, "crates/fln-conformance/tests/ci_execution_join.rs"),
        rows,
        e2e_keys,
        lanes,
        workflow_text,
        pin_module: read(root, "crates/fln-conformance/src/pin.rs"),
        ignored,
        cfg_gated,
        cfg_gated_modules,
        targets,
        target_tests,
        target_modules,
        lib_tests,
        lib_prefixes,
        packages,
        granularity_preconditions: preconditions,
    }
}

/// Every `#[ignore]`d test is declared with the mechanism that compensates for it, and the
/// declaration can only shrink. Findings are prefixed so a mutant can assert *which* fired.
fn judge_ignored(d: &Derivation, allowance: &[(&str, &str, &str)], ceiling: usize) -> Vec<String> {
    let mut findings = Vec::new();

    // Zero is a broken scan, not a repaired tree: the attribute cannot stop existing while
    // the corpus lane, the mutant campaign and the calibration runs all still carry it.
    if d.ignored.is_empty() {
        findings.push(
            "ignored-scan: no `#[ignore]`d test was found anywhere in the workspace. That is \
             the attribute scan breaking, not a tree in which every lane now runs per commit."
                .to_string(),
        );
    }

    let declared: BTreeSet<(String, String)> = allowance
        .iter()
        .map(|(surface, name, _)| ((*surface).to_string(), (*name).to_string()))
        .collect();

    let undeclared: Vec<&(String, String)> = d.ignored.difference(&declared).collect();
    if !undeclared.is_empty() {
        findings.push(format!(
            "ignored-undeclared: {undeclared:?} are `#[ignore]`d, so CI compiles them and \
             never runs them. Declare each in IGNORED_PRODUCER_ALLOWANCE with the mechanism \
             that compensates — what still fails if the thing this test would have proved \
             stops being true. If the honest answer is `nothing`, the test is not evidence \
             and no coverage row may cite its surface for that claim."
        ));
    }

    let stale: Vec<&(String, String)> = declared.difference(&d.ignored).collect();
    if !stale.is_empty() {
        findings.push(format!(
            "ignored-stale: {stale:?} are declared in IGNORED_PRODUCER_ALLOWANCE but are no \
             longer `#[ignore]`d (or were renamed). This is the good direction: delete those \
             entries and lower IGNORED_PRODUCER_CEILING to {} in the same commit.",
            d.ignored.len()
        ));
    }

    if allowance.len() != ceiling {
        findings.push(format!(
            "ignored-ceiling: IGNORED_PRODUCER_ALLOWANCE holds {} entries against a ceiling \
             of {ceiling}. Equality, so a shrink must lower it and the headroom a repair \
             earns cannot be spent admitting the next unexamined `#[ignore]`.",
            allowance.len()
        ));
    }

    for (surface, name, mechanism) in allowance {
        if mechanism.trim().is_empty() {
            findings.push(format!(
                "ignored-vacuous: {surface}::{name} is declared with an empty compensating \
                 mechanism, which is a declaration that says nothing."
            ));
        }
    }

    findings
}

/// Every terminal row states its evidence at the granularity that runs, or is declared — and
/// the declaration can only shrink.
///
/// Findings are prefixed `granularity-…` so the campaign asserts *which* one fired. A campaign
/// scoring "something went red" credits a mutant to an assertion that had stopped testing what
/// it names (`fln-mandated-mutant-join-unwatched-uagk`).
fn judge_granularity(d: &Derivation, allowance: &[&str], ceiling: usize) -> Vec<String> {
    let mut findings = Vec::new();

    // --- the scan must refuse rather than report a clean tree ---------------
    if d.targets.is_empty() {
        findings.push(
            "granularity-scan: no integration-test target was found in any member. Cargo \
             auto-discovers one per top-level `tests/*.rs` and this workspace has 75 — zero is \
             the layout rule breaking, not a workspace that stopped testing."
                .to_string(),
        );
    }
    if d.lib_tests.is_empty() {
        findings.push(
            "granularity-scan: no package declares a single lib unit test. That is the \
             `#[test]` attribute scan breaking, not a workspace whose crates test nothing."
                .to_string(),
        );
    }

    // --- the derivation's own preconditions, in the loud direction ----------
    //
    // The mirror of `bkw6`. It counted `[[bench]]` sections and reported a false clean because
    // cargo auto-discovered the rest; here auto-discovery IS the whole rule, so what silently
    // breaks this scan is an override APPEARING. Refuse rather than under-count.
    for (where_, reason) in &d.granularity_preconditions {
        findings.push(format!(
            "granularity-derivation: {where_} {reason}. The population below is derived from \
             the LAYOUT, which is exact only while nothing overrides it. Model the override or \
             the count is low — and a low count reads as a repair."
        ));
    }

    // --- the finding must not be vacuous ------------------------------------
    let fanout: usize = d
        .rows
        .iter()
        .flat_map(|row| row.coarse.iter())
        .map(|surface| match surface.rsplit_once("/tests/") {
            Some((member, file)) => {
                let package = d.packages.get(member).map(String::as_str).unwrap_or(member);
                file.strip_suffix(".rs")
                    .and_then(|stem| d.target_tests.get(&(package.to_string(), stem.to_string())))
                    .map_or(0, BTreeSet::len)
            }
            None => d
                .packages
                .iter()
                .find(|(member, _)| surface.starts_with(&format!("{member}/src/")))
                .and_then(|(member, package)| {
                    let prefix = d.lib_prefixes.get(&(package.clone(), surface.clone()))?;
                    let _ = member;
                    Some(
                        d.lib_tests
                            .get(package)?
                            .iter()
                            .filter(|(p, _)| p == prefix)
                            .count(),
                    )
                })
                .unwrap_or(0),
        })
        .sum();
    if fanout < FILE_GRANULAR_FANOUT_FLOOR {
        findings.push(format!(
            "granularity-fanout: {fanout} test functions live behind the cited surfaces, below \
             the floor of {FILE_GRANULAR_FANOUT_FLOOR}. Either the `#[test]` scan has broken, \
             or the population has become one where naming a file and naming a function mean \
             the same thing — in which case this check measures nothing and should be retired \
             deliberately, not passed silently."
        ));
    }

    // --- the population, bound by cardinality in both directions ------------
    //
    // A row stays in while it carries ANY coarse citation, even beside a precise one. Letting
    // one `test:` citation excuse a row that still cites a bare file is an exit that costs
    // nothing and proves nothing. Migration means REPLACING the coarse citation.
    let measured: BTreeSet<String> = d
        .rows
        .iter()
        .filter(|row| !row.coarse.is_empty())
        .map(|row| row.bead.clone())
        .collect();
    let declared: BTreeSet<String> = allowance.iter().map(|id| (*id).to_string()).collect();

    let grew: Vec<&String> = measured.difference(&declared).collect();
    if !grew.is_empty() {
        findings.push(format!(
            "granularity-grew: {grew:?} are terminal `complete` rows whose evidence names a \
             FILE. Cargo compiles a target; libtest runs a FUNCTION. So the row cannot say \
             which test carries its claim, and a run in which that test was `#[ignore]`d, \
             filtered out by `--skip`, or returned early is indistinguishable from one in which \
             it ran. A `src/*.rs` citation is worse still: no cargo invocation runs one source \
             file's tests, the narrowest unit being `-p <pkg> --lib`. Cite the function — \
             `test:<pkg>::<target>::<path>` or `test:<pkg>::lib::<module::path::fn>`, which is \
             exactly what a `cargo test … -- --exact` invocation runs. Declaring it here needs \
             FILE_GRANULAR_EVIDENCE_CEILING raised, which is a debt, not a fix."
        ));
    }

    let shrank: Vec<&String> = declared.difference(&measured).collect();
    if !shrank.is_empty() {
        findings.push(format!(
            "granularity-shrank: {shrank:?} are declared in FILE_GRANULAR_EVIDENCE_ALLOWANCE \
             but are no longer measured. This is the good direction and the edit is mechanical: \
             delete exactly those ids and lower FILE_GRANULAR_EVIDENCE_CEILING to {} in the \
             same commit.",
            measured.len()
        ));
    }

    if allowance.len() != ceiling {
        findings.push(format!(
            "granularity-ceiling: FILE_GRANULAR_EVIDENCE_ALLOWANCE holds {} ids against a \
             ceiling of {ceiling}. Equality, so the headroom a migration earns cannot be spent \
             admitting the next file-granular row.",
            allowance.len()
        ));
    }

    // --- the migration path must DENOTE -------------------------------------
    //
    // Without this the new kind is a free exit: write `test:a::b::c` naming a function that
    // does not exist and the row leaves the count while proving strictly LESS than the file
    // path it replaced. That is `fln-0rxm`'s shape — a citation that denotes nothing —
    // reproduced inside the repair for its neighbour.
    for row in &d.rows {
        for artifact in &row.fine {
            let Some((package, target, path)) = test_function_citation(artifact) else {
                findings.push(format!(
                    "granularity-unbound: terminal row {} cites {artifact:?}, which is not a \
                     well-formed `test:<pkg>::<target>::<path>` citation. A malformed one is a \
                     finding, never an artifact of another kind — or a typo is a way out.",
                    row.bead
                ));
                continue;
            };
            let outside_but_run = d.ci_manifest_packages.contains(package);
            if !d.packages.values().any(|name| name == package) && !outside_but_run {
                findings.push(format!(
                    "granularity-unbound: terminal row {} cites {artifact:?}, but no workspace \
                     member declares the package name {package:?}, and no `scripts/check.sh` \
                     stage runs `cargo test --manifest-path` against a manifest declaring it. \
                     A package nothing builds and nothing runs cannot carry this row's claim.",
                    row.bead
                ));
                continue;
            }
            if outside_but_run {
                // Outside the root workspace, so the layout maps below (targets, lib_tests)
                // never walked it and cannot resolve the function. Admission stops at the
                // package: check.sh runs its tests, which is what the row needs, and claiming
                // to have resolved the FUNCTION here would be a green taken from a walk that
                // never happened.
                continue;
            }
            if target == "lib" {
                // The lib half of the ignore join. No lib unit test is `#[ignore]`d today, so
                // this branch has no live instance and is exercised by a planted one — an
                // unfalsifiable half is `bkw6`'s empty referent, and a population with no
                // members is exactly where the next instance lands.
                let ignored_here = d.ignored.iter().any(|(surface, function)| {
                    path.ends_with(function.as_str())
                        && d.lib_prefixes
                            .get(&(package.to_string(), surface.clone()))
                            .is_some_and(|prefix| {
                                prefix.is_empty() || path.starts_with(&format!("{prefix}::"))
                            })
                });
                if ignored_here {
                    findings.push(format!(
                        "granularity-ignored: terminal row {} cites {artifact:?}, and that \
                         function carries `#[ignore]`. Cargo compiles it; libtest never runs \
                         it. The row now rests on ONE test, and that test is one CI does not \
                         execute — see IGNORED_PRODUCER_ALLOWANCE, which declares it.",
                        row.bead
                    ));
                }
                // `#[ignore]`'s harsher sibling, and the half residue item 4 called undecidable.
                // A gated function is not in the binary at all, so the `--exact` filter this
                // citation names matches nothing and libtest exits 0 — the row rests on a
                // command that cannot fail.
                let cfg_gated_here = d.cfg_gated.iter().any(|(owner, prefix, function)| {
                    owner == package
                        && path.ends_with(function.as_str())
                        && (prefix.is_empty() || path.starts_with(prefix.as_str()))
                });
                if cfg_gated_here {
                    findings.push(format!(
                        "granularity-cfg-gated: terminal row {} cites {artifact:?}, and that \
                         function lives in a module gated behind a feature no default \
                         `cargo test` turns on. Cargo does not compile it, so unlike an \
                         `#[ignore]`d test it cannot even be reached with `--ignored`; the \
                         citation names a filter that matches nothing and exits 0. See \
                         FEATURE_GATED_MODULES, which declares the gate.",
                        row.bead
                    ));
                }
                let known = d.lib_tests.get(package);
                // The module path prefix is a NECESSARY condition, not a sufficient one:
                // inner `mod tests { … }` nesting appends components the file layout cannot
                // give. Resolving by function name alone would be unsound — measured, two of
                // 33 packages have ambiguous unit-test names — so both halves are required.
                let resolves = known.is_some_and(|tests| {
                    tests.iter().any(|(prefix, function)| {
                        path.ends_with(function)
                            && (prefix.is_empty() || path.starts_with(prefix.as_str()))
                    })
                });
                if !resolves {
                    findings.push(format!(
                        "granularity-unbound: terminal row {} cites {artifact:?}, but package \
                         {package:?} declares no `#[test]` function whose name ends {path:?} at \
                         a module path the file layout can produce. The citation names a \
                         `--exact` filter that would match nothing, and a libtest filter \
                         matching nothing exits 0 (`fln-mandated-mutant-join-unwatched-uagk`).",
                        row.bead
                    ));
                }
                continue;
            }
            let Some(target_path) = d.targets.get(&(package.to_string(), target.to_string()))
            else {
                findings.push(format!(
                    "granularity-unbound: terminal row {} cites {artifact:?}, but no \
                     integration-test target named {target:?} in package {package:?} exists in this workspace.",
                    row.bead
                ));
                continue;
            };
            // A `<module>::<fn>` citation into a file module carries its `#[ignore]` in THAT
            // file, never in the target root, so the join must look there.
            let (surface, function) = path
                .rsplit_once("::")
                .and_then(|(module, function)| {
                    let modules = d
                        .target_modules
                        .get(&(package.to_string(), target.to_string()))?;
                    Some((modules.get(module)?.clone(), function.to_string()))
                })
                .unwrap_or_else(|| (target_path.clone(), path.to_string()));
            if !d.target_tests[&(package.to_string(), target.to_string())].contains(path) {
                findings.push(format!(
                    "granularity-unbound: terminal row {} cites {artifact:?}, but {target:?} \
                     declares no `#[test] fn {path}`.",
                    row.bead
                ));
            } else if d.ignored.contains(&(surface, function)) {
                findings.push(format!(
                    "granularity-ignored: terminal row {} cites {artifact:?}, and that function \
                     carries `#[ignore]`. Cargo compiles it; libtest never runs it. The row now \
                     rests on ONE test, and that test is one CI does not execute — see \
                     IGNORED_PRODUCER_ALLOWANCE, which declares it. Migrating a row to this \
                     citation would delete it from FILE_GRANULAR_EVIDENCE_ALLOWANCE and lower \
                     the ceiling, recording a REPAIR for a row that now rests on nothing that \
                     runs. Cite a test CI executes, or leave the row file-granular and say why.",
                    row.bead
                ));
            }
        }
    }

    // --- the join to the ignored-producer set, in both citation shapes ------
    //
    // **The premise this guard's own residue item 4 rested on was retired by its own repair.**
    // That item read: "Artifact citations are file-granular, so the manifest cannot express
    // which test a row rests on and this guard cannot check it." True when written, and false
    // from `f24b6670`, which added `test:<pkg>::<target>::<path>` — the manifest can now name
    // one function, and the first thing it can name is an `#[ignore]`d one. The two facts sat
    // in THIS FILE, forty lines apart: `IGNORED_PRODUCER_ALLOWANCE` names five tests CI
    // compiles and never runs, `judge_granularity` resolved a citation against the function
    // list without consulting it. That is item 7's join, inside one artifact, in the guard
    // written about item 7 — `fln-history-rewrite-evidence-anchor-reachability-vdi4`'s row was
    // caught by this same guard for the same shape.
    //
    // Measured green at `5f7e44ad`: all four mutants below failed and the other 44 tests
    // passed, so a row citing an ignored function left the population as a REPAIR and lowered
    // the ceiling.
    //
    // Ten terminal rows cite one of the four ignored-producer surfaces and **all ten** are
    // declared in `FILE_GRANULAR_EVIDENCE_ALLOWANCE`, so every one is queued for the migration
    // that opens this.
    //
    // THAT SENTENCE IS TRUE, AND THIS COMMENT ONCE SAID IT WAS NOT. The retraction is worth more
    // than the census, so it is recorded here rather than in a commit message nobody re-reads.
    // Deriving the population by matching artifact strings against the four surface PATHS gives
    // NINE, and on that basis the sentence was rewritten to say it had counted citations and
    // called them rows. It had not. The tenth row is `franken_lean-sxsk`, which cites
    // `cargo-test:kernel_replay` — the legacy stem kind, resolved to a surface path by the same
    // `else if` in the derivation that handles the direct form. A scan that matches only the
    // direct form cannot see it, so the scan returned less and the shortfall read as a defect in
    // the prose. **A search returning fewer is evidence about the search until the search is
    // known to be capable of finding the thing** — the same rule that inverted the governed-set
    // answer in AGENTS.md's Build Gate section, arriving here as a near-miss correction of a
    // correct sentence.
    //
    // What caught it was not re-reading: it was this census being bound to a DERIVATION that
    // models the stem kind. The guard failed on its first run naming `franken_lean-sxsk`, which
    // is exactly what a bound number is for and exactly what careful prose had not done.
    //
    // The two units are genuinely different and both are kept, because that difference is what
    // made the wrong reading plausible: `franken_lean-kxbj` cites two surfaces, so eleven
    // (row, surface) citations sit across ten rows. `all-rows-declared` is stated over ROWS
    // because the allowance holds bead ids and can hold at most one entry per row.
    // `the_ignored_producer_citation_census_matches_the_measured_population` fails in BOTH
    // directions when any field moves without the population, or the population without it:
    //
    // ignored-producer-citation-census: surfaces=23 rows=13 citations=14 all-rows-declared=true
    //
    // `surfaces` rose 21 -> 23 with the declarations of
    // crates/fln-wasm/tests/offline_capsule_qualification.rs and
    // crates/fln/tests/independent_checker_publication_paths.rs (2026-12-21). `rows` and
    // `citations` are unmoved: no terminal row cites either surface.
    //
    // `surfaces` rose 19 -> 21 with the declarations of `crates/fln-admission/tests/pg1_phase_profile.rs`
    // and `crates/fln-wasm/tests/verify_capsule.rs` (2026-12-04; `pin_syntax_frontier.rs` was already
    // a declared surface). `rows` and `citations` are unmoved because `fln-kfdr` was migrated off the
    // ignored-only `pg1_phase_profile.rs` file citation onto per-commit `fln-checker` functions.
    //
    // `surfaces` rose 15 -> 16 with the declaration of the String extern probe differential in
    // crates/fln-cli/tests/string_extern_probes.rs (2026-10-26). `rows` and `citations` are
    // unmoved: no terminal row cites that surface.
    //
    // `surfaces` rose 13 -> 15 with the declarations of the pin syntax corpus's pinned lane in
    // crates/fln-syntax/tests/pin_syntax_corpus.rs and its frontier A in
    // crates/fln-parse/tests/pin_syntax_frontier.rs (2026-10-08). `rows` and `citations` are
    // unmoved: no terminal row cites either surface.
    //
    // `surfaces` rose 12 -> 13 with the declaration of the corpus demand measurement in
    // crates/fln-olean/tests/ir_demand.rs (2026-10-07). `rows` and `citations` are unmoved:
    // no terminal row cites that surface.
    //
    // `surfaces` rose 11 -> 12 with the declaration of the whole-pin `.ir` differential in
    // crates/fln-olean/tests/ir.rs (2026-10-07). `rows` and `citations` are unmoved: no
    // terminal row cites that surface.
    //
    // `surfaces` rose 5 -> 6 with the declaration of `check_olean_continue_resolves_imports_across_roots`
    // (crates/fln-cli/tests/cli_personalities_and_verbs.rs), declared 2026-09-27.
    //
    // `surfaces` rose 6 -> 7 with the declaration of the three `fln-fur.1` scans in
    // crates/fln-olean/tests/pinned_header_scan.rs (2026-10-05). `rows` and `citations` are
    // unmoved: no terminal row cites that surface.
    //
    // `surfaces` rose 7 -> 8 with the declaration of `franken_lean-z8j.1.14`'s decoder
    // differential in crates/fln/src/lib.rs (2026-10-05). `rows` rose 7 -> 13 and `citations`
    // 8 -> 14 with it: six terminal rows cite crates/fln/src/lib.rs at file granularity. All
    // six were already in FILE_GRANULAR_EVIDENCE_ALLOWANCE, so `all-rows-declared` holds.
    //
    // `rows` and `citations` fell 10 -> 7 and 11 -> 8 when `fln-7odd`, `fln-corpus-thread-matrix-93te`
    // and `fln-kx3y` were migrated off file-granular citations; `surfaces` is unmoved because
    // IGNORED_PRODUCER_ALLOWANCE was not touched. That coupling is not obvious from the
    // granularity population alone — a row leaving FILE_GRANULAR_EVIDENCE_ALLOWANCE also leaves
    // this census whenever the surface it cited carries an ignored producer — and it was found
    // by this guard refusing, not by reading. Both figures move together or not at all.
    //
    // The `#[ignore]` reasons of `pinned_present_olean_kernel_differential` and
    // `present_olean_corpus_thread_matrix_compares_stream_digests` still name `fln-7odd` and
    // `93te` respectively, and those justifications are unchanged. What is no longer true, and
    // used to be stated here, is that either bead's coverage row cites the FILE: both now cite
    // named tests, which is why they left the population above.
    if d.ignored.is_empty() {
        findings.push(
            "granularity-ignored-scan: the `#[ignore]` scan found nothing, so both checks below \
             are vacuous and every citation resolves clean regardless of whether CI runs it. \
             That is the attribute scan breaking, not a tree in which every test now runs."
                .to_string(),
        );
    }

    // The coarse half, and the reason it is not redundant with the population above. A row
    // citing a FILE has always rested on that file's tests collectively, and
    // `IGNORED_PRODUCER_ALLOWANCE`'s own defence is a fraction — "2/14, 1/15, 1/10 and 1/9,
    // and no surface has every test ignored". That last clause is the load-bearing one and it
    // was a measurement transcribed into a doc comment, checked by nobody. Derived here, so
    // the day a surface's last running test is `#[ignore]`d the rows citing it say so.
    for row in &d.rows {
        for surface in &row.coarse {
            let Some(text) = d.surfaces.get(surface) else {
                continue;
            };
            let total = test_functions(text).len();
            let ignored_here = d
                .ignored
                .iter()
                .filter(|(where_, _)| where_ == surface)
                .count();
            if total > 0 && ignored_here >= total {
                findings.push(format!(
                    "granularity-hollow-surface: terminal row {} cites {surface}, whose \
                     {total} `#[test]` functions are ALL `#[ignore]`d. A file-granular citation \
                     rests on the surface's tests collectively; this surface has none that run, \
                     so the row's evidence is compiled and never executed. The fraction defence \
                     in IGNORED_PRODUCER_ALLOWANCE — no surface has every test ignored — has \
                     stopped holding here.",
                    row.bead
                ));
            }
        }
    }

    findings
}

/// The feature-gated module population matches [`FEATURE_GATED_MODULES`], in both directions.
///
/// The citation check in [`judge_granularity`] consults a **derived** set, and a derived set
/// that silently empties is the confident zero this lineage has already paid for twice
/// (`fln-cross-tree-baked-root-k60n`, `fln-bench-apparatus-empty-referent-bkw6`): every
/// citation would resolve clean and the guard would read as a tree in which nothing is gated,
/// which is indistinguishable from the truth today. Equality against a written-down list is
/// what makes a collapsed scan loud instead of reassuring.
///
/// **What this does not earn.** It binds the set of *gates*, never whether a gate should exist.
/// `poison` is gated deliberately — D8 requires the lockstep harness be compiled out of
/// releases — so the finding is never "remove the gate", only "no coverage row may rest on a
/// test inside one".
fn judge_cfg_gated(d: &Derivation, declared: &[(&str, &str, &str)]) -> Vec<String> {
    let mut findings = Vec::new();
    let declared: BTreeSet<(String, String, String)> = declared
        .iter()
        .map(|(package, feature, module)| {
            (package.to_string(), feature.to_string(), module.to_string())
        })
        .collect();
    for gate in declared.difference(&d.cfg_gated_modules) {
        findings.push(format!(
            "cfg-gated-stale: FEATURE_GATED_MODULES declares {gate:?}, which this tree no longer \
             has. Either the gate was removed — delete the row in the same commit — or the scan \
             that finds it has broken, and a broken scan is what makes every `test:` citation \
             resolve clean."
        ));
    }
    for gate in d.cfg_gated_modules.difference(&declared) {
        findings.push(format!(
            "cfg-gated-undeclared: {gate:?} is a module this workspace compiles out of a default \
             `cargo test`, and FEATURE_GATED_MODULES does not declare it. Declare it, and while \
             doing so establish that no terminal coverage row cites a test inside it."
        ));
    }
    findings
}

/// The numbered residue items in this module's own header, as they appear on the page.
///
/// **The scan region is the doc header, not the file**, and that bound is load-bearing rather
/// than tidy. `fln-8zsq` planted a mutant that gutted the site it cared about and survived,
/// because the needle also appeared elsewhere in the same file; the correction is to scope an
/// assertion to the **site** that must carry the evidence. Here the site is the module doc
/// between the residue heading and `#![forbid(unsafe_code)]`, so every guard body below —
/// including this function, which necessarily spells the marker it looks for — is outside the
/// search space by construction rather than by an exclusion someone must maintain.
fn residue_items(source: &str) -> Vec<usize> {
    let header = match source.split_once("\n#![forbid(unsafe_code)]") {
        Some((header, _)) => header,
        None => return Vec::new(),
    };
    let Some((_, list)) = header.split_once("# What could not be derived") else {
        return Vec::new();
    };
    list.lines()
        .filter_map(|line| {
            let rest = line.trim_start().strip_prefix("//!")?.trim_start();
            let (number, tail) = rest.split_once('.')?;
            if !tail.starts_with(' ') {
                return None;
            }
            number.parse::<usize>().ok()
        })
        .collect()
}

/// Is the named premise still true of this tree? `None` for an id nothing evaluates.
fn premise_holds(d: &Derivation, id: &str) -> Option<bool> {
    match id {
        // Item 2. The target set is derived from the LAYOUT, exact only while nothing
        // overrides it. `derive` already collects every override it can see; a non-empty
        // list means the derivation has stopped being exact and the item's "not modelled"
        // has become "silently under-counted".
        "layout-derived-target-set-is-exact" => Some(d.granularity_preconditions.is_empty()),
        // Item 3. A sub-mode invocation is credited with the workspace suite because the job
        // running it also runs the plain gate. A job that ran ONLY a sub-mode would be
        // over-credited — which is precisely what the item discloses, and it is derivable.
        "submode-jobs-also-invoke-the-plain-gate" => Some(d.jobs.iter().all(|job| {
            let submode = job.body.lines().any(|line| {
                line.contains("--self-test") || line.contains("--tribunal-manifest-inventory")
            });
            !submode
                || job.body.lines().any(|line| {
                    invokes_check_sh(line)
                        && !line.contains("--self-test")
                        && !line.contains("--tribunal-manifest-inventory")
                })
        })),
        // Item 5. `--skip` is read as leaving the target set whole. True while every `--skip`
        // sits on an invocation that narrows by nothing else. A `--skip` that never appears
        // is NOT a pass: the item would then name a site that no longer exists, which is the
        // transcribed-anchor rot the item's own line number is already an instance of.
        "skip-filters-names-not-targets" => {
            let sites: Vec<&str> = d
                .check_sh
                .lines()
                .map(str::trim)
                .filter(|line| line.contains("--skip"))
                .collect();
            Some(
                !sites.is_empty() && {
                    let narrowed = d.check_sh.lines().map(str::trim).any(|line| {
                        line.contains("--skip")
                            && (line.contains(" -p ")
                                || line.contains("--test ")
                                || line.contains("--manifest-path"))
                    });
                    !narrowed
                },
            )
        }
        _ => None,
    }
}

/// Every residue item names a premise, every premise still holds, and neither set can move
/// without the other.
///
/// Takes the registry and ceiling as parameters, like [`judge`] and [`judge_ignored`], so the
/// campaign can perturb a declaration without editing a `const` — and so a premise id nothing
/// evaluates is reachable as a mutant rather than only as a direct assertion.
fn judge_residue(d: &Derivation, premises: &[(usize, Premise)], ceiling: usize) -> Vec<String> {
    let mut findings = Vec::new();
    let items = residue_items(&d.own_source);

    if items.is_empty() {
        findings.push(
            "residue-scan: this module's residue list yielded no numbered items. That is the \
             doc-header reader breaking — the heading moved, or `#![forbid(unsafe_code)]` did \
             — not a guard with nothing left undisclosed. Every premise below is vacuous \
             until it is repaired."
                .to_string(),
        );
        return findings;
    }

    let declared: BTreeSet<usize> = premises.iter().map(|(item, _)| *item).collect();
    let measured: BTreeSet<usize> = items.iter().copied().collect();

    for item in measured.difference(&declared) {
        findings.push(format!(
            "residue-unbound: residue item {item} is on the page with no entry in \
             RESIDUE_PREMISES. A disclosed limitation states a reason it cannot be checked, \
             and that reason is a claim: name what must stay true for it to hold, or declare \
             it Undecidable and raise RESIDUE_UNDECIDABLE_CEILING. Item 4 is why this exists \
             — its reason was retired by a repair in this same file and nothing said so."
        ));
    }
    for item in declared.difference(&measured) {
        findings.push(format!(
            "residue-stale: RESIDUE_PREMISES binds item {item}, which is no longer on the \
             page. Delete the entry in the commit that deleted the item — a premise for a \
             disclosure that no longer exists watches nothing."
        ));
    }

    let undecidable = premises
        .iter()
        .filter(|(_, premise)| matches!(premise, Premise::Undecidable(_)))
        .count();
    if undecidable != ceiling {
        findings.push(format!(
            "residue-ceiling: {undecidable} residue items are declared Undecidable against a \
             ceiling of {ceiling}. Equality, so converting one to a \
             derived premise lowers the number in the same commit and the headroom cannot be \
             spent admitting the next unwatched disclosure."
        ));
    }

    for (item, premise) in premises {
        match premise {
            Premise::Undecidable(why) if why.trim().is_empty() => findings.push(format!(
                "residue-vacuous: residue item {item} is declared Undecidable with an empty \
                 reason. A blank declaration is an exit that costs nothing."
            )),
            Premise::Undecidable(_) => {}
            Premise::Derived(id) => match premise_holds(d, id) {
                None => findings.push(format!(
                    "residue-unknown-premise: residue item {item} names premise {id:?}, which \
                     `premise_holds` does not evaluate. A premise nothing computes is prose \
                     wearing a mechanism's shape."
                )),
                Some(false) => findings.push(format!(
                    "residue-premise-flipped: residue item {item}'s premise {id:?} NO LONGER \
                     HOLDS. The item's stated reason for being residue has evaporated, so the \
                     limitation it discloses is either now checkable or now wrong. Re-read the \
                     item and either close it or restate why. This is the failure that did not \
                     happen when `f24b6670` retired item 4's premise."
                )),
                Some(true) => {}
            },
        }
    }

    findings
}

fn argument_names_lane(argument: &str, lane: &str) -> bool {
    let argument = argument.trim_matches(|ch| matches!(ch, '\'' | '"'));
    argument == lane || argument == format!("./{lane}") || argument.ends_with(&format!("/{lane}"))
}

/// Does a non-lint `run_stage` command execute this lane?
///
/// A bare occurrence is deliberately insufficient: every lane is passed to the
/// `shellcheck` stage, which was the live false-green shape this bead found. The
/// script must be the command itself or the first script operand of `bash`/`sh`.
/// Environment assignments before the command are accepted because they change
/// configuration, not command identity.
fn check_sh_invokes_lane(check_sh: &str, lane: &str) -> bool {
    logical_lines(check_sh).iter().any(|line| {
        let words: Vec<&str> = line.split_whitespace().collect();
        if words.first() != Some(&"run_stage")
            || words.get(1) == Some(&"shellcheck")
            || words.len() < 3
        {
            return false;
        }

        let mut at = 2;
        if words.get(at) == Some(&"env") {
            at += 1;
            while words.get(at).is_some_and(|word| word.contains('=')) {
                at += 1;
            }
        }
        let Some(command) = words.get(at) else {
            return false;
        };
        if argument_names_lane(command, lane) {
            return true;
        }
        if !matches!(
            command.trim_matches(|ch| matches!(ch, '\'' | '"')),
            "bash" | "sh"
        ) {
            return false;
        }

        words[at + 1..]
            .iter()
            .find(|word| !word.starts_with('-'))
            .is_some_and(|word| argument_names_lane(word, lane))
    })
}

/// Every registered `fln.e2e/2` scenario is bound to a lane script that exists, every lane
/// script's scenario is registered, and every governed lane is dispatched by a workflow or
/// a non-lint `scripts/check.sh` stage — or declared, by set equality in both directions.
///
/// **Residue item 1 of this module's own list, closed as far as text can close it.** The
/// binding this derives was previously asserted in prose as "keys match `scripts/e2e/<key>.sh`
/// by shared filename", which is false for five of thirteen keys — `env_snapshots.sh` hosts
/// six scenarios and is named after one. A rename of that file would have orphaned five
/// registrations with nothing to say so.
///
/// Findings are prefixed `lane-…` so the campaign asserts *which* one fired. A campaign
/// scoring "something went red" credits a mutant to an assertion that had stopped testing
/// what it names (`fln-mandated-mutant-join-unwatched-uagk`).
///
/// **What it does not earn.** A workflow *naming* a script is not a run of it — the same
/// limit `uagk`'s cron token carries, stated here so nobody re-derives it as observation.
/// `scripts/check.sh` dispatch is derived from executable `run_stage` command position;
/// its shellcheck argument list is excluded and planted independently below. What still
/// cannot be earned from either source is occurrence: configuration needs a retained
/// committed bundle from the particular run.
fn judge_lane_binding(
    d: &Derivation,
    weak_allowance: &[&str],
    undispatched_allowance: &[(&str, &str)],
) -> Vec<String> {
    let mut findings = Vec::new();

    // Which lanes are governed is read off their text, never their name or a list.
    let governed: BTreeMap<&str, &str> = d
        .lanes
        .iter()
        .filter(|(_, text)| text.contains(GOVERNED_E2E_SCHEMA))
        .map(|(path, text)| (path.as_str(), text.as_str()))
        .collect();

    // --- A collapsed scan is a broken scan, never a clean tree ---------------
    if d.lanes.is_empty() {
        findings.push(
            "lane-scan: scripts/e2e plus scripts/tribunal yielded no lane scripts at all. \
             That is a broken walk, not a repository without lanes."
                .to_string(),
        );
    }
    if governed.is_empty() {
        findings.push(format!(
            "lane-scan: none of the {} lane scripts carries the {GOVERNED_E2E_SCHEMA} schema \
             token. Either the schema was renamed — in which case this guard, \
             scripts/evidence.py and every lane moved apart — or the read returned nothing.",
            d.lanes.len()
        ));
    }
    if d.e2e_keys.is_empty() {
        findings.push(
            "lane-scan: E2E_STEP_ORDERS yielded no registered scenarios. The registry moved \
             or the reader broke; an empty registry is not a state this guard may assume."
                .to_string(),
        );
    }
    if !findings.is_empty() {
        return findings;
    }

    // --- How each registered scenario reaches a lane ------------------------
    let mut assigned_by: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for (path, text) in &governed {
        for literal in scenario_assignments(text) {
            if !d.e2e_keys.contains(&literal) {
                findings.push(format!(
                    "lane-unregistered: {path} assigns scenario {literal:?}, which is absent \
                     from E2E_STEP_ORDERS. scripts/evidence.py refuses to validate a run \
                     under an unregistered scenario, so this lane cannot produce evidence \
                     until the step order is registered."
                ));
                continue;
            }
            assigned_by
                .entry(
                    d.e2e_keys
                        .get(&literal)
                        .expect("membership was just checked")
                        .as_str(),
                )
                .or_default()
                .insert(path);
        }
    }

    let mut weakly_bound: BTreeSet<&str> = BTreeSet::new();
    for key in &d.e2e_keys {
        if assigned_by.contains_key(key.as_str()) {
            continue;
        }
        let worded: Vec<&str> = governed
            .iter()
            .filter(|(_, text)| names_scenario_in_code(text, key))
            .map(|(path, _)| *path)
            .collect();
        if worded.is_empty() {
            findings.push(format!(
                "lane-orphan: scenario {key:?} is registered in E2E_STEP_ORDERS and no \
                 governed lane script assigns or names it. A registered scenario no lane \
                 runs is a step order nothing can ever satisfy, and a coverage row citing \
                 it passes the registration check in this same file as though a lane existed."
            ));
        } else {
            weakly_bound.insert(key.as_str());
        }
    }

    // --- The weakly-bound population, by set equality in both directions ----
    let declared_weak: BTreeSet<&str> = weak_allowance.iter().copied().collect();
    let grew: Vec<&&str> = weakly_bound.difference(&declared_weak).collect();
    if !grew.is_empty() {
        findings.push(format!(
            "lane-weak-grew: {grew:?} reach their lane only as a bare word in code, and are \
             not in WEAKLY_BOUND_SCENARIOS. Either bind the scenario with a `…SCENARIO=` \
             assignment in its lane — the repair — or add it here, which is a deliberate \
             edit naming exactly what is now resting on the weaker binding."
        ));
    }
    let shrank: Vec<&&str> = declared_weak.difference(&weakly_bound).collect();
    if !shrank.is_empty() {
        findings.push(format!(
            "lane-weak-shrank: {shrank:?} are declared in WEAKLY_BOUND_SCENARIOS but now \
             carry a real assignment. This is the good direction: delete exactly those \
             entries. A set, not a count, so the slot a repair frees cannot be spent on the \
             next weakly-bound scenario without naming it (fln-cross-tree-baked-root-k60n)."
        ));
    }

    // --- Governed lanes no dispatcher can execute ---------------------------
    let measured_undispatched: BTreeSet<&str> = governed
        .keys()
        .copied()
        .filter(|path| {
            !d.workflow_text.contains(*path) && !check_sh_invokes_lane(&d.check_sh, path)
        })
        .collect();
    let declared_undispatched: BTreeSet<&str> = undispatched_allowance
        .iter()
        .map(|(path, _)| *path)
        .collect();

    let newly: Vec<&&str> = measured_undispatched
        .difference(&declared_undispatched)
        .collect();
    if !newly.is_empty() {
        findings.push(format!(
            "lane-undispatched: {newly:?} carry the {GOVERNED_E2E_SCHEMA} schema and are \
             named by no workflow or executable scripts/check.sh stage. A governed lane \
             nothing dispatches is this bead's own defect one level up from the rows it \
             judges: registered, linted, and never run."
        ));
    }
    let now_dispatched: Vec<&&str> = declared_undispatched
        .difference(&measured_undispatched)
        .collect();
    if !now_dispatched.is_empty() {
        findings.push(format!(
            "lane-dispatch-stale: {now_dispatched:?} are declared undispatched and a \
             workflow or executable scripts/check.sh stage now names them. Delete those entries from \
             UNDISPATCHED_GOVERNED_LANES."
        ));
    }

    // Each declared entry's stated reason is re-derived, so it cannot rot into a bare
    // exemption whose argument nobody reads — AGENTS.md's own complaint about the
    // BOUNDARY_API rows whose fields 5 and 6 are checked non-empty and discarded.
    for (path, reason) in undispatched_allowance {
        let Some(text) = d.lanes.get(*path) else {
            findings.push(format!(
                "lane-dispatch-stale: UNDISPATCHED_GOVERNED_LANES names {path}, which is not \
                 a lane script in either governed lane root. A declaration outliving its \
                 subject is the shape this guard exists to refuse."
            ));
            continue;
        };
        if !governed.contains_key(path) {
            findings.push(format!(
                "lane-dispatch-stale: {path} is declared undispatched but no longer carries \
                 the {GOVERNED_E2E_SCHEMA} schema, so this guard does not govern it."
            ));
            continue;
        }
        if !reaches_the_pinned_reference(&shell_code_only(text)) {
            findings.push(format!(
                "lane-reason-falsified: {path} is exempted because it {reason}, and its code \
                 no longer names any pin coordinate. The exemption's stated reason is the \
                 thing that earns it; when the reason stops holding the exemption goes, \
                 rather than surviving as a path in a list."
            ));
        }
    }

    findings
}

// ---------------------------------------------------------------------------
// The judgement
// ---------------------------------------------------------------------------

/// Does any CI job run `surface` at all?
fn run_by_ci(d: &Derivation, surface: &str) -> bool {
    d.jobs
        .iter()
        .any(|job| reach_covers(&test_reach(job, d.check_sh_workspace), surface, &d.members))
}

/// Does any CI job that has installed the pinned Reference run `surface`?
fn run_by_ci_with_the_pin(d: &Derivation, surface: &str) -> bool {
    d.jobs.iter().any(|job| {
        installs_reference_pin(job)
            && reach_covers(&test_reach(job, d.check_sh_workspace), surface, &d.members)
    })
}

/// The measured population: terminal rows citing a pin-reaching surface that CI runs
/// pinless, and terminal rows citing a surface CI does not run at all.
fn measure(d: &Derivation) -> (BTreeSet<String>, BTreeMap<String, BTreeSet<String>>) {
    let mut unexecuted = BTreeSet::new();
    let mut unrun: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for row in &d.rows {
        for surface in &row.surfaces {
            if !run_by_ci(d, surface) {
                unrun
                    .entry(row.bead.clone())
                    .or_default()
                    .insert(surface.clone());
            } else if d.pin_reaching.contains(surface) && !run_by_ci_with_the_pin(d, surface) {
                unexecuted.insert(row.bead.clone());
            }
        }
    }
    (unexecuted, unrun)
}

/// Every finding, as a list of sentences. Empty is clean.
///
/// Factored out of the test so the mutation campaign can perturb one derived fact at a time
/// and assert *which* finding appears. A campaign that accepted "something went red" would
/// score a mutant killed by an assertion that had stopped testing what it names
/// (`fln-mandated-mutant-join-unwatched-uagk`).
fn judge(d: &Derivation, allowance: &[&str], ceiling: usize) -> Vec<String> {
    let mut findings = Vec::new();

    // --- R1: the scan must refuse rather than report a clean tree ------------
    //
    // A tally of zero is a broken collector, never a clean tree. Each of these is the
    // question "did the thing that produces this answer actually run?" asked of the guard
    // itself — which is the bead's own subject, one level in.
    if d.jobs.is_empty() {
        findings.push(
            "scan: the workflow reader found no jobs. It reads block-mapping YAML \
             (`jobs:` at column zero, ids at two spaces); a flow-style or restructured \
             workflow defeats it. Zero jobs is a broken reader, not a CI with no jobs."
                .to_string(),
        );
    }
    if d.surfaces.is_empty() {
        findings.push(
            "scan: no workspace member source files were found. The member globs resolved \
             to nothing, or the layout moved."
                .to_string(),
        );
    }
    if d.pin_reaching.is_empty() {
        findings.push(format!(
            "scan: no source file in the workspace reaches the pinned Reference. That is \
             not a repaired tree — the coordinates {PIN_COORDINATES:?} no longer match how \
             this workspace locates the toolchain, so the scan is measuring nothing."
        ));
    }
    if !reaches_the_pinned_reference(&d.pin_module) {
        findings.push(format!(
            "scan: crates/fln-conformance/src/pin.rs — the sanctioned locator, and this \
             scan's positive control — matches none of {PIN_COORDINATES:?}. The coordinate \
             set is stale; every negative result below is vacuous until it is repaired."
        ));
    }
    if d.rows.is_empty() {
        findings.push(
            "scan: no terminal coverage rows were derived. Either every bead is open, or \
             the manifest reader stopped resolving rows."
                .to_string(),
        );
    }
    if d.e2e_keys.is_empty() {
        findings.push(
            "scan: E2E_STEP_ORDERS yielded no scenarios. The registry moved or was \
             restructured; the e2e citation check below cannot decide."
                .to_string(),
        );
    }
    if !d
        .jobs
        .iter()
        .any(|job| !test_reach(job, d.check_sh_workspace).is_empty())
    {
        findings.push(
            "scan: no CI job runs any cargo test. Either CI has stopped testing this \
             workspace — in which case every row below rests on nothing — or the link from \
             .github/workflows through scripts/check.sh to the workspace suite has broken. \
             ci.yml never invokes `cargo test` for the workspace itself; its gate step runs \
             scripts/check.sh, whose `test` stage does."
                .to_string(),
        );
    }

    // --- The exclusion allowance, both directions ---------------------------
    for (path, reason) in PIN_REACH_SCAN_EXCLUSIONS {
        match d.surfaces.get(*path) {
            None => findings.push(format!(
                "exclusion: {path} is declared excluded ({reason}) but is not in the scan \
                 scope. A dangling exclusion is itself a defect — delete the entry."
            )),
            Some(text) if !reaches_the_pinned_reference(text) => findings.push(format!(
                "exclusion: {path} is declared excluded ({reason}) but no longer matches any \
                 pin coordinate, so excluding it changes nothing. A vacuous exclusion hides \
                 the next real one — delete the entry."
            )),
            Some(_) => {}
        }
    }
    if PIN_REACH_SCAN_EXCLUSIONS.len() != PIN_REACH_SCAN_EXCLUSION_CEILING {
        findings.push(format!(
            "exclusion: the exclusion allowance holds {} entries against a ceiling of {}. \
             Growing it is how a derived scope quietly becomes a hand-list; shrinking it \
             requires lowering the ceiling in the same edit.",
            PIN_REACH_SCAN_EXCLUSIONS.len(),
            PIN_REACH_SCAN_EXCLUSION_CEILING
        ));
    }

    // --- R2/R3: the population, bound by cardinality in both directions -----
    let (unexecuted, unrun) = measure(d);
    let declared: BTreeSet<String> = allowance.iter().map(|id| (*id).to_string()).collect();

    let grew: Vec<&String> = unexecuted.difference(&declared).collect();
    if !grew.is_empty() {
        findings.push(format!(
            "population-grew: {grew:?} are terminal `complete` rows whose cited evidence CI \
             runs WITHOUT the pinned Reference installed, so the pin-dependent rigs inside \
             it take a typed skip and the run reports ok. This does not say the rows are \
             false — it says the repository cannot tell, and every CI run re-asserts the \
             green. Either make the job that runs them install the pin, or stop citing a \
             pin-dependent surface as the evidence. Declaring them here is the last resort \
             and requires raising UNEXECUTED_EVIDENCE_CEILING, which is a debt, not a fix."
        ));
    }

    let shrank: Vec<&String> = declared.difference(&unexecuted).collect();
    if !shrank.is_empty() {
        findings.push(format!(
            "population-shrank: {shrank:?} are declared in UNEXECUTED_EVIDENCE_ALLOWANCE but \
             are no longer measured. This is the good direction and the edit is mechanical: \
             delete exactly those ids from UNEXECUTED_EVIDENCE_ALLOWANCE and lower \
             UNEXECUTED_EVIDENCE_CEILING to {} in the same commit. The equality is checked \
             so a repair cannot land without shrinking the declaration with it — an \
             allowance that only ever grows is the shape this guard exists to prevent.",
            unexecuted.len()
        ));
    }

    if allowance.len() != ceiling {
        findings.push(format!(
            "ceiling: UNEXECUTED_EVIDENCE_ALLOWANCE holds {} ids against a ceiling of {}. \
             The ceiling is a ratchet, not a budget: equality means a shrink must lower it \
             in the same edit, so the headroom a repair earns cannot be spent silencing the \
             next hollow row.",
            allowance.len(),
            ceiling
        ));
    }

    // --- The empty allowance, asserted rather than passed silently ----------
    if !unrun.is_empty() {
        findings.push(format!(
            "unrun: {unrun:?} — terminal rows citing a test surface that NO CI job compiles \
             or runs at all. There is no allowance for this and there has never been one \
             (measured empty at 7b1af002). Asking whether the thing a citation names is run \
             at all is the check `fln-bench-apparatus-empty-referent-bkw6` had to invent \
             because there was no evidence object to compare against."
        ));
    }

    // --- R4: cited e2e scenarios must be registered -------------------------
    for row in &d.rows {
        for scenario in &row.scenarios {
            if NON_E2E_SCENARIOS.contains(&scenario.as_str()) || d.e2e_keys.contains(scenario) {
                continue;
            }
            findings.push(format!(
                "e2e: terminal row {} cites scenario {scenario:?}, which is not registered in \
                 E2E_STEP_ORDERS. scripts/evidence.py refuses to validate an unregistered \
                 scenario, so nothing checks that lane's step order.",
                row.bead
            ));
        }
    }

    findings
}

// ---------------------------------------------------------------------------
// The runtime half: exact per-rig records from the pin-bearing workflow
// ---------------------------------------------------------------------------

fn rig_source_path(root: &Path, rig: PinRig) -> Result<(PathBuf, String), String> {
    let (package, target, function) = test_function_citation(rig.identity())
        .ok_or_else(|| format!("registered rig {} is not a test citation", rig.identity()))?;
    if package != "fln-conformance" {
        return Err(format!(
            "registered rig {} belongs to package {package}, not fln-conformance",
            rig.identity()
        ));
    }
    Ok((
        root.join("crates/fln-conformance/tests")
            .join(format!("{target}.rs")),
        function.to_string(),
    ))
}

fn rig_call_marker(rig: PinRig) -> String {
    format!("pin::RigRun::new(pin::PinRig::{})", rig.variant_name())
}

/// The source region from one test function through the next test attribute.
///
/// This is intentionally a loud over-approximation rather than a pretend Rust parser. The
/// exact marker is still required once in the whole source file, and the function name is
/// independently resolved through [`test_functions`]. If attributes or item layout move so
/// this cannot decide, it returns `None` and the guard refuses.
fn test_region<'a>(source: &'a str, function: &str) -> Option<&'a str> {
    let needle = format!("fn {function}(");
    let mut starts = source.match_indices(&needle).map(|(at, _)| at);
    let start = starts.next()?;
    if starts.next().is_some() {
        return None;
    }
    let tail = &source[start..];
    let end = tail[needle.len()..]
        .find("\n#[test]")
        .map_or(tail.len(), |offset| needle.len() + offset);
    Some(&tail[..end])
}

fn rig_registry_source_findings(root: &Path) -> Vec<String> {
    let mut findings = Vec::new();
    let mut sources = BTreeMap::<PathBuf, String>::new();
    for rig in PinRig::ALL {
        let (path, _) = match rig_source_path(root, *rig) {
            Ok(value) => value,
            Err(error) => {
                findings.push(format!("registry-citation: {error}"));
                continue;
            }
        };
        if sources.contains_key(&path) {
            continue;
        }
        match fs::read_to_string(&path) {
            Ok(source) => {
                sources.insert(path, source);
            }
            Err(error) => findings.push(format!(
                "registry-source: cannot read {}: {error}",
                path.display()
            )),
        }
    }

    if sources.is_empty() {
        findings.push(
            "registry-scan: no pin-rig source files were read; an empty scan is not a \
             closed registry"
                .to_string(),
        );
        return findings;
    }

    for (path, source) in &sources {
        if source.contains("\"SKIP ") || source.contains("pin::skip_notice(") {
            findings.push(format!(
                "registry-legacy-skip: {} still carries a free-form skip site. Every \
                 pin-dependent decline must consume RigRun::typed_skip so it cannot keep \
                 the message while losing the structured record.",
                path.display()
            ));
        }
    }

    for rig in PinRig::ALL {
        let (path, function) = match rig_source_path(root, *rig) {
            Ok(value) => value,
            Err(_) => continue,
        };
        let Some(source) = sources.get(&path) else {
            continue;
        };
        let marker = rig_call_marker(*rig);
        let occurrences = sources
            .values()
            .map(|candidate| candidate.matches(&marker).count())
            .sum::<usize>();
        if occurrences != 1 {
            findings.push(format!(
                "registry-cardinality: {marker} occurs {occurrences} times across the \
                 governed rig sources, expected exactly once"
            ));
        }
        let functions = test_functions(source);
        if !functions.iter().any(|name| name == &function) {
            findings.push(format!(
                "registry-function: {} names {function}, which is not a runnable #[test] in {}",
                rig.identity(),
                path.display()
            ));
            continue;
        }
        match test_region(source, &function) {
            Some(region) if region.contains(&marker) => {}
            Some(_) => findings.push(format!(
                "registry-join: {marker} is not in the source region for {}",
                rig.identity()
            )),
            None => findings.push(format!(
                "registry-region: could not isolate the unique source region for {}",
                rig.identity()
            )),
        }
    }

    findings
}

fn contract_drift_expected_rigs(
    root: &Path,
) -> Result<(BTreeSet<PinRig>, BTreeSet<PinRig>), Vec<String>> {
    let mut executed = BTreeSet::new();
    let mut not_run = BTreeSet::new();
    let mut errors = Vec::new();
    let mut ignored_by_path = BTreeMap::<PathBuf, BTreeSet<String>>::new();
    for rig in PinRig::ALL {
        let (path, function) = match rig_source_path(root, *rig) {
            Ok(value) => value,
            Err(error) => {
                errors.push(error);
                continue;
            }
        };
        if !ignored_by_path.contains_key(&path) {
            match fs::read_to_string(&path) {
                Ok(source) => {
                    ignored_by_path.insert(
                        path.clone(),
                        ignored_tests(&source)
                            .into_iter()
                            .map(|(name, _reason)| name)
                            .collect(),
                    );
                }
                Err(error) => {
                    errors.push(format!("cannot read {}: {error}", path.display()));
                    continue;
                }
            }
        }
        if ignored_by_path[&path].contains(&function) {
            not_run.insert(*rig);
        } else {
            executed.insert(*rig);
        }
    }
    if executed.is_empty() {
        errors.push(
            "the derived contract-drift execution set is empty; a broken derivation is not \
             a clean run"
                .to_string(),
        );
    }
    if executed.len() + not_run.len() != PinRig::ALL.len() {
        errors.push(format!(
            "the expected execution partition covers {} of {} registered rigs",
            executed.len() + not_run.len(),
            PinRig::ALL.len()
        ));
    }
    if errors.is_empty() {
        Ok((executed, not_run))
    } else {
        Err(errors)
    }
}

fn load_rig_execution_records(directory: &Path) -> (Vec<RigExecutionRecord>, Vec<String>) {
    let mut records = Vec::new();
    let mut findings = Vec::new();
    let metadata = match fs::symlink_metadata(directory) {
        Ok(metadata) => metadata,
        Err(error) => {
            findings.push(format!(
                "record-directory: cannot inspect {}: {error}",
                directory.display()
            ));
            return (records, findings);
        }
    };
    if metadata.file_type().is_symlink() || !metadata.is_dir() {
        findings.push(format!(
            "record-directory: {} is not a real directory",
            directory.display()
        ));
        return (records, findings);
    }

    let entries = match fs::read_dir(directory) {
        Ok(entries) => entries.collect::<Result<Vec<_>, _>>(),
        Err(error) => {
            findings.push(format!(
                "record-directory: cannot enumerate {}: {error}",
                directory.display()
            ));
            return (records, findings);
        }
    };
    let mut entries = match entries {
        Ok(entries) => entries,
        Err(error) => {
            findings.push(format!(
                "record-directory: an entry in {} is unreadable: {error}",
                directory.display()
            ));
            return (records, findings);
        }
    };
    entries.sort_by_key(std::fs::DirEntry::file_name);
    for entry in entries {
        let path = entry.path();
        let file_type = match entry.file_type() {
            Ok(file_type) => file_type,
            Err(error) => {
                findings.push(format!(
                    "record-entry: cannot classify {}: {error}",
                    path.display()
                ));
                continue;
            }
        };
        if file_type.is_symlink() || !file_type.is_file() {
            findings.push(format!(
                "record-entry: {} is not a real regular file",
                path.display()
            ));
            continue;
        }
        if path.extension().and_then(|extension| extension.to_str()) != Some("record") {
            findings.push(format!(
                "record-entry: {} has an unrecognised extension",
                path.display()
            ));
            continue;
        }
        let text = match fs::read_to_string(&path) {
            Ok(text) => text,
            Err(error) => {
                findings.push(format!(
                    "record-entry: cannot read {}: {error}",
                    path.display()
                ));
                continue;
            }
        };
        match RigExecutionRecord::parse(&text) {
            Ok(record) => records.push(record),
            Err(error) => findings.push(format!(
                "record-entry: {} is invalid: {error}",
                path.display()
            )),
        }
    }
    if records.is_empty() {
        findings.push(
            "record-scan: zero valid rig records were collected. A clean run and a broken \
             collector must never have the same representation."
                .to_string(),
        );
    }
    (records, findings)
}

fn judge_rig_execution_records(
    records: &[RigExecutionRecord],
    expected_executed: &BTreeSet<PinRig>,
    expected_not_run: &BTreeSet<PinRig>,
    reference_tag: &str,
    reference_commit: &str,
) -> Vec<String> {
    let mut findings = Vec::new();
    let mut by_rig = BTreeMap::<PinRig, RigDisposition>::new();
    for record in records {
        if record.reference_tag() != reference_tag || record.reference_commit() != reference_commit
        {
            findings.push(format!(
                "record-pin: {} binds {} at {}, expected {} at {}",
                record.rig().identity(),
                record.reference_tag(),
                record.reference_commit(),
                reference_tag,
                reference_commit
            ));
        }
        if let Some(prior) = by_rig.insert(record.rig(), record.disposition()) {
            findings.push(format!(
                "record-duplicate: {} has both {} and {} records",
                record.rig().identity(),
                prior.as_str(),
                record.disposition().as_str()
            ));
        }
    }

    for rig in expected_executed {
        match by_rig.get(rig) {
            Some(RigDisposition::Executed) => {}
            Some(RigDisposition::TypedSkipNoPin) => findings.push(format!(
                "record-skip: {} was scheduled but took the typed no-pin branch",
                rig.identity()
            )),
            None => findings.push(format!(
                "record-missing: {} was scheduled but emitted no disposition",
                rig.identity()
            )),
        }
    }
    for rig in expected_not_run {
        if let Some(disposition) = by_rig.get(rig) {
            findings.push(format!(
                "record-unexpected: {} is derived #[ignore]d for this command but emitted {}",
                rig.identity(),
                disposition.as_str()
            ));
        }
    }
    for rig in by_rig.keys() {
        if !expected_executed.contains(rig) && !expected_not_run.contains(rig) {
            findings.push(format!(
                "record-outside-partition: {} belongs to neither expected set",
                rig.identity()
            ));
        }
    }
    findings
}

fn rig_execution_summary(
    records: &[RigExecutionRecord],
    expected_executed: &BTreeSet<PinRig>,
    expected_not_run: &BTreeSet<PinRig>,
    reference_tag: &str,
    reference_commit: &str,
    findings: &[String],
) -> String {
    let mut by_rig = BTreeMap::<PinRig, RigDisposition>::new();
    for record in records {
        by_rig.entry(record.rig()).or_insert(record.disposition());
    }
    let executed_count = by_rig
        .values()
        .filter(|disposition| **disposition == RigDisposition::Executed)
        .count();
    let typed_skip_count = by_rig
        .values()
        .filter(|disposition| **disposition == RigDisposition::TypedSkipNoPin)
        .count();
    let not_run_count = expected_not_run
        .iter()
        .filter(|rig| !by_rig.contains_key(rig))
        .count();
    let missing_count = expected_executed
        .iter()
        .filter(|rig| !by_rig.contains_key(rig))
        .count();
    let mut out = format!(
        "schema={RIG_EXECUTION_SUMMARY_SCHEMA}\nreference_tag={reference_tag}\n\
         reference_commit={reference_commit}\nregistry_count={}\nexecuted_count={executed_count}\n\
         typed_skip_count={typed_skip_count}\nnot_run_count={not_run_count}\n\
         missing_count={missing_count}\nfinding_count={}\n",
        PinRig::ALL.len(),
        findings.len()
    );
    for rig in PinRig::ALL {
        let disposition = match by_rig.get(rig) {
            Some(disposition) => disposition.as_str(),
            None if expected_not_run.contains(rig) => "not_run_ignored",
            None => "missing_record",
        };
        out.push_str(&format!("rig={disposition}|{}\n", rig.identity()));
    }
    for finding in findings {
        out.push_str(&format!("finding={}\n", finding.replace('\n', "\\n")));
    }
    out
}

fn write_rig_execution_summary(path: &Path, text: &str) -> Result<(), String> {
    let parent = path
        .parent()
        .ok_or_else(|| format!("summary path {} has no parent", path.display()))?;
    let metadata = fs::symlink_metadata(parent)
        .map_err(|error| format!("inspect summary parent {}: {error}", parent.display()))?;
    if metadata.file_type().is_symlink() || !metadata.is_dir() {
        return Err(format!(
            "summary parent {} is not a real directory",
            parent.display()
        ));
    }
    let mut file = fs::OpenOptions::new()
        .create_new(true)
        .write(true)
        .open(path)
        .map_err(|error| format!("create summary {}: {error}", path.display()))?;
    file.write_all(text.as_bytes())
        .map_err(|error| format!("write summary {}: {error}", path.display()))?;
    file.sync_all()
        .map_err(|error| format!("sync summary {}: {error}", path.display()))?;
    fs::File::open(parent)
        .and_then(|directory| directory.sync_all())
        .map_err(|error| format!("sync summary parent {}: {error}", parent.display()))
}

fn root() -> PathBuf {
    fln_conformance::checked_workspace_root!()
}

// ---------------------------------------------------------------------------
// The guard
// ---------------------------------------------------------------------------

/// Every terminal coverage row's cited evidence is either run by CI with the pinned
/// Reference installed, or declared — and the declaration can only shrink.
#[test]
fn terminal_rows_do_not_rest_on_evidence_ci_never_executed() {
    let d = derive(&root());
    let findings = judge(
        &d,
        UNEXECUTED_EVIDENCE_ALLOWANCE,
        UNEXECUTED_EVIDENCE_CEILING,
    );
    assert!(
        findings.is_empty(),
        "the CI-execution join (bead fln-rgha):\n  - {}",
        findings.join("\n  - ")
    );
}

/// The compiled registry, the exact test functions, and the pin-bearing workflow are one
/// closed contract. A free-form skip string or a registry variant living in the wrong test
/// would restore the hollow green while leaving the runtime collector apparently healthy.
#[test]
fn every_pin_dependent_skip_is_typed_and_joined_to_its_exact_function() {
    let root = root();
    let mut findings = rig_registry_source_findings(&root);
    let derivation = derive(&root);
    let mut governed_surfaces = BTreeSet::new();
    for rig in PinRig::ALL {
        let (path, _) = match rig_source_path(&root, *rig) {
            Ok(value) => value,
            Err(error) => {
                findings.push(format!("registry-citation: {error}"));
                continue;
            }
        };
        let relative = match path.strip_prefix(&root) {
            Ok(relative) => relative.to_string_lossy().replace('\\', "/"),
            Err(error) => {
                findings.push(format!(
                    "registry-path: {} is outside {}: {error}",
                    path.display(),
                    root.display()
                ));
                continue;
            }
        };
        governed_surfaces.insert(relative);
    }
    for surface in governed_surfaces {
        if !run_by_ci_with_the_pin(&derivation, &surface) {
            findings.push(format!(
                "registry-workflow: {surface} is not run by a CI job that installs the \
                 Reference pin"
            ));
        }
    }

    let workflow_path = root.join(".github/workflows/contract-drift.yml");
    match fs::read_to_string(&workflow_path) {
        Ok(workflow) => {
            for needle in [
                RIG_EXECUTION_DIR_ENV,
                RIG_EXECUTION_SUMMARY_ENV,
                "configured_pin_rig_records_prove_each_scheduled_rig_executed",
                "GITHUB_RUN_ID",
                "GITHUB_RUN_ATTEMPT",
                "target/e2e/contract-drift-*",
            ] {
                if !workflow.contains(needle) {
                    findings.push(format!(
                        "registry-workflow: {} does not bind {needle:?}",
                        workflow_path.display()
                    ));
                }
            }
        }
        Err(error) => findings.push(format!(
            "registry-workflow: cannot read {}: {error}",
            workflow_path.display()
        )),
    }

    assert!(
        findings.is_empty(),
        "the typed pin-rig registry (bead fln-rgha):\n  - {}",
        findings.join("\n  - ")
    );
}

/// Runtime verifier invoked by the pin-bearing workflow after the five governed test
/// binaries. Ordinary developer runs do not configure a collector and therefore exercise
/// the pure registry and mutant tests around this function instead. In the workflow, a
/// missing summary path is itself a refusal: evidence that cannot be archived cannot
/// discharge a row.
#[test]
fn configured_pin_rig_records_prove_each_scheduled_rig_executed() {
    let Some(directory) = std::env::var_os(RIG_EXECUTION_DIR_ENV) else {
        return;
    };
    let summary_path = std::env::var_os(RIG_EXECUTION_SUMMARY_ENV)
        .map(PathBuf::from)
        .expect("a configured rig collector must name its citable summary path");
    let root = root();
    let (expected_executed, expected_not_run) =
        contract_drift_expected_rigs(&root).unwrap_or_else(|findings| {
            fixture_panic!(
                "cannot derive the contract-drift pin-rig partition:\n  - {}",
                findings.join("\n  - ")
            )
        });
    let reference_tag = pin::pinned_tag().expect("SUITE.lock names the Reference tag");
    let reference_commit = pin::pinned_commit().expect("SUITE.lock names the Reference commit");
    let (records, mut findings) = load_rig_execution_records(&PathBuf::from(directory));
    findings.extend(judge_rig_execution_records(
        &records,
        &expected_executed,
        &expected_not_run,
        &reference_tag,
        &reference_commit,
    ));
    let summary = rig_execution_summary(
        &records,
        &expected_executed,
        &expected_not_run,
        &reference_tag,
        &reference_commit,
        &findings,
    );
    if let Err(error) = write_rig_execution_summary(&summary_path, &summary) {
        findings.push(format!("summary-write: {error}"));
    }
    assert!(
        findings.is_empty(),
        "the collected pin-rig execution record (bead fln-rgha):\n  - {}",
        findings.join("\n  - ")
    );
}

fn synthetic_rig_record(
    rig: PinRig,
    disposition: RigDisposition,
    reference_tag: &str,
    reference_commit: &str,
) -> RigExecutionRecord {
    RigExecutionRecord::parse(&format!(
        "schema=fln.rig-execution/1\nrig={}\ndisposition={}\nreference_tag={reference_tag}\n\
         reference_commit={reference_commit}\n",
        rig.identity(),
        disposition.as_str()
    ))
    .expect("the synthetic record uses the production parser")
}

fn synthetic_execution_partition() -> (BTreeSet<PinRig>, BTreeSet<PinRig>) {
    let mut executed = PinRig::ALL.iter().copied().collect::<BTreeSet<_>>();
    assert!(executed.remove(&PinRig::PresentOleanCorpusThreadMatrix));
    (executed, [PinRig::PresentOleanCorpusThreadMatrix].into())
}

#[test]
fn a_complete_structured_rig_record_is_accepted() {
    const TAG: &str = "v4.32.0";
    const COMMIT: &str = "8c9756b28d64dab099da31a4c09229a9e6a2ef35";
    let (expected_executed, expected_not_run) = synthetic_execution_partition();
    let records = expected_executed
        .iter()
        .map(|rig| synthetic_rig_record(*rig, RigDisposition::Executed, TAG, COMMIT))
        .collect::<Vec<_>>();
    assert!(
        judge_rig_execution_records(&records, &expected_executed, &expected_not_run, TAG, COMMIT)
            .is_empty()
    );
}

/// A libtest disposition is evidence that the function returned, not that it reached the
/// assertion-bearing end. Keep the negative and positive cells on the same rig and pin so
/// the only moved variable is whether the bytes came from libtest or the rig itself.
#[test]
fn a_libtest_ok_line_cannot_discharge_a_rig() {
    const TAG: &str = "v4.32.0";
    const COMMIT: &str = "8c9756b28d64dab099da31a4c09229a9e6a2ef35";
    let rig = PinRig::PreludeKernelReplay;
    let expected_executed = [rig].into();
    let expected_not_run = BTreeSet::new();

    let function = rig
        .identity()
        .rsplit("::")
        .next()
        .expect("a test-function identity has a final function component");
    let libtest_log = format!("test {function} ... ok\n");
    assert!(
        RigExecutionRecord::parse(&libtest_log).is_err(),
        "a passing libtest line must never parse as a rig-emitted disposition"
    );
    let log_findings =
        judge_rig_execution_records(&[], &expected_executed, &expected_not_run, TAG, COMMIT);
    assert!(
        log_findings
            .iter()
            .any(|finding| finding.starts_with("record-missing:")
                && finding.contains(rig.identity())),
        "the log-derived cell must leave the exact rig missing: {log_findings:?}"
    );

    let emitted = synthetic_rig_record(rig, RigDisposition::Executed, TAG, COMMIT);
    assert!(
        judge_rig_execution_records(
            &[emitted],
            &expected_executed,
            &expected_not_run,
            TAG,
            COMMIT,
        )
        .is_empty(),
        "the same rig and pin must be discharged by its canonical emitted record"
    );
}

#[test]
fn a_typed_skip_and_a_missing_record_are_distinct_refusals() {
    const TAG: &str = "v4.32.0";
    const COMMIT: &str = "8c9756b28d64dab099da31a4c09229a9e6a2ef35";
    let (expected_executed, expected_not_run) = synthetic_execution_partition();
    let mut records = expected_executed
        .iter()
        .map(|rig| synthetic_rig_record(*rig, RigDisposition::Executed, TAG, COMMIT))
        .collect::<Vec<_>>();
    let skipped = PinRig::PreludeKernelReplay;
    let missing = PinRig::AdmissionFaultMatrix;
    records.retain(|record| record.rig() != skipped && record.rig() != missing);
    records.push(synthetic_rig_record(
        skipped,
        RigDisposition::TypedSkipNoPin,
        TAG,
        COMMIT,
    ));
    let findings =
        judge_rig_execution_records(&records, &expected_executed, &expected_not_run, TAG, COMMIT);
    assert!(
        findings
            .iter()
            .any(|finding| finding.starts_with("record-skip:")
                && finding.contains(skipped.identity()))
    );
    assert!(
        findings
            .iter()
            .any(|finding| finding.starts_with("record-missing:")
                && finding.contains(missing.identity()))
    );
}

#[test]
fn duplicate_and_wrong_pin_records_cannot_discharge_a_rig() {
    const TAG: &str = "v4.32.0";
    const COMMIT: &str = "8c9756b28d64dab099da31a4c09229a9e6a2ef35";
    let (expected_executed, expected_not_run) = synthetic_execution_partition();
    let rig = PinRig::PreludeKernelReplay;
    let records = vec![
        synthetic_rig_record(rig, RigDisposition::Executed, TAG, COMMIT),
        synthetic_rig_record(
            rig,
            RigDisposition::TypedSkipNoPin,
            "v4.31.0",
            "1111111111111111111111111111111111111111",
        ),
    ];
    let findings =
        judge_rig_execution_records(&records, &expected_executed, &expected_not_run, TAG, COMMIT);
    assert!(has(&findings, "record-duplicate:"));
    assert!(has(&findings, "record-pin:"));
}

/// Every registered scenario reaches a lane that exists, and every governed lane is
/// dispatched — or declared, by set equality in both directions.
#[test]
fn every_registered_e2e_scenario_is_bound_to_a_lane_and_every_governed_lane_is_dispatched() {
    let d = derive(&root());
    let findings = judge_lane_binding(&d, WEAKLY_BOUND_SCENARIOS, UNDISPATCHED_GOVERNED_LANES);
    assert!(
        findings.is_empty(),
        "the registered-scenario/lane join (bead fln-rgha, residue item 1):\n  - {}",
        findings.join("\n  - ")
    );
}

/// The derivation's own shape, reported so a silent collapse cannot read as a clean tree.
///
/// `bkw6`'s lesson in one assertion: when the far end can be empty, bind the claim to the
/// cardinality of what it asserts and let the number fail in both directions. Every count
/// here is a *floor of one*, deliberately — freezing today's numbers would redden a correct
/// repair, and the population equality above already binds the number that matters.
#[test]
fn the_derivation_reports_what_it_measured_and_refuses_an_empty_scan() {
    let d = derive(&root());
    eprintln!(
        "ci-execution-join: members={} surfaces={} pin_reaching={} excluded={} jobs={} \
         check_sh_workspace={} terminal_rows={} e2e_keys={}",
        d.members.len(),
        d.surfaces.len(),
        d.pin_reaching.len(),
        d.excluded.len(),
        d.jobs.len(),
        d.check_sh_workspace,
        d.rows.len(),
        d.e2e_keys.len(),
    );
    assert!(!d.members.is_empty(), "member globs resolved to nothing");
    assert!(!d.surfaces.is_empty(), "no member source files found");
    assert!(!d.jobs.is_empty(), "no CI jobs parsed");
    assert!(!d.rows.is_empty(), "no terminal coverage rows derived");
    assert!(
        d.check_sh_workspace,
        "scripts/check.sh no longer runs an unrestricted workspace `cargo test`. That is \
         either a real change to what CI covers — in which case every conformance row's \
         evidence stopped running — or this reader has broken. It is the single link \
         between .github/workflows and the workspace suite."
    );
}

/// The self-exclusion is exercised, not asserted.
///
/// `fln-8zsq`'s repair taught that a source-reading guard's own text is inside its search
/// space, and `franken_lean-2ki4` cost a third instance by excluding only *itself* rather
/// than every guard body. The trap one level in is that such a control is usually
/// **vacuous**: if the guard spells its needles in a form the scan cannot match, excluding
/// itself changes nothing and the check passes for the wrong reason. So both halves are
/// asserted — the file is excluded, *and* it would be caught without the exclusion.
#[test]
fn the_scan_excludes_its_own_declarations_and_that_exclusion_is_not_vacuous() {
    let d = derive(&root());
    for (path, reason) in PIN_REACH_SCAN_EXCLUSIONS {
        let text = d.surfaces.get(*path).unwrap_or_else(|| {
            fixture_panic!("declared exclusion {path} ({reason}) is not in scope")
        });
        assert!(
            reaches_the_pinned_reference(text),
            "{path} is excluded ({reason}) but matches no pin coordinate, so the exclusion \
             is vacuous — it is not doing the job it is declared to do"
        );
        assert!(
            !d.pin_reaching.contains(*path),
            "{path} is declared excluded but is in the pin-reaching set anyway"
        );
    }
}

// ---------------------------------------------------------------------------
// The mutation campaign
// ---------------------------------------------------------------------------
//
// Each mutant perturbs ONE derived fact and asserts the finding that names it. Asserting
// only that something went red would score a mutant killed by an assertion that had
// stopped testing what it claims to (`fln-mandated-mutant-join-unwatched-uagk`, measured:
// skipping the positivity check still left the bad block rejected, for a different reason).

fn has(findings: &[String], prefix: &str) -> bool {
    findings.iter().any(|finding| finding.starts_with(prefix))
}

fn baseline() -> Derivation {
    let d = derive(&root());
    assert!(
        judge(
            &d,
            UNEXECUTED_EVIDENCE_ALLOWANCE,
            UNEXECUTED_EVIDENCE_CEILING
        )
        .is_empty(),
        "the campaign's control must start clean, or every kill below is unattributable"
    );
    d
}

/// A deliberate pinless model, independent of whether the real CI debt is now empty.
/// Its source paths and discovery preconditions still come from the actual workspace.
fn pinless_model() -> Derivation {
    let mut d = baseline();
    let surface = d
        .targets
        .values()
        .find(|path| !d.pin_reaching.contains(*path))
        .expect("a real pin-free integration source")
        .clone();
    d.jobs = vec![CiJob {
        workflow: "planted-pinless-control.yml".to_string(),
        id: "workspace".to_string(),
        body: "      - run: cargo test --workspace\n".to_string(),
    }];
    d.rows = vec![TerminalRow {
        bead: "fln-planted-pinfree-control".to_string(),
        surfaces: [surface].into(),
        scenarios: vec!["quality_gate".to_string()],
        coarse: BTreeSet::new(),
        fine: Vec::new(),
    }];
    assert!(
        judge(&d, &[], 0).is_empty(),
        "pinless model must start clean"
    );
    d
}

fn plant_pinless_member(d: &mut Derivation) -> &'static str {
    let surface = d
        .pin_reaching
        .iter()
        .find(|path| path.contains("/tests/"))
        .expect("a real pin-reaching integration source")
        .clone();
    const BEAD: &str = "fln-planted-pinless-member";
    d.rows.push(TerminalRow {
        bead: BEAD.to_string(),
        surfaces: [surface].into(),
        scenarios: vec!["quality_gate".to_string()],
        coarse: BTreeSet::new(),
        fine: Vec::new(),
    });
    assert!(judge(d, &[BEAD], 1).is_empty());
    BEAD
}

/// A CI job that installs the pin repairs the defect — and the declaration must shrink
/// with it, in the same commit, or the guard reddens.
#[test]
fn mutant_ci_installs_the_pin_forces_the_declaration_to_shrink() {
    let mut d = pinless_model();
    let member = plant_pinless_member(&mut d);
    let workspace = d.check_sh_workspace;
    for job in &mut d.jobs {
        if !test_reach(job, workspace).is_empty() {
            job.body
                .push_str("      - run: elan toolchain install leanprover/lean4:v4.32.0\n");
        }
    }
    let findings = judge(&d, &[member], 1);
    assert!(
        has(&findings, "population-shrank:"),
        "installing the pin in the job that runs the suite must empty the population and \
         demand the declaration shrink; got {findings:?}"
    );
    assert!(
        !has(&findings, "population-grew:"),
        "a repair must not read as a new instance: {findings:?}"
    );
}

/// A new terminal row resting on an unrun suite reddens, and cannot be silenced by
/// declaring it without also raising the ceiling.
#[test]
fn mutant_a_new_row_on_a_pin_reaching_surface_reddens_and_resists_silencing() {
    let mut d = pinless_model();
    // The plant target is DERIVED, not positional. This used to take the first
    // pin-reaching test surface, which was sound only while CI ran none of them: once
    // `fe9198dd` wired the four pin-dependent suites into a job that installs the pin,
    // that first surface became CI-executed and the plant stopped being a finding — the
    // mutant passed nothing and asserted `[]`. A guard whose population is repaired out
    // from under it goes decorative, and only re-deriving the target keeps it live.
    //
    // The real population is now repaired; the explicit pinless job above supplies the
    // missing-Reference premise while this target remains derived from real source.
    let surface = d
        .pin_reaching
        .iter()
        .find(|path| path.contains("/tests/") && !run_by_ci_with_the_pin(&d, path))
        .expect(
            "at least one pin-reaching test surface that CI does not run with the pin — if \
             none remains, this mutant has nothing to plant on and must be re-aimed rather \
             than deleted",
        )
        .clone();
    d.rows.push(TerminalRow {
        bead: "fln-planted-mutant".to_string(),
        surfaces: [surface].into(),
        scenarios: vec!["quality_gate".to_string()],
        coarse: BTreeSet::new(),
        fine: Vec::new(),
    });

    let findings = judge(
        &d,
        UNEXECUTED_EVIDENCE_ALLOWANCE,
        UNEXECUTED_EVIDENCE_CEILING,
    );
    assert!(
        has(&findings, "population-grew:"),
        "a new row on an unrun pin-reaching surface must redden; got {findings:?}"
    );

    // The silencing move: declare it. The ceiling must refuse.
    let mut grown: Vec<&str> = UNEXECUTED_EVIDENCE_ALLOWANCE.to_vec();
    grown.push("fln-planted-mutant");
    let findings = judge(&d, &grown, UNEXECUTED_EVIDENCE_CEILING);
    assert!(
        !has(&findings, "population-grew:"),
        "declaring it must satisfy the membership check, or the ceiling is not what refuses"
    );
    assert!(
        has(&findings, "ceiling:"),
        "growing the declaration must trip the ceiling — that is the whole reason it is an \
         equality; got {findings:?}"
    );
}

/// The z8j.1.5 differential rig's locator, verbatim in shape: the elan root and the
/// `toolchains` segment are joined in separate calls, so no contiguous coordinate appears.
const TWO_PIECE_LOCATOR: &str = r#"
fn planted_reference_lean(tag: &str) -> Option<std::path::PathBuf> {
    let elan = std::env::var_os("ELAN_HOME")
        .map(std::path::PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|home| std::path::PathBuf::from(home).join(".elan")))?;
    let lean = elan
        .join("toolchains")
        .join(format!("leanprover--lean4---{tag}"))
        .join("bin")
        .join("lean");
    lean.is_file().then_some(lean)
}
"#;

/// The escape, reproduced and closed (bead `franken_lean-z8j.1.22`): a locator that builds
/// the elan path in two pieces matches no contiguous coordinate, and the scan must still
/// call it pin-reaching. Negative controls keep the rule from becoming "mentions elan".
#[test]
fn a_two_piece_elan_path_is_pin_reaching() {
    // The escape existed: no coordinate occurs in the planted code as a substring.
    assert!(
        !PIN_COORDINATES
            .iter()
            .any(|coordinate| code_only(TWO_PIECE_LOCATOR).contains(coordinate)),
        "the plant must not contain a contiguous coordinate, or it does not reproduce the escape"
    );
    assert!(reaches_the_pinned_reference(TWO_PIECE_LOCATOR));

    // The same in shell, as scripts/e2e/hygiene_no_mock_e2e.sh spells it.
    let shell = "ELAN_ROOT=\"${ELAN_HOME:-$HOME/.elan}\"\n\
                 LEAN=\"$ELAN_ROOT/toolchains/leanprover--lean4---$PIN_TAG/bin/lean\"\n";
    assert!(reaches_the_pinned_reference(&shell_code_only(shell)));

    // Each piece is needed, and each must be a whole path segment.
    for root in ELAN_ROOTS {
        let only_root = format!("let root = std::env::var_os(\"{root}\");\n");
        assert!(
            !reaches_the_pinned_reference(&only_root),
            "{root} alone reached"
        );
        let both = format!("{only_root}let t = \"{ELAN_TOOLCHAINS_SEGMENT}\";\n");
        assert!(
            reaches_the_pinned_reference(&both),
            "{root} + toolchains did not reach"
        );
    }
    for unrelated in [
        "let t = Path::new(\"toolchains\");\n",
        "let f = \"backup.elan\"; let t = \"toolchains\";\n",
        "let f = \".elan\"; let t = \"rust_toolchains\";\n",
        "// $HOME/.elan\nlet t = \"toolchains\";\n",
    ] {
        assert!(
            !reaches_the_pinned_reference(unrelated),
            "matched a file that does not locate the elan layout: {unrelated}"
        );
    }
}

/// The real tree: the rig the escape was found in is now in the pin-reaching set, through
/// the rule rather than a special case.
#[test]
fn the_differential_rig_is_pin_reaching_by_the_derived_rule() {
    let d = derive(&root());
    // The rig the escape was found in, and the doctor's product locator: both build the path
    // in pieces and carry no contiguous coordinate.
    for path in [
        "crates/fln-cli/tests/source_reference_differential.rs",
        "crates/fln-cli/src/lib.rs",
    ] {
        let text = d
            .surfaces
            .get(path)
            .unwrap_or_else(|| fixture_panic!("{path} is not a scanned surface"));
        assert!(
            !PIN_COORDINATES
                .iter()
                .any(|coordinate| code_only(text).contains(coordinate)),
            "{path} now names a contiguous coordinate, so it no longer tests the two-piece rule"
        );
        assert!(
            d.pin_reaching.contains(path),
            "{path} escapes the pin-reach scan"
        );
    }
}

/// A terminal row resting on a surface whose ONLY route to the pin is a two-piece path
/// reddens the join, just as a contiguous coordinate does.
///
/// Judged as a DIFFERENCE against the unplanted tree rather than from `baseline()`: the plant
/// must add a finding naming its own row whatever else the real tree reports, so an unrelated
/// red elsewhere in the population can neither mask this kill nor be mistaken for it.
#[test]
fn mutant_a_two_piece_locator_on_a_pinless_ci_surface_reddens() {
    const PLANTED: &str = "fln-planted-two-piece";
    let mut d = pinless_model();
    let surface = d
        .surfaces
        .keys()
        .find(|path| {
            path.contains("/tests/")
                && !d.pin_reaching.contains(*path)
                && run_by_ci(&d, path)
                && !run_by_ci_with_the_pin(&d, path)
        })
        .expect("a test surface CI runs without the pin that does not reach it yet")
        .clone();
    let row = TerminalRow {
        bead: PLANTED.to_string(),
        surfaces: [surface.clone()].into(),
        scenarios: vec!["quality_gate".to_string()],
        coarse: BTreeSet::new(),
        fine: Vec::new(),
    };
    let names_the_plant = |findings: &[String]| {
        findings
            .iter()
            .any(|finding| finding.starts_with("population-grew:") && finding.contains(PLANTED))
    };

    // Control: the same row on the unplanted surface is not a finding.
    let mut control = pinless_model();
    control.rows.push(row.clone());
    assert!(
        !names_the_plant(&judge(
            &control,
            UNEXECUTED_EVIDENCE_ALLOWANCE,
            UNEXECUTED_EVIDENCE_CEILING,
        )),
        "{surface} is already a finding before the plant, so the plant proves nothing"
    );

    let planted = format!("{}\n{TWO_PIECE_LOCATOR}", d.surfaces[&surface]);
    d.surfaces.insert(surface.clone(), planted);
    d.pin_reaching = pin_reaching_surfaces(&d.surfaces, &d.excluded);
    assert!(
        d.pin_reaching.contains(&surface),
        "the planted two-piece locator did not make {surface} pin-reaching"
    );
    d.rows.push(row);
    let findings = judge(
        &d,
        UNEXECUTED_EVIDENCE_ALLOWANCE,
        UNEXECUTED_EVIDENCE_CEILING,
    );
    assert!(
        names_the_plant(&findings),
        "a row on a surface that reaches the pin only through a two-piece path must redden; \
         got {findings:?}"
    );
}

/// A repair that is not accompanied by a shrink reddens: this is the direction a one-way
/// membership check would miss entirely.
#[test]
fn mutant_a_row_leaving_the_population_without_a_shrink_reddens() {
    let mut d = pinless_model();
    let member = plant_pinless_member(&mut d);
    // It must be a row that is IN the population. The first draft removed `rows[0]`, which
    // is not, so nothing changed and the mutant survived a guard that was working correctly
    // — a control that perturbs the wrong thing scores a kill it did not earn.
    let declared: BTreeSet<&str> = [member].into();
    let index = d
        .rows
        .iter()
        .position(|row| declared.contains(row.bead.as_str()))
        .expect("the population is non-empty, so some row carries a declared bead");
    let dropped = d.rows.remove(index).bead;
    let findings = judge(&d, &[member], 1);
    assert!(
        has(&findings, "population-shrank:"),
        "removing {dropped} must demand the declaration shrink; got {findings:?}"
    );
    assert!(
        findings.iter().any(|finding| finding.contains(&dropped)),
        "the finding must NAME the id to delete — a wall you cannot act on is a gate people \
         bypass; got {findings:?}"
    );
}

/// A suite removed from CI must redden as loudly as a row added to the population — the
/// second of the two directions this guard exists to bind.
///
/// Every route to the workspace suite must be severed for this mutant. `check.sh` supplies
/// the Linux gate's route, while the Windows functional lane invokes `cargo test --workspace`
/// directly. Note which finding fires: **not** the `scan:` refusal, because
/// `mandated-mutants.yml` still runs one `--test` target so *some* job still runs *some*
/// cargo test. The first version of this mutant asserted `scan:` and failed against a guard
/// that was behaving correctly. What actually catches it is `unrun:`, the empty allowance —
/// which is the assertion that has no headroom at all and therefore the one that should catch
/// it.
#[test]
fn mutant_no_ci_job_reaches_the_workspace_suite() {
    let mut d = pinless_model();
    let member = plant_pinless_member(&mut d);
    d.check_sh_workspace = false;
    for job in &mut d.jobs {
        // This leaves the job and its other command shapes intact while removing every direct
        // `cargo test` reach. Together with the one derived check.sh fact above, it changes
        // exactly the workspace-suite reachability premise that the mutant names.
        job.body = job.body.replace("cargo test", "cargo planted-test");
    }
    let findings = judge(&d, &[member], 1);
    assert!(
        has(&findings, "unrun:"),
        "severing every workspace-suite route must report every cited surface as one no CI job runs, against an \
         allowance that is empty and has never been anything else; got {findings:?}"
    );
    // And the population must EMPTY rather than persist: those rows are no longer merely
    // pinless, they are unrun, which is the stronger finding and must not be double-counted.
    assert!(
        has(&findings, "population-shrank:"),
        "the pinless population must give way to the unrun one rather than both standing; \
         got {findings:?}"
    );
}

/// The coordinates going stale must refuse, not report a repaired tree. This is the
/// broken-collector direction: `uagk` scored a campaign green while running nothing
/// because a libtest filter matched nothing and exited 0.
#[test]
fn mutant_an_empty_pin_reaching_scope_refuses_instead_of_reporting_clean() {
    let mut d = pinless_model();
    let member = plant_pinless_member(&mut d);
    d.pin_reaching.clear();
    let findings = judge(&d, &[member], 1);
    assert!(
        has(&findings, "scan:"),
        "an empty pin-reaching set is a broken scan and must refuse; got {findings:?}"
    );
    assert!(
        has(&findings, "population-shrank:"),
        "it must ALSO fail the population equality rather than silently emptying it: a scan \
         that measures nothing agrees with every declaration; got {findings:?}"
    );
}

/// The positive control on the coordinate set itself. If the sanctioned locator stops
/// matching, every negative result is vacuous and the guard must say so.
#[test]
fn mutant_a_stale_coordinate_set_is_caught_by_its_own_positive_control() {
    let mut d = baseline();
    d.pin_module = "// the locator was rewritten and names no coordinate\n".to_string();
    let findings = judge(
        &d,
        UNEXECUTED_EVIDENCE_ALLOWANCE,
        UNEXECUTED_EVIDENCE_CEILING,
    );
    assert!(
        has(&findings, "scan:"),
        "a locator that matches no coordinate must refuse; got {findings:?}"
    );
}

/// Removing the exclusion must fail LOUD rather than pass. When self-exclusion is removed
/// entirely the correct direction is a refusal on a clean tree (`fln-8zsq`).
#[test]
fn mutant_a_stale_or_vacuous_exclusion_is_refused() {
    let mut d = baseline();
    // A declared exclusion whose file no longer carries a coordinate.
    d.surfaces.insert(
        PIN_REACH_SCAN_EXCLUSIONS[0].0.to_string(),
        "// nothing here\n".to_string(),
    );
    let findings = judge(
        &d,
        UNEXECUTED_EVIDENCE_ALLOWANCE,
        UNEXECUTED_EVIDENCE_CEILING,
    );
    assert!(
        has(&findings, "exclusion:"),
        "an exclusion that no longer excludes anything must be refused as vacuous; got \
         {findings:?}"
    );
}

/// Workspace membership must come from the manifest. Equating the workspace with `crates/`
/// reports six terminal rows citing `tools/structure-guard` tests as evidence CI never
/// runs — measured, and the false positive this test exists to keep dead.
#[test]
fn mutant_members_hardcoded_to_crates_resurrects_the_tools_false_positive() {
    let mut d = baseline();
    d.members.retain(|member| member.starts_with("crates/"));
    let findings = judge(
        &d,
        UNEXECUTED_EVIDENCE_ALLOWANCE,
        UNEXECUTED_EVIDENCE_CEILING,
    );
    assert!(
        has(&findings, "unrun:"),
        "dropping tools/* from the member set must report its tests as unrun — if it does \
         not, the manifest-derived membership is not load-bearing and this guard would have \
         shipped six false positives; got {findings:?}"
    );
    assert!(
        findings
            .iter()
            .any(|finding| finding.contains("tools/structure-guard")),
        "the finding must name the surfaces that dropped out; got {findings:?}"
    );
}

/// Every test CI compiles and never runs is declared with what compensates for it.
#[test]
fn every_ignored_producer_is_declared_with_its_compensating_mechanism() {
    let d = derive(&root());
    eprintln!(
        "ci-execution-join: ignored_tests={} (attribute-counted, not token-counted)",
        d.ignored.len()
    );
    let findings = judge_ignored(&d, IGNORED_PRODUCER_ALLOWANCE, IGNORED_PRODUCER_CEILING);
    assert!(
        findings.is_empty(),
        "the ignored-producer class (bead franken_lean-ignored-producer-class-unguarded-t4u1):\n  - {}",
        findings.join("\n  - ")
    );
}

/// **The mutant that would have caught this guard's own wrong number.**
///
/// Until `974fcc5a` the module doc above said "fifteen `#[ignore]`d tests". There are five.
/// The number came from counting the token, which `kernel_replay.rs` alone mentions many
/// times in module docs, doc comments, an assertion message, and one guard's own *needle*.
/// So the control is not "does the count look right" — it is: **inject every shape of
/// mention and require the count not to move.**
#[test]
fn mutant_discussing_the_attribute_must_not_change_the_count() {
    let mut d = baseline_ignored();
    let before = d.ignored.len();

    let discussion = "\
//! The corpus lane is `#[ignore]`d for cost.\n\
/// `#[ignore]`d because it edits tracked source.\n\
fn talks_about_it() {\n\
    let gated = body.contains(\"#[ignore\");\n\
    assert!(gated, \"the campaign is #[ignore]d, so the filter matches nothing\");\n\
}\n";
    d.surfaces.insert(
        "crates/fln-planted/tests/discussion.rs".to_string(),
        discussion.to_string(),
    );
    let recounted: BTreeSet<(String, String)> = d
        .surfaces
        .iter()
        .flat_map(|(path, text)| {
            ignored_tests(text)
                .into_iter()
                .map(|(name, _)| (path.clone(), name))
        })
        .collect();
    assert_eq!(
        recounted.len(),
        before,
        "five shapes of MENTION were injected and the count moved. Counting the token \
         rather than the attribute is exactly how this guard's own documentation came to \
         claim fifteen; recounted {recounted:?}"
    );

    // And the positive half: one real attribute must move it by exactly one.
    d.surfaces.insert(
        "crates/fln-planted/tests/real.rs".to_string(),
        format!("{discussion}#[ignore = \"cost\"]\nfn real_lane() {{}}\n"),
    );
    let recounted: BTreeSet<(String, String)> = d
        .surfaces
        .iter()
        .flat_map(|(path, text)| {
            ignored_tests(text)
                .into_iter()
                .map(|(name, _)| (path.clone(), name))
        })
        .collect();
    assert_eq!(
        recounted.len(),
        before + 1,
        "a real attribute must be counted, or the scan is blind rather than precise"
    );
}

fn baseline_ignored() -> Derivation {
    let d = derive(&root());
    assert!(
        judge_ignored(&d, IGNORED_PRODUCER_ALLOWANCE, IGNORED_PRODUCER_CEILING).is_empty(),
        "the campaign's control must start clean, or every kill below is unattributable"
    );
    d
}

/// A sixth `#[ignore]` reddens until its author says what compensates it, and declaring it
/// costs a visible edit to the ceiling.
#[test]
fn mutant_a_new_ignore_reddens_and_resists_silent_declaration() {
    let mut d = baseline_ignored();
    d.ignored.insert((
        "crates/fln-planted/tests/new_lane.rs".to_string(),
        "an_expensive_new_lane".to_string(),
    ));
    let findings = judge_ignored(&d, IGNORED_PRODUCER_ALLOWANCE, IGNORED_PRODUCER_CEILING);
    assert!(
        has(&findings, "ignored-undeclared:"),
        "a sixth ignored test must redden; got {findings:?}"
    );

    let mut grown: Vec<(&str, &str, &str)> = IGNORED_PRODUCER_ALLOWANCE.to_vec();
    grown.push((
        "crates/fln-planted/tests/new_lane.rs",
        "an_expensive_new_lane",
        "nothing yet",
    ));
    let findings = judge_ignored(&d, &grown, IGNORED_PRODUCER_CEILING);
    assert!(
        !has(&findings, "ignored-undeclared:"),
        "declaring it must satisfy membership, or the ceiling is not what refuses"
    );
    assert!(
        has(&findings, "ignored-ceiling:"),
        "growing the declaration must trip the ceiling; got {findings:?}"
    );
}

/// Un-ignoring a test forces the declaration to shrink with it.
#[test]
fn mutant_un_ignoring_a_test_forces_the_declaration_to_shrink() {
    let mut d = baseline_ignored();
    let removed = d
        .ignored
        .iter()
        .next()
        .cloned()
        .expect("the ignored set is non-empty");
    d.ignored.remove(&removed);
    let findings = judge_ignored(&d, IGNORED_PRODUCER_ALLOWANCE, IGNORED_PRODUCER_CEILING);
    assert!(
        has(&findings, "ignored-stale:"),
        "a declaration that outlived its ignore must redden; got {findings:?}"
    );
    assert!(
        findings.iter().any(|f| f.contains(&removed.1)),
        "the finding must NAME the entry to delete; got {findings:?}"
    );
}

/// An empty scan refuses rather than agreeing with every declaration.
#[test]
fn mutant_an_empty_ignore_scan_refuses_instead_of_reporting_clean() {
    let mut d = baseline_ignored();
    d.ignored.clear();
    let findings = judge_ignored(&d, IGNORED_PRODUCER_ALLOWANCE, IGNORED_PRODUCER_CEILING);
    assert!(
        has(&findings, "ignored-scan:"),
        "a scan finding nothing is broken, not clean; got {findings:?}"
    );
}

/// A declaration whose mechanism is blank declares nothing.
#[test]
fn mutant_a_blank_compensating_mechanism_is_refused() {
    let d = baseline_ignored();
    let mut blank: Vec<(&str, &str, &str)> = IGNORED_PRODUCER_ALLOWANCE.to_vec();
    blank[0].2 = "   ";
    let findings = judge_ignored(&d, &blank, IGNORED_PRODUCER_CEILING);
    assert!(
        has(&findings, "ignored-vacuous:"),
        "an empty mechanism must be refused; got {findings:?}"
    );
}

/// A cited scenario that is not registered has nothing checking its step order.
#[test]
fn mutant_an_unregistered_e2e_scenario_reddens() {
    let mut d = baseline();
    d.rows.push(TerminalRow {
        bead: "fln-planted-scenario".to_string(),
        surfaces: BTreeSet::new(),
        scenarios: vec!["a_lane_nobody_registered".to_string()],
        coarse: BTreeSet::new(),
        fine: Vec::new(),
    });
    let findings = judge(
        &d,
        UNEXECUTED_EVIDENCE_ALLOWANCE,
        UNEXECUTED_EVIDENCE_CEILING,
    );
    assert!(
        has(&findings, "e2e:"),
        "citing an unregistered scenario must redden; got {findings:?}"
    );
}

// ---------------------------------------------------------------------------
// Granularity: the guard, and the campaign against it
// ---------------------------------------------------------------------------

/// Terminal rows state their evidence at the granularity that runs, or are declared.
#[test]
fn terminal_rows_do_not_state_evidence_coarser_than_the_unit_that_runs() {
    let d = derive(&root());
    let findings = judge_granularity(
        &d,
        FILE_GRANULAR_EVIDENCE_ALLOWANCE,
        FILE_GRANULAR_EVIDENCE_CEILING,
    );
    assert!(findings.is_empty(), "{}", findings.join("\n\n"));
}

/// One field of the ignored-producer census line, e.g. `rows=9`.
///
/// Panics rather than defaulting: a missing field must fail loudly, not read as zero and satisfy
/// whatever comparison it feeds.
fn census_field(line: &str, key: &str) -> String {
    line.split_whitespace()
        .find_map(|token| {
            token
                .strip_prefix(key)
                .and_then(|rest| rest.strip_prefix('='))
        })
        .unwrap_or_else(|| fixture_panic!("census line carries no `{key}=` field: {line}"))
        .to_string()
}

/// The ignored-producer citation census is derived, not transcribed.
///
/// The sentence this replaces said "ten terminal rows" where ten was the count of
/// **(row, surface) citations** and the rows were nine — `franken_lean-kxbj` cites two surfaces.
/// Re-derived at `5f7e44ad`, the commit that sentence cites as its measurement: nine there too,
/// so it was never true rather than having drifted. Both units are checked here so neither can be
/// stated without the other.
///
/// **The marker is assembled with `concat!` so this function's own body does not contain it.**
/// `fln-8zsq` planted a mutant that gutted the site it cared about and survived because the needle
/// also appeared inside the guard; requiring exactly one occurrence is only meaningful when the
/// scanner's own text is outside its search space.
#[test]
fn the_ignored_producer_citation_census_matches_the_measured_population() {
    let d = derive(&root());
    let marker = concat!("ignored-producer-citation", "-census: ");

    let occurrences = d.own_source.matches(marker).count();
    assert_eq!(
        occurrences, 1,
        "the census line must appear exactly once in this file; found {occurrences}. Two copies \
         are a transcription, which is the defect this census exists to remove."
    );
    let line = d
        .own_source
        .lines()
        .find(|line| line.contains(marker))
        .expect("the occurrence count above proves the line is present");

    let surfaces: BTreeSet<&str> = IGNORED_PRODUCER_ALLOWANCE
        .iter()
        .map(|(surface, _, _)| *surface)
        .collect();
    let mut rows_citing: BTreeSet<&str> = BTreeSet::new();
    let mut citations = 0usize;
    for row in &d.rows {
        for surface in &row.coarse {
            if surfaces.contains(surface.as_str()) {
                citations += 1;
                rows_citing.insert(row.bead.as_str());
            }
        }
    }

    // Anti-vacuity, and it is reachable rather than decorative: if the terminal-row derivation
    // or the `coarse` classification breaks, every count below collapses to zero and every
    // comparison would pass against a census line edited to match. A broken scan is not a tree
    // in which no row cites an ignored producer.
    assert!(
        !surfaces.is_empty(),
        "IGNORED_PRODUCER_ALLOWANCE names no surfaces; the census cannot be derived"
    );
    assert!(
        !d.rows.is_empty(),
        "the terminal-row derivation returned nothing, which is a broken scan"
    );
    assert!(
        citations > 0,
        "no terminal row cites any of the {} ignored-producer surfaces. That is the scan \
         breaking, not a repaired population — a genuine repair empties the ALLOWANCE too, and \
         this assertion is what forces that to be a deliberate edit.",
        surfaces.len()
    );

    let declared: BTreeSet<&str> = FILE_GRANULAR_EVIDENCE_ALLOWANCE.iter().copied().collect();
    let undeclared: Vec<&&str> = rows_citing.difference(&declared).collect();

    assert_eq!(
        census_field(line, "surfaces"),
        surfaces.len().to_string(),
        "census `surfaces` disagrees with IGNORED_PRODUCER_ALLOWANCE"
    );
    assert_eq!(
        census_field(line, "rows"),
        rows_citing.len().to_string(),
        "census `rows` disagrees with the measured terminal rows: {rows_citing:?}"
    );
    assert_eq!(
        census_field(line, "citations"),
        citations.to_string(),
        "census `citations` disagrees with the measured (row, surface) pairs. These two numbers \
         differ whenever one row cites two surfaces, and confusing them is what put the wrong \
         figure in this file."
    );
    assert_eq!(
        census_field(line, "all-rows-declared"),
        undeclared.is_empty().to_string(),
        "census `all-rows-declared` disagrees; undeclared rows: {undeclared:?}"
    );
}

/// The stem the legacy `cargo-test:<stem>` kind is keyed by is still an identity.
///
/// The map this asserts over is the *repaired* one. Its predecessor took every `.rs` beneath a
/// `tests/` tree and so carried the stem `mod` three times over, last insert winning — a key
/// denoting no cargo target and colliding three ways, live and unnoticed at `29852ec1`.
#[test]
fn the_cargo_test_stem_is_still_an_identity() {
    let d = derive(&root());
    let collisions: Vec<&(String, String)> = d
        .granularity_preconditions
        .iter()
        .filter(|(_, reason)| reason.contains("shares its package and file stem"))
        .collect();
    assert!(
        collisions.is_empty(),
        "`cargo-test:<package>::<stem>` is keyed by package and file stem and these targets share one, so the key \
         has stopped being an identity: {collisions:?}"
    );
    assert!(
        d.targets.len() >= 70,
        "the target scan resolved only {} targets against 75 at 29852ec1 — a collapsed map \
         makes the assertion above vacuous",
        d.targets.len()
    );
    assert!(
        !d.targets.keys().any(|(_, stem)| stem == "mod"),
        "`mod` is back in the target map, so the scan is ingesting `tests/common/mod.rs` \
         modules again — that key denotes no cargo target and collides three ways"
    );
}

fn granularity_findings(d: &Derivation) -> Vec<String> {
    judge_granularity(
        d,
        FILE_GRANULAR_EVIDENCE_ALLOWANCE,
        FILE_GRANULAR_EVIDENCE_CEILING,
    )
}

fn fires(findings: &[String], prefix: &str) -> bool {
    findings.iter().any(|finding| finding.starts_with(prefix))
}

fn a_coarse_row(d: &mut Derivation) -> &mut TerminalRow {
    d.rows
        .iter_mut()
        .find(|row| !row.coarse.is_empty())
        .expect("at least one terminal row cites a surface coarsely")
}

#[test]
fn granularity_mutant_a_new_file_granular_row_is_caught() {
    let mut d = derive(&root());
    let stem = d.targets.values().next().expect("targets").clone();
    d.rows.push(TerminalRow {
        bead: "planted-row-citing-a-file".to_string(),
        surfaces: BTreeSet::new(),
        scenarios: Vec::new(),
        coarse: BTreeSet::from([stem]),
        fine: Vec::new(),
    });
    let findings = granularity_findings(&d);
    assert!(fires(&findings, "granularity-grew"), "{findings:?}");
}

#[test]
fn granularity_mutant_a_migration_that_did_not_shrink_the_declaration_is_caught() {
    let mut d = derive(&root());
    a_coarse_row(&mut d).coarse.clear();
    let findings = granularity_findings(&d);
    assert!(fires(&findings, "granularity-shrank"), "{findings:?}");
}

#[test]
fn granularity_mutant_a_grown_declaration_is_caught_by_the_ceiling() {
    let d = derive(&root());
    let mut grown: Vec<&str> = FILE_GRANULAR_EVIDENCE_ALLOWANCE.to_vec();
    grown.push("planted-extra-id");
    let findings = judge_granularity(&d, &grown, FILE_GRANULAR_EVIDENCE_CEILING);
    assert!(fires(&findings, "granularity-ceiling"), "{findings:?}");
}

#[test]
fn granularity_mutant_an_empty_target_scan_refuses_instead_of_passing() {
    let mut d = derive(&root());
    d.targets.clear();
    d.target_tests.clear();
    let findings = granularity_findings(&d);
    assert!(fires(&findings, "granularity-scan"), "{findings:?}");
}

#[test]
fn granularity_mutant_a_manifest_that_defeats_autodiscovery_is_caught() {
    let mut d = derive(&root());
    d.granularity_preconditions.push((
        "crates/fln-planted/Cargo.toml".to_string(),
        "declares an explicit [[test]] target section".to_string(),
    ));
    let findings = granularity_findings(&d);
    assert!(fires(&findings, "granularity-derivation"), "{findings:?}");
}

#[test]
fn granularity_mutant_a_collapsed_fanout_refuses_instead_of_reporting_a_repair() {
    let mut d = derive(&root());
    for names in d.target_tests.values_mut() {
        names.clear();
    }
    d.lib_tests.clear();
    let findings = granularity_findings(&d);
    assert!(fires(&findings, "granularity-fanout"), "{findings:?}");
}

#[test]
fn granularity_mutant_a_citation_naming_no_such_function_cannot_leave_the_population() {
    let mut d = derive(&root());
    let row = a_coarse_row(&mut d);
    row.coarse.clear();
    row.fine
        .push("test:fln-conformance::kernel_replay::no_such_function".to_string());
    let findings = granularity_findings(&d);
    assert!(fires(&findings, "granularity-unbound"), "{findings:?}");
}

/// A real test in `admit/k_like.rs`, spelled as libtest runs it: `k_like::<fn>`.
fn a_file_module_test(d: &Derivation) -> String {
    d.target_tests[&("fln-checker".to_string(), "admit".to_string())]
        .iter()
        .find(|name| name.starts_with("k_like::"))
        .unwrap_or_else(|| fixture_panic!("admit/k_like.rs declares no indexed test"))
        .clone()
}

fn unbound_for(findings: &[String], citation: &str) -> bool {
    findings
        .iter()
        .any(|finding| finding.starts_with("granularity-unbound") && finding.contains(citation))
}

/// The control for the file-module admission. The real `admit` target's `#[path]` children
/// are derived, and a citation at the path libtest runs a child's test under binds.
#[test]
fn granularity_control_a_citation_into_a_path_submodule_is_bound() {
    let mut d = derive(&root());
    let modules = &d.target_modules[&("fln-checker".to_string(), "admit".to_string())];
    assert_eq!(
        modules.get("k_like").map(String::as_str),
        Some("crates/fln-checker/tests/admit/k_like.rs"),
        "{modules:?}"
    );
    let citation = format!("test:fln-checker::admit::{}", a_file_module_test(&d));
    a_coarse_row(&mut d).fine.push(citation.clone());
    let findings = granularity_findings(&d);
    assert!(
        !unbound_for(&findings, &citation),
        "{citation} must resolve: {findings:?}"
    );
}

/// Every file module below the test-target root at `root`, keyed by the module path libtest
/// prints. rustc looks for a `#[path]` file, and for the children of a crate root, a `mod.rs`
/// or a file that itself came through `#[path]`, in the declaring file's directory; the
/// children of an ordinary `<name>.rs` live in `<name>/`.
fn nested_file_modules(
    root: &str,
    surfaces: &BTreeMap<String, String>,
) -> BTreeMap<String, String> {
    let mut found = BTreeMap::new();
    // (file, module path of that file, whether its children live beside it)
    let mut work = vec![(root.to_string(), String::new(), true)];
    while let Some((file, prefix, beside)) = work.pop() {
        let Some((directory, name)) = file.rsplit_once('/') else {
            continue;
        };
        let children = if beside {
            directory.to_string()
        } else {
            format!("{directory}/{}", name.trim_end_matches(".rs"))
        };
        for module in file_module_declarations(&surfaces[&file]) {
            // (candidate file, whether that file's own children live beside it)
            let candidates = match &module.path {
                Some(relative) if relative.split('/').any(|part| part == "..") => Vec::new(),
                Some(relative) => vec![(format!("{directory}/{relative}"), true)],
                None => vec![
                    (format!("{children}/{}.rs", module.name), false),
                    (format!("{children}/{}/mod.rs", module.name), true),
                ],
            };
            let Some((child, child_beside)) = candidates
                .into_iter()
                .find(|(candidate, _)| surfaces.contains_key(candidate))
            else {
                continue;
            };
            let module_path = if prefix.is_empty() {
                module.name
            } else {
                format!("{prefix}::{}", module.name)
            };
            // rustc refuses a file that includes itself; the visited test only bounds the walk.
            if found.insert(module_path.clone(), child.clone()).is_none()
                && module_path.split("::").count() < 16
            {
                work.push((child, module_path, child_beside));
            }
        }
    }
    found
}

/// The three places rustc looks for a nested module's file, on planted sources, with the
/// neighbouring wrong place beside each: only the right one is indexed.
#[test]
fn nested_file_modules_follow_the_rustc_path_rule() {
    let surfaces: BTreeMap<String, String> = [
        (
            "t/tests/a.rs",
            "#[path = \"a/b.rs\"]\nmod b;\nmod c;\nmod d;\n",
        ),
        // Came through `#[path]`: its children live beside it.
        (
            "t/tests/a/b.rs",
            "mod inner;\n#[path = \"x.rs\"]\nmod renamed;\n",
        ),
        ("t/tests/a/inner.rs", ""),
        ("t/tests/a/b/inner.rs", ""),
        ("t/tests/a/x.rs", ""),
        // An ordinary file: its children live in `c/`.
        ("t/tests/c.rs", "mod inner;\n"),
        ("t/tests/c/inner.rs", ""),
        ("t/tests/inner.rs", ""),
        // A `mod.rs`: beside it again.
        ("t/tests/d/mod.rs", "mod inner;\nmod absent;\n"),
        ("t/tests/d/inner.rs", ""),
    ]
    .into_iter()
    .map(|(path, source)| (path.to_string(), source.to_string()))
    .collect();
    let found = nested_file_modules("t/tests/a.rs", &surfaces);
    let found: Vec<(&str, &str)> = found
        .iter()
        .map(|(module, file)| (module.as_str(), file.as_str()))
        .collect();
    assert_eq!(
        found,
        [
            ("b", "t/tests/a/b.rs"),
            ("b::inner", "t/tests/a/inner.rs"),
            ("b::renamed", "t/tests/a/x.rs"),
            ("c", "t/tests/c.rs"),
            ("c::inner", "t/tests/c/inner.rs"),
            ("d", "t/tests/d/mod.rs"),
            ("d::inner", "t/tests/d/inner.rs"),
        ]
    );
}

/// A real two-level citation binds at the path libtest prints, and the same function without
/// its inner module, or a name that module does not declare, stays unbound.
#[test]
fn granularity_control_a_citation_two_modules_deep_is_bound_and_its_neighbours_are_not() {
    let mut d = derive(&root());
    let target = ("fln".to_string(), "source_module_artifacts".to_string());
    let test = d.target_tests[&target]
        .iter()
        .find_map(|name| name.strip_prefix("classes::executable::"))
        .unwrap_or_else(|| fixture_panic!("classes/executable.rs declares no indexed test"))
        .to_string();
    let base = "test:fln::source_module_artifacts::classes";
    let bound = format!("{base}::executable::{test}");
    let skipped = format!("{base}::{test}");
    let unknown = format!("{base}::executable::no_such_function");
    a_coarse_row(&mut d)
        .fine
        .extend([bound.clone(), skipped.clone(), unknown.clone()]);
    let findings = granularity_findings(&d);
    assert!(!unbound_for(&findings, &bound), "{findings:?}");
    assert!(unbound_for(&findings, &skipped), "{findings:?}");
    assert!(unbound_for(&findings, &unknown), "{findings:?}");
}

/// The admission names functions, never modules: a citation into a real file module naming a
/// function that module does not declare stays unbound.
#[test]
fn granularity_mutant_a_submodule_citation_naming_no_such_function_is_caught() {
    let mut d = derive(&root());
    let citation = "test:fln-checker::admit::k_like::no_such_function".to_string();
    a_coarse_row(&mut d).fine.push(citation.clone());
    let findings = granularity_findings(&d);
    assert!(unbound_for(&findings, &citation), "{findings:?}");
}

/// The `#[ignore]` on a file module's test sits in the module's own file. A join that still
/// looked in the target root would let an ignored function bind as a running one.
#[test]
fn granularity_mutant_a_submodule_citation_naming_an_ignored_function_is_caught() {
    let mut d = derive(&root());
    let function = a_file_module_test(&d);
    let bare = function
        .strip_prefix("k_like::")
        .unwrap_or_else(|| fixture_panic!("{function} is not a k_like test"))
        .to_string();
    d.ignored
        .insert(("crates/fln-checker/tests/admit/k_like.rs".to_string(), bare));
    let citation = format!("test:fln-checker::admit::{function}");
    a_coarse_row(&mut d).fine.push(citation.clone());
    let findings = granularity_findings(&d);
    assert!(
        findings
            .iter()
            .any(|f| f.starts_with("granularity-ignored") && f.contains(&citation)),
        "{findings:?}"
    );
}

/// Without the admission the citation is unbound again, so the control above passes because of
/// the admission and not because the citation was always resolvable.
#[test]
fn granularity_mutant_dropping_the_file_module_admission_unbinds_the_citation_again() {
    let mut d = derive(&root());
    let citation = format!("test:fln-checker::admit::{}", a_file_module_test(&d));
    d.target_modules.clear();
    for names in d.target_tests.values_mut() {
        names.retain(|name| !name.contains("::"));
    }
    a_coarse_row(&mut d).fine.push(citation.clone());
    let findings = granularity_findings(&d);
    assert!(unbound_for(&findings, &citation), "{findings:?}");
}

/// The control for the nested-workspace admission: `fln-epoch-lab` really is derived, so the
/// two cells below are about the rule rather than about a set that was empty all along.
#[test]
fn the_check_sh_manifest_packages_are_derived_and_not_empty() {
    let d = derive(&root());
    assert!(
        d.ci_manifest_packages.contains("fln-epoch-lab"),
        "scripts/check.sh runs `cargo test --manifest-path tribunal/epoch-lab/Cargo.toml`, so \
         its package must be derived; got {:?}",
        d.ci_manifest_packages
    );
    // Not a walk for manifests: a nested package nothing runs must NOT appear. Without this the
    // admission would be "any manifest on disk", which is the weakening the derivation avoids.
    assert!(
        !d.ci_manifest_packages
            .contains("kernel-ownership-publisher"),
        "tools/structure-guard/kernel-ownership-publisher is outside the root globs too, but no \
         check.sh `cargo test` stage names its manifest, so it must not be admitted: {:?}",
        d.ci_manifest_packages
    );
}

/// A citation into a package outside the root workspace resolves **only** while check.sh runs
/// its tests. This is the repair for the false `granularity-unbound` on `franken_lean-8g7q`.
#[test]
fn granularity_control_a_package_check_sh_runs_by_manifest_path_is_bound() {
    let mut d = derive(&root());
    let row = a_coarse_row(&mut d);
    row.coarse.clear();
    row.fine
        .push("test:fln-epoch-lab::derived_input_provenance::any_name_at_all".to_string());
    let findings = granularity_findings(&d);
    // Scoped to THIS citation rather than to an empty findings list. The live tree may carry
    // unrelated findings from other panes' rows, and a control asserting global cleanliness
    // fails for their reasons — which is how a passing guard gets read as a broken one.
    assert!(
        !findings
            .iter()
            .any(|f| f.starts_with("granularity-unbound") && f.contains("fln-epoch-lab")),
        "a package whose tests check.sh runs by --manifest-path must not be reported unbound: \
         {findings:?}"
    );
}

/// Gut it: drop the derived set and the same citation must go unbound again. Without this the
/// cell above could pass because nothing ever fires, and the admission would be untested.
#[test]
fn granularity_mutant_dropping_the_manifest_path_admission_unbinds_the_citation_again() {
    let mut d = derive(&root());
    d.ci_manifest_packages.clear();
    let row = a_coarse_row(&mut d);
    row.coarse.clear();
    row.fine
        .push("test:fln-epoch-lab::derived_input_provenance::any_name_at_all".to_string());
    let findings = granularity_findings(&d);
    assert!(
        findings
            .iter()
            .any(|f| f.starts_with("granularity-unbound") && f.contains("fln-epoch-lab")),
        "with the admission emptied the citation must be unbound again: {findings:?}"
    );
}

/// And the guard is not weakened for packages nothing runs: an invented package stays unbound
/// whether or not the admission set exists.
#[test]
fn granularity_mutant_a_package_no_stage_runs_is_still_unbound() {
    let mut d = derive(&root());
    let row = a_coarse_row(&mut d);
    row.coarse.clear();
    row.fine
        .push("test:fln-not-a-package-anywhere::some_target::some_fn".to_string());
    let findings = granularity_findings(&d);
    assert!(
        findings
            .iter()
            .any(|f| f.starts_with("granularity-unbound")
                && f.contains("fln-not-a-package-anywhere")),
        "{findings:?}"
    );
}

#[test]
fn granularity_mutant_a_lib_citation_naming_no_such_function_is_caught() {
    let mut d = derive(&root());
    let row = a_coarse_row(&mut d);
    row.coarse.clear();
    row.fine
        .push("test:fln-env::lib::extensions::tests::no_such_unit_test".to_string());
    let findings = granularity_findings(&d);
    assert!(fires(&findings, "granularity-unbound"), "{findings:?}");
}

#[test]
fn granularity_mutant_a_lib_citation_at_the_wrong_module_path_is_caught() {
    let d0 = derive(&root());
    // A real function, deliberately cited under a module prefix that is not its file's.
    let (prefix, function) = d0
        .lib_tests
        .get("fln-env")
        .expect("fln-env declares lib unit tests")
        .iter()
        .find(|(prefix, _)| !prefix.is_empty())
        .expect("a non-root module carries a unit test")
        .clone();
    let mut d = derive(&root());
    let row = a_coarse_row(&mut d);
    row.coarse.clear();
    row.fine.push(format!(
        "test:fln-env::lib::not_{prefix}::tests::{function}"
    ));
    let findings = granularity_findings(&d);
    assert!(fires(&findings, "granularity-unbound"), "{findings:?}");
}

#[test]
fn granularity_mutant_a_citation_naming_no_such_target_is_caught() {
    let mut d = derive(&root());
    d.rows[0]
        .fine
        .push("test:fln-conformance::no_such_target::f".to_string());
    let findings = granularity_findings(&d);
    assert!(fires(&findings, "granularity-unbound"), "{findings:?}");
}

#[test]
fn granularity_mutant_a_citation_with_the_wrong_package_is_caught() {
    let mut d = derive(&root());
    d.rows[0]
        .fine
        .push("test:fln-kernel::kernel_replay::prelude_replays_through_the_kernel".to_string());
    let findings = granularity_findings(&d);
    assert!(fires(&findings, "granularity-unbound"), "{findings:?}");
}

#[test]
fn granularity_mutant_a_malformed_citation_is_a_finding_not_a_shrug() {
    let mut d = derive(&root());
    d.rows[0].fine.push("test:kernel_replay".to_string());
    let findings = granularity_findings(&d);
    assert!(fires(&findings, "granularity-unbound"), "{findings:?}");
}

/// Every disclosed limitation names what must stay true for it, and that thing still is.
#[test]
fn every_residue_item_names_a_premise_and_every_premise_still_holds() {
    let d = derive(&root());
    println!(
        "ci-execution-join: residue_items={:?} declared={} undecidable={}",
        residue_items(&d.own_source),
        RESIDUE_PREMISES.len(),
        RESIDUE_UNDECIDABLE_CEILING
    );
    let findings = judge_residue(&d, RESIDUE_PREMISES, RESIDUE_UNDECIDABLE_CEILING);
    assert!(
        findings.is_empty(),
        "a disclosed unknown is a claim and it rots like one \
         (franken_lean-ignored-citation-scored-a-repair-f2t9):\n  - {}",
        findings.join("\n  - ")
    );
}

fn residue_findings(d: &Derivation) -> Vec<String> {
    judge_residue(d, RESIDUE_PREMISES, RESIDUE_UNDECIDABLE_CEILING)
}

#[test]
fn residue_mutant_a_grown_declaration_is_caught_by_the_ceiling() {
    let d = derive(&root());
    let mut grown: Vec<(usize, Premise)> = RESIDUE_PREMISES.to_vec();
    grown.push((2, Premise::Undecidable("a third unwatched disclosure")));
    let findings = judge_residue(&d, &grown, RESIDUE_UNDECIDABLE_CEILING);
    assert!(fires(&findings, "residue-ceiling"), "{findings:?}");
}

#[test]
fn residue_mutant_a_blank_undecidable_reason_is_refused() {
    let d = derive(&root());
    let blanked: Vec<(usize, Premise)> = RESIDUE_PREMISES
        .iter()
        .map(|(item, premise)| match premise {
            Premise::Undecidable(_) => (*item, Premise::Undecidable("   ")),
            other => (*item, *other),
        })
        .collect();
    let findings = judge_residue(&d, &blanked, RESIDUE_UNDECIDABLE_CEILING);
    assert!(fires(&findings, "residue-vacuous"), "{findings:?}");
}

/// The judge-level form of the unknown-premise refusal. The direct assertion on
/// [`premise_holds`] below is not enough: gutting the judge's own arm leaves it passing, which
/// is the independent-gut protocol's whole point.
#[test]
fn residue_mutant_a_premise_id_nothing_evaluates_is_caught_by_the_judge() {
    let d = derive(&root());
    let swapped: Vec<(usize, Premise)> = RESIDUE_PREMISES
        .iter()
        .map(|(item, premise)| match premise {
            Premise::Derived(_) => (*item, Premise::Derived("a-premise-nobody-computes")),
            other => (*item, *other),
        })
        .collect();
    let findings = judge_residue(&d, &swapped, RESIDUE_UNDECIDABLE_CEILING);
    assert!(fires(&findings, "residue-unknown-premise"), "{findings:?}");
}

#[test]
fn residue_mutant_a_new_item_with_no_premise_is_caught() {
    let mut d = derive(&root());
    d.own_source = d.own_source.replace(
        "//! 5. **`--skip`",
        "//! 6. **A limitation nobody bound.** Stated and unwatched.\n//! 5. **`--skip`",
    );
    let findings = residue_findings(&d);
    assert!(fires(&findings, "residue-unbound"), "{findings:?}");
}

#[test]
fn residue_mutant_a_premise_for_a_deleted_item_is_caught() {
    let mut d = derive(&root());
    d.own_source = d.own_source.replace("//! 5. **`--skip`", "//! **`--skip`");
    let findings = residue_findings(&d);
    assert!(fires(&findings, "residue-stale"), "{findings:?}");
}

#[test]
fn residue_mutant_an_override_landing_flips_item_2s_premise() {
    let mut d = derive(&root());
    d.granularity_preconditions.push((
        "crates/fln-planted/Cargo.toml".to_string(),
        "declares an explicit [[test]] target section".to_string(),
    ));
    let findings = residue_findings(&d);
    assert!(fires(&findings, "residue-premise-flipped"), "{findings:?}");
}

#[test]
fn residue_mutant_a_job_running_only_a_submode_flips_item_3s_premise() {
    let mut d = derive(&root());
    d.jobs.push(CiJob {
        workflow: ".github/workflows/planted.yml".to_string(),
        id: "submode-only".to_string(),
        body: "    - run: ./scripts/check.sh --self-test\n".to_string(),
    });
    let findings = residue_findings(&d);
    assert!(fires(&findings, "residue-premise-flipped"), "{findings:?}");
}

#[test]
fn residue_mutant_a_narrowed_skip_flips_item_5s_premise() {
    let mut d = derive(&root());
    d.check_sh
        .push_str("\n  run_stage test cargo test --locked -p fln-kernel -- --skip planted\n");
    let findings = residue_findings(&d);
    assert!(fires(&findings, "residue-premise-flipped"), "{findings:?}");
}

/// The other direction on item 5, and the one a "does a `--skip` exist" check would miss:
/// the site VANISHING is also a flip, because the item then names something that is not there.
#[test]
fn residue_mutant_the_skip_site_vanishing_is_also_a_flip() {
    let mut d = derive(&root());
    d.check_sh = d.check_sh.replace("--skip", "--planted-was-skip");
    let findings = residue_findings(&d);
    assert!(fires(&findings, "residue-premise-flipped"), "{findings:?}");
}

#[test]
fn residue_mutant_an_unevaluated_premise_id_is_refused() {
    let d = derive(&root());
    assert!(
        premise_holds(&d, "a-premise-nobody-computes").is_none(),
        "an unknown id must be unevaluated, not silently true"
    );
}

#[test]
fn residue_mutant_a_collapsed_doc_scan_refuses_instead_of_reporting_clean() {
    let mut d = derive(&root());
    d.own_source = d
        .own_source
        .replace("# What could not be derived", "# Something else");
    let findings = residue_findings(&d);
    assert!(fires(&findings, "residue-scan"), "{findings:?}");
}

/// The positive control: the real tree satisfies every premise, so none of the mutants above
/// is riding on a guard that reddens regardless.
#[test]
fn residue_control_the_real_tree_holds_every_derived_premise() {
    let d = derive(&root());
    for (item, premise) in RESIDUE_PREMISES {
        if let Premise::Derived(id) = premise {
            assert_eq!(
                premise_holds(&d, id),
                Some(true),
                "residue item {item}'s premise {id:?} must hold on the real tree"
            );
        }
    }
    assert!(
        residue_items(&d.own_source).len() >= 5,
        "the residue scan found {} items; the header carries five and a collapsed scan makes \
         every assertion above vacuous",
        residue_items(&d.own_source).len()
    );
}

/// The name of an `#[ignore]`d test in `kernel_replay`, taken from the derivation rather than
/// written down, so a rename moves this with it.
fn an_ignored_function(d: &Derivation, surface: &str) -> String {
    d.ignored
        .iter()
        .find(|(where_, _)| where_ == surface)
        .map(|(_, function)| function.clone())
        .unwrap_or_else(|| fixture_panic!("{surface} declares no `#[ignore]`d test"))
}

#[test]
fn granularity_mutant_a_citation_naming_an_ignored_function_cannot_leave_the_population() {
    let mut d = derive(&root());
    let function = an_ignored_function(&d, "crates/fln-conformance/tests/kernel_replay.rs");
    let row = a_coarse_row(&mut d);
    row.coarse.clear();
    row.fine
        .push(format!("test:fln-conformance::kernel_replay::{function}"));
    let findings = granularity_findings(&d);
    assert!(fires(&findings, "granularity-ignored"), "{findings:?}");
}

#[test]
fn granularity_mutant_a_lib_citation_naming_an_ignored_unit_test_is_caught() {
    let mut d = derive(&root());
    // No lib unit test is `#[ignore]`d today, so the lib half of the join has no live
    // instance. Plant one: an unfalsifiable half is `bkw6`'s empty referent, and the whole
    // point of this bead is that a population with no members is where the next one lands.
    let surface = "crates/fln-env/src/extensions.rs".to_string();
    assert!(
        d.surfaces.contains_key(&surface),
        "the planted surface must be real, or this mutant proves nothing"
    );
    let prefix = module_path_prefix(&surface).expect("a lib source file has a module path");
    d.ignored
        .insert((surface, "planted_ignored_unit_test".to_string()));
    d.lib_tests
        .entry("fln-env".to_string())
        .or_default()
        .insert((prefix.clone(), "planted_ignored_unit_test".to_string()));
    let row = a_coarse_row(&mut d);
    row.coarse.clear();
    row.fine.push(format!(
        "test:fln-env::lib::{prefix}::planted_ignored_unit_test"
    ));
    let findings = granularity_findings(&d);
    assert!(fires(&findings, "granularity-ignored"), "{findings:?}");
}

/// The one lib unit test this workspace compiles **out** of a default `cargo test`.
///
/// Unlike the `#[ignore]` half above, this needs no planted instance: `poison.rs`'s test is
/// real and live at `c0f2ace5`. Read from the derivation rather than written down, so the day
/// the module moves this helper panics instead of silently testing nothing.
fn a_cfg_gated_unit_test(d: &Derivation, package: &str) -> (String, String) {
    d.cfg_gated
        .iter()
        .find(|(owner, prefix, _)| owner == package && !prefix.is_empty())
        .map(|(_, prefix, function)| (prefix.clone(), function.clone()))
        .unwrap_or_else(|| fixture_panic!("{package} declares no feature-gated unit test"))
}

fn cfg_gated_findings(d: &Derivation) -> Vec<String> {
    judge_cfg_gated(d, FEATURE_GATED_MODULES)
}

#[test]
fn granularity_mutant_a_lib_citation_naming_a_cfg_gated_unit_test_is_caught() {
    let mut d = derive(&root());
    let (prefix, function) = a_cfg_gated_unit_test(&d, "fln-conformance");
    let row = a_coarse_row(&mut d);
    row.coarse.clear();
    row.fine
        .push(format!("test:fln-conformance::lib::{prefix}::{function}"));
    let findings = granularity_findings(&d);
    assert!(fires(&findings, "granularity-cfg-gated"), "{findings:?}");
}

#[test]
fn granularity_control_a_citation_into_a_compiled_module_is_not_cfg_gated() {
    let mut d = derive(&root());
    // Without this cell the mutant above passes equally well against a check that fires on
    // every lib citation, which would prove nothing about gating.
    let (prefix, function) = d.lib_tests["fln-conformance"]
        .iter()
        .find(|(prefix, function)| {
            !prefix.is_empty()
                && !d
                    .cfg_gated
                    .iter()
                    .any(|(_, gated_prefix, gated)| gated_prefix == prefix && gated == function)
        })
        .cloned()
        .expect("fln-conformance has a unit test outside any gated module");
    let row = a_coarse_row(&mut d);
    row.coarse.clear();
    row.fine
        .push(format!("test:fln-conformance::lib::{prefix}::{function}"));
    let findings = granularity_findings(&d);
    assert!(!fires(&findings, "granularity-cfg-gated"), "{findings:?}");
}

#[test]
fn the_feature_gated_module_population_matches_the_declaration() {
    let d = derive(&root());
    let findings = cfg_gated_findings(&d);
    assert!(findings.is_empty(), "{findings:?}");
    // The anti-vacuity floor, and the reason this test is not just the equality above: an
    // empty derived set would make the citation check pass for EVERY citation while matching
    // an emptied declaration without a word. Assert the population is non-empty at the site
    // that would otherwise go quiet.
    assert!(
        !d.cfg_gated_modules.is_empty(),
        "the feature-gate scan found nothing, which is a collapsed scan and not a tree with \
         no gated modules"
    );
}

#[test]
fn cfg_gated_mutant_an_undeclared_gate_is_caught() {
    let mut d = derive(&root());
    d.cfg_gated_modules.insert((
        "fln-conformance".to_string(),
        "planted-feature".to_string(),
        "planted_module".to_string(),
    ));
    let findings = cfg_gated_findings(&d);
    assert!(fires(&findings, "cfg-gated-undeclared"), "{findings:?}");
}

#[test]
fn cfg_gated_mutant_a_collapsed_scan_refuses_instead_of_reporting_no_gates() {
    let mut d = derive(&root());
    d.cfg_gated_modules.clear();
    let findings = cfg_gated_findings(&d);
    assert!(fires(&findings, "cfg-gated-stale"), "{findings:?}");
}

#[test]
fn granularity_mutant_a_surface_whose_every_test_is_ignored_is_not_evidence() {
    let mut d = derive(&root());
    let surface = "crates/fln-conformance/tests/kernel_replay.rs".to_string();
    // Every `#[test]` in the file ignored: the file-granular defence — a row rests on the
    // surface's *other* tests — has nothing left to rest on.
    for function in test_functions(&d.surfaces[&surface]) {
        d.ignored.insert((surface.clone(), function));
    }
    let row = a_coarse_row(&mut d);
    row.coarse.clear();
    row.coarse.insert(surface);
    let findings = granularity_findings(&d);
    assert!(
        fires(&findings, "granularity-hollow-surface"),
        "{findings:?}"
    );
}

#[test]
fn granularity_mutant_an_empty_ignore_scan_makes_the_join_refuse() {
    let mut d = derive(&root());
    d.ignored.clear();
    let findings = granularity_findings(&d);
    assert!(fires(&findings, "granularity-ignored-scan"), "{findings:?}");
}

/// The positive control, and what stops every mutant above being vacuous: a **real** citation
/// of each flavour resolves, produces no finding, and forces its own declaration edit.
///
/// **The `granularity-unbound` assertion is scoped to the citation this control PLANTS, and
/// the global form it replaces was a wall.** `!fires(&findings, "granularity-unbound")` asks
/// whether that class fired *anywhere in the tree*, so a live dangling citation in some other
/// pane's row — `2e02eb4d` deleted three `fln-checker` tests that five `franken_lean-gii` rows
/// still cite — reddened this control for a cause it does not measure and cannot repair. Two
/// tests then failed for one defect, and the second named the wrong subject: a control whose
/// verdict moves with the rest of the tree is measuring the tree, not its own injection. The
/// long message below already said the live entries belong to their own rows; saying it is not
/// the same as not asserting it, which is this file's own recurring lesson about a disclosure
/// standing in for a repair. The companion `granularity-shrank` assertion was already scoped to
/// `bead` and is unchanged — that asymmetry, in one `assert!` pair, is how it survived review.
#[test]
fn granularity_control_real_citations_resolve_and_force_their_own_shrink() {
    for (package, target, path_of) in [
        ("fln-conformance", "kernel_replay", true),
        ("fln-env", "lib", false),
    ] {
        let mut d = derive(&root());
        let citation = if path_of {
            let function = d.target_tests[&(package.to_string(), target.to_string())]
                .iter()
                .next()
                .expect("the target declares tests")
                .clone();
            format!("test:{package}::{target}::{function}")
        } else {
            let (prefix, function) = d.lib_tests[package]
                .iter()
                .find(|(prefix, _)| !prefix.is_empty())
                .expect("a non-root module carries a unit test")
                .clone();
            format!("test:{package}::lib::{prefix}::tests::{function}")
        };
        let row = a_coarse_row(&mut d);
        let bead = row.bead.clone();
        row.coarse.clear();
        row.fine.push(citation.clone());
        let findings = granularity_findings(&d);
        assert!(
            !findings
                .iter()
                .any(|f| f.starts_with("granularity-unbound") && f.contains(&citation)),
            "{citation} must resolve.\n\nREAD THE NEXT SENTENCE BEFORE ACTING ON THE DUMP BELOW. \
             This control MUTATES the derivation in memory: it clears the coarse citations of \
             `{bead}` to simulate a migration, so a `granularity-shrank` naming `{bead}` in this \
             list is PLANTED BY THIS TEST and is asserted for immediately afterwards. It is not \
             a live finding, `{bead}` is not stale, and deleting it from \
             FILE_GRANULAR_EVIDENCE_ALLOWANCE would redden the tree with `granularity-grew` on \
             the next run. Any `granularity-unbound` naming a row OTHER than `{bead}` is likewise \
             live and belongs to the row that owns it, not to this control. Measured 2026-08-04: \
             this dump was read as a stale-allowance report and routed as one, and the prescribed \
             repair would have broken a healthy row.\n\n{findings:?}"
        );
        assert!(
            findings
                .iter()
                .any(|f| f.starts_with("granularity-shrank") && f.contains(&bead)),
            "a migration must force its own declaration edit: {findings:?}"
        );
    }
}

/// A function-granular citation still resolves to the surface it names.
///
/// **This test exists because the migration that introduced the kind broke this, and the other
/// guard caught it.** `franken_lean-2jht` rests on a pin-dependent rig. When its
/// `crates/fln-kernel/tests/reference_differential.rs` citation was replaced by
/// `test:fln-kernel::reference_differential::kernel_verdicts_agree_with_the_pinned_reference`,
/// the row stopped resolving to any surface — so
/// `terminal_rows_do_not_rest_on_evidence_ci_never_executed` reported it as **repaired** and
/// demanded the pin-dependence allowance shrink. A granularity fix had silently shrunk a
/// neighbouring population by making its referent unresolvable.
///
/// The shape generalises past this instance: every population here is computed over resolved
/// surfaces, so a new citation kind that does not resolve does not merely fail to help — it
/// *removes* rows from every other guard at once, in the direction that reads as progress.
#[test]
fn a_function_granular_citation_still_resolves_to_its_surface() {
    let d = derive(&root());

    let migrated = d
        .rows
        .iter()
        .find(|row| row.bead == "franken_lean-2jht")
        .expect("franken_lean-2jht is terminal and carries a function-granular citation");
    assert!(
        !migrated.fine.is_empty(),
        "2jht is the live example this test is written from; if its citation stopped being \
         function-granular, point this test at another migrated row rather than deleting it"
    );
    assert!(
        migrated
            .surfaces
            .contains("crates/fln-kernel/tests/reference_differential.rs"),
        "a `test:` citation must resolve back to the surface it names, or every population \
         computed over surfaces silently loses this row. Resolved: {:?}",
        migrated.surfaces
    );

    // The lib flavour resolves too, and by LONGEST module prefix — `execution::tests::f` must
    // pick `src/execution.rs`, never `src/lib.rs`, whose empty prefix also matches.
    let lib_cited = d
        .rows
        .iter()
        .find(|row| row.bead == "franken_lean-ignored-producer-class-unguarded-t4u1")
        .expect("t4u1 is terminal and carries a lib-flavour citation");
    assert!(
        lib_cited
            .surfaces
            .contains("crates/fln-conformance/src/execution.rs"),
        "a `test:<pkg>::lib::<module::path::fn>` citation must resolve to the source file whose \
         layout prefix it begins with, longest prefix winning. Resolved: {:?}",
        lib_cited.surfaces
    );
}

// ---------------------------------------------------------------------------
// The lane-binding campaign (residue item 1)
// ---------------------------------------------------------------------------
//
// Each mutant perturbs ONE derived fact and asserts the `lane-…` finding that names it.
// The last one is a NEGATIVE control in the good direction: it renames the dispatch helper
// three scenarios reach their lane through, and requires the guard to stay GREEN. A
// helper-keyed scan — the hand-list this derivation exists to avoid — dies there, and a
// campaign made only of kills would never notice.

fn baseline_lane() -> Derivation {
    let d = derive(&root());
    assert!(
        judge_lane_binding(&d, WEAKLY_BOUND_SCENARIOS, UNDISPATCHED_GOVERNED_LANES).is_empty(),
        "the campaign's control must start clean, or every kill below is unattributable"
    );
    d
}

fn lane_mut<'a>(d: &'a mut Derivation, path: &str) -> &'a mut String {
    d.lanes
        .get_mut(path)
        .unwrap_or_else(|| fixture_panic!("{path} must be a lane script this scan read"))
}

/// A step order registered for a scenario no lane runs.
#[test]
fn lane_mutant_a_registered_scenario_with_no_lane_is_an_orphan() {
    let mut d = baseline_lane();
    d.e2e_keys
        .insert("a_lane_that_was_renamed_away".to_string());
    let findings = judge_lane_binding(&d, WEAKLY_BOUND_SCENARIOS, UNDISPATCHED_GOVERNED_LANES);
    assert!(
        has(&findings, "lane-orphan:"),
        "a registered scenario no lane assigns or names must redden as an orphan; got {findings:?}"
    );
}

/// A lane whose scenario `scripts/evidence.py` would refuse to validate.
#[test]
fn lane_mutant_a_lane_assigning_an_unregistered_scenario_reddens() {
    let mut d = baseline_lane();
    lane_mut(&mut d, "scripts/e2e/verdict_schema.sh").push_str("\nSCENARIO=\"never_registered\"\n");
    let findings = judge_lane_binding(&d, WEAKLY_BOUND_SCENARIOS, UNDISPATCHED_GOVERNED_LANES);
    assert!(
        has(&findings, "lane-unregistered:"),
        "a governed lane assigning a scenario absent from E2E_STEP_ORDERS must redden; got {findings:?}"
    );
}

/// A fourth scenario dropping to the weaker binding cannot arrive silently.
#[test]
fn lane_mutant_a_fourth_weakly_bound_scenario_cannot_arrive_silently() {
    let mut d = baseline_lane();
    let lane = lane_mut(&mut d, "scripts/e2e/verdict_schema.sh");
    *lane = lane.replace(
        "SCENARIO=\"verdict_schema\"",
        "SCENARIO=\"$held_elsewhere\"",
    );
    lane.push_str("\nrun_identity_child verdict_schema fln-planted\n");
    let findings = judge_lane_binding(&d, WEAKLY_BOUND_SCENARIOS, UNDISPATCHED_GOVERNED_LANES);
    assert!(
        has(&findings, "lane-weak-grew:"),
        "a scenario losing its assignment and resting on a bare word must redden; got {findings:?}"
    );
    assert!(
        !has(&findings, "lane-orphan:"),
        "it is still bound, just weakly — reporting it as an orphan would name the wrong \
         repair: {findings:?}"
    );
}

/// Binding a weakly-bound scenario properly is the repair, and the declaration must shrink
/// with it in the same commit.
#[test]
fn lane_mutant_repairing_a_weak_binding_forces_the_declaration_to_shrink() {
    let mut d = baseline_lane();
    lane_mut(&mut d, "scripts/e2e/env_snapshots.sh")
        .push_str("\nSCENARIO=\"declaration_tag_matrix\"\n");
    let findings = judge_lane_binding(&d, WEAKLY_BOUND_SCENARIOS, UNDISPATCHED_GOVERNED_LANES);
    assert!(
        has(&findings, "lane-weak-shrank:"),
        "a repaired binding must demand its entry be deleted, so the freed slot cannot be \
         spent on the next one; got {findings:?}"
    );
    assert!(
        !has(&findings, "lane-weak-grew:"),
        "a repair must not read as a new instance: {findings:?}"
    );
}

/// A governed lane that no workflow or executable check.sh stage dispatches —
/// the defect this residue item found live. The real check.sh still names this
/// lane in its shellcheck arguments, so this is also the non-vacuous proof that
/// lint registration cannot satisfy dispatch.
#[test]
fn lane_mutant_a_governed_lane_no_workflow_dispatches_reddens() {
    let mut d = baseline_lane();
    d.workflow_text = d.workflow_text.replace(
        "scripts/e2e/verdict_schema.sh",
        "scripts/e2e/renamed_away.sh",
    );
    d.check_sh
        .push_str("\nrun_stage inventory rg scripts/e2e/verdict_schema.sh\n");
    let findings = judge_lane_binding(&d, WEAKLY_BOUND_SCENARIOS, UNDISPATCHED_GOVERNED_LANES);
    assert!(
        has(&findings, "lane-undispatched:"),
        "a governed lane dropping out of every dispatcher must redden even when shellcheck and \
         a non-executing inventory stage name it; got {findings:?}"
    );
}

/// A real check.sh dispatch is a configured dispatcher, not a false red.
///
/// This is R3's missing good-direction control. Without it, the parser could
/// reject every check.sh command and the current population — which happens to
/// use workflows — would still report green.
#[test]
fn lane_control_a_check_sh_run_stage_can_execute_a_governed_lane() {
    let mut d = baseline_lane();
    d.workflow_text = d.workflow_text.replace(
        "scripts/e2e/verdict_schema.sh",
        "scripts/e2e/renamed_away.sh",
    );
    d.check_sh
        .push_str("\nrun_stage verdict-schema bash scripts/e2e/verdict_schema.sh\n");
    let findings = judge_lane_binding(&d, WEAKLY_BOUND_SCENARIOS, UNDISPATCHED_GOVERNED_LANES);
    assert!(
        findings.is_empty(),
        "a governed lane executed as the script operand of a non-lint run_stage must count as \
         configured dispatch; got {findings:?}"
    );
}

/// Dispatching the exempt lane is the repair, and its entry must go in the same commit.
#[test]
fn lane_mutant_dispatching_the_exempt_lane_forces_the_declaration_to_shrink() {
    let d = baseline_lane();
    let planted_allowance = [(
        "scripts/e2e/kernel_replay.sh",
        "reaches the pinned Reference, which the dispatcher installs",
    )];
    let findings = judge_lane_binding(&d, WEAKLY_BOUND_SCENARIOS, &planted_allowance);
    assert!(
        has(&findings, "lane-dispatch-stale:"),
        "an exemption whose lane is now dispatched must demand deletion; got {findings:?}"
    );
}

/// The exemption's stated reason is re-derived, never read.
///
/// The sharpest mutant here, and the one that separates this from AGENTS.md's own complaint
/// about `ci/BOUNDARY_API.txt`: 24 of its 66 rows argue nothing at all, because the field
/// carrying the argument is checked non-empty and then discarded. A reason that is only
/// prose survives its own falsification.
#[test]
fn lane_mutant_the_exempt_lanes_reason_is_re_derived_not_read() {
    let mut d = baseline_lane();
    d.workflow_text = d.workflow_text.replace(
        "scripts/e2e/kernel_replay.sh",
        "scripts/e2e/renamed_away.sh",
    );
    let lane = lane_mut(&mut d, "scripts/e2e/kernel_replay.sh");
    for coordinate in PIN_COORDINATES {
        *lane = lane.replace(coordinate, "A_LOCAL_FIXTURE");
    }
    let planted_allowance = [(
        "scripts/e2e/kernel_replay.sh",
        "reaches the pinned Reference, which the dispatcher does not install",
    )];
    let findings = judge_lane_binding(&d, WEAKLY_BOUND_SCENARIOS, &planted_allowance);
    assert!(
        has(&findings, "lane-reason-falsified:"),
        "a lane exempted for reaching the pin, that no longer reaches it, must lose the \
         exemption rather than keep it as a path in a list; got {findings:?}"
    );
}

/// A scan that returns nothing is a broken scan, never a repository without lanes.
#[test]
fn lane_mutant_an_empty_scan_refuses_instead_of_reporting_clean() {
    let mut d = baseline_lane();
    d.lanes.clear();
    assert!(
        has(
            &judge_lane_binding(&d, WEAKLY_BOUND_SCENARIOS, UNDISPATCHED_GOVERNED_LANES),
            "lane-scan:"
        ),
        "an empty lane walk must refuse"
    );

    let mut d = baseline_lane();
    for text in d.lanes.values_mut() {
        *text = text.replace(GOVERNED_E2E_SCHEMA, "fln.e2e/superseded");
    }
    assert!(
        has(
            &judge_lane_binding(&d, WEAKLY_BOUND_SCENARIOS, UNDISPATCHED_GOVERNED_LANES),
            "lane-scan:"
        ),
        "every lane losing the governed schema token must refuse, not report a clean tree"
    );
}

/// **The negative control.** Renaming the dispatch helper must change nothing.
///
/// Three scenarios reach their lane as `run_identity_child <key> …`. The obvious derivation
/// matches that helper by name — and is a hand-list, the defect
/// `franken_lean-worktree-gitdir-refusal-hugg` is criticised for and the one
/// `franken_lean-build-gate-lane-governed-set-98np` measured itself committing: a scan keyed
/// to one spelling is a hand-list wearing a derived scan's clothes. This mutant is what tells
/// the two apart, and it is the only test here that requires GREEN.
#[test]
fn lane_control_renaming_the_dispatch_helper_does_not_break_the_binding() {
    let mut d = baseline_lane();
    let lane = lane_mut(&mut d, "scripts/e2e/env_snapshots.sh");
    *lane = lane.replace("run_identity_child", "dispatch_child_scenario");
    let findings = judge_lane_binding(&d, WEAKLY_BOUND_SCENARIOS, UNDISPATCHED_GOVERNED_LANES);
    assert!(
        findings.is_empty(),
        "the binding must survive renaming the helper it travels through — a scan that dies \
         here is keyed to a spelling, not derived from the artefacts; got {findings:?}"
    );
}

/// The W1 lane names a write-once bundle in its terminal record, so it must publish,
/// idempotently adopt, and validate that exact bundle after manifest construction.
#[test]
fn diagnostic_projection_lane_commits_the_bundle_its_terminal_names() {
    let script = read(&root(), "scripts/e2e/diag_goldens.sh");
    let positions = [
        ("run_end", "--string event run_end"),
        ("manifest", "\"$EVIDENCE\" manifest --art-dir"),
        ("complete", "\"$EVIDENCE\" complete-bundle --art-dir"),
        ("adopt", "\"$EVIDENCE\" adopt-bundle --art-dir"),
        ("validate", "\"$EVIDENCE\" validate-bundle --art-dir"),
    ]
    .map(|(label, needle)| {
        let count = script.matches(needle).count();
        assert_eq!(
            count, 1,
            "diagnostic projection lane must carry one {label} operation; found {count}"
        );
        script.find(needle).expect("counted one occurrence")
    });
    assert!(
        positions.windows(2).all(|pair| pair[0] < pair[1]),
        "diagnostic projection finalization must order run_end, manifest, complete, adopt, \
         and validate; positions={positions:?}"
    );
    assert_eq!(
        script
            .matches("--string bundle_commit bundle.complete.json")
            .count(),
        1,
        "the terminal bundle name must remain singular and exact"
    );
}
