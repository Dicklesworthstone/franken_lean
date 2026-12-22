//! The Parity-Ledger gate (bead fln-euo): the REAL ledger must parse, every cited
//! fixture must exist, and the aggregate view must be derivable — on every CI run.
//! A ledger that cites missing evidence is marketing and fails here.

#![forbid(unsafe_code)]

use std::path::Path;

use fln_conformance::ledger::{self, ClaimState, LLevel};

fn workspace_root() -> &'static Path {
    static ROOT: std::sync::OnceLock<std::path::PathBuf> = std::sync::OnceLock::new();
    ROOT.get_or_init(|| fln_conformance::checked_workspace_root!())
        .as_path()
}

#[test]
fn the_real_ledger_parses_validates_and_aggregates() {
    let root = workspace_root();
    let text = std::fs::read_to_string(root.join("ci/PARITY_LEDGER.txt")).expect("ledger exists");
    let parsed = ledger::parse(&text).expect("ledger parses");
    assert!(!parsed.rows.is_empty(), "the ledger has rows");
    ledger::validate_fixtures(&parsed, root).expect("every cited fixture exists");

    let agg = ledger::aggregate(&parsed);
    assert_eq!(agg.total_rows, parsed.rows.len());
    // The bootstrap posture: the proven core observables sit at L2 OBSERVED.
    assert!(
        agg.by_surface_level
            .get(&("meta-api".to_string(), LLevel::L2))
            .copied()
            .unwrap_or(0)
            >= 5,
        "the p8a-proven observable rows are present at L2"
    );
    assert!(agg.by_claim.contains_key(&ClaimState::Observed));
}

#[test]
fn rows_above_l0_cite_real_evidence() {
    let root = workspace_root();
    let text = std::fs::read_to_string(root.join("ci/PARITY_LEDGER.txt")).expect("ledger exists");
    let parsed = ledger::parse(&text).expect("ledger parses");
    for row in &parsed.rows {
        if row.level > LLevel::L0 {
            assert!(
                !row.fixtures.is_empty(),
                "row `{}` is above L0 with no fixtures",
                row.symbol
            );
        }
    }
}

// ---------------------------------------------------------------------------
// The oracle-supports-level law (bead fln-parity-ledger-l2-pinned-source-qydn)
// ---------------------------------------------------------------------------

/// A synthetic ledger, so the planted cases drive the real parser and the real law rather
/// than a re-implementation of either.
fn synthetic(rows: &[&str]) -> ledger::Ledger {
    let mut text = String::from("schema fln-parity-ledger/1\n");
    for row in rows {
        text.push_str(row);
        text.push('\n');
    }
    ledger::parse(&text).expect("synthetic ledger parses")
}

const OK_FIXTURE: &str = "crates/fln-conformance/fixtures/core_observables.txt";

/// The live ledger obeys the law, with its thirteen exceptions declared.
///
/// This is the direction that will fail as rows are repaired, and that is intended: the
/// allowance is checked in both directions, so shrinking it is part of the repair rather
/// than a follow-up somebody schedules and forgets.
#[test]
fn the_real_ledger_never_earns_a_level_its_oracle_did_not_produce() {
    let text = std::fs::read_to_string(workspace_root().join("ci/PARITY_LEDGER.txt"))
        .expect("ledger exists");
    let parsed = ledger::parse(&text).expect("ledger parses");
    let outcome = ledger::validate_level_is_supported_by_its_oracle(&parsed);
    let rendered = outcome
        .as_ref()
        .err()
        .map(|errors| {
            errors
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("\n  ")
        })
        .unwrap_or_default();
    assert!(
        outcome.is_ok(),
        "the ledger claims levels its oracles did not produce:\n  {rendered}\n\nDeclared \
         remainder:\n{}",
        ledger::SOURCE_READ_ALLOWANCE_REASON
    );
}

/// A new source-read row above L1 is refused now that the declared remainder is empty.
#[test]
fn an_undeclared_source_read_row_above_l1_is_refused() {
    let planted = synthetic(&[&format!(
        "row meta-api | Lean.Something.brandNew | function | native | L2 | faithful | \
         pinned-source | exact | {OK_FIXTURE} | D0 | OBSERVED | pin-census-v4.32.0"
    )]);
    let errors = ledger::validate_level_is_supported_by_its_oracle(&planted)
        .expect_err("a source-read row above L1 must be refused unless declared");
    assert!(
        errors
            .iter()
            .any(|error| error.what.contains("Lean.Something.brandNew")
                && error.what.contains("produced no value to compare against")),
        "{errors:?}"
    );
}

/// The allowance cannot outlive the defect. A declared row that has been repaired fails
/// until its entry is removed, so the remainder is a record of work outstanding rather than
/// a permanent exemption.
#[test]
fn a_declared_row_that_was_repaired_fails_until_the_allowance_shrinks() {
    let repaired = synthetic(&[&format!(
        "row meta-api | maxRecDepth | option | native | L2 | faithful | pinned-binary | \
         exact | {OK_FIXTURE} | D0 | OBSERVED | pin-census-v4.32.0"
    )]);
    let errors =
        ledger::validate_level_is_supported_by_its_oracle_against(&repaired, &["maxRecDepth"])
            .expect_err("a stale allowance entry must fail");
    assert!(
        errors
            .iter()
            .any(|error| error.what.contains("maxRecDepth") && error.what.contains("is stale")),
        "{errors:?}"
    );
}

/// The orphan half, which is a property of the WHOLE file rather than of a row — the
/// distinction the planted permission case below forced into the open, because folding it
/// into the per-row law made the law refuse every subset of the ledger.
#[test]
fn an_allowance_entry_naming_no_row_is_refused() {
    let gone = synthetic(&[&format!(
        "row meta-api | Lean.Unrelated.symbol | function | native | L1 | faithful | \
         pinned-source | exact | {OK_FIXTURE} | D0 | OBSERVED | pin-census-v4.32.0"
    )]);
    let errors = ledger::validate_allowance_has_no_orphans_against(&gone, &["Lean.Gone.symbol"])
        .expect_err("an allowance entry with no row must fail");
    assert!(
        errors
            .iter()
            .any(|error| error.what.contains("is not a row in this ledger")),
        "{errors:?}"
    );

    let text = std::fs::read_to_string(workspace_root().join("ci/PARITY_LEDGER.txt"))
        .expect("ledger exists");
    let real = ledger::parse(&text).expect("ledger parses");
    assert!(
        ledger::SOURCE_READ_ABOVE_L1_ALLOWANCE.is_empty(),
        "qydn repaired all thirteen rows, so its declared remainder must be empty"
    );
    assert!(
        ledger::validate_allowance_has_no_orphans(&real).is_ok(),
        "every declared exception must name a row that exists in the real ledger"
    );
}

// ---------------------------------------------------------------------------
// The successor law: a repaired row must cite the oracle it claims
// (bead fln-parity-ledger-l2-pinned-source-qydn, extending cc_3's guard)
// ---------------------------------------------------------------------------

/// The live ledger obeys the successor law, and every rig it can demand a citation to exists.
///
/// THE ASSERTION IS ON THE SPECIFIC OUTCOME, NOT ON `is_ok()`. This test's doc used to say
/// the first assertion was "VACUOUS today — all twelve rows are still in the remainder". That
/// was true when written and is false now: all twelve have left the remainder, so the law
/// examines every one and admits it on merit. The stale wording is the smaller half of the
/// defect. The larger half is that `is_ok()` could not have told the difference.
///
/// `validate_repaired_rows_cite_their_oracle` returns `Ok` in two different worlds — one
/// where it examined twelve rows and admitted them all, and one where it examined NONE
/// because every row had left its scope. A bare `is_ok()` is satisfied identically by both,
/// so the law could be switched off in silence with this suite green.
///
/// That the vacuous world returns `Ok` is NOT an inference. The sibling test
/// `the_successor_law_admits_a_full_repair_and_ignores_an_undeclared_repair` asserts exactly
/// that verdict for an unrepaired row, and the permission half of
/// `the_three_field_repair_is_admitted_and_an_unrepaired_row_is_untouched` requires it too.
/// The vacuous world is a state this suite already pins as passing.
///
/// TWO MUTANTS, planted against the real `ci/PARITY_LEDGER.txt` at `efc5e730` and restored by
/// sha256, because a guard nobody attacked is decorative by default:
///
/// * reverting all twelve rows to `pinned-source` left THIS test reporting `ok`. It was
///   caught — by a NEIGHBOUR, `the_real_ledger_never_earns_a_level_its_oracle_did_not_produce`
///   — so the mutant rode another law's assertion rather than this one's.
/// * demoting all twelve from `L2` to `L1` was caught by NOTHING: 15 passed, 0 failed, exit 0.
///   Both laws turn on `level > L1`, so a demotion leaves both scopes at the same instant. A
///   one-token edit per row silently withdraws twelve published L2 claims and empties this
///   law's entire population, with the whole suite green.
///
/// The floor below kills both, and the second is the one no other check covers.
#[test]
fn the_real_ledger_obeys_the_successor_law_and_its_rigs_exist() {
    let root = workspace_root();
    let text = std::fs::read_to_string(root.join("ci/PARITY_LEDGER.txt")).expect("ledger exists");
    let parsed = ledger::parse(&text).expect("ledger parses");

    ledger::validate_oracle_backing_paths_exist(root)
        .expect("every rig ORACLE_BACKING can require a citation to must exist");

    // ORPHAN HALF, and it is not decoration. The law finds each row by symbol and SKIPS a
    // symbol it cannot find, so a typo or a renamed row turns an entry into a silent no-op —
    // the guard reporting a clean tree because it looked for the wrong thing. Checked here
    // against the real ledger, which is the only place the question is meaningful.
    for (symbol, _rig) in ledger::ORACLE_BACKING {
        assert!(
            parsed.rows.iter().any(|row| row.symbol == symbol),
            "ORACLE_BACKING names `{symbol}`, which is not a row in this ledger — the entry \
             is a silent no-op. Move it in the change that moved the row."
        );
    }

    // ANTI-VACUITY FLOOR — the half `is_ok()` cannot express. A scan that examined nothing is
    // a broken scan, not a clean tree, and this population can be emptied without any
    // neighbouring law noticing (see this test's doc comment for the measured mutant).
    let bound = ledger::rows_bound_by_the_successor_law(&parsed);
    assert!(
        bound.len() >= ledger::SUCCESSOR_LAW_LIVE_FLOOR,
        "the successor law now reaches {} of ORACLE_BACKING's {} symbols, against a floor of \
         {}. It would pass here because it examined almost nothing, not because the ledger is \
         clean. Every way of shrinking this population withdraws a published claim or reverts \
         a repair — demoting a row below L2, or moving its oracle-kind off a value-producing \
         one — and a demotion leaves the oracle law's scope at the same instant, so no \
         neighbouring check reports it. Reached: {bound:?}",
        bound.len(),
        ledger::ORACLE_BACKING.len(),
        ledger::SUCCESSOR_LAW_LIVE_FLOOR,
    );

    // ...and the merit half. Together these two say the law examined at least the floor and
    // admitted every row it examined; `is_ok()` alone is satisfied by the empty population.
    let outcome = ledger::validate_repaired_rows_cite_their_oracle(&parsed);
    let rendered = outcome
        .as_ref()
        .err()
        .map(|errors| {
            errors
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("\n  ")
        })
        .unwrap_or_default();
    assert!(
        outcome.is_ok(),
        "a repaired row does not cite its oracle:\n  {rendered}"
    );
}

/// THE HALF-REPAIR. Flipping `oracle_kind` to a value-producing one while leaving a
/// source-reading citation in place must be refused.
///
/// This is the failure the successor law exists for, and it is the easy mistake: all twelve
/// rows currently cite `pin_inventory_census.rs`, which reads vendored `.lean` text. A row
/// that says `pinned-binary` on that evidence reports our READING of the oracle under the
/// name of the oracle, and every other check in the module passes it.
#[test]
fn a_repaired_row_that_still_cites_only_its_source_reader_is_refused() {
    let half_repaired = synthetic(&[
        "row meta-api | maxErrors | option | native | L2 | faithful | pinned-binary | exact \
         | crates/fln-core/tests/pin_inventory_census.rs | D0 | OBSERVED | pin-census-v4.32.0",
    ]);
    let errors = ledger::validate_repaired_rows_cite_their_oracle(&half_repaired)
        .expect_err("a repaired row citing only a source reader must be refused");
    assert!(
        errors.iter().any(|error| error.what.contains("maxErrors")
            && error.what.contains("pin_option_defaults.rs")),
        "the finding must name the exact rig to cite, or it cannot be acted on: {errors:?}"
    );
}

/// THE PERMISSION HALF OF THE SUCCESSOR LAW, in both states.
///
/// A fully repaired row that cites its rig is admitted, and an UNREPAIRED row is untouched
/// even though it cites only a source reader — because while it is still declared, the
/// allowance guards own it. Getting this direction wrong would redden the build today for
/// every one of the thirteen.
#[test]
fn the_successor_law_admits_a_full_repair_and_ignores_an_undeclared_repair() {
    let fully_repaired = synthetic(&[
        "row meta-api | maxErrors | option | native | L2 | faithful | pinned-binary | exact \
         | crates/fln-conformance/tests/pin_option_defaults.rs | D0 | OBSERVED | \
         pin-census-v4.32.0",
    ]);
    assert!(
        ledger::validate_repaired_rows_cite_their_oracle(&fully_repaired).is_ok(),
        "a row citing the rig that produced its value is exactly what this law asks for"
    );

    // Still at pinned-source: not this law's business, whatever it cites. The oracle law
    // refuses it now that the declared remainder is empty.
    let unrepaired = synthetic(&[
        "row meta-api | maxRecDepth | option | native | L2 | faithful | pinned-source | exact \
         | crates/fln-core/tests/pin_inventory_census.rs | D0 | OBSERVED | pin-census-v4.32.0",
    ]);
    assert!(
        ledger::validate_repaired_rows_cite_their_oracle(&unrepaired).is_ok(),
        "a row still in the declared remainder is the allowance guards' subject, not this law's"
    );
}

/// The two halves must not leave a gap between them: every rig-backed symbol is covered by
/// the allowance guards while declared, and by the successor law once it is not.
///
/// Asserted rather than described, because "these two mechanisms compose" is precisely the
/// kind of claim AGENTS.md item 7 is about — a property stated in prose across two artifacts
/// with nothing checking the join.
#[test]
fn every_declared_row_bar_mixhash_has_a_rig_that_can_retire_it() {
    // ONE-WAY, and the direction is the whole point. Every row still in the remainder needs
    // a rig, or nothing can ever retire it. The converse — every ORACLE_BACKING entry must
    // still be declared — would be a WALL: the map has to OUTLIVE the repair, because the
    // successor law uses it to demand the citation precisely when the row is no longer
    // declared. So ORACLE_BACKING does not shrink with the allowance, and asserting a
    // length relation between them would redden the build on a correct repair.
    for symbol in ledger::SOURCE_READ_ABOVE_L1_ALLOWANCE {
        if symbol == "mixHash" {
            continue;
        }
        assert!(
            ledger::ORACLE_BACKING
                .iter()
                .any(|(backed, _)| *backed == symbol),
            "`{symbol}` is in the declared remainder with no rig in ORACLE_BACKING, so no \
             repair can retire it and the successor law can demand nothing of it"
        );
    }

    // mixHash is the one declared row with no rig, and must not silently acquire one: its
    // repair is a one-token oracle-kind edit against a binary-produced fixture it already
    // cites. If it ever gains an entry, that is a decision, not drift.
    assert!(
        !ledger::ORACLE_BACKING
            .iter()
            .any(|(symbol, _)| *symbol == "mixHash"),
        "mixHash has no rig; its oracle is the binary-produced fixture it already cites"
    );
}

/// THE PERMISSION HALF. The law must admit what it is supposed to admit, or it is a wall:
/// source-read evidence AT L1 is exactly what the ledger's tier note says L1 is, and a
/// value-producing oracle above L1 is the shape the law exists to require.
#[test]
fn source_read_at_l1_and_value_produced_above_it_are_both_permitted() {
    let honest = synthetic(&[
        &format!(
            "row meta-api | Lean.Read.fromSource | function | native | L1 | faithful | \
             pinned-source | exact | {OK_FIXTURE} | D0 | OBSERVED | pin-census-v4.32.0"
        ),
        &format!(
            "row meta-api | Lean.Asked.ofBinary | function | native | L2 | faithful | \
             pinned-binary | exact | {OK_FIXTURE} | D0 | OBSERVED | core-observables-v4.32.0"
        ),
        &format!(
            // Deliberately NOT the real hasher's name: fln-hash's domain-enforcement
            // guard refuses that identifier anywhere outside fln-hash, and it cannot
            // tell fixture prose from a call site. Naming it here made the workspace
            // red from d5cc084b until this line was fixed.
            "row hash | spec.vector | function | native | L2 | faithful | spec-vectors | \
             exact | {OK_FIXTURE} | D0 | OBSERVED | rfc-vectors"
        ),
        "row cli | lean --version | flag | pending | L0 | faithful | pinned-source | exact \
         | , | D1 | TARGETED | inventory-v4.32.0",
    ]);
    let errors = ledger::validate_level_is_supported_by_its_oracle(&honest);
    assert!(
        errors.is_ok(),
        "the law refused evidence it exists to permit: {errors:?}"
    );
}

// ---------------------------------------------------------------------------
// The third field: freshness must name the run that produced the value
// (bead fln-parity-ledger-freshness-names-the-run-igxr)
// ---------------------------------------------------------------------------

/// The live ledger binds every produced-value freshness tag to a live rig.
#[test]
fn the_real_ledger_never_names_a_source_reading_run_for_a_produced_value() {
    let root = workspace_root();
    let text = std::fs::read_to_string(root.join("ci/PARITY_LEDGER.txt")).expect("ledger exists");
    let parsed = ledger::parse(&text).expect("ledger parses");

    ledger::validate_value_producing_freshness_run_paths_exist(root)
        .expect("every registered freshness rig exists");
    ledger::validate_value_producing_freshness_runs_are_live(&parsed)
        .expect("every registered freshness tag binds at least one produced-value row");

    let bound = ledger::rows_bound_by_value_producing_freshness_runs(&parsed);
    assert!(
        bound.len() >= ledger::VALUE_PRODUCING_FRESHNESS_LIVE_FLOOR,
        "the freshness registry binds {} produced-value rows, below the measured floor {}. A \
         clean verdict after the registry stopped classifying the live ledger is not a pass. \
         Bound rows: {bound:?}",
        bound.len(),
        ledger::VALUE_PRODUCING_FRESHNESS_LIVE_FLOOR,
    );

    let outcome = ledger::validate_freshness_names_the_oracle_it_claims(&parsed);
    let rendered = outcome
        .as_ref()
        .err()
        .map(|errors| {
            errors
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("\n  ")
        })
        .unwrap_or_default();
    assert!(
        outcome.is_ok(),
        "a produced-value row does not name and cite its registered evidence run:\n  {rendered}"
    );
}

/// THE TWO-FIELD REPAIR — the gap this law exists for, planted permanently rather than
/// verified once by hand.
///
/// This row has had `oracle_kind` flipped to `pinned-binary` AND cites the rig that produces
/// the value, so it satisfies the oracle law and cc_3's successor law completely. Only the
/// evidence run is stale. Asserting that both prior laws PASS is the point: it measures the
/// gap rather than describing it, and it is what keeps this test honest if either of them
/// later grows to cover freshness itself.
///
/// This remains a permanent negative control: the old source-reading tag is no longer
/// registered, so repairing only two provenance fields is refused.
#[test]
fn a_two_field_repair_that_leaves_its_freshness_tag_behind_is_refused() {
    let two_field = synthetic(&[
        "row meta-api | maxErrors | option | native | L2 | faithful | pinned-binary | exact \
         | crates/fln-conformance/tests/pin_option_defaults.rs | D0 | OBSERVED | \
         pin-census-v4.32.0",
    ]);

    // The gap, measured: every check that existed before this law passes this row.
    //
    // Both preconditions are deliberately ALLOWANCE-INDEPENDENT, and that cost a rewrite.
    // The first draft asserted the oracle law returns `Err` here — true today only because
    // `maxErrors` is still declared, so the assertion would have gone red the instant cod_2
    // landed the correct repair. A planted full repair caught it. `ORACLE_BACKING` outlives
    // the repair by design, and "raises no unsupported-level finding" holds in both states,
    // so neither assertion below turns on how far the repair has got.
    assert!(
        ledger::validate_repaired_rows_cite_their_oracle(&two_field).is_ok(),
        "precondition: the successor law is satisfied — the row cites its rig"
    );
    let oracle_findings = ledger::validate_level_is_supported_by_its_oracle(&two_field)
        .err()
        .unwrap_or_default();
    assert!(
        !oracle_findings
            .iter()
            .any(|error| error.what.contains("produced no value to compare against")),
        "precondition: on the oracle axis this row is already law-abiding — its oracle-kind \
         IS value-producing, which is exactly why nothing else looks at it: {oracle_findings:?}"
    );

    let errors = ledger::validate_freshness_names_the_oracle_it_claims(&two_field)
        .expect_err("a produced-value row on a source-reading evidence run must be refused");
    assert!(
        errors.iter().any(|error| error.what.contains("maxErrors")
            && error.what.contains("pin-census-v4.32.0")
            && error.what.contains("no registered value-producing rig")),
        "the finding must name the row, the offending tag, and that the repair is three \
         fields — or it cannot be acted on: {errors:?}"
    );
}

/// THE PERMISSION HALF, in both directions, so a rig-bound registry is not a wall.
#[test]
fn the_three_field_repair_is_admitted_and_an_unrepaired_row_is_untouched() {
    let three_field = synthetic(&[
        "row meta-api | maxErrors | option | native | L2 | faithful | pinned-binary | exact \
         | crates/fln-conformance/tests/pin_option_defaults.rs | D0 | OBSERVED | \
         pin-option-defaults-v4.36.0",
    ]);
    assert!(
        ledger::validate_freshness_names_the_oracle_it_claims(&three_field).is_ok(),
        "a row whose evidence run names the rig that produced its value is exactly what this \
         law asks for — refusing it would make the repair unlandable"
    );

    // Still at pinned-source: the oracle law owns it, and this law must stay silent. No real
    // row remains in this state today; this synthetic cell preserves the handoff boundary so
    // a future declared remainder is not reported twice for two different reasons.
    let unrepaired = synthetic(&[
        "row meta-api | maxRecDepth | option | native | L2 | faithful | pinned-source | exact \
         | crates/fln-core/tests/pin_inventory_census.rs | D0 | OBSERVED | pin-census-v4.32.0",
    ]);
    assert!(
        ledger::validate_freshness_names_the_oracle_it_claims(&unrepaired).is_ok(),
        "a row still in the declared remainder is the oracle law's subject, not this one's"
    );

    // L1 source-read evidence on a source-reading run is what L1 MEANS.
    let honest_l1 = synthetic(&[
        "row meta-api | Lean.Read.fromSource | function | native | L1 | faithful | \
         pinned-source | exact | crates/fln-conformance/fixtures/core_observables.txt | D0 | \
         OBSERVED | unit-suite-v4.32.0",
    ]);
    assert!(
        ledger::validate_freshness_names_the_oracle_it_claims(&honest_l1).is_ok(),
        "the law refused evidence it exists to permit"
    );
}

/// A newly coined tag is refused until it is explicitly bound to its producing rig, and then
/// admitted without changing any denylist. This is the direction the previous law missed.
#[test]
fn an_invented_tag_is_refused_but_a_registered_new_run_is_admitted() {
    let invented = synthetic(&[
        "row meta-api | Lean.Fresh.run | function | native | L2 | faithful | pinned-binary | \
         exact | crates/fln-conformance/fixtures/core_observables.txt | D0 | OBSERVED | \
         newly-invented-run-v4.32.0",
    ]);
    let errors = ledger::validate_freshness_names_the_oracle_it_claims(&invented)
        .expect_err("an invented freshness tag must not pass by being absent from a denylist");
    assert!(
        errors
            .iter()
            .any(|error| error.what.contains("newly-invented-run-v4.32.0")
                && error.what.contains("no registered value-producing rig")),
        "{errors:?}"
    );

    ledger::validate_freshness_names_the_oracle_it_claims_against(
        &invented,
        &[(
            "newly-invented-run-v4.32.0",
            "crates/fln-conformance/fixtures/core_observables.txt",
        )],
    )
    .expect("a legitimate new run is admitted once bound to the rig it cites");
}

/// A retired source-reading tag stays unregistered after no real row carries it.
#[test]
fn a_known_source_reading_tag_stays_denied_after_no_real_row_carries_it() {
    let real_text = std::fs::read_to_string(workspace_root().join("ci/PARITY_LEDGER.txt"))
        .expect("ledger exists");
    let real = ledger::parse(&real_text).expect("ledger parses");
    assert!(
        !real
            .rows
            .iter()
            .any(|row| row.freshness == "pin-census-v4.32.0"),
        "precondition: qydn moved every real row off the source-reading run"
    );

    let reused = synthetic(&[
        "row meta-api | Lean.Unrelated.symbol | function | native | L2 | faithful | \
         pinned-binary | exact | crates/fln-conformance/fixtures/core_observables.txt | D0 | \
         OBSERVED | pin-census-v4.32.0",
    ]);
    let errors = ledger::validate_freshness_names_the_oracle_it_claims(&reused)
        .expect_err("a retired source-reading tag must not regain admission after retirement");
    assert!(
        errors
            .iter()
            .any(|error| error.what.contains("pin-census-v4.32.0")),
        "{errors:?}"
    );
}

#[test]
fn the_real_ledger_freshness_tags_match_suite_lock_epoch() {
    let root = workspace_root();
    let real_text =
        std::fs::read_to_string(root.join("ci/PARITY_LEDGER.txt")).expect("ledger exists");
    let real = ledger::parse(&real_text).expect("ledger parses");
    ledger::validate_freshness_matches_suite_lock_epoch(&real, root)
        .expect("every Lean-versioned row in ci/PARITY_LEDGER.txt must match SUITE.lock pin tag");

    // Negative control: planting a stale v4.32.0 row must fail closed.
    let stale = synthetic(&[
        "row meta-api | Lean.Stale.probe | function | native | L1 | faithful | pinned-source | \
         exact | crates/fln-conformance/fixtures/core_observables.txt | D0 | OBSERVED | \
         unit-suite-v4.32.0",
    ]);
    let errors = ledger::validate_freshness_matches_suite_lock_epoch(&stale, root)
        .expect_err("stale v4.32.0 epoch freshness tag must be refused");
    assert!(
        errors
            .iter()
            .any(|error| error.what.contains("Lean.Stale.probe") && error.what.contains("v4.32.0")),
        "{errors:?}"
    );
}
