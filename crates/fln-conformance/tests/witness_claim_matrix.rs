//! The Witness claim-matrix gate (bead `franken_lean-claim-matrix-doc-ci-mhew`, Bet B8).
//!
//! B8 promises documentation CI that rejects wording stronger than the evidence permits. A
//! docs gate that cannot demonstrate it **catches known-bad and passes known-good** is itself
//! an unenforced claim. Both directions are proved here against real repairs:
//!
//! * commit `86035037` repaired `crates/fln-olean/src/lib.rs`, whose header asserted
//!   "byte-compatible `.olean` read and write" while deferring writing four lines later;
//! * commit `a368ea0b` repaired `README.md`, which offered a `curl … | bash` to a
//!   `scripts/install.sh` that does not exist — in **two** places.
//!
//! Those anchors were recovered verbatim from `86035037^` and `a368ea0b^`, not retyped, so
//! the planted cases replay text this repository actually shipped.
//!
//! Slice 2 adds the two properties slice 1 could not express: **multi-site rows**, because
//! "disagreement halts, never outvotes" is asserted seven times in four phrasings and a
//! repair of six of them must not pass; and the **conservation census**, because multi-site
//! rows without it would look comprehensive without proving they enumerated every site.
//!
//! Every planted case drives the production [`fln_conformance::witness::scan`].

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

use fln_conformance::witness::{
    CLAIM_MATRIX, CONCEPT_CENSUS, ClaimRow, ClaimState, EVIDENCE_CITATIONS, Enforcement,
    GOVERNED_SCOPE, WitnessFault, governed_occurrences, scan,
};

fn workspace_root() -> PathBuf {
    fln_conformance::checked_workspace_root!()
}

fn real_reader() -> impl FnMut(&str) -> Result<String, String> {
    let root = workspace_root();
    move |document: &str| fs::read_to_string(root.join(document)).map_err(|e| e.to_string())
}

fn planted(docs: BTreeMap<&'static str, String>) -> impl FnMut(&str) -> Result<String, String> {
    move |document: &str| {
        docs.get(document)
            .cloned()
            .ok_or_else(|| format!("no planted document for {document}"))
    }
}

/// The real tree with one document's text replaced — a plant one edit away from reality
/// rather than a hand-built world where anything could be true.
fn real_with(document: &'static str, text: String) -> impl FnMut(&str) -> Result<String, String> {
    let root = workspace_root();
    move |wanted: &str| {
        if wanted == document {
            Ok(text.clone())
        } else {
            fs::read_to_string(root.join(wanted)).map_err(|e| e.to_string())
        }
    }
}

/// Like [`real_with`] but for a non-`'static` path, which citation paths are.
fn real_with_path(document: &str, text: String) -> impl FnMut(&str) -> Result<String, String> {
    let root = workspace_root();
    let document = document.to_string();
    move |wanted: &str| {
        if wanted == document {
            Ok(text.clone())
        } else {
            fs::read_to_string(root.join(wanted)).map_err(|e| e.to_string())
        }
    }
}

fn row(id: &str) -> &'static ClaimRow {
    let found = CLAIM_MATRIX.iter().find(|row| row.id == id);
    assert!(found.is_some(), "no claim row {id}");
    found.expect("asserted Some immediately above")
}

fn read_doc(document: &str) -> String {
    fs::read_to_string(workspace_root().join(document)).expect("governed document is readable")
}

fn render(faults: &[WitnessFault]) -> String {
    faults
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join("\n\n")
}

// ---------------------------------------------------------------------------
// Known-good
// ---------------------------------------------------------------------------

#[test]
fn the_matrix_and_the_censuses_are_clean_against_the_real_tree() {
    let outcome = scan(
        &CLAIM_MATRIX,
        &CONCEPT_CENSUS,
        &EVIDENCE_CITATIONS,
        real_reader(),
    );
    let report = outcome.as_ref().err().map(|faults| render(faults));
    assert!(
        outcome.is_ok(),
        "the claim matrix disagrees with the documents it governs:\n\n{}",
        report.unwrap_or_default()
    );
    let report = outcome.expect("asserted Ok immediately above");

    assert_eq!(report.rows(), CLAIM_MATRIX.len(), "every row was decided");
    assert_eq!(
        report.enforced, 10,
        "ten repairs are protected: suite scope (fln-suite-witness-ajn8), \
         the fln-olean header (86035037), the README install \
         one-liner (a368ea0b), the README bench-apparatus inventory \
         (fln-bench-apparatus-empty-referent-bkw6), and six README sentences corrected by \
         franken_lean-z8j.1.19"
    );
    assert_eq!(
        report.supported, 1,
        "the <= 12 KLOC covenant is earned and recorded as such, so the matrix does not imply \
         the whole B3 sentence is unsupported"
    );
    assert_eq!(report.acknowledged, 13, "the standing overclaims");
    assert_eq!(
        report.censuses,
        CONCEPT_CENSUS.len(),
        "every conservation law balanced"
    );
    assert!(
        report.sites > CLAIM_MATRIX.len(),
        "multi-site rows exist, so sites must exceed rows: {} sites, {} rows",
        report.sites,
        CLAIM_MATRIX.len()
    );
    assert_eq!(
        report.citations,
        EVIDENCE_CITATIONS.len(),
        "every cited fact still holds; if this falls, a row's evidence has rotted and the \
         prose needs re-reading, not the citation adjusting"
    );
}

/// The failure this whole mechanism was added for.
///
/// On 2026-07-25 two rows in this matrix were factually false — `B3-INDEPENDENT-CHECKER`
/// called `fln-checker` "a 6-line charter stub" after it reached 149 lines, and
/// `B3-CONSENSUS-HALTS` said "there is no council to disagree" after `council.rs` landed —
/// and every anchor still matched, so the gate stayed green. The wording in the documents
/// had not changed; the tree had. Nothing here could see that until citations existed.
#[test]
fn evidence_that_has_gone_stale_is_caught_even_though_the_anchors_still_match() {
    let target = row("DAEMON-WARM-ATTACH-SLO");
    let citation = EVIDENCE_CITATIONS
        .iter()
        .find(|(id, _)| *id == target.id)
        .map(|(_, citation)| *citation);
    assert!(citation.is_some(), "{} has a cited fact", target.id);
    let citation = citation.expect("asserted Some above");

    // The row's evidence now names the implemented diagnostic-projection surface. Remove it,
    // and the row is wrong while its warm-attach anchor in README.md is untouched.
    let erased = String::new();
    let faults = scan(
        &[*target],
        &[],
        &[(target.id, citation)],
        real_with_path(citation.path(), erased),
    )
    .expect_err("a row whose cited fact moved must fail");

    assert!(
        faults.iter().any(|fault| matches!(
            fault,
            WitnessFault::StaleEvidence { id, .. } if id == target.id
        )),
        "expected StaleEvidence for {}: {faults:?}",
        target.id
    );
    assert!(
        render(&faults).contains("the wording in the documents did not change, the tree did"),
        "the refusal must name why nothing else caught it"
    );
    assert!(
        render(&faults).contains("Do not adjust the citation to match reality"),
        "the refusal must close the obvious escape, which is to move the number"
    );
}

/// The ratchet: no row may be added without a tripwire.
///
/// **This is a floor, not coverage**, and the distinction is the whole finding. It guarantees
/// every row has *a* checkable fact; it does not make the row current. A citation catches only
/// rot someone anticipated well enough to cite, and both rows that rotted on 2026-07-25 rotted
/// in ways nobody anticipated — found by re-reading prose, not by any check. Reading a green
/// run here as "the evidence is current" is exactly the over-reading this matrix exists to
/// refuse.
#[test]
fn every_row_cites_at_least_one_checkable_fact() {
    for row in &CLAIM_MATRIX {
        let cited = EVIDENCE_CITATIONS.iter().any(|(id, _)| *id == row.id);
        assert!(
            cited,
            "{} has no citation: its evidence is prose that nothing checks, so it can go \
             factually false while every anchor still matches — which is precisely how \
             B3-INDEPENDENT-CHECKER and B3-CONSENSUS-HALTS rotted. Add a Citation naming one \
             load-bearing fact the evidence asserts.",
            row.id
        );
    }
}

/// A citation whose fact is *already* false at authoring time would be a tripwire that fires
/// on day one and gets deleted rather than heeded, so the live table must be clean — which the
/// clean-tree scan asserts — and every row must be reachable, which this asserts.
#[test]
fn a_citation_naming_no_row_is_refused() {
    let citation = EVIDENCE_CITATIONS
        .first()
        .map(|(_, citation)| *citation)
        .expect("the table is non-empty");
    let faults = scan(
        &CLAIM_MATRIX,
        &[],
        &[("NO-SUCH-CLAIM-ROW", citation)],
        real_reader(),
    )
    .expect_err("a citation that checks nothing");
    assert!(
        faults
            .iter()
            .any(|fault| matches!(fault, WitnessFault::CitationForUnknownRow { .. })),
        "{faults:?}"
    );
}

#[test]
fn the_matrix_states_what_it_does_not_govern() {
    assert!(
        GOVERNED_SCOPE.contains("NOT covered"),
        "a partial projection that does not declare its edges reads as total coverage"
    );
    assert!(
        GOVERNED_SCOPE.contains("does not mean the documentation is accurate"),
        "the scope statement must refuse the reading a green run invites"
    );
    assert!(
        GOVERNED_SCOPE.contains("every other repeated claim in these documents is unwatched"),
        "the censuses cover three concepts; the scope must say the rest are not covered, or \
         the census itself becomes a false all-clear"
    );
}

// ---------------------------------------------------------------------------
// Known-bad: repaired wording returning
// ---------------------------------------------------------------------------

#[test]
fn a_repaired_overclaim_coming_back_is_caught() {
    for id in [
        "SUITE-INTEGRATION",
        "OLEAN-WRITE-CRATE-HEADER",
        "INSTALL-ONELINER-RUNNABLE",
        "README-DROP-IN-TODAY",
        "README-COMPARISON-TABLE-PRESENT-TENSE",
        "README-TRUST-BULLETS-PRESENT-TENSE",
        "README-LEANC-LIVE-TODAY",
        "README-SUITE-LINKED",
        "README-PG5-NO-REFERENCE-IN-CI",
    ] {
        let target = row(id);
        assert_eq!(target.enforcement, Enforcement::Enforced);
        let site = target.sites.first().expect("enforced rows have a site");

        // Confirm the repair is real before proving the plant fires, so this cannot pass by
        // testing a claim that was never fixed.
        let live = read_doc(site.document);
        assert!(
            !live.contains(site.text),
            "{id}: the anchor is still in {} — the repair this test depends on did not happen",
            site.document
        );

        let regressed = format!("{live}\n\nand then someone put it back: {}\n", site.text);
        let faults = scan(&[*target], &[], &[], real_with(site.document, regressed))
            .expect_err("restored wording must fail the gate");
        assert!(
            faults.iter().any(|fault| matches!(
                fault,
                WitnessFault::Regressed { id: found, .. } if found == id
            )),
            "expected Regressed for {id}: {faults:?}"
        );
    }
}

#[test]
fn suite_claims_follow_the_host_cli_graph_and_pinned_checkouts() {
    let output = std::process::Command::new("python3")
        .args(["-I", "-S", "-B", "scripts/ci/suite_consumers.py"])
        .current_dir(workspace_root())
        .output()
        .expect("launch the test-only offline Cargo graph check");
    assert!(
        output.status.success(),
        "suite dependencies: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let report = String::from_utf8(output.stdout).expect("UTF-8 dependency evidence");
    for control in [
        "no direct edge",
        "wrong revision",
        "dev-only",
        "disabled optional",
        "feature disabled",
        "linked without consumer",
    ] {
        assert!(
            report.contains(control),
            "missing {control} control: {report}"
        );
    }
    println!("{report}");
}

/// The install one-liner occurred **twice** in one document; a repair of one site would have
/// left the other. An enforced row fails on any occurrence and reports how many.
#[test]
fn a_partial_repair_within_one_document_cannot_pass() {
    let target = row("INSTALL-ONELINER-RUNNABLE");
    let site = target.sites.first().expect("has a site");
    let doc = format!(
        "hero:\n{}\n\nprose\n\ninstall section:\n{}\n",
        site.text, site.text
    );
    let faults = scan(
        &[*target],
        &[],
        &[],
        planted(BTreeMap::from([(site.document, doc)])),
    )
    .expect_err("two sites in one document");
    let first = faults.first();
    assert!(
        matches!(first, Some(WitnessFault::Regressed { occurrences: 2, .. })),
        "expected Regressed carrying occurrences=2 — the count is what tells a repairer a \
         second site exists — got {first:?}"
    );
}

// ---------------------------------------------------------------------------
// Slice 2: multi-site rows
// ---------------------------------------------------------------------------

/// The property slice 1 could not express. "Disagreement halts" is asserted seven times in
/// four phrasings; repairing all but one must fail.
#[test]
fn repairing_all_but_one_site_of_a_multi_site_claim_fails() {
    let target = row("B3-CONSENSUS-HALTS");
    assert!(
        target.sites.len() >= 5,
        "the consensus claim spans at least five governed sites, got {}",
        target.sites.len()
    );

    // Repair every README site; leave the other documents alone.
    let readme = read_doc("README.md");
    let mut repaired = readme.clone();
    for site in target.sites.iter().filter(|s| s.document == "README.md") {
        repaired = repaired.replace(site.text, "the consensus story is not yet earned");
    }
    assert_ne!(repaired, readme, "the plant did not apply");

    let faults = scan(&[*target], &[], &[], real_with("README.md", repaired))
        .expect_err("a partial repair across sites must not pass");
    assert!(
        faults.iter().any(|fault| matches!(
            fault,
            WitnessFault::StaleAcknowledgement { id, .. } if id == target.id
        )),
        "expected StaleAcknowledgement for the repaired sites: {faults:?}"
    );
    assert!(
        render(&faults).contains("Promote the row"),
        "the refusal must say what to do about it"
    );
}

#[test]
fn a_silently_repaired_overclaim_is_caught() {
    let target = row("DAEMON-WARM-ATTACH-SLO");
    assert_eq!(target.enforcement, Enforcement::Acknowledged);
    let site = target.sites.first().expect("has a site");

    let repaired = read_doc(site.document).replace(site.text, "warm attach is not yet measured");
    let faults = scan(&[*target], &[], &[], real_with(site.document, repaired))
        .expect_err("a repair the matrix did not follow must fail");
    assert!(
        faults.iter().any(|fault| matches!(
            fault,
            WitnessFault::StaleAcknowledgement { id, .. } if id == target.id
        )),
        "{faults:?}"
    );
}

/// **The definition split cannot be carried, resolved, or diluted silently.**
///
/// `PARITY-LEDGER-L2-MEANS-TWO-THINGS` records that L2 is defined twice, differently, and
/// that each document is internally consistent — which is why no single-document check sees
/// it. This proves the row fires in all three directions that matter, because a row that
/// only records a contradiction is a note, and a note is what everyone has already read past.
///
/// Note the second case especially: rewriting the ledger's local definition to MATCH the
/// plan is the good outcome, and it still fails until someone updates this row. That is
/// deliberate. The gate's job is not to prefer a definition — it is to make sure the moment
/// anyone changes one, a human states which one now governs.
#[test]
fn neither_definition_of_l2_can_move_without_failing_the_row_that_records_the_split() {
    const LEDGER: &str = "ci/PARITY_LEDGER.txt";
    const PLAN: &str = "COMPREHENSIVE_PLAN_FOR_THE_DESIGN_OF_FRANKEN_LEAN.md";
    let target = row("PARITY-LEDGER-L2-MEANS-TWO-THINGS");
    assert_eq!(target.enforcement, Enforcement::Acknowledged);
    assert_eq!(target.sites.len(), 2, "the split needs both definitions");

    // 1. The ledger's local definition is rewritten to match the plan — the RESOLUTION.
    let resolved = read_doc(LEDGER).replace(
        "the pinned Reference binary produced the expected value",
        "a gated corpus pass covered the symbol",
    );
    let faults = scan(&[*target], &[], &[], real_with_path(LEDGER, resolved))
        .expect_err("resolving the split must still fail until the row is updated");
    assert!(
        faults.iter().any(|fault| matches!(
            fault,
            WitnessFault::StaleAcknowledgement { id, document } if id == target.id && document == LEDGER
        )),
        "{faults:?}"
    );

    // 2. The plan's ladder is widened to admit what the ledger already does — the opposite
    //    resolution, which must fail identically. Neither document gets to move alone.
    let widened = read_doc(PLAN).replace(
        "**L2 behavioral** (gated corpus passes; exclusions explicit)",
        "**L2 behavioral** (oracle-produced values compared; exclusions explicit)",
    );
    let faults = scan(&[*target], &[], &[], real_with_path(PLAN, widened))
        .expect_err("widening the plan's ladder must fail until the row is updated");
    assert!(
        faults.iter().any(|fault| matches!(
            fault,
            WitnessFault::StaleAcknowledgement { id, document } if id == target.id && document == PLAN
        )),
        "{faults:?}"
    );

    // 3. Both definitions untouched, but ONE row's level moves. The population the evidence
    //    counts is no longer 85, so the citation fires: the split is unchanged and the
    //    sentence describing its blast radius is not.
    let citation = EVIDENCE_CITATIONS
        .iter()
        .find(|(id, _)| *id == target.id)
        .map(|(_, citation)| *citation)
        .expect("the row cites the population that depends on the definition");
    let demoted = read_doc(LEDGER).replacen("| L2 |", "| L1 |", 1);
    let faults = scan(
        &[*target],
        &[],
        &[(target.id, citation)],
        real_with_path(LEDGER, demoted),
    )
    .expect_err("moving one row's level must make the recorded count stale");
    assert!(
        faults.iter().any(|fault| matches!(
            fault,
            WitnessFault::StaleEvidence { id, .. } if id == target.id
        )),
        "{faults:?}"
    );
}

/// A supported claim disappearing is a different failure with a different repair: either a
/// true claim was dropped, or the capability regressed.
#[test]
fn a_vanishing_supported_claim_is_caught() {
    let target = row("B3-KERNEL-LOC-COVENANT");
    assert_eq!(target.enforcement, Enforcement::Supported);
    assert_eq!(
        target.state,
        ClaimState::Observed,
        "a Supported row records an earned claim"
    );
    let site = target.sites.first().expect("has a site");

    let stripped = read_doc(site.document).replace(site.text, "the kernel is small");
    let faults = scan(&[*target], &[], &[], real_with(site.document, stripped))
        .expect_err("a supported claim vanishing must fail");
    assert!(
        matches!(
            faults.first(),
            Some(WitnessFault::SupportedClaimVanished { .. })
        ),
        "{faults:?}"
    );
    assert!(
        render(&faults).contains("do not delete the row to make this pass"),
        "the refusal must close the obvious escape"
    );
}

// ---------------------------------------------------------------------------
// Slice 2: the conservation census
// ---------------------------------------------------------------------------

#[test]
fn a_new_ungoverned_assertion_breaks_the_census() {
    let census = CONCEPT_CENSUS
        .iter()
        .find(|c| c.keyword == "dual-engine")
        .expect("the dual-engine census exists");

    let readme = format!(
        "{}\n\nand elsewhere someone wrote about the dual-engine kernel again.\n",
        read_doc("README.md")
    );
    let faults = scan(
        &CLAIM_MATRIX,
        &CONCEPT_CENSUS,
        &EVIDENCE_CITATIONS,
        real_with("README.md", readme),
    )
    .expect_err("an assertion added anywhere must break conservation");
    assert!(
        faults.iter().any(|fault| matches!(
            fault,
            WitnessFault::CensusDrift { concept, counted, governed, allowance }
                if concept == census.concept
                    && *counted == *governed + *allowance + 1
        )),
        "expected CensusDrift showing exactly one unaccounted assertion: {faults:?}"
    );
    assert!(
        render(&faults).contains("Do not adjust the number without deciding which happened"),
        "the refusal must refuse the lazy repair"
    );
}

#[test]
fn deleting_an_ungoverned_assertion_also_breaks_the_census() {
    // Conservation is an equality, not a ceiling: silent removal is caught too.
    let readme = read_doc("README.md").replacen("dual-engine", "two-engine", 1);
    let faults = scan(
        &CLAIM_MATRIX,
        &CONCEPT_CENSUS,
        &EVIDENCE_CITATIONS,
        real_with("README.md", readme),
    )
    .expect_err("an assertion removed anywhere must break conservation");
    assert!(
        faults
            .iter()
            .any(|fault| matches!(fault, WitnessFault::CensusDrift { .. })),
        "{faults:?}"
    );
}

#[test]
fn the_governed_half_of_the_census_is_computed_not_declared() {
    // If this were a hand-maintained number it could drift from the matrix it describes.
    let from_matrix = governed_occurrences(&CLAIM_MATRIX, "dual-engine");
    let by_hand: usize = CLAIM_MATRIX
        .iter()
        .flat_map(|row| row.sites.iter())
        .filter(|site| site.text.contains("dual-engine"))
        .count();
    assert_eq!(
        from_matrix, by_hand,
        "the census's governed count must come from the rows themselves"
    );
    assert!(
        from_matrix > 0,
        "the dual-engine claim is governed somewhere"
    );
}

// ---------------------------------------------------------------------------
// Structural failures
// ---------------------------------------------------------------------------

#[test]
fn an_unreadable_governed_document_is_inconclusive_never_a_pass() {
    let target = row("B3-DUAL-ENGINE");
    let faults = scan(&[*target], &[], &[], |_document| {
        Err("permission denied".to_string())
    })
    .expect_err("a document that cannot be read establishes nothing");
    assert!(
        matches!(
            faults.first(),
            Some(WitnessFault::UnreadableDocument { .. })
        ),
        "{faults:?}"
    );
    assert!(
        render(&faults).contains("inconclusive, never a pass"),
        "FL-INV-07: an unestablished claim is not a satisfied one"
    );
}

#[test]
fn a_duplicate_claim_id_is_refused() {
    let target = *row("TACTICS-ON-GOLEM");
    let faults = scan(&[target, target], &[], &[], real_reader())
        .expect_err("one row would shadow the other");
    assert!(
        faults.iter().any(|fault| matches!(
            fault,
            WitnessFault::DuplicateClaimId { id } if id == target.id
        )),
        "{faults:?}"
    );
}

#[test]
fn a_row_with_no_sites_is_refused() {
    let empty = ClaimRow {
        sites: &[],
        ..*row("TACTICS-ON-GOLEM")
    };
    let faults = scan(&[empty], &[], &[], real_reader()).expect_err("a row that decides nothing");
    assert!(
        matches!(faults.first(), Some(WitnessFault::EmptyClaimRow { .. })),
        "{faults:?}"
    );
}

#[test]
fn the_gate_reports_every_disagreement_at_once_and_deterministically() {
    let enforced = row("OLEAN-WRITE-CRATE-HEADER");
    let acknowledged = row("DAEMON-WARM-ATTACH-SLO");
    let docs = BTreeMap::from([
        (
            enforced.sites[0].document,
            format!("regressed: {}", enforced.sites[0].text),
        ),
        (acknowledged.sites[0].document, "nothing here".to_string()),
    ]);
    let faults =
        scan(&[*enforced, *acknowledged], &[], &[], planted(docs.clone())).expect_err("two faults");
    assert_eq!(
        faults.len(),
        2,
        "both directions in one run, not stop at the first: {faults:?}"
    );

    let again = scan(&[*enforced, *acknowledged], &[], &[], planted(docs)).expect_err("two faults");
    assert_eq!(faults, again, "same inputs, same report (FL-INV-01)");
    let mut sorted = faults.clone();
    sorted.sort();
    assert_eq!(faults, sorted, "faults come back sorted");
}

// ---------------------------------------------------------------------------
// Row hygiene
// ---------------------------------------------------------------------------

#[test]
fn every_row_carries_what_a_reviewer_needs() {
    for row in &CLAIM_MATRIX {
        assert!(!row.id.is_empty(), "a row needs a citable id");
        assert!(
            row.id
                .chars()
                .all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '-'),
            "{}: ids are SCREAMING-KEBAB so they read as citations in a bead",
            row.id
        );
        assert!(!row.sites.is_empty(), "{}: a row without sites", row.id);
        for site in row.sites {
            assert!(!site.text.is_empty(), "{}: empty anchor", row.id);
            assert!(!site.document.is_empty(), "{}: empty document", row.id);
        }
        assert!(
            row.evidence.len() > 60,
            "{}: evidence must say what the tree supports, not restate the state",
            row.id
        );

        match row.enforcement {
            // A standing overclaim cannot be certified by the matrix that records it.
            Enforcement::Acknowledged => assert!(
                !matches!(row.state, ClaimState::Observed | ClaimState::Proven),
                "{}: an acknowledged overclaim cannot be OBSERVED or PROVEN",
                row.id
            ),
            // A supported row is the opposite: it exists to record an earned claim.
            Enforcement::Supported => assert!(
                matches!(row.state, ClaimState::Observed | ClaimState::Proven),
                "{}: a Supported row must be OBSERVED or PROVEN, else it is not supported",
                row.id
            ),
            Enforcement::Enforced => {}
        }
    }
}

// ---------------------------------------------------------------------------
// The empty-referent join: a claim bound to the cardinality of what it asserts
// ---------------------------------------------------------------------------

/// The workspace's own member manifests, resolved from the root manifest's `members` globs.
///
/// **Derived, never listed.** A hand-written scope rots silently, and a plain directory walk
/// is worse than useless here: it picks up the twelve throwaway `Cargo.toml` fixtures under
/// `scripts/e2e/artifacts/`, so a bench target planted in a *fixture* would read as a bench
/// target in the *workspace*. The workspace defines its own membership; asking it is the only
/// answer that stays correct when a crate is added tomorrow.
fn workspace_member_manifests() -> Vec<PathBuf> {
    let root = workspace_root();
    let text = fs::read_to_string(root.join("Cargo.toml")).expect("root manifest is readable");
    let members = text
        .lines()
        .find(|line| line.trim_start().starts_with("members"))
        .and_then(|line| line.split_once('['))
        .and_then(|(_, rest)| rest.split_once(']'))
        .map(|(inner, _)| inner.to_string())
        .expect("the root manifest declares a members array");

    let mut manifests = vec![root.join("Cargo.toml")];
    for entry in members.split(',') {
        let entry = entry.trim().trim_matches('"');
        if entry.is_empty() {
            continue;
        }
        match entry.strip_suffix("/*") {
            Some(parent) => {
                let dir = root.join(parent);
                let read = fs::read_dir(&dir)
                    .map_err(|e| format!("member glob {entry} names {dir:?}: {e}"))
                    .expect("a members glob must name a readable directory");
                for child in read.flatten() {
                    let manifest = child.path().join("Cargo.toml");
                    if manifest.is_file() {
                        manifests.push(manifest);
                    }
                }
            }
            // A literal member path. Anything else — a `**`, a negation — is a form this
            // resolver has not been taught, and guessing would silently narrow the scope.
            None => {
                assert!(
                    !entry.contains('*'),
                    "member entry {entry:?} uses a glob form this resolver does not \
                     understand; teach it rather than letting the scope narrow silently"
                );
                manifests.push(root.join(entry).join("Cargo.toml"));
            }
        }
    }
    manifests
}

/// The number `README.md` discloses, read **out of the document** rather than transcribed
/// here — an assertion that agrees with its own copy of the answer proves nothing.
/// Every `.rs` file in the kernel's covenant closure, walked the way `count_loc` walks it:
/// `crates/fln-kernel/src` recursively, symlinks skipped, `.rs` only. Files, never lines — the
/// line predicate has exactly one implementation and this must not become a second.
fn kernel_covenant_source_files() -> Vec<PathBuf> {
    let mut found = Vec::new();
    let mut stack = vec![workspace_root().join("crates/fln-kernel/src")];
    while let Some(dir) = stack.pop() {
        let entries = fs::read_dir(&dir)
            .map_err(|e| format!("kernel source directory {dir:?} is unreadable: {e}"))
            .expect("the covenanted crate's source directory must be readable");
        for entry in entries {
            let entry = entry.expect("an entry under the kernel source must be readable");
            let file_type = entry
                .file_type()
                .expect("an entry under the kernel source must have a file type");
            let path = entry.path();
            if file_type.is_symlink() {
                continue;
            }
            if file_type.is_dir() {
                stack.push(path);
            } else if file_type.is_file() && path.extension().is_some_and(|ext| ext == "rs") {
                found.push(path);
            }
        }
    }
    found.sort();
    found
}

/// The file cardinality `B3-KERNEL-LOC-COVENANT` discloses. Absent is an unanswered question,
/// not a clean tree; twice is an editor who added a number instead of correcting the bound one.
fn disclosed_kernel_file_count(evidence: &str) -> usize {
    const MARKER: &str = " files under crates/fln-kernel/src";
    let occurrences = evidence.matches(MARKER).count();
    assert_eq!(
        occurrences, 1,
        "B3-KERNEL-LOC-COVENANT must disclose the kernel's file cardinality exactly once, as \
         `<n>{MARKER}`; found {occurrences}"
    );
    let at = evidence
        .find(MARKER)
        .expect("asserted present immediately above");
    let digits: String = evidence[..at]
        .chars()
        .rev()
        .take_while(char::is_ascii_digit)
        .collect::<String>()
        .chars()
        .rev()
        .collect();
    digits
        .parse()
        .expect("the disclosed kernel file cardinality must be a number")
}

fn disclosed_bench_target_count(readme: &str) -> usize {
    const MARKER: &str = " bench targets";
    let at = readme.find(MARKER).expect(
        "README.md must disclose the bench-target inventory beside the performance gates; \
         the disclosure is absent, which is an unanswered question rather than a clean tree",
    );
    let digits: String = readme[..at]
        .chars()
        .rev()
        .take_while(char::is_ascii_digit)
        .collect::<String>()
        .chars()
        .rev()
        .collect();
    digits
        .parse()
        .expect("the disclosed bench-target count must be a number")
}

/// **The empty-referent guard** (bead `fln-bench-apparatus-empty-referent-bkw6`).
///
/// Every instance in AGENTS.md item 7 is a claim whose evidence *exists* with the join to it
/// unwatched — a bound and its configuration, a level and its oracle, a capture and its pin.
/// `README.md` asserted that each of fifteen performance gates **has** a bench binary and a
/// committed baseline while the workspace had none, and that shape has no join to watch: there
/// is no evidence object to compare the claim against, so every technique item 7 recommends is
/// structurally blind to it. What finds it is asking whether the thing a sentence says exists,
/// exists.
///
/// So the claim is bound to the **cardinality** of what it asserts, and fails in both
/// directions: a bench target appearing makes the disclosure stale, and editing the disclosed
/// number without the tree moving makes it wrong.
///
/// Counting only `[[bench]]` sections would be a false clean of exactly the kind
/// `FLN-STRUCT-040` was found producing — cargo auto-discovers `benches/*.rs` with no manifest
/// section at all — so both signals are counted.
#[test]
fn the_bench_apparatus_disclosure_matches_the_measured_inventory() {
    let manifests = workspace_member_manifests();
    assert!(
        manifests.len() >= 30,
        "resolved only {} member manifests; a scan that cannot see the workspace reports a \
         false clean rather than an empty inventory",
        manifests.len()
    );

    let mut declared = 0usize;
    let mut autodiscovered = 0usize;
    for manifest in &manifests {
        let text = fs::read_to_string(manifest)
            .map_err(|e| format!("member manifest {manifest:?} is unreadable: {e}"))
            .expect("a manifest the workspace declares as a member must be readable");
        declared += text.matches("[[bench]]").count();
        if manifest
            .parent()
            .is_some_and(|dir| dir.join("benches").is_dir())
        {
            autodiscovered += 1;
        }
    }
    let measured = declared + autodiscovered;
    let disclosed = disclosed_bench_target_count(&read_doc("README.md"));

    assert_eq!(
        measured,
        disclosed,
        "README.md discloses {disclosed} bench target(s); the workspace has {measured} \
         ({declared} declared as [[bench]], {autodiscovered} auto-discovered from a benches/ \
         directory) across {} member manifests.\n\
         Re-read the whole paragraph under the performance table rather than only the number: \
         if the apparatus has arrived, the sentence saying no gate has been measured is false \
         too, and claim row PERF-GATE-BENCH-APPARATUS needs promoting rather than editing.",
        manifests.len()
    );
}

/// The kernel covenant's disclosed closure, bound to the measured one in both directions.
///
/// `fln-bench-apparatus-empty-referent-bkw6`'s move — bind a claim to the **cardinality** of
/// what it asserts — applied to the one `Supported` row in this matrix. It is a test rather
/// than a `Citation` because the far end is a directory, not a document.
///
/// **Only the file count is bound, and that is the design, not a shortfall.** The covenant's
/// line count moves on every kernel edit, so pinning it would redden six panes' workspace on
/// every legitimate change and be bypassed; and re-deriving it here would plant a second copy
/// of `count_loc`'s predicate — which is the drift that produced the defect this test exists
/// because of. Until `fbb9de1b` the row disclosed `6,535 lines across 5 files`, a figure
/// produced by counting every line rather than by the covenant's counter: wrong by 1,119
/// lines on the day it was written, and unseen for as long as nothing joined the two.
///
/// A file entering or leaving the TCB is the opposite kind of event: rare, and exactly the
/// growth D6 requires be disclosed first. It has already happened once unnoticed — `council.rs`
/// entered at `104bd8b1` and the row still said five files.
///
/// This walks the closure `count_loc` walks — `crates/fln-kernel/src/**/*.rs`, symlinks
/// skipped — and counts **files, never lines**.
#[test]
fn the_kernel_covenant_disclosure_matches_the_measured_closure() {
    let measured = kernel_covenant_source_files();
    assert!(
        measured.len() >= 3,
        "resolved only {} source file(s) under crates/fln-kernel/src; a walk that cannot see \
         the kernel reports a false clean rather than an empty TCB",
        measured.len()
    );

    let row = CLAIM_MATRIX
        .iter()
        .find(|row| row.id == "B3-KERNEL-LOC-COVENANT")
        .expect("the covenant row is this matrix's only Supported row and must exist");
    let disclosed = disclosed_kernel_file_count(row.evidence);

    let names = measured
        .iter()
        .map(|path| {
            path.file_name()
                .map(|name| name.to_string_lossy().into_owned())
                .unwrap_or_default()
        })
        .collect::<Vec<_>>()
        .join(", ");

    assert_eq!(
        measured.len(),
        disclosed,
        "B3-KERNEL-LOC-COVENANT discloses {disclosed} file(s) in fln-kernel's trusted closure; \
         the tree has {} — {names}.\n\
         A file entering or leaving fln-kernel changes what is trusted, which D6 says must be \
         disclosed first rather than noticed later. Correct the row's disclosure, and read the \
         rest of the row before you do: the headroom recorded there was measured at one commit \
         and this test deliberately does not check it, because a second copy of count_loc's \
         predicate is what made that number wrong the first time (bead t0g7).",
        measured.len()
    );
}

/// A doctored disclosure must parse as the doctored number — the negative control the
/// assertion above cannot contain, proving the comparison reads the row and not a constant.
#[test]
fn the_covenant_cardinality_probe_reads_the_disclosure_not_a_constant() {
    let doctored = "the trusted closure is 99 files under crates/fln-kernel/src, and that \
                    cardinality is bound in both directions";
    assert_eq!(disclosed_kernel_file_count(doctored), 99);
}

/// A row that has lost its disclosure must refuse. Returning zero, or quietly defaulting to
/// the measured value, would make the probe pass on one of the states it exists to catch.
#[test]
#[should_panic(expected = "must disclose the kernel's file cardinality exactly once")]
fn a_covenant_row_with_no_cardinality_disclosure_refuses_rather_than_passing() {
    disclosed_kernel_file_count("a row that says nothing at all about the trusted closure");
}

#[test]
fn every_census_declares_why_its_remainder_is_ungoverned() {
    for census in &CONCEPT_CENSUS {
        assert!(
            !census.keyword.is_empty(),
            "{}: empty keyword",
            census.concept
        );
        assert!(
            !census.documents.is_empty(),
            "{}: a census over no documents",
            census.concept
        );
        assert!(
            census.allowance_reason.len() > 60,
            "{}: an undeclared remainder is a silent gap, which is the failure the census \
             exists to prevent",
            census.concept
        );
    }
}

/// Parse the canonical disclosure out of the L2-split row's evidence.
///
/// Refuses a missing, reworded, or non-numeric block by panicking rather than returning a
/// default. A guard that silently accepts a disclosure it could not find would pass
/// vacuously on exactly the edit it exists to catch — someone softening the sentence — which
/// is `k60n`'s recorded failure and pfei R5's cheapest escape.
fn parse_measured_split(evidence: &str) -> (usize, usize, usize) {
    const OPEN: &str = "MEASURED-SPLIT ";
    const CLOSE: &str = " END-MEASURED-SPLIT";
    let start = evidence.find(OPEN).unwrap_or_else(|| {
        panic!(
            "the L2-split row's evidence carries no MEASURED-SPLIT block. A reworded or \
             digit-less disclosure is refused as a VACUOUS comparison rather than passed: \
             the point of this row is that the prose and ci/PARITY_LEDGER.txt cannot move \
             independently, and deleting the block would otherwise be the way to go green."
        )
    });
    let rest = &evidence[start + OPEN.len()..];
    let end = rest
        .find(CLOSE)
        .unwrap_or_else(|| panic!("the MEASURED-SPLIT block is not terminated by {CLOSE:?}"));

    let (mut l2, mut earned, mut neither) = (None, None, None);
    for token in rest[..end].split_whitespace() {
        let (key, value) = token
            .split_once('=')
            .unwrap_or_else(|| panic!("malformed MEASURED-SPLIT token {token:?}"));
        let parsed: usize = value
            .parse()
            .unwrap_or_else(|_| panic!("non-numeric MEASURED-SPLIT token {token:?}"));
        match key {
            "l2" => l2 = Some(parsed),
            "ledger-earned" => earned = Some(parsed),
            "neither" => neither = Some(parsed),
            other => panic!("unknown MEASURED-SPLIT key {other:?}"),
        }
    }
    (
        l2.expect("MEASURED-SPLIT must carry l2="),
        earned.expect("MEASURED-SPLIT must carry ledger-earned="),
        neither.expect("MEASURED-SPLIT must carry neither="),
    )
}

/// The L2-split row's figures are re-derived from the ledger and compared in BOTH directions.
///
/// **This is the join that was missing, and its absence is measured rather than supposed.**
/// Until 2026-07-27 the row's prose said "all 94 rows were earned against the second
/// definition" while its own [`EVIDENCE_CITATIONS`] entry asserted `85`. Both sat in this
/// file, neither was wrong about what it counted, and nothing compared them — so the
/// description of the contradiction was itself false for two days while every anchor matched
/// and every test was green. `evidence_that_has_gone_stale_is_caught_...` catches the tree
/// moving under a citation; nothing caught the *prose* disagreeing with the citation.
///
/// **Equality in both directions, deliberately, and the direction that looks wrong is the
/// point.** A new L2 row reddens this test until someone states which definition earned it —
/// which is the whole question the bead exists to keep open. The one-way-plus-floor shape is
/// for a declared remainder of permitted violations, which shrinks as people repair it; this
/// is a disclosure of a *measured population*, which does not (the `3s8w` ruling).
///
/// **What this does not earn.** It binds the numbers, never the argument: it cannot tell
/// whether "earned under the ledger's definition" is the right reading of any row, only that
/// the count in the prose is the count in the file. It does not decide which definition wins,
/// and it does not make the standing contradiction reddenable — the row stays
/// [`Enforcement::Acknowledged`] and green by design.
#[test]
fn the_l2_split_disclosure_matches_the_measured_ledger() {
    let ledger = fs::read_to_string(workspace_root().join("ci/PARITY_LEDGER.txt"))
        .expect("ci/PARITY_LEDGER.txt must be readable");

    let records: Vec<Vec<&str>> = ledger
        .lines()
        .filter(|line| line.starts_with("row "))
        .map(|line| line.split('|').map(str::trim).collect())
        .collect();

    // A scan that cannot see the ledger must report a broken scan, never a clean tree. The
    // floor sits far below the live 94 so it separates "parsed the file" from "parsed
    // nothing" without reddening whenever a row is added.
    assert!(
        records.len() >= 50,
        "parsed only {} row records from ci/PARITY_LEDGER.txt; a scan that cannot see the \
         ledger reports a false clean rather than an empty population",
        records.len()
    );
    assert!(
        records.iter().all(|fields| fields.len() >= 7),
        "a row record with fewer than 7 fields means the ledger's column shape moved, and \
         every count derived below would be fiction rather than a finding"
    );

    let l2: Vec<&Vec<&str>> = records.iter().filter(|fields| fields[4] == "L2").collect();
    // Derived from the ORACLE column rather than from a list of oracle kinds, so a new kind
    // that is not the pinned binary joins the "meets neither" population automatically.
    let neither = l2
        .iter()
        .filter(|fields| fields[6] != "pinned-binary")
        .count();
    let ledger_earned = l2.len() - neither;

    assert!(
        neither > 0 && ledger_earned > 0,
        "measured {ledger_earned} earned / {neither} neither: a split with an empty half is \
         not the split this row describes, and would pass vacuously in one direction"
    );

    let (disclosed_l2, disclosed_earned, disclosed_neither) =
        parse_measured_split(row("PARITY-LEDGER-L2-MEANS-TWO-THINGS").evidence);

    assert_eq!(
        disclosed_l2,
        l2.len(),
        "the row discloses l2={disclosed_l2}; ci/PARITY_LEDGER.txt holds {} L2 rows. Either \
         the ledger moved without the disclosure or the disclosure moved without the ledger.",
        l2.len()
    );
    assert_eq!(
        disclosed_earned, ledger_earned,
        "the row discloses ledger-earned={disclosed_earned}; {ledger_earned} L2 rows carry \
         oracle=pinned-binary, which is what the ledger's own L2 tier requires"
    );
    assert_eq!(
        disclosed_neither, neither,
        "the row discloses neither={disclosed_neither}; {neither} L2 rows carry an oracle \
         that is not the pinned binary and so meet neither definition"
    );
    // A conservation assertion stood here and was REMOVED as unkillable, recorded where it
    // stood rather than deleted silently (`k60n`'s tenth mutant, same resolution). Because
    // `ledger_earned` is *derived* as `l2.len() - neither`, the three equalities above entail
    // `disclosed_earned + disclosed_neither == disclosed_l2`: any triple that breaks
    // conservation must already disagree with a measured value, so no mutation can reach the
    // conservation check first. Measured, not reasoned — the planted mutant intended for it
    // died at the `ledger-earned` equality instead. A check that cannot fail is decoration,
    // and decoration in a guard is worse than absence because it reads as coverage.
}

// ---------------------------------------------------------------------------
// Performance Gate Promotion Enforcement (`PG-1..PG-M`, beads gtxv.47 & .48)
// ---------------------------------------------------------------------------

#[test]
fn witness_pg_promotion_enforces_valid_current_epoch_same_invocation_flame_backed_bundle() {
    use fln_bench::gate_bundle::{
        ComparatorPosture, GATE_BUNDLE_SCHEMA, GateBundleRecord, GateRunOutput, GateVerdict,
        build_validated_candidate_from_measurements, write_gate_bundle,
    };
    use fln_bench::gates::{PerfGateId, SuiteLockEpoch};
    use fln_bench::profile::{TrialProfileSample, capture_flame_artifact};
    use fln_bench::stats::{
        EProcessDecision, GateCardContext, TailBudgetCertificate, TailBudgetPolicy,
        build_regime_transition_card, build_robust_risk_card,
    };
    use fln_bench::{AttemptStatus, HostProfile, LocalBuildIdentity, OracleToolIdentity};
    use fln_conformance::witness::{
        PgClaimPromotionRecord, WitnessPgPromotionFault, verify_pg_claim_promotions,
    };
    use fln_hash::domain::{Domain, hash};

    let suite_lock_text = read_doc("SUITE.lock");
    let current_epoch =
        SuiteLockEpoch::parse_suite_lock(&suite_lock_text).expect("workspace SUITE.lock parses");

    // 1. TARGETED claim with no bundle is honest and passes cleanly.
    let targeted_ok = verify_pg_claim_promotions(
        &[PgClaimPromotionRecord {
            gate: PerfGateId::Pg1,
            claimed_state: ClaimState::Targeted,
            bundle_path: None,
        }],
        &suite_lock_text,
    );
    assert_eq!(targeted_ok, Ok(0));

    // 2. Claiming OBSERVED without any bundle is mechanically refused.
    let missing_err = verify_pg_claim_promotions(
        &[PgClaimPromotionRecord {
            gate: PerfGateId::Pg1,
            claimed_state: ClaimState::Observed,
            bundle_path: None,
        }],
        &suite_lock_text,
    )
    .expect_err("OBSERVED without bundle must fail");
    assert!(matches!(
        missing_err.as_slice(),
        [WitnessPgPromotionFault::MissingBundleForObserved { .. }]
    ));

    // 3. Claiming PROVEN for a benchmark is mechanically refused (Plan §20.4).
    let proven_err = verify_pg_claim_promotions(
        &[PgClaimPromotionRecord {
            gate: PerfGateId::Pg1,
            claimed_state: ClaimState::Proven,
            bundle_path: None,
        }],
        &suite_lock_text,
    )
    .expect_err("PROVEN benchmark claim must fail");
    assert!(matches!(
        proven_err.as_slice(),
        [WitnessPgPromotionFault::ForbiddenProvenState { .. }]
    ));

    // Helper to synthesize a complete cryptographically valid gate bundle for a chosen epoch/gate.
    let scratch = fln_core::scratch::ScratchRoot::suite("witness-pg").expect("create temp dir");
    let make_bundle = |tag: &str, gate: PerfGateId, epoch: &SuiteLockEpoch| -> PathBuf {
        let dir = scratch.join(tag);
        fs::create_dir(&dir).expect("create bundle dir");
        let host = HostProfile::capture_local(LocalBuildIdentity {
            toolchain_manifest: b"witness-pg-test",
            target_triple: std::env::consts::ARCH,
            build_profile: "test",
            enabled_features: &[],
        })
        .expect("capture host");
        let corpus = hash(Domain::OperationalMeta, b"witness-pg-corpus");
        let cand_h = hash(Domain::OperationalMeta, b"fln-bin");
        let ref_h = hash(Domain::OperationalMeta, b"ref-bin");
        let mut tools = vec![
            OracleToolIdentity {
                name: "candidate_fln".to_owned(),
                binary_hash: cand_h,
            },
            OracleToolIdentity {
                name: "reference_leanchecker".to_owned(),
                binary_hash: ref_h,
            },
        ];
        tools.sort();
        let cand_b = build_validated_candidate_from_measurements(
            &format!("{tag}-cand"),
            gate,
            "candidate",
            host.clone(),
            corpus,
            tools.clone(),
            vec![
                AttemptStatus::Valid {
                    measurement: 50_000_000,
                },
                AttemptStatus::Valid {
                    measurement: 51_000_000,
                },
                AttemptStatus::Valid {
                    measurement: 49_000_000,
                },
            ],
        )
        .expect("cand bundle");
        let ref_b = build_validated_candidate_from_measurements(
            &format!("{tag}-ref"),
            gate,
            "reference",
            host,
            corpus,
            tools,
            vec![
                AttemptStatus::Valid {
                    measurement: 60_000_000,
                },
                AttemptStatus::Valid {
                    measurement: 61_000_000,
                },
                AttemptStatus::Valid {
                    measurement: 59_000_000,
                },
            ],
        )
        .expect("ref bundle");
        let flame = capture_flame_artifact(
            gate,
            tag,
            None,
            &[TrialProfileSample {
                role: "candidate",
                ordinal: 0,
                elapsed_us: 50_000,
                peak_rss_kib: 32_000,
                valid: true,
            }],
            None,
            false,
        );
        let tail_cert = TailBudgetCertificate::evaluate(
            &[50.0, 51.0, 49.0],
            Some(&[60.0, 61.0, 59.0]),
            TailBudgetPolicy::default(),
        )
        .expect("tail cert");
        let ctx = GateCardContext {
            gate,
            run_id: tag.to_owned(),
            trials: 3,
            alpha: 0.01,
            fln_median_ms: 50.0,
            ref_median_ms: Some(60.0),
            ratio: Some(50.0 / 60.0),
            e_value: 0.4,
            e_decision: EProcessDecision::Continue,
            tail_cert: tail_cert.clone(),
            bocpd_changepoint_prob: 0.01,
            bocpd_tau: 0.5,
            map_run_length: 3,
            conformal_recalibrated: false,
            conformal_quantile: 1.0,
            regime_epoch: 0,
            verdict: GateVerdict::ObservedPass.as_str().to_owned(),
            evidence_links: vec![format!("flame:{}", flame.svg_digest)],
        };
        let c1 = build_robust_risk_card(&ctx).expect("robust_risk");
        let c2 = build_regime_transition_card(&ctx).expect("regime_transition");
        let mut record = GateBundleRecord {
            schema: GATE_BUNDLE_SCHEMA.to_owned(),
            run_id: tag.to_owned(),
            gate,
            suite_lock_epoch_tag: epoch.tag.clone(),
            suite_lock_reference_commit: epoch.commit.clone(),
            comparator_posture: ComparatorPosture::SameInvocationLiveReference,
            claim_state: "OBSERVED".to_owned(),
            verdict: GateVerdict::ObservedPass,
            host_qualified_strict: false,
            host_root: cand_b.roots().host.to_string(),
            corpus_root: corpus.to_string(),
            candidate_binary_sha256: cand_h.to_string(),
            reference_binary_sha256: Some(ref_h.to_string()),
            candidate_semantic_root: cand_b.roots().semantic.to_string(),
            reference_semantic_root: Some(ref_b.roots().semantic.to_string()),
            candidate_bundle_file: "candidate.bundle.bin".to_owned(),
            reference_bundle_file: Some("reference.bundle.bin".to_owned()),
            attempts_started_candidate: 3,
            attempts_retained_candidate: 3,
            valid_attempts_candidate: 3,
            attempts_started_reference: 3,
            attempts_retained_reference: 3,
            valid_attempts_reference: 3,
            trials: 3,
            stopped_early: false,
            alpha: 0.01,
            fln_median_ms: 50.0,
            fln_mad_ms: 1.0,
            fln_p95_ms: 51.0,
            fln_p99_ms: 51.0,
            ref_median_ms: Some(60.0),
            ref_mad_ms: Some(1.0),
            ref_p95_ms: Some(61.0),
            ref_p99_ms: Some(61.0),
            ratio: Some(50.0 / 60.0),
            e_value: 0.4,
            e_process_decision: "continue".to_owned(),
            ci_ratio_low: Some(0.75),
            ci_ratio_high: Some(0.95),
            cvar_095_ms: tail_cert.cvar_095_ms,
            evt_shape_xi: tail_cert.evt_shape_xi,
            tail_alarm_tripped: false,
            bocpd_changepoint_prob: 0.01,
            conformal_recalibrated: false,
            peak_rss_bytes: 32 * 1024 * 1024,
            profiler_backend: flame.backend,
            flame_file: "flamegraph.svg".to_owned(),
            flame_folded_file: "flamegraph.folded".to_owned(),
            flame_bytes: flame.svg_bytes,
            flame_sha256: flame.svg_digest.to_string(),
            galaxy_brain_cards: vec![c1, c2],
            bundle_digest: String::new(),
        };
        record.bundle_digest = record.compute_bundle_digest();
        let out = GateRunOutput {
            record,
            candidate_bundle: cand_b,
            reference_bundle: Some(ref_b),
            flame,
        };
        write_gate_bundle(&dir, &out).expect("write bundle")
    };

    // 4. Valid current-epoch bundle promotes PG-1 to OBSERVED cleanly!
    let valid_bundle = make_bundle("valid-pg1", PerfGateId::Pg1, &current_epoch);
    let promoted = verify_pg_claim_promotions(
        &[PgClaimPromotionRecord {
            gate: PerfGateId::Pg1,
            claimed_state: ClaimState::Observed,
            bundle_path: Some(valid_bundle.clone()),
        }],
        &suite_lock_text,
    );
    assert_eq!(promoted, Ok(1));

    // 5. Wrong-gate bundle (PG-1 bundle used to claim PG-2) is refused!
    let mismatch_err = verify_pg_claim_promotions(
        &[PgClaimPromotionRecord {
            gate: PerfGateId::Pg2,
            claimed_state: ClaimState::Observed,
            bundle_path: Some(valid_bundle),
        }],
        &suite_lock_text,
    )
    .expect_err("wrong gate bundle must fail");
    assert!(matches!(
        mismatch_err.as_slice(),
        [WitnessPgPromotionFault::GateIdMismatch { .. }]
    ));

    // 6. Stale epoch pin is refused by witness_claim_matrix!
    let stale_epoch = SuiteLockEpoch {
        tag: "v4.34.0-stale".to_owned(),
        commit: "1111111111111111111111111111111111111111".to_owned(),
        ..current_epoch
    };
    let stale_bundle = make_bundle("stale-pg1", PerfGateId::Pg1, &stale_epoch);
    let stale_err = verify_pg_claim_promotions(
        &[PgClaimPromotionRecord {
            gate: PerfGateId::Pg1,
            claimed_state: ClaimState::Observed,
            bundle_path: Some(stale_bundle),
        }],
        &suite_lock_text,
    )
    .expect_err("stale epoch pin must be refused by Witness");
    assert!(
        stale_err
            .iter()
            .any(|f| matches!(f, WitnessPgPromotionFault::InvalidBundle { detail, .. } if detail.contains("FLN-GATE-STALE-EPOCH"))),
        "expected FLN-GATE-STALE-EPOCH refusal, got {stale_err:?}"
    );
}
