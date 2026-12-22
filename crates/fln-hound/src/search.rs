//! §16.1 — Bloodhound three-grade candidate pipeline (`Initial -> Refined ->
//! Verified`), bounded type-directed synthesis, proof repair, counterfactual
//! load-bearing dependency analysis, and multi-objective proof minimization.
//!
//! Epistemic law: ranking is UX, proofs are proofs. Every candidate starts as
//! untrusted (`Initial`/`Refined`) and becomes `Verified` ONLY after an
//! explicit kernel verification callback accepts it with a receipt digest.
//! Failed refinement NEVER withdraws a valid `Initial` result.

use std::collections::{BTreeMap, BTreeSet};

use fln_core::expr::{Expr, ExprNode, FVarId};
use fln_core::name::Name;

use crate::index::{
    BloodhoundIndex, HoundError, HoundInconclusive, HoundLimits, IndexEntry, ParsedTypePattern,
    TypeShapeFingerprint, app_head_const, name_matches_pattern_token, push_channel, tokenize_text,
};
use crate::{
    CandidateCard, CandidateGrade, RepairCandidate, RepairProposal, RetrievalChannel,
    SearchOutcome, SearchQuery, SearchQueryKind, SearchTiming,
};

/// Identity of an optional reranker / semantic model (Plan §16.1: local-first,
/// model/version identity recorded on every refined result; removal leaves a
/// complete deterministic lexical/type/graph baseline).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RerankerIdentity {
    pub model_id: String,
    pub version: String,
}

/// Result of kernel verification for a single candidate or synthesized term.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CandidateVerification {
    Accepted {
        receipt_digest: [u8; 32],
        kernel_cost: u64,
    },
    Rejected {
        reason: String,
    },
    Inconclusive(HoundInconclusive),
}

/// Optional refiner callback output (additive score bonus + optional extra channel).
#[derive(Debug, Clone)]
pub struct RefinementScore {
    pub delta_score: f64,
    pub channel: Option<RetrievalChannel>,
}

/// Extended search report wrapping [`SearchOutcome`] with refinement fallback
/// diagnostics and per-candidate verification receipts.
#[derive(Debug, Clone)]
pub struct DetailedSearchReport {
    pub outcome: SearchOutcome,
    /// `true` iff an optional refiner returned an error and Bloodhound cleanly
    /// preserved the deterministic `Initial` baseline without dropping candidates.
    pub refinement_fell_back_to_initial: bool,
    pub reranker: Option<RerankerIdentity>,
    /// Verified candidate receipt digests keyed by candidate name.
    pub verified_receipts: BTreeMap<Name, [u8; 32]>,
    /// Verified candidate kernel costs keyed by candidate name.
    pub verified_kernel_costs: BTreeMap<Name, u64>,
    /// Whether the query's `expected_logical_root` disagreed with `index.index_logical_root()`.
    pub stale_index_detected: bool,
}

/// Run the full §16.1 three-grade Bloodhound search pipeline:
/// 1. **Initial**: deterministic lexical, type-head, type-shape, local-context,
///    and simp/instance membership retrieval.
/// 2. **Refined**: optional structural/graph/learned refinement; if `refiner`
///    returns `Err`, valid `Initial` candidates are NEVER withdrawn!
/// 3. **Verified**: when `query.verify == true`, invokes `verifier` on every
///    candidate; ONLY `CandidateVerification::Accepted` promotes a candidate to
///    `CandidateGrade::Verified`.
#[allow(clippy::too_many_arguments)]
pub fn search_with_pipeline<R, V>(
    index: &BloodhoundIndex,
    query: &SearchQuery,
    local_context: &[(Name, Expr)],
    expected_logical_root: Option<[u8; 32]>,
    reranker: Option<RerankerIdentity>,
    limits: HoundLimits,
    cancel: &mut dyn FnMut() -> bool,
    mut refiner: Option<R>,
    mut verifier: Option<V>,
) -> Result<DetailedSearchReport, HoundError>
where
    R: FnMut(&CandidateCard) -> Result<RefinementScore, String>,
    V: FnMut(&CandidateCard) -> CandidateVerification,
{
    let stale_index_detected =
        expected_logical_root.is_some_and(|expected| expected != index.index_logical_root());

    let mut steps = 0u64;
    let mut tick = |cancel: &mut dyn FnMut() -> bool| -> Result<(), HoundError> {
        if cancel() {
            return Err(HoundInconclusive::Cancelled.into());
        }
        steps = steps.saturating_add(1);
        if steps > limits.max_steps {
            return Err(HoundInconclusive::StepLimit.into());
        }
        Ok(())
    };

    // Phase 1 — Initial deterministic retrieval.
    let mut initial_cards =
        retrieve_initial(index, query, local_context, limits, &mut tick, cancel)?;

    // Phase 2 — Optional refinement.
    // Law (§16.1): a failed refinement NEVER withdraws a valid Initial result!
    let mut refinement_fell_back_to_initial = false;
    if let Some(ref mut refine_fn) = refiner {
        let mut refined_clone = initial_cards.clone();
        let mut failed = false;
        for card in &mut refined_clone {
            tick(cancel)?;
            match refine_fn(card) {
                Ok(score_adj) => {
                    if score_adj.delta_score.is_finite() {
                        let next = card.score + score_adj.delta_score;
                        if next.is_finite() {
                            card.score = next;
                        }
                    }
                    if let Some(ch) = score_adj.channel {
                        push_channel(&mut card.channels, ch);
                    }
                    card.grade = CandidateGrade::Refined;
                }
                Err(_) => {
                    failed = true;
                    break;
                }
            }
        }
        if failed {
            refinement_fell_back_to_initial = true;
        } else {
            initial_cards = refined_clone;
        }
    }

    // Deterministic sort before verification so verifier sees highest-ranked candidates first.
    sort_candidates_deterministically(&mut initial_cards);

    // Phase 3 — Verification (explicit kernel gate).
    let mut verified_receipts = BTreeMap::new();
    let mut verified_kernel_costs = BTreeMap::new();
    if query.verify
        && let Some(ref mut verify_fn) = verifier
    {
        for card in &mut initial_cards {
            tick(cancel)?;
            match verify_fn(card) {
                CandidateVerification::Accepted {
                    receipt_digest,
                    kernel_cost,
                } => {
                    card.grade = CandidateGrade::Verified;
                    // Verified proofs outrank unverified suggestions cleanly.
                    card.score += 100.0;
                    verified_receipts.insert(card.name.clone(), receipt_digest);
                    verified_kernel_costs.insert(card.name.clone(), kernel_cost);
                }
                CandidateVerification::Rejected { .. } => {
                    // Rejected candidates NEVER become Verified.
                }
                CandidateVerification::Inconclusive(_) => {
                    // FL-INV-07: Inconclusive is neither accepted nor rejected.
                }
            }
        }
    }

    // Filter by requested `min_grade`, sort deterministically, and apply limit.
    // Epistemic law (§16.1): if refinement failed and fell back to `Initial`,
    // never withdraw valid `Initial` candidates when `min_grade == Refined`
    // (while still strictly enforcing `min_grade == Verified`!).
    let effective_min_grade =
        if refinement_fell_back_to_initial && query.min_grade == CandidateGrade::Refined {
            CandidateGrade::Initial
        } else {
            query.min_grade
        };
    let mut filtered: Vec<CandidateCard> = initial_cards
        .into_iter()
        .filter(|c| c.grade >= effective_min_grade)
        .collect();
    sort_candidates_deterministically(&mut filtered);
    let total_matches = filtered.len() as u64;
    let limit = usize::try_from(query.limit).unwrap_or(usize::MAX);
    filtered.truncate(limit);

    Ok(DetailedSearchReport {
        outcome: SearchOutcome {
            candidates: filtered,
            total_matches,
            timing: SearchTiming {
                lexical_ns: 0,
                semantic_ns: 0,
                refinement_ns: 0,
                verification_ns: 0,
            },
        },
        refinement_fell_back_to_initial,
        reranker,
        verified_receipts,
        verified_kernel_costs,
        stale_index_detected,
    })
}

fn retrieve_initial<F>(
    index: &BloodhoundIndex,
    query: &SearchQuery,
    local_context: &[(Name, Expr)],
    limits: HoundLimits,
    tick: &mut F,
    cancel: &mut dyn FnMut() -> bool,
) -> Result<Vec<CandidateCard>, HoundError>
where
    F: FnMut(&mut dyn FnMut() -> bool) -> Result<(), HoundError>,
{
    let mut cards: Vec<CandidateCard> = Vec::new();

    match &query.kind {
        SearchQueryKind::Text(text) => {
            let query_tokens = tokenize_text(text);
            if query_tokens.is_empty() {
                return Ok(Vec::new());
            }
            let mut candidate_names: BTreeSet<Name> = BTreeSet::new();
            for tok in &query_tokens {
                tick(cancel)?;
                if let Some(names) = index.name_inverted.get(tok) {
                    candidate_names.extend(names.iter().cloned());
                }
                if let Some(names) = index.doc_inverted.get(tok) {
                    candidate_names.extend(names.iter().cloned());
                }
            }
            for name in candidate_names {
                tick(cancel)?;
                let Some(entry) = index.entries.get(&name) else {
                    continue;
                };
                let mut channels = Vec::new();
                let mut score = 0.0f64;

                let name_hits = query_tokens.intersection(&entry.name_tokens).count();
                if name_hits > 0 {
                    push_channel(&mut channels, RetrievalChannel::NameLexical);
                    score += (name_hits as f64) * 3.0;
                    if entry
                        .decl
                        .name
                        .to_display_string()
                        .eq_ignore_ascii_case(text.trim())
                    {
                        score += 10.0;
                    }
                }
                let doc_hits = query_tokens.intersection(&entry.doc_tokens).count();
                if doc_hits > 0 {
                    push_channel(&mut channels, RetrievalChannel::DocstringLexical);
                    score += (doc_hits as f64) * 1.5;
                }
                if entry.decl.is_simp {
                    push_channel(&mut channels, RetrievalChannel::SimpMembership);
                    score += 0.25;
                }
                if entry.decl.is_instance {
                    push_channel(&mut channels, RetrievalChannel::InstanceMembership);
                    score += 0.25;
                }
                if entry.decl.prior_use_count > 0 {
                    push_channel(&mut channels, RetrievalChannel::PriorUse);
                    score += ((entry.decl.prior_use_count as f64) + 1.0).ln();
                }

                cards.push(CandidateCard {
                    name: entry.decl.name.clone(),
                    statement: entry.decl.statement.clone(),
                    channels,
                    grade: CandidateGrade::Initial,
                    score,
                    required_imports: entry.decl.required_imports.clone(),
                    required_instances: entry.decl.required_instances.clone(),
                    docstring: entry.decl.docstring.clone(),
                });
            }
        }
        SearchQueryKind::TypeDirected { goal }
        | SearchQueryKind::Exact { target: goal }
        | SearchQueryKind::Apply { goal } => {
            let is_exact = matches!(query.kind, SearchQueryKind::Exact { .. });
            let goal_fp = TypeShapeFingerprint::extract(goal, limits.max_expr_nodes)?;

            // Check local context first (`LocalContext` channel).
            for (hyp_name, hyp_ty) in local_context {
                tick(cancel)?;
                let hyp_fp = TypeShapeFingerprint::extract(hyp_ty, limits.max_expr_nodes)?;
                let matched = if is_exact {
                    hyp_ty == goal
                } else {
                    hyp_ty == goal
                        || (goal_fp.conclusion_head.is_some()
                            && hyp_fp.conclusion_head == goal_fp.conclusion_head)
                };
                if matched {
                    let score = if hyp_ty == goal { 25.0 } else { 12.0 };
                    cards.push(CandidateCard {
                        name: hyp_name.clone(),
                        statement: hyp_ty.clone(),
                        channels: vec![RetrievalChannel::LocalContext],
                        grade: CandidateGrade::Initial,
                        score,
                        required_imports: Vec::new(),
                        required_instances: Vec::new(),
                        docstring: None,
                    });
                }
            }

            // Narrow by conclusion head when known, else scan all indexed entries.
            let candidate_names: Vec<Name> = match &goal_fp.conclusion_head {
                Some(head) => index
                    .head_inverted
                    .get(head)
                    .map(|set| set.iter().cloned().collect())
                    .unwrap_or_default(),
                None => index.entries.keys().cloned().collect(),
            };

            for name in candidate_names {
                tick(cancel)?;
                let Some(entry) = index.entries.get(&name) else {
                    continue;
                };
                let exact_match = &entry.decl.statement == goal;
                if is_exact && !exact_match {
                    continue;
                }
                let mut channels = vec![RetrievalChannel::TypeHead];
                let mut score = if exact_match { 20.0 } else { 8.0 };

                if entry.fingerprint.conclusion_arity == goal_fp.conclusion_arity {
                    push_channel(&mut channels, RetrievalChannel::TypeShapeFingerprint);
                    score += 3.0;
                }
                let shared_consts = entry
                    .fingerprint
                    .all_constants
                    .intersection(&goal_fp.all_constants)
                    .count();
                if shared_consts > 0 {
                    score += (shared_consts as f64) * 1.5;
                }
                if entry.decl.is_simp {
                    push_channel(&mut channels, RetrievalChannel::SimpMembership);
                    score += 0.5;
                }
                if entry.decl.prior_use_count > 0 {
                    push_channel(&mut channels, RetrievalChannel::PriorUse);
                    score += ((entry.decl.prior_use_count as f64) + 1.0).ln();
                }

                cards.push(CandidateCard {
                    name: entry.decl.name.clone(),
                    statement: entry.decl.statement.clone(),
                    channels,
                    grade: CandidateGrade::Initial,
                    score,
                    required_imports: entry.decl.required_imports.clone(),
                    required_instances: entry.decl.required_instances.clone(),
                    docstring: entry.decl.docstring.clone(),
                });
            }
        }
        SearchQueryKind::TypePattern(raw_pattern) => {
            let parsed = ParsedTypePattern::parse(raw_pattern)?;
            let leapfrog_features =
                crate::leapfrog::LoogleLeapfrogIndex::features_for_pattern(&parsed);
            // Use worst-case optimal Leapfrog Triejoin whenever structural features exist
            // and we are not already narrowed to the smaller simp/instance membership set.
            let leapfrog_names: Option<Vec<Name>> = if !parsed.require_simp
                && !parsed.require_instance
                && !leapfrog_features.is_empty()
            {
                let budget = crate::leapfrog::LeapfrogBudget {
                    max_seek_steps: usize::try_from(limits.max_steps).unwrap_or(usize::MAX),
                    max_results: limits.max_declarations.max(4_096),
                };
                match index.leapfrog.query(&leapfrog_features, budget) {
                    Ok((names, _steps)) => Some(names),
                    Err(crate::leapfrog::LeapfrogError::BudgetExhausted { .. }) => {
                        return Err(HoundInconclusive::StepLimit.into());
                    }
                }
            } else {
                None
            };

            let candidate_entries: Box<dyn Iterator<Item = &IndexEntry> + '_> =
                if parsed.require_simp {
                    Box::new(
                        index
                            .simp_set
                            .iter()
                            .filter_map(|name| index.entries.get(name)),
                    )
                } else if parsed.require_instance {
                    Box::new(
                        index
                            .instance_set
                            .iter()
                            .filter_map(|name| index.entries.get(name)),
                    )
                } else if let Some(ref names) = leapfrog_names {
                    Box::new(names.iter().filter_map(|name| index.entries.get(name)))
                } else {
                    Box::new(index.entries.values())
                };
            for entry in candidate_entries {
                tick(cancel)?;
                if parsed.require_simp && !entry.decl.is_simp {
                    continue;
                }
                if parsed.require_instance && !entry.decl.is_instance {
                    continue;
                }
                if let Some(ref want_concl) = parsed.conclusion_head {
                    let head_ok = entry
                        .fingerprint
                        .conclusion_head
                        .as_ref()
                        .is_some_and(|h| name_matches_pattern_token(h, want_concl));
                    if !head_ok {
                        continue;
                    }
                }
                let all_hyps_ok = parsed.required_hyp_heads.iter().all(|want_hyp| {
                    entry
                        .fingerprint
                        .hypothesis_heads
                        .iter()
                        .any(|h| name_matches_pattern_token(h, want_hyp))
                });
                if !all_hyps_ok {
                    continue;
                }
                let all_consts_ok = parsed.required_constants.iter().all(|want_c| {
                    entry
                        .fingerprint
                        .all_constants
                        .iter()
                        .any(|c| name_matches_pattern_token(c, want_c))
                });
                if !all_consts_ok {
                    continue;
                }

                let mut channels = vec![RetrievalChannel::TypeShapeFingerprint];
                let mut score = 10.0
                    + (parsed.required_hyp_heads.len() as f64) * 2.0
                    + if parsed.conclusion_head.is_some() {
                        4.0
                    } else if parsed.required_constants.iter().any(|want_c| {
                        entry
                            .fingerprint
                            .conclusion_head
                            .as_ref()
                            .is_some_and(|h| name_matches_pattern_token(h, want_c))
                    }) {
                        3.0
                    } else {
                        0.0
                    };
                if entry.decl.is_simp {
                    push_channel(&mut channels, RetrievalChannel::SimpMembership);
                    score += 0.5;
                }
                if entry.decl.is_instance {
                    push_channel(&mut channels, RetrievalChannel::InstanceMembership);
                    score += 0.5;
                }
                if entry.decl.prior_use_count > 0 {
                    push_channel(&mut channels, RetrievalChannel::PriorUse);
                    score += ((entry.decl.prior_use_count as f64) + 1.0).ln();
                }

                cards.push(CandidateCard {
                    name: entry.decl.name.clone(),
                    statement: entry.decl.statement.clone(),
                    channels,
                    grade: CandidateGrade::Initial,
                    score,
                    required_imports: entry.decl.required_imports.clone(),
                    required_instances: entry.decl.required_instances.clone(),
                    docstring: entry.decl.docstring.clone(),
                });
            }
        }
    }

    Ok(cards)
}

fn sort_candidates_deterministically(cards: &mut [CandidateCard]) {
    cards.sort_by(|a, b| {
        b.grade
            .cmp(&a.grade)
            .then_with(|| b.score.total_cmp(&a.score))
            .then_with(|| a.name.cmp(&b.name))
    });
}

// ---------------------------------------------------------------------------
// Bounded type-directed synthesis (§16.1)
// ---------------------------------------------------------------------------

/// A synthesized proof term accompanied by its provenance [`CandidateCard`]
/// and optional kernel verification receipt.
#[derive(Debug, Clone)]
pub struct SynthesizedCandidate {
    pub term: Expr,
    pub card: CandidateCard,
    pub receipt_digest: Option<[u8; 32]>,
    pub depth: usize,
}

/// Bounded type-directed synthesis (`exact?`/`apply?` synthesis lane, §16.1).
///
/// Builds candidate proof terms up to `limits.max_synthesis_depth` from local
/// hypotheses and indexed declarations whose peeled `ForallE` domains match
/// available local hypotheses or 0-arg lemmas, then optionally passes each
/// candidate through the kernel verifier callback.
pub fn synthesize_candidates<V>(
    index: &BloodhoundIndex,
    target: &Expr,
    local_context: &[(Name, Expr)],
    limits: HoundLimits,
    cancel: &mut dyn FnMut() -> bool,
    mut verifier: Option<V>,
) -> Result<Vec<SynthesizedCandidate>, HoundError>
where
    V: FnMut(&Expr, &Expr) -> CandidateVerification,
{
    let mut steps = 0u64;
    let mut results: Vec<SynthesizedCandidate> = Vec::new();
    let mut seen_terms: Vec<Expr> = Vec::new();

    // Helper: record candidate without duplicates up to `max_synthesis_candidates`.
    let mut push_candidate = |results: &mut Vec<SynthesizedCandidate>,
                              term: Expr,
                              name: Name,
                              channels: Vec<RetrievalChannel>,
                              base_score: f64,
                              required_imports: Vec<Name>,
                              required_instances: Vec<Name>,
                              depth: usize,
                              verifier: &mut Option<V>| {
        if results.len() >= limits.max_synthesis_candidates || seen_terms.contains(&term) {
            return;
        }
        seen_terms.push(term.clone());
        let mut grade = CandidateGrade::Initial;
        let mut score = base_score;
        let mut receipt_digest = None;
        if let Some(v) = verifier.as_mut()
            && let CandidateVerification::Accepted {
                receipt_digest: rd, ..
            } = v(&term, target)
        {
            grade = CandidateGrade::Verified;
            score += 100.0;
            receipt_digest = Some(rd);
        }
        results.push(SynthesizedCandidate {
            term,
            card: CandidateCard {
                name,
                statement: target.clone(),
                channels,
                grade,
                score,
                required_imports,
                required_instances,
                docstring: None,
            },
            receipt_digest,
            depth,
        });
    };

    // Depth 0a: direct local hypotheses matching `target`.
    for (h_name, h_ty) in local_context {
        if cancel() {
            return Err(HoundInconclusive::Cancelled.into());
        }
        steps = steps.saturating_add(1);
        if steps > limits.max_steps {
            return Err(HoundInconclusive::StepLimit.into());
        }
        if h_ty == target {
            push_candidate(
                &mut results,
                Expr::fvar(FVarId(h_name.clone())),
                h_name.clone(),
                vec![RetrievalChannel::LocalContext],
                30.0,
                Vec::new(),
                Vec::new(),
                0,
                &mut verifier,
            );
        }
    }

    // Build lookup of available proof terms by their exact statement type
    // (including both local hypotheses and ALL indexed declarations — 0-arg AND
    // higher-order arrow lemmas — preserving both imports AND required instances).
    let mut atoms_by_type: Vec<(Expr, Expr, Vec<Name>, Vec<Name>)> = Vec::new();
    for (h_name, h_ty) in local_context {
        atoms_by_type.push((
            h_ty.clone(),
            Expr::fvar(FVarId(h_name.clone())),
            Vec::new(),
            Vec::new(),
        ));
    }
    for entry in index.entries.values() {
        if cancel() {
            return Err(HoundInconclusive::Cancelled.into());
        }
        steps = steps.saturating_add(1);
        if steps > limits.max_steps {
            return Err(HoundInconclusive::StepLimit.into());
        }
        if &entry.decl.statement == target {
            push_candidate(
                &mut results,
                Expr::const_(entry.decl.name.clone(), Vec::new()),
                entry.decl.name.clone(),
                vec![RetrievalChannel::TypeHead],
                25.0,
                entry.decl.required_imports.clone(),
                entry.decl.required_instances.clone(),
                0,
                &mut verifier,
            );
        }
        atoms_by_type.push((
            entry.decl.statement.clone(),
            Expr::const_(entry.decl.name.clone(), Vec::new()),
            entry.decl.required_imports.clone(),
            entry.decl.required_instances.clone(),
        ));
    }

    // Depth 1..=max_synthesis_depth: match non-dependent implication chains
    // `A_1 -> ... -> A_k -> target` against available atomic proofs!
    if limits.max_synthesis_depth >= 1 {
        let target_head = app_head_const(target, limits.max_expr_nodes)?.map(|(h, _)| h);
        let candidate_entries: Vec<&Name> = match &target_head {
            Some(head) => index
                .head_inverted
                .get(head)
                .map(|s| s.iter().collect())
                .unwrap_or_default(),
            None => index.entries.keys().collect(),
        };

        for decl_name in candidate_entries {
            if cancel() {
                return Err(HoundInconclusive::Cancelled.into());
            }
            steps = steps.saturating_add(1);
            if steps > limits.max_steps {
                return Err(HoundInconclusive::StepLimit.into());
            }
            if results.len() >= limits.max_synthesis_candidates {
                break;
            }
            let Some(entry) = index.entries.get(decl_name) else {
                continue;
            };
            let Some(domains) = peel_non_dep_foralls_to_target(
                &entry.decl.statement,
                target,
                limits.max_synthesis_depth,
                limits.max_expr_nodes,
            )?
            else {
                continue;
            };

            let mut chosen_args = Vec::with_capacity(domains.len());
            let mut extra_imports = entry.decl.required_imports.clone();
            let mut extra_instances = entry.decl.required_instances.clone();
            let mut all_matched = true;
            for dom in &domains {
                if cancel() {
                    return Err(HoundInconclusive::Cancelled.into());
                }
                steps = steps.saturating_add(1);
                if steps > limits.max_steps {
                    return Err(HoundInconclusive::StepLimit.into());
                }
                if let Some((_, arg_term, arg_imports, arg_instances)) =
                    atoms_by_type.iter().find(|(ty, _, _, _)| ty == dom)
                {
                    chosen_args.push(arg_term.clone());
                    for imp in arg_imports {
                        if !extra_imports.contains(imp) {
                            extra_imports.push(imp.clone());
                        }
                    }
                    for inst in arg_instances {
                        if !extra_instances.contains(inst) {
                            extra_instances.push(inst.clone());
                        }
                    }
                } else {
                    all_matched = false;
                    break;
                }
            }
            if all_matched {
                let mut app = Expr::const_(entry.decl.name.clone(), Vec::new());
                for arg in chosen_args {
                    app = Expr::app(app, arg);
                }
                push_candidate(
                    &mut results,
                    app,
                    entry.decl.name.clone(),
                    vec![
                        RetrievalChannel::TypeHead,
                        RetrievalChannel::TypeShapeFingerprint,
                    ],
                    20.0 - (domains.len() as f64),
                    extra_imports,
                    extra_instances,
                    domains.len(),
                    &mut verifier,
                );
            }
        }
    }

    results.sort_by(|a, b| {
        b.card
            .grade
            .cmp(&a.card.grade)
            .then_with(|| b.card.score.total_cmp(&a.card.score))
            .then_with(|| a.card.name.cmp(&b.card.name))
    });
    Ok(results)
}

fn peel_non_dep_foralls_to_target(
    mut expr: &Expr,
    target: &Expr,
    max_depth: usize,
    max_expr_nodes: usize,
) -> Result<Option<Vec<Expr>>, HoundError> {
    let mut domains = Vec::new();
    let mut steps = 0usize;
    while domains.len() < max_depth {
        loop {
            steps = steps.saturating_add(1);
            if steps > max_expr_nodes {
                return Err(HoundInconclusive::ExprNodeLimit.into());
            }
            if let ExprNode::MData { expr: inner, .. } = expr.node() {
                expr = inner;
            } else {
                break;
            }
        }
        let ExprNode::ForallE {
            binder_type, body, ..
        } = expr.node()
        else {
            break;
        };
        // Only peel closed non-dependent arrows so de Bruijn indices never shift.
        if binder_type.has_loose_bvars() || body.has_loose_bvars() {
            break;
        }
        domains.push(binder_type.clone());
        expr = body;
        // Strip outer MData before comparing with `target`.
        let mut unmdata = expr;
        while let ExprNode::MData { expr: inner, .. } = unmdata.node() {
            steps = steps.saturating_add(1);
            if steps > max_expr_nodes {
                return Err(HoundInconclusive::ExprNodeLimit.into());
            }
            unmdata = inner;
        }
        if unmdata == target {
            return Ok(Some(domains));
        }
    }
    Ok(None)
}

// ---------------------------------------------------------------------------
// Proof repair pipeline (§16.1 / §13.6)
// ---------------------------------------------------------------------------

/// Propose and kernel-validate minimal replacement candidates when an edit or
/// epoch migration breaks a previously-accepted declaration proof (§16.1).
pub fn propose_proof_repairs<V>(
    index: &BloodhoundIndex,
    broken_declaration: Name,
    goal: &Expr,
    local_context: &[(Name, Expr)],
    limits: HoundLimits,
    cancel: &mut dyn FnMut() -> bool,
    mut verifier: V,
) -> Result<RepairProposal, HoundError>
where
    V: FnMut(&Expr, &Expr) -> CandidateVerification,
{
    let synthesized = synthesize_candidates(
        index,
        goal,
        local_context,
        limits,
        cancel,
        Some(|term: &Expr, target: &Expr| verifier(term, target)),
    )?;

    let mut ranked: Vec<(bool, f64, Name, Expr)> = synthesized
        .into_iter()
        .map(|cand| {
            let verified = cand.card.grade == CandidateGrade::Verified;
            let raw_conf = if verified {
                (0.95 - (cand.depth as f64) * 0.05).clamp(0.5, 0.99)
            } else {
                (0.45 - (cand.depth as f64) * 0.05).clamp(0.05, 0.49)
            };
            (verified, raw_conf, cand.card.name, cand.term)
        })
        .collect();

    // Verified repairs always sort above unverified ones, with deterministic name tie-break.
    ranked.sort_by(|a, b| {
        b.0.cmp(&a.0)
            .then_with(|| b.1.total_cmp(&a.1))
            .then_with(|| a.2.cmp(&b.2))
    });

    let replacements = ranked
        .into_iter()
        .map(|(verified, confidence, _, replacement)| RepairCandidate {
            replacement,
            confidence,
            verified,
        })
        .collect();

    Ok(RepairProposal {
        declaration: broken_declaration,
        replacements,
    })
}

// ---------------------------------------------------------------------------
// Counterfactual dependency analysis (§16.1)
// ---------------------------------------------------------------------------

/// Result of counterfactual replay ("does this proof still check without X?").
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CounterfactualReport {
    pub declaration: Name,
    /// Dependencies whose removal caused the proof check to fail (genuinely needed).
    pub load_bearing: BTreeSet<Name>,
    /// Dependencies whose removal left the proof still kernel-accepted (prunable!).
    pub redundant: BTreeSet<Name>,
    /// Dependencies whose counterfactual probe returned `Inconclusive` (FL-INV-07).
    pub inconclusive: BTreeSet<Name>,
}

/// Replay a verified proof on isolated branch predicates with each dependency
/// dropped in turn to separate load-bearing premises/imports/simp rules from
/// redundant ones (§16.1).
pub fn run_counterfactual_analysis<F>(
    declaration: Name,
    dependencies: &[Name],
    limits: HoundLimits,
    cancel: &mut dyn FnMut() -> bool,
    mut check_without_dep: F,
) -> Result<CounterfactualReport, HoundError>
where
    F: FnMut(&Name) -> CandidateVerification,
{
    let mut load_bearing = BTreeSet::new();
    let mut redundant = BTreeSet::new();
    let mut inconclusive = BTreeSet::new();
    let mut steps = 0u64;

    // Canonical deduplicated order ensures deterministic replay (FL-INV-01).
    let unique_deps: BTreeSet<Name> = dependencies.iter().cloned().collect();
    for dep in unique_deps {
        if cancel() {
            return Err(HoundInconclusive::Cancelled.into());
        }
        steps = steps.saturating_add(1);
        if steps > limits.max_steps {
            return Err(HoundInconclusive::StepLimit.into());
        }
        match check_without_dep(&dep) {
            CandidateVerification::Accepted { .. } => {
                redundant.insert(dep);
            }
            CandidateVerification::Rejected { .. } => {
                load_bearing.insert(dep);
            }
            CandidateVerification::Inconclusive(_) => {
                inconclusive.insert(dep);
            }
        }
    }

    Ok(CounterfactualReport {
        declaration,
        load_bearing,
        redundant,
        inconclusive,
    })
}

// ---------------------------------------------------------------------------
// Multi-objective proof minimization (§16.1)
// ---------------------------------------------------------------------------

/// The five declared minimization objectives from Plan §16.1 ("because
/// 'shortest' is not a universal good"). Lower is better on every axis.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ProofObjectiveMetrics {
    pub dependency_count: u64,
    pub term_size: u64,
    pub kernel_cost: u64,
    pub fragility: u64,
    pub private_api_uses: u64,
}

impl ProofObjectiveMetrics {
    /// Returns `true` iff `self` Pareto-dominates `other` (<= on all 5 axes
    /// and strictly < on at least one axis).
    pub fn dominates(&self, other: &Self) -> bool {
        let le_all = self.dependency_count <= other.dependency_count
            && self.term_size <= other.term_size
            && self.kernel_cost <= other.kernel_cost
            && self.fragility <= other.fragility
            && self.private_api_uses <= other.private_api_uses;
        let lt_any = self.dependency_count < other.dependency_count
            || self.term_size < other.term_size
            || self.kernel_cost < other.kernel_cost
            || self.fragility < other.fragility
            || self.private_api_uses < other.private_api_uses;
        le_all && lt_any
    }

    pub fn weighted_cost(&self, w: ObjectiveWeights) -> u128 {
        (u128::from(self.dependency_count) * u128::from(w.dependency_weight))
            .saturating_add(u128::from(self.term_size) * u128::from(w.term_size_weight))
            .saturating_add(u128::from(self.kernel_cost) * u128::from(w.kernel_cost_weight))
            .saturating_add(u128::from(self.fragility) * u128::from(w.fragility_weight))
            .saturating_add(u128::from(self.private_api_uses) * u128::from(w.private_api_weight))
    }
}

/// Caller-declared objective weights for choosing a single preferred candidate
/// from the Pareto frontier.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ObjectiveWeights {
    pub dependency_weight: u64,
    pub term_size_weight: u64,
    pub kernel_cost_weight: u64,
    pub fragility_weight: u64,
    pub private_api_weight: u64,
}

impl Default for ObjectiveWeights {
    fn default() -> Self {
        Self {
            dependency_weight: 10,
            term_size_weight: 2,
            kernel_cost_weight: 1,
            fragility_weight: 25,
            private_api_weight: 50,
        }
    }
}

/// One verified candidate submitted for multi-objective minimization.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedProofCandidate {
    pub id: Name,
    pub grade: CandidateGrade,
    pub receipt_digest: [u8; 32],
    pub metrics: ProofObjectiveMetrics,
}

/// Multi-objective minimization report exposing the full Pareto trade-off
/// frontier alongside the deterministic weighted recommendation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MinimizationReport {
    pub pareto_frontier: Vec<VerifiedProofCandidate>,
    pub recommended: Option<VerifiedProofCandidate>,
}

/// Optimize among verified proofs along the 5-dimensional §16.1 objective
/// vector, refusing any unverified input so unproved terms can never enter
/// minimization.
pub fn minimize_verified_proofs(
    candidates: &[VerifiedProofCandidate],
    weights: ObjectiveWeights,
) -> Result<MinimizationReport, HoundError> {
    for c in candidates {
        if c.grade != CandidateGrade::Verified {
            return Err(HoundError::UnverifiedMinimizationInput(c.id.clone()));
        }
    }

    let mut frontier: Vec<VerifiedProofCandidate> = Vec::new();
    for (i, cand) in candidates.iter().enumerate() {
        let dominated = candidates
            .iter()
            .enumerate()
            .any(|(j, other)| i != j && other.metrics.dominates(&cand.metrics));
        if !dominated {
            frontier.push(cand.clone());
        }
    }

    frontier.sort_by(|a, b| {
        a.metrics
            .weighted_cost(weights)
            .cmp(&b.metrics.weighted_cost(weights))
            .then_with(|| a.id.cmp(&b.id))
    });

    let recommended = frontier.first().cloned();
    Ok(MinimizationReport {
        pareto_frontier: frontier,
        recommended,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::index::IndexedDeclaration;
    use fln_core::expr::BinderInfo;

    fn dotted(s: &str) -> Name {
        Name::from_components(s.split('.'))
    }

    fn mk_decl(
        name: &str,
        statement: Expr,
        is_simp: bool,
        is_instance: bool,
    ) -> IndexedDeclaration {
        IndexedDeclaration {
            name: dotted(name),
            statement,
            docstring: None,
            required_imports: Vec::new(),
            required_instances: Vec::new(),
            is_simp,
            is_instance,
            prior_use_count: 0,
            fragility_score: 0,
            uses_private_api: false,
            logical_root: [0x22; 32],
        }
    }

    type NoRefiner = fn(&CandidateCard) -> Result<RefinementScore, String>;
    type NoVerifier = fn(&CandidateCard) -> CandidateVerification;
    type NoSynthVerifier = fn(&Expr, &Expr) -> CandidateVerification;

    #[test]
    fn unicode_identifiers_are_indexed_and_searchable() {
        let mut idx = BloodhoundIndex::new();
        let limits = HoundLimits::default();
        idx.upsert(
            mk_decl(
                "Analysis.π_in_ℝ",
                Expr::const_(dotted("Real.π"), Vec::new()),
                false,
                false,
            ),
            limits,
        )
        .expect("upsert");

        let query = SearchQuery {
            kind: SearchQueryKind::Text("π ℝ".to_owned()),
            limit: 10,
            min_grade: CandidateGrade::Initial,
            verify: false,
        };
        let report = search_with_pipeline::<NoRefiner, NoVerifier>(
            &idx,
            &query,
            &[],
            None,
            None,
            limits,
            &mut || false,
            None,
            None,
        )
        .expect("search");
        assert_eq!(report.outcome.candidates.len(), 1);
        assert_eq!(report.outcome.candidates[0].name, dotted("Analysis.π_in_ℝ"));
        assert!(name_matches_pattern_token(
            &dotted("Init.Nat.add_comm"),
            "Nat.add_comm"
        ));
        assert!(!name_matches_pattern_token(
            &dotted("Init.MyNat.add_comm"),
            "Nat.add_comm"
        ));
    }

    #[test]
    fn simp_type_pattern_uses_simp_set_and_stays_under_tight_step_budget() {
        let mut idx = BloodhoundIndex::new();
        let build_limits = HoundLimits::default();
        let eq = Expr::const_(dotted("Eq"), Vec::new());
        for i in 0..50 {
            idx.upsert(
                mk_decl(&format!("Noise.lemma_{i}"), eq.clone(), false, false),
                build_limits,
            )
            .expect("upsert noise");
        }
        idx.upsert(mk_decl("Target.simp_eq", eq, true, false), build_limits)
            .expect("upsert simp");

        // Tight step budget of 5 would fail if scanning all 51 entries, but passes
        // when narrowed to `simp_set` (only 1 simp declaration!).
        let tight = HoundLimits {
            max_steps: 5,
            ..HoundLimits::default()
        };
        let query = SearchQuery {
            kind: SearchQueryKind::TypePattern("simp:Eq".to_owned()),
            limit: 10,
            min_grade: CandidateGrade::Initial,
            verify: false,
        };
        let report = search_with_pipeline::<NoRefiner, NoVerifier>(
            &idx,
            &query,
            &[],
            None,
            None,
            tight,
            &mut || false,
            None,
            None,
        )
        .expect("simp query should only scan simp_set");
        assert_eq!(report.outcome.candidates.len(), 1);
        assert_eq!(report.outcome.candidates[0].name, dotted("Target.simp_eq"));
    }

    #[test]
    fn synthesize_candidates_enforces_step_limit_in_outer_depth1_loop() {
        let mut idx = BloodhoundIndex::new();
        let build_limits = HoundLimits::default();
        let p = Expr::const_(dotted("P"), Vec::new());
        let q = Expr::const_(dotted("Q"), Vec::new());
        let non_matching = Expr::forall_e(dotted("x"), p.clone(), q.clone(), BinderInfo::Default);
        for i in 0..10 {
            idx.upsert(
                mk_decl(&format!("Cand.c_{i}"), non_matching.clone(), false, false),
                build_limits,
            )
            .expect("upsert");
        }

        // 10 steps consumed in depth-0b atoms loop; step budget 12 must stop
        // cleanly inside the depth-1 candidate loop!
        let tight = HoundLimits {
            max_steps: 12,
            ..HoundLimits::default()
        };
        let err =
            synthesize_candidates::<NoSynthVerifier>(&idx, &q, &[], tight, &mut || false, None)
                .expect_err("depth-1 loop must honor max_steps");
        assert_eq!(err, HoundError::Inconclusive(HoundInconclusive::StepLimit));
    }

    #[test]
    fn refinement_overflow_delta_keeps_score_finite() {
        let mut idx = BloodhoundIndex::new();
        let limits = HoundLimits::default();
        idx.upsert(
            mk_decl(
                "Nat.add_comm",
                Expr::const_(dotted("Eq"), Vec::new()),
                false,
                false,
            ),
            limits,
        )
        .expect("upsert");

        let query = SearchQuery {
            kind: SearchQueryKind::Text("add_comm".to_owned()),
            limit: 10,
            min_grade: CandidateGrade::Initial,
            verify: false,
        };
        let refiner = |_card: &CandidateCard| {
            Ok(RefinementScore {
                delta_score: f64::MAX,
                channel: None,
            })
        };
        let report = search_with_pipeline::<_, NoVerifier>(
            &idx,
            &query,
            &[],
            None,
            None,
            limits,
            &mut || false,
            Some(refiner),
            None,
        )
        .expect("search");
        assert_eq!(report.outcome.candidates.len(), 1);
        assert!(report.outcome.candidates[0].score.is_finite());
    }

    #[test]
    fn multi_clause_type_pattern_uses_leapfrog_triejoin_under_tight_step_budget() {
        let mut idx = BloodhoundIndex::new();
        let build_limits = HoundLimits::default();
        let nat = Expr::const_(dotted("Nat"), Vec::new());
        let list_nat = Expr::app(Expr::const_(dotted("List"), Vec::new()), nat.clone());
        let eq_nat = Expr::app(
            Expr::app(Expr::const_(dotted("Eq"), Vec::new()), nat.clone()),
            nat.clone(),
        );
        // 200 noise declarations (half mentioning List, half ending in Eq, none with both).
        for i in 0..100 {
            let ty_list = Expr::forall_e(
                dotted("xs"),
                list_nat.clone(),
                nat.clone(),
                BinderInfo::Default,
            );
            idx.upsert(
                mk_decl(&format!("Noise.list_{i}"), ty_list, false, false),
                build_limits,
            )
            .expect("upsert noise list");
            let ty_eq = Expr::forall_e(
                dotted("n"),
                nat.clone(),
                eq_nat.clone(),
                BinderInfo::Default,
            );
            idx.upsert(
                mk_decl(&format!("Noise.eq_{i}"), ty_eq, false, false),
                build_limits,
            )
            .expect("upsert noise eq");
        }
        // 1 target declaration: `List Nat -> Eq Nat Nat`.
        let target_ty = Expr::forall_e(
            dotted("xs"),
            list_nat.clone(),
            eq_nat.clone(),
            BinderInfo::Default,
        );
        idx.upsert(
            mk_decl("List.reverse_involutive", target_ty.clone(), false, false),
            build_limits,
        )
        .expect("upsert target");
        // Overwrite + remove another matching decl to prove live tombstone consistency.
        idx.upsert(
            mk_decl("List.deleted_lemma", target_ty, false, false),
            build_limits,
        )
        .expect("upsert deleted");
        assert!(idx.remove(&dotted("List.deleted_lemma")));

        // Tight step budget of 40 would fail on a 201-entry linear scan, but passes
        // effortlessly via worst-case optimal Leapfrog Triejoin (only 1 hit verified!).
        let tight = HoundLimits {
            max_steps: 40,
            ..HoundLimits::default()
        };
        let query = SearchQuery {
            kind: SearchQueryKind::TypePattern("List -> Eq".to_owned()),
            limit: 10,
            min_grade: CandidateGrade::Initial,
            verify: false,
        };
        let report = search_with_pipeline::<NoRefiner, NoVerifier>(
            &idx,
            &query,
            &[],
            None,
            None,
            tight,
            &mut || false,
            None,
            None,
        )
        .expect("leapfrog narrowing must stay under tight step budget");
        assert_eq!(report.outcome.candidates.len(), 1);
        assert_eq!(
            report.outcome.candidates[0].name,
            dotted("List.reverse_involutive")
        );
    }
}
