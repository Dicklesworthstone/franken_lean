//! Worst-case optimal Leapfrog Triejoin (Veldhuizen 2014; Alien-Graveyard §7.18)
//! and deterministic Reciprocal Rank Fusion (RRF) for Bloodhound Loogle-style
//! structural type-shape queries (plan §16.1; bead `fln-rc1218-bridge-program-gtxv.45`).
//!
//! Pure `#![forbid(unsafe_code)]` Rust with zero external dependencies.

use std::collections::{BTreeMap, BTreeSet};

use fln_core::expr::{Expr, ExprNode};
use fln_core::name::Name;

/// Explicit FL-INV-07 query execution budgets for Leapfrog multi-way joins.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LeapfrogBudget {
    pub max_seek_steps: usize,
    pub max_results: usize,
}

impl Default for LeapfrogBudget {
    fn default() -> Self {
        Self {
            max_seek_steps: 1_000_000,
            max_results: 4_096,
        }
    }
}

/// Typed outcome when a Leapfrog join exhausts its step budget (FL-INV-07).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LeapfrogError {
    BudgetExhausted {
        resource: &'static str,
        limit: usize,
        observed: usize,
    },
}

/// One sorted, deduplicated posting list iterator supporting galloping `seek`.
struct PostingIter<'a> {
    docs: &'a [u32],
    pos: usize,
}

impl<'a> PostingIter<'a> {
    fn new(docs: &'a [u32]) -> Self {
        Self { docs, pos: 0 }
    }

    #[inline]
    fn at_end(&self) -> bool {
        self.pos >= self.docs.len()
    }

    #[inline]
    fn key(&self) -> u32 {
        self.docs[self.pos]
    }

    /// Galloping (exponential + binary) seek to the first element `>= target`.
    /// Returns the number of probe comparisons charged against `LeapfrogBudget`.
    fn seek(&mut self, target: u32) -> usize {
        if self.pos >= self.docs.len() || self.docs[self.pos] >= target {
            return 1;
        }
        let mut steps = 1usize;
        let mut lo = self.pos;
        let mut bound = 1usize;
        while lo + bound < self.docs.len() && self.docs[lo + bound] < target {
            steps += 1;
            lo += bound;
            bound <<= 1;
        }
        let mut hi = (lo + bound + 1).min(self.docs.len());
        while lo < hi {
            steps += 1;
            let mid = lo + ((hi - lo) >> 1);
            if self.docs[mid] < target {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        self.pos = lo;
        steps
    }
}

/// Worst-case optimal multi-way Leapfrog intersection over `k` sorted,
/// deduplicated `u32` posting lists.
///
/// Runs in `O(k * min_i |L_i| * log(max_i |L_i|))` time without materializing
/// intermediate pairwise intersections.
pub fn leapfrog_intersect(
    lists: &[&[u32]],
    budget: LeapfrogBudget,
) -> Result<(Vec<u32>, usize), LeapfrogError> {
    if lists.is_empty() || lists.iter().any(|l| l.is_empty()) {
        return Ok((Vec::new(), 0));
    }
    if lists.len() == 1 {
        let cap = lists[0].len().min(budget.max_results);
        return Ok((lists[0][..cap].to_vec(), cap));
    }

    let mut iters: Vec<PostingIter<'_>> = lists.iter().map(|l| PostingIter::new(l)).collect();
    // Sort iterators by initial key so iters[0].key() is minimum and iters[k-1].key() is max.
    iters.sort_by_key(|it| it.key());

    let k = iters.len();
    let mut p = 0usize;
    let mut max_key = iters[k - 1].key();
    let mut steps = k;
    let mut out = Vec::new();

    loop {
        if steps > budget.max_seek_steps {
            return Err(LeapfrogError::BudgetExhausted {
                resource: "max_seek_steps",
                limit: budget.max_seek_steps,
                observed: steps,
            });
        }
        let cur_key = iters[p].key();
        if cur_key == max_key {
            out.push(cur_key);
            if out.len() >= budget.max_results {
                break;
            }
            iters[p].pos += 1;
            if iters[p].at_end() {
                break;
            }
            max_key = iters[p].key();
            p = (p + 1) % k;
            steps += 1;
        } else {
            steps += iters[p].seek(max_key);
            if iters[p].at_end() {
                break;
            }
            max_key = iters[p].key();
            p = (p + 1) % k;
        }
    }

    Ok((out, steps))
}

/// One sorted, deduplicated 64-doc Roaring-style block posting iterator
/// (`(block_id, bitmask)` where `doc_id = (block_id << 6) | bit`).
struct BlockPostingIter<'a> {
    blocks: &'a [(u32, u64)],
    pos: usize,
}

impl<'a> BlockPostingIter<'a> {
    fn new(blocks: &'a [(u32, u64)]) -> Self {
        Self { blocks, pos: 0 }
    }

    #[inline]
    fn at_end(&self) -> bool {
        self.pos >= self.blocks.len()
    }

    #[inline]
    fn key(&self) -> u32 {
        self.blocks[self.pos].0
    }

    #[inline]
    fn mask(&self) -> u64 {
        self.blocks[self.pos].1
    }

    /// Galloping seek to the first block with `block_id >= target`.
    fn seek(&mut self, target: u32) -> usize {
        if self.pos >= self.blocks.len() || self.blocks[self.pos].0 >= target {
            return 1;
        }
        let mut steps = 1usize;
        let mut lo = self.pos;
        let mut bound = 1usize;
        while lo + bound < self.blocks.len() && self.blocks[lo + bound].0 < target {
            steps += 1;
            lo += bound;
            bound <<= 1;
        }
        let mut hi = (lo + bound + 1).min(self.blocks.len());
        while lo < hi {
            steps += 1;
            let mid = lo + ((hi - lo) >> 1);
            if self.blocks[mid].0 < target {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        self.pos = lo;
        steps
    }
}

/// Worst-case optimal multi-way Leapfrog Triejoin at 64-doc bitset-block
/// granularity: eliminates dense/interleaved mismatches 64 docs per CPU word
/// via `u64` bitwise AND while preserving exact deterministic doc-id order.
pub fn leapfrog_intersect_blocks(
    lists: &[&[(u32, u64)]],
    budget: LeapfrogBudget,
) -> Result<(Vec<u32>, usize), LeapfrogError> {
    if lists.is_empty() || lists.iter().any(|l| l.is_empty()) {
        return Ok((Vec::new(), 0));
    }
    let mut out = Vec::new();
    if lists.len() == 1 {
        let mut steps = 0usize;
        for &(block_id, mut mask) in lists[0] {
            steps += 1;
            if steps > budget.max_seek_steps {
                return Err(LeapfrogError::BudgetExhausted {
                    resource: "max_seek_steps",
                    limit: budget.max_seek_steps,
                    observed: steps,
                });
            }
            while mask != 0 && out.len() < budget.max_results {
                let bit = mask.trailing_zeros();
                out.push((block_id << 6) | bit);
                mask &= mask - 1;
            }
            if out.len() >= budget.max_results {
                break;
            }
        }
        return Ok((out, steps));
    }

    let mut iters: Vec<BlockPostingIter<'_>> =
        lists.iter().map(|l| BlockPostingIter::new(l)).collect();
    iters.sort_by_key(|it| it.key());

    let k = iters.len();
    let mut p = 0usize;
    let mut max_key = iters[k - 1].key();
    let mut steps = k;

    loop {
        if steps > budget.max_seek_steps {
            return Err(LeapfrogError::BudgetExhausted {
                resource: "max_seek_steps",
                limit: budget.max_seek_steps,
                observed: steps,
            });
        }
        let cur_key = iters[p].key();
        if cur_key == max_key {
            let mut combined = u64::MAX;
            for it in &iters {
                combined &= it.mask();
                if combined == 0 {
                    break;
                }
            }
            while combined != 0 && out.len() < budget.max_results {
                let bit = combined.trailing_zeros();
                out.push((cur_key << 6) | bit);
                combined &= combined - 1;
            }
            if out.len() >= budget.max_results {
                break;
            }
            iters[p].pos += 1;
            if iters[p].at_end() {
                break;
            }
            max_key = iters[p].key();
            p = (p + 1) % k;
            steps += 1;
        } else {
            steps += iters[p].seek(max_key);
            if iters[p].at_end() {
                break;
            }
            max_key = iters[p].key();
            p = (p + 1) % k;
        }
    }

    Ok((out, steps))
}

/// Structural type-shape feature key extracted from a Lean `Expr` for Loogle
/// multi-way Leapfrog queries.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TypeFeature {
    /// Constant appearing anywhere in the statement (binder-agnostic).
    MentionsConst(String),
    /// Head constant of the conclusion (after stripping all leading `ForallE`).
    ConclusionHead(String),
    /// Constant appearing inside a hypothesis/binder domain.
    HypothesisMentions(String),
    /// Case-folded lowercase tail segment of a constant appearing anywhere.
    MentionsTailLower(String),
    /// Case-folded lowercase tail segment of the conclusion head constant.
    ConclusionTailLower(String),
    /// Case-folded lowercase tail segment of a constant inside a hypothesis domain.
    HypothesisTailLower(String),
    /// Exact conclusion arity bucket (`0`, `1`, `2`, `3`, `4+`).
    BinderArityBucket(u8),
}

fn tail_lower(display: &str) -> String {
    display.rsplit('.').next().unwrap_or(display).to_lowercase()
}

/// Extract canonical structural [`TypeFeature`] tokens from an [`Expr`]
/// iteratively (zero recursion / zero stack overflow on deep types).
pub fn extract_type_features(expr: &Expr) -> BTreeSet<TypeFeature> {
    let mut features = BTreeSet::new();
    let mut binder_count: u8 = 0;
    let mut cur = expr;

    // Walk leading MData + ForallE telescope identically to TypeShapeFingerprint::extract.
    let mut hyp_stack: Vec<&Expr> = Vec::new();
    let mut peel_steps = 0usize;
    const MAX_PEEL: usize = 65_536;
    loop {
        peel_steps += 1;
        if peel_steps > MAX_PEEL {
            break;
        }
        match cur.node() {
            ExprNode::MData { expr: inner, .. } => cur = inner,
            ExprNode::ForallE {
                binder_type, body, ..
            } => {
                binder_count = binder_count.saturating_add(1);
                hyp_stack.push(binder_type);
                cur = body;
            }
            _ => break,
        }
    }
    features.insert(TypeFeature::BinderArityBucket(binder_count.min(4)));

    // Conclusion head constant (strip App and MData spine).
    let mut head = cur;
    let mut head_steps = 0usize;
    loop {
        head_steps += 1;
        if head_steps > MAX_PEEL {
            break;
        }
        match head.node() {
            ExprNode::App { f, .. } => head = f,
            ExprNode::MData { expr: inner, .. } => head = inner,
            ExprNode::Const { name, .. } => {
                let disp = name.to_display_string();
                let tail = tail_lower(&disp);
                features.insert(TypeFeature::ConclusionHead(disp));
                if !tail.is_empty() {
                    features.insert(TypeFeature::ConclusionTailLower(tail));
                }
                break;
            }
            _ => break,
        }
    }

    // Collect all constants mentioned in hypotheses.
    collect_consts_iter(hyp_stack, |c| {
        let tail = tail_lower(&c);
        features.insert(TypeFeature::HypothesisMentions(c.clone()));
        features.insert(TypeFeature::MentionsConst(c));
        if !tail.is_empty() {
            features.insert(TypeFeature::HypothesisTailLower(tail.clone()));
            features.insert(TypeFeature::MentionsTailLower(tail));
        }
    });

    // Collect all constants mentioned in conclusion.
    collect_consts_iter(vec![cur], |c| {
        let tail = tail_lower(&c);
        features.insert(TypeFeature::MentionsConst(c));
        if !tail.is_empty() {
            features.insert(TypeFeature::MentionsTailLower(tail));
        }
    });

    features
}

fn collect_consts_iter(mut stack: Vec<&Expr>, mut on_const: impl FnMut(String)) {
    let mut visited = 0usize;
    const MAX_WALK: usize = 65_536;
    while let Some(e) = stack.pop() {
        visited += 1;
        if visited > MAX_WALK {
            break;
        }
        match e.node() {
            ExprNode::Const { name, .. } => on_const(name.to_display_string()),
            ExprNode::App { f, a } => {
                stack.push(a);
                stack.push(f);
            }
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => {
                stack.push(body);
                stack.push(binder_type);
            }
            ExprNode::LetE {
                type_, value, body, ..
            } => {
                stack.push(body);
                stack.push(value);
                stack.push(type_);
            }
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => stack.push(expr),
            ExprNode::BVar { .. }
            | ExprNode::FVar { .. }
            | ExprNode::MVar { .. }
            | ExprNode::Sort { .. }
            | ExprNode::Lit { .. } => {}
        }
    }
}

/// Inverted Leapfrog index for Loogle-style structural lemma queries.
///
/// Posting lists grow monotonically in doc-id order (O(1) append, zero in-place
/// deletion scans); `latest_doc_id` tracks live entries so overwrites and
/// removals remain exact and O(1).
#[derive(Debug, Default, Clone)]
pub struct LoogleLeapfrogIndex {
    docs: Vec<Name>,
    latest_doc_id: BTreeMap<Name, u32>,
    postings: BTreeMap<TypeFeature, Vec<(u32, u64)>>,
}

impl LoogleLeapfrogIndex {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn len(&self) -> usize {
        self.latest_doc_id.len()
    }

    pub fn is_empty(&self) -> bool {
        self.latest_doc_id.is_empty()
    }

    /// Insert or update one declaration's name and statement type into the inverted index.
    pub fn insert(&mut self, name: Name, statement: &Expr) -> u32 {
        let doc_id = self.docs.len() as u32;
        self.docs.push(name.clone());
        self.latest_doc_id.insert(name, doc_id);
        let block_id = doc_id >> 6;
        let bit = 1u64 << (doc_id & 63);
        for feat in extract_type_features(statement) {
            let entry = self.postings.entry(feat).or_default();
            if let Some(last) = entry.last_mut()
                && last.0 == block_id
            {
                last.1 |= bit;
            } else {
                entry.push((block_id, bit));
            }
        }
        doc_id
    }

    /// Logically remove a declaration from future Leapfrog query results in O(log N).
    pub fn remove(&mut self, name: &Name) -> bool {
        self.latest_doc_id.remove(name).is_some()
    }

    /// Build canonical lowercase tail-segment features from a [`crate::index::ParsedTypePattern`]
    /// so worst-case optimal Leapfrog Triejoin returns an exact superset (zero false negatives)
    /// of declarations matching the pattern.
    pub fn features_for_pattern(parsed: &crate::index::ParsedTypePattern) -> Vec<TypeFeature> {
        let mut features = BTreeSet::new();
        if let Some(ref concl) = parsed.conclusion_head {
            let t = tail_lower(concl);
            if !t.is_empty() {
                features.insert(TypeFeature::ConclusionTailLower(t));
            }
        }
        for hyp in &parsed.required_hyp_heads {
            let t = tail_lower(hyp);
            if !t.is_empty() {
                features.insert(TypeFeature::HypothesisTailLower(t));
            }
        }
        for req in &parsed.required_constants {
            let t = tail_lower(req);
            if !t.is_empty() {
                features.insert(TypeFeature::MentionsTailLower(t));
            }
        }
        features.into_iter().collect()
    }

    /// Execute a conjunctive Loogle structural query via worst-case optimal
    /// Leapfrog Triejoin, returning matched live declaration names in deterministic
    /// doc-id order along with the exact seek step count.
    pub fn query(
        &self,
        required: &[TypeFeature],
        budget: LeapfrogBudget,
    ) -> Result<(Vec<Name>, usize), LeapfrogError> {
        if required.is_empty() {
            return Ok((Vec::new(), 0));
        }
        let mut lists: Vec<&[(u32, u64)]> = Vec::with_capacity(required.len());
        for feat in required {
            let Some(list) = self.postings.get(feat) else {
                return Ok((Vec::new(), 0));
            };
            lists.push(list.as_slice());
        }
        let (doc_ids, steps) = leapfrog_intersect_blocks(&lists, budget)?;
        let names = doc_ids
            .into_iter()
            .filter_map(|id| {
                let name = &self.docs[id as usize];
                (self.latest_doc_id.get(name) == Some(&id)).then(|| name.clone())
            })
            .collect();
        Ok((names, steps))
    }
}

/// Deterministic Reciprocal Rank Fusion (RRF, Cormack et al. 2009) fusing
/// multiple ranked candidate channels (lexical BM25, Leapfrog structural,
/// semantic embedding) with `k = 60` and canonical `Name` tie-breaking (FL-INV-01).
pub fn rrf_fuse(channels: &[(&[Name], f64)], k: f64, limit: usize) -> Vec<(Name, f64)> {
    let k = k.max(1.0);
    let mut scores: BTreeMap<String, (Name, f64)> = BTreeMap::new();
    for &(ranking, weight) in channels {
        if weight <= 0.0 || !weight.is_finite() {
            continue;
        }
        for (rank_zero, name) in ranking.iter().enumerate() {
            let key = name.to_display_string();
            let contrib = weight / (k + (rank_zero as f64) + 1.0);
            scores
                .entry(key)
                .and_modify(|(_, s)| *s += contrib)
                .or_insert_with(|| (name.clone(), contrib));
        }
    }
    let mut out: Vec<(String, Name, f64)> = scores
        .into_iter()
        .map(|(k_str, (n, s))| (k_str, n, s))
        .collect();
    // Deterministic descending score, canonical display-name ascending tie-break (FL-INV-01).
    out.sort_by(|a, b| b.2.total_cmp(&a.2).then_with(|| a.0.cmp(&b.0)));
    out.truncate(limit);
    out.into_iter().map(|(_, n, s)| (n, s)).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_core::expr::BinderInfo;
    use fln_core::level::Level;

    fn sym(s: &str) -> Name {
        Name::str(Name::anonymous(), s)
    }

    fn c(s: &str) -> Expr {
        Expr::const_(sym(s), vec![])
    }

    #[test]
    fn leapfrog_matches_naive_set_intersection_across_200_seeded_queries() {
        let mut rng: u64 = 0xdead_beef_cafe_1234;
        let mut next = || {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng
        };

        for _ in 0..200 {
            let k = 2 + ((next() as usize) % 6);
            let mut owned: Vec<Vec<u32>> = Vec::with_capacity(k);
            for _ in 0..k {
                let len = (next() as usize) % 60;
                let mut set = BTreeSet::new();
                for _ in 0..len {
                    set.insert((next() as u32) % 90);
                }
                owned.push(set.into_iter().collect());
            }
            let refs: Vec<&[u32]> = owned.iter().map(|v| v.as_slice()).collect();
            let (got, _steps) = leapfrog_intersect(&refs, LeapfrogBudget::default()).unwrap();

            // Naive reference intersection.
            let mut expected: BTreeSet<u32> = owned[0].iter().copied().collect();
            for list in &owned[1..] {
                let cur: BTreeSet<u32> = list.iter().copied().collect();
                expected = expected.intersection(&cur).copied().collect();
            }
            let exp_vec: Vec<u32> = expected.into_iter().collect();
            assert_eq!(got, exp_vec);
        }
    }

    #[test]
    fn loogle_leapfrog_index_and_rrf_fusion_are_deterministic() {
        let mut idx = LoogleLeapfrogIndex::new();
        let nat = c("Nat");
        let list_nat = Expr::app(c("List"), nat.clone());
        let eq_nat = Expr::app(Expr::app(c("Eq"), nat.clone()), nat.clone());

        // `List.length_map : List Nat -> Nat`
        let ty_len_map = Expr::forall_e(
            sym("xs"),
            list_nat.clone(),
            nat.clone(),
            BinderInfo::Default,
        );
        // `Nat.add_comm : Nat -> Nat -> Eq Nat Nat`
        let ty_add_comm = Expr::forall_e(
            sym("a"),
            nat.clone(),
            Expr::forall_e(sym("b"), nat.clone(), eq_nat.clone(), BinderInfo::Default),
            BinderInfo::Default,
        );
        // `List.reverse_involutive : List Nat -> Eq Nat Nat`
        let ty_rev = Expr::forall_e(sym("xs"), list_nat, eq_nat, BinderInfo::Default);

        idx.insert(sym("List.length_map"), &ty_len_map);
        idx.insert(sym("Nat.add_comm"), &ty_add_comm);
        idx.insert(sym("List.reverse_involutive"), &ty_rev);

        // Query: conclusion head == Eq AND hypothesis mentions List!
        let (hits, steps) = idx
            .query(
                &[
                    TypeFeature::ConclusionHead("Eq".to_owned()),
                    TypeFeature::HypothesisMentions("List".to_owned()),
                ],
                LeapfrogBudget::default(),
            )
            .unwrap();
        assert_eq!(hits, vec![sym("List.reverse_involutive")]);
        assert!(steps > 0);

        // Deterministic RRF fusion across lexical + structural + semantic channels.
        let lex = [sym("Nat.add_comm"), sym("List.reverse_involutive")];
        let struc = [sym("List.reverse_involutive")];
        let sem = [sym("List.reverse_involutive"), sym("List.length_map")];
        let fused = rrf_fuse(&[(&lex, 1.0), (&struc, 1.5), (&sem, 1.0)], 60.0, 3);
        assert_eq!(fused[0].0, sym("List.reverse_involutive"));
        assert_eq!(fused.len(), 3);
        let _ = Level::zero();
    }
}
