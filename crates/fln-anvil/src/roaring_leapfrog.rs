//! Pure-Rust Roaring Bitmaps and Worst-Case-Optimal Leapfrog Triejoin for
//! `CompiledDTree` multi-argument pattern intersection (plan §12.2, Alien
//! Graveyard A6 / §§7.14 & 8.1, beads `fln-rc1218-bridge-program-gtxv.21` & `.22`).
//!
//! # Constitutional Invariants
//! - `#![forbid(unsafe_code)]`, zero external crates (D1 closed universe).
//! - Deterministic `BTreeMap`/sorted-chunk representation (FL-INV-01).
//! - Exact equivalence with naive [`crate::dtree::DTree::candidates`]: returns
//!   the exact same candidate set with preserved CGSE priority ordering, while
//!   using Roaring hybrid containers (Array / Bitset / Run) and Leapfrog
//!   Triejoin `seek_ge` intersection over multi-argument `(head, arg_0, ..., arg_k)`
//!   posting lists.
//! - Zero kernel authority (FL-INV-06): candidate retrieval is strictly a sound
//!   pre-filter; every applied rewrite still produces a kernel-checked proof term.

#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use fln_core::expr::Expr;
use fln_core::name::Name;

use crate::dtree::{DTreeKey, flatten};

/// Threshold at which a 16-bit Roaring container switches from sorted `Array`
/// (`2 * len` bytes) to a fixed 8 KiB `Bitset` (`1024 * 8` bytes).
const ARRAY_TO_BITSET_THRESHOLD: usize = 4096;

/// One 16-bit chunk container inside [`RoaringBitmap`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RoaringContainer {
    /// Sorted unique low-16-bit values (sparse chunk: `<= 4096` elements).
    Array(Vec<u16>),
    /// 65,536-bit dense bitmap (1,024 `u64` words) + cached cardinality.
    Bitset { words: Box<[u64; 1024]>, len: u32 },
    /// Sorted disjoint inclusive runs `(start, end_inclusive)` (contiguous chunk).
    Run(Vec<(u16, u16)>),
}

impl RoaringContainer {
    fn single(lo: u16) -> Self {
        Self::Array(vec![lo])
    }

    pub fn len(&self) -> u32 {
        match self {
            Self::Array(v) => v.len() as u32,
            Self::Bitset { len, .. } => *len,
            Self::Run(runs) => runs
                .iter()
                .map(|&(s, e)| u32::from(e) - u32::from(s) + 1)
                .sum(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn contains(&self, lo: u16) -> bool {
        match self {
            Self::Array(v) => v.binary_search(&lo).is_ok(),
            Self::Bitset { words, .. } => ((words[(lo >> 6) as usize] >> (lo & 63)) & 1) != 0,
            Self::Run(runs) => {
                let idx = runs.partition_point(|&(_, end)| end < lo);
                idx < runs.len() && runs[idx].0 <= lo
            }
        }
    }

    /// Smallest element `>= target` in this 16-bit chunk, if any.
    pub fn seek_ge(&self, target: u16) -> Option<u16> {
        match self {
            Self::Array(v) => {
                let idx = v.partition_point(|&x| x < target);
                v.get(idx).copied()
            }
            Self::Bitset { words, .. } => {
                let mut w_idx = (target >> 6) as usize;
                let bit = target & 63;
                let masked = words[w_idx] & (!0u64 << bit);
                if masked != 0 {
                    return Some(((w_idx as u16) << 6) | (masked.trailing_zeros() as u16));
                }
                w_idx += 1;
                while w_idx < 1024 {
                    let w = words[w_idx];
                    if w != 0 {
                        return Some(((w_idx as u16) << 6) | (w.trailing_zeros() as u16));
                    }
                    w_idx += 1;
                }
                None
            }
            Self::Run(runs) => {
                let idx = runs.partition_point(|&(_, end)| end < target);
                runs.get(idx).map(|&(s, _)| s.max(target))
            }
        }
    }

    /// Insert `lo` into this container, promoting `Array -> Bitset` automatically
    /// at [`ARRAY_TO_BITSET_THRESHOLD`].
    pub fn insert(&mut self, lo: u16) -> bool {
        match self {
            Self::Array(v) => match v.binary_search(&lo) {
                Ok(_) => false,
                Err(pos) => {
                    v.insert(pos, lo);
                    if v.len() > ARRAY_TO_BITSET_THRESHOLD {
                        let mut words = Box::new([0u64; 1024]);
                        for &x in v.iter() {
                            words[(x >> 6) as usize] |= 1u64 << (x & 63);
                        }
                        let len = v.len() as u32;
                        *self = Self::Bitset { words, len };
                    }
                    true
                }
            },
            Self::Bitset { words, len } => {
                let w = &mut words[(lo >> 6) as usize];
                let mask = 1u64 << (lo & 63);
                if (*w & mask) != 0 {
                    false
                } else {
                    *w |= mask;
                    *len += 1;
                    true
                }
            }
            Self::Run(runs) => {
                let idx = runs.partition_point(|&(_, end)| end < lo);
                if idx < runs.len() && runs[idx].0 <= lo {
                    return false;
                }
                let merge_left = idx > 0 && u32::from(runs[idx - 1].1) + 1 == u32::from(lo);
                let merge_right = idx < runs.len() && u32::from(lo) + 1 == u32::from(runs[idx].0);
                match (merge_left, merge_right) {
                    (true, true) => {
                        let right_end = runs[idx].1;
                        runs[idx - 1].1 = right_end;
                        runs.remove(idx);
                    }
                    (true, false) => runs[idx - 1].1 = lo,
                    (false, true) => runs[idx].0 = lo,
                    (false, false) => runs.insert(idx, (lo, lo)),
                }
                true
            }
        }
    }

    /// Compact contiguous runs into a `Run` container when doing so saves memory.
    pub fn optimize_runs(&mut self) {
        let mut runs: Vec<(u16, u16)> = Vec::new();
        let mut push_val = |x: u16| {
            if let Some(last) = runs.last_mut()
                && u32::from(last.1) + 1 == u32::from(x)
            {
                last.1 = x;
                return;
            }
            runs.push((x, x));
        };
        match self {
            Self::Array(v) => {
                if v.len() < 4 {
                    return;
                }
                for &x in v.iter() {
                    push_val(x);
                }
                if runs.len() * 2 < v.len() {
                    *self = Self::Run(runs);
                }
            }
            Self::Bitset { words, .. } => {
                for (w_idx, &word) in words.iter().enumerate() {
                    let mut w = word;
                    let base = (w_idx as u16) << 6;
                    while w != 0 {
                        let tz = w.trailing_zeros() as u16;
                        push_val(base | tz);
                        w &= w - 1;
                    }
                }
                if runs.len() < 2048 {
                    *self = Self::Run(runs);
                }
            }
            Self::Run(_) => {}
        }
    }

    fn union_with(&self, other: &Self) -> Self {
        let mut out = self.clone();
        other.for_each(|lo| {
            out.insert(lo);
        });
        out
    }

    fn for_each(&self, mut f: impl FnMut(u16)) {
        match self {
            Self::Array(v) => {
                for &x in v {
                    f(x);
                }
            }
            Self::Bitset { words, .. } => {
                for (w_idx, &word) in words.iter().enumerate() {
                    let mut w = word;
                    let base = (w_idx as u16) << 6;
                    while w != 0 {
                        let tz = w.trailing_zeros() as u16;
                        f(base | tz);
                        w &= w - 1;
                    }
                }
            }
            Self::Run(runs) => {
                for &(s, e) in runs {
                    for x in s..=e {
                        f(x);
                    }
                }
            }
        }
    }
}

/// Pure-Rust deterministic Roaring Bitmap over `u32` document / rule IDs.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RoaringBitmap {
    /// Sorted unique high-16-bit chunk keys paired with hybrid containers.
    chunks: Vec<(u16, RoaringContainer)>,
}

impl RoaringBitmap {
    pub const fn new() -> Self {
        Self { chunks: Vec::new() }
    }

    pub fn is_empty(&self) -> bool {
        self.chunks.is_empty()
    }

    pub fn len(&self) -> u64 {
        self.chunks.iter().map(|(_, c)| u64::from(c.len())).sum()
    }

    pub fn chunk_count(&self) -> usize {
        self.chunks.len()
    }

    pub fn insert(&mut self, value: u32) -> bool {
        let hi = (value >> 16) as u16;
        let lo = (value & 0xFFFF) as u16;
        match self.chunks.binary_search_by_key(&hi, |&(k, _)| k) {
            Ok(idx) => self.chunks[idx].1.insert(lo),
            Err(pos) => {
                self.chunks.insert(pos, (hi, RoaringContainer::single(lo)));
                true
            }
        }
    }

    pub fn contains(&self, value: u32) -> bool {
        let hi = (value >> 16) as u16;
        let lo = (value & 0xFFFF) as u16;
        self.chunks
            .binary_search_by_key(&hi, |&(k, _)| k)
            .ok()
            .is_some_and(|idx| self.chunks[idx].1.contains(lo))
    }

    /// Smallest `x >= target` present in this bitmap (O(log chunks + O(1)/O(log chunk))).
    pub fn seek_ge(&self, target: u32) -> Option<u32> {
        let hi = (target >> 16) as u16;
        let lo = (target & 0xFFFF) as u16;
        let mut idx = self.chunks.partition_point(|&(k, _)| k < hi);
        if idx < self.chunks.len() && self.chunks[idx].0 == hi {
            if let Some(found_lo) = self.chunks[idx].1.seek_ge(lo) {
                return Some((u32::from(hi) << 16) | u32::from(found_lo));
            }
            idx += 1;
        }
        while idx < self.chunks.len() {
            let (chunk_hi, ref container) = self.chunks[idx];
            if let Some(found_lo) = container.seek_ge(0) {
                return Some((u32::from(chunk_hi) << 16) | u32::from(found_lo));
            }
            idx += 1;
        }
        None
    }

    /// Run-optimize every chunk container for compact read-only indexes.
    pub fn optimize(&mut self) {
        for (_, c) in &mut self.chunks {
            c.optimize_runs();
        }
    }

    /// Deterministic union of two Roaring bitmaps.
    pub fn union(&self, other: &Self) -> Self {
        let mut out = Vec::with_capacity(self.chunks.len().max(other.chunks.len()));
        let (mut i, mut j) = (0usize, 0usize);
        while i < self.chunks.len() && j < other.chunks.len() {
            match self.chunks[i].0.cmp(&other.chunks[j].0) {
                Ordering::Less => {
                    out.push(self.chunks[i].clone());
                    i += 1;
                }
                Ordering::Greater => {
                    out.push(other.chunks[j].clone());
                    j += 1;
                }
                Ordering::Equal => {
                    let merged = self.chunks[i].1.union_with(&other.chunks[j].1);
                    out.push((self.chunks[i].0, merged));
                    i += 1;
                    j += 1;
                }
            }
        }
        out.extend_from_slice(&self.chunks[i..]);
        out.extend_from_slice(&other.chunks[j..]);
        Self { chunks: out }
    }

    /// Collect all elements in strictly ascending order.
    pub fn to_vec(&self) -> Vec<u32> {
        let mut out = Vec::with_capacity(self.len() as usize);
        for &(hi, ref c) in &self.chunks {
            let prefix = u32::from(hi) << 16;
            c.for_each(|lo| out.push(prefix | u32::from(lo)));
        }
        out
    }
}

/// Union cursor over 1 or 2 [`RoaringBitmap`]s (e.g. exact key postings ∪ wildcard
/// `Star` postings) supporting O(log N) `seek_ge` without materializing unions!
#[derive(Debug, Clone, Copy)]
pub struct UnionCursor<'a> {
    primary: Option<&'a RoaringBitmap>,
    wildcard: Option<&'a RoaringBitmap>,
    current: Option<u32>,
}

impl<'a> UnionCursor<'a> {
    pub fn new(primary: Option<&'a RoaringBitmap>, wildcard: Option<&'a RoaringBitmap>) -> Self {
        let mut c = Self {
            primary,
            wildcard,
            current: None,
        };
        c.seek_ge(0);
        c
    }

    pub const fn key(&self) -> Option<u32> {
        self.current
    }

    pub fn seek_ge(&mut self, target: u32) -> Option<u32> {
        let a = self.primary.and_then(|bm| bm.seek_ge(target));
        let b = self.wildcard.and_then(|bm| bm.seek_ge(target));
        self.current = match (a, b) {
            (Some(x), Some(y)) => Some(x.min(y)),
            (Some(x), None) | (None, Some(x)) => Some(x),
            (None, None) => None,
        };
        self.current
    }

    /// Move to the next key after the current one and return it.
    pub fn advance(&mut self) -> Option<u32> {
        let cur = self.current?;
        match cur.checked_add(1) {
            Some(next_target) => self.seek_ge(next_target),
            None => {
                self.current = None;
                None
            }
        }
    }
}

/// Worst-Case-Optimal **Leapfrog Triejoin** multi-way intersection over
/// [`UnionCursor`] iterators (Veldhuizen 2014).
///
/// Zero heap materialization of intermediate unions; terminates immediately
/// when any iterator exhausts, returning all matching IDs in strictly ascending
/// order.
pub fn leapfrog_intersect_cursors(mut cursors: Vec<UnionCursor<'_>>) -> Vec<u32> {
    if cursors.is_empty() {
        return Vec::new();
    }
    for c in &cursors {
        if c.key().is_none() {
            return Vec::new();
        }
    }
    if cursors.len() == 1 {
        let mut out = Vec::new();
        while let Some(k) = cursors[0].key() {
            out.push(k);
            cursors[0].advance();
        }
        return out;
    }

    // Sort cursors by initial key ascending (classic Leapfrog init).
    cursors.sort_by_key(|c| c.key().unwrap_or(u32::MAX));
    let k_len = cursors.len();
    let mut p = 0usize; // index of iterator with smallest key
    let mut max_key = cursors[k_len - 1].key().unwrap();
    let mut out = Vec::new();

    while let Some(min_key) = cursors[p].key() {
        if min_key == max_key {
            out.push(min_key);
            if cursors[p].advance().is_none() {
                break;
            }
            if let Some(advanced) = cursors[p].key() {
                max_key = advanced;
            } else {
                break;
            }
            p = (p + 1) % k_len;
        } else {
            let Some(landed) = cursors[p].seek_ge(max_key) else {
                break;
            };
            max_key = landed;
            p = (p + 1) % k_len;
        }
    }

    out
}

/// Convenience wrapper intersecting plain `&[&RoaringBitmap]` posting lists.
pub fn leapfrog_intersect_bitmaps(bitmaps: &[&RoaringBitmap]) -> Vec<u32> {
    let cursors: Vec<UnionCursor<'_>> = bitmaps
        .iter()
        .map(|&bm| UnionCursor::new(Some(bm), None))
        .collect();
    leapfrog_intersect_cursors(cursors)
}

// ---------------------------------------------------------------------------
// Leapfrog + Roaring Discrimination-Tree Index (with exact CGSE priority order)
// ---------------------------------------------------------------------------

/// A single indexed rewrite or typeclass-instance rule entry.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IndexedRuleEntry {
    pub name: Name,
    /// Higher priority sorts first (Lean `@[simp high]` / instance priority).
    pub priority: u32,
    /// Deterministic insertion tie-break sequence (CGSE policy).
    pub insertion_seq: u32,
    /// Preorder flattened key sequence of the rule's LHS pattern.
    pub pattern: Vec<DTreeKey>,
}

/// Extract top-level `(head_key, immediate_arg_root_keys)` from a flattened
/// preorder key sequence (returning `arg_root_keys` in argument order `0..arity`).
fn extract_head_and_arg_roots(keys: &[DTreeKey]) -> Option<(&DTreeKey, Vec<&DTreeKey>)> {
    let head = keys.first()?;
    let arity = head.arity() as usize;
    let mut args = Vec::with_capacity(arity);
    let mut cursor = 1usize;
    for _ in 0..arity {
        if cursor >= keys.len() {
            break;
        }
        args.push(&keys[cursor]);
        cursor = skip_subtree(keys, cursor);
    }
    Some((head, args))
}

fn skip_subtree(keys: &[DTreeKey], start: usize) -> usize {
    let mut idx = start;
    let mut remaining = 1u64;
    while remaining > 0 && idx < keys.len() {
        remaining = remaining - 1 + u64::from(keys[idx].arity());
        idx += 1;
    }
    idx
}

/// Only a stored `Star` consumes a subtree, as in [`crate::dtree::DTree::candidates`].
/// A query `Star` has no concrete key to match.
fn dtree_pattern_matches_query(pattern: &[DTreeKey], query: &[DTreeKey]) -> bool {
    let mut pi = 0usize;
    let mut qi = 0usize;
    while pi < pattern.len() && qi < query.len() {
        match (&pattern[pi], &query[qi]) {
            (DTreeKey::Star, _) => {
                pi += 1;
                qi = skip_subtree(query, qi);
            }
            (p, q) if p == q => {
                pi += 1;
                qi += 1;
            }
            _ => return false,
        }
    }
    pi == pattern.len() && qi == query.len()
}

/// Compiled Roaring-Bitmap + Leapfrog-Triejoin discrimination-tree index
/// serving `simp` rewrite lookup AND Synod `synthInstance` candidate retrieval.
///
/// Rules are canonically assigned dense `u32` IDs sorted by CGSE priority
/// `(!priority, &name, insertion_seq)`, so Leapfrog intersection naturally
/// yields candidates in exact deterministic CGSE order!
#[derive(Debug, Clone, Default)]
pub struct LeapfrogDTreeIndex {
    /// Rules sorted in canonical CGSE order (`rule_id = index as u32`).
    rules: Vec<IndexedRuleEntry>,
    /// Head key (`Const`/`Literal`/`BVar`) -> RoaringBitmap of matching rule IDs.
    head_exact: BTreeMap<DTreeKey, RoaringBitmap>,
    /// Rules whose top-level pattern key is `Star`.
    head_star: RoaringBitmap,
    /// `(arg_index, arg_root_key)` -> RoaringBitmap of rules matching that exact arg root.
    arg_exact: BTreeMap<(u32, DTreeKey), RoaringBitmap>,
    /// `arg_index` -> RoaringBitmap of rules whose `arg_index` is `Star` (or head is `Star` / lower arity).
    arg_wildcard: BTreeMap<u32, RoaringBitmap>,
    /// Total Leapfrog queries served (observability telemetry).
    queries_served: u64,
}

impl LeapfrogDTreeIndex {
    /// Compile a batch of `(pattern_expr, rule_name, priority)` rules into a
    /// Roaring-Bitmap + Leapfrog-Triejoin index with deterministic CGSE ordering.
    pub fn build(entries: Vec<(Expr, Name, u32)>) -> Self {
        let prepared = entries
            .into_iter()
            .enumerate()
            .map(|(seq, (expr, name, priority))| IndexedRuleEntry {
                name,
                priority,
                insertion_seq: seq as u32,
                pattern: flatten(&expr),
            })
            .collect();
        Self::build_from_patterns(prepared)
    }

    /// Compile directly from pre-flattened `(pattern_keys, rule_name, priority)` entries.
    pub fn build_from_patterns(mut rules: Vec<IndexedRuleEntry>) -> Self {
        // Canonical CGSE order: higher priority first, then lexicographical Name, then seq.
        rules.sort_by(|a, b| {
            b.priority
                .cmp(&a.priority)
                .then_with(|| a.name.cmp(&b.name))
                .then_with(|| a.insertion_seq.cmp(&b.insertion_seq))
        });

        let mut head_exact: BTreeMap<DTreeKey, RoaringBitmap> = BTreeMap::new();
        let mut head_star = RoaringBitmap::new();
        let mut arg_exact: BTreeMap<(u32, DTreeKey), RoaringBitmap> = BTreeMap::new();
        let mut arg_wildcard: BTreeMap<u32, RoaringBitmap> = BTreeMap::new();

        // First compute max arity across all rules so `head_star` rules join `arg_wildcard` cleanly.
        let max_arity: u32 = rules
            .iter()
            .filter_map(|r| r.pattern.first().map(DTreeKey::arity))
            .max()
            .unwrap_or(0)
            .min(16);

        for (idx, rule) in rules.iter().enumerate() {
            let rid = idx as u32;
            let Some((head, arg_roots)) = extract_head_and_arg_roots(&rule.pattern) else {
                continue;
            };
            if *head == DTreeKey::Star {
                head_star.insert(rid);
                for pos in 0..max_arity {
                    arg_wildcard.entry(pos).or_default().insert(rid);
                }
            } else {
                head_exact.entry(head.clone()).or_default().insert(rid);
                for (arg_idx, arg_key) in arg_roots.into_iter().enumerate() {
                    let pos = arg_idx as u32;
                    if pos >= 16 {
                        break;
                    }
                    if *arg_key == DTreeKey::Star {
                        arg_wildcard.entry(pos).or_default().insert(rid);
                    } else {
                        arg_exact
                            .entry((pos, arg_key.clone()))
                            .or_default()
                            .insert(rid);
                    }
                }
            }
        }

        // Run-optimize bitmaps for compact memory footprint.
        head_star.optimize();
        for bm in head_exact.values_mut() {
            bm.optimize();
        }
        for bm in arg_exact.values_mut() {
            bm.optimize();
        }
        for bm in arg_wildcard.values_mut() {
            bm.optimize();
        }

        Self {
            rules,
            head_exact,
            head_star,
            arg_exact,
            arg_wildcard,
            queries_served: 0,
        }
    }

    pub fn rule_count(&self) -> usize {
        self.rules.len()
    }

    pub const fn queries_served(&self) -> u64 {
        self.queries_served
    }

    /// Retrieve all candidate rule names matching `query_expr` in deterministic
    /// CGSE priority order (deduplicated, preserving highest-priority occurrence).
    pub fn candidates_cgse(&self, query_expr: &Expr) -> Vec<Name> {
        let query_keys = flatten(query_expr);
        self.candidates_for_keys_cgse(&query_keys)
    }

    /// Retrieve candidate rule names in exact CGSE priority order for pre-flattened keys.
    pub fn candidates_for_keys_cgse(&self, query_keys: &[DTreeKey]) -> Vec<Name> {
        let Some((head, arg_roots)) = extract_head_and_arg_roots(query_keys) else {
            return Vec::new();
        };

        // Construct Leapfrog Triejoin cursors over (head, arg_0, arg_1, ...).
        let candidate_ids = if let Some(exact) = self.head_exact.get(head) {
            let mut cursors = Vec::with_capacity(1 + arg_roots.len().min(16));
            cursors.push(UnionCursor::new(Some(exact), Some(&self.head_star)));
            for (arg_idx, arg_key) in arg_roots.into_iter().take(16).enumerate() {
                let pos = arg_idx as u32;
                cursors.push(UnionCursor::new(
                    self.arg_exact.get(&(pos, arg_key.clone())),
                    self.arg_wildcard.get(&pos),
                ));
            }
            leapfrog_intersect_cursors(cursors)
        } else {
            // Includes a query Star and heads with arity beyond the index.
            // A stored wildcard still matches the whole query in either case.
            self.head_star.to_vec()
        };

        // Exact structural confirmation (handles arbitrary nested subterms & wildcards)
        // while preserving CGSE order (since `candidate_ids` is strictly ascending!).
        let mut seen = BTreeSet::new();
        let mut out = Vec::new();
        for rid in candidate_ids {
            let rule = &self.rules[rid as usize];
            if dtree_pattern_matches_query(&rule.pattern, query_keys) && seen.insert(&rule.name) {
                out.push(rule.name.clone());
            }
        }
        out
    }

    /// Mutable variant incrementing `queries_served` telemetry counter.
    pub fn query_cgse(&mut self, query_expr: &Expr) -> Vec<Name> {
        self.queries_served = self.queries_served.saturating_add(1);
        self.candidates_cgse(query_expr)
    }
}
