//! Exact free-local and universe-parameter metadata for immutable, hole-free syntax DAGs.
//! Metavariable-bearing expressions keep the parent's ordered two-phase traversal.
//! This is syntax analysis only: assignments and local definitions are not read.
use super::*;
use std::sync::{Arc, Mutex, PoisonError};

// Small transient constraints cost less to scan directly. This only selects
// an optional optimization; every ineligible shape uses the original walk.
const MIN_DEPTH: u8 = 24;
const MAX_ENTRIES: usize = 16_384;
const MAX_IDENTITIES: usize = 65_536;

// Pin every allocation used as a key; equal hashes never identify expressions.
type Entry = (Expr, Arc<[FVarId]>, Arc<[Name]>);

#[derive(Default)]
pub(super) struct Cache {
    entries: FastMap<usize, Entry>,
    identities: usize,
}

/// Per-`ElabTxn` shared memo table of pure structural syntax facts (free locals
/// and universe parameters) for immutable, hole-free `Expr` allocations.
/// Cloning shares the same handle in O(1) with zero map cloning across trials
/// and unification engines; each `ElabTxn::new` starts fresh for per-declaration
/// isolation (`FL-INV-01`).
#[derive(Default, Clone)]
pub(crate) struct SharedCache(Arc<Mutex<Cache>>);

impl std::fmt::Debug for SharedCache {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let guard = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        f.debug_struct("LocalFactsCache")
            .field("entries", &guard.entries.len())
            .field("identities", &guard.identities)
            .finish()
    }
}

impl SharedCache {
    pub(super) fn scan_or_fallback(
        &self,
        expr: &Expr,
        meter: &mut Meter<'_>,
    ) -> Result<Facts, UnificationError> {
        let mut cache = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(cached) = cache.get_cached(expr, meter)? {
            return Ok(cached);
        }
        if cache.can_cache(expr)
            && let Some(facts) = cache.scan_facts(expr, meter)?
        {
            return Ok(facts);
        }
        facts_with_cache(expr, Some(&*cache), meter)
    }
}

fn collect_level_params(
    roots: &[&Level],
    seen_params: &mut FastSet<Name>,
    found_params: &mut Vec<Name>,
    meter: &mut Meter<'_>,
) -> Result<(), UnificationError> {
    let mut seen_levels = FastSet::default();
    let mut pending: Vec<&Level> = roots.iter().rev().copied().collect();
    while let Some(level) = pending.pop() {
        if !seen_levels.insert(std::ptr::from_ref(level)) {
            continue;
        }
        meter.node()?;
        if !level.has_param() {
            continue;
        }
        match level.view() {
            LevelView::Param(name) if seen_params.insert(name.clone()) => {
                found_params.push(name.clone());
            }
            LevelView::Succ(inner) => pending.push(inner),
            LevelView::Max(a, b) | LevelView::IMax(a, b) => {
                pending.push(b);
                pending.push(a);
            }
            _ => {}
        }
    }
    Ok(())
}

impl Cache {
    pub(super) fn lookup(&self, expr: &Expr) -> Option<(&[FVarId], &[Name])> {
        self.entries
            .get(&expr.allocation_identity())
            .map(|(_, locals, params)| (locals.as_ref(), params.as_ref()))
    }

    pub(super) fn can_cache(&self, root: &Expr) -> bool {
        root.approx_depth() >= MIN_DEPTH
            && root.has_fvar()
            && !root.has_expr_mvar()
            && !root.has_level_mvar()
            && !matches!(root.node(), ExprNode::FVar { .. })
            && self.entries.len() < MAX_ENTRIES
            && self.identities < MAX_IDENTITIES
    }

    pub(super) fn get_cached(
        &self,
        root: &Expr,
        meter: &mut Meter<'_>,
    ) -> Result<Option<Facts>, UnificationError> {
        if root.has_expr_mvar() || root.has_level_mvar() {
            return Ok(None);
        }
        let Some((_, locals, params)) = self.entries.get(&root.allocation_identity()) else {
            return Ok(None);
        };
        meter.node()?;
        let mut fvars = FastSet::default();
        for local in locals.iter() {
            meter.node()?;
            fvars.insert(local.clone());
        }
        let mut out_params = Vec::with_capacity(params.len());
        for param in params.iter() {
            meter.node()?;
            out_params.push(param.clone());
        }
        Ok(Some(Facts {
            fvars,
            params: out_params,
            uvars: Vec::new(),
        }))
    }

    #[cfg(test)]
    pub(super) fn scan(
        &mut self,
        root: &Expr,
        meter: &mut Meter<'_>,
    ) -> Result<Option<FastSet<FVarId>>, UnificationError> {
        if root.has_level_param() || !root.has_fvar() {
            return Ok(None);
        }
        Ok(self.scan_facts(root, meter)?.map(|facts| facts.fvars))
    }

    pub(super) fn scan_facts(
        &mut self,
        root: &Expr,
        meter: &mut Meter<'_>,
    ) -> Result<Option<Facts>, UnificationError> {
        if let Some(hit) = self.get_cached(root, meter)? {
            return Ok(Some(hit));
        }
        if !self.can_cache(root) {
            return Ok(None);
        }
        let mut staged: FastMap<usize, Entry> = FastMap::default();
        let mut identities = 0usize;
        let mut pending = vec![(root.clone(), false)];
        while let Some((expr, exit)) = pending.pop() {
            meter.node()?;
            let key = expr.allocation_identity();
            if self.entries.contains_key(&key) || staged.contains_key(&key) {
                continue;
            }
            let empty = !expr.has_fvar()
                && !expr.has_expr_mvar()
                && !expr.has_level_param()
                && !expr.has_loose_bvars();
            if !exit && !empty {
                pending.push((expr.clone(), true));
                for child in children(&expr).into_iter().rev().flatten() {
                    pending.push((child.clone(), false));
                }
                continue;
            }
            let mut found = Vec::new();
            let mut seen = FastSet::default();
            let mut found_params = Vec::new();
            let mut seen_params = FastSet::default();
            match expr.node() {
                ExprNode::FVar { id } => {
                    meter.node()?;
                    found.push(id.clone());
                }
                ExprNode::Sort { level } if expr.has_level_param() => {
                    collect_level_params(&[level], &mut seen_params, &mut found_params, meter)?;
                }
                ExprNode::Const { levels, .. } if expr.has_level_param() => {
                    let level_refs: Vec<&Level> = levels.iter().collect();
                    collect_level_params(&level_refs, &mut seen_params, &mut found_params, meter)?;
                }
                _ if !empty => {
                    for child in children(&expr).into_iter().flatten() {
                        meter.tick()?;
                        let (_, locals, params) = staged
                            .get(&child.allocation_identity())
                            .or_else(|| self.entries.get(&child.allocation_identity()))
                            .ok_or(UnificationError::ExpressionScope)?;
                        for local in locals.iter() {
                            meter.node()?;
                            if seen.insert(local.clone()) {
                                found.push(local.clone());
                            }
                        }
                        for param in params.iter() {
                            meter.node()?;
                            if seen_params.insert(param.clone()) {
                                found_params.push(param.clone());
                            }
                        }
                    }
                }
                _ => {}
            }
            let entry_identities = found.len() + found_params.len();
            if self.entries.len() + staged.len() >= MAX_ENTRIES
                || self.identities + identities + entry_identities > MAX_IDENTITIES
            {
                // Capacity exhaustion only declines caching. The ordinary
                // traversal still runs, and this attempt refunds no work.
                return Ok(None);
            }
            identities += entry_identities;
            staged.insert(key, (expr, found.into(), found_params.into()));
        }
        let (_, locals, params) = staged
            .get(&root.allocation_identity())
            .or_else(|| self.entries.get(&root.allocation_identity()))
            .ok_or(UnificationError::ExpressionScope)?;
        let mut fvars = FastSet::default();
        for local in locals.iter() {
            meter.node()?;
            fvars.insert(local.clone());
        }
        let mut out_params = Vec::with_capacity(params.len());
        for param in params.iter() {
            meter.node()?;
            out_params.push(param.clone());
        }
        // Pay for publication before mutating the cache. Cancellation or a
        // work stop exposes neither partial metadata nor unpinned identities.
        for _ in 0..staged.len() {
            meter.tick()?;
        }
        self.entries.extend(staged);
        self.identities += identities;
        Ok(Some(Facts {
            fvars,
            params: out_params,
            uvars: Vec::new(),
        }))
    }
}

#[cfg(test)]
mod tests;
