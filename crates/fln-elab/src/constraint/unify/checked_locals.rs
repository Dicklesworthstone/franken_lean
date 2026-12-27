//! Local-context validation for assignment obligations. A transaction may
//! retain a checked prefix, but only the successful K1 path can construct it.
//! Referenced locals always remain part of the assignment's own telescope.
use super::{
    Engine, Meter, UnificationError, UnificationTransparency, ValidationTarget, same_terms,
};
use crate::lctx::{LocalContext, LocalDecl};
use fln_core::expr::{Expr, FVarId, MVarId};
use fln_env::environment::Environment;
use fln_kernel::verdict::Budget;
use std::collections::{HashMap, HashSet};
use std::sync::{Arc, Mutex, PoisonError};

// Small values cost less to check directly than to index; also preserves exact
// per-call `kernel_checks` telemetry on small-term unit tests.
const MIN_CHECKED_VALUE_DEPTH: u8 = 8;
const MAX_CHECKED_VALUES: usize = 512;
const MAX_BUCKET_ENTRIES: usize = 8;
const MAX_VERIFIED_LOCALS: usize = 512;

struct CheckedValueEntry {
    env: Environment,
    allow_unsafe: bool,
    unrestricted: bool,
    kernel: Budget,
    // Pin value, expected type, and every local declaration so their
    // `allocation_identity()` addresses can never be freed and reused.
    _value: Expr,
    expected: Expr,
    locals: Vec<LocalDecl>,
}

#[derive(Default)]
struct CheckedValuesInner {
    entries: HashMap<usize, Vec<CheckedValueEntry>>,
    total: usize,
}

/// Per-`ElabTxn` memo of K1-verified closed `(value, expected_type, lctx)`
/// assignment obligations, sharing across speculative rewrite trials in O(1)
/// just like [`super::LocalFactsCache`] and fresh per `ElabTxn::new` for
/// declaration-level determinism (`FL-INV-01`). An entry is recorded only
/// after both `fln_kernel::check` and `fln_kernel::check_type_with_unfolding`
/// accept a hole-free value and expected type under a hole-free local context
/// with zero residuals.
#[derive(Default, Clone)]
pub(crate) struct SharedCheckedValues(Arc<Mutex<CheckedValuesInner>>);

impl std::fmt::Debug for SharedCheckedValues {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let guard = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        f.debug_struct("CheckedValuesCache")
            .field("entries", &guard.total)
            .finish()
    }
}

pub(super) fn locals_are_closed(locals: &LocalContext) -> bool {
    locals.decls().iter().all(|local| {
        !local.type_.has_expr_mvar()
            && !local.type_.has_level_mvar()
            && local
                .value
                .as_ref()
                .is_none_or(|v| !v.has_expr_mvar() && !v.has_level_mvar())
    })
}

fn locals_match_exact(old: &[LocalDecl], current: &LocalContext) -> bool {
    old.len() == current.len()
        && old.iter().zip(current.decls()).all(|(a, b)| {
            a.id == b.id
                && a.is_let() == b.is_let()
                && a.type_.allocation_identity() == b.type_.allocation_identity()
                && match (&a.value, &b.value) {
                    (None, None) => true,
                    (Some(av), Some(bv)) => av.allocation_identity() == bv.allocation_identity(),
                    _ => false,
                }
        })
}

impl SharedCheckedValues {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lookup(
        &self,
        value: &Expr,
        expected: &Expr,
        locals: &LocalContext,
        env: &Environment,
        allow_unsafe: bool,
        unrestricted: bool,
        kernel: Budget,
        meter: &mut Meter<'_>,
    ) -> Result<bool, UnificationError> {
        // The expected type may have just been synthesized from a hole.
        // Comparing it structurally against an older trial can cost more
        // than checking it, and changes the budget of a replay from a clone.
        // Match the same pinned allocations used for insertion.
        let hit = {
            let guard = self.0.lock().unwrap_or_else(PoisonError::into_inner);
            let Some(bucket) = guard.entries.get(&value.allocation_identity()) else {
                return Ok(false);
            };
            bucket.iter().any(|entry| {
                entry.expected.allocation_identity() == expected.allocation_identity()
                    && entry.allow_unsafe == allow_unsafe
                    && entry.unrestricted == unrestricted
                    && entry.kernel == kernel
                    && entry.env.has_same_snapshot(env)
                    && locals_match_exact(&entry.locals, locals)
            })
        };
        if hit {
            meter.tick()?;
            for _ in locals.decls() {
                meter.node()?;
            }
        }
        Ok(hit)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn insert(
        &self,
        value: &Expr,
        expected: &Expr,
        locals: &LocalContext,
        env: &Environment,
        allow_unsafe: bool,
        unrestricted: bool,
        kernel: Budget,
    ) {
        let mut guard = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        if guard.total >= MAX_CHECKED_VALUES {
            return;
        }
        let bucket = guard
            .entries
            .entry(value.allocation_identity())
            .or_default();
        if bucket.len() >= MAX_BUCKET_ENTRIES {
            return;
        }
        if bucket.iter().any(|entry| {
            entry.allow_unsafe == allow_unsafe
                && entry.unrestricted == unrestricted
                && entry.kernel == kernel
                && entry.env.has_same_snapshot(env)
                && entry.expected.allocation_identity() == expected.allocation_identity()
                && locals_match_exact(&entry.locals, locals)
        }) {
            return;
        }
        bucket.push(CheckedValueEntry {
            env: env.clone(),
            allow_unsafe,
            unrestricted,
            kernel,
            _value: value.clone(),
            expected: expected.clone(),
            locals: locals.decls().to_vec(),
        });
        guard.total += 1;
    }
}

#[derive(Clone)]
struct VerifiedLocal {
    decl: LocalDecl,
    deps: Arc<[FVarId]>,
}

pub(crate) struct CheckedLocals {
    env: Environment,
    locals: Vec<LocalDecl>,
    verified: HashMap<FVarId, VerifiedLocal>,
    allow_unsafe: bool,
    kernel: Budget,
    unrestricted: bool,
}

fn decl_matches_closed_in(
    old: &LocalDecl,
    current: &LocalDecl,
    mvars: &crate::mvar::MetavarStore,
    universes: &crate::universe::UniverseStore,
) -> bool {
    if old.id != current.id || old.is_let() != current.is_let() {
        return false;
    }
    let expr_matches = |prior: &Expr, raw: &Expr| -> bool {
        if !raw.has_expr_mvar() && !raw.has_level_mvar() {
            return prior.allocation_identity() == raw.allocation_identity();
        }
        let inst = if raw.has_expr_mvar() {
            mvars.instantiate(raw)
        } else {
            raw.clone()
        };
        if inst.has_expr_mvar() {
            return false;
        }
        let inst = if inst.has_level_mvar() {
            match universes.instantiate_expr(&inst) {
                Ok(expr) => expr,
                Err(_) => return false,
            }
        } else {
            inst
        };
        !inst.has_level_mvar() && *prior == inst
    };
    if !expr_matches(&old.type_, &current.type_) {
        return false;
    }
    match (&old.value, &current.value) {
        (None, None) => true,
        (Some(a), Some(b)) => expr_matches(a, b),
        _ => false,
    }
}

impl CheckedLocals {
    pub(crate) fn matches_env(&self, env: &Environment) -> bool {
        self.env.has_same_snapshot(env)
    }

    #[cfg(test)]
    pub(super) fn prefix_len(&self) -> usize {
        self.locals.len()
    }

    pub(crate) fn allow_unsafe(&self) -> bool {
        self.allow_unsafe
    }

    pub(crate) fn matching_prefix_len_in(
        &self,
        lctx: &LocalContext,
        mvars: &crate::mvar::MetavarStore,
        universes: &crate::universe::UniverseStore,
    ) -> usize {
        self.locals
            .iter()
            .zip(lctx.decls())
            .take_while(|(old, current)| decl_matches_closed_in(old, current, mvars, universes))
            .count()
    }

    /// Count how many locals in `lctx` are covered by closed verified entries
    /// whose dependencies all appear earlier and verified.
    pub(crate) fn matching_verified_count_in(
        &self,
        lctx: &LocalContext,
        mvars: &crate::mvar::MetavarStore,
        universes: &crate::universe::UniverseStore,
    ) -> usize {
        let prefix = self.matching_prefix_len_in(lctx, mvars, universes);
        if self.verified.is_empty() || prefix == lctx.len() {
            return prefix;
        }
        let mut verified_ids: HashSet<FVarId> = lctx.decls()[..prefix]
            .iter()
            .map(|local| local.id.clone())
            .collect();
        let mut count = prefix;
        for local in &lctx.decls()[prefix..] {
            if let Some(entry) = self.verified.get(&local.id)
                && decl_matches_closed_in(&entry.decl, local, mvars, universes)
                && entry.deps.iter().all(|dep| verified_ids.contains(dep))
            {
                verified_ids.insert(local.id.clone());
                count += 1;
            }
        }
        count
    }
}

impl std::fmt::Debug for CheckedLocals {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("CheckedLocals")
            .field("len", &self.locals.len())
            .finish_non_exhaustive()
    }
}

impl Engine<'_> {
    pub(super) fn check_assignment(&mut self, id: &MVarId) -> Result<(), UnificationError> {
        let target = ValidationTarget::Assignment(id.clone());
        let decl = self
            .work
            .mvars
            .get_decl(id)
            .cloned()
            .expect("declared metavariable");
        let value = self
            .work
            .mvars
            .get_assigned_expr(id)
            .cloned()
            .expect("reported assignment");
        let inst_value = if value.has_expr_mvar() || value.has_level_mvar() {
            self.instantiate(&value)?
        } else {
            value.clone()
        };
        let inst_expected = if decl.type_.has_expr_mvar() || decl.type_.has_level_mvar() {
            self.instantiate(&decl.type_)?
        } else {
            decl.type_.clone()
        };
        if self.budget.direct_types
            && self.fits_as_stated(id, &inst_value, &inst_expected, &decl.lctx)?
        {
            return Ok(());
        }
        let unrestricted = self.budget.transparency == UnificationTransparency::SafeDefinitions;
        let can_cache = inst_value.approx_depth() >= MIN_CHECKED_VALUE_DEPTH
            && !inst_value.has_expr_mvar()
            && !inst_value.has_level_mvar()
            && !inst_value.has_loose_bvars()
            && !inst_expected.has_expr_mvar()
            && !inst_expected.has_level_mvar()
            && !inst_expected.has_loose_bvars()
            && locals_are_closed(&decl.lctx);
        let cache_hit = if can_cache {
            self.checked_values.lookup(
                &inst_value,
                &inst_expected,
                &decl.lctx,
                &self.work.env,
                self.work.allow_unsafe,
                unrestricted,
                self.budget.kernel,
                &mut self.meter,
            )?
        } else {
            false
        };
        let s0 = self.meter.steps;
        let checked_meta = if cache_hit {
            None
        } else {
            let prepared_check =
                self.prepare_value_check(&target, &value, &decl.type_, &decl.lctx, decl.depth)?;
            let has_residuals = !prepared_check.value.2.is_empty();
            self.check_prepared_value(&target, prepared_check.value, prepared_check.hides_value)?;
            if can_cache && !has_residuals {
                self.checked_values.insert(
                    &inst_value,
                    &inst_expected,
                    &decl.lctx,
                    &self.work.env,
                    self.work.allow_unsafe,
                    unrestricted,
                    self.budget.kernel,
                );
            }
            Some((
                prepared_check.reused,
                prepared_check.verified_mask,
                prepared_check.arrow_formed_locals,
                prepared_check.telescope,
            ))
        };
        let s1 = self.meter.steps;
        if s1.saturating_sub(s0) >= 1500 && std::env::var_os("FLN_TRACE_HB").is_some() {
            eprintln!(
                "[FLN_TRACE_HB] check_assign steps={} lctx_len={} reused={} can_cache={} cache_hit={}",
                s1 - s0,
                decl.lctx.len(),
                checked_meta.as_ref().map_or(usize::MAX, |m| m.0),
                can_cache,
                cache_hit
            );
        }
        // K1 checks the whole term, including conversions inside its arguments.
        // The pin's checkTypesAndAssign additionally compares just the two
        // result types at max(caller, implicit). A closed assignment can skip
        // every type-inference equation, so enforce this before publishing it.
        if self.budget.transparency != UnificationTransparency::None
            && self.budget.transparency < UnificationTransparency::Default
            && self.assignment_transparency() == UnificationTransparency::Implicit
            && let Some((left, right, locals)) =
                self.value_type_equation(&decl.type_, &value, &decl.lctx)?
            && !self.try_frozen_query(left, right, locals, UnificationTransparency::Implicit)?
        {
            // A conversion mismatch permits the ordinary source elaborator's
            // Default retry. Instance and rewrite selection stay restricted.
            return Err(UnificationError::Deferred(
                super::UnificationDeferred::UnsupportedEquation,
            ));
        }
        if let Some((reused, verified_mask, arrow_formed_locals, telescope)) = checked_meta {
            self.remember_checked_locals(
                id,
                reused,
                &verified_mask,
                &arrow_formed_locals,
                &telescope,
            )?;
        }
        Ok(())
    }

    /// Retain a closed prefix and dependency-tracked set of K1-checked locals.
    /// An unresolved expression hole is conditional on a residual's local
    /// context; stop the prefix before it, or before any reference outside the
    /// retained set. Previously verified locals whose dependencies remain
    /// unchanged keep their verified status even when an earlier hypothesis is
    /// reordered (e.g. `simp at *` moving a rewritten hypothesis to the end).
    pub(super) fn remember_checked_locals(
        &mut self,
        id: &MVarId,
        reused: usize,
        verified_mask: &[bool],
        arrow_formed_locals: &HashSet<usize>,
        telescope: &LocalContext,
    ) -> Result<(), UnificationError> {
        let locals = self
            .work
            .mvars
            .get_decl(id)
            .expect("checked assignment")
            .lctx
            .clone();
        if reused == locals.len() {
            return Ok(());
        }
        let unrestricted =
            self.budget.transparency == super::UnificationTransparency::SafeDefinitions;
        let prior_checked = self.work.checked_locals.clone().filter(|checked| {
            checked.allow_unsafe == self.work.allow_unsafe
                && checked.kernel == self.budget.kernel
                && checked.unrestricted == unrestricted
                && checked.env.has_same_snapshot(&self.work.env)
        });
        let positions = self.index_local_context(&locals)?;
        let mut prefix = Vec::with_capacity(locals.len());
        if let Some(checked) = &prior_checked {
            for local in &checked.locals[..reused] {
                self.meter.tick()?;
                prefix.push(local.clone());
            }
        }
        let mut verified = match &prior_checked {
            Some(checked) => {
                // Inherit prior verified locals only when no existing FVarId in
                // `locals` changed its declaration (protecting against synthetic
                // tests that reuse an FVarId with mutated universe assignments).
                let compatible = locals.decls().iter().all(|local| {
                    checked.verified.get(&local.id).is_none_or(|entry| {
                        verified_mask.get(local.index).copied().unwrap_or(false)
                            || decl_matches_closed_in(
                                &entry.decl,
                                local,
                                &self.work.mvars,
                                &self.work.universes,
                            )
                    })
                });
                if compatible {
                    checked.verified.clone()
                } else {
                    HashMap::new()
                }
            }
            None => HashMap::new(),
        };
        let mut added_verified = false;
        // Backfill verified entries for the reused prefix when needed.
        if let Some(checked) = &prior_checked {
            for local in &checked.locals[..reused] {
                if !verified.contains_key(&local.id) && verified.len() < MAX_VERIFIED_LOCALS {
                    let mut deps = Vec::new();
                    let mut seen_deps = HashSet::new();
                    let mut closed = true;
                    for field in std::iter::once(&local.type_).chain(local.value.iter()) {
                        if field.has_fvar() {
                            if let Some((_, facts)) =
                                self.fact_cache.get(&field.allocation_identity())
                            {
                                for dep in &facts.fvars {
                                    self.meter.node()?;
                                    if seen_deps.insert(dep.clone()) {
                                        deps.push(dep.clone());
                                    }
                                }
                            } else {
                                closed = false;
                                break;
                            }
                        }
                    }
                    if closed {
                        verified.insert(
                            local.id.clone(),
                            VerifiedLocal {
                                decl: local.clone(),
                                deps: deps.into(),
                            },
                        );
                        added_verified = true;
                    }
                }
            }
        }
        let mut prefix_open = true;
        for local in &locals.decls()[reused..] {
            if verified_mask.get(local.index).copied().unwrap_or(false)
                && let Some(entry) = verified.get(&local.id)
            {
                if prefix_open {
                    self.meter.tick()?;
                    prefix.push(entry.decl.clone());
                }
                continue;
            }
            let mut item = local.clone();
            let is_let = item.is_let();
            let telescope_decl = telescope.find(&local.id);
            if telescope_decl.is_none()
                && !arrow_formed_locals.contains(&item.index)
                && !verified_mask.get(item.index).copied().unwrap_or(false)
            {
                // It has holes and was not asked about.
                prefix_open = false;
                continue;
            }
            let mut deps = Vec::new();
            let mut seen_deps = HashSet::new();
            let mut item_closed = true;
            let mut has_exact_deps = true;
            for (is_value, field) in std::iter::once((false, &mut item.type_))
                .chain(item.value.as_mut().map(|value| (true, value)))
            {
                // Reuse the exact `Expr` already instantiated and scanned into
                // `self.fact_cache` by `prepare_value_check`, avoiding pointer
                // misses when `local.type_`/`value` still carried assigned mvars.
                // Any residual fvar substituted by `validation_store` is absent
                // from `positions` and therefore fails the `closed` check below.
                if let Some(t_decl) = telescope_decl {
                    if is_value {
                        if let Some(t_val) = &t_decl.value {
                            *field = t_val.clone();
                        } else {
                            *field = self.instantiate(field)?;
                        }
                    } else {
                        *field = t_decl.type_.clone();
                    }
                } else {
                    *field = self.instantiate(field)?;
                }
                if field.has_expr_mvar() {
                    item_closed = false;
                    break;
                }
                if field.has_fvar() {
                    // Caching must not trigger a second traversal of a type
                    // whose formation was already discharged on the shared DAG.
                    if let Some((_, facts)) = self.fact_cache.get(&field.allocation_identity()) {
                        // Pay for every lookup even on an open prefix. The
                        // iteration order of this set must not affect fuel.
                        let mut closed = true;
                        for dep in &facts.fvars {
                            self.meter.node()?;
                            let ok = positions.get(dep).is_some_and(|&i| i < item.index);
                            closed &= ok;
                            if ok && seen_deps.insert(dep.clone()) {
                                deps.push(dep.clone());
                            }
                        }
                        if !closed {
                            item_closed = false;
                            break;
                        }
                    } else if !is_value && !is_let && arrow_formed_locals.contains(&item.index) {
                        // `prepare_value_check` already verified via `formed_by_arrows`
                        // that this arrow-formed parameter depends only on earlier
                        // sort-typed locals (and omitted it from `roots`). Keep it in
                        // `prefix` without rescanning; only non-arrow locals with exact
                        // cached deps enter `verified`.
                        has_exact_deps = false;
                    } else {
                        item_closed = false;
                        break;
                    }
                }
            }
            if !item_closed {
                prefix_open = false;
                continue;
            }
            if prefix_open {
                prefix.push(item.clone());
            }
            if has_exact_deps
                && verified.len() < MAX_VERIFIED_LOCALS
                && !verified.contains_key(&item.id)
            {
                verified.insert(
                    item.id.clone(),
                    VerifiedLocal {
                        decl: item,
                        deps: deps.into(),
                    },
                );
                added_verified = true;
            }
        }
        if prefix.len() == reused && !added_verified {
            return Ok(());
        }
        self.work.checked_locals = Some(Arc::new(CheckedLocals {
            env: self.work.env.clone(),
            locals: prefix,
            verified,
            allow_unsafe: self.work.allow_unsafe,
            kernel: self.budget.kernel,
            unrestricted,
        }));
        Ok(())
    }

    fn decl_matches_verified(
        &mut self,
        old: &LocalDecl,
        current: &LocalDecl,
    ) -> Result<bool, UnificationError> {
        if old.id != current.id || old.is_let() != current.is_let() {
            return Ok(false);
        }
        for (prior, raw) in std::iter::once((&old.type_, &current.type_))
            .chain(old.value.iter().zip(&current.value))
        {
            // Pinned allocation identity suffices only for stable fields.
            if !raw.has_expr_mvar()
                && !raw.has_level_mvar()
                && raw.allocation_identity() == prior.allocation_identity()
            {
                continue;
            }
            if !same_terms(prior, &self.instantiate(raw)?, &mut self.meter)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Reinstantiate in the current stores, even when the original syntax
    /// is shared. A successful universal check covers the same free universe
    /// variables, but a changed assignment must be compared again.
    pub(super) fn checked_prefix(
        &mut self,
        locals: &LocalContext,
    ) -> Result<usize, UnificationError> {
        let Some(checked) = self.work.checked_locals.clone() else {
            return Ok(0);
        };
        if checked.allow_unsafe != self.work.allow_unsafe
            || checked.kernel != self.budget.kernel
            || checked.unrestricted
                != (self.budget.transparency == super::UnificationTransparency::SafeDefinitions)
            || !checked.env.has_same_snapshot(&self.work.env)
        {
            return Ok(0);
        }
        let mut count = 0;
        for (old, current) in checked.locals.iter().zip(locals.decls()) {
            self.meter.tick()?;
            if !self.decl_matches_verified(old, current)? {
                return Ok(count);
            }
            count += 1;
        }
        Ok(count)
    }

    /// Compute both the verified contiguous prefix length and a per-index mask
    /// of locals already K1-verified in this environment/policy whose
    /// dependencies all appear earlier and verified in `locals`.
    pub(super) fn checked_locals_mask(
        &mut self,
        locals: &LocalContext,
    ) -> Result<(usize, Vec<bool>), UnificationError> {
        let prefix = self.checked_prefix(locals)?;
        let mut mask = vec![false; locals.len()];
        for slot in mask.iter_mut().take(prefix) {
            *slot = true;
        }
        let Some(checked) = self.work.checked_locals.clone() else {
            return Ok((prefix, mask));
        };
        if prefix == locals.len()
            || checked.verified.is_empty()
            || checked.allow_unsafe != self.work.allow_unsafe
            || checked.kernel != self.budget.kernel
            || checked.unrestricted
                != (self.budget.transparency == super::UnificationTransparency::SafeDefinitions)
            || !checked.env.has_same_snapshot(&self.work.env)
        {
            return Ok((prefix, mask));
        }
        let mut verified_ids: HashSet<FVarId> = locals.decls()[..prefix]
            .iter()
            .map(|local| local.id.clone())
            .collect();
        for local in &locals.decls()[prefix..] {
            self.meter.tick()?;
            let Some(entry) = checked.verified.get(&local.id) else {
                continue;
            };
            if !entry.deps.iter().all(|dep| verified_ids.contains(dep)) {
                continue;
            }
            if self.decl_matches_verified(&entry.decl, local)? {
                mask[local.index] = true;
                verified_ids.insert(local.id.clone());
            }
        }
        Ok((prefix, mask))
    }
}
