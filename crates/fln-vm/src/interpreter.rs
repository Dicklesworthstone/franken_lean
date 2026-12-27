//! Deterministic FLBC register interpreter for the G0-3 prototype.
//!
//! The register file contains only [`Obj`] handles from Marrow's safe surface:
//! there is no host-value shadow representation and no conversion at calls.
//! Execution accepts only [`ValidatedProgram`]. Cooperative cancellation and
//! instruction/stack exhaustion use the shared FL-INV-07 [`Outcome`] algebra,
//! whose non-authoritative arms cannot carry a partially published object.
//!
//! Interpreter closures are real Marrow closure objects. Their first fixed
//! slot is a tagged function-table word followed by captured ABI values. The
//! raw function field remains the explicit shell sentinel. The one reviewed
//! native exception is Marrow's exact stream putStr callback: saturated
//! String/world application returns a neutral error transport for core's
//! admitted IO reconstruction. All other native/plugin targets are refused;
//! this is not a general plugin trampoline.
//!
//! The pure effect nucleus uses the same identity: `ST.Ref` cells, evaluated
//! thunks, and finished tasks are Marrow objects all the way through their
//! intrinsic rows. A delayed thunk claims its closure once and completes only
//! through the ordinary return continuation. The manager-absent
//! `BaseIO.asTask`, `BaseIO.mapTask`, `BaseIO.bindTask`, `Task.spawn`,
//! `Task.map`, and `Task.bind` fallbacks use that same continuation machinery
//! and produce only finished tasks. The
//! allocation-linked `IO.getNumHeartbeats` / `IO.setNumHeartbeats` rows share
//! Marrow's runtime counter and preserve arbitrary-`Nat` low-64 semantics. In
//! the certified 64-bit runtime, the pure `System.Platform` word-size and
//! OS-family probes report the build target directly. Definition execution is
//! post-initialization, so `IO.initializing` observes false; module initializer
//! execution remains outside this slice. In this managerless state,
//! `IO.getTaskState` reports finished, `IO.wait`
//! returns the finished value, `IO.waitAny` selects the first finished task,
//! `IO.checkCanceled`
//! observes false, and `IO.cancel` is the pinned no-op on a finished task;
//! host execution cancellation remains a distinct non-authoritative stop.
//! Scheduled tasks, concurrent thunk forcing, and stream operations beyond
//! bounded stdout putStr remain outside this slice.

use crate::dispatch::{DispatchRefusal, IntrinsicImpl, IntrinsicRegistry, ResolveVerdict};
use crate::extern_row::{
    ArgumentOwnership as ContractArgumentOwnership, Ownership as ExternOwnership,
    ResultOwnership as ContractResultOwnership,
};
use crate::extern_table_generated::{EXTERN_ROW_CONTRACT_ROOT, EXTERN_ROWS};
use fln_bignum::nat::{BigNat, BigNatView, MAX_LIMBS};
use fln_comp::flbc::{
    ArgumentOwnership, CallableResultOwnership, CodecLimits, FunctionId, Instruction, Register,
    ResultOwnership, ValidatedProgram, encode_canonical,
};
use fln_core::diag::ResourceReason;
use fln_core::mode::{BuildProfileId, ContentRoot, Mode};
use fln_core::name::Name;
use fln_core::options::{
    Options,
    limits::{HEARTBEAT_UNIT, MAX_HEARTBEATS_DEFAULT},
};
use fln_core::outcome::{Inconclusive, InternalFault, Outcome, ResourceUsage};
use fln_hash::domain::{Digest, Domain, hash};
use fln_rt::abi;
use fln_rt::obj::vm_trampoline::{VmTrampolineFault, VmTrampolineGuard, install_vm_trampoline};
use fln_rt::obj::{
    AbiIntBinOp, AbiIntCmp, AbiNatBinOp, AbiNatCmp, FileIoError, FileReadError, NativeApplyError,
    Obj, StdioPutStrError,
};
use std::cell::{Cell, RefCell};
use std::fmt;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};

mod array_construction;
mod arrays;
mod closure_call;
mod diagnostics;
mod expr_native;
mod expr_traversal;
mod fast_loop;
mod float_arrays;
mod floats;
mod level_native;
mod macro_native;
mod name_native;
mod nat_pow_mod;
mod native_call;
mod packed_constructors;
mod runtime_native;
mod string_fold;
mod strings;
mod tail_calls;
mod wide_call;
mod word_lane;

#[cfg(test)]
mod string_from_bytes_tests;

/// Caller-supplied execution limits. `max_steps` is a FrankenLean-owned work
/// allowance: FLBC instructions and arithmetic steps within Nat.powMod. It is
/// separate from the Reference's allocation-linked heartbeat option. A value
/// of zero permits no work; the first attempted unit reports `observed = 1`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExecutionLimits {
    pub max_steps: u64,
    pub max_stack_depth: u64,
    /// Maximum normalized mpz-limb storage charged to one Nat arithmetic result.
    ///
    /// This is a Golem-owned memory ceiling, not Lean heartbeat fuel. The
    /// Growth paths charge their operation-specific allocation bound before
    /// allocating; exhaustion is an outcome-level [`Inconclusive`], never an
    /// authoritative VM refusal.
    pub max_nat_magnitude_bytes: u64,
}

impl Default for ExecutionLimits {
    fn default() -> Self {
        Self {
            max_steps: 1_000_000,
            max_stack_depth: 1_000,
            max_nat_magnitude_bytes: 8 * 1024 * 1024,
        }
    }
}

impl ExecutionLimits {
    /// Frame ceiling for [`ExecutionLimits::user_program`].
    ///
    /// Golem's frames live on the heap, so this is a memory bound, not a host
    /// stack bound. It is set where the pinned Reference still answers: its
    /// interpreter evaluates a non-tail recursion one million calls deep.
    pub const USER_PROGRAM_MAX_STACK_DEPTH: u64 = 4_000_000;

    /// The limits a front door applies to a user's own program (`lean FILE`,
    /// `fln run`).
    ///
    /// [`ExecutionLimits::default`] is a probe budget: one million work steps
    /// and a thousand frames, sized for internal checks and tests. Applied to a
    /// user's program it turned a ten-thousand-iteration loop into a typed
    /// non-answer the Reference never gives (bead
    /// `fln-golem-ordinary-loops-fbj6`). The Reference puts no instruction
    /// ceiling on `#eval` or on a compiled program, so this profile has none
    /// either: a program that does not terminate runs until it is interrupted,
    /// as it does there. Recursion keeps a ceiling, because a frame is memory;
    /// reaching it is still a typed [`Inconclusive`], never a host overflow.
    #[must_use]
    pub const fn user_program() -> Self {
        Self {
            max_steps: u64::MAX,
            max_stack_depth: Self::USER_PROGRAM_MAX_STACK_DEPTH,
            max_nat_magnitude_bytes: 8 * 1024 * 1024,
        }
    }
}

/// The Reference `maxHeartbeats` option for one command, in its public
/// thousand-heartbeat units.
///
/// Zero disables the limit. A multiplication overflow also cannot be
/// exhausted by the runtime's `u64` counter, so it is represented as an
/// unbounded effective limit rather than wrapped to a smaller allowance.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HeartbeatLimit {
    max_option_units: u64,
}

impl HeartbeatLimit {
    pub const UNLIMITED: Self = Self::from_option_units(0);

    pub const fn from_option_units(max_option_units: u64) -> Self {
        Self { max_option_units }
    }

    pub const fn max_option_units(self) -> u64 {
        self.max_option_units
    }

    pub const fn effective_limit(self) -> Option<u64> {
        if self.max_option_units == 0 {
            None
        } else {
            self.max_option_units.checked_mul(HEARTBEAT_UNIT)
        }
    }
}

/// Reference-facing command options captured before one Golem run.
///
/// This is distinct from [`ExecutionLimits`]: those are FrankenLean's own
/// interpreter work ceilings, while this context carries observable command
/// policy. The first field is the pin-defined `maxHeartbeats` option; future
/// command-scoped effect capabilities can extend the same explicit boundary.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CommandExecutionContext {
    heartbeat_limit: HeartbeatLimit,
    captured_reference_output: bool,
    initializing: bool,
}

impl CommandExecutionContext {
    /// Compatibility context for callers that have not yet supplied `Options`.
    pub const UNLIMITED: Self = Self::new(HeartbeatLimit::UNLIMITED);

    pub const fn new(heartbeat_limit: HeartbeatLimit) -> Self {
        Self {
            heartbeat_limit,
            captured_reference_output: false,
            initializing: false,
        }
    }

    /// Capture the pin-defined `maxHeartbeats` option in thousand-unit form.
    ///
    /// [`Options`] preserves Reference first-match lookup and defaults on both
    /// absence and type mismatch. This method preserves those observables and
    /// leaves the ×1000 overflow decision to [`HeartbeatLimit`].
    pub fn from_options(options: &Options) -> Self {
        let name = Name::str(Name::anonymous(), "maxHeartbeats");
        Self::new(HeartbeatLimit::from_option_units(
            options.get_nat(&name, MAX_HEARTBEATS_DEFAULT),
        ))
    }

    pub const fn heartbeat_limit(self) -> HeartbeatLimit {
        self.heartbeat_limit
    }

    /// Select the compiled Reference-IR convention for native putStr callbacks.
    ///
    /// A matching bounded memory capture must already be installed. Writes
    /// cannot fall back to the host, and getLine callbacks are refused before
    /// any read. Other extern effects still require the caller's link policy;
    /// this option does not authorize filesystem, process, or network access.
    pub const fn with_captured_reference_output(mut self) -> Self {
        self.captured_reference_output = true;
        self
    }

    /// Mark this Golem invocation as running inside module `initialize` /
    /// `builtin_initialize` execution so `IO.initializing` observes `true`
    /// (`1`) for the exact duration of this run.
    pub const fn with_initializing(mut self, initializing: bool) -> Self {
        self.initializing = initializing;
        self
    }

    pub const fn is_initializing(self) -> bool {
        self.initializing
    }
}

thread_local! {
    static GOLEM_INITIALIZING_PHASE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

struct InitializingPhaseGuard {
    previous: bool,
}

impl InitializingPhaseGuard {
    fn enter(initializing: bool) -> Self {
        let previous = GOLEM_INITIALIZING_PHASE.with(|cell| cell.replace(initializing));
        Self { previous }
    }
}

impl Drop for InitializingPhaseGuard {
    fn drop(&mut self) {
        GOLEM_INITIALIZING_PHASE.with(|cell| cell.set(self.previous));
    }
}

/// One module's `initialize` / `builtin_initialize` entry point and its
/// module-level initialization dependencies (bead `fln-rc1218-bridge-program-gtxv.17`).
pub struct ModuleInitializerSpec<'a> {
    pub module: &'a str,
    pub deps: &'a [&'a str],
    pub program: &'a ValidatedProgram,
    pub builtin: bool,
}

/// Completed receipt for one executed module initializer in topological order.
#[derive(Debug)]
pub struct ModuleInitializerReceipt {
    pub module: String,
    pub builtin: bool,
    pub order_index: usize,
    pub completed: CompletedExecution,
}

/// Typed refusal / failure returned by [`execute_module_initializers`].
#[derive(Debug)]
pub enum InitializerExecutionError {
    DuplicateModule {
        module: String,
    },
    UnknownDependency {
        module: String,
        dependency: String,
    },
    CyclicDag {
        cycle: Vec<String>,
    },
    ExecutionFailed {
        module: String,
        outcome: Box<Outcome<VmExit>>,
    },
}

/// Execute module `initialize` / `builtin_initialize` blocks in deterministic
/// dependency-first topological order with `IO.initializing` set to `true` for
/// each initializer and restored automatically on exit or unwind.
///
/// Any duplicate module, missing dependency, or cyclic initializer dependency
/// graph is refused BEFORE executing a single initializer.
pub fn execute_module_initializers(
    specs: &[ModuleInitializerSpec<'_>],
    limits: ExecutionLimits,
    base_context: CommandExecutionContext,
    cancellation: Option<&dyn CancellationProbe>,
) -> Result<Vec<ModuleInitializerReceipt>, InitializerExecutionError> {
    use std::collections::{BTreeMap, BTreeSet};

    let mut by_name: BTreeMap<String, &ModuleInitializerSpec<'_>> = BTreeMap::new();
    for spec in specs {
        if by_name.insert(spec.module.to_owned(), spec).is_some() {
            return Err(InitializerExecutionError::DuplicateModule {
                module: spec.module.to_owned(),
            });
        }
    }

    let mut indegree: BTreeMap<String, usize> = BTreeMap::new();
    let mut dependents: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (name, spec) in &by_name {
        indegree.entry(name.clone()).or_insert(0);
        for &dep in spec.deps {
            if !by_name.contains_key(dep) {
                return Err(InitializerExecutionError::UnknownDependency {
                    module: name.clone(),
                    dependency: dep.to_owned(),
                });
            }
            if dependents
                .entry(dep.to_owned())
                .or_default()
                .insert(name.clone())
            {
                *indegree.entry(name.clone()).or_insert(0) += 1;
            }
        }
    }

    let mut ready: BTreeSet<String> = indegree
        .iter()
        .filter(|&(_, &deg)| deg == 0)
        .map(|(name, _)| name.clone())
        .collect();
    let mut order: Vec<String> = Vec::with_capacity(by_name.len());

    while let Some(next) = ready.pop_first() {
        order.push(next.clone());
        if let Some(children) = dependents.get(&next) {
            for child in children {
                if let Some(deg) = indegree.get_mut(child) {
                    *deg = deg.saturating_sub(1);
                    if *deg == 0 {
                        ready.insert(child.clone());
                    }
                }
            }
        }
    }

    if order.len() != by_name.len() {
        let cycle: Vec<String> = indegree
            .into_iter()
            .filter_map(|(name, deg)| (deg > 0).then_some(name))
            .collect();
        return Err(InitializerExecutionError::CyclicDag { cycle });
    }

    let init_ctx = base_context.with_initializing(true);
    let mut receipts = Vec::with_capacity(order.len());
    for (order_index, module_name) in order.into_iter().enumerate() {
        let spec = by_name[&module_name];
        match execute_with_context(spec.program, limits, init_ctx, cancellation) {
            Outcome::Complete(VmExit::Returned(completed)) => {
                receipts.push(ModuleInitializerReceipt {
                    module: module_name,
                    builtin: spec.builtin,
                    order_index,
                    completed,
                });
            }
            other => {
                return Err(InitializerExecutionError::ExecutionFailed {
                    module: module_name,
                    outcome: Box::new(other),
                });
            }
        }
    }
    Ok(receipts)
}

/// Logical resource use of a terminal, authoritative execution.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExecutionUsage {
    /// Successfully executed FLBC instructions and Nat.powMod arithmetic steps.
    pub steps: u64,
    /// Cooperative system polls issued for successfully completed work.
    ///
    /// The current policy polls before each instruction and each Nat.powMod
    /// arithmetic step, so a completed result has `system_polls == steps`.
    /// This remains separate from allocator heartbeats.
    pub system_polls: u64,
    pub peak_stack_depth: u64,
}

/// Semantic coordinates outside the FLBC artifact that can change dispatch
/// meaning. Every axis is mandatory and this type intentionally has no
/// [`Default`] implementation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExecutionCacheContext {
    environment_root: ContentRoot,
    build_profile: BuildProfileId,
    mode: Mode,
}

impl ExecutionCacheContext {
    pub const fn new(
        environment_root: ContentRoot,
        build_profile: BuildProfileId,
        mode: Mode,
    ) -> Self {
        Self {
            environment_root,
            build_profile,
            mode,
        }
    }

    pub const fn environment_root(self) -> ContentRoot {
        self.environment_root
    }

    pub const fn build_profile(self) -> BuildProfileId {
        self.build_profile
    }

    pub const fn mode(self) -> Mode {
        self.mode
    }
}

/// Cumulative, non-authoritative observations from one inline-cache instance.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct InlineCacheStats {
    pub lookups: u64,
    pub hits: u64,
    pub misses: u64,
    pub replacements: u64,
    pub namespace_invalidations: u64,
    pub identity_fallbacks: u64,
}

/// Typed refusal to allocate the caller-requested direct-mapped cache.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct InlineCacheAllocationError {
    requested_slots: usize,
}

impl InlineCacheAllocationError {
    pub const fn requested_slots(self) -> usize {
        self.requested_slots
    }
}

impl fmt::Display for InlineCacheAllocationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "could not allocate {} inline-cache slots",
            self.requested_slots
        )
    }
}

impl std::error::Error for InlineCacheAllocationError {}

/// Bounded direct-mapped dispatch caches.
///
/// Entries contain only immutable validation metadata. They never retain
/// registers, closure captures, constructor children, or completed results.
/// Intrinsic entries bind one generated census row to a typed implementation
/// plan, so hits perform neither a census scan nor ownership-contract parsing.
#[derive(Debug)]
pub struct InlineCaches {
    slots: Vec<Option<InlineCacheEntry>>,
    namespace: Option<CacheNamespace>,
    stats: InlineCacheStats,
    identity_limits: CodecLimits,
}

impl InlineCaches {
    pub fn try_new(slot_count: usize) -> Result<Self, InlineCacheAllocationError> {
        Self::try_new_with_identity_limits(slot_count, CodecLimits::default())
    }

    pub fn try_new_with_identity_limits(
        slot_count: usize,
        identity_limits: CodecLimits,
    ) -> Result<Self, InlineCacheAllocationError> {
        let mut slots = Vec::new();
        slots
            .try_reserve_exact(slot_count)
            .map_err(|_| InlineCacheAllocationError {
                requested_slots: slot_count,
            })?;
        slots.resize(slot_count, None);
        Ok(Self {
            slots,
            namespace: None,
            stats: InlineCacheStats::default(),
            identity_limits,
        })
    }

    pub fn slot_count(&self) -> usize {
        self.slots.len()
    }

    pub const fn stats(&self) -> InlineCacheStats {
        self.stats
    }

    fn is_disabled(&self) -> bool {
        self.slots.is_empty()
    }

    fn begin_namespace(&mut self, namespace: CacheNamespace) {
        if self.is_disabled() {
            return;
        }
        match self.namespace {
            None => self.namespace = Some(namespace),
            Some(current) if current == namespace => {}
            Some(_) => {
                self.slots.fill(None);
                self.namespace = Some(namespace);
                self.stats.namespace_invalidations =
                    self.stats.namespace_invalidations.saturating_add(1);
            }
        }
    }

    fn record_identity_fallback(&mut self) {
        self.stats.identity_fallbacks = self.stats.identity_fallbacks.saturating_add(1);
    }

    fn ctor_hit(&mut self, key: CtorCacheKey) -> bool {
        let Some(index) = self.slot_index(key.slot_hash()) else {
            return false;
        };
        self.stats.lookups = self.stats.lookups.saturating_add(1);
        if self.slots[index] == Some(InlineCacheEntry::Ctor(key)) {
            self.stats.hits = self.stats.hits.saturating_add(1);
            true
        } else {
            self.stats.misses = self.stats.misses.saturating_add(1);
            false
        }
    }

    fn record_ctor(&mut self, key: CtorCacheKey) {
        let Some(index) = self.slot_index(key.slot_hash()) else {
            return;
        };
        if self.slots[index].is_some() {
            self.stats.replacements = self.stats.replacements.saturating_add(1);
        }
        self.slots[index] = Some(InlineCacheEntry::Ctor(key));
    }

    fn apply_hit(&mut self, key: ApplyCacheKey) -> Option<ApplyCacheMetadata> {
        let index = self.slot_index(key.slot_hash())?;
        self.stats.lookups = self.stats.lookups.saturating_add(1);
        match self.slots[index] {
            Some(InlineCacheEntry::Apply {
                key: stored,
                metadata,
            }) if stored == key => {
                self.stats.hits = self.stats.hits.saturating_add(1);
                Some(metadata)
            }
            _ => {
                self.stats.misses = self.stats.misses.saturating_add(1);
                None
            }
        }
    }

    fn record_apply(&mut self, key: ApplyCacheKey, metadata: ApplyCacheMetadata) {
        let Some(index) = self.slot_index(key.slot_hash()) else {
            return;
        };
        if self.slots[index].is_some() {
            self.stats.replacements = self.stats.replacements.saturating_add(1);
        }
        self.slots[index] = Some(InlineCacheEntry::Apply { key, metadata });
    }

    fn intrinsic_hit(
        &mut self,
        site: CacheSite,
        row: &str,
        argument_ownership: &[ArgumentOwnership],
        result_ownership: ResultOwnership,
    ) -> Option<IntrinsicPlan> {
        let arg_ownership_hash = ownership_hash(argument_ownership);
        let slot_hash = intrinsic_slot_hash_with_ownership(
            site,
            row,
            argument_ownership.len(),
            arg_ownership_hash,
            result_ownership,
        );
        let index = self.slot_index(slot_hash)?;
        self.stats.lookups = self.stats.lookups.saturating_add(1);
        match self.slots[index] {
            Some(InlineCacheEntry::Intrinsic { key, plan })
                if key.matches_with_hash(
                    site,
                    row,
                    argument_ownership.len(),
                    arg_ownership_hash,
                    result_ownership,
                ) =>
            {
                self.stats.hits = self.stats.hits.saturating_add(1);
                Some(plan)
            }
            _ => {
                self.stats.misses = self.stats.misses.saturating_add(1);
                None
            }
        }
    }

    #[inline]
    #[expect(
        clippy::too_many_arguments,
        reason = "the arguments are the parts of the cache key that each lookup compares"
    )]
    fn intrinsic_hit_prehashed(
        &mut self,
        site: CacheSite,
        row: &str,
        row_static: &'static str,
        argument_count: usize,
        argument_ownership_hash: u64,
        result_ownership: ResultOwnership,
        slot_hash: u64,
    ) -> Option<IntrinsicPlan> {
        let index = self.slot_index(slot_hash)?;
        self.stats.lookups = self.stats.lookups.saturating_add(1);
        match self.slots[index] {
            Some(InlineCacheEntry::Intrinsic { key, plan })
                if key.site == site
                    && key.slot_hash == slot_hash
                    && key.argument_count == argument_count
                    && key.argument_ownership_hash == argument_ownership_hash
                    && key.result_ownership == result_ownership
                    && ((std::ptr::eq(key.row.as_ptr(), row_static.as_ptr())
                        && key.row.len() == row_static.len())
                        || key.row == row) =>
            {
                self.stats.hits = self.stats.hits.saturating_add(1);
                Some(plan)
            }
            _ => {
                self.stats.misses = self.stats.misses.saturating_add(1);
                None
            }
        }
    }

    fn record_intrinsic(&mut self, key: IntrinsicCacheKey, plan: IntrinsicPlan) {
        let Some(index) = self.slot_index(key.slot_hash()) else {
            return;
        };
        if self.slots[index].is_some() {
            self.stats.replacements = self.stats.replacements.saturating_add(1);
        }
        self.slots[index] = Some(InlineCacheEntry::Intrinsic { key, plan });
    }

    #[inline(always)]
    fn slot_index(&self, slot_hash: u64) -> Option<usize> {
        let len = self.slots.len();
        if len == 0 {
            None
        } else if len.is_power_of_two() {
            Some((slot_hash as usize) & (len - 1))
        } else {
            Some((slot_hash as usize) % len)
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct CacheNamespace {
    program_root: Digest,
    schema_version: u16,
    extern_contract_root: Digest,
    environment_root: ContentRoot,
    build_profile: BuildProfileId,
    mode: Mode,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct CacheSite {
    function: FunctionId,
    pc: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct CtorCacheKey {
    site: CacheSite,
    actual_tag: u8,
    actual_fields: usize,
}

impl CtorCacheKey {
    fn slot_hash(self) -> u64 {
        cache_hash(
            1,
            &[
                u64::from(self.site.function.get()),
                self.site.pc as u64,
                u64::from(self.actual_tag),
                self.actual_fields as u64,
            ],
        )
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct ApplyCacheKey {
    site: CacheSite,
    function: FunctionId,
    encoded_arity: u16,
    capture_count: usize,
    argument_count: usize,
}

impl ApplyCacheKey {
    fn slot_hash(self) -> u64 {
        cache_hash(
            2,
            &[
                u64::from(self.site.function.get()),
                self.site.pc as u64,
                u64::from(self.function.get()),
                u64::from(self.encoded_arity),
                self.capture_count as u64,
                self.argument_count as u64,
            ],
        )
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct ApplyCacheMetadata {
    required: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct IntrinsicCacheKey {
    site: CacheSite,
    row: &'static str,
    argument_count: usize,
    argument_ownership_hash: u64,
    result_ownership: ResultOwnership,
    slot_hash: u64,
}

impl IntrinsicCacheKey {
    fn new(
        site: CacheSite,
        row: &'static str,
        argument_ownership: &[ArgumentOwnership],
        result_ownership: ResultOwnership,
    ) -> Self {
        Self {
            site,
            row,
            argument_count: argument_ownership.len(),
            argument_ownership_hash: ownership_hash(argument_ownership),
            result_ownership,
            slot_hash: intrinsic_slot_hash(site, row, argument_ownership, result_ownership),
        }
    }

    fn matches_with_hash(
        self,
        site: CacheSite,
        row: &str,
        argument_count: usize,
        argument_ownership_hash: u64,
        result_ownership: ResultOwnership,
    ) -> bool {
        self.site == site
            && self.row == row
            && self.argument_count == argument_count
            && self.argument_ownership_hash == argument_ownership_hash
            && self.result_ownership == result_ownership
    }

    fn from_prehashed(
        site: CacheSite,
        row: &'static str,
        argument_count: usize,
        argument_ownership_hash: u64,
        result_ownership: ResultOwnership,
        slot_hash: u64,
    ) -> Self {
        Self {
            site,
            row,
            argument_count,
            argument_ownership_hash,
            result_ownership,
            slot_hash,
        }
    }

    fn slot_hash(self) -> u64 {
        self.slot_hash
    }
}

#[derive(Clone, Copy)]
struct ResolvedSiteIntrinsic {
    plan: IntrinsicPlan,
    argument_ownership_hash: u64,
    slot_hash: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct IntrinsicPlan {
    row: &'static str,
    implementation: IntrinsicImplementation,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum IntrinsicImplementation {
    MacroNative(macro_native::Intrinsic),
    ExprNative(expr_native::Intrinsic),
    ExprTraversal(expr_traversal::Intrinsic),
    LevelNative(level_native::Intrinsic),
    NameNative(name_native::Intrinsic),
    PanicCore,
    DbgTrace,
    Float(floats::Intrinsic),
    StringInternal(strings::Intrinsic),
    BoolToSmallWord(&'static str),
    BoolToWideWord(&'static str),
    StrictAnd,
    StrictOr,
    BaseIoAsTask,
    BaseIoBindTask,
    BaseIoMapTask,
    NatAdd,
    NatBeq,
    NatBle,
    NatSub,
    NatMul,
    NatDiv,
    NatGcd,
    NatLand,
    NatLog2,
    NatLor,
    NatMod,
    NatPow,
    NatPowMod,
    NatPred,
    NatShiftLeft,
    NatShiftRight,
    NatXor,
    NatDivExact,
    NatModCore,
    NatDecEq,
    NatDecLe,
    NatDecLt,
    IntAdd,
    IntSub,
    IntMul,
    IntNeg,
    IntNegSucc,
    IntOfNat,
    IntNatAbs,
    IntDecEq,
    IntDecLe,
    IntDecLt,
    IntDecNonneg,
    IntEDiv,
    IntEMod,
    IntTDiv,
    IntTMod,
    IntDivExact,
    UInt8Add,
    UInt8Sub,
    UInt8Mul,
    UInt8Div,
    UInt8Mod,
    UInt8Land,
    UInt8Lor,
    UInt8Xor,
    UInt8ShiftLeft,
    UInt8ShiftRight,
    UInt8Complement,
    UInt8Neg,
    UInt8Log2,
    UInt8DecEq,
    UInt8DecLe,
    UInt8DecLt,
    UInt8OfNat,
    UInt8ToNat,
    UInt8ToUInt16,
    UInt8ToUInt32,
    UInt8ToUInt64,
    UInt8ToUSize,
    UInt16Add,
    UInt16Sub,
    UInt16Mul,
    UInt16Div,
    UInt16Mod,
    UInt16Land,
    UInt16Lor,
    UInt16Xor,
    UInt16ShiftLeft,
    UInt16ShiftRight,
    UInt16Complement,
    UInt16Neg,
    UInt16Log2,
    UInt16DecEq,
    UInt16DecLe,
    UInt16DecLt,
    UInt16OfNat,
    UInt16ToNat,
    UInt16ToUInt8,
    UInt16ToUInt32,
    UInt16ToUInt64,
    UInt16ToUSize,
    UInt32Add,
    UInt32Sub,
    UInt32Mul,
    UInt32Div,
    UInt32Mod,
    UInt32Land,
    UInt32Lor,
    UInt32Xor,
    UInt32ShiftLeft,
    UInt32ShiftRight,
    UInt32Complement,
    UInt32Neg,
    UInt32Log2,
    UInt32DecEq,
    UInt32DecLe,
    UInt32DecLt,
    UInt32OfNat,
    UInt32ToNat,
    UInt32ToUInt8,
    UInt32ToUInt16,
    UInt32ToUInt64,
    UInt32ToUSize,
    UInt64Add,
    UInt64Sub,
    UInt64Mul,
    UInt64Div,
    UInt64Mod,
    UInt64Land,
    UInt64Lor,
    UInt64Xor,
    UInt64ShiftLeft,
    UInt64ShiftRight,
    UInt64Complement,
    UInt64Neg,
    UInt64Log2,
    UInt64DecEq,
    UInt64DecLe,
    UInt64DecLt,
    UInt64OfNat,
    UInt64ToNat,
    UInt64ToUInt8,
    UInt64ToUInt16,
    UInt64ToUInt32,
    UInt64ToUSize,
    UInt64MixHash,
    USizeAdd,
    USizeSub,
    USizeMul,
    USizeDiv,
    USizeMod,
    USizeLand,
    USizeLor,
    USizeXor,
    USizeShiftLeft,
    USizeShiftRight,
    USizeComplement,
    USizeNeg,
    USizeLog2,
    USizeDecEq,
    USizeDecLe,
    USizeDecLt,
    USizeOfNat,
    USizeToNat,
    USizeToUInt8,
    USizeToUInt16,
    USizeToUInt32,
    USizeToUInt64,
    USizeRepr,
    Int8Add,
    Int8Sub,
    Int8Mul,
    Int8Div,
    Int8Mod,
    Int8Land,
    Int8Lor,
    Int8Xor,
    Int8ShiftLeft,
    Int8ShiftRight,
    Int8Complement,
    Int8Neg,
    Int8Abs,
    Int8DecEq,
    Int8DecLe,
    Int8DecLt,
    Int8OfNat,
    Int8ToInt,
    Int8ToWidth,
    Int16Add,
    Int16Sub,
    Int16Mul,
    Int16Div,
    Int16Mod,
    Int16Land,
    Int16Lor,
    Int16Xor,
    Int16ShiftLeft,
    Int16ShiftRight,
    Int16Complement,
    Int16Neg,
    Int16Abs,
    Int16DecEq,
    Int16DecLe,
    Int16DecLt,
    Int16OfNat,
    Int16ToInt,
    Int16ToWidth,
    Int32Add,
    Int32Sub,
    Int32Mul,
    Int32Div,
    Int32Mod,
    Int32Land,
    Int32Lor,
    Int32Xor,
    Int32ShiftLeft,
    Int32ShiftRight,
    Int32Complement,
    Int32Neg,
    Int32Abs,
    Int32DecEq,
    Int32DecLe,
    Int32DecLt,
    Int32OfNat,
    Int32ToInt,
    Int32ToWidth,
    Int64Add,
    Int64Sub,
    Int64Mul,
    Int64Div,
    Int64Mod,
    Int64Land,
    Int64Lor,
    Int64Xor,
    Int64ShiftLeft,
    Int64ShiftRight,
    Int64Complement,
    Int64Neg,
    Int64Abs,
    Int64DecEq,
    Int64DecLe,
    Int64DecLt,
    Int64OfNat,
    Int64ToInt,
    Int64ToWidth,
    ISizeAdd,
    ISizeSub,
    ISizeMul,
    ISizeDiv,
    ISizeMod,
    ISizeLand,
    ISizeLor,
    ISizeXor,
    ISizeShiftLeft,
    ISizeShiftRight,
    ISizeComplement,
    ISizeNeg,
    ISizeAbs,
    ISizeDecEq,
    ISizeDecLe,
    ISizeDecLt,
    ISizeOfNat,
    ISizeToInt,
    ISizeToWidth,
    StringAppend,
    StringOfByteArray,
    StringToByteArray,
    StringAtEnd,
    StringCompare,
    StringDecEq,
    StringDecLt,
    StringLength,
    StringUtf8ByteSize,
    StringCapitalize,
    StringContains,
    StringDrop,
    StringDropRight,
    StringExtract,
    StringTraversal(string_fold::Intrinsic),
    StringInternalIsEmpty,
    StringInternalIsPrefixOf,
    StringNext,
    StringPrev,
    StringPush,
    StringTrim,
    ByteArrayBeq,
    ByteArrayCompare,
    ByteArrayCopySlice,
    ByteArrayData,
    ByteArrayDecEq,
    ByteArrayDecLt,
    ByteArrayEmptyWithCapacity,
    ByteArrayGet,
    ByteArrayGetBang,
    ByteArrayHash,
    ByteArrayMk,
    ByteArrayPush,
    ByteArraySet,
    ByteArraySetBang,
    ByteArraySize,
    ByteArrayUSize,
    ByteArrayUGet,
    ByteArrayUset,
    ByteArrayValidateUtf8,
    ArraySize,
    ArrayGetInternal,
    ArrayGetDefault,
    ArrayUGet,
    ArrayGetBorrowed,
    ArrayUSize,
    ArrayPush,
    PlatformNumBits,
    PlatformIsWindows,
    PlatformIsOsx,
    PlatformIsLinux,
    PlatformIsEmscripten,
    PlatformTarget,
    PlatformHardwareConcurrency,
    RuntimeHold,
    RuntimeForget,
    RuntimeMarkMultiThreaded,
    RuntimeMarkPersistent,
    LeanClosureMaxArgs,
    LeanMaxSmallNat,
    LeanInternalIsStage0,
    LeanInternalHasLlvmBackend,
    LeanVersionGetMajor,
    LeanVersionGetMinor,
    LeanVersionGetPatch,
    LeanVersionGetIsRelease,
    LeanVersionGetSpecialDesc,
    IoProcessGetPid,
    IoGetTid,
    IoCancel,
    IoCheckCancelled,
    IoInitializing,
    IoGetStdout,
    IoGetStdin,
    IoGetStderr,
    FileHandleMk,
    FileHandlePutStr,
    FileHandleGetLine,
    FileHandleRead,
    FileHandleWrite,
    FileHandleFlush,
    FileHandleRewind,
    FileHandleTruncate,
    FileHandleLock,
    FileHandleTryLock,
    FileHandleUnlock,
    FileHandleIsTty,
    FilePathReadDir,
    FilePathMetadata,
    FilePathSymlinkMetadata,
    IoCurrentDir,
    FileRealPath,
    FileCreateDir,
    FileRemoveDir,
    FileRemoveFile,
    FileRename,
    FileHardLink,
    IoGetEnv,
    IoMonoMsNow,
    IoMonoNanosNow,
    IoGetTaskState,
    IoWait,
    IoWaitAny,
    IoGetNumHeartbeats,
    IoSetNumHeartbeats,
    VoidMk,
    RefNew,
    RefGet,
    RefTake,
    RefSet,
    RefSwap,
    RefPtrEq,
    ThunkPure,
    ThunkNew,
    ThunkGet,
    TaskPure,
    TaskGet,
    TaskSpawn,
    TaskMap,
    TaskBind,
    ArrayConstruction(array_construction::Intrinsic),
    ArrayExtra(arrays::Intrinsic),
    FloatArray(float_arrays::Intrinsic),
    RuntimeNative(runtime_native::Intrinsic),
    Unsupported,
}

impl IntrinsicImplementation {
    fn for_row(row: &str) -> Self {
        if let Some(intrinsic) = macro_native::Intrinsic::for_row(row) {
            return Self::MacroNative(intrinsic);
        }
        if let Some(intrinsic) = expr_native::Intrinsic::for_row(row) {
            return Self::ExprNative(intrinsic);
        }
        if let Some(intrinsic) = expr_traversal::Intrinsic::for_row(row) {
            return Self::ExprTraversal(intrinsic);
        }
        if let Some(intrinsic) = level_native::Intrinsic::for_row(row) {
            return Self::LevelNative(intrinsic);
        }
        if let Some(intrinsic) = name_native::Intrinsic::for_row(row) {
            return Self::NameNative(intrinsic);
        }
        match row {
            "extern:panicCore" => Self::PanicCore,
            "extern:dbgTrace" => Self::DbgTrace,
            "extern:Bool.toUInt8" => Self::BoolToSmallWord("Bool.toUInt8"),
            "extern:Bool.toUInt16" => Self::BoolToSmallWord("Bool.toUInt16"),
            "extern:Bool.toUInt32" => Self::BoolToSmallWord("Bool.toUInt32"),
            "extern:Bool.toInt8" => Self::BoolToSmallWord("Bool.toInt8"),
            "extern:Bool.toInt16" => Self::BoolToSmallWord("Bool.toInt16"),
            "extern:Bool.toInt32" => Self::BoolToSmallWord("Bool.toInt32"),
            "extern:Bool.toUInt64" => Self::BoolToWideWord("Bool.toUInt64"),
            "extern:Bool.toUSize" => Self::BoolToWideWord("Bool.toUSize"),
            "extern:Bool.toInt64" => Self::BoolToWideWord("Bool.toInt64"),
            "extern:Bool.toISize" => Self::BoolToWideWord("Bool.toISize"),
            "extern:strictAnd" => Self::StrictAnd,
            "extern:strictOr" => Self::StrictOr,
            "extern:BaseIO.asTask" => Self::BaseIoAsTask,
            "extern:BaseIO.bindTask" => Self::BaseIoBindTask,
            "extern:BaseIO.mapTask" => Self::BaseIoMapTask,
            "extern:Nat.add" => Self::NatAdd,
            "extern:Nat.beq" => Self::NatBeq,
            "extern:Nat.ble" => Self::NatBle,
            "extern:Nat.sub" => Self::NatSub,
            "extern:Nat.mul" => Self::NatMul,
            "extern:Nat.div" => Self::NatDiv,
            "extern:Nat.gcd" | "extern:Nat.gcd._unary" => Self::NatGcd,
            "extern:Nat.land" => Self::NatLand,
            "extern:Nat.log2" => Self::NatLog2,
            "extern:Nat.lor" => Self::NatLor,
            "extern:Nat.mod" => Self::NatMod,
            "extern:Nat.pow" => Self::NatPow,
            "extern:Nat.powMod" | "extern:Nat.powMod._unary" => Self::NatPowMod,
            "extern:Nat.pred" => Self::NatPred,
            "extern:Nat.shiftLeft" => Self::NatShiftLeft,
            "extern:Nat.shiftRight" => Self::NatShiftRight,
            "extern:Nat.xor" => Self::NatXor,
            "extern:Nat.divExact" => Self::NatDivExact,
            "extern:Nat.modCore" => Self::NatModCore,
            "extern:Nat.decEq" => Self::NatDecEq,
            "extern:Nat.decLe" => Self::NatDecLe,
            "extern:Nat.decLt" => Self::NatDecLt,
            "extern:Int.add" => Self::IntAdd,
            "extern:Int.sub" => Self::IntSub,
            "extern:Int.mul" => Self::IntMul,
            "extern:Int.neg" => Self::IntNeg,
            "extern:Int.negSucc" => Self::IntNegSucc,
            "extern:Int.ofNat" => Self::IntOfNat,
            "extern:Int.natAbs" => Self::IntNatAbs,
            "extern:Int.decEq" => Self::IntDecEq,
            "extern:Int.decLe" => Self::IntDecLe,
            "extern:Int.decLt" => Self::IntDecLt,
            "extern:Int.decNonneg" => Self::IntDecNonneg,
            "extern:Int.ediv" => Self::IntEDiv,
            "extern:Int.emod" => Self::IntEMod,
            "extern:Int.tdiv" => Self::IntTDiv,
            "extern:Int.tmod" => Self::IntTMod,
            "extern:Int.divExact" => Self::IntDivExact,
            "extern:UInt8.add" => Self::UInt8Add,
            "extern:UInt8.sub" => Self::UInt8Sub,
            "extern:UInt8.mul" => Self::UInt8Mul,
            "extern:UInt8.div" => Self::UInt8Div,
            "extern:UInt8.mod" => Self::UInt8Mod,
            "extern:UInt8.land" => Self::UInt8Land,
            "extern:UInt8.lor" => Self::UInt8Lor,
            "extern:UInt8.xor" => Self::UInt8Xor,
            "extern:UInt8.shiftLeft" => Self::UInt8ShiftLeft,
            "extern:UInt8.shiftRight" => Self::UInt8ShiftRight,
            "extern:UInt8.complement" => Self::UInt8Complement,
            "extern:UInt8.neg" => Self::UInt8Neg,
            "extern:UInt8.log2" => Self::UInt8Log2,
            "extern:UInt8.decEq" => Self::UInt8DecEq,
            "extern:UInt8.decLe" => Self::UInt8DecLe,
            "extern:UInt8.decLt" => Self::UInt8DecLt,
            "extern:UInt8.ofNat" | "extern:UInt8.ofNatLT" | "extern:UInt8.ofBitVec" => {
                Self::UInt8OfNat
            }
            "extern:UInt8.toNat" | "extern:UInt8.toBitVec" => Self::UInt8ToNat,
            "extern:UInt8.toUInt16" => Self::UInt8ToUInt16,
            "extern:UInt8.toUInt32" => Self::UInt8ToUInt32,
            "extern:UInt8.toUInt64" => Self::UInt8ToUInt64,
            "extern:UInt8.toUSize" => Self::UInt8ToUSize,
            "extern:UInt16.add" => Self::UInt16Add,
            "extern:UInt16.sub" => Self::UInt16Sub,
            "extern:UInt16.mul" => Self::UInt16Mul,
            "extern:UInt16.div" => Self::UInt16Div,
            "extern:UInt16.mod" => Self::UInt16Mod,
            "extern:UInt16.land" => Self::UInt16Land,
            "extern:UInt16.lor" => Self::UInt16Lor,
            "extern:UInt16.xor" => Self::UInt16Xor,
            "extern:UInt16.shiftLeft" => Self::UInt16ShiftLeft,
            "extern:UInt16.shiftRight" => Self::UInt16ShiftRight,
            "extern:UInt16.complement" => Self::UInt16Complement,
            "extern:UInt16.neg" => Self::UInt16Neg,
            "extern:UInt16.log2" => Self::UInt16Log2,
            "extern:UInt16.decEq" => Self::UInt16DecEq,
            "extern:UInt16.decLe" => Self::UInt16DecLe,
            "extern:UInt16.decLt" => Self::UInt16DecLt,
            "extern:UInt16.ofNat" | "extern:UInt16.ofNatLT" | "extern:UInt16.ofBitVec" => {
                Self::UInt16OfNat
            }
            "extern:UInt16.toNat" | "extern:UInt16.toBitVec" => Self::UInt16ToNat,
            "extern:UInt16.toUInt8" => Self::UInt16ToUInt8,
            "extern:UInt16.toUInt32" => Self::UInt16ToUInt32,
            "extern:UInt16.toUInt64" => Self::UInt16ToUInt64,
            "extern:UInt16.toUSize" => Self::UInt16ToUSize,
            "extern:UInt32.add" => Self::UInt32Add,
            "extern:UInt32.sub" => Self::UInt32Sub,
            "extern:UInt32.mul" => Self::UInt32Mul,
            "extern:UInt32.div" => Self::UInt32Div,
            "extern:UInt32.mod" => Self::UInt32Mod,
            "extern:UInt32.land" => Self::UInt32Land,
            "extern:UInt32.lor" => Self::UInt32Lor,
            "extern:UInt32.xor" => Self::UInt32Xor,
            "extern:UInt32.shiftLeft" => Self::UInt32ShiftLeft,
            "extern:UInt32.shiftRight" => Self::UInt32ShiftRight,
            "extern:UInt32.complement" => Self::UInt32Complement,
            "extern:UInt32.neg" => Self::UInt32Neg,
            "extern:UInt32.log2" => Self::UInt32Log2,
            "extern:UInt32.decEq" => Self::UInt32DecEq,
            "extern:UInt32.decLe" => Self::UInt32DecLe,
            "extern:UInt32.decLt" => Self::UInt32DecLt,
            "extern:UInt32.ofNat"
            | "extern:UInt32.ofNatLT"
            | "extern:UInt32.ofBitVec"
            | "extern:Char.ofNatAux" => Self::UInt32OfNat,
            "extern:UInt32.toNat" | "extern:UInt32.toBitVec" => Self::UInt32ToNat,
            "extern:UInt32.toUInt8" => Self::UInt32ToUInt8,
            "extern:UInt32.toUInt16" => Self::UInt32ToUInt16,
            "extern:UInt32.toUInt64" => Self::UInt32ToUInt64,
            "extern:UInt32.toUSize" => Self::UInt32ToUSize,
            "extern:UInt64.add" => Self::UInt64Add,
            "extern:UInt64.sub" => Self::UInt64Sub,
            "extern:UInt64.mul" => Self::UInt64Mul,
            "extern:UInt64.div" => Self::UInt64Div,
            "extern:UInt64.mod" => Self::UInt64Mod,
            "extern:UInt64.land" => Self::UInt64Land,
            "extern:UInt64.lor" => Self::UInt64Lor,
            "extern:UInt64.xor" => Self::UInt64Xor,
            "extern:UInt64.shiftLeft" => Self::UInt64ShiftLeft,
            "extern:UInt64.shiftRight" => Self::UInt64ShiftRight,
            "extern:UInt64.complement" => Self::UInt64Complement,
            "extern:UInt64.neg" => Self::UInt64Neg,
            "extern:UInt64.log2" => Self::UInt64Log2,
            "extern:UInt64.decEq" => Self::UInt64DecEq,
            "extern:UInt64.decLe" => Self::UInt64DecLe,
            "extern:UInt64.decLt" => Self::UInt64DecLt,
            "extern:UInt64.ofNat" | "extern:UInt64.ofNatLT" | "extern:UInt64.ofBitVec" => {
                Self::UInt64OfNat
            }
            "extern:UInt64.toNat" | "extern:UInt64.toBitVec" => Self::UInt64ToNat,
            "extern:UInt64.toUInt8" => Self::UInt64ToUInt8,
            "extern:UInt64.toUInt16" => Self::UInt64ToUInt16,
            "extern:UInt64.toUInt32" => Self::UInt64ToUInt32,
            "extern:UInt64.toUSize" => Self::UInt64ToUSize,
            "extern:mixHash" | "extern:UInt64.mixHash" => Self::UInt64MixHash,
            "extern:USize.add" => Self::USizeAdd,
            "extern:USize.sub" => Self::USizeSub,
            "extern:USize.mul" => Self::USizeMul,
            "extern:USize.div" => Self::USizeDiv,
            "extern:USize.mod" => Self::USizeMod,
            "extern:USize.land" => Self::USizeLand,
            "extern:USize.lor" => Self::USizeLor,
            "extern:USize.xor" => Self::USizeXor,
            "extern:USize.shiftLeft" => Self::USizeShiftLeft,
            "extern:USize.shiftRight" => Self::USizeShiftRight,
            "extern:USize.complement" => Self::USizeComplement,
            "extern:USize.neg" => Self::USizeNeg,
            "extern:USize.log2" => Self::USizeLog2,
            "extern:USize.decEq" => Self::USizeDecEq,
            "extern:USize.decLe" => Self::USizeDecLe,
            "extern:USize.decLt" => Self::USizeDecLt,
            "extern:USize.ofNat"
            | "extern:USize.ofNatLT"
            | "extern:USize.ofNat32"
            | "extern:USize.ofBitVec" => Self::USizeOfNat,
            "extern:USize.toNat" | "extern:USize.toBitVec" => Self::USizeToNat,
            "extern:USize.toUInt8" => Self::USizeToUInt8,
            "extern:USize.toUInt16" => Self::USizeToUInt16,
            "extern:USize.toUInt32" => Self::USizeToUInt32,
            "extern:USize.toUInt64" => Self::USizeToUInt64,
            "extern:USize.repr" => Self::USizeRepr,
            "extern:Int8.add" => Self::Int8Add,
            "extern:Int8.sub" => Self::Int8Sub,
            "extern:Int8.mul" => Self::Int8Mul,
            "extern:Int8.div" => Self::Int8Div,
            "extern:Int8.mod" => Self::Int8Mod,
            "extern:Int8.land" => Self::Int8Land,
            "extern:Int8.lor" => Self::Int8Lor,
            "extern:Int8.xor" => Self::Int8Xor,
            "extern:Int8.shiftLeft" => Self::Int8ShiftLeft,
            "extern:Int8.shiftRight" => Self::Int8ShiftRight,
            "extern:Int8.complement" => Self::Int8Complement,
            "extern:Int8.neg" => Self::Int8Neg,
            "extern:Int8.abs" => Self::Int8Abs,
            "extern:Int8.decEq" => Self::Int8DecEq,
            "extern:Int8.decLe" => Self::Int8DecLe,
            "extern:Int8.decLt" => Self::Int8DecLt,
            "extern:Int8.ofNat" | "extern:Int8.ofInt" => Self::Int8OfNat,
            "extern:Int8.toInt" => Self::Int8ToInt,
            "extern:Int8.toInt16"
            | "extern:Int8.toInt32"
            | "extern:Int8.toInt64"
            | "extern:Int8.toISize" => Self::Int8ToWidth,
            "extern:Int16.add" => Self::Int16Add,
            "extern:Int16.sub" => Self::Int16Sub,
            "extern:Int16.mul" => Self::Int16Mul,
            "extern:Int16.div" => Self::Int16Div,
            "extern:Int16.mod" => Self::Int16Mod,
            "extern:Int16.land" => Self::Int16Land,
            "extern:Int16.lor" => Self::Int16Lor,
            "extern:Int16.xor" => Self::Int16Xor,
            "extern:Int16.shiftLeft" => Self::Int16ShiftLeft,
            "extern:Int16.shiftRight" => Self::Int16ShiftRight,
            "extern:Int16.complement" => Self::Int16Complement,
            "extern:Int16.neg" => Self::Int16Neg,
            "extern:Int16.abs" => Self::Int16Abs,
            "extern:Int16.decEq" => Self::Int16DecEq,
            "extern:Int16.decLe" => Self::Int16DecLe,
            "extern:Int16.decLt" => Self::Int16DecLt,
            "extern:Int16.ofNat" | "extern:Int16.ofInt" => Self::Int16OfNat,
            "extern:Int16.toInt" => Self::Int16ToInt,
            "extern:Int16.toInt8"
            | "extern:Int16.toInt32"
            | "extern:Int16.toInt64"
            | "extern:Int16.toISize" => Self::Int16ToWidth,
            "extern:Int32.add" => Self::Int32Add,
            "extern:Int32.sub" => Self::Int32Sub,
            "extern:Int32.mul" => Self::Int32Mul,
            "extern:Int32.div" => Self::Int32Div,
            "extern:Int32.mod" => Self::Int32Mod,
            "extern:Int32.land" => Self::Int32Land,
            "extern:Int32.lor" => Self::Int32Lor,
            "extern:Int32.xor" => Self::Int32Xor,
            "extern:Int32.shiftLeft" => Self::Int32ShiftLeft,
            "extern:Int32.shiftRight" => Self::Int32ShiftRight,
            "extern:Int32.complement" => Self::Int32Complement,
            "extern:Int32.neg" => Self::Int32Neg,
            "extern:Int32.abs" => Self::Int32Abs,
            "extern:Int32.decEq" => Self::Int32DecEq,
            "extern:Int32.decLe" => Self::Int32DecLe,
            "extern:Int32.decLt" => Self::Int32DecLt,
            "extern:Int32.ofNat" | "extern:Int32.ofInt" => Self::Int32OfNat,
            "extern:Int32.toInt" => Self::Int32ToInt,
            "extern:Int32.toInt8"
            | "extern:Int32.toInt16"
            | "extern:Int32.toInt64"
            | "extern:Int32.toISize" => Self::Int32ToWidth,
            "extern:Int64.add" => Self::Int64Add,
            "extern:Int64.sub" => Self::Int64Sub,
            "extern:Int64.mul" => Self::Int64Mul,
            "extern:Int64.div" => Self::Int64Div,
            "extern:Int64.mod" => Self::Int64Mod,
            "extern:Int64.land" => Self::Int64Land,
            "extern:Int64.lor" => Self::Int64Lor,
            "extern:Int64.xor" => Self::Int64Xor,
            "extern:Int64.shiftLeft" => Self::Int64ShiftLeft,
            "extern:Int64.shiftRight" => Self::Int64ShiftRight,
            "extern:Int64.complement" => Self::Int64Complement,
            "extern:Int64.neg" => Self::Int64Neg,
            "extern:Int64.abs" => Self::Int64Abs,
            "extern:Int64.decEq" => Self::Int64DecEq,
            "extern:Int64.decLe" => Self::Int64DecLe,
            "extern:Int64.decLt" => Self::Int64DecLt,
            "extern:Int64.ofNat" | "extern:Int64.ofInt" => Self::Int64OfNat,
            "extern:Int64.toInt" => Self::Int64ToInt,
            "extern:Int64.toInt8"
            | "extern:Int64.toInt16"
            | "extern:Int64.toInt32"
            | "extern:Int64.toISize" => Self::Int64ToWidth,
            "extern:ISize.add" => Self::ISizeAdd,
            "extern:ISize.sub" => Self::ISizeSub,
            "extern:ISize.mul" => Self::ISizeMul,
            "extern:ISize.div" => Self::ISizeDiv,
            "extern:ISize.mod" => Self::ISizeMod,
            "extern:ISize.land" => Self::ISizeLand,
            "extern:ISize.lor" => Self::ISizeLor,
            "extern:ISize.xor" => Self::ISizeXor,
            "extern:ISize.shiftLeft" => Self::ISizeShiftLeft,
            "extern:ISize.shiftRight" => Self::ISizeShiftRight,
            "extern:ISize.complement" => Self::ISizeComplement,
            "extern:ISize.neg" => Self::ISizeNeg,
            "extern:ISize.abs" => Self::ISizeAbs,
            "extern:ISize.decEq" => Self::ISizeDecEq,
            "extern:ISize.decLe" => Self::ISizeDecLe,
            "extern:ISize.decLt" => Self::ISizeDecLt,
            "extern:ISize.ofNat" | "extern:ISize.ofInt" => Self::ISizeOfNat,
            "extern:ISize.toInt" => Self::ISizeToInt,
            "extern:ISize.toInt8"
            | "extern:ISize.toInt16"
            | "extern:ISize.toInt32"
            | "extern:ISize.toInt64" => Self::ISizeToWidth,
            "extern:String.Internal.append" => Self::StringAppend,
            "extern:String.Internal.atEnd" => Self::StringAtEnd,
            "extern:String.Internal.length" => Self::StringLength,
            "extern:String.append" => Self::StringAppend,
            "extern:String.ofByteArray" => Self::StringOfByteArray,
            "extern:String.toByteArray" | "extern:String.toUTF8" => Self::StringToByteArray,
            "extern:String.atEnd" | "extern:String.Pos.Raw.atEnd" => Self::StringAtEnd,
            "extern:String.compare" => Self::StringCompare,
            "extern:String.decEq" => Self::StringDecEq,
            "extern:String.decidableLT" => Self::StringDecLt,
            "extern:String.length" => Self::StringLength,
            "extern:String.utf8ByteSize" => Self::StringUtf8ByteSize,
            "extern:String.Internal.capitalize" => Self::StringCapitalize,
            "extern:String.Internal.contains" => Self::StringContains,
            "extern:String.Internal.drop" => Self::StringDrop,
            "extern:String.Internal.dropRight" => Self::StringDropRight,
            "extern:String.Internal.extract"
            | "extern:String.extract"
            | "extern:String.Pos.Raw.extract" => Self::StringExtract,
            "extern:String.Internal.isEmpty" => Self::StringInternalIsEmpty,
            "extern:String.Internal.isPrefixOf" => Self::StringInternalIsPrefixOf,
            "extern:String.Internal.next" | "extern:String.next" | "extern:String.Pos.Raw.next" => {
                Self::StringNext
            }
            "extern:String.Internal.prev" | "extern:String.prev" | "extern:String.Pos.Raw.prev" => {
                Self::StringPrev
            }
            "extern:String.push" => Self::StringPush,
            "extern:String.Internal.trim" => Self::StringTrim,
            "extern:ByteArray.beq" => Self::ByteArrayBeq,
            "extern:ByteArray.compare" => Self::ByteArrayCompare,
            "extern:ByteArray.copySlice" => Self::ByteArrayCopySlice,
            "extern:ByteArray.data" => Self::ByteArrayData,
            "extern:ByteArray.decEq" => Self::ByteArrayDecEq,
            "extern:ByteArray.decidableLT" => Self::ByteArrayDecLt,
            "extern:ByteArray.emptyWithCapacity" => Self::ByteArrayEmptyWithCapacity,
            "extern:ByteArray.get" => Self::ByteArrayGet,
            "extern:ByteArray.get!" => Self::ByteArrayGetBang,
            "extern:ByteArray.hash" => Self::ByteArrayHash,
            "extern:ByteArray.mk" => Self::ByteArrayMk,
            "extern:ByteArray.push" => Self::ByteArrayPush,
            "extern:ByteArray.set" => Self::ByteArraySet,
            "extern:ByteArray.set!" => Self::ByteArraySetBang,
            "extern:ByteArray.size" => Self::ByteArraySize,
            "extern:ByteArray.usize" => Self::ByteArrayUSize,
            "extern:ByteArray.uget" => Self::ByteArrayUGet,
            "extern:ByteArray.uset" => Self::ByteArrayUset,
            "extern:ByteArray.validateUTF8" => Self::ByteArrayValidateUtf8,
            "extern:Array.size" => Self::ArraySize,
            "extern:Array.getInternal" | "extern:Array.getInternalBorrowed" => {
                Self::ArrayGetInternal
            }
            "extern:Array.get!Internal" | "extern:Array.get!InternalBorrowed" => {
                Self::ArrayGetDefault
            }
            "extern:Array.uget" => Self::ArrayUGet,
            "extern:Array.ugetBorrowed" => Self::ArrayGetBorrowed,
            "extern:Array.usize" => Self::ArrayUSize,
            "extern:Array.push" => Self::ArrayPush,
            "extern:System.Platform.getNumBits" => Self::PlatformNumBits,
            "extern:System.Platform.getIsWindows" => Self::PlatformIsWindows,
            "extern:System.Platform.getIsOSX" => Self::PlatformIsOsx,
            "extern:System.Platform.getIsLinux" => Self::PlatformIsLinux,
            "extern:System.Platform.getIsEmscripten" => Self::PlatformIsEmscripten,
            "extern:System.Platform.getTarget" => Self::PlatformTarget,
            "extern:System.Platform.Internal.getHardwareConcurrency" => {
                Self::PlatformHardwareConcurrency
            }
            "extern:Runtime.hold" => Self::RuntimeHold,
            "extern:Runtime.forget" => Self::RuntimeForget,
            "extern:Runtime.markMultiThreaded" => Self::RuntimeMarkMultiThreaded,
            "extern:Runtime.markPersistent" => Self::RuntimeMarkPersistent,
            "extern:Lean.closureMaxArgsFn" => Self::LeanClosureMaxArgs,
            "extern:Lean.maxSmallNatFn" => Self::LeanMaxSmallNat,
            "extern:Lean.Internal.isStage0" => Self::LeanInternalIsStage0,
            "extern:Lean.Internal.hasLLVMBackend" => Self::LeanInternalHasLlvmBackend,
            "extern:_private.Init.Meta.Defs.0.Lean.version.getMajor" => Self::LeanVersionGetMajor,
            "extern:_private.Init.Meta.Defs.0.Lean.version.getMinor" => Self::LeanVersionGetMinor,
            "extern:_private.Init.Meta.Defs.0.Lean.version.getPatch" => Self::LeanVersionGetPatch,
            "extern:Lean.version.getIsRelease" => Self::LeanVersionGetIsRelease,
            "extern:Lean.version.getSpecialDesc" => Self::LeanVersionGetSpecialDesc,
            "extern:IO.Process.getPID" => Self::IoProcessGetPid,
            "extern:IO.getTID" => Self::IoGetTid,
            "extern:IO.cancel" => Self::IoCancel,
            "extern:IO.checkCanceled" => Self::IoCheckCancelled,
            "extern:IO.initializing" => Self::IoInitializing,
            "extern:IO.getStdout" => Self::IoGetStdout,
            "extern:IO.getStdin" => Self::IoGetStdin,
            "extern:IO.getStderr" => Self::IoGetStderr,
            "extern:IO.FS.Handle.mk" => Self::FileHandleMk,
            "extern:IO.FS.Handle.putStr" => Self::FileHandlePutStr,
            "extern:IO.FS.Handle.getLine" => Self::FileHandleGetLine,
            "extern:IO.FS.Handle.read" => Self::FileHandleRead,
            "extern:IO.FS.Handle.write" => Self::FileHandleWrite,
            "extern:IO.FS.Handle.flush" => Self::FileHandleFlush,
            "extern:IO.FS.Handle.rewind" => Self::FileHandleRewind,
            "extern:IO.FS.Handle.truncate" => Self::FileHandleTruncate,
            "extern:IO.FS.Handle.lock" => Self::FileHandleLock,
            "extern:IO.FS.Handle.tryLock" => Self::FileHandleTryLock,
            "extern:IO.FS.Handle.unlock" => Self::FileHandleUnlock,
            "extern:IO.FS.Handle.isTty" => Self::FileHandleIsTty,
            "extern:System.FilePath.readDir" => Self::FilePathReadDir,
            "extern:System.FilePath.metadata" => Self::FilePathMetadata,
            "extern:System.FilePath.symlinkMetadata" => Self::FilePathSymlinkMetadata,
            "extern:IO.currentDir" => Self::IoCurrentDir,
            "extern:IO.FS.realPath" => Self::FileRealPath,
            "extern:IO.FS.createDir" => Self::FileCreateDir,
            "extern:IO.FS.removeDir" => Self::FileRemoveDir,
            "extern:IO.FS.removeFile" => Self::FileRemoveFile,
            "extern:IO.FS.rename" => Self::FileRename,
            "extern:IO.FS.hardLink" => Self::FileHardLink,
            "extern:IO.getEnv" => Self::IoGetEnv,
            "extern:IO.monoMsNow" => Self::IoMonoMsNow,
            "extern:IO.monoNanosNow" => Self::IoMonoNanosNow,
            "extern:IO.getTaskState" => Self::IoGetTaskState,
            "extern:IO.wait" => Self::IoWait,
            "extern:IO.waitAny" => Self::IoWaitAny,
            "extern:IO.getNumHeartbeats" => Self::IoGetNumHeartbeats,
            "extern:IO.setNumHeartbeats" => Self::IoSetNumHeartbeats,
            "extern:Void.mk" => Self::VoidMk,
            "extern:ST.Prim.mkRef" => Self::RefNew,
            "extern:ST.Prim.Ref.get" => Self::RefGet,
            "extern:ST.Prim.Ref.take" => Self::RefTake,
            "extern:ST.Prim.Ref.put" | "extern:ST.Prim.Ref.set" => Self::RefSet,
            "extern:ST.Prim.Ref.swap" => Self::RefSwap,
            "extern:ST.Prim.Ref.ptrEq" => Self::RefPtrEq,
            "extern:Thunk.pure" => Self::ThunkPure,
            "extern:Thunk.mk" => Self::ThunkNew,
            "extern:Thunk.get" => Self::ThunkGet,
            "extern:Task.pure" => Self::TaskPure,
            "extern:Task.get" => Self::TaskGet,
            "extern:Task.spawn" => Self::TaskSpawn,
            "extern:Task.map" => Self::TaskMap,
            "extern:Task.bind" => Self::TaskBind,
            _ => arrays::Intrinsic::for_row(row)
                .map(Self::ArrayExtra)
                .or_else(|| {
                    array_construction::Intrinsic::for_row(row).map(Self::ArrayConstruction)
                })
                .or_else(|| float_arrays::Intrinsic::for_row(row).map(Self::FloatArray))
                .or_else(|| floats::Intrinsic::for_row(row).map(Self::Float))
                .or_else(|| strings::Intrinsic::for_row(row).map(Self::StringInternal))
                .or_else(|| string_fold::Intrinsic::for_row(row).map(Self::StringTraversal))
                .or_else(|| runtime_native::Intrinsic::for_row(row).map(Self::RuntimeNative))
                .unwrap_or(Self::Unsupported),
        }
    }

    const fn is_managerless_task(self) -> bool {
        matches!(
            self,
            Self::BaseIoAsTask
                | Self::BaseIoBindTask
                | Self::BaseIoMapTask
                | Self::TaskSpawn
                | Self::TaskMap
                | Self::TaskBind
        )
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum InlineCacheEntry {
    Ctor(CtorCacheKey),
    Apply {
        key: ApplyCacheKey,
        metadata: ApplyCacheMetadata,
    },
    Intrinsic {
        key: IntrinsicCacheKey,
        plan: IntrinsicPlan,
    },
}

fn cache_hash(discriminant: u64, words: &[u64]) -> u64 {
    words
        .iter()
        .copied()
        .fold(0x6a09_e667_f3bc_c909_u64 ^ discriminant, |state, word| {
            (state ^ word.wrapping_add(0x9e37_79b9_7f4a_7c15))
                .rotate_left(27)
                .wrapping_mul(0x94d0_49bb_1331_11eb)
        })
}

fn intrinsic_slot_hash(
    site: CacheSite,
    row: &str,
    argument_ownership: &[ArgumentOwnership],
    result_ownership: ResultOwnership,
) -> u64 {
    intrinsic_slot_hash_with_ownership(
        site,
        row,
        argument_ownership.len(),
        ownership_hash(argument_ownership),
        result_ownership,
    )
}

#[inline]
fn intrinsic_slot_hash_with_ownership(
    site: CacheSite,
    row: &str,
    argument_count: usize,
    argument_ownership_hash: u64,
    result_ownership: ResultOwnership,
) -> u64 {
    cache_hash(
        3,
        &[
            u64::from(site.function.get()),
            site.pc as u64,
            stable_text_hash(row),
            argument_count as u64,
            argument_ownership_hash,
            result_ownership_word(result_ownership),
        ],
    )
}

fn stable_text_hash(text: &str) -> u64 {
    text.bytes().fold(0xcbf2_9ce4_8422_2325, |state, byte| {
        (state ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01b3)
    })
}

fn ownership_hash(ownership: &[ArgumentOwnership]) -> u64 {
    ownership
        .iter()
        .copied()
        .fold(0x243f_6a88_85a3_08d3, |state, disposition| {
            (state ^ argument_ownership_word(disposition))
                .rotate_left(17)
                .wrapping_mul(0x9e37_79b9_7f4a_7c15)
        })
}

const fn argument_ownership_word(ownership: ArgumentOwnership) -> u64 {
    match ownership {
        ArgumentOwnership::Borrowed => 1,
        ArgumentOwnership::Owned => 2,
        ArgumentOwnership::Unique => 3,
        ArgumentOwnership::Scalar => 4,
    }
}

const fn result_ownership_word(ownership: ResultOwnership) -> u64 {
    match ownership {
        ResultOwnership::Owned => 1,
        ResultOwnership::Borrowed => 2,
        ResultOwnership::Scalar => 3,
        ResultOwnership::RawObject => 4,
    }
}

/// A successful return. `value` is the owned Marrow ABI object that occupied
/// the entry function's return register.
pub struct CompletedExecution {
    pub value: Obj,
    pub usage: ExecutionUsage,
}

impl fmt::Debug for CompletedExecution {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CompletedExecution")
            .field("value_kind", &value_kind(&self.value))
            .field("usage", &self.usage)
            .finish()
    }
}

/// A fully determined execution result. Refusal and user panic are completed
/// domain answers; only cancellation/resource/internal failure live outside
/// this enum in [`Outcome`].
#[derive(Debug)]
pub enum VmExit {
    Returned(CompletedExecution),
    Panicked {
        message: String,
        usage: ExecutionUsage,
    },
    Refused {
        refusal: VmRefusal,
        usage: ExecutionUsage,
    },
}

/// Runtime object category, derived directly from the ABI header/tagged word.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ValueKind {
    Scalar,
    Ctor(u8),
    Promise,
    Closure,
    Array,
    StructArray,
    ScalarArray,
    String,
    Mpz,
    Thunk,
    Task,
    Ref,
    External,
    Reserved,
}

/// A completed refusal: the bytecode was structurally valid, but a dynamic
/// value or requested host row did not satisfy the operation contract.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum VmRefusal {
    /// Recursive macro expansion requires a separate invocation capability.
    MacroExpansionUnavailable,
    /// The native callback could not validate a macro value or linked operation.
    MacroExpansionInvalid {
        detail: String,
    },
    /// A native MacroM lookup was invoked without an explicit host capability.
    MacroLookupUnavailable {
        operation: &'static str,
    },
    /// A supplied MacroM capability refused malformed or unsupported metadata.
    MacroLookupInvalid {
        operation: &'static str,
        detail: &'static str,
    },
    CallableEntry {
        function: FunctionId,
        reason: &'static str,
    },
    /// An imported executable initializer returned an IO error or a value that
    /// does not satisfy the IO-result ABI. The entry was not executed.
    Initialization {
        initializer: String,
        malformed_result: bool,
    },
    UnknownIntrinsic {
        row: String,
    },
    UnsupportedIntrinsic {
        row: String,
    },
    IntrinsicArity {
        row: String,
        expected: usize,
        actual: usize,
    },
    IntrinsicOwnershipContract {
        row: String,
        reason: String,
    },
    IntrinsicOwnershipMismatch {
        row: String,
        argument: usize,
        expected: ArgumentOwnership,
        actual: ArgumentOwnership,
    },
    IntrinsicResultOwnershipMismatch {
        row: String,
        expected: ResultOwnership,
        actual: ResultOwnership,
    },
    IntrinsicResultImplementationMismatch {
        row: String,
        expected: ResultOwnership,
        actual: ResultOwnership,
    },
    IntrinsicResultKind {
        row: String,
        expected: &'static str,
        actual: ValueKind,
    },
    CallResultOwnershipMismatch {
        function: FunctionId,
        expected: CallableResultOwnership,
        actual: CallableResultOwnership,
    },
    ApplyResultOwnershipMismatch {
        function: FunctionId,
        expected: CallableResultOwnership,
        actual: CallableResultOwnership,
    },
    CallableResultKind {
        function: FunctionId,
        expected: CallableResultOwnership,
        actual: ValueKind,
    },
    ApplyOwnershipMismatch {
        function: FunctionId,
        argument: usize,
        expected: ArgumentOwnership,
        actual: ArgumentOwnership,
    },
    ApplyUniquePartial {
        function: FunctionId,
        argument: usize,
    },
    TypeMismatch {
        operation: &'static str,
        argument: usize,
        expected: &'static str,
        actual: ValueKind,
    },
    NatOverflow {
        operation: &'static str,
    },
    ArrayIndexOutOfBounds {
        index: usize,
        size: usize,
    },
    ConstructorProjectionTag {
        expected: u8,
        actual: ValueKind,
    },
    ConstructorProjectionShape {
        expected_fields: usize,
        actual_fields: usize,
    },
    ConstructorProjectionIndex {
        field: usize,
        actual_fields: usize,
    },
    ConstructorScalarBounds {
        offset: usize,
        width: usize,
        object_fields: usize,
    },
    InvalidStringObject,
    InvalidArrayObject,
    InvalidByteArrayObject,
    InvalidCtorObject,
    InvalidRefObject,
    UnsupportedNativeClosure,
    NativeStdoutContract {
        reason: &'static str,
    },
    NativeStdoutResult {
        bytes_written: usize,
    },
    NativeStdoutCapture {
        error: fln_rt::obj::StdoutCaptureError,
    },
    NativeFileIo {
        error: FileIoError,
    },
    NativeFileRead {
        error: FileReadError,
    },
    MalformedClosure {
        reason: &'static str,
    },
    InvalidBoolScalar {
        operation: &'static str,
        argument: usize,
        value: usize,
    },
    ThunkForceInFlight,
    UnsupportedTaskState,
}

impl fmt::Display for VmRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Initialization {
                initializer,
                malformed_result,
            } => write!(
                f,
                "initializer {initializer} {}",
                if *malformed_result {
                    "returned a malformed IO result"
                } else {
                    "returned an IO error"
                }
            ),
            Self::CallableEntry { function, reason } => {
                write!(f, "callable entry {}: {reason}", function.get())
            }
            Self::UnknownIntrinsic { row } => write!(f, "unknown intrinsic row {row:?}"),
            Self::UnsupportedIntrinsic { row } => {
                write!(f, "intrinsic row {row:?} has no prototype implementation")
            }
            Self::MacroLookupUnavailable { operation } => {
                write!(
                    f,
                    "{operation} requires an explicit macro lookup capability"
                )
            }
            Self::MacroExpansionUnavailable => {
                f.write_str("Lean.Macro.expandMacro? requires an explicit expansion capability")
            }
            Self::MacroExpansionInvalid { detail } => {
                write!(f, "native macro expansion: {detail}")
            }
            Self::IntrinsicArity {
                row,
                expected,
                actual,
            } => write!(
                f,
                "intrinsic row {row:?} received {actual} values, expected {expected}"
            ),
            Self::MacroLookupInvalid { operation, detail } => {
                write!(f, "{operation} cannot resolve names: {detail}")
            }
            Self::IntrinsicOwnershipContract { row, reason } => write!(
                f,
                "intrinsic row {row:?} has a non-executable ownership contract: {reason}"
            ),
            Self::IntrinsicOwnershipMismatch {
                row,
                argument,
                expected,
                actual,
            } => write!(
                f,
                "intrinsic row {row:?} argument {argument} ownership is {}, generated contract requires {}",
                actual.token(),
                expected.token()
            ),
            Self::IntrinsicResultOwnershipMismatch {
                row,
                expected,
                actual,
            } => write!(
                f,
                "intrinsic row {row:?} result ownership is {}, generated contract requires {}",
                actual.token(),
                expected.token()
            ),
            Self::IntrinsicResultImplementationMismatch {
                row,
                expected,
                actual,
            } => write!(
                f,
                "intrinsic row {row:?} implementation produced a {} result, executable bytecode requires {}",
                actual.token(),
                expected.token()
            ),
            Self::IntrinsicResultKind {
                row,
                expected,
                actual,
            } => write!(
                f,
                "intrinsic row {row:?} result expected {expected}, got {actual:?}"
            ),
            Self::CallResultOwnershipMismatch {
                function,
                expected,
                actual,
            } => write!(
                f,
                "Call result ownership is {}, function {} requires {}",
                actual.token(),
                function.get(),
                expected.token()
            ),
            Self::ApplyResultOwnershipMismatch {
                function,
                expected,
                actual,
            } => write!(
                f,
                "Apply result ownership is {}, dynamic function {} requires {}",
                actual.token(),
                function.get(),
                expected.token()
            ),
            Self::CallableResultKind {
                function,
                expected,
                actual,
            } => write!(
                f,
                "function {} returned {actual:?}, contract requires {}",
                function.get(),
                expected.token()
            ),
            Self::ApplyOwnershipMismatch {
                function,
                argument,
                expected,
                actual,
            } => write!(
                f,
                "Apply argument {argument} ownership is {}, dynamic function {} requires {}",
                actual.token(),
                function.get(),
                expected.token()
            ),
            Self::ApplyUniquePartial { function, argument } => write!(
                f,
                "Apply argument {argument} for function {} is unique but under-application would retain it in a reusable closure",
                function.get()
            ),
            Self::TypeMismatch {
                operation,
                argument,
                expected,
                actual,
            } => write!(
                f,
                "{operation} argument {argument} expected {expected}, got {actual:?}"
            ),
            Self::NatOverflow { operation } => {
                write!(
                    f,
                    "{operation} result exceeds the prototype Nat scalar range"
                )
            }
            Self::ArrayIndexOutOfBounds { index, size } => {
                write!(f, "array index {index} is outside size {size}")
            }
            Self::ConstructorProjectionTag { expected, actual } => write!(
                f,
                "constructor projection expected tag {expected}, got {actual:?}"
            ),
            Self::ConstructorProjectionShape {
                expected_fields,
                actual_fields,
            } => write!(
                f,
                "constructor projection expected {expected_fields} object fields, got {actual_fields}"
            ),
            Self::ConstructorProjectionIndex {
                field,
                actual_fields,
            } => write!(
                f,
                "constructor projection field {field} is outside {actual_fields} object fields"
            ),
            Self::ConstructorScalarBounds {
                offset,
                width,
                object_fields,
            } => write!(
                f,
                "constructor scalar access of {width} bytes at offset {offset} is outside scalar storage after {object_fields} object fields"
            ),
            Self::InvalidStringObject => write!(f, "Marrow String object is not canonical UTF-8"),
            Self::InvalidArrayObject => write!(f, "Marrow Array object header is inconsistent"),
            Self::InvalidByteArrayObject => {
                write!(
                    f,
                    "Marrow scalar-array element size disagrees with ByteArray"
                )
            }
            Self::InvalidCtorObject => {
                write!(f, "Marrow constructor object slot is past the allocation")
            }
            Self::InvalidRefObject => write!(f, "Marrow ST.Ref cell is empty"),
            Self::UnsupportedNativeClosure => {
                write!(
                    f,
                    "native closure is outside the reviewed stdout putStr callback boundary"
                )
            }
            Self::NativeStdoutContract { reason } => {
                write!(f, "native stdout putStr refused: {reason}")
            }
            Self::NativeStdoutResult { bytes_written } => {
                write!(
                    f,
                    "native stdout returned an unsupported result after fwrite reported {bytes_written} bytes"
                )
            }
            Self::NativeStdoutCapture { error } => {
                write!(
                    f,
                    "stdout memory capture refused before the current write: {error:?}"
                )
            }
            Self::NativeFileIo { error } => {
                write!(f, "native filesystem IO boundary: {error:?}")
            }
            Self::NativeFileRead { error } => {
                write!(f, "native filesystem read boundary: {error:?}")
            }
            Self::MalformedClosure { reason } => {
                write!(f, "Golem closure shell is malformed: {reason}")
            }
            Self::InvalidBoolScalar {
                operation,
                argument,
                value,
            } => write!(
                f,
                "{operation} argument {argument} expected Bool scalar 0 or 1, got {value}"
            ),
            Self::ThunkForceInFlight => {
                write!(f, "thunk force is already in flight")
            }
            Self::UnsupportedTaskState => {
                write!(f, "scheduled or waiting task access is not implemented")
            }
        }
    }
}

impl std::error::Error for VmRefusal {}

/// Cooperative cancellation source. Golem samples it once before every
/// instruction; a true observation stops without executing or publishing that
/// instruction.
///
/// This VM scheduling checkpoint is distinct from both allocation-linked
/// heartbeats and the explicit `Lean.Core.checkSystem` instruction. At that
/// instruction, the same poll is the Reference-compatible cancellation half of
/// `checkSystem`; all other instructions retain the ordinary scheduler poll.
pub trait CancellationProbe {
    fn is_cancelled(&self) -> bool;
}

impl<F> CancellationProbe for F
where
    F: Fn() -> bool,
{
    fn is_cancelled(&self) -> bool {
        self()
    }
}

/// Where the interpreter is, for a diagnostic. It is formatted only when a
/// message is built: the dispatch loop used to allocate this string for every
/// instruction it executed (bead `fln-golem-ordinary-loops-fbj6`).
#[derive(Clone, Copy)]
struct StepLocation {
    function: FunctionId,
    pc: usize,
}

impl fmt::Display for StepLocation {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "function {} pc {}", self.function.get(), self.pc)
    }
}

/// Keep checkpoint context borrowed until a stop actually needs its text.
#[derive(Clone, Copy)]
struct CheckSystemLocation<'a> {
    step: StepLocation,
    module_name: &'a str,
}

impl fmt::Display for CheckSystemLocation<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "{} Lean.Core.checkSystem module {}",
            self.step, self.module_name
        )
    }
}

struct Frame {
    function: FunctionId,
    pc: usize,
    registers: Vec<Option<Obj>>,
    return_to: Option<ReturnTo>,
    // A non-exact tail Apply still has real result/overapplication work.
    // Its old registers have been released; this slot receives that result
    // and uses the ordinary checked Return path, including all continuations.
    pending_tail_return: Option<Register>,
}

enum ReturnTo {
    Store(Register),
    /// Store the value of a parameterless function, and keep it for its later calls.
    StoreConstant {
        destination: Register,
        index: usize,
    },
    Apply {
        destination: Register,
        args: Vec<Obj>,
        argument_ownership: Vec<ArgumentOwnership>,
        result_ownership: CallableResultOwnership,
    },
    CompleteThunk {
        destination: Register,
        thunk: Obj,
        result_ownership: ResultOwnership,
    },
    CompleteStringFold {
        destination: Register,
        state: string_fold::State,
        row: &'static str,
        result_ownership: ResultOwnership,
    },
    CompleteExprTraversal {
        destination: Register,
        state: Box<expr_traversal::State>,
        row: &'static str,
        result_ownership: ResultOwnership,
    },
    CompleteIntrinsicApplication {
        destination: Register,
        completion: IntrinsicCompletion,
        row: &'static str,
        result_ownership: ResultOwnership,
    },
}

enum PreparedApply {
    Partial {
        function: FunctionId,
        captures: Vec<Obj>,
    },
    Call {
        function: FunctionId,
        args: Vec<Obj>,
        remainder: Vec<Obj>,
        remainder_ownership: Vec<ArgumentOwnership>,
    },
}

struct ApplyPlan {
    function: FunctionId,
    captures: Vec<Obj>,
    required: usize,
}

struct InspectedClosure {
    encoded_arity: u16,
    function: FunctionId,
    captures: Vec<Obj>,
}

enum IntrinsicCompletion {
    WrapPure,
    RequireFinishedTask,
    RawResult,
}

struct IntrinsicApplication {
    row: &'static str,
    closure: Obj,
    arguments: Vec<Obj>,
    argument_ownership: Vec<ArgumentOwnership>,
    completion: IntrinsicCompletion,
    trace: Option<String>,
}

struct IntrinsicResult {
    ownership: ResultOwnership,
    value: Obj,
}

#[derive(Debug)]
enum IntrinsicFailure {
    ArrayResource {
        allowed: u64,
        observed: u64,
    },
    MirrorResource {
        resource: &'static str,
        allowed: u64,
        observed: u64,
    },
    MacroLookupExhausted {
        operation: &'static str,
        resource: &'static str,
    },
    Refused(VmRefusal),
    NatMagnitudeLimit {
        allowed: u64,
        observed: u64,
    },
    FileReadResource(FileReadError),
    StringResource(strings::ResourceError),
    StringBytesResource {
        operation: &'static str,
        error: strings::ResourceError,
    },
}

impl From<VmRefusal> for IntrinsicFailure {
    fn from(refusal: VmRefusal) -> Self {
        Self::Refused(refusal)
    }
}

impl IntrinsicResult {
    fn owned(value: Obj) -> Self {
        Self {
            ownership: ResultOwnership::Owned,
            value,
        }
    }

    fn borrowed_promoted(value: Obj) -> Self {
        Self {
            ownership: ResultOwnership::Borrowed,
            value,
        }
    }

    fn raw_object(value: Obj) -> Self {
        Self {
            ownership: ResultOwnership::RawObject,
            value,
        }
    }

    fn scalar(value: Obj) -> Self {
        Self {
            ownership: ResultOwnership::Scalar,
            value,
        }
    }

    const fn ownership(&self) -> ResultOwnership {
        self.ownership
    }

    fn into_object(self) -> Obj {
        self.value
    }
}

enum Stop {
    Inconclusive(Inconclusive),
    InternalFault(InternalFault),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct HeartbeatContext {
    initial: u64,
    effective_limit: Option<u64>,
}

impl HeartbeatContext {
    fn snapshot(limit: HeartbeatLimit) -> Self {
        Self {
            initial: fln_rt::heartbeat::allocation_heartbeats(),
            effective_limit: limit.effective_limit(),
        }
    }

    fn exhaustion(self) -> Option<(u64, u64)> {
        let limit = self.effective_limit?;
        let current = fln_rt::heartbeat::allocation_heartbeats();
        let consumed = current.saturating_sub(self.initial);
        (consumed > limit).then_some((consumed, limit))
    }
}

/// Execute a validated program. Non-authoritative paths contain no object
/// result, so a caller cannot accidentally cache a half-run register.
pub fn execute(
    program: &ValidatedProgram,
    limits: ExecutionLimits,
    cancellation: Option<&dyn CancellationProbe>,
) -> Outcome<VmExit> {
    execute_with_context(
        program,
        limits,
        CommandExecutionContext::UNLIMITED,
        cancellation,
    )
}

/// Execute with an explicit command-scoped Reference heartbeat option.
///
/// The initial allocation counter is captured on entry, as `CoreM.toIO` does.
/// Only the two `checkSystem` instruction forms observe its saturating delta.
pub fn execute_with_heartbeat_limit(
    program: &ValidatedProgram,
    limits: ExecutionLimits,
    heartbeat_limit: HeartbeatLimit,
    cancellation: Option<&dyn CancellationProbe>,
) -> Outcome<VmExit> {
    execute_with_context(
        program,
        limits,
        CommandExecutionContext::new(heartbeat_limit),
        cancellation,
    )
}

/// Execute with one context captured from the command's observable options.
pub fn execute_with_context(
    program: &ValidatedProgram,
    limits: ExecutionLimits,
    context: CommandExecutionContext,
    cancellation: Option<&dyn CancellationProbe>,
) -> Outcome<VmExit> {
    execute_with_input(program, limits, context, None, cancellation)
}

/// [`execute_with_context`], with `input` in place of the host's standard input if it is given.
/// The program then reads nothing of the host's.
pub fn execute_with_input(
    program: &ValidatedProgram,
    limits: ExecutionLimits,
    context: CommandExecutionContext,
    input: Option<&[u8]>,
    cancellation: Option<&dyn CancellationProbe>,
) -> Outcome<VmExit> {
    finish_run(run(
        program,
        limits,
        (context, input),
        cancellation,
        None,
        None,
        None,
    ))
}

/// Maximum size of the input transcript supplied to a Reference program.
pub const MAX_REFERENCE_STDIN_BYTES: usize = MAX_FILE_READ_INPUT_BYTES;

/// Execute compiled Reference stream callbacks against supplied bytes.
/// The read cursor belongs to this run. Output callbacks still require a
/// matching bounded memory capture and never fall back to the host.
pub fn execute_with_reference_stdin(
    program: &ValidatedProgram,
    limits: ExecutionLimits,
    input: impl AsRef<[u8]>,
    cancellation: Option<&dyn CancellationProbe>,
) -> Outcome<VmExit> {
    let input = input.as_ref();
    if input.len() > MAX_REFERENCE_STDIN_BYTES {
        return Outcome::Inconclusive(
            Inconclusive::resource(ResourceUsage {
                reason: ResourceReason::Memory {
                    limit_bytes: MAX_REFERENCE_STDIN_BYTES as u64,
                },
                allowed: MAX_REFERENCE_STDIN_BYTES as u64,
                observed: input.len() as u64,
            })
            .with_progress("Reference stdin byte allowance"),
        );
    }
    let context = CommandExecutionContext::UNLIMITED.with_captured_reference_output();
    finish_run(run(
        program,
        limits,
        (context, Some(input)),
        cancellation,
        None,
        None,
        None,
    ))
}

/// Invoke an already validated function with owned input handles.
///
/// The bytecode's ordinary entry and canonical identity are unchanged. The
/// requested function must exist and receive exactly its declared arity.
/// Unique inputs are refused because this boundary carries no uniqueness
/// proof. No command-scoped host effect capability is installed.
pub fn execute_function(
    program: &ValidatedProgram,
    function: FunctionId,
    arguments: Vec<Obj>,
    limits: ExecutionLimits,
    cancellation: Option<&dyn CancellationProbe>,
) -> Outcome<VmExit> {
    execute_function_with_context(
        program,
        function,
        arguments,
        limits,
        CommandExecutionContext::UNLIMITED,
        cancellation,
    )
}

/// Invoke a validated function under an explicit command effect context.
///
/// The same arity and ownership checks as [`execute_function`] run before
/// the first instruction. Initialization and the selected call can therefore
/// share one execution budget and one bounded output capability.
pub fn execute_function_with_context(
    program: &ValidatedProgram,
    function: FunctionId,
    arguments: Vec<Obj>,
    limits: ExecutionLimits,
    context: CommandExecutionContext,
    cancellation: Option<&dyn CancellationProbe>,
) -> Outcome<VmExit> {
    finish_run(run(
        program,
        limits,
        (context, None),
        cancellation,
        None,
        Some((function, arguments)),
        None,
    ))
}

/// A validated program with the form the interpreter runs it in, for a caller that runs it often.
pub struct ReadyProgram {
    program: ValidatedProgram,
    fast: fast_loop::FastProgram,
    max_nat_magnitude_bytes: u64,
}

impl ReadyProgram {
    pub fn new(program: ValidatedProgram, limits: ExecutionLimits) -> Self {
        Self {
            fast: fast_loop::FastProgram::compile(&program, limits.max_nat_magnitude_bytes),
            max_nat_magnitude_bytes: limits.max_nat_magnitude_bytes,
            program,
        }
    }

    pub fn program(&self) -> &ValidatedProgram {
        &self.program
    }

    /// [`execute_function_with_context`] of this program, with the same checks and outcome.
    pub fn execute_function(
        &self,
        function: FunctionId,
        arguments: Vec<Obj>,
        limits: ExecutionLimits,
        context: CommandExecutionContext,
    ) -> Outcome<VmExit> {
        let fits = limits.max_nat_magnitude_bytes == self.max_nat_magnitude_bytes;
        finish_run(run_translated(
            (&self.program, fits.then_some(&self.fast)),
            limits,
            (context, None),
            None,
            None,
            Some((function, arguments)),
            None,
        ))
    }
}

/// Invoke a macro callable with an explicit, invocation-local lookup capability.
///
/// Lookup authority is borrowed only for this run. It is not available to
/// ordinary or cached execution, output callbacks, or an opaque MethodsRef.
pub fn execute_function_with_macro_lookup(
    program: &ValidatedProgram,
    function: FunctionId,
    arguments: Vec<Obj>,
    limits: ExecutionLimits,
    lookup: &dyn crate::macro_native::MacroLookup,
    cancellation: Option<&dyn CancellationProbe>,
) -> Outcome<VmExit> {
    finish_run(run(
        program,
        limits,
        (CommandExecutionContext::UNLIMITED, None),
        cancellation,
        None,
        Some((function, arguments)),
        Some(crate::macro_native::MacroMethods {
            lookup: Some(lookup),
            expansion: None,
        }),
    ))
}

/// Invoke a macro with explicit lookup and recursive-expansion capabilities.
/// Nested VM work is charged to this invocation's remaining instruction and
/// stack budgets. Neither capability is available through ordinary execution.
pub fn execute_function_with_macro_methods(
    program: &ValidatedProgram,
    function: FunctionId,
    arguments: Vec<Obj>,
    limits: ExecutionLimits,
    methods: crate::macro_native::MacroMethods<'_>,
    cancellation: Option<&dyn CancellationProbe>,
) -> Outcome<VmExit> {
    finish_run(run(
        program,
        limits,
        (CommandExecutionContext::UNLIMITED, None),
        cancellation,
        None,
        Some((function, arguments)),
        Some(methods),
    ))
}

/// Execute through bounded inline caches while preserving [`execute`] as the
/// uncached semantic path.
///
/// If canonical identity construction exceeds the FLBC codec's bounded
/// resource limits, this function records a fallback and runs uncached. Cache
/// acceleration can therefore disappear, but it cannot change a VM outcome.
pub fn execute_cached(
    program: &ValidatedProgram,
    limits: ExecutionLimits,
    cancellation: Option<&dyn CancellationProbe>,
    context: ExecutionCacheContext,
    caches: &mut InlineCaches,
) -> Outcome<VmExit> {
    execute_cached_with_heartbeat_limit(
        program,
        limits,
        HeartbeatLimit::UNLIMITED,
        cancellation,
        context,
        caches,
    )
}

/// Cached execution with the same explicit command-scoped heartbeat contract
/// as [`execute_with_heartbeat_limit`].
pub fn execute_cached_with_heartbeat_limit(
    program: &ValidatedProgram,
    limits: ExecutionLimits,
    heartbeat_limit: HeartbeatLimit,
    cancellation: Option<&dyn CancellationProbe>,
    context: ExecutionCacheContext,
    caches: &mut InlineCaches,
) -> Outcome<VmExit> {
    execute_cached_with_context(
        program,
        limits,
        CommandExecutionContext::new(heartbeat_limit),
        cancellation,
        context,
        caches,
    )
}

/// Cached execution with the same captured command context as
/// [`execute_with_context`].
pub fn execute_cached_with_context(
    program: &ValidatedProgram,
    limits: ExecutionLimits,
    command_context: CommandExecutionContext,
    cancellation: Option<&dyn CancellationProbe>,
    context: ExecutionCacheContext,
    caches: &mut InlineCaches,
) -> Outcome<VmExit> {
    if caches.is_disabled() {
        return execute_with_context(program, limits, command_context, cancellation);
    }
    let Some(namespace) = cache_namespace(program, context, caches.identity_limits) else {
        caches.record_identity_fallback();
        return execute_with_context(program, limits, command_context, cancellation);
    };
    caches.begin_namespace(namespace);
    finish_run(run(
        program,
        limits,
        (command_context, None),
        cancellation,
        Some(caches),
        None,
        None,
    ))
}

fn finish_run(result: Result<VmExit, Stop>) -> Outcome<VmExit> {
    match result {
        Ok(exit) => Outcome::Complete(exit),
        Err(Stop::Inconclusive(inconclusive)) => Outcome::Inconclusive(inconclusive),
        Err(Stop::InternalFault(fault)) => Outcome::InternalFault(fault),
    }
}

fn cache_namespace(
    program: &ValidatedProgram,
    context: ExecutionCacheContext,
    limits: CodecLimits,
) -> Option<CacheNamespace> {
    let canonical = encode_canonical(program, limits).ok()?;
    Some(CacheNamespace {
        program_root: hash(Domain::CacheKey, &canonical),
        schema_version: program.schema_version(),
        extern_contract_root: hash(
            Domain::CacheKey,
            format!(
                "{}\n{}",
                EXTERN_ROW_CONTRACT_ROOT,
                crate::macro_native::CONTRACT
            )
            .as_bytes(),
        ),
        environment_root: context.environment_root(),
        build_profile: context.build_profile(),
        mode: context.mode(),
    })
}

thread_local! {
    static LAST_RUN_FBIP_REUSES: Cell<u64> = const { Cell::new(0) };
}

static TOTAL_FBIP_REUSES: AtomicU64 = AtomicU64::new(0);

fn reset_last_run_fbip_reuses() {
    LAST_RUN_FBIP_REUSES.with(|cell| cell.set(0));
}

fn record_fbip_reuses(count: u64) {
    LAST_RUN_FBIP_REUSES.with(|cell| cell.set(cell.get().saturating_add(count)));
    TOTAL_FBIP_REUSES.fetch_add(count, Ordering::Relaxed);
}

/// Number of real Perceus FBIP in-place constructor cell reuses performed
/// during the most recent Golem execution on the current thread.
pub fn last_run_fbip_reuses() -> u64 {
    LAST_RUN_FBIP_REUSES.with(Cell::get)
}

/// Cumulative count of real Perceus FBIP in-place constructor cell reuses
/// across all Golem executions in the current process.
pub fn total_fbip_reuses() -> u64 {
    TOTAL_FBIP_REUSES.load(Ordering::Relaxed)
}

fn run(
    program: &ValidatedProgram,
    limits: ExecutionLimits,
    context: (CommandExecutionContext, Option<&[u8]>),
    cancellation: Option<&dyn CancellationProbe>,
    inline_caches: Option<&mut InlineCaches>,
    invocation: Option<(FunctionId, Vec<Obj>)>,
    macro_methods: Option<crate::macro_native::MacroMethods<'_>>,
) -> Result<VmExit, Stop> {
    run_translated(
        (program, None),
        limits,
        context,
        cancellation,
        inline_caches,
        invocation,
        macro_methods,
    )
}

/// [`run`], for a caller that may have the fast loop's form of the program already.
fn run_translated(
    (program, translated): (&ValidatedProgram, Option<&fast_loop::FastProgram>),
    limits: ExecutionLimits,
    (command_context, stdin): (CommandExecutionContext, Option<&[u8]>),
    cancellation: Option<&dyn CancellationProbe>,
    mut inline_caches: Option<&mut InlineCaches>,
    invocation: Option<(FunctionId, Vec<Obj>)>,
    macro_methods: Option<crate::macro_native::MacroMethods<'_>>,
) -> Result<VmExit, Stop> {
    reset_last_run_fbip_reuses();
    let _initializing_guard = InitializingPhaseGuard::enter(command_context.initializing);
    let mut stdin = stdin.map(CapturedStdin::new);
    let outputs = command_context.captured_reference_output.then(|| {
        [Obj::stdio_stdout(), Obj::stdio_stderr()].map(|stream| CapturedOutputStream::new(stream?))
    });
    let heartbeat_context = HeartbeatContext::snapshot(command_context.heartbeat_limit());
    if limits.max_stack_depth < 1 {
        return Err(stack_exhausted(limits.max_stack_depth, 1, "entry frame"));
    }
    let (entry_id, arguments) = invocation.unwrap_or_else(|| (program.entry(), Vec::new()));
    let refuse_entry = |reason| VmExit::Refused {
        refusal: VmRefusal::CallableEntry {
            function: entry_id,
            reason,
        },
        usage: usage(0, 0),
    };
    let Some(entry) = program.function(entry_id) else {
        return Ok(refuse_entry(
            "function is absent from the validated program",
        ));
    };
    if arguments.len() != usize::from(entry.arity) {
        return Ok(refuse_entry(
            "argument count differs from the function signature",
        ));
    }
    for (argument, ownership) in arguments.iter().zip(&entry.parameter_ownership) {
        if *ownership == ArgumentOwnership::Unique {
            return Ok(refuse_entry(
                "unique arguments require an internal ownership witness",
            ));
        }
        if *ownership == ArgumentOwnership::Scalar && !argument.is_scalar() {
            return Ok(refuse_entry("scalar parameter received a heap object"));
        }
    }
    let mut entry_registers = empty_registers(entry.register_count);
    for (slot, argument) in entry_registers.iter_mut().zip(arguments) {
        *slot = Some(argument);
    }
    let mut stack = vec![Frame {
        function: entry.id,
        pc: 0,
        registers: entry_registers,
        return_to: None,
        pending_tail_return: None,
    }];
    let mut steps = 0u64;
    let mut peak_stack_depth = 1u64;
    // Run-local direct-indexed cache of validated per-(function, pc) intrinsic
    // resolution + prehashed cache keys. Immutable for the lifetime of `program`;
    // preserves exact InlineCacheStats when `inline_caches` is enabled and gives
    // O(1) resolution when uncached.
    let mut site_intrinsics: Vec<Vec<Option<ResolvedSiteIntrinsic>>> = Vec::new();
    // Bounded pool of recycled frame register buffers for non-tail calls so
    // deep recursive workloads avoid heap allocation per call frame.
    let mut register_pool: Vec<Vec<Option<Obj>>> = Vec::new();
    // Cached reference to the active frame's `Function`, avoiding repeated
    // `program.function(...)` lookups across instructions inside tight loops.
    let mut cached_func_id = entry.id;
    let mut cached_func = entry;
    // Compact 16-byte decoded bytecode + flat register stack + Perceus FBIP
    // reset/reuse fast loop for uncached, non-cancelled executions (all normal
    // `#eval` and direct Golem runs). Delegates cleanly on any slow opcode.
    let own_translation;
    let fast_program = if inline_caches.is_some() || cancellation.is_some() {
        None
    } else if translated.is_some() {
        translated
    } else {
        own_translation = fast_loop::FastProgram::compile(program, limits.max_nat_magnitude_bytes);
        Some(&own_translation)
    };
    let mut fast_state = fast_loop::FastState::new();

    loop {
        if let Some(fast) = fast_program
            && let Some(top) = stack.last()
            && top.pending_tail_return.is_none()
            && fast.is_fast_op(top.function, top.pc)
        {
            match fast_loop::run_fast_segment(
                fast,
                &mut fast_state,
                &mut stack,
                &mut register_pool,
                &mut steps,
                &mut peak_stack_depth,
                limits,
            ) {
                fast_loop::FastOutcome::Returned(value) => {
                    return Ok(VmExit::Returned(CompletedExecution {
                        value,
                        usage: usage(steps, peak_stack_depth),
                    }));
                }
                fast_loop::FastOutcome::Continue => continue,
                fast_loop::FastOutcome::Stop(stop) => return Err(stop),
                fast_loop::FastOutcome::Exit(exit) => return Ok(exit),
                fast_loop::FastOutcome::FallbackToSlow => {}
            }
        }
        let frame = stack.last().ok_or_else(|| {
            Stop::InternalFault(InternalFault::new(
                "FLBC-FRAME-STACK",
                "execution stack became empty without an entry return",
            ))
        })?;
        let frame_function = frame.function;
        let frame_pc = frame.pc;
        let function = if frame_function == cached_func_id {
            cached_func
        } else {
            let resolved = program.function(frame_function).ok_or_else(|| {
                Stop::InternalFault(InternalFault::new(
                    "FLBC-VALIDATED-TARGET",
                    format!(
                        "validated function {} disappeared during execution",
                        frame_function.get()
                    ),
                ))
            })?;
            cached_func_id = frame_function;
            cached_func = resolved;
            resolved
        };
        let instruction = function.code.get(frame_pc).ok_or_else(|| {
            Stop::InternalFault(InternalFault::new(
                "FLBC-VALIDATED-PC",
                format!(
                    "function {} reached invalid pc {}",
                    frame_function.get(),
                    frame_pc
                ),
            ))
        })?;
        let pending_return;
        let instruction = match frame.pending_tail_return {
            Some(src) => {
                pending_return = Instruction::Return { src };
                &pending_return
            }
            None => instruction,
        };
        let cache_site = CacheSite {
            function: frame_function,
            pc: frame_pc,
        };
        let location = StepLocation {
            function: frame_function,
            pc: frame_pc,
        };

        let is_check_system = matches!(
            instruction,
            Instruction::CheckSystem { .. } | Instruction::CheckSystemValue { .. }
        );
        let dynamic_check_system_module = if is_check_system {
            if let Instruction::CheckSystemValue { module_name } = instruction {
                Some(string_value(
                    register(frame, *module_name)?,
                    "Lean.Core.checkSystem",
                    0,
                ))
            } else {
                None
            }
        } else {
            None
        };
        let check_system_location = if is_check_system {
            match (instruction, &dynamic_check_system_module) {
                (Instruction::CheckSystem { module_name }, _)
                | (Instruction::CheckSystemValue { .. }, Some(Ok(module_name))) => {
                    Some(CheckSystemLocation {
                        step: location,
                        module_name,
                    })
                }
                _ => None,
            }
        } else {
            None
        };
        if let Some(probe) = cancellation
            && probe.is_cancelled()
        {
            let poll_location = check_system_location
                .map(|context| context.to_string())
                .unwrap_or_else(|| location.to_string());
            return Err(Stop::Inconclusive(
                Inconclusive::cancelled(&poll_location).with_progress(&poll_location),
            ));
        }
        if is_check_system
            && let Some(check_location) = check_system_location
            && let Some((consumed, limit)) = heartbeat_context.exhaustion()
        {
            return Err(heartbeat_exhausted(
                consumed,
                limit,
                &check_location.to_string(),
            ));
        }
        let observed_steps = steps.checked_add(1).ok_or_else(|| {
            Stop::InternalFault(InternalFault::new(
                "FLBC-RESOURCE-ACCOUNTING",
                "step counter overflowed",
            ))
        })?;
        if observed_steps > limits.max_steps {
            return Err(execution_steps_exhausted(
                limits.max_steps,
                observed_steps,
                &location.to_string(),
            ));
        }
        steps = observed_steps;

        // Share all argument/closure checks with ordinary calls. Only the
        // final dispatch differs; no tail form may bypass a checked contract.
        let tail = matches!(
            instruction,
            Instruction::TailCall { .. } | Instruction::TailApply { .. }
        );
        match *instruction {
            Instruction::Nat { dst, value } => {
                let value = usize::try_from(value).map_err(|_| {
                    Stop::InternalFault(InternalFault::new(
                        "FLBC-VALIDATED-NAT",
                        "validated Nat constant does not fit the certified target",
                    ))
                })?;
                let frame = current_frame_mut(&mut stack)?;
                set_register(frame, dst, Obj::mk_nat(value))?;
                advance(frame)?;
            }
            Instruction::NatBig { dst, ref limbs_le } => {
                let observed = u64::try_from(limbs_le.len())
                    .unwrap_or(u64::MAX)
                    .saturating_mul(8);
                let allowed = limits.max_nat_magnitude_bytes.min(
                    u64::try_from(MAX_LIMBS)
                        .unwrap_or(u64::MAX)
                        .saturating_mul(8),
                );
                if observed > allowed {
                    return Err(nat_magnitude_exhausted(
                        allowed,
                        observed,
                        &location.to_string(),
                    ));
                }
                let frame = current_frame_mut(&mut stack)?;
                set_register(frame, dst, Obj::mk_mpz(limbs_le, false))?;
                advance(frame)?;
            }
            Instruction::String { dst, ref value } => {
                let frame = current_frame_mut(&mut stack)?;
                set_register(frame, dst, Obj::mk_string(value))?;
                advance(frame)?;
            }
            Instruction::Copy { dst, src } => {
                let frame = current_frame_mut(&mut stack)?;
                let value = clone_register(frame, src)?;
                set_register(frame, dst, value)?;
                advance(frame)?;
            }
            Instruction::Move { dst, src } => {
                let frame = current_frame_mut(&mut stack)?;
                if dst != src {
                    let value = take_register(frame, src)?;
                    set_register(frame, dst, value)?;
                }
                advance(frame)?;
            }
            Instruction::Drop { src } => {
                let frame = current_frame_mut(&mut stack)?;
                drop(take_register(frame, src)?);
                advance(frame)?;
            }
            Instruction::Ctor {
                dst,
                tag,
                ref fields,
                ref scalar_bytes,
            } => {
                let values = clone_registers(current_frame(&stack)?, fields.iter().copied())?;
                set_register(
                    current_frame_mut(&mut stack)?,
                    dst,
                    Obj::mk_ctor(tag, values, scalar_bytes),
                )?;
                advance(current_frame_mut(&mut stack)?)?;
            }
            Instruction::CtorPacked {
                dst,
                tag,
                ref fields,
                ref scalar_bytes,
                ref scalars,
            } => {
                let mut bytes = scalar_bytes.clone();
                for (argument, scalar) in scalars.iter().enumerate() {
                    let value = register(current_frame(&stack)?, scalar.value)?;
                    if let Err(refusal) = packed_constructors::write_scalar(
                        &mut bytes,
                        fields.len(),
                        scalar.offset,
                        scalar.kind,
                        value,
                        argument,
                    ) {
                        return Ok(VmExit::Refused {
                            refusal,
                            usage: usage(steps, peak_stack_depth),
                        });
                    }
                }
                // Populate a fresh scalar payload before the constructor can
                // escape. Existing objects and aliases are never mutated.
                let values = clone_registers(current_frame(&stack)?, fields.iter().copied())?;
                set_register(
                    current_frame_mut(&mut stack)?,
                    dst,
                    Obj::mk_ctor(tag, values, &bytes),
                )?;
                advance(current_frame_mut(&mut stack)?)?;
            }
            Instruction::CtorScalar {
                dst,
                src,
                offset,
                kind,
            } => {
                let value = register(current_frame(&stack)?, src)?;
                let projected = match packed_constructors::project(value, offset, kind) {
                    Ok(value) => value,
                    Err(refusal) => {
                        return Ok(VmExit::Refused {
                            refusal,
                            usage: usage(steps, peak_stack_depth),
                        });
                    }
                };
                // Complete the scalar copy before replacing a possibly
                // identical source register and releasing its constructor.
                set_register(current_frame_mut(&mut stack)?, dst, projected)?;
                advance(current_frame_mut(&mut stack)?)?;
            }
            Instruction::CtorTest {
                dst,
                src,
                expected_tag,
                expected_fields,
            } => {
                let matches = {
                    let value = register(current_frame(&stack)?, src)?;
                    value_kind(value) == ValueKind::Ctor(expected_tag)
                        && u16::from(value.header().other) == expected_fields
                };
                set_register(
                    current_frame_mut(&mut stack)?,
                    dst,
                    Obj::mk_nat(usize::from(matches)),
                )?;
                advance(current_frame_mut(&mut stack)?)?;
            }
            Instruction::CtorLayoutTest {
                dst,
                src,
                expected_tag,
                expected_fields,
                expected_scalar_bytes,
            } => {
                let matches = {
                    let value = register(current_frame(&stack)?, src)?;
                    let word = std::mem::size_of::<usize>();
                    let expected_bytes = (word
                        + usize::from(expected_fields) * word
                        + usize::from(expected_scalar_bytes))
                    .div_ceil(word)
                        * word;
                    value_kind(value) == ValueKind::Ctor(expected_tag)
                        && u16::from(value.header().other) == expected_fields
                        && value.byte_size() == expected_bytes
                };
                set_register(
                    current_frame_mut(&mut stack)?,
                    dst,
                    Obj::mk_nat(usize::from(matches)),
                )?;
                advance(current_frame_mut(&mut stack)?)?;
            }
            Instruction::CtorShapeTest {
                dst,
                src,
                expected_fields,
                expected_scalar_bytes,
            } => {
                let matches = {
                    let value = register(current_frame(&stack)?, src)?;
                    let word = std::mem::size_of::<usize>();
                    let expected_bytes = (word
                        + usize::from(expected_fields) * word
                        + usize::from(expected_scalar_bytes))
                    .div_ceil(word)
                        * word;
                    matches!(value_kind(value), ValueKind::Ctor(_))
                        && u16::from(value.header().other) == expected_fields
                        && value.byte_size() == expected_bytes
                };
                set_register(
                    current_frame_mut(&mut stack)?,
                    dst,
                    Obj::mk_nat(usize::from(matches)),
                )?;
                advance(current_frame_mut(&mut stack)?)?;
            }
            Instruction::ScalarTagTest {
                dst,
                src,
                expected_tag,
            } => {
                let matches = {
                    let value = register(current_frame(&stack)?, src)?;
                    value.is_scalar() && value.unbox() as u64 == expected_tag
                };
                set_register(
                    current_frame_mut(&mut stack)?,
                    dst,
                    Obj::mk_nat(usize::from(matches)),
                )?;
                advance(current_frame_mut(&mut stack)?)?;
            }
            Instruction::CtorField {
                dst,
                src,
                expected_tag,
                expected_fields,
                field,
            } => {
                let projected = {
                    let value = register(current_frame(&stack)?, src)?;
                    let actual = value_kind(value);
                    let ValueKind::Ctor(actual_tag) = actual else {
                        return Ok(VmExit::Refused {
                            refusal: VmRefusal::ConstructorProjectionTag {
                                expected: expected_tag,
                                actual,
                            },
                            usage: usage(steps, peak_stack_depth),
                        });
                    };
                    let actual_fields = usize::from(value.header().other);
                    let cache_key = CtorCacheKey {
                        site: cache_site,
                        actual_tag,
                        actual_fields,
                    };
                    let cache_hit = inline_caches
                        .as_deref_mut()
                        .is_some_and(|caches| caches.ctor_hit(cache_key));
                    let expected_fields = usize::from(expected_fields);
                    if !cache_hit {
                        if actual_tag != expected_tag {
                            return Ok(VmExit::Refused {
                                refusal: VmRefusal::ConstructorProjectionTag {
                                    expected: expected_tag,
                                    actual,
                                },
                                usage: usage(steps, peak_stack_depth),
                            });
                        }
                        if actual_fields != expected_fields {
                            return Ok(VmExit::Refused {
                                refusal: VmRefusal::ConstructorProjectionShape {
                                    expected_fields,
                                    actual_fields,
                                },
                                usage: usage(steps, peak_stack_depth),
                            });
                        }
                        if let Some(caches) = inline_caches.as_deref_mut() {
                            caches.record_ctor(cache_key);
                        }
                    }
                    let Some(projected) = value.try_ctor_child(usize::from(field)) else {
                        return Ok(VmExit::Refused {
                            refusal: VmRefusal::InvalidCtorObject,
                            usage: usage(steps, peak_stack_depth),
                        });
                    };
                    projected
                };
                set_register(current_frame_mut(&mut stack)?, dst, projected)?;
                advance(current_frame_mut(&mut stack)?)?;
            }
            Instruction::CtorFieldDynamic { dst, src, field } => {
                let projected = {
                    let value = register(current_frame(&stack)?, src)?;
                    let actual = value_kind(value);
                    if !matches!(actual, ValueKind::Ctor(_)) {
                        return Ok(VmExit::Refused {
                            refusal: VmRefusal::TypeMismatch {
                                operation: "constructor object projection",
                                argument: 0,
                                expected: "constructor",
                                actual,
                            },
                            usage: usage(steps, peak_stack_depth),
                        });
                    }
                    let actual_fields = usize::from(value.header().other);
                    let field = usize::from(field);
                    if field >= actual_fields {
                        return Ok(VmExit::Refused {
                            refusal: VmRefusal::ConstructorProjectionIndex {
                                field,
                                actual_fields,
                            },
                            usage: usage(steps, peak_stack_depth),
                        });
                    }
                    let Some(projected) = value.try_ctor_child(field) else {
                        return Ok(VmExit::Refused {
                            refusal: VmRefusal::InvalidCtorObject,
                            usage: usage(steps, peak_stack_depth),
                        });
                    };
                    projected
                };
                // Retain the child before replacing dst: dst may also be src,
                // in which case replacement releases the parent constructor.
                set_register(current_frame_mut(&mut stack)?, dst, projected)?;
                advance(current_frame_mut(&mut stack)?)?;
            }
            Instruction::Array { dst, ref items } => {
                let values = clone_registers(current_frame(&stack)?, items.iter().copied())?;
                set_register(current_frame_mut(&mut stack)?, dst, Obj::mk_array(values))?;
                advance(current_frame_mut(&mut stack)?)?;
            }
            Instruction::Intrinsic {
                dst,
                ref row,
                ref args,
                ref argument_ownership,
                result_ownership,
            } => {
                let func_idx = usize::try_from(frame_function.get()).ok();
                let cached_site = func_idx
                    .and_then(|idx| site_intrinsics.get(idx))
                    .and_then(|pcs| pcs.get(frame_pc))
                    .and_then(|entry| *entry);
                let plan = if let Some(resolved) = cached_site {
                    if let Some(caches) = inline_caches.as_deref_mut() {
                        match caches.intrinsic_hit_prehashed(
                            cache_site,
                            row,
                            resolved.plan.row,
                            argument_ownership.len(),
                            resolved.argument_ownership_hash,
                            result_ownership,
                            resolved.slot_hash,
                        ) {
                            Some(plan) => plan,
                            None => {
                                caches.record_intrinsic(
                                    IntrinsicCacheKey::from_prehashed(
                                        cache_site,
                                        resolved.plan.row,
                                        argument_ownership.len(),
                                        resolved.argument_ownership_hash,
                                        result_ownership,
                                        resolved.slot_hash,
                                    ),
                                    resolved.plan,
                                );
                                resolved.plan
                            }
                        }
                    } else {
                        resolved.plan
                    }
                } else {
                    let cached_plan = inline_caches.as_deref_mut().and_then(|caches| {
                        caches.intrinsic_hit(cache_site, row, argument_ownership, result_ownership)
                    });
                    let plan = match cached_plan {
                        Some(plan) => plan,
                        None => {
                            let plan = match resolve_intrinsic_plan(
                                row,
                                argument_ownership,
                                result_ownership,
                            ) {
                                Ok(plan) => plan,
                                Err(refusal) => {
                                    return Ok(VmExit::Refused {
                                        refusal,
                                        usage: usage(steps, peak_stack_depth),
                                    });
                                }
                            };
                            if let Some(caches) = inline_caches.as_deref_mut() {
                                caches.record_intrinsic(
                                    IntrinsicCacheKey::new(
                                        cache_site,
                                        plan.row,
                                        argument_ownership,
                                        result_ownership,
                                    ),
                                    plan,
                                );
                            }
                            plan
                        }
                    };
                    if let Some(idx) = func_idx {
                        if site_intrinsics.len() < program.functions().len() {
                            site_intrinsics.resize_with(program.functions().len(), Vec::new);
                        }
                        let pcs = &mut site_intrinsics[idx];
                        if pcs.len() < function.code.len() {
                            pcs.resize(function.code.len(), None);
                        }
                        let argument_ownership_hash = ownership_hash(argument_ownership);
                        let slot_hash = intrinsic_slot_hash_with_ownership(
                            cache_site,
                            plan.row,
                            argument_ownership.len(),
                            argument_ownership_hash,
                            result_ownership,
                        );
                        pcs[frame_pc] = Some(ResolvedSiteIntrinsic {
                            plan,
                            argument_ownership_hash,
                            slot_hash,
                        });
                    }
                    plan
                };
                // Zero-allocation tagged-scalar fast path for hot Nat arithmetic
                // and comparison intrinsics. Falls through untouched on any
                // non-scalar, bignum overflow, magnitude-limit boundary, missing
                // register, double-consume aliasing, or ownership mismatch.
                {
                    let frame = current_frame_mut(&mut stack)?;
                    if try_fast_scalar_nat_intrinsic(
                        frame,
                        dst,
                        plan.implementation,
                        args,
                        argument_ownership,
                        result_ownership,
                        limits.max_nat_magnitude_bytes,
                    ) {
                        advance(frame)?;
                        continue;
                    }
                }
                let values = transfer_intrinsic_arguments(
                    current_frame_mut(&mut stack)?,
                    args,
                    argument_ownership,
                )?;
                if plan.implementation == IntrinsicImplementation::ThunkGet {
                    let thunk = match delayed_thunk_operand(values) {
                        Ok(thunk) => thunk,
                        Err(refusal) => {
                            return Ok(VmExit::Refused {
                                refusal,
                                usage: usage(steps, peak_stack_depth),
                            });
                        }
                    };
                    if let Some(value) = thunk.evaluated_thunk_value() {
                        let value = match finish_intrinsic_result(
                            plan.row,
                            result_ownership,
                            IntrinsicResult::owned(value),
                        ) {
                            Ok(value) => value,
                            Err(refusal) => {
                                return Ok(VmExit::Refused {
                                    refusal,
                                    usage: usage(steps, peak_stack_depth),
                                });
                            }
                        };
                        set_register(current_frame_mut(&mut stack)?, dst, value)?;
                        advance(current_frame_mut(&mut stack)?)?;
                    } else {
                        let closure = match thunk.claim_thunk_closure() {
                            Some(closure) => closure,
                            None => {
                                return Ok(VmExit::Refused {
                                    refusal: VmRefusal::ThunkForceInFlight,
                                    usage: usage(steps, peak_stack_depth),
                                });
                            }
                        };
                        if closure.is_callable_native_closure() {
                            let value = match execute_native_closure_apply(
                                program,
                                &closure,
                                vec![Obj::mk_nat(0)],
                                limits,
                                stack.len() as u64,
                                command_context,
                                cancellation,
                                &mut steps,
                                &mut peak_stack_depth,
                            )? {
                                Ok(value) => value,
                                Err(refusal) => {
                                    return Ok(VmExit::Refused {
                                        refusal,
                                        usage: usage(steps, peak_stack_depth),
                                    });
                                }
                            };
                            let value = match finish_intrinsic_result(
                                plan.row,
                                result_ownership,
                                IntrinsicResult::owned(value),
                            ) {
                                Ok(value) => value,
                                Err(refusal) => {
                                    return Ok(VmExit::Refused {
                                        refusal,
                                        usage: usage(steps, peak_stack_depth),
                                    });
                                }
                            };
                            cache_thunk_value(&thunk, &value)?;
                            set_register(current_frame_mut(&mut stack)?, dst, value)?;
                            advance(current_frame_mut(&mut stack)?)?;
                            continue;
                        }
                        match prepare_thunk_apply(program, &closure) {
                            Ok(PreparedApply::Partial { function, captures }) => {
                                let value = make_golem_closure(program, function, captures)?;
                                let value = match finish_intrinsic_result(
                                    plan.row,
                                    result_ownership,
                                    IntrinsicResult::owned(value),
                                ) {
                                    Ok(value) => value,
                                    Err(refusal) => {
                                        return Ok(VmExit::Refused {
                                            refusal,
                                            usage: usage(steps, peak_stack_depth),
                                        });
                                    }
                                };
                                cache_thunk_value(&thunk, &value)?;
                                set_register(current_frame_mut(&mut stack)?, dst, value)?;
                                advance(current_frame_mut(&mut stack)?)?;
                            }
                            Ok(PreparedApply::Call {
                                function,
                                args,
                                remainder,
                                remainder_ownership: _,
                            }) => {
                                if !remainder.is_empty() {
                                    return Err(Stop::InternalFault(InternalFault::new(
                                        "FLBC-THUNK-APPLY",
                                        "one Unit argument over-applied a validated closure",
                                    )));
                                }
                                advance(current_frame_mut(&mut stack)?)?;
                                let next_depth = push_call(
                                    program,
                                    &mut stack,
                                    function,
                                    args,
                                    ReturnTo::CompleteThunk {
                                        destination: dst,
                                        thunk,
                                        result_ownership,
                                    },
                                    limits.max_stack_depth,
                                    location,
                                )?;
                                peak_stack_depth = peak_stack_depth.max(next_depth);
                            }
                            Err(refusal) => {
                                return Ok(VmExit::Refused {
                                    refusal,
                                    usage: usage(steps, peak_stack_depth),
                                });
                            }
                        }
                    }
                } else if let IntrinsicImplementation::ExprTraversal(intrinsic) =
                    plan.implementation
                {
                    match expr_traversal::start(program, intrinsic, plan.row, values) {
                        Ok(expr_traversal::Step::Complete(value)) => {
                            let value = match finish_intrinsic_result(
                                plan.row,
                                result_ownership,
                                IntrinsicResult::owned(value),
                            ) {
                                Ok(value) => value,
                                Err(refusal) => {
                                    return Ok(VmExit::Refused {
                                        refusal,
                                        usage: usage(steps, peak_stack_depth),
                                    });
                                }
                            };
                            set_register(current_frame_mut(&mut stack)?, dst, value)?;
                            advance(current_frame_mut(&mut stack)?)?;
                        }
                        Ok(expr_traversal::Step::Call {
                            function,
                            args,
                            state,
                        }) => {
                            advance(current_frame_mut(&mut stack)?)?;
                            let next_depth = push_call(
                                program,
                                &mut stack,
                                function,
                                args,
                                ReturnTo::CompleteExprTraversal {
                                    destination: dst,
                                    state,
                                    row: plan.row,
                                    result_ownership,
                                },
                                limits.max_stack_depth,
                                location,
                            )?;
                            peak_stack_depth = peak_stack_depth.max(next_depth);
                        }
                        Err(expr_traversal::Failure::Refused(refusal)) => {
                            return Ok(VmExit::Refused {
                                refusal,
                                usage: usage(steps, peak_stack_depth),
                            });
                        }
                        Err(expr_traversal::Failure::Resource {
                            resource,
                            allowed,
                            observed,
                        }) => {
                            return Err(mirror_resource_exhausted(resource, allowed, observed));
                        }
                    }
                } else if let IntrinsicImplementation::StringTraversal(intrinsic) =
                    plan.implementation
                {
                    match string_fold::start(
                        program,
                        intrinsic,
                        plan.row,
                        values,
                        limits.max_nat_magnitude_bytes,
                    ) {
                        Ok(string_fold::Step::Complete(value)) => {
                            let value = match finish_intrinsic_result(
                                plan.row,
                                result_ownership,
                                IntrinsicResult::owned(value),
                            ) {
                                Ok(value) => value,
                                Err(refusal) => {
                                    return Ok(VmExit::Refused {
                                        refusal,
                                        usage: usage(steps, peak_stack_depth),
                                    });
                                }
                            };
                            set_register(current_frame_mut(&mut stack)?, dst, value)?;
                            advance(current_frame_mut(&mut stack)?)?;
                        }
                        Ok(string_fold::Step::Call {
                            function,
                            args,
                            state,
                        }) => {
                            advance(current_frame_mut(&mut stack)?)?;
                            let next_depth = push_call(
                                program,
                                &mut stack,
                                function,
                                args,
                                ReturnTo::CompleteStringFold {
                                    destination: dst,
                                    state,
                                    row: plan.row,
                                    result_ownership,
                                },
                                limits.max_stack_depth,
                                location,
                            )?;
                            peak_stack_depth = peak_stack_depth.max(next_depth);
                        }
                        Err(string_fold::Failure::Refused(
                            refusal @ VmRefusal::NativeStdoutCapture { .. },
                        )) => {
                            return stdio_apply_failure(refusal, steps, peak_stack_depth);
                        }
                        Err(string_fold::Failure::Refused(refusal)) => {
                            return Ok(VmExit::Refused {
                                refusal,
                                usage: usage(steps, peak_stack_depth),
                            });
                        }
                        Err(string_fold::Failure::NatMagnitudeLimit { allowed, observed }) => {
                            return Err(nat_magnitude_exhausted(
                                allowed,
                                observed,
                                &location.to_string(),
                            ));
                        }
                    }
                } else if plan.implementation.is_managerless_task()
                    || plan.implementation == IntrinsicImplementation::DbgTrace
                {
                    let application = match closure_intrinsic_application(
                        program,
                        plan.implementation,
                        plan.row,
                        values,
                    ) {
                        Ok(application) => application,
                        Err(refusal) => {
                            return Ok(VmExit::Refused {
                                refusal,
                                usage: usage(steps, peak_stack_depth),
                            });
                        }
                    };
                    match prepare_internal_apply_many(
                        program,
                        &application.closure,
                        application.arguments,
                        application.argument_ownership,
                    ) {
                        Ok(PreparedApply::Partial { function, captures }) => {
                            if let Some(message) = &application.trace {
                                fln_rt::diagnostics::trace_message(message.as_bytes());
                                if let Some(error) = fln_rt::obj::StdoutCapture::current_error() {
                                    return stdio_apply_failure(
                                        VmRefusal::NativeStdoutCapture { error },
                                        steps,
                                        peak_stack_depth,
                                    );
                                }
                            }
                            let value = make_golem_closure(program, function, captures)?;
                            let value =
                                match complete_intrinsic_application(application.completion, value)
                                {
                                    Ok(value) => value,
                                    Err(refusal) => {
                                        return Ok(VmExit::Refused {
                                            refusal,
                                            usage: usage(steps, peak_stack_depth),
                                        });
                                    }
                                };
                            let value = match finish_intrinsic_result(
                                application.row,
                                result_ownership,
                                value,
                            ) {
                                Ok(value) => value,
                                Err(refusal) => {
                                    return Ok(VmExit::Refused {
                                        refusal,
                                        usage: usage(steps, peak_stack_depth),
                                    });
                                }
                            };
                            set_register(current_frame_mut(&mut stack)?, dst, value)?;
                            advance(current_frame_mut(&mut stack)?)?;
                        }
                        Ok(PreparedApply::Call {
                            function,
                            args,
                            remainder,
                            remainder_ownership: _,
                        }) => {
                            if !remainder.is_empty() {
                                return Err(Stop::InternalFault(InternalFault::new(
                                    "FLBC-INTRINSIC-APPLY",
                                    "intrinsic arguments over-applied a validated closure",
                                )));
                            }
                            if let Some(message) = &application.trace {
                                fln_rt::diagnostics::trace_message(message.as_bytes());
                                if let Some(error) = fln_rt::obj::StdoutCapture::current_error() {
                                    return stdio_apply_failure(
                                        VmRefusal::NativeStdoutCapture { error },
                                        steps,
                                        peak_stack_depth,
                                    );
                                }
                            }
                            advance(current_frame_mut(&mut stack)?)?;
                            let next_depth = push_call(
                                program,
                                &mut stack,
                                function,
                                args,
                                ReturnTo::CompleteIntrinsicApplication {
                                    destination: dst,
                                    completion: application.completion,
                                    row: application.row,
                                    result_ownership,
                                },
                                limits.max_stack_depth,
                                location,
                            )?;
                            peak_stack_depth = peak_stack_depth.max(next_depth);
                        }
                        Err(refusal) => {
                            return Ok(VmExit::Refused {
                                refusal,
                                usage: usage(steps, peak_stack_depth),
                            });
                        }
                    }
                } else {
                    let invoked = match plan.implementation {
                        IntrinsicImplementation::NatPowMod => {
                            let poll_location = location.to_string();
                            let result = nat_pow_mod::invoke(
                                plan.row,
                                &values,
                                limits.max_nat_magnitude_bytes,
                                || {
                                    if cancellation.is_some_and(CancellationProbe::is_cancelled) {
                                        return Err(Stop::Inconclusive(
                                            Inconclusive::cancelled(&poll_location)
                                                .with_progress(&poll_location),
                                        ));
                                    }
                                    let observed = steps.checked_add(1).ok_or_else(|| {
                                        Stop::InternalFault(InternalFault::new(
                                            "FLBC-RESOURCE-ACCOUNTING",
                                            "step counter overflowed",
                                        ))
                                    })?;
                                    if observed > limits.max_steps {
                                        return Err(execution_steps_exhausted(
                                            limits.max_steps,
                                            observed,
                                            &poll_location,
                                        ));
                                    }
                                    steps = observed;
                                    Ok(())
                                },
                            );
                            match result {
                                Ok(value) => Ok(value),
                                Err(nat_pow_mod::Failure::Intrinsic(failure)) => Err(failure),
                                Err(nat_pow_mod::Failure::Stopped(stop)) => return Err(stop),
                            }
                        }
                        IntrinsicImplementation::MacroNative(
                            macro_native::Intrinsic::ExpandMacro,
                        ) if macro_methods.is_some_and(|methods| methods.expansion.is_some()) => {
                            let [input, context, state] = values.as_slice() else {
                                return Ok(VmExit::Refused {
                                    refusal: VmRefusal::IntrinsicArity {
                                        row: plan.row.to_owned(),
                                        expected: 3,
                                        actual: values.len(),
                                    },
                                    usage: usage(steps, peak_stack_depth),
                                });
                            };
                            let mut remaining = limits;
                            remaining.max_steps = limits.max_steps.saturating_sub(steps);
                            remaining.max_stack_depth =
                                limits.max_stack_depth.saturating_sub(stack.len() as u64);
                            let expansion = macro_methods
                                .and_then(|methods| methods.expansion)
                                .expect("guarded macro expansion capability");
                            let nested = expansion.expand_macro(
                                input,
                                context,
                                state,
                                remaining,
                                cancellation,
                            );
                            if nested.usage.steps > remaining.max_steps
                                || nested.usage.peak_stack_depth > remaining.max_stack_depth
                                || nested.usage.system_polls != nested.usage.steps
                            {
                                return Err(Stop::InternalFault(InternalFault::new(
                                    "FLBC-MACRO-CALLBACK-USAGE",
                                    "macro callback reported work outside its supplied VM budget",
                                )));
                            }
                            steps += nested.usage.steps;
                            peak_stack_depth = peak_stack_depth.max(
                                (stack.len() as u64).saturating_add(nested.usage.peak_stack_depth),
                            );
                            match nested.outcome {
                                Outcome::Complete(Ok(value)) => {
                                    Ok(IntrinsicResult::raw_object(value))
                                }
                                Outcome::Complete(Err(refusal)) => {
                                    Err(IntrinsicFailure::Refused(refusal))
                                }
                                Outcome::Inconclusive(reason) => {
                                    return Err(Stop::Inconclusive(reason));
                                }
                                Outcome::InternalFault(fault) => {
                                    return Err(Stop::InternalFault(fault));
                                }
                            }
                        }
                        IntrinsicImplementation::MacroNative(intrinsic) => intrinsic
                            .invoke_owned_with_lookup(
                                plan.row,
                                values,
                                macro_methods.and_then(|methods| methods.lookup),
                                limits.max_nat_magnitude_bytes,
                            ),
                        implementation => invoke_intrinsic(
                            implementation,
                            plan.row,
                            values,
                            limits.max_nat_magnitude_bytes,
                        ),
                    };
                    match invoked {
                        Ok(result) => {
                            let value =
                                match finish_intrinsic_result(plan.row, result_ownership, result) {
                                    Ok(value) => value,
                                    Err(refusal) => {
                                        return Ok(VmExit::Refused {
                                            refusal,
                                            usage: usage(steps, peak_stack_depth),
                                        });
                                    }
                                };
                            set_register(current_frame_mut(&mut stack)?, dst, value)?;
                            advance(current_frame_mut(&mut stack)?)?;
                        }
                        Err(failure) => {
                            return intrinsic_stopped(failure, steps, peak_stack_depth, location);
                        }
                    }
                }
            }
            Instruction::Call {
                function,
                ref args,
                ref argument_ownership,
                result_ownership,
                ..
            }
            | Instruction::TailCall {
                function,
                ref args,
                ref argument_ownership,
                result_ownership,
            } => {
                let dst = if let Instruction::Call { dst, .. } = *instruction {
                    dst
                } else {
                    // Never read or written: an exact tail call has no destination.
                    Register::new(0)
                };
                let callee = if function == cached_func_id {
                    cached_func
                } else {
                    program.function(function).ok_or_else(|| {
                        Stop::InternalFault(InternalFault::new(
                            "FLBC-VALIDATED-TARGET",
                            format!("validated call target {} disappeared", function.get()),
                        ))
                    })?
                };
                if callee.parameter_ownership.as_slice() != argument_ownership.as_slice() {
                    return Err(Stop::InternalFault(InternalFault::new(
                        "FLBC-CALL-OWNERSHIP",
                        format!(
                            "validated call to function {} disagrees with its parameter ownership",
                            function.get()
                        ),
                    )));
                }
                if callee.result_ownership != result_ownership {
                    return Ok(VmExit::Refused {
                        refusal: VmRefusal::CallResultOwnershipMismatch {
                            function,
                            expected: callee.result_ownership,
                            actual: result_ownership,
                        },
                        usage: usage(steps, peak_stack_depth),
                    });
                }
                let constant = if args.is_empty() && !tail {
                    usize::try_from(function.get())
                        .ok()
                        .filter(|index| *index < program.functions().len())
                } else {
                    None
                };
                if let Some(value) = constant.and_then(|index| fast_state.constant(index)) {
                    let frame = current_frame_mut(&mut stack)?;
                    set_register(frame, dst, value)?;
                    advance(frame)?;
                    continue;
                }
                if args.len() <= 8 {
                    let mut inline_args: [Option<Obj>; 8] = [const { None }; 8];
                    let count = transfer_arguments_inline(
                        current_frame_mut(&mut stack)?,
                        args,
                        argument_ownership,
                        &mut inline_args,
                    )?;
                    if tail {
                        tail_calls::replace_frame_inline_with_callee(
                            program,
                            &mut stack,
                            callee,
                            function,
                            &mut inline_args[..count],
                        )?;
                        continue;
                    }
                    advance(current_frame_mut(&mut stack)?)?;
                    let next_depth = push_call_inline(
                        program,
                        &mut stack,
                        &mut register_pool,
                        function,
                        &mut inline_args[..count],
                        match constant {
                            Some(index) => ReturnTo::StoreConstant {
                                destination: dst,
                                index,
                            },
                            None => ReturnTo::Store(dst),
                        },
                        limits.max_stack_depth,
                        location,
                    )?;
                    peak_stack_depth = peak_stack_depth.max(next_depth);
                    continue;
                }
                let values = transfer_call_arguments(
                    current_frame_mut(&mut stack)?,
                    args,
                    argument_ownership,
                )?;
                if tail {
                    tail_calls::replace_frame(program, &mut stack, function, values)?;
                    continue;
                }
                advance(current_frame_mut(&mut stack)?)?;
                let next_depth = push_call(
                    program,
                    &mut stack,
                    function,
                    values,
                    ReturnTo::Store(dst),
                    limits.max_stack_depth,
                    location,
                )?;
                peak_stack_depth = peak_stack_depth.max(next_depth);
            }
            Instruction::Closure {
                dst,
                function,
                ref captures,
                ref capture_ownership,
            } => {
                let callee = program.function(function).ok_or_else(|| {
                    Stop::InternalFault(InternalFault::new(
                        "FLBC-VALIDATED-TARGET",
                        format!("validated closure target {} disappeared", function.get()),
                    ))
                })?;
                let Some(expected) = callee.parameter_ownership.get(..captures.len()) else {
                    return Err(Stop::InternalFault(InternalFault::new(
                        "FLBC-CLOSURE-OWNERSHIP",
                        "validated closure capture count exceeds the target parameter contract",
                    )));
                };
                if expected != capture_ownership.as_slice() {
                    return Err(Stop::InternalFault(InternalFault::new(
                        "FLBC-CLOSURE-OWNERSHIP",
                        format!(
                            "validated closure for function {} disagrees with its capture ownership",
                            function.get()
                        ),
                    )));
                }
                if capture_ownership.contains(&ArgumentOwnership::Unique) {
                    return Err(Stop::InternalFault(InternalFault::new(
                        "FLBC-CLOSURE-OWNERSHIP",
                        "validated reusable closure carries a unique capture",
                    )));
                }
                let captures = transfer_closure_captures(
                    current_frame_mut(&mut stack)?,
                    captures,
                    capture_ownership,
                )?;
                let closure = make_golem_closure(program, function, captures)?;
                set_register(current_frame_mut(&mut stack)?, dst, closure)?;
                advance(current_frame_mut(&mut stack)?)?;
            }
            Instruction::Apply {
                closure,
                ref args,
                ref argument_ownership,
                result_ownership,
                ..
            }
            | Instruction::TailApply {
                closure,
                ref args,
                ref argument_ownership,
                result_ownership,
            } => {
                let dst = if let Instruction::Apply { dst, .. } = *instruction {
                    dst
                } else {
                    // Non-exact applications reuse the already validated closure
                    // slot after all original operands have been transferred.
                    closure
                };
                let closure = clone_register(current_frame(&stack)?, closure)?;
                // Native callbacks never enter the Golem function-id cache.
                // The public source Stream contains Golem wrappers; only a
                // private, exactly saturated adapter reaches this branch.
                if let Some(method) =
                    StdioMethod::recognize(&closure, stdin.as_ref(), outputs.as_ref())
                {
                    if let Err(refusal) = validate_stdio_apply(
                        args.len(),
                        argument_ownership,
                        result_ownership,
                        method,
                        command_context,
                        stdin.is_some(),
                    ) {
                        return Ok(VmExit::Refused {
                            refusal,
                            usage: usage(steps, peak_stack_depth),
                        });
                    }
                    let args = transfer_apply_arguments(
                        current_frame_mut(&mut stack)?,
                        args,
                        argument_ownership,
                    )?;
                    let value = match execute_stdio_apply(
                        &closure,
                        &args,
                        method,
                        command_context,
                        stdin.as_mut(),
                    ) {
                        Ok(value) => value,
                        Err(refusal) => {
                            return stdio_apply_failure(refusal, steps, peak_stack_depth);
                        }
                    };
                    if tail {
                        tail_calls::prepare_return(current_frame_mut(&mut stack)?, dst);
                    }
                    set_register(current_frame_mut(&mut stack)?, dst, value)?;
                    if !tail {
                        advance(current_frame_mut(&mut stack)?)?;
                    }
                    continue;
                }
                if closure.is_callable_native_closure() {
                    let args = transfer_apply_arguments(
                        current_frame_mut(&mut stack)?,
                        args,
                        argument_ownership,
                    )?;
                    let value = match execute_native_closure_apply(
                        program,
                        &closure,
                        args,
                        limits,
                        stack.len() as u64,
                        command_context,
                        cancellation,
                        &mut steps,
                        &mut peak_stack_depth,
                    )? {
                        Ok(value) => value,
                        Err(refusal) => {
                            return Ok(VmExit::Refused {
                                refusal,
                                usage: usage(steps, peak_stack_depth),
                            });
                        }
                    };
                    if let Err(refusal) = check_native_callable_result(result_ownership, &value) {
                        return Ok(VmExit::Refused {
                            refusal,
                            usage: usage(steps, peak_stack_depth),
                        });
                    }
                    if tail {
                        tail_calls::prepare_return(current_frame_mut(&mut stack)?, dst);
                    }
                    set_register(current_frame_mut(&mut stack)?, dst, value)?;
                    if !tail {
                        advance(current_frame_mut(&mut stack)?)?;
                    }
                    continue;
                }
                let plan = match plan_cached_apply(
                    program,
                    &closure,
                    args.len(),
                    argument_ownership,
                    result_ownership,
                    cache_site,
                    inline_caches.as_deref_mut(),
                ) {
                    Ok(plan) => plan,
                    Err(refusal) => {
                        return Ok(VmExit::Refused {
                            refusal,
                            usage: usage(steps, peak_stack_depth),
                        });
                    }
                };
                let args = transfer_apply_arguments(
                    current_frame_mut(&mut stack)?,
                    args,
                    argument_ownership,
                )?;
                match finish_apply(plan, args, Some(argument_ownership)) {
                    PreparedApply::Partial { function, captures } => {
                        let value = make_golem_closure(program, function, captures)?;
                        if tail {
                            tail_calls::prepare_return(current_frame_mut(&mut stack)?, dst);
                            set_register(current_frame_mut(&mut stack)?, dst, value)?;
                            continue;
                        }
                        set_register(current_frame_mut(&mut stack)?, dst, value)?;
                        advance(current_frame_mut(&mut stack)?)?;
                    }
                    PreparedApply::Call {
                        function,
                        args,
                        remainder,
                        remainder_ownership,
                    } => {
                        if tail && remainder.is_empty() {
                            tail_calls::replace_frame(program, &mut stack, function, args)?;
                            continue;
                        }
                        let return_to = if remainder.is_empty() {
                            ReturnTo::Store(dst)
                        } else {
                            ReturnTo::Apply {
                                destination: dst,
                                args: remainder,
                                argument_ownership: remainder_ownership,
                                result_ownership,
                            }
                        };
                        if tail {
                            tail_calls::prepare_return(current_frame_mut(&mut stack)?, dst);
                        } else {
                            advance(current_frame_mut(&mut stack)?)?;
                        }
                        let next_depth = push_call(
                            program,
                            &mut stack,
                            function,
                            args,
                            return_to,
                            limits.max_stack_depth,
                            location,
                        )?;
                        peak_stack_depth = peak_stack_depth.max(next_depth);
                    }
                }
            }
            Instruction::Jump { target } => {
                current_frame_mut(&mut stack)?.pc =
                    usize::try_from(target.get()).map_err(|_| {
                        Stop::InternalFault(InternalFault::new(
                            "FLBC-VALIDATED-PC",
                            "validated jump target does not fit usize",
                        ))
                    })?;
            }
            Instruction::JumpIfZero {
                cond,
                zero,
                nonzero,
            } => {
                let frame = current_frame_mut(&mut stack)?;
                let condition = register(frame, cond)?;
                // FIR BranchZero types the condition as Nat | Bool. Bool is
                // always a 0/1 scalar; a Nat may be a nonnegative mpz after
                // the wide-Nat landing. A well-typed 2^64 is nonzero, not
                // "not a Nat".
                let is_zero = if condition.is_scalar() {
                    condition.unbox() == 0
                } else {
                    match with_nat_view(condition, "jump_if_zero", 0, |view| view.is_zero()) {
                        Ok(is_zero) => is_zero,
                        Err(refusal) => {
                            return Ok(VmExit::Refused {
                                refusal,
                                usage: usage(steps, peak_stack_depth),
                            });
                        }
                    }
                };
                let target = if is_zero { zero } else { nonzero };
                frame.pc = usize::try_from(target.get()).map_err(|_| {
                    Stop::InternalFault(InternalFault::new(
                        "FLBC-VALIDATED-PC",
                        "validated branch target does not fit usize",
                    ))
                })?;
            }
            Instruction::CheckSystem { .. } => {
                advance(current_frame_mut(&mut stack)?)?;
            }
            Instruction::CheckSystemValue { .. } => {
                let module_name = dynamic_check_system_module.ok_or_else(|| {
                    Stop::InternalFault(InternalFault::new(
                        "FLBC-CHECK-SYSTEM-CONTEXT",
                        "dynamic checkpoint did not prepare its module operand",
                    ))
                })?;
                match module_name {
                    Ok(_) => advance(current_frame_mut(&mut stack)?)?,
                    Err(refusal) => {
                        return Ok(VmExit::Refused {
                            refusal,
                            usage: usage(steps, peak_stack_depth),
                        });
                    }
                }
            }
            Instruction::Return { src } => {
                let value = take_register(current_frame_mut(&mut stack)?, src)?;
                let value =
                    match finish_callable_result(function.id, function.result_ownership, value) {
                        Ok(value) => value,
                        Err(refusal) => {
                            return Ok(VmExit::Refused {
                                refusal,
                                usage: usage(steps, peak_stack_depth),
                            });
                        }
                    };
                let mut finished = stack.pop().ok_or_else(|| {
                    Stop::InternalFault(InternalFault::new(
                        "FLBC-FRAME-STACK",
                        "return observed an empty execution stack",
                    ))
                })?;
                let return_to = finished.return_to.take();
                recycle_registers(&mut register_pool, finished.registers);
                match return_to {
                    None => {
                        if !stack.is_empty() {
                            return Err(Stop::InternalFault(InternalFault::new(
                                "FLBC-FRAME-RETURN",
                                "non-entry frame has no return action",
                            )));
                        }
                        return Ok(VmExit::Returned(CompletedExecution {
                            value,
                            usage: usage(steps, peak_stack_depth),
                        }));
                    }
                    Some(return_to) => {
                        if stack.is_empty() {
                            return Err(Stop::InternalFault(InternalFault::new(
                                "FLBC-FRAME-RETURN",
                                "entry frame unexpectedly has a return action",
                            )));
                        }
                        match return_to {
                            ReturnTo::Store(destination) => {
                                set_register(current_frame_mut(&mut stack)?, destination, value)?;
                            }
                            ReturnTo::StoreConstant { destination, index } => {
                                fast_state.keep_constant(index, &value);
                                set_register(current_frame_mut(&mut stack)?, destination, value)?;
                            }
                            ReturnTo::Apply {
                                destination,
                                args,
                                argument_ownership,
                                result_ownership,
                            } => {
                                // A Golem function can return this private
                                // callback to an existing overapplication
                                // continuation. Use the identical saturated
                                // contract and retain the caller's return.
                                if let Some(method) =
                                    StdioMethod::recognize(&value, stdin.as_ref(), outputs.as_ref())
                                {
                                    let result = validate_stdio_apply(
                                        args.len(),
                                        &argument_ownership,
                                        result_ownership,
                                        method,
                                        command_context,
                                        stdin.is_some(),
                                    )
                                    .and_then(|()| {
                                        execute_stdio_apply(
                                            &value,
                                            &args,
                                            method,
                                            command_context,
                                            stdin.as_mut(),
                                        )
                                    });
                                    let result = match result {
                                        Ok(result) => result,
                                        Err(refusal) => {
                                            return stdio_apply_failure(
                                                refusal,
                                                steps,
                                                peak_stack_depth,
                                            );
                                        }
                                    };
                                    set_register(
                                        current_frame_mut(&mut stack)?,
                                        destination,
                                        result,
                                    )?;
                                    continue;
                                }
                                if value.is_callable_native_closure() {
                                    let result = match execute_native_closure_apply(
                                        program,
                                        &value,
                                        args,
                                        limits,
                                        stack.len() as u64,
                                        command_context,
                                        cancellation,
                                        &mut steps,
                                        &mut peak_stack_depth,
                                    )? {
                                        Ok(result) => result,
                                        Err(refusal) => {
                                            return Ok(VmExit::Refused {
                                                refusal,
                                                usage: usage(steps, peak_stack_depth),
                                            });
                                        }
                                    };
                                    if let Err(refusal) =
                                        check_native_callable_result(result_ownership, &result)
                                    {
                                        return Ok(VmExit::Refused {
                                            refusal,
                                            usage: usage(steps, peak_stack_depth),
                                        });
                                    }
                                    set_register(
                                        current_frame_mut(&mut stack)?,
                                        destination,
                                        result,
                                    )?;
                                    continue;
                                }
                                match prepare_owned_apply(
                                    program,
                                    &value,
                                    args,
                                    argument_ownership,
                                    result_ownership,
                                ) {
                                    Ok(PreparedApply::Partial { function, captures }) => {
                                        let closure =
                                            make_golem_closure(program, function, captures)?;
                                        set_register(
                                            current_frame_mut(&mut stack)?,
                                            destination,
                                            closure,
                                        )?;
                                    }
                                    Ok(PreparedApply::Call {
                                        function,
                                        args,
                                        remainder,
                                        remainder_ownership,
                                    }) => {
                                        let return_to = if remainder.is_empty() {
                                            ReturnTo::Store(destination)
                                        } else {
                                            ReturnTo::Apply {
                                                destination,
                                                args: remainder,
                                                argument_ownership: remainder_ownership,
                                                result_ownership,
                                            }
                                        };
                                        let next_depth = push_call(
                                            program,
                                            &mut stack,
                                            function,
                                            args,
                                            return_to,
                                            limits.max_stack_depth,
                                            location,
                                        )?;
                                        peak_stack_depth = peak_stack_depth.max(next_depth);
                                    }
                                    Err(refusal) => {
                                        return Ok(VmExit::Refused {
                                            refusal,
                                            usage: usage(steps, peak_stack_depth),
                                        });
                                    }
                                }
                            }
                            ReturnTo::CompleteThunk {
                                destination,
                                thunk,
                                result_ownership,
                            } => {
                                let value = match finish_intrinsic_result(
                                    "extern:Thunk.get",
                                    result_ownership,
                                    IntrinsicResult::owned(value),
                                ) {
                                    Ok(value) => value,
                                    Err(refusal) => {
                                        return Ok(VmExit::Refused {
                                            refusal,
                                            usage: usage(steps, peak_stack_depth),
                                        });
                                    }
                                };
                                cache_thunk_value(&thunk, &value)?;
                                set_register(current_frame_mut(&mut stack)?, destination, value)?;
                            }
                            ReturnTo::CompleteExprTraversal {
                                destination,
                                state,
                                row,
                                result_ownership,
                            } => match expr_traversal::resume(program, state, value) {
                                Ok(expr_traversal::Step::Complete(value)) => {
                                    let value = match finish_intrinsic_result(
                                        row,
                                        result_ownership,
                                        IntrinsicResult::owned(value),
                                    ) {
                                        Ok(value) => value,
                                        Err(refusal) => {
                                            return Ok(VmExit::Refused {
                                                refusal,
                                                usage: usage(steps, peak_stack_depth),
                                            });
                                        }
                                    };
                                    set_register(
                                        current_frame_mut(&mut stack)?,
                                        destination,
                                        value,
                                    )?;
                                }
                                Ok(expr_traversal::Step::Call {
                                    function,
                                    args,
                                    state,
                                }) => {
                                    let next_depth = push_call(
                                        program,
                                        &mut stack,
                                        function,
                                        args,
                                        ReturnTo::CompleteExprTraversal {
                                            destination,
                                            state,
                                            row,
                                            result_ownership,
                                        },
                                        limits.max_stack_depth,
                                        location,
                                    )?;
                                    peak_stack_depth = peak_stack_depth.max(next_depth);
                                }
                                Err(expr_traversal::Failure::Refused(refusal)) => {
                                    return Ok(VmExit::Refused {
                                        refusal,
                                        usage: usage(steps, peak_stack_depth),
                                    });
                                }
                                Err(expr_traversal::Failure::Resource {
                                    resource,
                                    allowed,
                                    observed,
                                }) => {
                                    return Err(mirror_resource_exhausted(
                                        resource, allowed, observed,
                                    ));
                                }
                            },
                            ReturnTo::CompleteStringFold {
                                destination,
                                state,
                                row,
                                result_ownership,
                            } => match string_fold::resume(program, state, value) {
                                Ok(string_fold::Step::Complete(value)) => {
                                    let value = match finish_intrinsic_result(
                                        row,
                                        result_ownership,
                                        IntrinsicResult::owned(value),
                                    ) {
                                        Ok(value) => value,
                                        Err(refusal) => {
                                            return Ok(VmExit::Refused {
                                                refusal,
                                                usage: usage(steps, peak_stack_depth),
                                            });
                                        }
                                    };
                                    set_register(
                                        current_frame_mut(&mut stack)?,
                                        destination,
                                        value,
                                    )?;
                                }
                                Ok(string_fold::Step::Call {
                                    function,
                                    args,
                                    state,
                                }) => {
                                    let next_depth = push_call(
                                        program,
                                        &mut stack,
                                        function,
                                        args,
                                        ReturnTo::CompleteStringFold {
                                            destination,
                                            state,
                                            row,
                                            result_ownership,
                                        },
                                        limits.max_stack_depth,
                                        location,
                                    )?;
                                    peak_stack_depth = peak_stack_depth.max(next_depth);
                                }
                                Err(string_fold::Failure::Refused(
                                    refusal @ VmRefusal::NativeStdoutCapture { .. },
                                )) => {
                                    return stdio_apply_failure(refusal, steps, peak_stack_depth);
                                }
                                Err(string_fold::Failure::Refused(refusal)) => {
                                    return Ok(VmExit::Refused {
                                        refusal,
                                        usage: usage(steps, peak_stack_depth),
                                    });
                                }
                                Err(string_fold::Failure::NatMagnitudeLimit {
                                    allowed,
                                    observed,
                                }) => {
                                    return Err(nat_magnitude_exhausted(
                                        allowed,
                                        observed,
                                        &location.to_string(),
                                    ));
                                }
                            },
                            ReturnTo::CompleteIntrinsicApplication {
                                destination,
                                completion,
                                row,
                                result_ownership,
                            } => {
                                let value = match complete_intrinsic_application(completion, value)
                                {
                                    Ok(value) => value,
                                    Err(refusal) => {
                                        return Ok(VmExit::Refused {
                                            refusal,
                                            usage: usage(steps, peak_stack_depth),
                                        });
                                    }
                                };
                                let value =
                                    match finish_intrinsic_result(row, result_ownership, value) {
                                        Ok(value) => value,
                                        Err(refusal) => {
                                            return Ok(VmExit::Refused {
                                                refusal,
                                                usage: usage(steps, peak_stack_depth),
                                            });
                                        }
                                    };
                                set_register(current_frame_mut(&mut stack)?, destination, value)?;
                            }
                        }
                    }
                }
            }
            Instruction::Panic { message } => {
                let message = string_value(register(current_frame(&stack)?, message)?, "panic", 0);
                return match message {
                    Ok(message) => Ok(VmExit::Panicked {
                        message,
                        usage: usage(steps, peak_stack_depth),
                    }),
                    Err(refusal) => Ok(VmExit::Refused {
                        refusal,
                        usage: usage(steps, peak_stack_depth),
                    }),
                };
            }
        }
    }
}

struct CapturedStdin<'a> {
    remaining: &'a [u8],
    read: Option<Obj>,
    get_line: Option<Obj>,
}

impl<'a> CapturedStdin<'a> {
    fn new(remaining: &'a [u8]) -> Self {
        let stream = Obj::stdio_stdin();
        Self {
            remaining,
            read: stream.as_ref().and_then(|s| s.try_ctor_child(1)),
            get_line: stream.as_ref().and_then(|s| s.try_ctor_child(3)),
        }
    }
}

struct CapturedOutputStream {
    write: Obj,
    flush: Obj,
    put_str: Obj,
}

impl CapturedOutputStream {
    fn new(stream: Obj) -> Option<Self> {
        Some(Self {
            write: stream.try_ctor_child(2)?,
            flush: stream.try_ctor_child(0)?,
            put_str: stream.try_ctor_child(4)?,
        })
    }
}

#[derive(Clone, Copy)]
enum StdioMethod<'a> {
    Read,
    GetLine,
    PutStr,
    // The putStr callback identifies the sink installed for this exact stream.
    Write(&'a Obj),
    Flush(&'a Obj),
}

impl<'a> StdioMethod<'a> {
    fn recognize(
        closure: &Obj,
        stdin: Option<&CapturedStdin<'_>>,
        outputs: Option<&'a [Option<CapturedOutputStream>; 2]>,
    ) -> Option<Self> {
        if stdin
            .and_then(|s| s.read.as_ref())
            .is_some_and(|cb| cb.identity_token() == closure.identity_token())
        {
            Some(Self::Read)
        } else if closure.is_stdio_get_line_closure() {
            Some(Self::GetLine)
        } else if closure.is_stdio_put_str_closure() {
            Some(Self::PutStr)
        } else {
            let token = closure.identity_token();
            outputs?.iter().flatten().find_map(|stream| {
                if stream.write.identity_token() == token {
                    Some(Self::Write(&stream.put_str))
                } else if stream.flush.identity_token() == token {
                    Some(Self::Flush(&stream.put_str))
                } else {
                    None
                }
            })
        }
    }
}

fn validate_stdio_apply(
    argument_count: usize,
    argument_ownership: &[ArgumentOwnership],
    result_ownership: CallableResultOwnership,
    method: StdioMethod<'_>,
    context: CommandExecutionContext,
    has_stdin: bool,
) -> Result<(), VmRefusal> {
    if context.captured_reference_output
        && matches!(method, StdioMethod::Read | StdioMethod::GetLine)
        && !has_stdin
    {
        return Err(VmRefusal::NativeStdoutContract {
            reason: "captured Reference output does not authorize stream reads",
        });
    }
    let expected = match method {
        StdioMethod::GetLine | StdioMethod::Flush(_) => 1,
        StdioMethod::PutStr | StdioMethod::Write(_) | StdioMethod::Read => 2,
    };
    if argument_count != expected {
        return Err(VmRefusal::NativeStdoutContract {
            reason: "the callback requires its exact saturated world telescope; native currying is unsupported",
        });
    }
    if argument_ownership.len() != expected
        || argument_ownership
            .iter()
            .any(|value| *value != ArgumentOwnership::Borrowed)
    {
        return Err(VmRefusal::NativeStdoutContract {
            reason: "the private stream adapter requires borrowed arguments",
        });
    }
    let expected_result = if context.captured_reference_output {
        CallableResultOwnership::Erased
    } else {
        CallableResultOwnership::Owned
    };
    if result_ownership != expected_result {
        return Err(VmRefusal::NativeStdoutContract {
            reason: "the callback result ownership differs from the selected stream ABI",
        });
    }
    Ok(())
}

/// How a run ends when a native operation fails, whichever loop performed it.
fn intrinsic_stopped(
    failure: IntrinsicFailure,
    steps: u64,
    peak_stack_depth: u64,
    location: StepLocation,
) -> Result<VmExit, Stop> {
    match failure {
        IntrinsicFailure::Refused(refusal @ VmRefusal::NativeStdoutCapture { .. }) => {
            stdio_apply_failure(refusal, steps, peak_stack_depth)
        }
        IntrinsicFailure::Refused(refusal) => Ok(VmExit::Refused {
            refusal,
            usage: usage(steps, peak_stack_depth),
        }),
        IntrinsicFailure::NatMagnitudeLimit { allowed, observed } => Err(nat_magnitude_exhausted(
            allowed,
            observed,
            &location.to_string(),
        )),
        IntrinsicFailure::ArrayResource { allowed, observed } => Err(Stop::Inconclusive(
            Inconclusive::resource(ResourceUsage {
                reason: ResourceReason::Memory {
                    limit_bytes: allowed,
                },
                allowed,
                observed,
            })
            .with_progress("native Array.replicate output bytes"),
        )),
        IntrinsicFailure::MirrorResource {
            resource,
            allowed,
            observed,
        } => Err(mirror_resource_exhausted(resource, allowed, observed)),
        IntrinsicFailure::FileReadResource(error) => {
            Err(file_read_exhausted(error, &location.to_string()))
        }
        IntrinsicFailure::MacroLookupExhausted {
            operation,
            resource,
        } => Err(Stop::Inconclusive(
            Inconclusive::dependency_unavailable(format!(
                "native macro lookup exhausted {resource}"
            ))
            .with_progress(operation),
        )),
        IntrinsicFailure::StringResource(error) => {
            Err(strings::resource_exhausted(error, &location.to_string()))
        }
        IntrinsicFailure::StringBytesResource { operation, error } => Err(string_bytes_exhausted(
            operation,
            error,
            &location.to_string(),
        )),
    }
}

fn stdio_apply_failure(refusal: VmRefusal, steps: u64, peak: u64) -> Result<VmExit, Stop> {
    if let VmRefusal::NativeFileRead { error } = &refusal
        && matches!(
            error,
            FileReadError::InputLimit { .. }
                | FileReadError::OutputLimit { .. }
                | FileReadError::Allocation { .. }
        )
    {
        return Err(file_read_exhausted(
            *error,
            "native Stream.getLine callback",
        ));
    }
    if let VmRefusal::NativeStdoutCapture { error } = &refusal {
        use fln_rt::obj::StdoutCaptureError;
        return Err(match error {
            StdoutCaptureError::Limit { limit, requested } => Stop::Inconclusive(
                Inconclusive::resource(ResourceUsage {
                    reason: ResourceReason::Memory {
                        limit_bytes: *limit as u64,
                    },
                    allowed: *limit as u64,
                    observed: *requested as u64,
                })
                .with_progress("native stream capture byte allowance"),
            ),
            StdoutCaptureError::Allocation => Stop::Inconclusive(
                Inconclusive::dependency_unavailable("host allocation for stdout capture"),
            ),
            StdoutCaptureError::InvalidStdout
            | StdoutCaptureError::InvalidStderr
            | StdoutCaptureError::ScopeUnavailable => Stop::InternalFault(InternalFault::new(
                "STDOUT-CAPTURE-SCOPE",
                "validated stdout capture lost its scope contract",
            )),
        });
    }
    Ok(VmExit::Refused {
        refusal,
        usage: usage(steps, peak),
    })
}

fn execute_stdio_apply(
    closure: &Obj,
    args: &[Obj],
    method: StdioMethod<'_>,
    context: CommandExecutionContext,
    stdin: Option<&mut CapturedStdin<'_>>,
) -> Result<Obj, VmRefusal> {
    if let StdioMethod::Write(sink) | StdioMethod::Flush(sink) = method {
        let (bytes, world) = match (method, args) {
            (StdioMethod::Write(_), [buffer, world]) => {
                let Some((1, _, _, bytes)) = buffer.try_borrow_sarray_view() else {
                    return Err(VmRefusal::InvalidByteArrayObject);
                };
                (bytes, world)
            }
            (StdioMethod::Flush(_), [world]) => (&[][..], world),
            _ => {
                return Err(VmRefusal::NativeStdoutContract {
                    reason: "invalid captured stream write or flush arguments",
                });
            }
        };
        if !world.is_scalar() || world.unbox() != 0 {
            return Err(type_mismatch(
                "native stream output",
                args.len() - 1,
                "world scalar 0",
                world,
            ));
        }
        fln_rt::obj::StdoutCapture::write_stream_bytes(sink, bytes)
            .map_err(|error| VmRefusal::NativeStdoutCapture { error })?;
        return Ok(Obj::mk_ctor(0, vec![Obj::mk_nat(0)], &[]));
    }
    if matches!(method, StdioMethod::Read) {
        let [count, world] = args else {
            return Err(VmRefusal::NativeStdoutContract {
                reason: "read requires a boxed USize and world",
            });
        };
        if !world.is_scalar() || world.unbox() != 0 {
            return Err(type_mismatch(
                "native stdin read",
                1,
                "world scalar 0",
                world,
            ));
        }
        let count = floats::wide_argument(count, "native stdin read", 0)?;
        let input = stdin.ok_or(VmRefusal::NativeStdoutContract {
            reason: "captured Reference input requires a transcript",
        })?;
        // The request may be USize.max. The supplied bytes bound the actual
        // allocation, just as EOF bounds the number of bytes returned by read.
        let (bytes, rest) = input
            .remaining
            .split_at((count as usize).min(input.remaining.len()));
        let result = mk_byte_array(bytes);
        input.remaining = rest;
        return Ok(Obj::mk_ctor(0, vec![result], &[]));
    }
    if matches!(method, StdioMethod::GetLine) {
        let [world] = args else {
            return Err(VmRefusal::NativeStdoutContract {
                reason: "getLine requires exactly one world argument",
            });
        };
        let is_of_input = stdin
            .as_ref()
            .and_then(|input| input.get_line.as_ref())
            .is_some_and(|callback| callback.identity_token() == closure.identity_token());
        if context.captured_reference_output || is_of_input {
            let input = stdin.ok_or(VmRefusal::NativeStdoutContract {
                reason: "captured Reference input requires a transcript",
            })?;
            if !world.is_scalar() || world.unbox() != 0 {
                return Err(type_mismatch(
                    "native stdin getLine",
                    0,
                    "world scalar 0",
                    world,
                ));
            }
            // Match the exact callback belonging to the current stdin stream.
            // A native getLine projected from stdout or stderr cannot consume it.
            if !is_of_input {
                return Err(VmRefusal::NativeStdoutContract {
                    reason: "getLine callback does not belong to captured stdin",
                });
            }
            let end = input
                .remaining
                .iter()
                .position(|&byte| byte == b'\n')
                .map_or(input.remaining.len(), |index| index + 1);
            let (line, rest) = input.remaining.split_at(end);
            let value = Obj::try_decode_stdin_line(line, MAX_FILE_READ_OUTPUT_BYTES)
                .map_err(|error| VmRefusal::NativeFileRead { error })?;
            input.remaining = rest;
            // Compiled IO.Result.ok has tag zero and one owned payload.
            let mut fields = vec![value];
            if !context.captured_reference_output {
                // The rest of what `Obj::try_file_get_line` gives for a line.
                fields.extend([1, 0, 0, 0].map(Obj::mk_nat));
                fields.extend(["", ""].map(Obj::mk_string));
            }
            return Ok(Obj::mk_ctor(0, fields, &[]));
        }
        return closure
            .try_stdio_get_line(world, MAX_FILE_READ_INPUT_BYTES, MAX_FILE_READ_OUTPUT_BYTES)
            .map_err(|error| VmRefusal::NativeFileRead { error })?
            .ok_or(VmRefusal::UnsupportedNativeClosure);
    }
    let [text, world] = args else {
        return Err(VmRefusal::NativeStdoutContract {
            reason: "the callback requires exactly String and world",
        });
    };
    // Validate before the effect, even though well-typed source wrappers have
    // already established these types. FLBC may be presented directly.
    string_text(text, "native stdout putStr", 0)?;
    if !world.is_scalar() || world.unbox() != 0 {
        return Err(type_mismatch(
            "native stdout putStr",
            1,
            "world scalar 0",
            world,
        ));
    }
    let result = if context.captured_reference_output {
        closure.try_captured_stdio_put_str(text, world)
    } else {
        closure.try_stdio_put_str(text, world)
    };
    result.map_err(|error| match error {
        StdioPutStrError::InvalidCallback => VmRefusal::UnsupportedNativeClosure,
        StdioPutStrError::Capture(error) => VmRefusal::NativeStdoutCapture { error },
        StdioPutStrError::InvalidString => VmRefusal::InvalidStringObject,
        StdioPutStrError::InvalidWorld => {
            type_mismatch("native stdout putStr", 1, "world scalar 0", world)
        }
        StdioPutStrError::MalformedResult { bytes_written } => {
            VmRefusal::NativeStdoutResult { bytes_written }
        }
    })
}

fn make_golem_closure(
    program: &ValidatedProgram,
    function: FunctionId,
    captures: Vec<Obj>,
) -> Result<Obj, Stop> {
    let callee = program.function(function).ok_or_else(|| {
        Stop::InternalFault(InternalFault::new(
            "FLBC-VALIDATED-TARGET",
            format!(
                "validated closure target {} disappeared during execution",
                function.get()
            ),
        ))
    })?;
    if captures.len() >= usize::from(callee.arity) {
        return Err(Stop::InternalFault(InternalFault::new(
            "FLBC-VALIDATED-CLOSURE",
            format!(
                "closure target {} has {} captures for arity {}",
                function.get(),
                captures.len(),
                callee.arity
            ),
        )));
    }
    let encoded_arity = callee.arity.checked_add(1).ok_or_else(|| {
        Stop::InternalFault(InternalFault::new(
            "FLBC-VALIDATED-CLOSURE",
            "validated closure arity cannot encode the target word",
        ))
    })?;
    let target_word = usize::try_from(function.get()).map_err(|_| {
        Stop::InternalFault(InternalFault::new(
            "FLBC-CLOSURE-TARGET",
            "function id does not fit the target word",
        ))
    })?;
    if target_word > usize::MAX >> 1 {
        return Err(Stop::InternalFault(InternalFault::new(
            "FLBC-CLOSURE-TARGET",
            "function id does not fit a Marrow Nat scalar",
        )));
    }
    let mut fixed = Vec::with_capacity(captures.len() + 1);
    fixed.push(Obj::mk_nat(target_word));
    fixed.extend(captures);
    Ok(Obj::mk_vm_closure(encoded_arity, fixed))
}

// ---------------------------------------------------------------------------
// Single-calling-convention re-entrant VM trampoline bridge (z8j.1.24).
// ---------------------------------------------------------------------------

struct ActiveVmCallbackFrame {
    program: ValidatedProgram,
    remaining_steps: u64,
    remaining_stack_depth: u64,
    max_nat_magnitude_bytes: u64,
    command_context: CommandExecutionContext,
    consumed_steps: u64,
    peak_nested_depth: u64,
    latched_stop: Option<Stop>,
    latched_refusal: Option<VmRefusal>,
}

thread_local! {
    static ACTIVE_VM_CALLBACKS: RefCell<Vec<ActiveVmCallbackFrame>> = const { RefCell::new(Vec::new()) };
}

struct ActiveVmCallbackGuard {
    _abi_guard: VmTrampolineGuard,
    active: bool,
}

impl ActiveVmCallbackGuard {
    fn push(frame: ActiveVmCallbackFrame) -> Self {
        ACTIVE_VM_CALLBACKS.with(|stack| stack.borrow_mut().push(frame));
        let abi_guard = install_vm_trampoline(vm_trampoline_dispatch, vm_trampoline_arity);
        Self {
            _abi_guard: abi_guard,
            active: true,
        }
    }

    fn finish(mut self) -> Option<ActiveVmCallbackFrame> {
        self.active = false;
        ACTIVE_VM_CALLBACKS.with(|stack| stack.borrow_mut().pop())
    }
}

impl Drop for ActiveVmCallbackGuard {
    fn drop(&mut self) {
        if self.active {
            ACTIVE_VM_CALLBACKS.with(|stack| {
                let _ = stack.borrow_mut().pop();
            });
        }
    }
}

fn vm_trampoline_arity(target_word: usize) -> Option<usize> {
    let raw_id = u32::try_from(target_word).ok()?;
    ACTIVE_VM_CALLBACKS.with(|stack| {
        let borrow = stack.borrow();
        let top = borrow.last()?;
        top.program
            .function(FunctionId::new(raw_id))
            .map(|func| usize::from(func.arity))
    })
}

fn vm_trampoline_dispatch(target_word: usize, args: Vec<Obj>) -> Result<Obj, VmTrampolineFault> {
    let raw_id = u32::try_from(target_word).map_err(|_| VmTrampolineFault::InvalidTargetWord)?;
    let function_id = FunctionId::new(raw_id);
    // Snapshot the active execution context without holding the RefCell borrow
    // across `run(...)`, so nested VM -> native -> VM callbacks work cleanly.
    // If an earlier callback inside the same native call already latched a stop
    // or refusal, short-circuit immediately so no extra VM work or side effects
    // occur on subsequent callbacks.
    let (program, sub_limits, command_context) = ACTIVE_VM_CALLBACKS.with(|stack| {
        let borrow = stack.borrow();
        let Some(top) = borrow.last() else {
            return Err(VmTrampolineFault::NoActiveHandler);
        };
        if let Some(ref stop) = top.latched_stop {
            return Err(match stop {
                Stop::Inconclusive(inc) => {
                    VmTrampolineFault::CallbackInconclusive(format!("{inc:?}"))
                }
                Stop::InternalFault(fault) => {
                    VmTrampolineFault::CallbackInternalFault(format!("{fault:?}"))
                }
            });
        }
        if let Some(ref refusal) = top.latched_refusal {
            return Err(VmTrampolineFault::CallbackRefused(refusal.to_string()));
        }
        let remaining_steps = top.remaining_steps.saturating_sub(top.consumed_steps);
        let sub_limits = ExecutionLimits {
            max_steps: remaining_steps,
            max_stack_depth: top.remaining_stack_depth,
            max_nat_magnitude_bytes: top.max_nat_magnitude_bytes,
        };
        Ok((top.program.clone(), sub_limits, top.command_context))
    })?;

    let outcome = run(
        &program,
        sub_limits,
        (command_context, None),
        None,
        None,
        Some((function_id, args)),
        None,
    );

    ACTIVE_VM_CALLBACKS.with(|stack| {
        let mut borrow = stack.borrow_mut();
        let Some(top) = borrow.last_mut() else {
            return Err(VmTrampolineFault::NoActiveHandler);
        };
        match outcome {
            Ok(VmExit::Returned(completed)) => {
                top.consumed_steps = top.consumed_steps.saturating_add(completed.usage.steps);
                top.peak_nested_depth = top.peak_nested_depth.max(completed.usage.peak_stack_depth);
                Ok(completed.value)
            }
            Ok(VmExit::Panicked { message, usage }) => {
                top.consumed_steps = top.consumed_steps.saturating_add(usage.steps);
                top.peak_nested_depth = top.peak_nested_depth.max(usage.peak_stack_depth);
                Err(VmTrampolineFault::CallbackRefused(format!(
                    "VM callback panicked: {message}"
                )))
            }
            Ok(VmExit::Refused { refusal, usage }) => {
                top.consumed_steps = top.consumed_steps.saturating_add(usage.steps);
                top.peak_nested_depth = top.peak_nested_depth.max(usage.peak_stack_depth);
                let message = refusal.to_string();
                if top.latched_refusal.is_none() {
                    top.latched_refusal = Some(refusal);
                }
                Err(VmTrampolineFault::CallbackRefused(message))
            }
            Err(stop) => {
                let fault = match &stop {
                    Stop::Inconclusive(inc) => {
                        VmTrampolineFault::CallbackInconclusive(format!("{inc:?}"))
                    }
                    Stop::InternalFault(fault) => {
                        VmTrampolineFault::CallbackInternalFault(format!("{fault:?}"))
                    }
                };
                if top.latched_stop.is_none() {
                    top.latched_stop = Some(stop);
                }
                Err(fault)
            }
        }
    })
}

/// Install a thread-local VM trampoline context so native C code (including
/// Reference-built plugins) can invoke VM closures belonging to `program`
/// directly through Lean's `lean_apply_*` calling convention.
pub fn with_program_trampoline<R>(
    program: &ValidatedProgram,
    limits: ExecutionLimits,
    command_context: CommandExecutionContext,
    f: impl FnOnce() -> R,
) -> R {
    let _guard = ActiveVmCallbackGuard::push(ActiveVmCallbackFrame {
        program: program.clone(),
        remaining_steps: limits.max_steps,
        remaining_stack_depth: limits.max_stack_depth,
        max_nat_magnitude_bytes: limits.max_nat_magnitude_bytes,
        command_context,
        consumed_steps: 0,
        peak_nested_depth: 0,
        latched_stop: None,
        latched_refusal: None,
    });
    f()
}

#[allow(clippy::too_many_arguments)]
fn execute_native_closure_apply(
    program: &ValidatedProgram,
    closure: &Obj,
    args: Vec<Obj>,
    limits: ExecutionLimits,
    current_stack_depth: u64,
    command_context: CommandExecutionContext,
    cancellation: Option<&dyn CancellationProbe>,
    steps: &mut u64,
    peak_stack_depth: &mut u64,
) -> Result<Result<Obj, VmRefusal>, Stop> {
    if cancellation.is_some_and(CancellationProbe::is_cancelled) {
        return Err(Stop::Inconclusive(
            Inconclusive::cancelled("native-closure-apply").with_progress("native-closure-apply"),
        ));
    }
    let remaining_steps = limits.max_steps.saturating_sub(*steps);
    let remaining_stack_depth = limits.max_stack_depth.saturating_sub(current_stack_depth);
    let guard = ActiveVmCallbackGuard::push(ActiveVmCallbackFrame {
        program: program.clone(),
        remaining_steps,
        remaining_stack_depth,
        max_nat_magnitude_bytes: limits.max_nat_magnitude_bytes,
        command_context,
        consumed_steps: 0,
        peak_nested_depth: 0,
        latched_stop: None,
        latched_refusal: None,
    });
    let apply_result = closure.clone_ref().try_apply_native(args);
    let frame = guard.finish();
    if let Some(frame) = frame {
        *steps = steps.saturating_add(frame.consumed_steps);
        *peak_stack_depth =
            (*peak_stack_depth).max(current_stack_depth.saturating_add(frame.peak_nested_depth));
        if let Some(stop) = frame.latched_stop {
            return Err(stop);
        }
        if let Some(refusal) = frame.latched_refusal {
            return Ok(Err(refusal));
        }
    }
    if cancellation.is_some_and(CancellationProbe::is_cancelled) {
        return Err(Stop::Inconclusive(
            Inconclusive::cancelled("native-closure-apply").with_progress("native-closure-apply"),
        ));
    }
    match apply_result {
        Ok(value) => Ok(Ok(value)),
        Err(NativeApplyError::EmptyArgs) => Ok(Err(VmRefusal::MalformedClosure {
            reason: "native closure application requires at least one argument",
        })),
        Err(NativeApplyError::NotCallable) => {
            Ok(Err(type_mismatch("apply", 0, "callable closure", closure)))
        }
        Err(NativeApplyError::UnboundShellClosure | NativeApplyError::QuarantinedStdioClosure) => {
            Ok(Err(VmRefusal::UnsupportedNativeClosure))
        }
        Err(NativeApplyError::CallbackFault(fault)) => Err(Stop::InternalFault(
            InternalFault::new("FLBC-NATIVE-CALLBACK-FAULT", fault.to_string()),
        )),
    }
}

fn prepare_thunk_apply(
    program: &ValidatedProgram,
    closure: &Obj,
) -> Result<PreparedApply, VmRefusal> {
    // Source callbacks borrow Unit, while ABI callbacks may declare the same
    // scalar-zero argument Scalar or Owned. Inspect the validated target and
    // honor its next parameter, as dbgTrace does for its continuation. This
    // internally supplied scalar has no heap ownership to lose or duplicate;
    // it does not grant a Unique argument or relax ordinary Apply checking.
    let plan = plan_apply(program, closure, 1, None, None)?;
    let ownership = program
        .function(plan.function)
        .and_then(|function| function.parameter_ownership.get(plan.captures.len()))
        .copied()
        .ok_or(VmRefusal::MalformedClosure {
            reason: "thunk continuation parameter is absent",
        })?;
    if ownership == ArgumentOwnership::Unique {
        return Err(VmRefusal::ApplyOwnershipMismatch {
            function: plan.function,
            argument: 0,
            expected: ownership,
            actual: ArgumentOwnership::Scalar,
        });
    }
    Ok(finish_apply(plan, vec![Obj::mk_nat(0)], Some(&[ownership])))
}

fn prepare_internal_apply_many(
    program: &ValidatedProgram,
    closure: &Obj,
    arguments: Vec<Obj>,
    argument_ownership: Vec<ArgumentOwnership>,
) -> Result<PreparedApply, VmRefusal> {
    let plan = plan_apply(
        program,
        closure,
        arguments.len(),
        Some(&argument_ownership),
        None,
    )?;
    Ok(finish_apply(plan, arguments, Some(&argument_ownership)))
}

fn prepare_owned_apply(
    program: &ValidatedProgram,
    closure: &Obj,
    args: Vec<Obj>,
    argument_ownership: Vec<ArgumentOwnership>,
    result_ownership: CallableResultOwnership,
) -> Result<PreparedApply, VmRefusal> {
    let plan = plan_apply(
        program,
        closure,
        args.len(),
        Some(&argument_ownership),
        Some(result_ownership),
    )?;
    Ok(finish_apply(plan, args, Some(&argument_ownership)))
}

fn plan_apply(
    program: &ValidatedProgram,
    closure: &Obj,
    argument_count: usize,
    argument_ownership: Option<&[ArgumentOwnership]>,
    result_ownership: Option<CallableResultOwnership>,
) -> Result<ApplyPlan, VmRefusal> {
    let inspected = inspect_closure(closure)?;
    validate_inspected_apply(
        program,
        inspected,
        argument_count,
        argument_ownership,
        result_ownership,
    )
}

fn plan_cached_apply(
    program: &ValidatedProgram,
    closure: &Obj,
    argument_count: usize,
    argument_ownership: &[ArgumentOwnership],
    result_ownership: CallableResultOwnership,
    site: CacheSite,
    inline_caches: Option<&mut InlineCaches>,
) -> Result<ApplyPlan, VmRefusal> {
    let inspected = inspect_closure(closure)?;
    let key = ApplyCacheKey {
        site,
        function: inspected.function,
        encoded_arity: inspected.encoded_arity,
        capture_count: inspected.captures.len(),
        argument_count,
    };
    if let Some(caches) = inline_caches {
        if let Some(metadata) = caches.apply_hit(key) {
            return Ok(ApplyPlan {
                function: inspected.function,
                captures: inspected.captures,
                required: metadata.required,
            });
        }
        let plan = validate_inspected_apply(
            program,
            inspected,
            argument_count,
            Some(argument_ownership),
            Some(result_ownership),
        )?;
        caches.record_apply(
            key,
            ApplyCacheMetadata {
                required: plan.required,
            },
        );
        Ok(plan)
    } else {
        validate_inspected_apply(
            program,
            inspected,
            argument_count,
            Some(argument_ownership),
            Some(result_ownership),
        )
    }
}

fn inspect_closure(closure: &Obj) -> Result<InspectedClosure, VmRefusal> {
    if value_kind(closure) != ValueKind::Closure {
        return Err(type_mismatch("apply", 0, "Golem closure", closure));
    }
    let Some((encoded_arity, fixed)) = closure.closure_shell_parts() else {
        return Err(VmRefusal::UnsupportedNativeClosure);
    };
    let mut fixed = fixed.into_iter();
    let target_word = fixed.next().ok_or(VmRefusal::MalformedClosure {
        reason: "missing target word",
    })?;
    if !target_word.is_scalar() {
        return Err(VmRefusal::MalformedClosure {
            reason: "target word is not a Nat scalar",
        });
    }
    let raw_function =
        u32::try_from(target_word.unbox()).map_err(|_| VmRefusal::MalformedClosure {
            reason: "target word is outside the FunctionId range",
        })?;
    Ok(InspectedClosure {
        encoded_arity,
        function: FunctionId::new(raw_function),
        captures: fixed.collect(),
    })
}

fn validate_inspected_apply(
    program: &ValidatedProgram,
    inspected: InspectedClosure,
    argument_count: usize,
    argument_ownership: Option<&[ArgumentOwnership]>,
    result_ownership: Option<CallableResultOwnership>,
) -> Result<ApplyPlan, VmRefusal> {
    let InspectedClosure {
        encoded_arity,
        function,
        captures,
    } = inspected;
    let callee = program
        .function(function)
        .ok_or(VmRefusal::MalformedClosure {
            reason: "target function is absent",
        })?;
    if callee.arity.checked_add(1) != Some(encoded_arity) {
        return Err(VmRefusal::MalformedClosure {
            reason: "encoded arity does not match the target function",
        });
    }

    if captures.len() >= usize::from(callee.arity) {
        return Err(VmRefusal::MalformedClosure {
            reason: "fixed arguments exhaust the target arity",
        });
    }
    let required = usize::from(callee.arity) - captures.len();
    let expected_result_ownership = if argument_count < required {
        CallableResultOwnership::Owned
    } else {
        callee.result_ownership
    };
    if let Some(actual) = result_ownership
        && argument_count <= required
        && actual != expected_result_ownership
        // An erased callable retains its erased result interface while
        // being applied in stages. The newly created partial closure is an
        // owned ABI value, which schema v16's Erased contract transfers just
        // like a completed erased result. Typed callables and saturated
        // calls still require their exact declared result disposition.
        && !(argument_count < required
            && actual == CallableResultOwnership::Erased
            && callee.result_ownership == CallableResultOwnership::Erased)
    {
        return Err(VmRefusal::ApplyResultOwnershipMismatch {
            function,
            expected: expected_result_ownership,
            actual,
        });
    }
    // Erased ABI results may carry owned closures. The return continuation
    // inspects the actual value and validates every remaining argument
    // segment before calling it; the final result contract stays exact.
    if argument_count > required
        && !matches!(
            callee.result_ownership,
            CallableResultOwnership::Owned | CallableResultOwnership::Erased
        )
    {
        return Err(VmRefusal::ApplyResultOwnershipMismatch {
            function,
            expected: CallableResultOwnership::Owned,
            actual: callee.result_ownership,
        });
    }
    if let Some(actual) = argument_ownership {
        let segment = argument_count.min(required);
        let expected =
            &callee.parameter_ownership[captures.len()..captures.len().saturating_add(segment)];
        if let Some((argument, (expected, actual))) = expected
            .iter()
            .copied()
            .zip(actual.iter().copied())
            .enumerate()
            .find(|(_, (expected, actual))| expected != actual)
        {
            return Err(VmRefusal::ApplyOwnershipMismatch {
                function,
                argument,
                expected,
                actual,
            });
        }
        if argument_count < required
            && let Some(argument) = actual
                .iter()
                .position(|disposition| *disposition == ArgumentOwnership::Unique)
        {
            return Err(VmRefusal::ApplyUniquePartial { function, argument });
        }
    }
    Ok(ApplyPlan {
        function,
        captures,
        required,
    })
}

fn finish_apply(
    plan: ApplyPlan,
    args: Vec<Obj>,
    argument_ownership: Option<&[ArgumentOwnership]>,
) -> PreparedApply {
    let ApplyPlan {
        function,
        mut captures,
        required,
    } = plan;
    if args.len() < required {
        captures.extend(args);
        return PreparedApply::Partial { function, captures };
    }

    let mut args = args.into_iter();
    captures.extend(args.by_ref().take(required));
    let remainder_ownership = argument_ownership
        .map(|ownership| ownership.iter().copied().skip(required).collect())
        .unwrap_or_default();
    PreparedApply::Call {
        function,
        args: captures,
        remainder: args.collect(),
        remainder_ownership,
    }
}

fn push_call(
    program: &ValidatedProgram,
    stack: &mut Vec<Frame>,
    function: FunctionId,
    args: Vec<Obj>,
    return_to: ReturnTo,
    max_stack_depth: u64,
    location: StepLocation,
) -> Result<u64, Stop> {
    let next_len = stack.len().checked_add(1).ok_or_else(|| {
        Stop::InternalFault(InternalFault::new(
            "FLBC-RESOURCE-ACCOUNTING",
            "stack length overflowed",
        ))
    })?;
    let next_depth = u64::try_from(next_len).map_err(|_| {
        Stop::InternalFault(InternalFault::new(
            "FLBC-RESOURCE-ACCOUNTING",
            "stack depth does not fit the resource counter",
        ))
    })?;
    if next_depth > max_stack_depth {
        return Err(stack_exhausted(
            max_stack_depth,
            next_depth,
            &location.to_string(),
        ));
    }
    let callee = program.function(function).ok_or_else(|| {
        Stop::InternalFault(InternalFault::new(
            "FLBC-VALIDATED-TARGET",
            format!("validated call target {} disappeared", function.get()),
        ))
    })?;
    if args.len() != usize::from(callee.arity) {
        return Err(Stop::InternalFault(InternalFault::new(
            "FLBC-VALIDATED-ARITY",
            format!(
                "function {} received {} arguments after validation, expected {}",
                function.get(),
                args.len(),
                callee.arity
            ),
        )));
    }
    let mut registers = empty_registers(callee.register_count);
    for (slot, value) in registers.iter_mut().zip(args) {
        *slot = Some(value);
    }
    stack.push(Frame {
        function,
        pc: 0,
        registers,
        return_to: Some(return_to),
        pending_tail_return: None,
    });
    Ok(next_depth)
}

const MAX_RECYCLED_REGISTER_BUFFERS: usize = 64;

#[inline]
fn recycle_registers(pool: &mut Vec<Vec<Option<Obj>>>, mut registers: Vec<Option<Obj>>) {
    for slot in &mut registers {
        if slot.is_some() {
            *slot = None;
        }
    }
    if pool.len() < MAX_RECYCLED_REGISTER_BUFFERS {
        pool.push(registers);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "the interpreter loop holds the stack, register pool and limits in separate locals"
)]
fn push_call_inline(
    program: &ValidatedProgram,
    stack: &mut Vec<Frame>,
    pool: &mut Vec<Vec<Option<Obj>>>,
    function: FunctionId,
    args: &mut [Option<Obj>],
    return_to: ReturnTo,
    max_stack_depth: u64,
    location: StepLocation,
) -> Result<u64, Stop> {
    let next_len = stack.len().checked_add(1).ok_or_else(|| {
        Stop::InternalFault(InternalFault::new(
            "FLBC-RESOURCE-ACCOUNTING",
            "stack length overflowed",
        ))
    })?;
    let next_depth = u64::try_from(next_len).map_err(|_| {
        Stop::InternalFault(InternalFault::new(
            "FLBC-RESOURCE-ACCOUNTING",
            "stack depth does not fit the resource counter",
        ))
    })?;
    if next_depth > max_stack_depth {
        return Err(stack_exhausted(
            max_stack_depth,
            next_depth,
            &location.to_string(),
        ));
    }
    let callee = program.function(function).ok_or_else(|| {
        Stop::InternalFault(InternalFault::new(
            "FLBC-VALIDATED-TARGET",
            format!("validated call target {} disappeared", function.get()),
        ))
    })?;
    if args.len() != usize::from(callee.arity) {
        return Err(Stop::InternalFault(InternalFault::new(
            "FLBC-VALIDATED-ARITY",
            format!(
                "function {} received {} arguments after validation, expected {}",
                function.get(),
                args.len(),
                callee.arity
            ),
        )));
    }
    let register_count = usize::from(callee.register_count);
    let mut registers = if let Some(mut recycled) = pool.pop() {
        if register_count > recycled.len() {
            recycled.reserve_exact(register_count - recycled.len());
        }
        recycled.resize_with(register_count, || None);
        recycled
    } else {
        empty_registers(callee.register_count)
    };
    for (slot, value) in registers.iter_mut().zip(args.iter_mut()) {
        *slot = value.take();
    }
    stack.push(Frame {
        function,
        pc: 0,
        registers,
        return_to: Some(return_to),
        pending_tail_return: None,
    });
    Ok(next_depth)
}

fn current_frame(stack: &[Frame]) -> Result<&Frame, Stop> {
    stack.last().ok_or_else(|| {
        Stop::InternalFault(InternalFault::new(
            "FLBC-FRAME-STACK",
            "execution attempted to read an empty frame stack",
        ))
    })
}

fn current_frame_mut(stack: &mut [Frame]) -> Result<&mut Frame, Stop> {
    stack.last_mut().ok_or_else(|| {
        Stop::InternalFault(InternalFault::new(
            "FLBC-FRAME-STACK",
            "execution attempted to mutate an empty frame stack",
        ))
    })
}

fn empty_registers(count: u16) -> Vec<Option<Obj>> {
    std::iter::repeat_with(|| None)
        .take(usize::from(count))
        .collect()
}

fn usage(steps: u64, peak_stack_depth: u64) -> ExecutionUsage {
    ExecutionUsage {
        steps,
        system_polls: steps,
        peak_stack_depth,
    }
}

fn execution_steps_exhausted(allowed: u64, observed: u64, location: &str) -> Stop {
    Stop::Inconclusive(
        Inconclusive::resource(ResourceUsage {
            reason: ResourceReason::ExecutionSteps,
            allowed,
            observed,
        })
        .with_progress(location),
    )
}

fn heartbeat_exhausted(consumed: u64, limit: u64, location: &str) -> Stop {
    Stop::Inconclusive(
        Inconclusive::resource(ResourceUsage {
            reason: ResourceReason::Heartbeats { consumed, limit },
            allowed: limit,
            observed: consumed,
        })
        .with_progress(location),
    )
}

fn stack_exhausted(allowed: u64, observed: u64, location: &str) -> Stop {
    Stop::Inconclusive(
        Inconclusive::resource(ResourceUsage {
            reason: ResourceReason::RecursionDepth { limit: allowed },
            allowed,
            observed,
        })
        .with_progress(location),
    )
}

fn nat_magnitude_exhausted(allowed: u64, observed: u64, location: &str) -> Stop {
    Stop::Inconclusive(
        Inconclusive::resource(ResourceUsage {
            reason: ResourceReason::Memory {
                limit_bytes: allowed,
            },
            allowed,
            observed,
        })
        .with_progress(location),
    )
}

fn mirror_resource_exhausted(resource: &'static str, allowed: u64, observed: u64) -> Stop {
    Stop::Inconclusive(
        Inconclusive::resource(ResourceUsage {
            reason: if resource.ends_with("bytes") {
                ResourceReason::Memory {
                    limit_bytes: allowed,
                }
            } else {
                ResourceReason::StructuralBudget {
                    unit: fln_core::diag::StructuralUnit::ProducedNodes,
                }
            },
            allowed,
            observed,
        })
        .with_progress(format!("native Mirror {resource}")),
    )
}

// These ceilings bound the new getLine implementation only. They are not
// Lean heartbeats, Nat arithmetic limits, or a claim of unbounded file IO.
const MAX_FILE_READ_INPUT_BYTES: usize = 16 * 1024 * 1024;
const MAX_FILE_READ_OUTPUT_BYTES: usize = 16 * 1024 * 1024;

// Counted reads are also materialized into checked logical ByteArray values
// by the source bridge. Bound this separate per-read expansion before fread;
// larger requests are resource nonanswers, never truncated successes.
const MAX_FILE_READ_CHUNK_BYTES: usize = 64 * 1024;

fn file_read_failure(error: FileReadError) -> IntrinsicFailure {
    match error {
        FileReadError::InputLimit { .. }
        | FileReadError::OutputLimit { .. }
        | FileReadError::Allocation { .. } => IntrinsicFailure::FileReadResource(error),
        _ => VmRefusal::NativeFileRead { error }.into(),
    }
}

fn file_read_exhausted(error: FileReadError, location: &str) -> Stop {
    let (dimension, limit, observed, consumed) = match error {
        FileReadError::InputLimit {
            limit,
            observed,
            bytes_consumed,
        } => ("input", limit, observed, bytes_consumed),
        FileReadError::OutputLimit {
            limit,
            observed,
            bytes_consumed,
        } => ("recovered UTF-8 output", limit, observed, bytes_consumed),
        FileReadError::Allocation {
            requested,
            bytes_consumed,
        } => {
            return Stop::Inconclusive(Inconclusive::dependency_unavailable(format!(
                "host buffer allocation for file read: requested {requested} bytes after consuming {bytes_consumed} file bytes at {location}"
            )));
        }
        _ => {
            return Stop::InternalFault(InternalFault::new(
                "FLBC-FILE-READ-RESOURCE",
                "non-resource file failure reached resource handler",
            ));
        }
    };
    Stop::Inconclusive(
        Inconclusive::resource(ResourceUsage {
            reason: ResourceReason::Memory {
                limit_bytes: limit as u64,
            },
            allowed: limit as u64,
            observed: observed as u64,
        })
        .with_progress(format!(
            "file read {dimension} after consuming {consumed} file bytes at {location}"
        )),
    )
}

fn advance(frame: &mut Frame) -> Result<(), Stop> {
    frame.pc = frame.pc.checked_add(1).ok_or_else(|| {
        Stop::InternalFault(InternalFault::new(
            "FLBC-VALIDATED-PC",
            "program counter overflowed",
        ))
    })?;
    Ok(())
}

fn register(frame: &Frame, register: Register) -> Result<&Obj, Stop> {
    frame
        .registers
        .get(register.index())
        .and_then(Option::as_ref)
        .ok_or_else(|| {
            Stop::InternalFault(InternalFault::new(
                "FLBC-VALIDATED-REGISTER",
                format!(
                    "function {} pc {} read missing register {}",
                    frame.function.get(),
                    frame.pc,
                    register.get()
                ),
            ))
        })
}

fn clone_register(frame: &Frame, register_id: Register) -> Result<Obj, Stop> {
    register(frame, register_id).map(Obj::clone_ref)
}

fn clone_registers(
    frame: &Frame,
    registers: impl IntoIterator<Item = Register>,
) -> Result<Vec<Obj>, Stop> {
    registers
        .into_iter()
        .map(|register_id| clone_register(frame, register_id))
        .collect()
}

/// Live [`IntrinsicRegistry`] populated once from [`EXTERN_ROWS`] and wired
/// directly into [`resolve_intrinsic_plan`] so bijection accounting reflects
/// the interpreter's actual dispatch surface (bead `franken_lean-z8j.1.24`).
pub fn interpreter_registry() -> &'static IntrinsicRegistry {
    static REGISTRY: OnceLock<IntrinsicRegistry> = OnceLock::new();
    REGISTRY.get_or_init(|| {
        let mut registry = IntrinsicRegistry::new();
        for generated in EXTERN_ROWS {
            if IntrinsicImplementation::for_row(generated.id)
                != IntrinsicImplementation::Unsupported
            {
                registry
                    .register(IntrinsicImpl {
                        row: generated.id,
                        name: generated.symbol,
                    })
                    .expect("interpreter_registry rows come directly from EXTERN_ROWS without duplicates");
            }
        }
        registry
    })
}

fn resolve_intrinsic_plan(
    row: &str,
    declared_arguments: &[ArgumentOwnership],
    declared_result: ResultOwnership,
) -> Result<IntrinsicPlan, VmRefusal> {
    if let Some(mirror) = crate::macro_native::row_for_id(row) {
        if mirror.borrowed.len() != declared_arguments.len() {
            return Err(VmRefusal::IntrinsicArity {
                row: row.to_owned(),
                expected: mirror.borrowed.len(),
                actual: declared_arguments.len(),
            });
        }
        for (argument, (expected, actual)) in mirror
            .argument_ownership()
            .into_iter()
            .zip(declared_arguments.iter().copied())
            .enumerate()
        {
            if expected != actual {
                return Err(VmRefusal::IntrinsicOwnershipMismatch {
                    row: row.to_owned(),
                    argument,
                    expected,
                    actual,
                });
            }
        }
        let expected = mirror.result_ownership();
        if expected != declared_result {
            return Err(VmRefusal::IntrinsicResultOwnershipMismatch {
                row: row.to_owned(),
                expected,
                actual: declared_result,
            });
        }
        return Ok(IntrinsicPlan {
            row: mirror.id,
            implementation: IntrinsicImplementation::for_row(mirror.id),
        });
    }
    let verdict = match interpreter_registry().resolve(row) {
        Ok(verdict) => verdict,
        Err(DispatchRefusal::UnknownRow { .. }) => {
            return Err(VmRefusal::UnknownIntrinsic {
                row: row.to_string(),
            });
        }
        Err(_) => {
            return Err(VmRefusal::UnknownIntrinsic {
                row: row.to_string(),
            });
        }
    };
    let generated = EXTERN_ROWS
        .iter()
        .find(|generated| generated.id == row)
        .ok_or_else(|| VmRefusal::UnknownIntrinsic {
            row: row.to_string(),
        })?;
    let ownership = ExternOwnership::parse(generated.ownership).map_err(|error| {
        VmRefusal::IntrinsicOwnershipContract {
            row: row.to_string(),
            reason: error.message().to_string(),
        }
    })?;
    let expected_arguments = diagnostics::argument_ownership(generated, declared_arguments.len())
        .unwrap_or_else(|| ownership.argument_ownership(declared_arguments.len()))
        .map_err(|error| VmRefusal::IntrinsicOwnershipContract {
            row: row.to_string(),
            reason: error.message().to_string(),
        })?;
    if let Some((argument, (expected, actual))) = expected_arguments
        .into_iter()
        .map(runtime_argument_ownership)
        .zip(declared_arguments.iter().copied())
        .enumerate()
        .find(|(_, (expected, actual))| expected != actual)
    {
        return Err(VmRefusal::IntrinsicOwnershipMismatch {
            row: row.to_string(),
            argument,
            expected,
            actual,
        });
    }
    let expected_result =
        ownership
            .result_ownership()
            .map_err(|error| VmRefusal::IntrinsicOwnershipContract {
                row: row.to_string(),
                reason: error.message().to_string(),
            })?;
    let expected_result = match expected_result {
        ContractResultOwnership::Owned => ResultOwnership::Owned,
        ContractResultOwnership::Borrowed => ResultOwnership::Borrowed,
        ContractResultOwnership::Scalar => ResultOwnership::Scalar,
        ContractResultOwnership::RawObject => ResultOwnership::RawObject,
    };
    if expected_result != declared_result {
        return Err(VmRefusal::IntrinsicResultOwnershipMismatch {
            row: row.to_string(),
            expected: expected_result,
            actual: declared_result,
        });
    }
    let implementation = match verdict {
        ResolveVerdict::Resolved(entry) => IntrinsicImplementation::for_row(entry.row),
        ResolveVerdict::NotImplemented => IntrinsicImplementation::Unsupported,
    };
    Ok(IntrinsicPlan {
        row: generated.id,
        implementation,
    })
}

const fn runtime_argument_ownership(ownership: ContractArgumentOwnership) -> ArgumentOwnership {
    match ownership {
        ContractArgumentOwnership::Borrowed => ArgumentOwnership::Borrowed,
        ContractArgumentOwnership::Owned => ArgumentOwnership::Owned,
        ContractArgumentOwnership::Unique => ArgumentOwnership::Unique,
        ContractArgumentOwnership::Scalar => ArgumentOwnership::Scalar,
    }
}

fn finish_intrinsic_result(
    row: &str,
    expected: ResultOwnership,
    result: IntrinsicResult,
) -> Result<Obj, VmRefusal> {
    let actual = result.ownership();
    if actual != expected {
        return Err(VmRefusal::IntrinsicResultImplementationMismatch {
            row: row.to_string(),
            expected,
            actual,
        });
    }
    let value = result.into_object();
    // Only a scalar result has a representation to check; classifying the
    // row by its text is skipped for every other ownership.
    if expected != ResultOwnership::Scalar {
        return Ok(value);
    }
    let scalar = ScalarResult::of(row);
    if !scalar.describes(&value) {
        return Err(VmRefusal::IntrinsicResultKind {
            row: row.to_string(),
            expected: match scalar {
                ScalarResult::Tagged => "tagged scalar",
                ScalarResult::Float(_) | ScalarResult::Wide => {
                    "the row's boxed or immediate scalar representation"
                }
            },
            actual: value_kind(&value),
        });
    }
    Ok(value)
}

/// The representation of a row's `Scalar` result.
#[derive(Clone, Copy, Debug)]
enum ScalarResult {
    Float(floats::Intrinsic),
    /// 64 bits in a box.
    Wide,
    Tagged,
}

impl ScalarResult {
    fn of(row: &str) -> Self {
        if let Some(intrinsic) = floats::Intrinsic::for_row(row) {
            return Self::Float(intrinsic);
        }
        let boxed_integer = floats::boxed_integer_result(row)
            || strings::Intrinsic::for_row(row).is_some_and(strings::Intrinsic::has_wide_result)
            || float_arrays::Intrinsic::for_row(row)
                .is_some_and(float_arrays::Intrinsic::has_wide_result)
            || matches!(
                row,
                "extern:Bool.toUInt64"
                    | "extern:Bool.toUSize"
                    | "extern:Bool.toInt64"
                    | "extern:Bool.toISize"
                    | "extern:ByteArray.hash"
                    | "extern:ByteArray.usize"
                    | "extern:Array.usize"
                    | "extern:Lean.Expr.data"
                    | "mirror:Lean.Name.hash._override"
            );
        if boxed_integer {
            Self::Wide
        } else {
            Self::Tagged
        }
    }

    fn describes(self, value: &Obj) -> bool {
        match self {
            Self::Float(intrinsic) => intrinsic.result_kind_matches(value),
            Self::Wide => floats::wide_argument(value, "wide scalar result", 0).is_ok(),
            Self::Tagged => value.is_scalar(),
        }
    }
}

fn matches_callable_result_ownership(expected: CallableResultOwnership, value: &Obj) -> bool {
    match expected {
        CallableResultOwnership::Owned => !value.is_scalar(),
        CallableResultOwnership::Scalar => value.is_scalar(),
        // Schema v12: a Nat is a tagged scalar or a nonnegative mpz.
        // A String/Array/ctor is not a Nat just because the union exists.
        CallableResultOwnership::OwnedOrScalar => is_nat_abi(value),
        // Schema v16 explicitly permits any erased ABI representation. The
        // register already owns this Obj; returning it transfers that handle
        // without changing its tag, representation, or reference count.
        CallableResultOwnership::Erased => true,
    }
}

fn check_native_callable_result(
    expected: CallableResultOwnership,
    value: &Obj,
) -> Result<(), VmRefusal> {
    if !matches_callable_result_ownership(expected, value) {
        return Err(VmRefusal::TypeMismatch {
            operation: "native-apply-result",
            argument: 0,
            expected: expected.token(),
            actual: value_kind(value),
        });
    }
    Ok(())
}

fn finish_callable_result(
    function: FunctionId,
    expected: CallableResultOwnership,
    value: Obj,
) -> Result<Obj, VmRefusal> {
    if !matches_callable_result_ownership(expected, &value) {
        return Err(VmRefusal::CallableResultKind {
            function,
            expected,
            actual: value_kind(&value),
        });
    }
    Ok(value)
}

/// Lean `Nat` at the ABI: small values are tagged scalars; large values are
/// nonnegative mpz objects. Negative mpz is `Int`, not `Nat`.
fn is_nat_abi(value: &Obj) -> bool {
    if value.is_scalar() {
        return true;
    }
    if value_kind(value) != ValueKind::Mpz {
        return false;
    }
    matches!(value.try_mpz_view(), Some((_, size, _)) if size >= 0)
}

const MAX_SMALL_NAT_USIZE: usize = usize::MAX >> 1;

/// Zero-allocation fast path for hot tagged-scalar `Nat` intrinsics.
///
/// Returns `true` iff the instruction completed completely in place (including
/// exact ownership consumption and destination write). Any edge case — non-scalar
/// operand, bignum overflow past `MAX_SMALL_NAT_USIZE`, low `max_nat_magnitude_bytes`
/// limit, missing register, double-consume register aliasing, or unexpected
/// `result_ownership` — returns `false` without mutating `frame`, falling back
/// to the canonical slow path.
#[inline]
fn try_fast_scalar_nat_intrinsic(
    frame: &mut Frame,
    dst: Register,
    implementation: IntrinsicImplementation,
    args: &[Register],
    argument_ownership: &[ArgumentOwnership],
    result_ownership: ResultOwnership,
    max_nat_magnitude_bytes: u64,
) -> bool {
    let dst_idx = dst.index();
    if dst_idx >= frame.registers.len() {
        return false;
    }
    match args.len() {
        2 if argument_ownership.len() == 2 => {
            let r0 = args[0].index();
            let r1 = args[1].index();
            let c0 = argument_ownership[0].consumes();
            let c1 = argument_ownership[1].consumes();
            if r0 == r1 && c0 && c1 {
                return false;
            }
            let (Some(Some(a)), Some(Some(b))) = (frame.registers.get(r0), frame.registers.get(r1))
            else {
                return false;
            };
            if !a.is_scalar() || !b.is_scalar() {
                return false;
            }
            let av = a.unbox();
            let bv = b.unbox();
            let result = match implementation {
                IntrinsicImplementation::NatAdd
                    if result_ownership == ResultOwnership::Owned
                        && max_nat_magnitude_bytes >= 8 =>
                {
                    let sum = av + bv;
                    if sum > MAX_SMALL_NAT_USIZE {
                        return false;
                    }
                    sum
                }
                IntrinsicImplementation::NatSub if result_ownership == ResultOwnership::Owned => {
                    av.saturating_sub(bv)
                }
                IntrinsicImplementation::NatMul
                    if result_ownership == ResultOwnership::Owned
                        && max_nat_magnitude_bytes >= 16 =>
                {
                    let Some(prod) = av.checked_mul(bv) else {
                        return false;
                    };
                    if prod > MAX_SMALL_NAT_USIZE {
                        return false;
                    }
                    prod
                }
                IntrinsicImplementation::NatDiv | IntrinsicImplementation::NatDivExact
                    if result_ownership == ResultOwnership::Owned =>
                {
                    av.checked_div(bv).unwrap_or(0)
                }
                IntrinsicImplementation::NatMod | IntrinsicImplementation::NatModCore
                    if result_ownership == ResultOwnership::Owned =>
                {
                    if bv == 0 {
                        av
                    } else {
                        av % bv
                    }
                }
                IntrinsicImplementation::NatLand if result_ownership == ResultOwnership::Owned => {
                    av & bv
                }
                IntrinsicImplementation::NatLor if result_ownership == ResultOwnership::Owned => {
                    av | bv
                }
                IntrinsicImplementation::NatXor if result_ownership == ResultOwnership::Owned => {
                    av ^ bv
                }
                IntrinsicImplementation::NatBeq | IntrinsicImplementation::NatDecEq
                    if result_ownership == ResultOwnership::Scalar =>
                {
                    usize::from(av == bv)
                }
                IntrinsicImplementation::NatBle | IntrinsicImplementation::NatDecLe
                    if result_ownership == ResultOwnership::Scalar =>
                {
                    usize::from(av <= bv)
                }
                IntrinsicImplementation::NatDecLt
                    if result_ownership == ResultOwnership::Scalar =>
                {
                    usize::from(av < bv)
                }
                IntrinsicImplementation::StrictAnd
                    if result_ownership == ResultOwnership::Scalar && av <= 1 && bv <= 1 =>
                {
                    av & bv
                }
                IntrinsicImplementation::StrictOr
                    if result_ownership == ResultOwnership::Scalar && av <= 1 && bv <= 1 =>
                {
                    av | bv
                }
                IntrinsicImplementation::UInt8Add
                    if result_ownership == ResultOwnership::Scalar && av <= 0xFF && bv <= 0xFF =>
                {
                    usize::from((av as u8).wrapping_add(bv as u8))
                }
                IntrinsicImplementation::UInt8Sub
                    if result_ownership == ResultOwnership::Scalar && av <= 0xFF && bv <= 0xFF =>
                {
                    usize::from((av as u8).wrapping_sub(bv as u8))
                }
                IntrinsicImplementation::UInt8Mul
                    if result_ownership == ResultOwnership::Scalar && av <= 0xFF && bv <= 0xFF =>
                {
                    usize::from((av as u8).wrapping_mul(bv as u8))
                }
                IntrinsicImplementation::UInt8DecEq
                    if result_ownership == ResultOwnership::Scalar && av <= 0xFF && bv <= 0xFF =>
                {
                    usize::from(av == bv)
                }
                IntrinsicImplementation::UInt8DecLe
                    if result_ownership == ResultOwnership::Scalar && av <= 0xFF && bv <= 0xFF =>
                {
                    usize::from(av <= bv)
                }
                IntrinsicImplementation::UInt8DecLt
                    if result_ownership == ResultOwnership::Scalar && av <= 0xFF && bv <= 0xFF =>
                {
                    usize::from(av < bv)
                }
                IntrinsicImplementation::UInt32Add
                    if result_ownership == ResultOwnership::Scalar
                        && av <= u32::MAX as usize
                        && bv <= u32::MAX as usize =>
                {
                    (av as u32).wrapping_add(bv as u32) as usize
                }
                IntrinsicImplementation::UInt32Sub
                    if result_ownership == ResultOwnership::Scalar
                        && av <= u32::MAX as usize
                        && bv <= u32::MAX as usize =>
                {
                    (av as u32).wrapping_sub(bv as u32) as usize
                }
                IntrinsicImplementation::UInt32Mul
                    if result_ownership == ResultOwnership::Scalar
                        && av <= u32::MAX as usize
                        && bv <= u32::MAX as usize =>
                {
                    (av as u32).wrapping_mul(bv as u32) as usize
                }
                IntrinsicImplementation::UInt32DecEq
                    if result_ownership == ResultOwnership::Scalar
                        && av <= u32::MAX as usize
                        && bv <= u32::MAX as usize =>
                {
                    usize::from(av == bv)
                }
                IntrinsicImplementation::UInt32DecLe
                    if result_ownership == ResultOwnership::Scalar
                        && av <= u32::MAX as usize
                        && bv <= u32::MAX as usize =>
                {
                    usize::from(av <= bv)
                }
                IntrinsicImplementation::UInt32DecLt
                    if result_ownership == ResultOwnership::Scalar
                        && av <= u32::MAX as usize
                        && bv <= u32::MAX as usize =>
                {
                    usize::from(av < bv)
                }
                _ => return false,
            };
            if c0 {
                frame.registers[r0] = None;
            }
            if c1 {
                frame.registers[r1] = None;
            }
            frame.registers[dst_idx] = Some(Obj::mk_nat(result));
            true
        }
        1 if argument_ownership.len() == 1 => {
            let r0 = args[0].index();
            let c0 = argument_ownership[0].consumes();
            let Some(Some(a)) = frame.registers.get(r0) else {
                return false;
            };
            if !a.is_scalar() {
                return false;
            }
            let av = a.unbox();
            let result = match implementation {
                IntrinsicImplementation::NatPred if result_ownership == ResultOwnership::Owned => {
                    av.saturating_sub(1)
                }
                IntrinsicImplementation::NatLog2 if result_ownership == ResultOwnership::Owned => {
                    if av == 0 {
                        0
                    } else {
                        (usize::BITS - 1 - av.leading_zeros()) as usize
                    }
                }
                _ => return false,
            };
            if c0 {
                frame.registers[r0] = None;
            }
            frame.registers[dst_idx] = Some(Obj::mk_nat(result));
            true
        }
        _ => false,
    }
}

/// Zero-allocation stack-buffer variant of [`transfer_arguments`] for small
/// argument counts (`<= N`). Preserves identical validation order and
/// `consumed_then_borrowed` aliasing semantics.
#[inline]
fn transfer_arguments_inline<const N: usize>(
    frame: &mut Frame,
    registers: &[Register],
    ownership: &[ArgumentOwnership],
    out: &mut [Option<Obj>; N],
) -> Result<usize, Stop> {
    let count = registers.len().min(ownership.len());
    // Unrolled fast paths for the 1-arg and 2-arg call shapes that dominate
    // tight recursive Lean loops (e.g., `sumTo n acc`, `foldl`, `List.map`).
    if count == 1 {
        let r0 = registers[0];
        out[0] = Some(if ownership[0].consumes() {
            take_register(frame, r0)?
        } else {
            clone_register(frame, r0)?
        });
        return Ok(1);
    }
    if count == 2 {
        let r0 = registers[0];
        let r1 = registers[1];
        if r0 != r1 {
            let i0 = r0.index();
            let i1 = r1.index();
            if i0 < frame.registers.len()
                && i1 < frame.registers.len()
                && frame.registers[i0].is_some()
                && frame.registers[i1].is_some()
            {
                out[0] = if ownership[0].consumes() {
                    frame.registers[i0].take()
                } else {
                    frame.registers[i0].as_ref().map(Obj::clone_ref)
                };
                out[1] = if ownership[1].consumes() {
                    frame.registers[i1].take()
                } else {
                    frame.registers[i1].as_ref().map(Obj::clone_ref)
                };
                return Ok(2);
            }
        }
    }
    let mut consumed_then_borrowed = false;
    for later in 1..count {
        if !ownership[later].consumes() {
            let reg = registers[later];
            for earlier in 0..later {
                if registers[earlier] == reg && ownership[earlier].consumes() {
                    consumed_then_borrowed = true;
                    break;
                }
            }
            if consumed_then_borrowed {
                break;
            }
        }
    }
    if !consumed_then_borrowed {
        for pass_consumes in [false, true] {
            for i in 0..count {
                if ownership[i].consumes() == pass_consumes {
                    register(frame, registers[i])?;
                }
            }
        }
        for i in 0..count {
            out[i] = Some(if ownership[i].consumes() {
                take_register(frame, registers[i])?
            } else {
                clone_register(frame, registers[i])?
            });
        }
        return Ok(count);
    }
    for i in 0..count {
        if !ownership[i].consumes() {
            out[i] = Some(clone_register(frame, registers[i])?);
        }
    }
    for i in 0..count {
        if ownership[i].consumes() {
            register(frame, registers[i])?;
        }
    }
    for i in 0..count {
        if ownership[i].consumes() {
            out[i] = Some(take_register(frame, registers[i])?);
        }
    }
    Ok(count)
}

fn transfer_intrinsic_arguments(
    frame: &mut Frame,
    registers: &[Register],
    ownership: &[ArgumentOwnership],
) -> Result<Vec<Obj>, Stop> {
    transfer_arguments(
        frame,
        registers,
        ownership,
        "FLBC-INTRINSIC-ARGUMENTS",
        "intrinsic",
    )
}

fn transfer_call_arguments(
    frame: &mut Frame,
    registers: &[Register],
    ownership: &[ArgumentOwnership],
) -> Result<Vec<Obj>, Stop> {
    transfer_arguments(
        frame,
        registers,
        ownership,
        "FLBC-CALL-ARGUMENTS",
        "direct-call",
    )
}

fn transfer_closure_captures(
    frame: &mut Frame,
    registers: &[Register],
    ownership: &[ArgumentOwnership],
) -> Result<Vec<Obj>, Stop> {
    transfer_arguments(
        frame,
        registers,
        ownership,
        "FLBC-CLOSURE-CAPTURES",
        "closure capture",
    )
}

fn transfer_apply_arguments(
    frame: &mut Frame,
    registers: &[Register],
    ownership: &[ArgumentOwnership],
) -> Result<Vec<Obj>, Stop> {
    transfer_arguments(frame, registers, ownership, "FLBC-APPLY-ARGUMENTS", "Apply")
}

fn transfer_arguments(
    frame: &mut Frame,
    registers: &[Register],
    ownership: &[ArgumentOwnership],
    fault_code: &'static str,
    boundary: &'static str,
) -> Result<Vec<Obj>, Stop> {
    let consumes = |index: usize| ownership.get(index).is_some_and(|d| d.consumes());
    // Order is observable only when a register consumed by one operand is
    // read borrowed by a later one: the retained copy must be taken first.
    let consumed_then_borrowed = registers.iter().enumerate().any(|(later, register_id)| {
        later < ownership.len()
            && !consumes(later)
            && registers[..later]
                .iter()
                .enumerate()
                .any(|(earlier, other)| other == register_id && consumes(earlier))
    });
    if !consumed_then_borrowed {
        // Report a missing register exactly as the two-phase path does:
        // every borrowed operand first, then every consumed one.
        for pass_consumes in [false, true] {
            for (register_id, disposition) in
                registers.iter().copied().zip(ownership.iter().copied())
            {
                if disposition.consumes() == pass_consumes {
                    register(frame, register_id)?;
                }
            }
        }
        let mut values = Vec::new();
        values.try_reserve_exact(registers.len()).map_err(|_| {
            Stop::InternalFault(InternalFault::new(
                fault_code,
                format!(
                    "could not reserve {} transferred {boundary} arguments",
                    registers.len()
                ),
            ))
        })?;
        for (register_id, disposition) in registers.iter().copied().zip(ownership.iter().copied()) {
            values.push(if disposition.consumes() {
                take_register(frame, register_id)?
            } else {
                clone_register(frame, register_id)?
            });
        }
        return Ok(values);
    }
    let mut borrowed = Vec::new();
    borrowed.try_reserve_exact(registers.len()).map_err(|_| {
        Stop::InternalFault(InternalFault::new(
            fault_code,
            format!(
                "could not reserve {} borrowed {boundary} argument slots",
                registers.len()
            ),
        ))
    })?;
    borrowed.resize_with(registers.len(), || None::<Obj>);
    for (index, (register_id, disposition)) in registers
        .iter()
        .copied()
        .zip(ownership.iter().copied())
        .enumerate()
    {
        if !disposition.consumes() {
            borrowed[index] = Some(clone_register(frame, register_id)?);
        }
    }
    for (register_id, disposition) in registers.iter().copied().zip(ownership.iter().copied()) {
        if disposition.consumes() {
            register(frame, register_id)?;
        }
    }

    let mut values = Vec::new();
    values.try_reserve_exact(registers.len()).map_err(|_| {
        Stop::InternalFault(InternalFault::new(
            fault_code,
            format!(
                "could not reserve {} transferred {boundary} arguments",
                registers.len()
            ),
        ))
    })?;
    for (index, (register_id, disposition)) in registers
        .iter()
        .copied()
        .zip(ownership.iter().copied())
        .enumerate()
    {
        if disposition.consumes() {
            values.push(take_register(frame, register_id)?);
        } else {
            values.push(borrowed[index].take().ok_or_else(|| {
                Stop::InternalFault(InternalFault::new(
                    fault_code,
                    format!("borrowed {boundary} argument {index} was not prepared"),
                ))
            })?);
        }
    }
    Ok(values)
}

fn take_register(frame: &mut Frame, register: Register) -> Result<Obj, Stop> {
    frame
        .registers
        .get_mut(register.index())
        .and_then(Option::take)
        .ok_or_else(|| {
            Stop::InternalFault(InternalFault::new(
                "FLBC-VALIDATED-REGISTER",
                format!(
                    "function {} pc {} moved missing register {}",
                    frame.function.get(),
                    frame.pc,
                    register.get()
                ),
            ))
        })
}

fn set_register(frame: &mut Frame, register: Register, value: Obj) -> Result<(), Stop> {
    let slot = frame.registers.get_mut(register.index()).ok_or_else(|| {
        Stop::InternalFault(InternalFault::new(
            "FLBC-VALIDATED-REGISTER",
            format!(
                "function {} pc {} wrote missing register {}",
                frame.function.get(),
                frame.pc,
                register.get()
            ),
        ))
    })?;
    *slot = Some(value);
    Ok(())
}

fn finish_abi_bignum_result(
    value: Obj,
    max_nat_magnitude_bytes: u64,
) -> Result<IntrinsicResult, IntrinsicFailure> {
    if let Some((_, _, limbs)) = value.try_mpz_view() {
        let bits = BigNatView::from_limbs_le(limbs).bit_length();
        ensure_nat_bits(max_nat_magnitude_bytes, u128::from(bits))?;
    }
    Ok(IntrinsicResult::owned(value))
}

fn invoke_intrinsic(
    implementation: IntrinsicImplementation,
    row: &str,
    args: Vec<Obj>,
    max_nat_magnitude_bytes: u64,
) -> Result<IntrinsicResult, IntrinsicFailure> {
    let max_nat_magnitude_bytes = max_nat_magnitude_bytes.min(
        u64::try_from(MAX_LIMBS)
            .expect("the bignum limb ceiling fits u64")
            .saturating_mul(8),
    );
    if implementation == IntrinsicImplementation::VoidMk {
        // The pin's lean_void_mk consumes any owned ABI value before returning
        // lean_box(0). Keep its argument evaluation and ownership transfer;
        // the resulting inert token does not retain the discarded object.
        let [value] = exact_owned_args(row, args)?;
        drop(value);
        return Ok(IntrinsicResult::owned(Obj::mk_nat(0)));
    }
    // The validated row has already transferred owned operands out of their
    // registers. Keep those handles owned here: borrowing and cloning them
    // again would make every unique array or string look shared at its
    // mutation boundary.
    if implementation == IntrinsicImplementation::StringAppend {
        expect_arity(row, &args, 2)?;
        // Only the appended text is scanned: the other operand's bytes were
        // checked when that string was made, and it may be long.
        string_data(&args[0], "String.append", 0)?;
        string_bytes(&args[1], "String.append", 1)?;
        let mut args = args.into_iter();
        let lhs = args.next().expect("checked string append arity");
        let rhs = args.next().expect("checked string append arity");
        return lhs
            .try_string_append(&rhs)
            .map(IntrinsicResult::owned)
            .ok_or_else(|| VmRefusal::InvalidStringObject.into());
    }
    if implementation == IntrinsicImplementation::StringPush {
        expect_arity(row, &args, 2)?;
        string_data(&args[0], "String.push", 0)?;
        let scalar = scalar_code_point(&args[1], "String.push", 1)?;
        let pushed = char::from_u32(scalar).ok_or(VmRefusal::NatOverflow {
            operation: "String.push",
        })?;
        let base = args.into_iter().next().expect("checked string push arity");
        return base
            .try_string_append(&Obj::mk_string(pushed.encode_utf8(&mut [0; 4])))
            .map(IntrinsicResult::owned)
            .ok_or_else(|| VmRefusal::InvalidStringObject.into());
    }
    if implementation == IntrinsicImplementation::ArrayPush {
        expect_arity(row, &args, 2)?;
        array_value(&args[0], "Array.push", 0)?;
        let mut args = args.into_iter();
        let array = args.next().expect("checked push arity");
        let value = args.next().expect("checked push arity");
        return array
            .try_array_push(value)
            .map(IntrinsicResult::raw_object)
            .map_err(|_| VmRefusal::InvalidArrayObject.into());
    }
    if let IntrinsicImplementation::ArrayExtra(intrinsic) = implementation {
        return intrinsic.invoke(row, args);
    }
    if let IntrinsicImplementation::FloatArray(intrinsic) = implementation {
        return intrinsic.invoke(row, args);
    }
    if let IntrinsicImplementation::MacroNative(intrinsic) = implementation {
        return intrinsic.invoke_owned_with_lookup(row, args, None, max_nat_magnitude_bytes);
    }
    if implementation == IntrinsicImplementation::ByteArrayPush {
        expect_arity(row, &args, 2)?;
        if value_kind(&args[0]) != ValueKind::ScalarArray {
            return Err(type_mismatch("ByteArray.push", 0, "ByteArray", &args[0]).into());
        }
        if !matches!(args[0].try_borrow_sarray_view(), Some((1, _, _, _))) {
            return Err(VmRefusal::InvalidByteArrayObject.into());
        }
        let value = byte_argument(&args[1], "ByteArray.push", 1)?;
        // Preserve the native push path's owned array and scalar contract.
        let array = args.into_iter().next().expect("checked byte push arity");
        return array
            .try_byte_array_push(value)
            .map(IntrinsicResult::owned)
            .map_err(|_| VmRefusal::InvalidByteArrayObject.into());
    }
    if matches!(
        implementation,
        IntrinsicImplementation::ByteArraySet
            | IntrinsicImplementation::ByteArraySetBang
            | IntrinsicImplementation::ByteArrayUset
    ) {
        expect_arity(row, &args, 3)?;
        let machine_index = implementation == IntrinsicImplementation::ByteArrayUset;
        let operation = if machine_index {
            "ByteArray.uset"
        } else {
            "ByteArray.set"
        };
        let size = byte_array_bytes(&args[0], operation, 0)?.len();
        let index = if machine_index {
            usize_argument(&args[1], operation, 1)?
        } else {
            nat_as_usize(&args[1], operation, 1)?.unwrap_or(usize::MAX)
        };
        // Keep the proof-bearing USize path's precondition order: its index
        // is validated before the new byte, as on the borrowed dispatch path.
        if machine_index && index >= size {
            return Err(VmRefusal::ArrayIndexOutOfBounds { index, size }.into());
        }
        let value = byte_argument(&args[2], operation, 2)?;
        if index >= size && implementation != IntrinsicImplementation::ByteArraySetBang {
            return Err(VmRefusal::ArrayIndexOutOfBounds { index, size }.into());
        }
        let array = args.into_iter().next().expect("checked byte update arity");
        let result = if index < size {
            array
                .try_sarray_set(index, &[value])
                .map_err(|_| VmRefusal::InvalidByteArrayObject)?
        } else {
            array
        };
        return Ok(if machine_index {
            IntrinsicResult::raw_object(result)
        } else {
            IntrinsicResult::owned(result)
        });
    }
    if implementation == IntrinsicImplementation::ByteArrayCopySlice {
        expect_arity(row, &args, 6)?;
        byte_array_bytes(&args[0], "ByteArray.copySlice", 0)?;
        let source_offset = nat_as_usize(&args[1], "ByteArray.copySlice", 1)?.unwrap_or(usize::MAX);
        byte_array_bytes(&args[2], "ByteArray.copySlice", 2)?;
        let destination_offset =
            nat_as_usize(&args[3], "ByteArray.copySlice", 3)?.unwrap_or(usize::MAX);
        let length = nat_as_usize(&args[4], "ByteArray.copySlice", 4)?.unwrap_or(usize::MAX);
        let exact = bool_value(&args[5], "ByteArray.copySlice", 5)?;
        let [source, _, destination, _, _, _] = exact_owned_args(row, args)?;
        return destination
            .try_byte_array_copy_slice(&source, source_offset, destination_offset, length, exact)
            .map(IntrinsicResult::owned)
            .map_err(|_| VmRefusal::InvalidByteArrayObject.into());
    }
    dispatch_intrinsic(implementation, row, &args, max_nat_magnitude_bytes)
}

fn dispatch_intrinsic(
    implementation: IntrinsicImplementation,
    row: &str,
    args: &[Obj],
    max_nat_magnitude_bytes: u64,
) -> Result<IntrinsicResult, IntrinsicFailure> {
    let max_nat_magnitude_bytes = max_nat_magnitude_bytes.min(
        u64::try_from(MAX_LIMBS)
            .expect("the bignum limb ceiling fits u64")
            .saturating_mul(8),
    );
    match implementation {
        IntrinsicImplementation::MacroNative(intrinsic) => {
            intrinsic.invoke_with_lookup(row, args, None, max_nat_magnitude_bytes)
        }
        IntrinsicImplementation::ExprNative(intrinsic) => intrinsic.invoke(row, args),
        IntrinsicImplementation::LevelNative(intrinsic) => intrinsic.invoke(row, args),
        IntrinsicImplementation::NameNative(intrinsic) => intrinsic.invoke(row, args),
        IntrinsicImplementation::PanicCore => diagnostics::panic(row, args),
        IntrinsicImplementation::ArrayConstruction(intrinsic) => intrinsic.invoke(row, args),
        IntrinsicImplementation::RuntimeNative(intrinsic) => intrinsic.invoke(row, args),
        IntrinsicImplementation::ArrayExtra(_)
        | IntrinsicImplementation::FloatArray(_)
        | IntrinsicImplementation::StringAppend
        | IntrinsicImplementation::StringPush
        | IntrinsicImplementation::ArrayPush
        | IntrinsicImplementation::ByteArrayPush
        | IntrinsicImplementation::ByteArraySet
        | IntrinsicImplementation::ByteArraySetBang
        | IntrinsicImplementation::ByteArrayUset
        | IntrinsicImplementation::ByteArrayCopySlice
        | IntrinsicImplementation::VoidMk => {
            unreachable!("owned operations are dispatched before borrowing arguments")
        }
        IntrinsicImplementation::Float(intrinsic) => intrinsic.invoke(row, args),
        IntrinsicImplementation::StringInternal(intrinsic) => {
            intrinsic.invoke(row, args, max_nat_magnitude_bytes)
        }
        IntrinsicImplementation::BoolToSmallWord(operation)
        | IntrinsicImplementation::BoolToWideWord(operation) => {
            expect_arity(row, args, 1)?;
            let value = bool_value(&args[0], operation, 0)?;
            // The pin's conversions all preserve 0/1. The VM carrier follows
            // the destination's scalar ABI, including boxed 64-bit words.
            Ok(
                if matches!(implementation, IntrinsicImplementation::BoolToWideWord(_)) {
                    uint64_result(u64::from(value))
                } else {
                    uint8_result(u8::from(value))
                },
            )
        }
        IntrinsicImplementation::StrictAnd | IntrinsicImplementation::StrictOr => {
            expect_arity(row, args, 2)?;
            let operation = if implementation == IntrinsicImplementation::StrictAnd {
                "strictAnd"
            } else {
                "strictOr"
            };
            // Both arguments must satisfy Bool even when the left operand
            // determines the result.
            let left = bool_value(&args[0], operation, 0)?;
            let right = bool_value(&args[1], operation, 1)?;
            let value = if implementation == IntrinsicImplementation::StrictAnd {
                left && right
            } else {
                left || right
            };
            Ok(uint8_result(u8::from(value)))
        }
        // Nat rows bound directly to Marrow's single-source-of-truth exported
        // `lean_nat_*` ABI (bead franken_lean-z8j.1.24). Golem validates
        // operand tags and charges `max_nat_magnitude_bytes` before calling
        // the ABI primitive so resource exhaustion stays typed `Inconclusive`.
        IntrinsicImplementation::NatAdd => {
            expect_arity(row, args, 2)?;
            if max_nat_magnitude_bytes >= 8 && args[0].is_scalar() && args[1].is_scalar() {
                let sum = args[0].unbox() + args[1].unbox();
                if sum <= MAX_SMALL_NAT_USIZE {
                    return Ok(IntrinsicResult::owned(Obj::mk_nat(sum)));
                }
            }
            with_nat_views(
                &args[0],
                &args[1],
                "Nat.add",
                |left, right| -> Result<(), IntrinsicFailure> {
                    let result_bits = if left.is_zero() && right.is_zero() {
                        0
                    } else {
                        u128::from(left.bit_length().max(right.bit_length())) + 1
                    };
                    ensure_nat_bits(max_nat_magnitude_bytes, result_bits)
                },
            )??;
            finish_abi_bignum_result(
                args[0].abi_nat_binop(AbiNatBinOp::Add, &args[1]),
                max_nat_magnitude_bytes,
            )
        }
        IntrinsicImplementation::NatBeq => {
            expect_arity(row, args, 2)?;
            if args[0].is_scalar() && args[1].is_scalar() {
                return Ok(IntrinsicResult::scalar(Obj::mk_nat(usize::from(
                    args[0].unbox() == args[1].unbox(),
                ))));
            }
            with_nat_views(&args[0], &args[1], "Nat.beq", |_, _| ())?;
            let equal = args[0].abi_nat_cmp(AbiNatCmp::Eq, &args[1]);
            Ok(IntrinsicResult::scalar(Obj::mk_nat(usize::from(equal))))
        }
        IntrinsicImplementation::NatBle => {
            expect_arity(row, args, 2)?;
            if args[0].is_scalar() && args[1].is_scalar() {
                return Ok(IntrinsicResult::scalar(Obj::mk_nat(usize::from(
                    args[0].unbox() <= args[1].unbox(),
                ))));
            }
            with_nat_views(&args[0], &args[1], "Nat.ble", |_, _| ())?;
            let less_or_equal = args[0].abi_nat_cmp(AbiNatCmp::Le, &args[1]);
            Ok(IntrinsicResult::scalar(Obj::mk_nat(usize::from(
                less_or_equal,
            ))))
        }
        IntrinsicImplementation::NatSub => {
            expect_arity(row, args, 2)?;
            if args[0].is_scalar() && args[1].is_scalar() {
                return Ok(IntrinsicResult::owned(Obj::mk_nat(
                    args[0].unbox().saturating_sub(args[1].unbox()),
                )));
            }
            with_nat_views(
                &args[0],
                &args[1],
                "Nat.sub",
                |left, _| -> Result<(), IntrinsicFailure> {
                    ensure_nat_bits(max_nat_magnitude_bytes, u128::from(left.bit_length()))
                },
            )??;
            finish_abi_bignum_result(
                args[0].abi_nat_binop(AbiNatBinOp::Sub, &args[1]),
                max_nat_magnitude_bytes,
            )
        }
        IntrinsicImplementation::NatMul => {
            expect_arity(row, args, 2)?;
            if max_nat_magnitude_bytes >= 16
                && args[0].is_scalar()
                && args[1].is_scalar()
                && let Some(prod) = args[0].unbox().checked_mul(args[1].unbox())
                && prod <= MAX_SMALL_NAT_USIZE
            {
                return Ok(IntrinsicResult::owned(Obj::mk_nat(prod)));
            }
            with_nat_views(
                &args[0],
                &args[1],
                "Nat.mul",
                |left, right| -> Result<(), IntrinsicFailure> {
                    let result_bits = if left.is_zero() || right.is_zero() {
                        0
                    } else {
                        u128::from(left.bit_length()) + u128::from(right.bit_length())
                    };
                    ensure_nat_bits(max_nat_magnitude_bytes, result_bits)
                },
            )??;
            finish_abi_bignum_result(
                args[0].abi_nat_binop(AbiNatBinOp::Mul, &args[1]),
                max_nat_magnitude_bytes,
            )
        }
        // Nat.divExact shares Nat.div's runtime: the pin's definition is
        // `x / y` with the divisibility proof erased before the call
        // (Init/Data/Nat/Div/Basic.lean:110).
        IntrinsicImplementation::NatDiv | IntrinsicImplementation::NatDivExact => {
            expect_arity(row, args, 2)?;
            if args[0].is_scalar() && args[1].is_scalar() {
                let bv = args[1].unbox();
                let q = args[0].unbox().checked_div(bv).unwrap_or(0);
                return Ok(IntrinsicResult::owned(Obj::mk_nat(q)));
            }
            with_nat_views(
                &args[0],
                &args[1],
                "Nat.div",
                |dividend, _| -> Result<(), IntrinsicFailure> {
                    ensure_nat_bits(max_nat_magnitude_bytes, u128::from(dividend.bit_length()))
                },
            )??;
            finish_abi_bignum_result(
                args[0].abi_nat_binop(AbiNatBinOp::Div, &args[1]),
                max_nat_magnitude_bytes,
            )
        }
        IntrinsicImplementation::NatGcd => {
            expect_arity(row, args, 2)?;
            with_nat_views(
                &args[0],
                &args[1],
                "Nat.gcd",
                |left, right| -> Result<(), IntrinsicFailure> {
                    ensure_nat_bits(
                        max_nat_magnitude_bytes,
                        u128::from(left.bit_length().max(right.bit_length())),
                    )
                },
            )??;
            finish_abi_bignum_result(
                args[0].abi_nat_binop(AbiNatBinOp::Gcd, &args[1]),
                max_nat_magnitude_bytes,
            )
        }
        IntrinsicImplementation::NatLand => {
            expect_arity(row, args, 2)?;
            with_nat_views(
                &args[0],
                &args[1],
                "Nat.land",
                |left, right| -> Result<(), IntrinsicFailure> {
                    ensure_nat_bits(
                        max_nat_magnitude_bytes,
                        u128::from(left.bit_length().min(right.bit_length())),
                    )
                },
            )??;
            finish_abi_bignum_result(
                args[0].abi_nat_binop(AbiNatBinOp::Land, &args[1]),
                max_nat_magnitude_bytes,
            )
        }
        IntrinsicImplementation::NatLog2 => {
            expect_arity(row, args, 1)?;
            with_nat_view(&args[0], "Nat.log2", 0, |_| ())?;
            finish_abi_bignum_result(args[0].abi_nat_log2(), max_nat_magnitude_bytes)
        }
        IntrinsicImplementation::NatLor => {
            expect_arity(row, args, 2)?;
            with_nat_views(
                &args[0],
                &args[1],
                "Nat.lor",
                |left, right| -> Result<(), IntrinsicFailure> {
                    ensure_nat_bits(
                        max_nat_magnitude_bytes,
                        u128::from(left.bit_length().max(right.bit_length())),
                    )
                },
            )??;
            finish_abi_bignum_result(
                args[0].abi_nat_binop(AbiNatBinOp::Lor, &args[1]),
                max_nat_magnitude_bytes,
            )
        }
        // Nat.modCore x y = if 0 < y then x mod y else x (Init/Prelude.lean:2196):
        // the zero divisor yields the dividend, which is exactly Nat.mod's
        // runtime contract, so one handler serves both rows.
        IntrinsicImplementation::NatMod | IntrinsicImplementation::NatModCore => {
            expect_arity(row, args, 2)?;
            with_nat_views(
                &args[0],
                &args[1],
                "Nat.mod",
                |dividend, _| -> Result<(), IntrinsicFailure> {
                    ensure_nat_bits(max_nat_magnitude_bytes, u128::from(dividend.bit_length()))
                },
            )??;
            finish_abi_bignum_result(
                args[0].abi_nat_binop(AbiNatBinOp::Mod, &args[1]),
                max_nat_magnitude_bytes,
            )
        }
        IntrinsicImplementation::NatPowMod => {
            unreachable!("Nat.powMod requires the interpreter's work and cancellation budget")
        }
        IntrinsicImplementation::NatPow => {
            expect_arity(row, args, 2)?;
            let short_circuit = with_nat_views(
                &args[0],
                &args[1],
                "Nat.pow",
                |base, exponent| -> Result<Option<usize>, IntrinsicFailure> {
                    if exponent.is_zero() {
                        return Ok(Some(1));
                    }
                    match base.to_u64() {
                        Some(0) => return Ok(Some(0)),
                        Some(1) => return Ok(Some(1)),
                        _ => {}
                    }
                    let base_bits = u128::from(base.bit_length());
                    let exponent_u64 = exponent.to_u64();
                    let observed = exponent_u64.map_or(u64::MAX, |exponent| {
                        nat_magnitude_bytes(base_bits.saturating_mul(u128::from(exponent)))
                    });
                    let exponent = exponent_u64
                        .and_then(|value| u32::try_from(value).ok())
                        .ok_or_else(|| {
                            nat_magnitude_limit(
                                max_nat_magnitude_bytes.min(nat_magnitude_bytes(
                                    base_bits.saturating_mul(u128::from(u32::MAX)),
                                )),
                                observed,
                            )
                        })?;
                    ensure_nat_bits(
                        max_nat_magnitude_bytes,
                        base_bits.saturating_mul(u128::from(exponent)),
                    )?;
                    Ok(None)
                },
            )??;
            if let Some(constant) = short_circuit {
                return Ok(IntrinsicResult::owned(Obj::mk_nat(constant)));
            }
            finish_abi_bignum_result(
                args[0].abi_nat_binop(AbiNatBinOp::Pow, &args[1]),
                max_nat_magnitude_bytes,
            )
        }
        IntrinsicImplementation::NatPred => {
            expect_arity(row, args, 1)?;
            with_nat_view(&args[0], "Nat.pred", 0, |_| ())?;
            let one = Obj::mk_nat(1);
            finish_abi_bignum_result(
                args[0].abi_nat_binop(AbiNatBinOp::Sub, &one),
                max_nat_magnitude_bytes,
            )
        }
        IntrinsicImplementation::NatShiftLeft => {
            expect_arity(row, args, 2)?;
            let zero_base = with_nat_views(
                &args[0],
                &args[1],
                "Nat.shiftLeft",
                |value, amount| -> Result<bool, IntrinsicFailure> {
                    if value.is_zero() {
                        return Ok(true);
                    }
                    let Some(amount) = amount.to_u64() else {
                        return Err(nat_magnitude_limit(max_nat_magnitude_bytes, u64::MAX));
                    };
                    let result_bits =
                        u128::from(value.bit_length()).saturating_add(u128::from(amount));
                    if amount > u64::from(u32::MAX) {
                        return Err(nat_magnitude_limit(
                            max_nat_magnitude_bytes,
                            nat_magnitude_bytes(result_bits),
                        ));
                    }
                    ensure_nat_bits(max_nat_magnitude_bytes, result_bits)?;
                    Ok(false)
                },
            )??;
            if zero_base {
                return Ok(IntrinsicResult::owned(Obj::mk_nat(0)));
            }
            finish_abi_bignum_result(
                args[0].abi_nat_binop(AbiNatBinOp::ShiftLeft, &args[1]),
                max_nat_magnitude_bytes,
            )
        }
        IntrinsicImplementation::NatShiftRight => {
            expect_arity(row, args, 2)?;
            let clears_to_zero =
                with_nat_views(&args[0], &args[1], "Nat.shiftRight", |value, amount| {
                    amount
                        .to_u64()
                        .is_none_or(|shift| value.is_zero() || shift >= value.bit_length())
                })?;
            if clears_to_zero {
                return Ok(IntrinsicResult::owned(Obj::mk_nat(0)));
            }
            finish_abi_bignum_result(
                args[0].abi_nat_binop(AbiNatBinOp::ShiftRight, &args[1]),
                max_nat_magnitude_bytes,
            )
        }
        IntrinsicImplementation::NatXor => {
            expect_arity(row, args, 2)?;
            with_nat_views(
                &args[0],
                &args[1],
                "Nat.xor",
                |left, right| -> Result<(), IntrinsicFailure> {
                    ensure_nat_bits(
                        max_nat_magnitude_bytes,
                        u128::from(left.bit_length().max(right.bit_length())),
                    )
                },
            )??;
            finish_abi_bignum_result(
                args[0].abi_nat_binop(AbiNatBinOp::Xor, &args[1]),
                max_nat_magnitude_bytes,
            )
        }
        // Int rows bound directly to Marrow's single-source-of-truth exported
        // `lean_int_big_*` ABI (bead franken_lean-z8j.1.24).
        IntrinsicImplementation::IntAdd | IntrinsicImplementation::IntSub => {
            expect_arity(row, args, 2)?;
            let is_add = implementation == IntrinsicImplementation::IntAdd;
            with_int_views(
                &args[0],
                &args[1],
                if is_add { "Int.add" } else { "Int.sub" },
                |left, right| -> Result<(), IntrinsicFailure> {
                    let estimate = u128::from(
                        left.magnitude
                            .bit_length()
                            .max(right.magnitude.bit_length()),
                    ) + 1;
                    ensure_nat_bits(max_nat_magnitude_bytes, estimate)
                },
            )??;
            let op = if is_add {
                AbiIntBinOp::Add
            } else {
                AbiIntBinOp::Sub
            };
            finish_abi_bignum_result(args[0].abi_int_binop(op, &args[1]), max_nat_magnitude_bytes)
        }
        IntrinsicImplementation::IntMul => {
            expect_arity(row, args, 2)?;
            with_int_views(
                &args[0],
                &args[1],
                "Int.mul",
                |left, right| -> Result<(), IntrinsicFailure> {
                    let estimate = u128::from(left.magnitude.bit_length())
                        .saturating_add(u128::from(right.magnitude.bit_length()));
                    ensure_nat_bits(max_nat_magnitude_bytes, estimate)
                },
            )??;
            finish_abi_bignum_result(
                args[0].abi_int_binop(AbiIntBinOp::Mul, &args[1]),
                max_nat_magnitude_bytes,
            )
        }
        IntrinsicImplementation::IntNeg => {
            expect_arity(row, args, 1)?;
            with_int_view(
                &args[0],
                "Int.neg",
                0,
                |value| -> Result<(), IntrinsicFailure> {
                    ensure_nat_bits(
                        max_nat_magnitude_bytes,
                        u128::from(value.magnitude.bit_length()),
                    )
                },
            )??;
            finish_abi_bignum_result(args[0].abi_int_neg(), max_nat_magnitude_bytes)
        }
        // Init/Data/Int/Basic.lean:61 — negSucc n is -(n + 1), never zero.
        IntrinsicImplementation::IntNegSucc => {
            expect_arity(row, args, 1)?;
            let (magnitude, _) = with_nat_view(&args[0], "Int.negSucc", 0, |value| {
                let successor_bits = u128::from(value.bit_length()) + 1;
                ensure_nat_bits(max_nat_magnitude_bytes, successor_bits)?;
                Ok::<_, IntrinsicFailure>((
                    value.add(BigNatView::from_limbs_le(&[1])),
                    successor_bits,
                ))
            })??;
            finish_int_result(true, magnitude, max_nat_magnitude_bytes)
        }
        // Init/Data/Int/Basic.lean:60 — ofNat re-boxes a Nat as an Int; the
        // value plane is identical and only the canonical form can differ.
        IntrinsicImplementation::IntOfNat => {
            expect_arity(row, args, 1)?;
            let (magnitude, _) = with_nat_view(&args[0], "Int.ofNat", 0, |value| {
                ensure_nat_bits(max_nat_magnitude_bytes, u128::from(value.bit_length()))?;
                Ok::<_, IntrinsicFailure>((value.to_owned(), ()))
            })??;
            finish_int_result(false, magnitude, max_nat_magnitude_bytes)
        }
        // Init/Data/Int/Basic.lean:326 — natAbs keeps nonnegative values and
        // negates the rest; the result is a Nat, not an Int.
        IntrinsicImplementation::IntNatAbs => {
            expect_arity(row, args, 1)?;
            let magnitude = with_int_view(&args[0], "Int.natAbs", 0, |value| {
                ensure_nat_bits(
                    max_nat_magnitude_bytes,
                    u128::from(value.magnitude.bit_length()),
                )?;
                Ok::<_, IntrinsicFailure>(value.magnitude.to_owned())
            })??;
            finish_nat_result(magnitude, max_nat_magnitude_bytes)
        }
        IntrinsicImplementation::IntDecEq
        | IntrinsicImplementation::IntDecLe
        | IntrinsicImplementation::IntDecLt => {
            expect_arity(row, args, 2)?;
            let (operation, op) = match implementation {
                IntrinsicImplementation::IntDecEq => ("Int.decEq", AbiIntCmp::Eq),
                IntrinsicImplementation::IntDecLe => ("Int.decLe", AbiIntCmp::Le),
                _ => ("Int.decLt", AbiIntCmp::Lt),
            };
            with_int_views(&args[0], &args[1], operation, |_, _| ())?;
            let ordering = args[0].abi_int_cmp(op, &args[1]);
            Ok(IntrinsicResult::scalar(Obj::mk_nat(usize::from(ordering))))
        }
        // Init/Data/Int/Basic.lean:278.
        IntrinsicImplementation::IntDecNonneg => {
            expect_arity(row, args, 1)?;
            with_int_view(&args[0], "Int.decNonneg", 0, |_| ())?;
            let nonneg = args[0].abi_int_nonneg();
            Ok(IntrinsicResult::scalar(Obj::mk_nat(usize::from(nonneg))))
        }
        // T-rounding division: lean_int_div and lean_int_div_exact share one
        // body (lean.h:1698-1746); truncation toward zero, divisor zero
        // answers box(0). Euclidean division adjusts the quotient when the
        // truncated remainder is negative (lean.h:1765-1805).
        IntrinsicImplementation::IntTDiv
        | IntrinsicImplementation::IntDivExact
        | IntrinsicImplementation::IntEDiv => {
            expect_arity(row, args, 2)?;
            let euclidean = implementation == IntrinsicImplementation::IntEDiv;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::IntTDiv => "Int.tdiv",
                IntrinsicImplementation::IntDivExact => "Int.divExact",
                _ => "Int.ediv",
            };
            with_int_views(
                &args[0],
                &args[1],
                operation,
                |numerator, _| -> Result<(), IntrinsicFailure> {
                    ensure_nat_bits(
                        max_nat_magnitude_bytes,
                        u128::from(numerator.magnitude.bit_length()),
                    )
                },
            )??;
            let op = if euclidean {
                AbiIntBinOp::EDiv
            } else {
                AbiIntBinOp::TDiv
            };
            finish_abi_bignum_result(args[0].abi_int_binop(op, &args[1]), max_nat_magnitude_bytes)
        }
        // T-rounding remainder follows the dividend's sign; a zero divisor
        // returns the dividend itself (lean.h:1749-1762). The Euclidean
        // remainder is normalized into 0 <= r < |d| (lean.h:1807-1845).
        IntrinsicImplementation::IntTMod | IntrinsicImplementation::IntEMod => {
            expect_arity(row, args, 2)?;
            let euclidean = implementation == IntrinsicImplementation::IntEMod;
            let operation: &'static str = if euclidean { "Int.emod" } else { "Int.tmod" };
            with_int_views(
                &args[0],
                &args[1],
                operation,
                |numerator, _| -> Result<(), IntrinsicFailure> {
                    ensure_nat_bits(
                        max_nat_magnitude_bytes,
                        u128::from(numerator.magnitude.bit_length()),
                    )
                },
            )??;
            let op = if euclidean {
                AbiIntBinOp::EMod
            } else {
                AbiIntBinOp::TMod
            };
            finish_abi_bignum_result(args[0].abi_int_binop(op, &args[1]), max_nat_magnitude_bytes)
        }
        // UInt8 rows. The pin's inline C computes in the byte storage plane:
        // wrapping two's-complement arithmetic (lean.h uint8 section), C
        // truncation for div with box(0) on a zero divisor, dividend identity
        // for mod, and shift amounts reduced modulo 8.
        IntrinsicImplementation::UInt8Add
        | IntrinsicImplementation::UInt8Sub
        | IntrinsicImplementation::UInt8Mul => {
            expect_arity(row, args, 2)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::UInt8Add => "UInt8.add",
                IntrinsicImplementation::UInt8Sub => "UInt8.sub",
                _ => "UInt8.mul",
            };
            let left = byte_argument(&args[0], operation, 0)?;
            let right = byte_argument(&args[1], operation, 1)?;
            let value = match implementation {
                IntrinsicImplementation::UInt8Add => left.wrapping_add(right),
                IntrinsicImplementation::UInt8Sub => left.wrapping_sub(right),
                _ => left.wrapping_mul(right),
            };
            Ok(uint8_result(value))
        }
        IntrinsicImplementation::UInt8Div | IntrinsicImplementation::UInt8Mod => {
            expect_arity(row, args, 2)?;
            let is_div = implementation == IntrinsicImplementation::UInt8Div;
            let operation: &'static str = if is_div { "UInt8.div" } else { "UInt8.mod" };
            let dividend = byte_argument(&args[0], operation, 0)?;
            let divisor = byte_argument(&args[1], operation, 1)?;
            // lean_uint8_div/mod: divisor zero answers 0 / the dividend.
            let value = if divisor == 0 {
                if is_div { 0 } else { dividend }
            } else if is_div {
                dividend / divisor
            } else {
                dividend % divisor
            };
            Ok(uint8_result(value))
        }
        IntrinsicImplementation::UInt8Land
        | IntrinsicImplementation::UInt8Lor
        | IntrinsicImplementation::UInt8Xor => {
            expect_arity(row, args, 2)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::UInt8Land => "UInt8.land",
                IntrinsicImplementation::UInt8Lor => "UInt8.lor",
                _ => "UInt8.xor",
            };
            let left = byte_argument(&args[0], operation, 0)?;
            let right = byte_argument(&args[1], operation, 1)?;
            let value = match implementation {
                IntrinsicImplementation::UInt8Land => left & right,
                IntrinsicImplementation::UInt8Lor => left | right,
                _ => left ^ right,
            };
            Ok(uint8_result(value))
        }
        IntrinsicImplementation::UInt8ShiftLeft | IntrinsicImplementation::UInt8ShiftRight => {
            expect_arity(row, args, 2)?;
            let is_left = implementation == IntrinsicImplementation::UInt8ShiftLeft;
            let operation: &'static str = if is_left {
                "UInt8.shiftLeft"
            } else {
                "UInt8.shiftRight"
            };
            let value = byte_argument(&args[0], operation, 0)?;
            let amount = byte_argument(&args[1], operation, 1)?;
            // The pin shifts by `b % 8`; amounts past one storage byte wrap.
            let amount = u32::from(amount % 8);
            Ok(uint8_result(if is_left {
                ((value as u16) << amount) as u8
            } else {
                value >> amount
            }))
        }
        IntrinsicImplementation::UInt8Complement | IntrinsicImplementation::UInt8Neg => {
            expect_arity(row, args, 1)?;
            let is_complement = implementation == IntrinsicImplementation::UInt8Complement;
            let operation: &'static str = if is_complement {
                "UInt8.complement"
            } else {
                "UInt8.neg"
            };
            let value = byte_argument(&args[0], operation, 0)?;
            Ok(uint8_result(if is_complement {
                !value
            } else {
                value.wrapping_neg()
            }))
        }
        IntrinsicImplementation::UInt8Log2 => {
            expect_arity(row, args, 1)?;
            let value = byte_argument(&args[0], "UInt8.log2", 0)?;
            // lean_uint8_log2 counts halvings from >= 2; 0 and 1 answer 0.
            Ok(uint8_result(if value < 2 {
                0
            } else {
                value.ilog2() as u8
            }))
        }
        IntrinsicImplementation::UInt8DecEq
        | IntrinsicImplementation::UInt8DecLe
        | IntrinsicImplementation::UInt8DecLt => {
            expect_arity(row, args, 2)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::UInt8DecEq => "UInt8.decEq",
                IntrinsicImplementation::UInt8DecLe => "UInt8.decLe",
                _ => "UInt8.decLt",
            };
            let left = byte_argument(&args[0], operation, 0)?;
            let right = byte_argument(&args[1], operation, 1)?;
            let ordering = match implementation {
                IntrinsicImplementation::UInt8DecEq => left == right,
                IntrinsicImplementation::UInt8DecLe => left <= right,
                _ => left < right,
            };
            Ok(IntrinsicResult::scalar(Obj::mk_nat(usize::from(ordering))))
        }
        // ofNat, ofNatLT and ofBitVec share the pin's lean_uint8_of_nat
        // runtime: a truncating cast of an arbitrary Nat to its low byte.
        IntrinsicImplementation::UInt8OfNat => {
            expect_arity(row, args, 1)?;
            let low = nat_low_u64(&args[0], "UInt8.ofNat", 0)?;
            Ok(uint8_result(low as u8))
        }
        IntrinsicImplementation::UInt8ToNat => {
            expect_arity(row, args, 1)?;
            let value = byte_argument(&args[0], "UInt8.toNat", 0)?;
            Ok(IntrinsicResult::owned(Obj::mk_nat(usize::from(value))))
        }
        IntrinsicImplementation::UInt8ToUInt16
        | IntrinsicImplementation::UInt8ToUInt32
        | IntrinsicImplementation::UInt8ToUInt64
        | IntrinsicImplementation::UInt8ToUSize => {
            expect_arity(row, args, 1)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::UInt8ToUInt16 => "UInt8.toUInt16",
                IntrinsicImplementation::UInt8ToUInt32 => "UInt8.toUInt32",
                IntrinsicImplementation::UInt8ToUInt64 => "UInt8.toUInt64",
                _ => "UInt8.toUSize",
            };
            let value = byte_argument(&args[0], operation, 0)?;
            Ok(match implementation {
                IntrinsicImplementation::UInt8ToUInt16 => uint16_result(u16::from(value)),
                IntrinsicImplementation::UInt8ToUInt32 => uint32_result(u32::from(value)),
                IntrinsicImplementation::UInt8ToUInt64 => uint64_result(u64::from(value)),
                _ => usize_result(usize::from(value)),
            })
        }
        IntrinsicImplementation::UInt16Add
        | IntrinsicImplementation::UInt16Sub
        | IntrinsicImplementation::UInt16Mul => {
            expect_arity(row, args, 2)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::UInt16Add => "UInt16.add",
                IntrinsicImplementation::UInt16Sub => "UInt16.sub",
                _ => "UInt16.mul",
            };
            let left = uint16_argument(&args[0], operation, 0)?;
            let right = uint16_argument(&args[1], operation, 1)?;
            let value = match implementation {
                IntrinsicImplementation::UInt16Add => left.wrapping_add(right),
                IntrinsicImplementation::UInt16Sub => left.wrapping_sub(right),
                _ => left.wrapping_mul(right),
            };
            Ok(uint16_result(value))
        }
        IntrinsicImplementation::UInt16Div | IntrinsicImplementation::UInt16Mod => {
            expect_arity(row, args, 2)?;
            let is_div = implementation == IntrinsicImplementation::UInt16Div;
            let operation: &'static str = if is_div { "UInt16.div" } else { "UInt16.mod" };
            let dividend = uint16_argument(&args[0], operation, 0)?;
            let divisor = uint16_argument(&args[1], operation, 1)?;
            let value = if divisor == 0 {
                if is_div { 0 } else { dividend }
            } else if is_div {
                dividend / divisor
            } else {
                dividend % divisor
            };
            Ok(uint16_result(value))
        }
        IntrinsicImplementation::UInt16Land
        | IntrinsicImplementation::UInt16Lor
        | IntrinsicImplementation::UInt16Xor => {
            expect_arity(row, args, 2)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::UInt16Land => "UInt16.land",
                IntrinsicImplementation::UInt16Lor => "UInt16.lor",
                _ => "UInt16.xor",
            };
            let left = uint16_argument(&args[0], operation, 0)?;
            let right = uint16_argument(&args[1], operation, 1)?;
            let value = match implementation {
                IntrinsicImplementation::UInt16Land => left & right,
                IntrinsicImplementation::UInt16Lor => left | right,
                _ => left ^ right,
            };
            Ok(uint16_result(value))
        }
        IntrinsicImplementation::UInt16ShiftLeft | IntrinsicImplementation::UInt16ShiftRight => {
            expect_arity(row, args, 2)?;
            let is_left = implementation == IntrinsicImplementation::UInt16ShiftLeft;
            let operation: &'static str = if is_left {
                "UInt16.shiftLeft"
            } else {
                "UInt16.shiftRight"
            };
            let value = uint16_argument(&args[0], operation, 0)?;
            let amount = uint16_argument(&args[1], operation, 1)?;
            let amount = u32::from(amount % 16);
            Ok(uint16_result(if is_left {
                ((value as u32) << amount) as u16
            } else {
                value >> amount
            }))
        }
        IntrinsicImplementation::UInt16Complement | IntrinsicImplementation::UInt16Neg => {
            expect_arity(row, args, 1)?;
            let is_complement = implementation == IntrinsicImplementation::UInt16Complement;
            let operation: &'static str = if is_complement {
                "UInt16.complement"
            } else {
                "UInt16.neg"
            };
            let value = uint16_argument(&args[0], operation, 0)?;
            Ok(uint16_result(if is_complement {
                !value
            } else {
                value.wrapping_neg()
            }))
        }
        IntrinsicImplementation::UInt16Log2 => {
            expect_arity(row, args, 1)?;
            let value = uint16_argument(&args[0], "UInt16.log2", 0)?;
            Ok(uint16_result(if value < 2 {
                0
            } else {
                value.ilog2() as u16
            }))
        }
        IntrinsicImplementation::UInt16DecEq
        | IntrinsicImplementation::UInt16DecLe
        | IntrinsicImplementation::UInt16DecLt => {
            expect_arity(row, args, 2)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::UInt16DecEq => "UInt16.decEq",
                IntrinsicImplementation::UInt16DecLe => "UInt16.decLe",
                _ => "UInt16.decLt",
            };
            let left = uint16_argument(&args[0], operation, 0)?;
            let right = uint16_argument(&args[1], operation, 1)?;
            let ordering = match implementation {
                IntrinsicImplementation::UInt16DecEq => left == right,
                IntrinsicImplementation::UInt16DecLe => left <= right,
                _ => left < right,
            };
            Ok(IntrinsicResult::scalar(Obj::mk_nat(usize::from(ordering))))
        }
        IntrinsicImplementation::UInt16OfNat => {
            expect_arity(row, args, 1)?;
            let low = nat_low_u64(&args[0], "UInt16.ofNat", 0)?;
            Ok(uint16_result(low as u16))
        }
        IntrinsicImplementation::UInt16ToNat => {
            expect_arity(row, args, 1)?;
            let value = uint16_argument(&args[0], "UInt16.toNat", 0)?;
            Ok(IntrinsicResult::owned(Obj::mk_nat(usize::from(value))))
        }
        IntrinsicImplementation::UInt16ToUInt8
        | IntrinsicImplementation::UInt16ToUInt32
        | IntrinsicImplementation::UInt16ToUInt64
        | IntrinsicImplementation::UInt16ToUSize => {
            expect_arity(row, args, 1)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::UInt16ToUInt8 => "UInt16.toUInt8",
                IntrinsicImplementation::UInt16ToUInt32 => "UInt16.toUInt32",
                IntrinsicImplementation::UInt16ToUInt64 => "UInt16.toUInt64",
                _ => "UInt16.toUSize",
            };
            let value = uint16_argument(&args[0], operation, 0)?;
            Ok(match implementation {
                IntrinsicImplementation::UInt16ToUInt8 => uint8_result(value as u8),
                IntrinsicImplementation::UInt16ToUInt32 => uint32_result(value as u32),
                IntrinsicImplementation::UInt16ToUInt64 => uint64_result(value as u64),
                _ => usize_result(value as usize),
            })
        }
        IntrinsicImplementation::UInt32Add
        | IntrinsicImplementation::UInt32Sub
        | IntrinsicImplementation::UInt32Mul => {
            expect_arity(row, args, 2)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::UInt32Add => "UInt32.add",
                IntrinsicImplementation::UInt32Sub => "UInt32.sub",
                _ => "UInt32.mul",
            };
            let left = uint32_argument(&args[0], operation, 0)?;
            let right = uint32_argument(&args[1], operation, 1)?;
            let value = match implementation {
                IntrinsicImplementation::UInt32Add => left.wrapping_add(right),
                IntrinsicImplementation::UInt32Sub => left.wrapping_sub(right),
                _ => left.wrapping_mul(right),
            };
            Ok(uint32_result(value))
        }
        IntrinsicImplementation::UInt32Div | IntrinsicImplementation::UInt32Mod => {
            expect_arity(row, args, 2)?;
            let is_div = implementation == IntrinsicImplementation::UInt32Div;
            let operation: &'static str = if is_div { "UInt32.div" } else { "UInt32.mod" };
            let dividend = uint32_argument(&args[0], operation, 0)?;
            let divisor = uint32_argument(&args[1], operation, 1)?;
            let value = if divisor == 0 {
                if is_div { 0 } else { dividend }
            } else if is_div {
                dividend / divisor
            } else {
                dividend % divisor
            };
            Ok(uint32_result(value))
        }
        IntrinsicImplementation::UInt32Land
        | IntrinsicImplementation::UInt32Lor
        | IntrinsicImplementation::UInt32Xor => {
            expect_arity(row, args, 2)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::UInt32Land => "UInt32.land",
                IntrinsicImplementation::UInt32Lor => "UInt32.lor",
                _ => "UInt32.xor",
            };
            let left = uint32_argument(&args[0], operation, 0)?;
            let right = uint32_argument(&args[1], operation, 1)?;
            let value = match implementation {
                IntrinsicImplementation::UInt32Land => left & right,
                IntrinsicImplementation::UInt32Lor => left | right,
                _ => left ^ right,
            };
            Ok(uint32_result(value))
        }
        IntrinsicImplementation::UInt32ShiftLeft | IntrinsicImplementation::UInt32ShiftRight => {
            expect_arity(row, args, 2)?;
            let is_left = implementation == IntrinsicImplementation::UInt32ShiftLeft;
            let operation: &'static str = if is_left {
                "UInt32.shiftLeft"
            } else {
                "UInt32.shiftRight"
            };
            let value = uint32_argument(&args[0], operation, 0)?;
            let amount = uint32_argument(&args[1], operation, 1)?;
            let amount = amount % 32;
            Ok(uint32_result(if is_left {
                ((value as u64) << amount) as u32
            } else {
                value >> amount
            }))
        }
        IntrinsicImplementation::UInt32Complement | IntrinsicImplementation::UInt32Neg => {
            expect_arity(row, args, 1)?;
            let is_complement = implementation == IntrinsicImplementation::UInt32Complement;
            let operation: &'static str = if is_complement {
                "UInt32.complement"
            } else {
                "UInt32.neg"
            };
            let value = uint32_argument(&args[0], operation, 0)?;
            Ok(uint32_result(if is_complement {
                !value
            } else {
                value.wrapping_neg()
            }))
        }
        IntrinsicImplementation::UInt32Log2 => {
            expect_arity(row, args, 1)?;
            let value = uint32_argument(&args[0], "UInt32.log2", 0)?;
            Ok(uint32_result(if value < 2 { 0 } else { value.ilog2() }))
        }
        IntrinsicImplementation::UInt32DecEq
        | IntrinsicImplementation::UInt32DecLe
        | IntrinsicImplementation::UInt32DecLt => {
            expect_arity(row, args, 2)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::UInt32DecEq => "UInt32.decEq",
                IntrinsicImplementation::UInt32DecLe => "UInt32.decLe",
                _ => "UInt32.decLt",
            };
            let left = uint32_argument(&args[0], operation, 0)?;
            let right = uint32_argument(&args[1], operation, 1)?;
            let ordering = match implementation {
                IntrinsicImplementation::UInt32DecEq => left == right,
                IntrinsicImplementation::UInt32DecLe => left <= right,
                _ => left < right,
            };
            Ok(IntrinsicResult::scalar(Obj::mk_nat(usize::from(ordering))))
        }
        IntrinsicImplementation::UInt32OfNat => {
            expect_arity(row, args, 1)?;
            let low = nat_low_u64(&args[0], "UInt32.ofNat", 0)?;
            Ok(uint32_result(low as u32))
        }
        IntrinsicImplementation::UInt32ToNat => {
            expect_arity(row, args, 1)?;
            let value = uint32_argument(&args[0], "UInt32.toNat", 0)?;
            Ok(IntrinsicResult::owned(Obj::mk_nat(value as usize)))
        }
        IntrinsicImplementation::UInt32ToUInt8
        | IntrinsicImplementation::UInt32ToUInt16
        | IntrinsicImplementation::UInt32ToUInt64
        | IntrinsicImplementation::UInt32ToUSize => {
            expect_arity(row, args, 1)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::UInt32ToUInt8 => "UInt32.toUInt8",
                IntrinsicImplementation::UInt32ToUInt16 => "UInt32.toUInt16",
                IntrinsicImplementation::UInt32ToUInt64 => "UInt32.toUInt64",
                _ => "UInt32.toUSize",
            };
            let value = uint32_argument(&args[0], operation, 0)?;
            Ok(match implementation {
                IntrinsicImplementation::UInt32ToUInt8 => uint8_result(value as u8),
                IntrinsicImplementation::UInt32ToUInt16 => uint16_result(value as u16),
                IntrinsicImplementation::UInt32ToUInt64 => uint64_result(value as u64),
                _ => usize_result(value as usize),
            })
        }
        IntrinsicImplementation::UInt64Add
        | IntrinsicImplementation::UInt64Sub
        | IntrinsicImplementation::UInt64Mul => {
            expect_arity(row, args, 2)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::UInt64Add => "UInt64.add",
                IntrinsicImplementation::UInt64Sub => "UInt64.sub",
                _ => "UInt64.mul",
            };
            let left = uint64_argument(&args[0], operation, 0)?;
            let right = uint64_argument(&args[1], operation, 1)?;
            let value = match implementation {
                IntrinsicImplementation::UInt64Add => left.wrapping_add(right),
                IntrinsicImplementation::UInt64Sub => left.wrapping_sub(right),
                _ => left.wrapping_mul(right),
            };
            Ok(uint64_result(value))
        }
        IntrinsicImplementation::UInt64Div | IntrinsicImplementation::UInt64Mod => {
            expect_arity(row, args, 2)?;
            let is_div = implementation == IntrinsicImplementation::UInt64Div;
            let operation: &'static str = if is_div { "UInt64.div" } else { "UInt64.mod" };
            let dividend = uint64_argument(&args[0], operation, 0)?;
            let divisor = uint64_argument(&args[1], operation, 1)?;
            let value = if divisor == 0 {
                if is_div { 0 } else { dividend }
            } else if is_div {
                dividend / divisor
            } else {
                dividend % divisor
            };
            Ok(uint64_result(value))
        }
        IntrinsicImplementation::UInt64Land
        | IntrinsicImplementation::UInt64Lor
        | IntrinsicImplementation::UInt64Xor => {
            expect_arity(row, args, 2)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::UInt64Land => "UInt64.land",
                IntrinsicImplementation::UInt64Lor => "UInt64.lor",
                _ => "UInt64.xor",
            };
            let left = uint64_argument(&args[0], operation, 0)?;
            let right = uint64_argument(&args[1], operation, 1)?;
            let value = match implementation {
                IntrinsicImplementation::UInt64Land => left & right,
                IntrinsicImplementation::UInt64Lor => left | right,
                _ => left ^ right,
            };
            Ok(uint64_result(value))
        }
        IntrinsicImplementation::UInt64ShiftLeft | IntrinsicImplementation::UInt64ShiftRight => {
            expect_arity(row, args, 2)?;
            let is_left = implementation == IntrinsicImplementation::UInt64ShiftLeft;
            let operation: &'static str = if is_left {
                "UInt64.shiftLeft"
            } else {
                "UInt64.shiftRight"
            };
            let value = uint64_argument(&args[0], operation, 0)?;
            let amount = uint64_argument(&args[1], operation, 1)?;
            let amount = (amount % 64) as u32;
            Ok(uint64_result(if is_left {
                value.wrapping_shl(amount)
            } else {
                value >> amount
            }))
        }
        IntrinsicImplementation::UInt64Complement | IntrinsicImplementation::UInt64Neg => {
            expect_arity(row, args, 1)?;
            let is_complement = implementation == IntrinsicImplementation::UInt64Complement;
            let operation: &'static str = if is_complement {
                "UInt64.complement"
            } else {
                "UInt64.neg"
            };
            let value = uint64_argument(&args[0], operation, 0)?;
            Ok(uint64_result(if is_complement {
                !value
            } else {
                value.wrapping_neg()
            }))
        }
        IntrinsicImplementation::UInt64Log2 => {
            expect_arity(row, args, 1)?;
            let value = uint64_argument(&args[0], "UInt64.log2", 0)?;
            Ok(uint64_result(if value < 2 {
                0
            } else {
                u64::from(value.ilog2())
            }))
        }
        IntrinsicImplementation::UInt64DecEq
        | IntrinsicImplementation::UInt64DecLe
        | IntrinsicImplementation::UInt64DecLt => {
            expect_arity(row, args, 2)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::UInt64DecEq => "UInt64.decEq",
                IntrinsicImplementation::UInt64DecLe => "UInt64.decLe",
                _ => "UInt64.decLt",
            };
            let left = uint64_argument(&args[0], operation, 0)?;
            let right = uint64_argument(&args[1], operation, 1)?;
            let ordering = match implementation {
                IntrinsicImplementation::UInt64DecEq => left == right,
                IntrinsicImplementation::UInt64DecLe => left <= right,
                _ => left < right,
            };
            Ok(IntrinsicResult::scalar(Obj::mk_nat(usize::from(ordering))))
        }
        IntrinsicImplementation::UInt64OfNat => {
            expect_arity(row, args, 1)?;
            let low = nat_low_u64(&args[0], "UInt64.ofNat", 0)?;
            Ok(uint64_result(low))
        }
        IntrinsicImplementation::UInt64ToNat => {
            expect_arity(row, args, 1)?;
            let value = uint64_argument(&args[0], "UInt64.toNat", 0)?;
            Ok(IntrinsicResult::owned(nat_from_u64(value)))
        }
        IntrinsicImplementation::UInt64ToUInt8
        | IntrinsicImplementation::UInt64ToUInt16
        | IntrinsicImplementation::UInt64ToUInt32
        | IntrinsicImplementation::UInt64ToUSize => {
            expect_arity(row, args, 1)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::UInt64ToUInt8 => "UInt64.toUInt8",
                IntrinsicImplementation::UInt64ToUInt16 => "UInt64.toUInt16",
                IntrinsicImplementation::UInt64ToUInt32 => "UInt64.toUInt32",
                _ => "UInt64.toUSize",
            };
            let value = uint64_argument(&args[0], operation, 0)?;
            Ok(match implementation {
                IntrinsicImplementation::UInt64ToUInt8 => uint8_result(value as u8),
                IntrinsicImplementation::UInt64ToUInt16 => uint16_result(value as u16),
                IntrinsicImplementation::UInt64ToUInt32 => uint32_result(value as u32),
                _ => usize_result(value as usize),
            })
        }
        IntrinsicImplementation::UInt64MixHash => {
            expect_arity(row, args, 2)?;
            let left = uint64_argument(&args[0], "UInt64.mixHash", 0)?;
            let right = uint64_argument(&args[1], "UInt64.mixHash", 1)?;
            // The pinned mixer XORs the scrambled key with its multiplier.
            // Share the term plane's already-qualified compatibility primitive;
            // classic Murmur's second multiplication produces different hashes.
            Ok(uint64_result(fln_core::lean_hash::mix_hash(left, right)))
        }
        IntrinsicImplementation::USizeAdd
        | IntrinsicImplementation::USizeSub
        | IntrinsicImplementation::USizeMul => {
            expect_arity(row, args, 2)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::USizeAdd => "USize.add",
                IntrinsicImplementation::USizeSub => "USize.sub",
                _ => "USize.mul",
            };
            let left = usize_argument(&args[0], operation, 0)?;
            let right = usize_argument(&args[1], operation, 1)?;
            let value = match implementation {
                IntrinsicImplementation::USizeAdd => left.wrapping_add(right),
                IntrinsicImplementation::USizeSub => left.wrapping_sub(right),
                _ => left.wrapping_mul(right),
            };
            Ok(usize_result(value))
        }
        IntrinsicImplementation::USizeDiv | IntrinsicImplementation::USizeMod => {
            expect_arity(row, args, 2)?;
            let is_div = implementation == IntrinsicImplementation::USizeDiv;
            let operation: &'static str = if is_div { "USize.div" } else { "USize.mod" };
            let dividend = usize_argument(&args[0], operation, 0)?;
            let divisor = usize_argument(&args[1], operation, 1)?;
            let value = if divisor == 0 {
                if is_div { 0 } else { dividend }
            } else if is_div {
                dividend / divisor
            } else {
                dividend % divisor
            };
            Ok(usize_result(value))
        }
        IntrinsicImplementation::USizeLand
        | IntrinsicImplementation::USizeLor
        | IntrinsicImplementation::USizeXor => {
            expect_arity(row, args, 2)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::USizeLand => "USize.land",
                IntrinsicImplementation::USizeLor => "USize.lor",
                _ => "USize.xor",
            };
            let left = usize_argument(&args[0], operation, 0)?;
            let right = usize_argument(&args[1], operation, 1)?;
            let value = match implementation {
                IntrinsicImplementation::USizeLand => left & right,
                IntrinsicImplementation::USizeLor => left | right,
                _ => left ^ right,
            };
            Ok(usize_result(value))
        }
        IntrinsicImplementation::USizeShiftLeft | IntrinsicImplementation::USizeShiftRight => {
            expect_arity(row, args, 2)?;
            let is_left = implementation == IntrinsicImplementation::USizeShiftLeft;
            let operation: &'static str = if is_left {
                "USize.shiftLeft"
            } else {
                "USize.shiftRight"
            };
            let value = usize_argument(&args[0], operation, 0)?;
            let amount = usize_argument(&args[1], operation, 1)?;
            let amount = (amount % (std::mem::size_of::<usize>() * 8)) as u32;
            Ok(usize_result(if is_left {
                value.wrapping_shl(amount)
            } else {
                value >> amount
            }))
        }
        IntrinsicImplementation::USizeComplement | IntrinsicImplementation::USizeNeg => {
            expect_arity(row, args, 1)?;
            let is_complement = implementation == IntrinsicImplementation::USizeComplement;
            let operation: &'static str = if is_complement {
                "USize.complement"
            } else {
                "USize.neg"
            };
            let value = usize_argument(&args[0], operation, 0)?;
            Ok(usize_result(if is_complement {
                !value
            } else {
                value.wrapping_neg()
            }))
        }
        IntrinsicImplementation::USizeLog2 => {
            expect_arity(row, args, 1)?;
            let value = usize_argument(&args[0], "USize.log2", 0)?;
            Ok(usize_result(if value < 2 {
                0
            } else {
                value.ilog2() as usize
            }))
        }
        IntrinsicImplementation::USizeDecEq
        | IntrinsicImplementation::USizeDecLe
        | IntrinsicImplementation::USizeDecLt => {
            expect_arity(row, args, 2)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::USizeDecEq => "USize.decEq",
                IntrinsicImplementation::USizeDecLe => "USize.decLe",
                _ => "USize.decLt",
            };
            let left = usize_argument(&args[0], operation, 0)?;
            let right = usize_argument(&args[1], operation, 1)?;
            let ordering = match implementation {
                IntrinsicImplementation::USizeDecEq => left == right,
                IntrinsicImplementation::USizeDecLe => left <= right,
                _ => left < right,
            };
            Ok(IntrinsicResult::scalar(Obj::mk_nat(usize::from(ordering))))
        }
        IntrinsicImplementation::USizeOfNat => {
            expect_arity(row, args, 1)?;
            let low = nat_low_u64(&args[0], "USize.ofNat", 0)?;
            Ok(usize_result(low as usize))
        }
        IntrinsicImplementation::USizeToNat => {
            expect_arity(row, args, 1)?;
            let value = usize_argument(&args[0], "USize.toNat", 0)?;
            Ok(IntrinsicResult::owned(nat_from_u64(value as u64)))
        }
        IntrinsicImplementation::USizeToUInt8
        | IntrinsicImplementation::USizeToUInt16
        | IntrinsicImplementation::USizeToUInt32
        | IntrinsicImplementation::USizeToUInt64 => {
            expect_arity(row, args, 1)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::USizeToUInt8 => "USize.toUInt8",
                IntrinsicImplementation::USizeToUInt16 => "USize.toUInt16",
                IntrinsicImplementation::USizeToUInt32 => "USize.toUInt32",
                _ => "USize.toUInt64",
            };
            let value = usize_argument(&args[0], operation, 0)?;
            Ok(match implementation {
                IntrinsicImplementation::USizeToUInt8 => uint8_result(value as u8),
                IntrinsicImplementation::USizeToUInt16 => uint16_result(value as u16),
                IntrinsicImplementation::USizeToUInt32 => uint32_result(value as u32),
                _ => uint64_result(value as u64),
            })
        }
        IntrinsicImplementation::USizeRepr => {
            expect_arity(row, args, 1)?;
            let value = usize_argument(&args[0], "USize.repr", 0)?;
            Ok(IntrinsicResult::owned(Obj::mk_string(&value.to_string())))
        }
        // Int8 rows. Storage stays in the byte plane exactly like the C:
        // add/sub/mul/neg wrap without ever casting to int8 (the comments in
        // lean.h forbid it — overflow there is UB); div/mod widen to int16 so
        // INT8_MIN / -1 cannot trap; shift amounts are smod 8 with an
        // arithmetic right shift on the signed plane.
        IntrinsicImplementation::Int8Add
        | IntrinsicImplementation::Int8Sub
        | IntrinsicImplementation::Int8Mul => {
            expect_arity(row, args, 2)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::Int8Add => "Int8.add",
                IntrinsicImplementation::Int8Sub => "Int8.sub",
                _ => "Int8.mul",
            };
            let left = int8_argument(&args[0], operation, 0)?;
            let right = int8_argument(&args[1], operation, 1)?;
            let value = match implementation {
                IntrinsicImplementation::Int8Add => left.wrapping_add(right),
                IntrinsicImplementation::Int8Sub => left.wrapping_sub(right),
                _ => left.wrapping_mul(right),
            };
            Ok(int8_result(value))
        }
        IntrinsicImplementation::Int8Div | IntrinsicImplementation::Int8Mod => {
            expect_arity(row, args, 2)?;
            let is_div = implementation == IntrinsicImplementation::Int8Div;
            let operation: &'static str = if is_div { "Int8.div" } else { "Int8.mod" };
            let dividend = int8_argument(&args[0], operation, 0)?;
            let divisor = int8_argument(&args[1], operation, 1)?;
            let value = if divisor == 0 {
                if is_div { 0i8 } else { dividend }
            } else {
                let widened = i32::from(dividend) / i32::from(divisor);
                let remainder = i32::from(dividend) % i32::from(divisor);
                (if is_div { widened } else { remainder }) as i8
            };
            Ok(int8_result(value))
        }
        IntrinsicImplementation::Int8Land
        | IntrinsicImplementation::Int8Lor
        | IntrinsicImplementation::Int8Xor => {
            expect_arity(row, args, 2)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::Int8Land => "Int8.land",
                IntrinsicImplementation::Int8Lor => "Int8.lor",
                _ => "Int8.xor",
            };
            let left = int8_argument(&args[0], operation, 0)?;
            let right = int8_argument(&args[1], operation, 1)?;
            let value = match implementation {
                IntrinsicImplementation::Int8Land => left & right,
                IntrinsicImplementation::Int8Lor => left | right,
                _ => left ^ right,
            };
            Ok(int8_result(value))
        }
        IntrinsicImplementation::Int8ShiftLeft | IntrinsicImplementation::Int8ShiftRight => {
            expect_arity(row, args, 2)?;
            let is_left = implementation == IntrinsicImplementation::Int8ShiftLeft;
            let operation: &'static str = if is_left {
                "Int8.shiftLeft"
            } else {
                "Int8.shiftRight"
            };
            let storage = byte_argument(&args[0], operation, 0)?;
            let amount = int8_argument(&args[1], operation, 1)?;
            // ((int8_t)a2 % 8 + 8) % 8 — the pin's smod reduction.
            let amount = ((i32::from(amount) % 8) + 8) % 8;
            let value = if is_left {
                ((u16::from(storage)) << amount) as u8
            } else {
                ((storage as i8) >> amount) as u8
            };
            Ok(int8_result(value as i8))
        }
        IntrinsicImplementation::Int8Complement
        | IntrinsicImplementation::Int8Neg
        | IntrinsicImplementation::Int8Abs => {
            expect_arity(row, args, 1)?;
            let storage = byte_argument(
                &args[0],
                match implementation {
                    IntrinsicImplementation::Int8Complement => "Int8.complement",
                    IntrinsicImplementation::Int8Neg => "Int8.neg",
                    _ => "Int8.abs",
                },
                0,
            )?;
            let signed = storage as i8;
            let value = match implementation {
                IntrinsicImplementation::Int8Complement => !signed,
                IntrinsicImplementation::Int8Neg => signed.wrapping_neg(),
                // -a on the unsigned storage plane wraps INT8_MIN back to
                // itself, exactly like the C's deliberate unsigned negate.
                _ => signed.checked_abs().unwrap_or(signed),
            };
            Ok(int8_result(value))
        }
        IntrinsicImplementation::Int8DecEq
        | IntrinsicImplementation::Int8DecLe
        | IntrinsicImplementation::Int8DecLt => {
            expect_arity(row, args, 2)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::Int8DecEq => "Int8.decEq",
                IntrinsicImplementation::Int8DecLe => "Int8.decLe",
                _ => "Int8.decLt",
            };
            let left = int8_argument(&args[0], operation, 0)?;
            let right = int8_argument(&args[1], operation, 1)?;
            let ordering = match implementation {
                IntrinsicImplementation::Int8DecEq => left == right,
                IntrinsicImplementation::Int8DecLe => left <= right,
                _ => left < right,
            };
            Ok(IntrinsicResult::scalar(Obj::mk_nat(usize::from(ordering))))
        }
        // ofNat and ofInt share the truncating low-byte cast; big operands
        // truncate their magnitude's low limb with the sign folded in.
        IntrinsicImplementation::Int8OfNat => {
            expect_arity(row, args, 1)?;
            let low = with_int_view(&args[0], "Int8.ofNat", 0, |view| {
                let limbs = view.magnitude.limbs_le();
                let low_byte = limbs.first().copied().unwrap_or(0) as u8;
                if view.negative {
                    (!low_byte).wrapping_add(1)
                } else {
                    low_byte
                }
            })?;
            Ok(int8_result(low as i8))
        }
        // `toInt` produces the arbitrary-precision signed representation;
        // fixed-width conversions use each destination's unsigned carrier.
        IntrinsicImplementation::Int8ToInt => {
            expect_arity(row, args, 1)?;
            let value = int8_argument(&args[0], "Int8.toInt", 0)?;
            Ok(IntrinsicResult::owned(Obj::mk_int(i64::from(value))))
        }
        IntrinsicImplementation::Int8ToWidth => {
            expect_arity(row, args, 1)?;
            let value = int8_argument(&args[0], "Int8.toInt16", 0)?;
            signed_width_result(row, i64::from(value)).map_err(Into::into)
        }
        IntrinsicImplementation::Int16Add
        | IntrinsicImplementation::Int16Sub
        | IntrinsicImplementation::Int16Mul => {
            expect_arity(row, args, 2)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::Int16Add => "Int16.add",
                IntrinsicImplementation::Int16Sub => "Int16.sub",
                _ => "Int16.mul",
            };
            let left = int16_argument(&args[0], operation, 0)?;
            let right = int16_argument(&args[1], operation, 1)?;
            let value = match implementation {
                IntrinsicImplementation::Int16Add => left.wrapping_add(right),
                IntrinsicImplementation::Int16Sub => left.wrapping_sub(right),
                _ => left.wrapping_mul(right),
            };
            Ok(int16_result(value))
        }
        IntrinsicImplementation::Int16Div | IntrinsicImplementation::Int16Mod => {
            expect_arity(row, args, 2)?;
            let is_div = implementation == IntrinsicImplementation::Int16Div;
            let operation: &'static str = if is_div { "Int16.div" } else { "Int16.mod" };
            let dividend = int16_argument(&args[0], operation, 0)?;
            let divisor = int16_argument(&args[1], operation, 1)?;
            let value = if divisor == 0 {
                if is_div { 0i16 } else { dividend }
            } else {
                let widened = i32::from(dividend) / i32::from(divisor);
                let remainder = i32::from(dividend) % i32::from(divisor);
                (if is_div { widened } else { remainder }) as i16
            };
            Ok(int16_result(value))
        }
        IntrinsicImplementation::Int16Land
        | IntrinsicImplementation::Int16Lor
        | IntrinsicImplementation::Int16Xor => {
            expect_arity(row, args, 2)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::Int16Land => "Int16.land",
                IntrinsicImplementation::Int16Lor => "Int16.lor",
                _ => "Int16.xor",
            };
            let left = int16_argument(&args[0], operation, 0)?;
            let right = int16_argument(&args[1], operation, 1)?;
            let value = match implementation {
                IntrinsicImplementation::Int16Land => left & right,
                IntrinsicImplementation::Int16Lor => left | right,
                _ => left ^ right,
            };
            Ok(int16_result(value))
        }
        IntrinsicImplementation::Int16ShiftLeft | IntrinsicImplementation::Int16ShiftRight => {
            expect_arity(row, args, 2)?;
            let is_left = implementation == IntrinsicImplementation::Int16ShiftLeft;
            let operation: &'static str = if is_left {
                "Int16.shiftLeft"
            } else {
                "Int16.shiftRight"
            };
            let storage = uint16_argument(&args[0], operation, 0)?;
            let amount = int16_argument(&args[1], operation, 1)?;
            let amount = ((i32::from(amount) % 16) + 16) % 16;
            let value = if is_left {
                ((u32::from(storage)) << amount) as u16
            } else {
                ((storage as i16) >> amount) as u16
            };
            Ok(int16_result(value as i16))
        }
        IntrinsicImplementation::Int16Complement
        | IntrinsicImplementation::Int16Neg
        | IntrinsicImplementation::Int16Abs => {
            expect_arity(row, args, 1)?;
            let storage = uint16_argument(
                &args[0],
                match implementation {
                    IntrinsicImplementation::Int16Complement => "Int16.complement",
                    IntrinsicImplementation::Int16Neg => "Int16.neg",
                    _ => "Int16.abs",
                },
                0,
            )?;
            let signed = storage as i16;
            let value = match implementation {
                IntrinsicImplementation::Int16Complement => !signed,
                IntrinsicImplementation::Int16Neg => signed.wrapping_neg(),
                _ => signed.checked_abs().unwrap_or(signed),
            };
            Ok(int16_result(value))
        }
        IntrinsicImplementation::Int16DecEq
        | IntrinsicImplementation::Int16DecLe
        | IntrinsicImplementation::Int16DecLt => {
            expect_arity(row, args, 2)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::Int16DecEq => "Int16.decEq",
                IntrinsicImplementation::Int16DecLe => "Int16.decLe",
                _ => "Int16.decLt",
            };
            let left = int16_argument(&args[0], operation, 0)?;
            let right = int16_argument(&args[1], operation, 1)?;
            let ordering = match implementation {
                IntrinsicImplementation::Int16DecEq => left == right,
                IntrinsicImplementation::Int16DecLe => left <= right,
                _ => left < right,
            };
            Ok(IntrinsicResult::scalar(Obj::mk_nat(usize::from(ordering))))
        }
        IntrinsicImplementation::Int16OfNat => {
            expect_arity(row, args, 1)?;
            let low = with_int_view(&args[0], "Int16.ofNat", 0, |view| {
                let limbs = view.magnitude.limbs_le();
                let low_word = limbs.first().copied().unwrap_or(0) as u16;
                if view.negative {
                    (!low_word).wrapping_add(1)
                } else {
                    low_word
                }
            })?;
            Ok(int16_result(low as i16))
        }
        IntrinsicImplementation::Int16ToInt => {
            expect_arity(row, args, 1)?;
            let value = int16_argument(&args[0], "Int16.toInt", 0)?;
            Ok(IntrinsicResult::owned(Obj::mk_int(i64::from(value))))
        }
        IntrinsicImplementation::Int16ToWidth => {
            expect_arity(row, args, 1)?;
            let value = int16_argument(&args[0], "Int16.toInt32", 0)?;
            signed_width_result(row, i64::from(value)).map_err(Into::into)
        }
        IntrinsicImplementation::Int32Add
        | IntrinsicImplementation::Int32Sub
        | IntrinsicImplementation::Int32Mul => {
            expect_arity(row, args, 2)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::Int32Add => "Int32.add",
                IntrinsicImplementation::Int32Sub => "Int32.sub",
                _ => "Int32.mul",
            };
            let left = int32_argument(&args[0], operation, 0)?;
            let right = int32_argument(&args[1], operation, 1)?;
            let value = match implementation {
                IntrinsicImplementation::Int32Add => left.wrapping_add(right),
                IntrinsicImplementation::Int32Sub => left.wrapping_sub(right),
                _ => left.wrapping_mul(right),
            };
            Ok(int32_result(value))
        }
        IntrinsicImplementation::Int32Div | IntrinsicImplementation::Int32Mod => {
            expect_arity(row, args, 2)?;
            let is_div = implementation == IntrinsicImplementation::Int32Div;
            let operation: &'static str = if is_div { "Int32.div" } else { "Int32.mod" };
            let dividend = int32_argument(&args[0], operation, 0)?;
            let divisor = int32_argument(&args[1], operation, 1)?;
            let value = if divisor == 0 {
                if is_div { 0i32 } else { dividend }
            } else {
                let widened = i64::from(dividend) / i64::from(divisor);
                let remainder = i64::from(dividend) % i64::from(divisor);
                (if is_div { widened } else { remainder }) as i32
            };
            Ok(int32_result(value))
        }
        IntrinsicImplementation::Int32Land
        | IntrinsicImplementation::Int32Lor
        | IntrinsicImplementation::Int32Xor => {
            expect_arity(row, args, 2)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::Int32Land => "Int32.land",
                IntrinsicImplementation::Int32Lor => "Int32.lor",
                _ => "Int32.xor",
            };
            let left = int32_argument(&args[0], operation, 0)?;
            let right = int32_argument(&args[1], operation, 1)?;
            let value = match implementation {
                IntrinsicImplementation::Int32Land => left & right,
                IntrinsicImplementation::Int32Lor => left | right,
                _ => left ^ right,
            };
            Ok(int32_result(value))
        }
        IntrinsicImplementation::Int32ShiftLeft | IntrinsicImplementation::Int32ShiftRight => {
            expect_arity(row, args, 2)?;
            let is_left = implementation == IntrinsicImplementation::Int32ShiftLeft;
            let operation: &'static str = if is_left {
                "Int32.shiftLeft"
            } else {
                "Int32.shiftRight"
            };
            let storage = uint32_argument(&args[0], operation, 0)?;
            let amount = int32_argument(&args[1], operation, 1)?;
            let amount = ((i64::from(amount) % 32) + 32) % 32;
            let value = if is_left {
                ((u64::from(storage)) << amount) as u32
            } else {
                ((storage as i32) >> amount) as u32
            };
            Ok(int32_result(value as i32))
        }
        IntrinsicImplementation::Int32Complement
        | IntrinsicImplementation::Int32Neg
        | IntrinsicImplementation::Int32Abs => {
            expect_arity(row, args, 1)?;
            let storage = uint32_argument(
                &args[0],
                match implementation {
                    IntrinsicImplementation::Int32Complement => "Int32.complement",
                    IntrinsicImplementation::Int32Neg => "Int32.neg",
                    _ => "Int32.abs",
                },
                0,
            )?;
            let signed = storage as i32;
            let value = match implementation {
                IntrinsicImplementation::Int32Complement => !signed,
                IntrinsicImplementation::Int32Neg => signed.wrapping_neg(),
                _ => signed.checked_abs().unwrap_or(signed),
            };
            Ok(int32_result(value))
        }
        IntrinsicImplementation::Int32DecEq
        | IntrinsicImplementation::Int32DecLe
        | IntrinsicImplementation::Int32DecLt => {
            expect_arity(row, args, 2)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::Int32DecEq => "Int32.decEq",
                IntrinsicImplementation::Int32DecLe => "Int32.decLe",
                _ => "Int32.decLt",
            };
            let left = int32_argument(&args[0], operation, 0)?;
            let right = int32_argument(&args[1], operation, 1)?;
            let ordering = match implementation {
                IntrinsicImplementation::Int32DecEq => left == right,
                IntrinsicImplementation::Int32DecLe => left <= right,
                _ => left < right,
            };
            Ok(IntrinsicResult::scalar(Obj::mk_nat(usize::from(ordering))))
        }
        IntrinsicImplementation::Int32OfNat => {
            expect_arity(row, args, 1)?;
            let low = with_int_view(&args[0], "Int32.ofNat", 0, |view| {
                let limbs = view.magnitude.limbs_le();
                let low_word = limbs.first().copied().unwrap_or(0) as u32;
                if view.negative {
                    (!low_word).wrapping_add(1)
                } else {
                    low_word
                }
            })?;
            Ok(int32_result(low as i32))
        }
        IntrinsicImplementation::Int32ToInt => {
            expect_arity(row, args, 1)?;
            let value = int32_argument(&args[0], "Int32.toInt", 0)?;
            Ok(IntrinsicResult::owned(Obj::mk_int(i64::from(value))))
        }
        IntrinsicImplementation::Int32ToWidth => {
            expect_arity(row, args, 1)?;
            let value = int32_argument(&args[0], "Int32.toInt64", 0)?;
            signed_width_result(row, i64::from(value)).map_err(Into::into)
        }
        IntrinsicImplementation::Int64Add
        | IntrinsicImplementation::Int64Sub
        | IntrinsicImplementation::Int64Mul => {
            expect_arity(row, args, 2)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::Int64Add => "Int64.add",
                IntrinsicImplementation::Int64Sub => "Int64.sub",
                _ => "Int64.mul",
            };
            let left = int64_argument(&args[0], operation, 0)?;
            let right = int64_argument(&args[1], operation, 1)?;
            let value = match implementation {
                IntrinsicImplementation::Int64Add => left.wrapping_add(right),
                IntrinsicImplementation::Int64Sub => left.wrapping_sub(right),
                _ => left.wrapping_mul(right),
            };
            Ok(int64_result(value))
        }
        IntrinsicImplementation::Int64Div | IntrinsicImplementation::Int64Mod => {
            expect_arity(row, args, 2)?;
            let is_div = implementation == IntrinsicImplementation::Int64Div;
            let operation: &'static str = if is_div { "Int64.div" } else { "Int64.mod" };
            let dividend = int64_argument(&args[0], operation, 0)?;
            let divisor = int64_argument(&args[1], operation, 1)?;
            let value = if divisor == 0 {
                if is_div { 0i64 } else { dividend }
            } else {
                let widened = i128::from(dividend) / i128::from(divisor);
                let remainder = i128::from(dividend) % i128::from(divisor);
                (if is_div { widened } else { remainder }) as i64
            };
            Ok(int64_result(value))
        }
        IntrinsicImplementation::Int64Land
        | IntrinsicImplementation::Int64Lor
        | IntrinsicImplementation::Int64Xor => {
            expect_arity(row, args, 2)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::Int64Land => "Int64.land",
                IntrinsicImplementation::Int64Lor => "Int64.lor",
                _ => "Int64.xor",
            };
            let left = int64_argument(&args[0], operation, 0)?;
            let right = int64_argument(&args[1], operation, 1)?;
            let value = match implementation {
                IntrinsicImplementation::Int64Land => left & right,
                IntrinsicImplementation::Int64Lor => left | right,
                _ => left ^ right,
            };
            Ok(int64_result(value))
        }
        IntrinsicImplementation::Int64ShiftLeft | IntrinsicImplementation::Int64ShiftRight => {
            expect_arity(row, args, 2)?;
            let is_left = implementation == IntrinsicImplementation::Int64ShiftLeft;
            let operation: &'static str = if is_left {
                "Int64.shiftLeft"
            } else {
                "Int64.shiftRight"
            };
            let storage = uint64_argument(&args[0], operation, 0)?;
            let amount = int64_argument(&args[1], operation, 1)?;
            let amount = (((amount % 64) + 64) % 64) as u32;
            let value = if is_left {
                storage.wrapping_shl(amount)
            } else {
                ((storage as i64) >> amount) as u64
            };
            Ok(int64_result(value as i64))
        }
        IntrinsicImplementation::Int64Complement
        | IntrinsicImplementation::Int64Neg
        | IntrinsicImplementation::Int64Abs => {
            expect_arity(row, args, 1)?;
            let storage = uint64_argument(
                &args[0],
                match implementation {
                    IntrinsicImplementation::Int64Complement => "Int64.complement",
                    IntrinsicImplementation::Int64Neg => "Int64.neg",
                    _ => "Int64.abs",
                },
                0,
            )?;
            let signed = storage as i64;
            let value = match implementation {
                IntrinsicImplementation::Int64Complement => !signed,
                IntrinsicImplementation::Int64Neg => signed.wrapping_neg(),
                _ => signed.checked_abs().unwrap_or(signed),
            };
            Ok(int64_result(value))
        }
        IntrinsicImplementation::Int64DecEq
        | IntrinsicImplementation::Int64DecLe
        | IntrinsicImplementation::Int64DecLt => {
            expect_arity(row, args, 2)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::Int64DecEq => "Int64.decEq",
                IntrinsicImplementation::Int64DecLe => "Int64.decLe",
                _ => "Int64.decLt",
            };
            let left = int64_argument(&args[0], operation, 0)?;
            let right = int64_argument(&args[1], operation, 1)?;
            let ordering = match implementation {
                IntrinsicImplementation::Int64DecEq => left == right,
                IntrinsicImplementation::Int64DecLe => left <= right,
                _ => left < right,
            };
            Ok(IntrinsicResult::scalar(Obj::mk_nat(usize::from(ordering))))
        }
        IntrinsicImplementation::Int64OfNat => {
            expect_arity(row, args, 1)?;
            // Nat immediates retain the full unsigned payload; decoding them
            // as Int would truncate/sign-extend through the i32 scalar plane.
            // The pin's lean_int64_of_nat and lean_int64_of_int differ here.
            let low = if row == "extern:Int64.ofNat" {
                nat_low_u64(&args[0], "Int64.ofNat", 0)?
            } else {
                with_int_view(&args[0], "Int64.ofInt", 0, |view| {
                    let limbs = view.magnitude.limbs_le();
                    let low_word = limbs.first().copied().unwrap_or(0);
                    if view.negative {
                        (!low_word).wrapping_add(1)
                    } else {
                        low_word
                    }
                })?
            };
            Ok(int64_result(low as i64))
        }
        IntrinsicImplementation::Int64ToInt => {
            expect_arity(row, args, 1)?;
            let value = int64_argument(&args[0], "Int64.toInt", 0)?;
            Ok(IntrinsicResult::owned(Obj::mk_int(value)))
        }
        IntrinsicImplementation::Int64ToWidth => {
            expect_arity(row, args, 1)?;
            let value = int64_argument(&args[0], "Int64.toISize", 0)?;
            signed_width_result(row, value).map_err(Into::into)
        }
        IntrinsicImplementation::ISizeAdd
        | IntrinsicImplementation::ISizeSub
        | IntrinsicImplementation::ISizeMul => {
            expect_arity(row, args, 2)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::ISizeAdd => "ISize.add",
                IntrinsicImplementation::ISizeSub => "ISize.sub",
                _ => "ISize.mul",
            };
            let left = isize_argument(&args[0], operation, 0)?;
            let right = isize_argument(&args[1], operation, 1)?;
            let value = match implementation {
                IntrinsicImplementation::ISizeAdd => left.wrapping_add(right),
                IntrinsicImplementation::ISizeSub => left.wrapping_sub(right),
                _ => left.wrapping_mul(right),
            };
            Ok(isize_result(value))
        }
        IntrinsicImplementation::ISizeDiv | IntrinsicImplementation::ISizeMod => {
            expect_arity(row, args, 2)?;
            let is_div = implementation == IntrinsicImplementation::ISizeDiv;
            let operation: &'static str = if is_div { "ISize.div" } else { "ISize.mod" };
            let dividend = isize_argument(&args[0], operation, 0)?;
            let divisor = isize_argument(&args[1], operation, 1)?;
            let value = if divisor == 0 {
                if is_div { 0isize } else { dividend }
            } else {
                let widened = (dividend as i128) / (divisor as i128);
                let remainder = (dividend as i128) % (divisor as i128);
                (if is_div { widened } else { remainder }) as isize
            };
            Ok(isize_result(value))
        }
        IntrinsicImplementation::ISizeLand
        | IntrinsicImplementation::ISizeLor
        | IntrinsicImplementation::ISizeXor => {
            expect_arity(row, args, 2)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::ISizeLand => "ISize.land",
                IntrinsicImplementation::ISizeLor => "ISize.lor",
                _ => "ISize.xor",
            };
            let left = isize_argument(&args[0], operation, 0)?;
            let right = isize_argument(&args[1], operation, 1)?;
            let value = match implementation {
                IntrinsicImplementation::ISizeLand => left & right,
                IntrinsicImplementation::ISizeLor => left | right,
                _ => left ^ right,
            };
            Ok(isize_result(value))
        }
        IntrinsicImplementation::ISizeShiftLeft | IntrinsicImplementation::ISizeShiftRight => {
            expect_arity(row, args, 2)?;
            let is_left = implementation == IntrinsicImplementation::ISizeShiftLeft;
            let operation: &'static str = if is_left {
                "ISize.shiftLeft"
            } else {
                "ISize.shiftRight"
            };
            let storage = usize_argument(&args[0], operation, 0)?;
            let amount = isize_argument(&args[1], operation, 1)?;
            let num_bits = (std::mem::size_of::<isize>() * 8) as isize;
            let amount = (((amount % num_bits) + num_bits) % num_bits) as u32;
            let value = if is_left {
                storage.wrapping_shl(amount)
            } else {
                ((storage as isize) >> amount) as usize
            };
            Ok(isize_result(value as isize))
        }
        IntrinsicImplementation::ISizeComplement
        | IntrinsicImplementation::ISizeNeg
        | IntrinsicImplementation::ISizeAbs => {
            expect_arity(row, args, 1)?;
            let storage = usize_argument(
                &args[0],
                match implementation {
                    IntrinsicImplementation::ISizeComplement => "ISize.complement",
                    IntrinsicImplementation::ISizeNeg => "ISize.neg",
                    _ => "ISize.abs",
                },
                0,
            )?;
            let signed = storage as isize;
            let value = match implementation {
                IntrinsicImplementation::ISizeComplement => !signed,
                IntrinsicImplementation::ISizeNeg => signed.wrapping_neg(),
                _ => signed.checked_abs().unwrap_or(signed),
            };
            Ok(isize_result(value))
        }
        IntrinsicImplementation::ISizeDecEq
        | IntrinsicImplementation::ISizeDecLe
        | IntrinsicImplementation::ISizeDecLt => {
            expect_arity(row, args, 2)?;
            let operation: &'static str = match implementation {
                IntrinsicImplementation::ISizeDecEq => "ISize.decEq",
                IntrinsicImplementation::ISizeDecLe => "ISize.decLe",
                _ => "ISize.decLt",
            };
            let left = isize_argument(&args[0], operation, 0)?;
            let right = isize_argument(&args[1], operation, 1)?;
            let ordering = match implementation {
                IntrinsicImplementation::ISizeDecEq => left == right,
                IntrinsicImplementation::ISizeDecLe => left <= right,
                _ => left < right,
            };
            Ok(IntrinsicResult::scalar(Obj::mk_nat(usize::from(ordering))))
        }
        IntrinsicImplementation::ISizeOfNat => {
            expect_arity(row, args, 1)?;
            let low = if row == "extern:ISize.ofNat" {
                nat_low_u64(&args[0], "ISize.ofNat", 0)? as usize
            } else {
                with_int_view(&args[0], "ISize.ofInt", 0, |view| {
                    let limbs = view.magnitude.limbs_le();
                    let low_word = limbs.first().copied().unwrap_or(0) as usize;
                    if view.negative {
                        (!low_word).wrapping_add(1)
                    } else {
                        low_word
                    }
                })?
            };
            Ok(isize_result(low as isize))
        }
        IntrinsicImplementation::ISizeToInt => {
            expect_arity(row, args, 1)?;
            let value = isize_argument(&args[0], "ISize.toInt", 0)?;
            Ok(IntrinsicResult::owned(Obj::mk_int(value as i64)))
        }
        IntrinsicImplementation::ISizeToWidth => {
            expect_arity(row, args, 1)?;
            let value = isize_argument(&args[0], "ISize.toInt64", 0)?;
            signed_width_result(row, value as i64).map_err(Into::into)
        }
        IntrinsicImplementation::StringOfByteArray => {
            // The census retains the constructor's UTF-8 proof as its second
            // logical argument. That proof is erased before this one-argument
            // native ABI call. The generated borrowed/owned ownership rule
            // remains in force; a fresh String preserves every input alias.
            expect_arity(row, args, 1)?;
            string_from_byte_array(&args[0], MAX_STRING_CONVERSION_BYTES)
        }
        IntrinsicImplementation::StringToByteArray => {
            expect_arity(row, args, 1)?;
            string_to_byte_array(&args[0], MAX_STRING_CONVERSION_BYTES)
        }
        IntrinsicImplementation::StringAtEnd => {
            expect_arity(row, args, 2)?;
            let byte_len = string_data(&args[0], "String.atEnd", 0)?.len();
            let at_end = match nat_as_usize(&args[1], "String.atEnd", 1)? {
                Some(index) => index >= byte_len,
                None => true,
            };
            Ok(IntrinsicResult::scalar(Obj::mk_nat(usize::from(at_end))))
        }
        IntrinsicImplementation::StringCompare => {
            expect_arity(row, args, 2)?;
            let left = string_data(&args[0], "String.compare", 0)?;
            let right = string_data(&args[1], "String.compare", 1)?;
            let ordering = match left.cmp(right) {
                std::cmp::Ordering::Less => 0,
                std::cmp::Ordering::Equal => 1,
                std::cmp::Ordering::Greater => 2,
            };
            Ok(IntrinsicResult::scalar(Obj::mk_nat(ordering)))
        }
        IntrinsicImplementation::StringDecEq => {
            expect_arity(row, args, 2)?;
            let left = string_data(&args[0], "String.decEq", 0)?;
            let right = string_data(&args[1], "String.decEq", 1)?;
            Ok(IntrinsicResult::scalar(Obj::mk_nat(if left == right {
                1
            } else {
                0
            })))
        }
        IntrinsicImplementation::StringDecLt => {
            expect_arity(row, args, 2)?;
            let left = string_data(&args[0], "String.decidableLT", 0)?;
            let right = string_data(&args[1], "String.decidableLT", 1)?;
            Ok(IntrinsicResult::scalar(Obj::mk_nat(usize::from(
                left < right,
            ))))
        }
        IntrinsicImplementation::StringLength => {
            expect_arity(row, args, 1)?;
            // Pin `lean_string_length` boxes `m_length`, the stored UTF-8
            // scalar count. Recounting `chars()` agrees on objects we minted,
            // but would silently disagree with the Reference on a string whose
            // header and payload had drifted.
            if value_kind(&args[0]) != ValueKind::String {
                return Err(type_mismatch("String.length", 0, "String", &args[0]).into());
            }
            let Some((_, _, length, _)) = args[0].try_borrow_string_view() else {
                return Err(VmRefusal::InvalidStringObject.into());
            };
            if length > usize::MAX >> 1 {
                return Err(VmRefusal::NatOverflow {
                    operation: "String.length",
                }
                .into());
            }
            Ok(IntrinsicResult::owned(Obj::mk_nat(length)))
        }
        IntrinsicImplementation::StringUtf8ByteSize => {
            expect_arity(row, args, 1)?;
            let length = string_data(&args[0], "String.utf8ByteSize", 0)?.len();
            if length > usize::MAX >> 1 {
                return Err(VmRefusal::NatOverflow {
                    operation: "String.utf8ByteSize",
                }
                .into());
            }
            Ok(IntrinsicResult::owned(Obj::mk_nat(length)))
        }
        // The pin implements these on validated UTF-8 and asserts (UB) on
        // out-of-range scalars; here every such input is a typed range
        // refusal — an FL-INV-07 non-answer, never undefined behavior.
        IntrinsicImplementation::StringInternalIsEmpty => {
            expect_arity(row, args, 1)?;
            let empty = string_data(&args[0], "String.isEmpty", 0)?.is_empty();
            // The census rule is owned-result: Bool crosses as a boxed
            // constructor object, not a tagged scalar.
            Ok(IntrinsicResult::owned(Obj::mk_nat(usize::from(empty))))
        }
        IntrinsicImplementation::StringInternalIsPrefixOf => {
            expect_arity(row, args, 2)?;
            let prefix = string_data(&args[0], "String.isPrefixOf", 0)?;
            let candidate = string_data(&args[1], "String.isPrefixOf", 1)?;
            // UTF-8 is self-synchronizing, so a byte prefix is a character
            // prefix; the pin's `startsWith` agrees byte-for-byte here.
            let is_prefix = candidate.starts_with(prefix);
            Ok(IntrinsicResult::owned(Obj::mk_nat(usize::from(is_prefix))))
        }
        IntrinsicImplementation::StringContains => {
            expect_arity(row, args, 2)?;
            let haystack = string_text(&args[0], "String.contains", 0)?;
            let scalar = scalar_code_point(&args[1], "String.contains", 1)?;
            let needle = char::from_u32(scalar).ok_or(VmRefusal::NatOverflow {
                operation: "String.contains",
            })?;
            let contains = haystack.contains(needle);
            Ok(IntrinsicResult::owned(Obj::mk_nat(usize::from(contains))))
        }
        IntrinsicImplementation::StringNext => {
            expect_arity(row, args, 2)?;
            let bytes = string_data(&args[0], "String.next", 0)?;
            match nat_as_usize(&args[1], "String.next", 1)? {
                // The pin adds one at arbitrary precision; positions beyond
                // the machine word are outside this VM's Nat ceiling.
                None => Err(VmRefusal::NatOverflow {
                    operation: "String.next",
                }
                .into()),
                // `lean_string_utf8_next` (`object.cpp:2329`) answers `i + 1`
                // at and past the end: the default Char is one byte wide.
                Some(index) if index >= bytes.len() => index
                    .checked_add(1)
                    .map(|next| IntrinsicResult::owned(nat_from_u64(next as u64)))
                    .ok_or_else(|| {
                        VmRefusal::NatOverflow {
                            operation: "String.next",
                        }
                        .into()
                    }),
                Some(index) => {
                    let next = index + utf8_first_byte_width(bytes[index]);
                    Ok(IntrinsicResult::owned(Obj::mk_nat(next)))
                }
            }
        }
        IntrinsicImplementation::StringPrev => {
            expect_arity(row, args, 2)?;
            let bytes = string_data(&args[0], "String.prev", 0)?;
            match nat_as_usize(&args[1], "String.prev", 1)? {
                // The pin subtracts one at arbitrary precision; positions
                // beyond the machine word are outside this VM's Nat ceiling.
                None => Err(VmRefusal::NatOverflow {
                    operation: "String.prev",
                }
                .into()),
                Some(0) => Ok(IntrinsicResult::owned(Obj::mk_nat(0))),
                Some(index) if index > bytes.len() => {
                    Ok(IntrinsicResult::owned(Obj::mk_nat(index - 1)))
                }
                Some(mut index) => {
                    index -= 1;
                    while index > 0 && !is_utf8_first_byte(bytes[index]) {
                        index -= 1;
                    }
                    Ok(IntrinsicResult::owned(Obj::mk_nat(index)))
                }
            }
        }
        IntrinsicImplementation::StringExtract => {
            expect_arity(row, args, 3)?;
            let bytes = string_data(&args[0], "String.extract", 0)?;
            let begin = nat_as_usize(&args[1], "String.extract", 1)?;
            let end = nat_as_usize(&args[2], "String.extract", 2)?;
            let extracted =
                extract_utf8(bytes, begin, end).ok_or(VmRefusal::InvalidStringObject)?;
            Ok(IntrinsicResult::owned(Obj::mk_string(extracted.as_str())))
        }
        IntrinsicImplementation::StringDrop => {
            expect_arity(row, args, 2)?;
            let base = string_text(&args[0], "String.drop", 0)?;
            let count = nat_as_usize(&args[1], "String.drop", 1)?.unwrap_or(usize::MAX);
            let dropped: String = base.chars().skip(count).collect();
            Ok(IntrinsicResult::owned(Obj::mk_string(&dropped)))
        }
        IntrinsicImplementation::StringDropRight => {
            expect_arity(row, args, 2)?;
            let base = string_text(&args[0], "String.dropRight", 0)?;
            let count = nat_as_usize(&args[1], "String.dropRight", 1)?.unwrap_or(usize::MAX);
            let keep = base.chars().count().saturating_sub(count);
            let dropped: String = base.chars().take(keep).collect();
            Ok(IntrinsicResult::owned(Obj::mk_string(&dropped)))
        }
        IntrinsicImplementation::StringTrim => {
            expect_arity(row, args, 1)?;
            // `Char.isWhitespace` is exactly these four scalars at the pin.
            const WHITESPACE: [char; 4] = [' ', '\t', '\r', '\n'];
            let untrimmed = string_text(&args[0], "String.trim", 0)?;
            let trimmed = untrimmed.trim_matches(WHITESPACE);
            Ok(IntrinsicResult::owned(Obj::mk_string(trimmed)))
        }
        IntrinsicImplementation::StringCapitalize => {
            expect_arity(row, args, 1)?;
            let mut base = string_value(&args[0], "String.capitalize", 0)?;
            // `Char.toUpper` at the pin maps only 'a'..='z'; everything else
            // passes through unchanged.
            let mut chars = base.chars();
            if let Some(first @ 'a'..='z') = chars.next() {
                let mut capitalized = String::with_capacity(base.len());
                capitalized.push(first.to_ascii_uppercase());
                capitalized.push_str(chars.as_str());
                base = capitalized;
            }
            Ok(IntrinsicResult::owned(Obj::mk_string(&base)))
        }
        IntrinsicImplementation::ArraySize => {
            expect_arity(row, args, 1)?;
            let (size, _) = array_value(&args[0], "Array.size", 0)?;
            if size > usize::MAX >> 1 {
                return Err(VmRefusal::NatOverflow {
                    operation: "Array.size",
                }
                .into());
            }
            Ok(IntrinsicResult::raw_object(Obj::mk_nat(size)))
        }
        IntrinsicImplementation::ArrayGetInternal => {
            expect_arity(row, args, 2)?;
            let (size, _) = array_value(&args[0], "Array.getInternal", 0)?;
            let index = array_index(&args[1], "Array.getInternal", size)?;
            Ok(IntrinsicResult::owned(args[0].array_child(index)))
        }
        IntrinsicImplementation::ArrayGetDefault => {
            expect_arity(row, args, 3)?;
            let (size, _) = array_value(&args[1], "Array.get!Internal", 1)?;
            let index = nat_as_usize(&args[2], "Array.get!Internal", 2)?;
            let value = if let Some(index) = index.filter(|index| *index < size) {
                args[1].array_child(index)
            } else {
                arrays::report_bounds_panic()?;
                args[0].clone_ref()
            };
            // Both generated ABIs return raw_object. Retain the selected
            // value before the borrowed inputs leave the caller's frame.
            Ok(IntrinsicResult::raw_object(value))
        }
        IntrinsicImplementation::ArrayUGet => {
            expect_arity(row, args, 2)?;
            let (size, _) = array_value(&args[0], "Array.uget", 0)?;
            let index = usize_argument(&args[1], "Array.uget", 1)?;
            if index >= size {
                return Err(VmRefusal::ArrayIndexOutOfBounds { index, size }.into());
            }
            Ok(IntrinsicResult::raw_object(args[0].array_child(index)))
        }
        IntrinsicImplementation::ArrayGetBorrowed => {
            expect_arity(row, args, 2)?;
            let (size, _) = array_value(&args[0], "Array.ugetBorrowed", 0)?;
            let index = usize_argument(&args[1], "Array.ugetBorrowed", 1)?;
            if index >= size {
                return Err(VmRefusal::ArrayIndexOutOfBounds { index, size }.into());
            }
            Ok(IntrinsicResult::borrowed_promoted(
                args[0].array_child(index),
            ))
        }
        IntrinsicImplementation::ArrayUSize => {
            expect_arity(row, args, 1)?;
            let (size, _) = array_value(&args[0], "Array.usize", 0)?;
            Ok(usize_result(size))
        }
        IntrinsicImplementation::NatDecEq
        | IntrinsicImplementation::NatDecLe
        | IntrinsicImplementation::NatDecLt => {
            expect_arity(row, args, 2)?;
            if args[0].is_scalar() && args[1].is_scalar() {
                let ordering = match implementation {
                    IntrinsicImplementation::NatDecEq => args[0].unbox() == args[1].unbox(),
                    IntrinsicImplementation::NatDecLe => args[0].unbox() <= args[1].unbox(),
                    _ => args[0].unbox() < args[1].unbox(),
                };
                return Ok(IntrinsicResult::scalar(Obj::mk_nat(usize::from(ordering))));
            }
            let (operation, op) = match implementation {
                IntrinsicImplementation::NatDecEq => ("Nat.decEq", AbiNatCmp::Eq),
                IntrinsicImplementation::NatDecLe => ("Nat.decLe", AbiNatCmp::Le),
                _ => ("Nat.decLt", AbiNatCmp::Lt),
            };
            with_nat_views(&args[0], &args[1], operation, |_, _| ())?;
            let ordering = args[0].abi_nat_cmp(op, &args[1]);
            Ok(IntrinsicResult::scalar(Obj::mk_nat(usize::from(ordering))))
        }
        // ByteArray.push transfers its consumed reference so the native export
        // retains the pin's growth and copy-on-write behavior.
        IntrinsicImplementation::ByteArraySize => {
            expect_arity(row, args, 1)?;
            let bytes = byte_array_bytes(&args[0], "ByteArray.size", 0)?;
            if bytes.len() > usize::MAX >> 1 {
                return Err(VmRefusal::NatOverflow {
                    operation: "ByteArray.size",
                }
                .into());
            }
            Ok(IntrinsicResult::owned(Obj::mk_nat(bytes.len())))
        }
        IntrinsicImplementation::ByteArrayUGet => {
            expect_arity(row, args, 2)?;
            let bytes = byte_array_bytes(&args[0], "ByteArray.uget", 0)?;
            let index = usize_argument(&args[1], "ByteArray.uget", 1)?;
            if index >= bytes.len() {
                return Err(VmRefusal::ArrayIndexOutOfBounds {
                    index,
                    size: bytes.len(),
                }
                .into());
            }
            Ok(IntrinsicResult::scalar(Obj::mk_nat(usize::from(
                bytes[index],
            ))))
        }
        IntrinsicImplementation::ByteArrayUSize => {
            expect_arity(row, args, 1)?;
            let bytes = byte_array_bytes(&args[0], "ByteArray.usize", 0)?;
            Ok(usize_result(bytes.len()))
        }
        IntrinsicImplementation::ByteArrayGet | IntrinsicImplementation::ByteArrayGetBang => {
            expect_arity(row, args, 2)?;
            let bytes = byte_array_bytes(&args[0], "ByteArray.get", 0)?;
            let byte = match nat_as_usize(&args[1], "ByteArray.get", 1)? {
                Some(index) if index < bytes.len() => bytes[index],
                index if implementation == IntrinsicImplementation::ByteArrayGet => {
                    return Err(VmRefusal::ArrayIndexOutOfBounds {
                        index: index.unwrap_or(usize::MAX),
                        size: bytes.len(),
                    }
                    .into());
                }
                _ => 0,
            };
            Ok(IntrinsicResult::scalar(Obj::mk_nat(usize::from(byte))))
        }
        IntrinsicImplementation::ByteArrayMk => {
            expect_arity(row, args, 1)?;
            let (size, _) = array_value(&args[0], "ByteArray.mk", 0)?;
            let mut bytes = Vec::with_capacity(size);
            for index in 0..size {
                let element = args[0].array_child(index);
                bytes.push(byte_argument(&element, "ByteArray.mk", 0)?);
            }
            Ok(IntrinsicResult::owned(mk_byte_array(&bytes)))
        }
        IntrinsicImplementation::ByteArrayData => {
            expect_arity(row, args, 1)?;
            let bytes = byte_array_bytes(&args[0], "ByteArray.data", 0)?;
            let items: Vec<Obj> = bytes
                .iter()
                .map(|byte| Obj::mk_nat(usize::from(*byte)))
                .collect();
            Ok(IntrinsicResult::owned(Obj::mk_array(items)))
        }
        IntrinsicImplementation::ByteArrayEmptyWithCapacity => {
            expect_arity(row, args, 1)?;
            // Capacity is an allocation fact; the empty value is canonical.
            with_nat_view(&args[0], "ByteArray.emptyWithCapacity", 0, |_| ())?;
            Ok(IntrinsicResult::owned(mk_byte_array(&[])))
        }
        IntrinsicImplementation::ByteArrayBeq | IntrinsicImplementation::ByteArrayDecEq => {
            expect_arity(row, args, 2)?;
            let left = byte_array_bytes(&args[0], "ByteArray.beq", 0)?;
            let right = byte_array_bytes(&args[1], "ByteArray.beq", 1)?;
            let equal = left == right;
            Ok(IntrinsicResult::scalar(Obj::mk_nat(usize::from(equal))))
        }
        IntrinsicImplementation::ByteArrayCompare => {
            expect_arity(row, args, 2)?;
            let left = byte_array_bytes(&args[0], "ByteArray.compare", 0)?;
            let right = byte_array_bytes(&args[1], "ByteArray.compare", 1)?;
            let ord = match left.cmp(right) {
                std::cmp::Ordering::Less => 0usize,
                std::cmp::Ordering::Equal => 1usize,
                std::cmp::Ordering::Greater => 2usize,
            };
            Ok(IntrinsicResult::scalar(Obj::mk_nat(ord)))
        }
        IntrinsicImplementation::ByteArrayDecLt => {
            expect_arity(row, args, 2)?;
            let left = byte_array_bytes(&args[0], "ByteArray.decidableLT", 0)?;
            let right = byte_array_bytes(&args[1], "ByteArray.decidableLT", 1)?;
            Ok(IntrinsicResult::scalar(Obj::mk_nat(usize::from(
                left < right,
            ))))
        }
        IntrinsicImplementation::ByteArrayHash => {
            expect_arity(row, args, 1)?;
            let bytes = byte_array_bytes(&args[0], "ByteArray.hash", 0)?;
            // The UInt64 result retains all 64 bits, including the high bit.
            Ok(uint64_result(fln_core::lean_hash::murmur_hash_64a(
                bytes, 11,
            )))
        }
        IntrinsicImplementation::ByteArrayValidateUtf8 => {
            expect_arity(row, args, 1)?;
            let bytes = byte_array_bytes(&args[0], "ByteArray.validateUTF8", 0)?;
            let valid = validate_utf8_bytes(bytes);
            Ok(IntrinsicResult::owned(Obj::mk_nat(usize::from(valid))))
        }
        IntrinsicImplementation::PlatformNumBits => {
            expect_arity(row, args, 1)?;
            // Marrow refuses non-64-bit targets at compile time because its
            // ABI layout twin is certified only for 64-bit little-endian
            // hosts. The erased subtype proof has no runtime field.
            Ok(IntrinsicResult::owned(Obj::mk_nat(
                std::mem::size_of::<usize>() * 8,
            )))
        }
        IntrinsicImplementation::PlatformIsWindows => {
            expect_arity(row, args, 1)?;
            Ok(IntrinsicResult::owned(Obj::mk_nat(usize::from(cfg!(
                target_os = "windows"
            )))))
        }
        IntrinsicImplementation::PlatformIsOsx => {
            expect_arity(row, args, 1)?;
            Ok(IntrinsicResult::owned(Obj::mk_nat(usize::from(cfg!(
                target_os = "macos"
            )))))
        }
        IntrinsicImplementation::PlatformIsLinux => {
            expect_arity(row, args, 1)?;
            Ok(IntrinsicResult::owned(Obj::mk_nat(usize::from(cfg!(
                target_os = "linux"
            )))))
        }
        IntrinsicImplementation::PlatformIsEmscripten => {
            expect_arity(row, args, 1)?;
            Ok(IntrinsicResult::owned(Obj::mk_nat(usize::from(cfg!(
                target_os = "emscripten"
            )))))
        }
        IntrinsicImplementation::PlatformTarget => {
            expect_arity(row, args, 1)?;
            let target = if cfg!(all(target_arch = "x86_64", target_os = "linux")) {
                "x86_64-unknown-linux-gnu"
            } else if cfg!(all(target_arch = "aarch64", target_os = "linux")) {
                "aarch64-unknown-linux-gnu"
            } else if cfg!(all(target_arch = "aarch64", target_os = "macos")) {
                "aarch64-apple-darwin"
            } else if cfg!(all(target_arch = "x86_64", target_os = "windows")) {
                "x86_64-pc-windows-msvc"
            } else {
                "unknown"
            };
            Ok(IntrinsicResult::owned(Obj::mk_string(target)))
        }
        IntrinsicImplementation::PlatformHardwareConcurrency => {
            expect_arity(row, args, 1)?;
            let cpus = std::thread::available_parallelism()
                .map(|n| u32::try_from(n.get()).unwrap_or(u32::MAX))
                .unwrap_or(0);
            Ok(IntrinsicResult::owned(Obj::mk_nat(cpus as usize)))
        }
        IntrinsicImplementation::RuntimeHold | IntrinsicImplementation::RuntimeForget => {
            expect_arity(row, args, 1)?;
            Ok(IntrinsicResult::owned(Obj::mk_nat(0)))
        }
        IntrinsicImplementation::RuntimeMarkMultiThreaded => {
            expect_arity(row, args, 1)?;
            args[0].make_mt();
            Ok(IntrinsicResult::owned(args[0].clone_ref()))
        }
        IntrinsicImplementation::RuntimeMarkPersistent => {
            expect_arity(row, args, 1)?;
            args[0].make_persistent();
            Ok(IntrinsicResult::owned(args[0].clone_ref()))
        }
        IntrinsicImplementation::LeanClosureMaxArgs => {
            expect_arity(row, args, 1)?;
            Ok(IntrinsicResult::owned(Obj::mk_nat(16)))
        }
        IntrinsicImplementation::LeanMaxSmallNat => {
            expect_arity(row, args, 1)?;
            Ok(IntrinsicResult::owned(Obj::mk_nat(usize::MAX >> 1)))
        }
        IntrinsicImplementation::LeanInternalIsStage0 => {
            expect_arity(row, args, 1)?;
            Ok(IntrinsicResult::scalar(Obj::mk_nat(0)))
        }
        IntrinsicImplementation::LeanInternalHasLlvmBackend => {
            expect_arity(row, args, 1)?;
            Ok(IntrinsicResult::owned(Obj::mk_nat(0)))
        }
        IntrinsicImplementation::LeanVersionGetMajor => {
            expect_arity(row, args, 1)?;
            Ok(IntrinsicResult::owned(Obj::mk_nat(4)))
        }
        IntrinsicImplementation::LeanVersionGetMinor => {
            expect_arity(row, args, 1)?;
            Ok(IntrinsicResult::owned(Obj::mk_nat(36)))
        }
        IntrinsicImplementation::LeanVersionGetPatch => {
            expect_arity(row, args, 1)?;
            Ok(IntrinsicResult::owned(Obj::mk_nat(0)))
        }
        IntrinsicImplementation::LeanVersionGetIsRelease => {
            expect_arity(row, args, 1)?;
            Ok(IntrinsicResult::scalar(Obj::mk_nat(1)))
        }
        IntrinsicImplementation::LeanVersionGetSpecialDesc => {
            expect_arity(row, args, 1)?;
            Ok(IntrinsicResult::owned(Obj::mk_string("")))
        }
        IntrinsicImplementation::IoProcessGetPid => {
            expect_arity(row, args, 0)?;
            Ok(IntrinsicResult::owned(Obj::mk_nat(
                std::process::id() as usize
            )))
        }
        IntrinsicImplementation::IoGetTid => {
            expect_arity(row, args, 0)?;
            use std::hash::{Hash, Hasher};
            let mut hasher = std::collections::hash_map::DefaultHasher::new();
            std::thread::current().id().hash(&mut hasher);
            let tid = hasher.finish().max(1);
            Ok(IntrinsicResult::owned(Obj::mk_ctor(
                0,
                Vec::new(),
                &tid.to_ne_bytes(),
            )))
        }
        IntrinsicImplementation::IoCancel => {
            expect_arity(row, args, 1)?;
            expect_value_kind(&args[0], "IO.cancel", 0, "Task", ValueKind::Task)?;
            if args[0].finished_task_value().is_none() {
                return Err(VmRefusal::UnsupportedTaskState.into());
            }
            Ok(IntrinsicResult::owned(Obj::mk_nat(0)))
        }
        IntrinsicImplementation::IoCheckCancelled => {
            expect_arity(row, args, 0)?;
            // Golem's managerless execution path has no current scheduled
            // task. This is the pin's exact non-task-manager observation;
            // host execution cancellation remains the separate scheduler
            // probe sampled before every instruction.
            Ok(IntrinsicResult::owned(Obj::mk_nat(0)))
        }
        IntrinsicImplementation::IoInitializing => {
            expect_arity(row, args, 0)?;
            // Observes the scoped thread-local Golem initialization phase set
            // by `CommandExecutionContext::with_initializing(true)` during
            // `execute_module_initializers` (1 while initializing, 0 afterward).
            let active = GOLEM_INITIALIZING_PHASE.with(std::cell::Cell::get);
            Ok(IntrinsicResult::owned(Obj::mk_nat(usize::from(active))))
        }
        IntrinsicImplementation::IoGetStdout => {
            expect_arity(row, args, 0)?;
            // The generated zero-argument BaseIO extern returns the actual
            // current native stream. Core wraps it only after validating the
            // pinned Stream model; no source-level IO result is made here.
            Obj::stdio_stdout().map(IntrinsicResult::owned).ok_or(
                VmRefusal::NativeStdoutContract {
                    reason: "stdout is not the exact native six-method stream over one Handle",
                }
                .into(),
            )
        }
        IntrinsicImplementation::IoGetStdin => {
            expect_arity(row, args, 0)?;
            Obj::stdio_stdin().map(IntrinsicResult::owned).ok_or(
                VmRefusal::NativeStdoutContract {
                    reason: "stdin is not the exact native six-method stream over one Handle",
                }
                .into(),
            )
        }
        IntrinsicImplementation::IoGetStderr => {
            expect_arity(row, args, 0)?;
            Obj::stdio_stderr().map(IntrinsicResult::owned).ok_or(
                VmRefusal::NativeStdoutContract {
                    reason: "stderr is not the exact native six-method stream over one Handle",
                }
                .into(),
            )
        }
        IntrinsicImplementation::FileHandleMk => {
            expect_arity(row, args, 2)?;
            // The generated native row erases the logical world argument.
            // Core's checked action wrapper controls when this call occurs;
            // VM uses its sole erased token, never a caller-provided pointer.
            Obj::try_file_open(&args[0], &args[1], &Obj::mk_nat(0))
                .map(IntrinsicResult::owned)
                .map_err(|error| VmRefusal::NativeFileIo { error }.into())
        }
        IntrinsicImplementation::FileHandlePutStr => {
            expect_arity(row, args, 2)?;
            args[0]
                .try_file_put_str(&args[1], &Obj::mk_nat(0))
                .map(IntrinsicResult::owned)
                .map_err(|error| VmRefusal::NativeFileIo { error }.into())
        }
        IntrinsicImplementation::FileHandleFlush => {
            expect_arity(row, args, 1)?;
            args[0]
                .try_file_flush(&Obj::mk_nat(0))
                .map(IntrinsicResult::owned)
                .map_err(|error| VmRefusal::NativeFileIo { error }.into())
        }
        IntrinsicImplementation::FileHandleRewind
        | IntrinsicImplementation::FileHandleTruncate
        | IntrinsicImplementation::FileHandleUnlock => {
            expect_arity(row, args, 1)?;
            let world = Obj::mk_nat(0);
            let result = match implementation {
                IntrinsicImplementation::FileHandleRewind => args[0].try_file_rewind(&world),
                IntrinsicImplementation::FileHandleTruncate => args[0].try_file_truncate(&world),
                _ => args[0].try_file_unlock(&world),
            };
            result
                .map(IntrinsicResult::owned)
                .map_err(|error| VmRefusal::NativeFileIo { error }.into())
        }
        IntrinsicImplementation::FileHandleLock | IntrinsicImplementation::FileHandleTryLock => {
            expect_arity(row, args, 2)?;
            let operation = if implementation == IntrinsicImplementation::FileHandleLock {
                "IO.FS.Handle.lock"
            } else {
                "IO.FS.Handle.tryLock"
            };
            let exclusive = bool_value(&args[1], operation, 1)?;
            let world = Obj::mk_nat(0);
            let result = if implementation == IntrinsicImplementation::FileHandleLock {
                args[0].try_file_lock(exclusive, &world)
            } else {
                args[0].try_file_try_lock(exclusive, &world)
            };
            result
                .map(IntrinsicResult::owned)
                .map_err(|error| VmRefusal::NativeFileIo { error }.into())
        }
        IntrinsicImplementation::FileHandleGetLine => {
            expect_arity(row, args, 1)?;
            args[0]
                .try_file_get_line(
                    &Obj::mk_nat(0),
                    MAX_FILE_READ_INPUT_BYTES,
                    MAX_FILE_READ_OUTPUT_BYTES,
                )
                .map(IntrinsicResult::owned)
                .map_err(file_read_failure)
        }
        IntrinsicImplementation::FileHandleRead => {
            expect_arity(row, args, 2)?;
            args[0]
                .try_file_read(&args[1], &Obj::mk_nat(0), MAX_FILE_READ_CHUNK_BYTES)
                .map(IntrinsicResult::owned)
                .map_err(file_read_failure)
        }
        IntrinsicImplementation::FileHandleWrite => {
            expect_arity(row, args, 2)?;
            args[0]
                .try_file_write(&args[1], &Obj::mk_nat(0))
                .map(IntrinsicResult::owned)
                .map_err(|error| VmRefusal::NativeFileIo { error }.into())
        }
        IntrinsicImplementation::FileHandleIsTty => {
            expect_arity(row, args, 1)?;
            args[0]
                .try_file_is_tty(&Obj::mk_nat(0))
                .map(|value| IntrinsicResult::owned(Obj::mk_nat(usize::from(value))))
                .map_err(|error| VmRefusal::NativeFileIo { error }.into())
        }
        IntrinsicImplementation::FilePathMetadata
        | IntrinsicImplementation::FilePathSymlinkMetadata => {
            expect_arity(row, args, 1)?;
            let world = Obj::mk_nat(0);
            let result = if implementation == IntrinsicImplementation::FilePathMetadata {
                Obj::try_file_metadata(&args[0], &world)
            } else {
                Obj::try_file_symlink_metadata(&args[0], &world)
            };
            result
                .map(IntrinsicResult::owned)
                .map_err(|error| VmRefusal::NativeFileIo { error }.into())
        }
        IntrinsicImplementation::FilePathReadDir => {
            expect_arity(row, args, 1)?;
            Obj::try_file_read_dir(&args[0], &Obj::mk_nat(0))
                .map(IntrinsicResult::owned)
                .map_err(|error| VmRefusal::NativeFileIo { error }.into())
        }
        IntrinsicImplementation::IoCurrentDir => {
            expect_arity(row, args, 0)?;
            Obj::try_current_dir(&Obj::mk_nat(0))
                .map(IntrinsicResult::owned)
                .map_err(|error| VmRefusal::NativeFileIo { error }.into())
        }
        IntrinsicImplementation::FileRealPath => {
            expect_arity(row, args, 1)?;
            Obj::try_real_path(&args[0], &Obj::mk_nat(0))
                .map(IntrinsicResult::owned)
                .map_err(|error| VmRefusal::NativeFileIo { error }.into())
        }
        IntrinsicImplementation::FileCreateDir
        | IntrinsicImplementation::FileRemoveDir
        | IntrinsicImplementation::FileRemoveFile => {
            expect_arity(row, args, 1)?;
            let world = Obj::mk_nat(0);
            let result = match implementation {
                IntrinsicImplementation::FileCreateDir => Obj::try_create_dir(&args[0], &world),
                IntrinsicImplementation::FileRemoveDir => Obj::try_remove_dir(&args[0], &world),
                _ => Obj::try_remove_file(&args[0], &world),
            };
            result
                .map(IntrinsicResult::owned)
                .map_err(|error| VmRefusal::NativeFileIo { error }.into())
        }
        IntrinsicImplementation::FileRename | IntrinsicImplementation::FileHardLink => {
            expect_arity(row, args, 2)?;
            let world = Obj::mk_nat(0);
            let result = if implementation == IntrinsicImplementation::FileRename {
                Obj::try_rename(&args[0], &args[1], &world)
            } else {
                Obj::try_hard_link(&args[0], &args[1], &world)
            };
            result
                .map(IntrinsicResult::owned)
                .map_err(|error| VmRefusal::NativeFileIo { error }.into())
        }
        IntrinsicImplementation::IoGetEnv => {
            expect_arity(row, args, 1)?;
            Obj::try_get_env(&args[0], &Obj::mk_nat(0))
                .map(IntrinsicResult::owned)
                .map_err(|error| VmRefusal::NativeFileIo { error }.into())
        }
        IntrinsicImplementation::IoMonoMsNow | IntrinsicImplementation::IoMonoNanosNow => {
            expect_arity(row, args, 0)?;
            let world = Obj::mk_nat(0);
            let result = if matches!(implementation, IntrinsicImplementation::IoMonoMsNow) {
                Obj::try_mono_ms_now(&world)
            } else {
                Obj::try_mono_nanos_now(&world)
            };
            result
                .map(IntrinsicResult::owned)
                .map_err(|error| VmRefusal::NativeFileIo { error }.into())
        }
        IntrinsicImplementation::IoGetTaskState => {
            expect_arity(row, args, 1)?;
            expect_value_kind(&args[0], "IO.getTaskState", 0, "Task", ValueKind::Task)?;
            if args[0].finished_task_value().is_none() {
                return Err(VmRefusal::UnsupportedTaskState.into());
            }
            // The pin returns state 2 for a finished task before consulting
            // the task manager. Golem creates only finished tasks in its
            // managerless execution slice, so this is the complete reachable
            // arm; scheduled and waiting states remain typed unsupported.
            Ok(IntrinsicResult::owned(Obj::mk_nat(2)))
        }
        IntrinsicImplementation::IoWait => {
            expect_arity(row, args, 1)?;
            expect_value_kind(&args[0], "IO.wait", 0, "finished Task", ValueKind::Task)?;
            args[0]
                .finished_task_value()
                .map(IntrinsicResult::owned)
                .ok_or_else(|| VmRefusal::UnsupportedTaskState.into())
        }
        IntrinsicImplementation::IoWaitAny => {
            expect_arity(row, args, 1)?;
            expect_value_kind(
                &args[0],
                "IO.waitAny",
                0,
                "non-empty List (Task _)",
                ValueKind::Ctor(1),
            )?;
            let first = args[0]
                .try_ctor_child(0)
                .ok_or(VmRefusal::InvalidCtorObject)?;
            expect_value_kind(&first, "IO.waitAny", 0, "finished Task", ValueKind::Task)?;
            first
                .finished_task_value()
                .map(IntrinsicResult::owned)
                .ok_or_else(|| VmRefusal::UnsupportedTaskState.into())
        }
        IntrinsicImplementation::IoGetNumHeartbeats => {
            expect_arity(row, args, 0)?;
            Ok(IntrinsicResult::owned(nat_from_u64(
                fln_rt::heartbeat::allocation_heartbeats(),
            )))
        }
        IntrinsicImplementation::IoSetNumHeartbeats => {
            expect_arity(row, args, 1)?;
            let count = nat_low_u64(&args[0], "IO.setNumHeartbeats", 0)?;
            fln_rt::heartbeat::set_allocation_heartbeats(count);
            Ok(IntrinsicResult::owned(Obj::mk_nat(0)))
        }
        IntrinsicImplementation::RefNew => {
            expect_arity(row, args, 1)?;
            Ok(IntrinsicResult::owned(Obj::mk_ref(args[0].clone_ref())))
        }
        IntrinsicImplementation::RefGet => {
            expect_arity(row, args, 1)?;
            expect_value_kind(&args[0], "ST.Prim.Ref.get", 0, "ST.Ref", ValueKind::Ref)?;
            let Some(value) = args[0].try_ref_get() else {
                return Err(VmRefusal::InvalidRefObject.into());
            };
            Ok(IntrinsicResult::owned(value))
        }
        IntrinsicImplementation::RefTake => {
            expect_arity(row, args, 1)?;
            expect_value_kind(&args[0], "ST.Prim.Ref.take", 0, "ST.Ref", ValueKind::Ref)?;
            let Some(value) = args[0].try_ref_take() else {
                return Err(VmRefusal::InvalidRefObject.into());
            };
            Ok(IntrinsicResult::owned(value))
        }
        IntrinsicImplementation::RefSet => {
            expect_arity(row, args, 2)?;
            expect_value_kind(
                &args[0],
                if row == "extern:ST.Prim.Ref.put" {
                    "ST.Prim.Ref.put"
                } else {
                    "ST.Prim.Ref.set"
                },
                0,
                "ST.Ref",
                ValueKind::Ref,
            )?;
            args[0].ref_set(args[1].clone_ref());
            Ok(IntrinsicResult::owned(Obj::mk_nat(0)))
        }
        IntrinsicImplementation::RefSwap => {
            expect_arity(row, args, 2)?;
            expect_value_kind(&args[0], "ST.Prim.Ref.swap", 0, "ST.Ref", ValueKind::Ref)?;
            let Some(old) = args[0].try_ref_take() else {
                return Err(VmRefusal::InvalidRefObject.into());
            };
            args[0].ref_set(args[1].clone_ref());
            Ok(IntrinsicResult::owned(old))
        }
        IntrinsicImplementation::RefPtrEq => {
            expect_arity(row, args, 2)?;
            expect_value_kind(&args[0], "ST.Prim.Ref.ptrEq", 0, "ST.Ref", ValueKind::Ref)?;
            expect_value_kind(&args[1], "ST.Prim.Ref.ptrEq", 1, "ST.Ref", ValueKind::Ref)?;
            Ok(IntrinsicResult::owned(Obj::mk_nat(
                if args[0].ref_ptr_eq(&args[1]) { 1 } else { 0 },
            )))
        }
        IntrinsicImplementation::ThunkPure => {
            expect_arity(row, args, 1)?;
            Ok(IntrinsicResult::owned(Obj::mk_thunk_value(
                args[0].clone_ref(),
            )))
        }
        IntrinsicImplementation::ThunkNew => {
            expect_arity(row, args, 1)?;
            expect_value_kind(&args[0], "Thunk.mk", 0, "Golem closure", ValueKind::Closure)?;
            if args[0].closure_shell_parts().is_none() && !args[0].is_callable_native_closure() {
                return Err(VmRefusal::UnsupportedNativeClosure.into());
            }
            Ok(IntrinsicResult::owned(Obj::mk_thunk_closure(
                args[0].clone_ref(),
            )))
        }
        IntrinsicImplementation::TaskPure => {
            expect_arity(row, args, 1)?;
            Ok(IntrinsicResult::owned(Obj::mk_task_pure(
                args[0].clone_ref(),
            )))
        }
        IntrinsicImplementation::TaskGet => {
            expect_arity(row, args, 1)?;
            expect_value_kind(&args[0], "Task.get", 0, "finished Task", ValueKind::Task)?;
            args[0]
                .finished_task_value()
                .map(IntrinsicResult::owned)
                .ok_or_else(|| VmRefusal::UnsupportedTaskState.into())
        }
        IntrinsicImplementation::BaseIoAsTask
        | IntrinsicImplementation::BaseIoBindTask
        | IntrinsicImplementation::BaseIoMapTask
        | IntrinsicImplementation::ThunkGet
        | IntrinsicImplementation::TaskSpawn
        | IntrinsicImplementation::TaskMap
        | IntrinsicImplementation::TaskBind
        | IntrinsicImplementation::StringTraversal(_)
        | IntrinsicImplementation::ExprTraversal(_)
        | IntrinsicImplementation::DbgTrace
        | IntrinsicImplementation::Unsupported => Err(VmRefusal::UnsupportedIntrinsic {
            row: row.to_string(),
        }
        .into()),
    }
}

fn delayed_thunk_operand(args: Vec<Obj>) -> Result<Obj, VmRefusal> {
    const ROW: &str = "extern:Thunk.get";
    expect_arity(ROW, &args, 1)?;
    let thunk = args
        .into_iter()
        .next()
        .ok_or_else(|| VmRefusal::IntrinsicArity {
            row: ROW.to_string(),
            expected: 1,
            actual: 0,
        })?;
    expect_value_kind(&thunk, "Thunk.get", 0, "Thunk", ValueKind::Thunk)?;
    Ok(thunk)
}

fn cache_thunk_value(thunk: &Obj, value: &Obj) -> Result<(), Stop> {
    if thunk.complete_claimed_thunk(value.clone_ref()) {
        return Ok(());
    }
    Err(Stop::InternalFault(InternalFault::new(
        "FLBC-THUNK-COMPLETION",
        "claimed thunk rejected its single completion",
    )))
}

fn task_composition_argument_ownership(
    program: &ValidatedProgram,
    closure: &Obj,
    payload: &Obj,
    with_world: bool,
) -> Result<Vec<ArgumentOwnership>, VmRefusal> {
    let count = 1 + usize::from(with_world);
    let plan = plan_apply(program, closure, count, None, None)?;
    let ownership = program
        .function(plan.function)
        .and_then(|function| function.parameter_ownership.get(plan.captures.len()..))
        .and_then(|parameters| parameters.get(..count))
        .ok_or(VmRefusal::MalformedClosure {
            reason: "task composition continuation parameters are absent",
        })?;
    // finished_task_value retained the payload. Its owned handle is moved
    // into the callback frame (or partial closure), including when the
    // callback declares Borrowed access. Dropping the source task is safe.
    // Another task may still own the payload, so this retain cannot grant
    // Unique. A Scalar parameter also requires the physical value to be tagged.
    let payload_ownership = if payload.is_scalar() {
        ArgumentOwnership::Scalar
    } else {
        ArgumentOwnership::Owned
    };
    for (argument, (expected, actual)) in ownership
        .iter()
        .copied()
        .zip(
            std::iter::once(payload_ownership)
                .chain(with_world.then_some(ArgumentOwnership::Scalar)),
        )
        .enumerate()
    {
        if expected == ArgumentOwnership::Unique
            || (expected == ArgumentOwnership::Scalar && actual != ArgumentOwnership::Scalar)
        {
            return Err(VmRefusal::ApplyOwnershipMismatch {
                function: plan.function,
                argument,
                expected,
                actual,
            });
        }
    }
    Ok(ownership.to_vec())
}

fn closure_intrinsic_application(
    program: &ValidatedProgram,
    implementation: IntrinsicImplementation,
    row: &'static str,
    args: Vec<Obj>,
) -> Result<IntrinsicApplication, VmRefusal> {
    match implementation {
        IntrinsicImplementation::DbgTrace => diagnostics::trace(program, row, args),
        IntrinsicImplementation::BaseIoAsTask | IntrinsicImplementation::TaskSpawn => {
            let [closure, priority] = exact_owned_args(row, args)?;
            let operation = if implementation == IntrinsicImplementation::BaseIoAsTask {
                "BaseIO.asTask"
            } else {
                "Task.spawn"
            };
            expect_golem_task_closure(&closure, operation, 0)?;
            // Priority is a Nat; the managerless path ignores the number.
            // An mpz priority is still a Nat — refusing it as a type
            // mismatch would treat 2^64 as ill-typed rather than a valid
            // (and here unused) priority.
            with_nat_view(&priority, operation, 1, |_| ())?;
            // Source callbacks borrow their token, while ABI callbacks may
            // declare this internally supplied scalar zero Scalar or Owned.
            // Honor the validated target's next parameter, after its captures,
            // without granting a Unique argument or relaxing ordinary Apply.
            let plan = plan_apply(program, &closure, 1, None, None)?;
            let ownership = program
                .function(plan.function)
                .and_then(|function| function.parameter_ownership.get(plan.captures.len()))
                .copied()
                .ok_or(VmRefusal::MalformedClosure {
                    reason: "task continuation parameter is absent",
                })?;
            if ownership == ArgumentOwnership::Unique {
                return Err(VmRefusal::ApplyOwnershipMismatch {
                    function: plan.function,
                    argument: 0,
                    expected: ownership,
                    actual: ArgumentOwnership::Scalar,
                });
            }
            Ok(IntrinsicApplication {
                row,
                closure,
                arguments: vec![Obj::mk_nat(0)],
                argument_ownership: vec![ownership],
                completion: IntrinsicCompletion::WrapPure,
                trace: None,
            })
        }
        IntrinsicImplementation::BaseIoMapTask => {
            let [closure, task, priority, sync] = exact_owned_args(row, args)?;
            expect_golem_task_closure(&closure, "BaseIO.mapTask", 0)?;
            expect_value_kind(&task, "BaseIO.mapTask", 1, "finished Task", ValueKind::Task)?;
            with_nat_view(&priority, "BaseIO.mapTask", 2, |_| ())?;
            bool_value(&sync, "BaseIO.mapTask", 3)?;
            let argument = task
                .finished_task_value()
                .ok_or(VmRefusal::UnsupportedTaskState)?;
            let argument_ownership =
                task_composition_argument_ownership(program, &closure, &argument, true)?;
            Ok(IntrinsicApplication {
                row,
                closure,
                arguments: vec![argument, Obj::mk_nat(0)],
                argument_ownership,
                completion: IntrinsicCompletion::WrapPure,
                trace: None,
            })
        }
        IntrinsicImplementation::BaseIoBindTask => {
            let [task, closure, priority, sync] = exact_owned_args(row, args)?;
            expect_value_kind(
                &task,
                "BaseIO.bindTask",
                0,
                "finished Task",
                ValueKind::Task,
            )?;
            expect_golem_task_closure(&closure, "BaseIO.bindTask", 1)?;
            with_nat_view(&priority, "BaseIO.bindTask", 2, |_| ())?;
            bool_value(&sync, "BaseIO.bindTask", 3)?;
            let argument = task
                .finished_task_value()
                .ok_or(VmRefusal::UnsupportedTaskState)?;
            let argument_ownership =
                task_composition_argument_ownership(program, &closure, &argument, true)?;
            Ok(IntrinsicApplication {
                row,
                closure,
                arguments: vec![argument, Obj::mk_nat(0)],
                argument_ownership,
                completion: IntrinsicCompletion::RequireFinishedTask,
                trace: None,
            })
        }
        IntrinsicImplementation::TaskMap => {
            let [closure, task, priority, sync] = exact_owned_args(row, args)?;
            expect_golem_task_closure(&closure, "Task.map", 0)?;
            expect_value_kind(&task, "Task.map", 1, "finished Task", ValueKind::Task)?;
            with_nat_view(&priority, "Task.map", 2, |_| ())?;
            bool_value(&sync, "Task.map", 3)?;
            let argument = task
                .finished_task_value()
                .ok_or(VmRefusal::UnsupportedTaskState)?;
            let argument_ownership =
                task_composition_argument_ownership(program, &closure, &argument, false)?;
            Ok(IntrinsicApplication {
                row,
                closure,
                arguments: vec![argument],
                argument_ownership,
                completion: IntrinsicCompletion::WrapPure,
                trace: None,
            })
        }
        IntrinsicImplementation::TaskBind => {
            let [task, closure, priority, sync] = exact_owned_args(row, args)?;
            expect_value_kind(&task, "Task.bind", 0, "finished Task", ValueKind::Task)?;
            expect_golem_task_closure(&closure, "Task.bind", 1)?;
            with_nat_view(&priority, "Task.bind", 2, |_| ())?;
            bool_value(&sync, "Task.bind", 3)?;
            let argument = task
                .finished_task_value()
                .ok_or(VmRefusal::UnsupportedTaskState)?;
            let argument_ownership =
                task_composition_argument_ownership(program, &closure, &argument, false)?;
            Ok(IntrinsicApplication {
                row,
                closure,
                arguments: vec![argument],
                argument_ownership,
                completion: IntrinsicCompletion::RequireFinishedTask,
                trace: None,
            })
        }
        IntrinsicImplementation::BoolToSmallWord(_)
        | IntrinsicImplementation::BoolToWideWord(_)
        | IntrinsicImplementation::StrictAnd
        | IntrinsicImplementation::StrictOr
        | IntrinsicImplementation::NatAdd
        | IntrinsicImplementation::NatBeq
        | IntrinsicImplementation::NatBle
        | IntrinsicImplementation::NatSub
        | IntrinsicImplementation::NatMul
        | IntrinsicImplementation::NatDiv
        | IntrinsicImplementation::NatGcd
        | IntrinsicImplementation::NatLand
        | IntrinsicImplementation::NatLog2
        | IntrinsicImplementation::NatLor
        | IntrinsicImplementation::NatMod
        | IntrinsicImplementation::NatPow
        | IntrinsicImplementation::NatPowMod
        | IntrinsicImplementation::NatPred
        | IntrinsicImplementation::NatShiftLeft
        | IntrinsicImplementation::NatShiftRight
        | IntrinsicImplementation::NatXor
        | IntrinsicImplementation::StringAppend
        | IntrinsicImplementation::StringOfByteArray
        | IntrinsicImplementation::StringToByteArray
        | IntrinsicImplementation::StringAtEnd
        | IntrinsicImplementation::StringCompare
        | IntrinsicImplementation::StringDecEq
        | IntrinsicImplementation::StringDecLt
        | IntrinsicImplementation::StringLength
        | IntrinsicImplementation::StringUtf8ByteSize
        | IntrinsicImplementation::StringCapitalize
        | IntrinsicImplementation::StringContains
        | IntrinsicImplementation::StringDrop
        | IntrinsicImplementation::StringDropRight
        | IntrinsicImplementation::StringExtract
        | IntrinsicImplementation::StringInternalIsEmpty
        | IntrinsicImplementation::StringInternalIsPrefixOf
        | IntrinsicImplementation::NatDecEq
        | IntrinsicImplementation::NatDecLe
        | IntrinsicImplementation::NatDecLt
        | IntrinsicImplementation::NatDivExact
        | IntrinsicImplementation::NatModCore
        | IntrinsicImplementation::IntAdd
        | IntrinsicImplementation::IntSub
        | IntrinsicImplementation::IntMul
        | IntrinsicImplementation::IntNeg
        | IntrinsicImplementation::IntNegSucc
        | IntrinsicImplementation::IntOfNat
        | IntrinsicImplementation::IntNatAbs
        | IntrinsicImplementation::IntDecEq
        | IntrinsicImplementation::IntDecLe
        | IntrinsicImplementation::IntDecLt
        | IntrinsicImplementation::IntDecNonneg
        | IntrinsicImplementation::IntEDiv
        | IntrinsicImplementation::IntEMod
        | IntrinsicImplementation::IntTDiv
        | IntrinsicImplementation::IntTMod
        | IntrinsicImplementation::IntDivExact
        | IntrinsicImplementation::UInt8Add
        | IntrinsicImplementation::UInt8Sub
        | IntrinsicImplementation::UInt8Mul
        | IntrinsicImplementation::UInt8Div
        | IntrinsicImplementation::UInt8Mod
        | IntrinsicImplementation::UInt8Land
        | IntrinsicImplementation::UInt8Lor
        | IntrinsicImplementation::UInt8Xor
        | IntrinsicImplementation::UInt8ShiftLeft
        | IntrinsicImplementation::UInt8ShiftRight
        | IntrinsicImplementation::UInt8Complement
        | IntrinsicImplementation::UInt8Neg
        | IntrinsicImplementation::UInt8Log2
        | IntrinsicImplementation::UInt8DecEq
        | IntrinsicImplementation::UInt8DecLe
        | IntrinsicImplementation::UInt8DecLt
        | IntrinsicImplementation::UInt8OfNat
        | IntrinsicImplementation::UInt8ToNat
        | IntrinsicImplementation::UInt8ToUInt16
        | IntrinsicImplementation::UInt8ToUInt32
        | IntrinsicImplementation::UInt8ToUInt64
        | IntrinsicImplementation::UInt8ToUSize
        | IntrinsicImplementation::UInt16Add
        | IntrinsicImplementation::UInt16Sub
        | IntrinsicImplementation::UInt16Mul
        | IntrinsicImplementation::UInt16Div
        | IntrinsicImplementation::UInt16Mod
        | IntrinsicImplementation::UInt16Land
        | IntrinsicImplementation::UInt16Lor
        | IntrinsicImplementation::UInt16Xor
        | IntrinsicImplementation::UInt16ShiftLeft
        | IntrinsicImplementation::UInt16ShiftRight
        | IntrinsicImplementation::UInt16Complement
        | IntrinsicImplementation::UInt16Neg
        | IntrinsicImplementation::UInt16Log2
        | IntrinsicImplementation::UInt16DecEq
        | IntrinsicImplementation::UInt16DecLe
        | IntrinsicImplementation::UInt16DecLt
        | IntrinsicImplementation::UInt16OfNat
        | IntrinsicImplementation::UInt16ToNat
        | IntrinsicImplementation::UInt16ToUInt8
        | IntrinsicImplementation::UInt16ToUInt32
        | IntrinsicImplementation::UInt16ToUInt64
        | IntrinsicImplementation::UInt16ToUSize
        | IntrinsicImplementation::UInt32Add
        | IntrinsicImplementation::UInt32Sub
        | IntrinsicImplementation::UInt32Mul
        | IntrinsicImplementation::UInt32Div
        | IntrinsicImplementation::UInt32Mod
        | IntrinsicImplementation::UInt32Land
        | IntrinsicImplementation::UInt32Lor
        | IntrinsicImplementation::UInt32Xor
        | IntrinsicImplementation::UInt32ShiftLeft
        | IntrinsicImplementation::UInt32ShiftRight
        | IntrinsicImplementation::UInt32Complement
        | IntrinsicImplementation::UInt32Neg
        | IntrinsicImplementation::UInt32Log2
        | IntrinsicImplementation::UInt32DecEq
        | IntrinsicImplementation::UInt32DecLe
        | IntrinsicImplementation::UInt32DecLt
        | IntrinsicImplementation::UInt32OfNat
        | IntrinsicImplementation::UInt32ToNat
        | IntrinsicImplementation::UInt32ToUInt8
        | IntrinsicImplementation::UInt32ToUInt16
        | IntrinsicImplementation::UInt32ToUInt64
        | IntrinsicImplementation::UInt32ToUSize
        | IntrinsicImplementation::UInt64Add
        | IntrinsicImplementation::UInt64Sub
        | IntrinsicImplementation::UInt64Mul
        | IntrinsicImplementation::UInt64Div
        | IntrinsicImplementation::UInt64Mod
        | IntrinsicImplementation::UInt64Land
        | IntrinsicImplementation::UInt64Lor
        | IntrinsicImplementation::UInt64Xor
        | IntrinsicImplementation::UInt64ShiftLeft
        | IntrinsicImplementation::UInt64ShiftRight
        | IntrinsicImplementation::UInt64Complement
        | IntrinsicImplementation::UInt64Neg
        | IntrinsicImplementation::UInt64Log2
        | IntrinsicImplementation::UInt64DecEq
        | IntrinsicImplementation::UInt64DecLe
        | IntrinsicImplementation::UInt64DecLt
        | IntrinsicImplementation::UInt64OfNat
        | IntrinsicImplementation::UInt64ToNat
        | IntrinsicImplementation::UInt64ToUInt8
        | IntrinsicImplementation::UInt64ToUInt16
        | IntrinsicImplementation::UInt64ToUInt32
        | IntrinsicImplementation::UInt64ToUSize
        | IntrinsicImplementation::UInt64MixHash
        | IntrinsicImplementation::USizeAdd
        | IntrinsicImplementation::USizeSub
        | IntrinsicImplementation::USizeMul
        | IntrinsicImplementation::USizeDiv
        | IntrinsicImplementation::USizeMod
        | IntrinsicImplementation::USizeLand
        | IntrinsicImplementation::USizeLor
        | IntrinsicImplementation::USizeXor
        | IntrinsicImplementation::USizeShiftLeft
        | IntrinsicImplementation::USizeShiftRight
        | IntrinsicImplementation::USizeComplement
        | IntrinsicImplementation::USizeNeg
        | IntrinsicImplementation::USizeLog2
        | IntrinsicImplementation::USizeDecEq
        | IntrinsicImplementation::USizeDecLe
        | IntrinsicImplementation::USizeDecLt
        | IntrinsicImplementation::USizeOfNat
        | IntrinsicImplementation::USizeToNat
        | IntrinsicImplementation::USizeToUInt8
        | IntrinsicImplementation::USizeToUInt16
        | IntrinsicImplementation::USizeToUInt32
        | IntrinsicImplementation::USizeToUInt64
        | IntrinsicImplementation::USizeRepr
        | IntrinsicImplementation::Int8Add
        | IntrinsicImplementation::Int8Sub
        | IntrinsicImplementation::Int8Mul
        | IntrinsicImplementation::Int8Div
        | IntrinsicImplementation::Int8Mod
        | IntrinsicImplementation::Int8Land
        | IntrinsicImplementation::Int8Lor
        | IntrinsicImplementation::Int8Xor
        | IntrinsicImplementation::Int8ShiftLeft
        | IntrinsicImplementation::Int8ShiftRight
        | IntrinsicImplementation::Int8Complement
        | IntrinsicImplementation::Int8Neg
        | IntrinsicImplementation::Int8Abs
        | IntrinsicImplementation::Int8DecEq
        | IntrinsicImplementation::Int8DecLe
        | IntrinsicImplementation::Int8DecLt
        | IntrinsicImplementation::Int8OfNat
        | IntrinsicImplementation::Int8ToInt
        | IntrinsicImplementation::Int8ToWidth
        | IntrinsicImplementation::Int16Add
        | IntrinsicImplementation::Int16Sub
        | IntrinsicImplementation::Int16Mul
        | IntrinsicImplementation::Int16Div
        | IntrinsicImplementation::Int16Mod
        | IntrinsicImplementation::Int16Land
        | IntrinsicImplementation::Int16Lor
        | IntrinsicImplementation::Int16Xor
        | IntrinsicImplementation::Int16ShiftLeft
        | IntrinsicImplementation::Int16ShiftRight
        | IntrinsicImplementation::Int16Complement
        | IntrinsicImplementation::Int16Neg
        | IntrinsicImplementation::Int16Abs
        | IntrinsicImplementation::Int16DecEq
        | IntrinsicImplementation::Int16DecLe
        | IntrinsicImplementation::Int16DecLt
        | IntrinsicImplementation::Int16OfNat
        | IntrinsicImplementation::Int16ToInt
        | IntrinsicImplementation::Int16ToWidth
        | IntrinsicImplementation::Int32Add
        | IntrinsicImplementation::Int32Sub
        | IntrinsicImplementation::Int32Mul
        | IntrinsicImplementation::Int32Div
        | IntrinsicImplementation::Int32Mod
        | IntrinsicImplementation::Int32Land
        | IntrinsicImplementation::Int32Lor
        | IntrinsicImplementation::Int32Xor
        | IntrinsicImplementation::Int32ShiftLeft
        | IntrinsicImplementation::Int32ShiftRight
        | IntrinsicImplementation::Int32Complement
        | IntrinsicImplementation::Int32Neg
        | IntrinsicImplementation::Int32Abs
        | IntrinsicImplementation::Int32DecEq
        | IntrinsicImplementation::Int32DecLe
        | IntrinsicImplementation::Int32DecLt
        | IntrinsicImplementation::Int32OfNat
        | IntrinsicImplementation::Int32ToInt
        | IntrinsicImplementation::Int32ToWidth
        | IntrinsicImplementation::Int64Add
        | IntrinsicImplementation::Int64Sub
        | IntrinsicImplementation::Int64Mul
        | IntrinsicImplementation::Int64Div
        | IntrinsicImplementation::Int64Mod
        | IntrinsicImplementation::Int64Land
        | IntrinsicImplementation::Int64Lor
        | IntrinsicImplementation::Int64Xor
        | IntrinsicImplementation::Int64ShiftLeft
        | IntrinsicImplementation::Int64ShiftRight
        | IntrinsicImplementation::Int64Complement
        | IntrinsicImplementation::Int64Neg
        | IntrinsicImplementation::Int64Abs
        | IntrinsicImplementation::Int64DecEq
        | IntrinsicImplementation::Int64DecLe
        | IntrinsicImplementation::Int64DecLt
        | IntrinsicImplementation::Int64OfNat
        | IntrinsicImplementation::Int64ToInt
        | IntrinsicImplementation::Int64ToWidth
        | IntrinsicImplementation::ISizeAdd
        | IntrinsicImplementation::ISizeSub
        | IntrinsicImplementation::ISizeMul
        | IntrinsicImplementation::ISizeDiv
        | IntrinsicImplementation::ISizeMod
        | IntrinsicImplementation::ISizeLand
        | IntrinsicImplementation::ISizeLor
        | IntrinsicImplementation::ISizeXor
        | IntrinsicImplementation::ISizeShiftLeft
        | IntrinsicImplementation::ISizeShiftRight
        | IntrinsicImplementation::ISizeComplement
        | IntrinsicImplementation::ISizeNeg
        | IntrinsicImplementation::ISizeAbs
        | IntrinsicImplementation::ISizeDecEq
        | IntrinsicImplementation::ISizeDecLe
        | IntrinsicImplementation::ISizeDecLt
        | IntrinsicImplementation::ISizeOfNat
        | IntrinsicImplementation::ISizeToInt
        | IntrinsicImplementation::ISizeToWidth
        | IntrinsicImplementation::ByteArrayBeq
        | IntrinsicImplementation::ByteArrayCompare
        | IntrinsicImplementation::ByteArrayCopySlice
        | IntrinsicImplementation::ByteArrayData
        | IntrinsicImplementation::ByteArrayDecEq
        | IntrinsicImplementation::ByteArrayDecLt
        | IntrinsicImplementation::ByteArrayEmptyWithCapacity
        | IntrinsicImplementation::ByteArrayGet
        | IntrinsicImplementation::ByteArrayGetBang
        | IntrinsicImplementation::ByteArrayHash
        | IntrinsicImplementation::ByteArrayMk
        | IntrinsicImplementation::ByteArrayPush
        | IntrinsicImplementation::ByteArraySet
        | IntrinsicImplementation::ByteArraySetBang
        | IntrinsicImplementation::ByteArraySize
        | IntrinsicImplementation::ByteArrayUSize
        | IntrinsicImplementation::ByteArrayUGet
        | IntrinsicImplementation::ByteArrayUset
        | IntrinsicImplementation::ByteArrayValidateUtf8
        | IntrinsicImplementation::StringNext
        | IntrinsicImplementation::StringTraversal(_)
        | IntrinsicImplementation::ExprTraversal(_)
        | IntrinsicImplementation::StringPrev
        | IntrinsicImplementation::StringPush
        | IntrinsicImplementation::StringTrim
        | IntrinsicImplementation::ArraySize
        | IntrinsicImplementation::ArrayGetInternal
        | IntrinsicImplementation::ArrayGetDefault
        | IntrinsicImplementation::ArrayUGet
        | IntrinsicImplementation::ArrayGetBorrowed
        | IntrinsicImplementation::ArrayUSize
        | IntrinsicImplementation::ArrayPush
        | IntrinsicImplementation::PlatformNumBits
        | IntrinsicImplementation::PlatformIsWindows
        | IntrinsicImplementation::PlatformIsOsx
        | IntrinsicImplementation::PlatformIsLinux
        | IntrinsicImplementation::PlatformIsEmscripten
        | IntrinsicImplementation::PlatformTarget
        | IntrinsicImplementation::PlatformHardwareConcurrency
        | IntrinsicImplementation::RuntimeHold
        | IntrinsicImplementation::RuntimeForget
        | IntrinsicImplementation::RuntimeMarkMultiThreaded
        | IntrinsicImplementation::RuntimeMarkPersistent
        | IntrinsicImplementation::LeanClosureMaxArgs
        | IntrinsicImplementation::LeanMaxSmallNat
        | IntrinsicImplementation::LeanInternalIsStage0
        | IntrinsicImplementation::LeanInternalHasLlvmBackend
        | IntrinsicImplementation::LeanVersionGetMajor
        | IntrinsicImplementation::LeanVersionGetMinor
        | IntrinsicImplementation::LeanVersionGetPatch
        | IntrinsicImplementation::LeanVersionGetIsRelease
        | IntrinsicImplementation::LeanVersionGetSpecialDesc
        | IntrinsicImplementation::IoProcessGetPid
        | IntrinsicImplementation::IoGetTid
        | IntrinsicImplementation::IoCancel
        | IntrinsicImplementation::IoCheckCancelled
        | IntrinsicImplementation::IoInitializing
        | IntrinsicImplementation::IoGetStdout
        | IntrinsicImplementation::IoGetStdin
        | IntrinsicImplementation::IoGetStderr
        | IntrinsicImplementation::FileHandleMk
        | IntrinsicImplementation::FileHandlePutStr
        | IntrinsicImplementation::FileHandleGetLine
        | IntrinsicImplementation::FileHandleRead
        | IntrinsicImplementation::FileHandleWrite
        | IntrinsicImplementation::FileHandleFlush
        | IntrinsicImplementation::FileHandleRewind
        | IntrinsicImplementation::FileHandleTruncate
        | IntrinsicImplementation::FileHandleLock
        | IntrinsicImplementation::FileHandleTryLock
        | IntrinsicImplementation::FileHandleUnlock
        | IntrinsicImplementation::FileHandleIsTty
        | IntrinsicImplementation::FilePathMetadata
        | IntrinsicImplementation::FilePathSymlinkMetadata
        | IntrinsicImplementation::FilePathReadDir
        | IntrinsicImplementation::IoCurrentDir
        | IntrinsicImplementation::FileRealPath
        | IntrinsicImplementation::FileCreateDir
        | IntrinsicImplementation::FileRemoveDir
        | IntrinsicImplementation::FileRemoveFile
        | IntrinsicImplementation::FileRename
        | IntrinsicImplementation::FileHardLink
        | IntrinsicImplementation::IoGetEnv
        | IntrinsicImplementation::IoMonoMsNow
        | IntrinsicImplementation::IoMonoNanosNow
        | IntrinsicImplementation::IoGetTaskState
        | IntrinsicImplementation::IoWait
        | IntrinsicImplementation::IoWaitAny
        | IntrinsicImplementation::IoGetNumHeartbeats
        | IntrinsicImplementation::IoSetNumHeartbeats
        | IntrinsicImplementation::VoidMk
        | IntrinsicImplementation::RefNew
        | IntrinsicImplementation::RefGet
        | IntrinsicImplementation::RefTake
        | IntrinsicImplementation::RefSet
        | IntrinsicImplementation::RefSwap
        | IntrinsicImplementation::RefPtrEq
        | IntrinsicImplementation::ThunkPure
        | IntrinsicImplementation::ThunkNew
        | IntrinsicImplementation::ThunkGet
        | IntrinsicImplementation::TaskPure
        | IntrinsicImplementation::TaskGet
        | IntrinsicImplementation::ArrayConstruction(_)
        | IntrinsicImplementation::ArrayExtra(_)
        | IntrinsicImplementation::FloatArray(_)
        | IntrinsicImplementation::Float(_)
        | IntrinsicImplementation::RuntimeNative(_)
        | IntrinsicImplementation::StringInternal(_)
        | IntrinsicImplementation::MacroNative(_)
        | IntrinsicImplementation::ExprNative(_)
        | IntrinsicImplementation::LevelNative(_)
        | IntrinsicImplementation::NameNative(_)
        | IntrinsicImplementation::PanicCore
        | IntrinsicImplementation::Unsupported => Err(VmRefusal::UnsupportedIntrinsic {
            row: row.to_string(),
        }),
    }
}

fn exact_owned_args<const N: usize>(row: &str, args: Vec<Obj>) -> Result<[Obj; N], VmRefusal> {
    args.try_into()
        .map_err(|args: Vec<Obj>| VmRefusal::IntrinsicArity {
            row: row.to_string(),
            expected: N,
            actual: args.len(),
        })
}

fn expect_golem_task_closure(
    value: &Obj,
    operation: &'static str,
    argument: usize,
) -> Result<(), VmRefusal> {
    expect_value_kind(
        value,
        operation,
        argument,
        "Golem closure",
        ValueKind::Closure,
    )?;
    if value.closure_shell_parts().is_none() {
        return Err(VmRefusal::UnsupportedNativeClosure);
    }
    Ok(())
}

fn complete_intrinsic_application(
    completion: IntrinsicCompletion,
    value: Obj,
) -> Result<IntrinsicResult, VmRefusal> {
    match completion {
        IntrinsicCompletion::RawResult => Ok(IntrinsicResult::raw_object(value)),
        IntrinsicCompletion::WrapPure => Ok(IntrinsicResult::owned(Obj::mk_task_pure(value))),
        IntrinsicCompletion::RequireFinishedTask => {
            expect_value_kind(
                &value,
                "Task.bind result",
                0,
                "finished Task",
                ValueKind::Task,
            )?;
            if value.finished_task_value().is_none() {
                return Err(VmRefusal::UnsupportedTaskState);
            }
            Ok(IntrinsicResult::owned(value))
        }
    }
}

fn expect_arity(row: &str, args: &[Obj], expected: usize) -> Result<(), VmRefusal> {
    if args.len() != expected {
        return Err(VmRefusal::IntrinsicArity {
            row: row.to_string(),
            expected,
            actual: args.len(),
        });
    }
    Ok(())
}

fn expect_value_kind(
    value: &Obj,
    operation: &'static str,
    argument: usize,
    expected: &'static str,
    expected_kind: ValueKind,
) -> Result<(), VmRefusal> {
    let actual = value_kind(value);
    if actual != expected_kind {
        return Err(VmRefusal::TypeMismatch {
            operation,
            argument,
            expected,
            actual,
        });
    }
    Ok(())
}

fn with_nat_view<R>(
    value: &Obj,
    operation: &'static str,
    argument: usize,
    use_view: impl FnOnce(BigNatView<'_>) -> R,
) -> Result<R, VmRefusal> {
    if value.is_scalar() {
        let limb = [value.unbox() as u64];
        return Ok(use_view(BigNatView::from_limbs_le(&limb)));
    }
    if value_kind(value) != ValueKind::Mpz {
        return Err(type_mismatch(operation, argument, "Nat", value));
    }
    let Some((_, size, limbs)) = value.try_mpz_view() else {
        return Err(type_mismatch(operation, argument, "Nat", value));
    };
    if size < 0 {
        return Err(type_mismatch(operation, argument, "Nat", value));
    }
    Ok(use_view(BigNatView::from_limbs_le(limbs)))
}

fn with_nat_views<R>(
    left: &Obj,
    right: &Obj,
    operation: &'static str,
    use_views: impl FnOnce(BigNatView<'_>, BigNatView<'_>) -> R,
) -> Result<R, VmRefusal> {
    with_nat_view(left, operation, 0, |left| {
        with_nat_view(right, operation, 1, |right| use_views(left, right))
    })?
}

fn nat_magnitude_bytes(bits: u128) -> u64 {
    if bits <= u128::from(usize::BITS - 1) {
        return 0;
    }
    let limbs = bits.saturating_add(63) / 64;
    u64::try_from(limbs.saturating_mul(8)).unwrap_or(u64::MAX)
}

fn ensure_nat_bits(allowed: u64, result_bits: u128) -> Result<(), IntrinsicFailure> {
    let observed = nat_magnitude_bytes(result_bits);
    if observed > allowed {
        return Err(nat_magnitude_limit(allowed, observed));
    }
    Ok(())
}

fn nat_magnitude_limit(allowed: u64, observed: u64) -> IntrinsicFailure {
    IntrinsicFailure::NatMagnitudeLimit {
        allowed,
        observed: observed.max(allowed.saturating_add(1)),
    }
}

fn finish_nat_result(
    value: BigNat,
    max_nat_magnitude_bytes: u64,
) -> Result<IntrinsicResult, IntrinsicFailure> {
    let observed = match value.to_u64() {
        Some(value) if value <= (usize::MAX >> 1) as u64 => 0,
        _ => u64::try_from(value.limbs_le().len())
            .unwrap_or(u64::MAX)
            .saturating_mul(8),
    };
    if observed > max_nat_magnitude_bytes {
        return Err(nat_magnitude_limit(max_nat_magnitude_bytes, observed));
    }
    Ok(IntrinsicResult::owned(nat_from_big_nat(&value)))
}

fn nat_from_big_nat(value: &BigNat) -> Obj {
    match value.to_u64() {
        Some(value) if value <= (usize::MAX >> 1) as u64 => Obj::mk_nat(value as usize),
        _ => Obj::mk_mpz(value.limbs_le(), false),
    }
}

fn nat_value(value: &Obj, operation: &'static str, argument: usize) -> Result<usize, VmRefusal> {
    if !value.is_scalar() {
        return Err(type_mismatch(operation, argument, "Nat scalar", value));
    }
    Ok(value.unbox())
}

/// A Marrow `Nat` used as a host index. `None` means a well-typed Nat larger
/// than `usize::MAX` — out of range for every in-memory array, not a type error.
fn nat_as_usize(
    value: &Obj,
    operation: &'static str,
    argument: usize,
) -> Result<Option<usize>, VmRefusal> {
    with_nat_view(value, operation, argument, |view| {
        view.to_u64().and_then(|word| usize::try_from(word).ok())
    })
}

fn array_index(value: &Obj, operation: &'static str, size: usize) -> Result<usize, VmRefusal> {
    let Some(index) = nat_as_usize(value, operation, 1)? else {
        return Err(VmRefusal::ArrayIndexOutOfBounds {
            index: usize::MAX,
            size,
        });
    };
    if index >= size {
        return Err(VmRefusal::ArrayIndexOutOfBounds { index, size });
    }
    Ok(index)
}

fn nat_low_u64(value: &Obj, operation: &'static str, argument: usize) -> Result<u64, VmRefusal> {
    if value.is_scalar() {
        return Ok(value.unbox() as u64);
    }
    if value_kind(value) != ValueKind::Mpz {
        return Err(type_mismatch(operation, argument, "Nat", value));
    }
    let Some((_, size, limbs)) = value.try_mpz_view() else {
        return Err(type_mismatch(operation, argument, "Nat", value));
    };
    if size < 0 {
        return Err(type_mismatch(operation, argument, "Nat", value));
    }
    Ok(limbs.first().copied().unwrap_or(0))
}

fn nat_from_u64(value: u64) -> Obj {
    if value <= (usize::MAX >> 1) as u64 {
        Obj::mk_nat(value as usize)
    } else {
        Obj::mk_mpz(&[value], false)
    }
}

fn bool_value(value: &Obj, operation: &'static str, argument: usize) -> Result<bool, VmRefusal> {
    let value = nat_value(value, operation, argument)?;
    match value {
        0 => Ok(false),
        1 => Ok(true),
        value => Err(VmRefusal::InvalidBoolScalar {
            operation,
            argument,
            value,
        }),
    }
}

/// A decoded Marrow `Int`: a sign plus its magnitude. The pin stores small
/// values as i32-range scalars — `(int)((unsigned)lean_unbox(a))`,
/// src/include/lean/lean.h:1616 — and everything else as a signed mpz whose
/// `m_size` field carries the sign.
struct IntView<'a> {
    negative: bool,
    magnitude: BigNatView<'a>,
}

fn with_int_view<R>(
    value: &Obj,
    operation: &'static str,
    argument: usize,
    use_view: impl FnOnce(IntView<'_>) -> R,
) -> Result<R, VmRefusal> {
    if value.is_scalar() {
        let signed = i64::from(value.unbox() as u32 as i32);
        let limbs = [signed.unsigned_abs()];
        return Ok(use_view(IntView {
            negative: signed < 0,
            magnitude: BigNatView::from_limbs_le(&limbs),
        }));
    }
    if value_kind(value) != ValueKind::Mpz {
        return Err(type_mismatch(operation, argument, "Int", value));
    }
    let Some((_, size, limbs)) = value.try_mpz_view() else {
        return Err(type_mismatch(operation, argument, "Int", value));
    };
    Ok(use_view(IntView {
        negative: size < 0,
        magnitude: BigNatView::from_limbs_le(limbs),
    }))
}

fn with_int_views<R>(
    left: &Obj,
    right: &Obj,
    operation: &'static str,
    use_views: impl FnOnce(IntView<'_>, IntView<'_>) -> R,
) -> Result<R, VmRefusal> {
    with_int_view(left, operation, 0, |left| {
        with_int_view(right, operation, 1, |right| use_views(left, right))
    })?
}

/// Canonicalize a signed magnitude exactly as the pin re-boxes results:
/// scalar when it fits the i32 plane (lean_int64_to_int), signed mpz
/// otherwise, zero always positive.
fn int_obj(negative: bool, magnitude: &BigNat) -> Obj {
    if magnitude.is_zero() {
        return Obj::mk_int(0);
    }
    if let Some(word) = magnitude.to_u64() {
        // The negative endpoint has one more magnitude than the positive
        // endpoint. Testing the unsigned magnitude with i32::try_from would
        // incorrectly make -2^31 an mpz, observable in Float.scaleB's branch.
        let scalar_limit = if negative {
            i64::from(i32::MIN).unsigned_abs()
        } else {
            i32::MAX as u64
        };
        if word <= scalar_limit {
            return Obj::mk_int(if negative {
                -(word as i64)
            } else {
                word as i64
            });
        }
    }
    Obj::mk_mpz(magnitude.limbs_le(), negative)
}

fn finish_int_result(
    negative: bool,
    magnitude: BigNat,
    max_nat_magnitude_bytes: u64,
) -> Result<IntrinsicResult, IntrinsicFailure> {
    ensure_nat_bits(max_nat_magnitude_bytes, u128::from(magnitude.bit_length()))?;
    Ok(IntrinsicResult::owned(int_obj(negative, &magnitude)))
}

fn array_value(
    value: &Obj,
    operation: &'static str,
    argument: usize,
) -> Result<(usize, usize), VmRefusal> {
    if value_kind(value) != ValueKind::Array {
        return Err(type_mismatch(operation, argument, "Array", value));
    }
    value.try_array_view().ok_or(VmRefusal::InvalidArrayObject)
}

fn string_value(
    value: &Obj,
    operation: &'static str,
    argument: usize,
) -> Result<String, VmRefusal> {
    string_text(value, operation, argument).map(str::to_owned)
}

/// A string's text, checked to be UTF-8 and read in place.
fn string_text<'a>(
    value: &'a Obj,
    operation: &'static str,
    argument: usize,
) -> Result<&'a str, VmRefusal> {
    std::str::from_utf8(string_data(value, operation, argument)?)
        .map_err(|_| VmRefusal::InvalidStringObject)
}

/// The bytes of [`string_text`].
fn string_bytes<'a>(
    value: &'a Obj,
    operation: &'static str,
    argument: usize,
) -> Result<&'a [u8], VmRefusal> {
    string_text(value, operation, argument).map(str::as_bytes)
}

/// A string's bytes without its terminator, for a question whose answer the
/// header or a few bytes settle. Every string is checked when it is made, so
/// asking for a size or a position must not scan the text again: the pin
/// answers in constant time, and a loop over a string asks at every step.
fn string_data<'a>(
    value: &'a Obj,
    operation: &'static str,
    argument: usize,
) -> Result<&'a [u8], VmRefusal> {
    let buffer = strings::string_buffer(value, operation, argument)?;
    Ok(&buffer[..buffer.len() - 1])
}

/// The scalar argument of a string intrinsic, range-checked before any
/// `char` conversion. The pin asserts on out-of-range scalars; this VM
/// refuses with a typed range fault instead.
fn scalar_code_point(
    value: &Obj,
    operation: &'static str,
    argument: usize,
) -> Result<u32, VmRefusal> {
    let word = match nat_as_usize(value, operation, argument)? {
        Some(word) => word,
        None => return Err(VmRefusal::NatOverflow { operation }),
    };
    u32::try_from(word).map_err(|_| VmRefusal::NatOverflow { operation })
}

/// Width of the UTF-8 sequence led by `lead`, per the pin's
/// `lean_string_utf8_next_fast_cold`: an invalid lead byte advances by one.
fn utf8_first_byte_width(lead: u8) -> usize {
    if lead & 0xe0 == 0xc0 {
        2
    } else if lead & 0xf0 == 0xe0 {
        3
    } else if lead & 0xf8 == 0xf0 {
        4
    } else {
        1
    }
}

/// The pin's `is_utf8_first_byte`: does a byte begin a UTF-8 sequence?
const fn is_utf8_first_byte(byte: u8) -> bool {
    byte & 0x80 == 0 || byte & 0xe0 == 0xc0 || byte & 0xf0 == 0xe0 || byte & 0xf8 == 0xf0
}

/// Exact port of the pin's `lean_string_utf8_extract`, including its two
/// documented quirks: an empty result when `begin` is mid-character, and an
/// end clamped to the string when `end` is mid-character. Each non-scalar
/// position is independently out of range in the pinned runtime.
fn extract_utf8(bytes: &[u8], begin: Option<usize>, end: Option<usize>) -> Option<String> {
    let begin = begin.unwrap_or(usize::MAX);
    let end = end.unwrap_or(usize::MAX);
    let size = bytes.len();
    if begin >= end || begin >= size {
        return Some(String::new());
    }
    if !is_utf8_first_byte(bytes[begin]) {
        return Some(String::new());
    }
    let mut end = end;
    if end > size {
        end = size;
    }
    if end < size && !is_utf8_first_byte(bytes[end]) {
        end = size;
    }
    std::str::from_utf8(&bytes[begin..end])
        .ok()
        .map(std::borrow::ToOwned::to_owned)
}

fn mk_byte_array(bytes: &[u8]) -> Obj {
    Obj::mk_sarray(1, bytes)
}

// A Golem conversion-output ceiling, independent of Lean heartbeats. Check
// it on the borrowed native payload before scanning UTF-8 or copying bytes.
const MAX_STRING_CONVERSION_BYTES: usize = 16 * 1024 * 1024;

fn string_from_byte_array(
    value: &Obj,
    max_bytes: usize,
) -> Result<IntrinsicResult, IntrinsicFailure> {
    if value_kind(value) != ValueKind::ScalarArray {
        return Err(type_mismatch("String.ofByteArray", 0, "ByteArray", value).into());
    }
    let Some((1, _, _, bytes)) = value.try_borrow_sarray_view() else {
        return Err(VmRefusal::InvalidByteArrayObject.into());
    };
    if bytes.len() > max_bytes {
        return Err(IntrinsicFailure::StringBytesResource {
            operation: "String.ofByteArray",
            error: strings::ResourceError::OutputLimit {
                allowed: max_bytes as u64,
                observed: bytes.len() as u64,
            },
        });
    }
    // Trusted source ingress checks the logical validity proof. A malformed
    // direct FLBC caller still cannot mint a lossy or noncanonical String.
    let text = std::str::from_utf8(bytes).map_err(|_| VmRefusal::InvalidStringObject)?;
    let mut output = String::new();
    output
        .try_reserve_exact(text.len())
        .map_err(|_| IntrinsicFailure::StringBytesResource {
            operation: "String.ofByteArray",
            error: strings::ResourceError::Allocation {
                requested: text.len(),
            },
        })?;
    output.push_str(text);
    Ok(IntrinsicResult::owned(Obj::mk_string(&output)))
}

fn string_to_byte_array(
    value: &Obj,
    max_bytes: usize,
) -> Result<IntrinsicResult, IntrinsicFailure> {
    const OPERATION: &str = "String.toByteArray";
    if value_kind(value) != ValueKind::String {
        return Err(type_mismatch(OPERATION, 0, "String", value).into());
    }
    let (size, _, _, bytes) = value
        .try_borrow_string_view()
        .ok_or(VmRefusal::InvalidStringObject)?;
    // The native String buffer ends in a sentinel NUL. Embedded NULs are
    // payload, and must survive both conversions unchanged.
    let bytes = &bytes[..size - 1];
    if bytes.len() > max_bytes {
        return Err(IntrinsicFailure::StringBytesResource {
            operation: OPERATION,
            error: strings::ResourceError::OutputLimit {
                allowed: max_bytes as u64,
                observed: bytes.len() as u64,
            },
        });
    }
    std::str::from_utf8(bytes).map_err(|_| VmRefusal::InvalidStringObject)?;
    let mut output = Vec::new();
    output
        .try_reserve_exact(bytes.len())
        .map_err(|_| IntrinsicFailure::StringBytesResource {
            operation: OPERATION,
            error: strings::ResourceError::Allocation {
                requested: bytes.len(),
            },
        })?;
    output.extend_from_slice(bytes);
    // The extern borrows the String and returns an independently owned byte
    // array. Reusing the String buffer would expose its terminator and aliases.
    Ok(IntrinsicResult::owned(mk_byte_array(&output)))
}

fn string_bytes_exhausted(operation: &str, error: strings::ResourceError, location: &str) -> Stop {
    match error {
        strings::ResourceError::TraversalLimit { allowed, observed } => Stop::Inconclusive(
            Inconclusive::resource(ResourceUsage {
                reason: ResourceReason::ExecutionSteps,
                allowed,
                observed,
            })
            .with_progress(format!("{operation} native list traversal at {location}")),
        ),
        strings::ResourceError::OutputLimit { allowed, observed } => Stop::Inconclusive(
            Inconclusive::resource(ResourceUsage {
                reason: ResourceReason::Memory {
                    limit_bytes: allowed,
                },
                allowed,
                observed,
            })
            .with_progress(format!("{operation} output at {location}")),
        ),
        strings::ResourceError::Allocation { requested } => {
            Stop::Inconclusive(Inconclusive::dependency_unavailable(format!(
                "host buffer allocation for {operation}: requested {requested} bytes at {location}"
            )))
        }
    }
}

/// The bytes of a Marrow `ByteArray`: a scalar array whose element size is
/// exactly one. Any other scalar-array element size is a different type and
/// refuses here rather than aliasing its payload. The live byte slice borrows
/// the checked owning handle: observing a size or element never copies the
/// buffer, and scans do not allocate a snapshot of their input.
fn byte_array_bytes<'a>(
    value: &'a Obj,
    operation: &'static str,
    argument: usize,
) -> Result<&'a [u8], VmRefusal> {
    if value_kind(value) != ValueKind::ScalarArray {
        return Err(type_mismatch(operation, argument, "ByteArray", value));
    }
    let Some((elem_size, _, _, data)) = value.try_borrow_sarray_view() else {
        return Err(VmRefusal::InvalidByteArrayObject);
    };
    if elem_size != 1 {
        return Err(VmRefusal::InvalidByteArrayObject);
    }
    Ok(data)
}

/// A `UInt8` argument: any Nat that fits one byte. The pin truncates through
/// `uint8_t` parameters; a wider value is a typed range fault here.
fn byte_argument(value: &Obj, operation: &'static str, argument: usize) -> Result<u8, VmRefusal> {
    match nat_as_usize(value, operation, argument)? {
        Some(word) if word <= u8::MAX as usize => Ok(word as u8),
        _ => Err(VmRefusal::NatOverflow { operation }),
    }
}

/// A signed byte argument: the pin stores int8 values in the same scalar
/// word as uint8, with the sign in bit 7 (`(int8_t)a` casts).
fn int8_argument(value: &Obj, operation: &'static str, argument: usize) -> Result<i8, VmRefusal> {
    Ok(byte_argument(value, operation, argument)? as i8)
}

fn uint8_result(value: u8) -> IntrinsicResult {
    IntrinsicResult::scalar(Obj::mk_nat(usize::from(value)))
}

fn int8_result(value: i8) -> IntrinsicResult {
    IntrinsicResult::scalar(Obj::mk_nat(usize::from(value as u8)))
}

fn uint16_argument(
    value: &Obj,
    operation: &'static str,
    argument: usize,
) -> Result<u16, VmRefusal> {
    match nat_as_usize(value, operation, argument)? {
        Some(word) if word <= u16::MAX as usize => Ok(word as u16),
        _ => Err(VmRefusal::NatOverflow { operation }),
    }
}

fn int16_argument(value: &Obj, operation: &'static str, argument: usize) -> Result<i16, VmRefusal> {
    Ok(uint16_argument(value, operation, argument)? as i16)
}

fn uint16_result(value: u16) -> IntrinsicResult {
    IntrinsicResult::scalar(Obj::mk_nat(usize::from(value)))
}

fn int16_result(value: i16) -> IntrinsicResult {
    IntrinsicResult::scalar(Obj::mk_nat(usize::from(value as u16)))
}

fn uint32_argument(
    value: &Obj,
    operation: &'static str,
    argument: usize,
) -> Result<u32, VmRefusal> {
    match nat_as_usize(value, operation, argument)? {
        Some(word) if word <= u32::MAX as usize => Ok(word as u32),
        _ => Err(VmRefusal::NatOverflow { operation }),
    }
}

fn int32_argument(value: &Obj, operation: &'static str, argument: usize) -> Result<i32, VmRefusal> {
    Ok(uint32_argument(value, operation, argument)? as i32)
}

fn uint32_result(value: u32) -> IntrinsicResult {
    IntrinsicResult::scalar(Obj::mk_nat(value as usize))
}

fn int32_result(value: i32) -> IntrinsicResult {
    IntrinsicResult::scalar(Obj::mk_nat(value as u32 as usize))
}

fn uint64_argument(
    value: &Obj,
    operation: &'static str,
    argument: usize,
) -> Result<u64, VmRefusal> {
    if matches!(value_kind(value), ValueKind::Ctor(_)) {
        return floats::wide_argument(value, operation, argument);
    }
    if value.is_scalar() {
        return Ok(value.unbox() as u64);
    }
    with_nat_view(value, operation, argument, |view| view.to_u64())?
        .ok_or(VmRefusal::NatOverflow { operation })
}

fn int64_argument(value: &Obj, operation: &'static str, argument: usize) -> Result<i64, VmRefusal> {
    uint64_argument(value, operation, argument).map(|value| value as i64)
}

fn uint64_result(value: u64) -> IntrinsicResult {
    floats::wide_result(value)
}

fn int64_result(value: i64) -> IntrinsicResult {
    uint64_result(value as u64)
}

fn usize_argument(
    value: &Obj,
    operation: &'static str,
    argument: usize,
) -> Result<usize, VmRefusal> {
    uint64_argument(value, operation, argument).map(|value| value as usize)
}

fn isize_argument(
    value: &Obj,
    operation: &'static str,
    argument: usize,
) -> Result<isize, VmRefusal> {
    Ok(usize_argument(value, operation, argument)? as isize)
}

fn usize_result(value: usize) -> IntrinsicResult {
    uint64_result(value as u64)
}

fn isize_result(value: isize) -> IntrinsicResult {
    int64_result(value as i64)
}

fn signed_width_result(row: &str, value: i64) -> Result<IntrinsicResult, VmRefusal> {
    match row.rsplit('.').next() {
        Some("toInt8") => Ok(int8_result(value as i8)),
        Some("toInt16") => Ok(int16_result(value as i16)),
        Some("toInt32") => Ok(int32_result(value as i32)),
        Some("toInt64") => Ok(int64_result(value)),
        Some("toISize") => Ok(isize_result(value as isize)),
        _ => Err(VmRefusal::UnsupportedIntrinsic {
            row: row.to_string(),
        }),
    }
}
/// Exact port of the pin's `validate_utf8`/`validate_utf8_one`
/// (src/runtime/utf8.cpp): full sequence validation with the overlong,
/// surrogate, and range checks the C encodes inline.
fn validate_utf8_bytes(bytes: &[u8]) -> bool {
    let mut position = 0_usize;
    while position < bytes.len() {
        let c = bytes[position];
        if c & 0x80 == 0 {
            position += 1;
            continue;
        }
        let (width, minimum) = if c & 0xe0 == 0xc0 {
            (2usize, 0x80u32)
        } else if c & 0xf0 == 0xe0 {
            (3, 0x800)
        } else if c & 0xf8 == 0xf0 {
            (4, 0x1_0000)
        } else {
            return false;
        };
        if position + width > bytes.len() {
            return false;
        }
        let mut scalar = u32::from(c & (0x7f >> width));
        for continuation in &bytes[position + 1..position + width] {
            if continuation & 0xc0 != 0x80 {
                return false;
            }
            scalar = (scalar << 6) | u32::from(continuation & 0x3f);
        }
        let upper = match width {
            2 => 0x7ff,
            3 => 0xffff,
            _ => 0x10_ffff,
        };
        if scalar < minimum || scalar > upper {
            return false;
        }
        if (0xd800..=0xdfff).contains(&scalar) {
            return false;
        }
        position += width;
    }
    true
}

fn type_mismatch(
    operation: &'static str,
    argument: usize,
    expected: &'static str,
    value: &Obj,
) -> VmRefusal {
    VmRefusal::TypeMismatch {
        operation,
        argument,
        expected,
        actual: value_kind(value),
    }
}

/// Copy a nonnegative Marrow `Nat` value to canonical decimal text.
///
/// Tagged small values and positive mpz objects share this projection. Other
/// ABI kinds, including negative mpz values used for `Int`, return `None`.
pub fn nat_decimal(value: &Obj) -> Option<String> {
    with_nat_view(value, "Nat decimal projection", 0, |value| {
        value.to_owned().to_decimal()
    })
    .ok()
}

/// Derive the runtime category without exposing an address or host shadow.
pub fn value_kind(value: &Obj) -> ValueKind {
    if value.is_scalar() {
        return ValueKind::Scalar;
    }
    let tag = value.obj_tag();
    if tag <= usize::from(abi::TAG_MAX_CTOR_TAG) {
        return ValueKind::Ctor(u8::try_from(tag).unwrap_or(abi::TAG_RESERVED));
    }
    match tag {
        tag if tag == usize::from(abi::TAG_PROMISE) => ValueKind::Promise,
        tag if tag == usize::from(abi::TAG_CLOSURE) => ValueKind::Closure,
        tag if tag == usize::from(abi::TAG_ARRAY) => ValueKind::Array,
        tag if tag == usize::from(abi::TAG_STRUCT_ARRAY) => ValueKind::StructArray,
        tag if tag == usize::from(abi::TAG_SCALAR_ARRAY) => ValueKind::ScalarArray,
        tag if tag == usize::from(abi::TAG_STRING) => ValueKind::String,
        tag if tag == usize::from(abi::TAG_MPZ) => ValueKind::Mpz,
        tag if tag == usize::from(abi::TAG_THUNK) => ValueKind::Thunk,
        tag if tag == usize::from(abi::TAG_TASK) => ValueKind::Task,
        tag if tag == usize::from(abi::TAG_REF) => ValueKind::Ref,
        tag if tag == usize::from(abi::TAG_EXTERNAL) => ValueKind::External,
        _ => ValueKind::Reserved,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn substring_heap_endpoints_preserve_the_other_utf8_boundary() {
        let bytes = "aλ🦀\0z".as_bytes();
        for (begin, end, expected) in [
            (Some(1), None, "λ🦀\0z"),
            (Some(1), Some(usize::MAX), "λ🦀\0z"),
            (Some(1), Some(7), "λ🦀"),
            (None, Some(7), ""),
            (None, None, ""),
            (Some(2), None, ""),
            (Some(1), Some(4), "λ🦀\0z"),
        ] {
            assert_eq!(extract_utf8(bytes, begin, end).as_deref(), Some(expected));
        }
    }

    /// The single-source-of-truth ABI-backed `Nat` intrinsics agree with exact
    /// `BigNat` arithmetic across every scalar/heap boundary and honor
    /// `max_nat_magnitude_bytes` ceilings and arity refusals.
    #[test]
    fn the_scalar_nat_branch_agrees_with_the_bignum_arm() -> Result<(), String> {
        // `LEAN_MAX_SMALL_NAT` is `SIZE_MAX >> 1` (`lean.h:1380`).
        let max = usize::MAX >> 1;
        let quarter = 1usize << (usize::BITS - 2);
        let operands = [
            0,
            1,
            2,
            3,
            255,
            1 << 31,
            (1 << 32) + 7,
            quarter - 1,
            quarter,
            quarter + 1,
            max / 2,
            max - 1,
            max,
        ];
        let rows = [
            (IntrinsicImplementation::NatAdd, "extern:Nat.add"),
            (IntrinsicImplementation::NatSub, "extern:Nat.sub"),
            (IntrinsicImplementation::NatMul, "extern:Nat.mul"),
            (IntrinsicImplementation::NatDiv, "extern:Nat.div"),
            (IntrinsicImplementation::NatDivExact, "extern:Nat.divExact"),
            (IntrinsicImplementation::NatMod, "extern:Nat.mod"),
            (IntrinsicImplementation::NatModCore, "extern:Nat.modCore"),
            (IntrinsicImplementation::NatBeq, "extern:Nat.beq"),
            (IntrinsicImplementation::NatBle, "extern:Nat.ble"),
            (IntrinsicImplementation::NatDecEq, "extern:Nat.decEq"),
            (IntrinsicImplementation::NatDecLe, "extern:Nat.decLe"),
            (IntrinsicImplementation::NatDecLt, "extern:Nat.decLt"),
        ];
        let obj_to_bignat = |obj: &Obj| -> BigNat {
            if obj.is_scalar() {
                BigNat::from_u64(obj.unbox() as u64)
            } else {
                let (_, _, limbs) = obj.try_mpz_view().expect("Nat mpz");
                BigNatView::from_limbs_le(limbs).to_owned()
            }
        };
        for (implementation, row) in rows {
            for &left in &operands {
                for &right in &operands {
                    let args = [Obj::mk_nat(left), Obj::mk_nat(right)];
                    let got = dispatch_intrinsic(implementation, row, &args, u64::MAX)
                        .map_err(|_| format!("{row} ({left}, {right}) refused"))?
                        .into_object();
                    let l = BigNat::from_u64(left as u64);
                    let r = BigNat::from_u64(right as u64);
                    let expected =
                        match implementation {
                            IntrinsicImplementation::NatAdd => l.add(&r),
                            IntrinsicImplementation::NatSub => l.as_view().sub(r.as_view()),
                            IntrinsicImplementation::NatMul => l.mul(&r),
                            IntrinsicImplementation::NatDiv
                            | IntrinsicImplementation::NatDivExact => l.as_view().div(r.as_view()),
                            IntrinsicImplementation::NatMod
                            | IntrinsicImplementation::NatModCore => l.as_view().rem(r.as_view()),
                            IntrinsicImplementation::NatBeq | IntrinsicImplementation::NatDecEq => {
                                BigNat::from_u64(u64::from(left == right))
                            }
                            IntrinsicImplementation::NatBle | IntrinsicImplementation::NatDecLe => {
                                BigNat::from_u64(u64::from(left <= right))
                            }
                            IntrinsicImplementation::NatDecLt => {
                                BigNat::from_u64(u64::from(left < right))
                            }
                            _ => unreachable!(),
                        };
                    assert_eq!(obj_to_bignat(&got), expected, "{row} ({left}, {right})");
                }
            }
        }
        for &value in &operands {
            let got = dispatch_intrinsic(
                IntrinsicImplementation::NatPred,
                "extern:Nat.pred",
                &[Obj::mk_nat(value)],
                u64::MAX,
            )
            .map_err(|_| format!("Nat.pred {value} refused"))?
            .into_object();
            assert_eq!(got.unbox(), value.saturating_sub(1));
        }
        // Zero magnitude budget refuses heap overflow while still accepting small sums.
        assert!(
            dispatch_intrinsic(
                IntrinsicImplementation::NatAdd,
                "extern:Nat.add",
                &[Obj::mk_nat(max), Obj::mk_nat(1)],
                0,
            )
            .is_err()
        );
        assert!(
            dispatch_intrinsic(
                IntrinsicImplementation::NatAdd,
                "extern:Nat.add",
                &[Obj::mk_nat(1)],
                u64::MAX,
            )
            .is_err()
        );
        assert!(
            dispatch_intrinsic(
                IntrinsicImplementation::NatPred,
                "extern:Nat.pred",
                &[Obj::mk_nat(1), Obj::mk_nat(1)],
                u64::MAX,
            )
            .is_err()
        );
        Ok(())
    }

    /// One register read borrowed and consumed in either order transfers the
    /// same handles; a register consumed twice is the validator's fault, named
    /// as the moved register.
    #[test]
    fn argument_transfer_is_order_independent_for_aliased_registers() -> Result<(), String> {
        use ArgumentOwnership::{Borrowed, Owned};
        let frame_with = |value: Obj| Frame {
            function: FunctionId::new(0),
            pc: 0,
            registers: vec![Some(value), Some(Obj::mk_nat(9))],
            return_to: None,
            pending_tail_return: None,
        };
        let r0 = Register::new(0);
        let r1 = Register::new(1);
        for ownership in [[Owned, Borrowed], [Borrowed, Owned]] {
            let string = Obj::mk_string("aliased");
            let mut frame = frame_with(string.clone_ref());
            let values = transfer_arguments(&mut frame, &[r0, r0], &ownership, "T", "test")
                .map_err(|_| format!("{ownership:?}: an aliased transfer was refused"))?;
            assert_eq!(values.len(), 2);
            for value in &values {
                assert_eq!(
                    string_value(value, "test", 0).ok().as_deref(),
                    Some("aliased")
                );
            }
            assert!(frame.registers[0].is_none(), "{ownership:?} consumed r0");
            assert!(frame.registers[1].is_some());
        }
        let mut frame = frame_with(Obj::mk_nat(1));
        let mixed = transfer_arguments(
            &mut frame,
            &[r1, r0, r1],
            &[Borrowed, Owned, Owned],
            "T",
            "t",
        );
        let mixed = mixed.map_err(|_| "a borrowed read before a move was refused".to_string())?;
        assert_eq!(mixed.iter().map(Obj::unbox).collect::<Vec<_>>(), [9, 1, 9]);
        let mut frame = frame_with(Obj::mk_nat(1));
        let twice = transfer_arguments(&mut frame, &[r0, r0], &[Owned, Owned], "T", "t");
        assert!(matches!(
            twice,
            Err(Stop::InternalFault(ref fault)) if fault.detail.text().contains("moved missing register 0")
        ));
        Ok(())
    }

    #[test]
    fn intrinsic_result_adapter_refuses_class_and_scalar_kind_drift() {
        let scalar_kind = finish_intrinsic_result(
            "extern:UInt8.add",
            ResultOwnership::Scalar,
            IntrinsicResult {
                ownership: ResultOwnership::Scalar,
                value: Obj::mk_string("not-a-scalar"),
            },
        );
        assert!(matches!(
            scalar_kind,
            Err(VmRefusal::IntrinsicResultKind {
                ref row,
                expected: "tagged scalar",
                actual: ValueKind::String,
            }) if row == "extern:UInt8.add"
        ));

        let class = finish_intrinsic_result(
            "extern:Array.ugetBorrowed",
            ResultOwnership::Borrowed,
            IntrinsicResult::owned(Obj::mk_nat(0)),
        );
        assert!(matches!(
            class,
            Err(VmRefusal::IntrinsicResultImplementationMismatch {
                ref row,
                expected: ResultOwnership::Borrowed,
                actual: ResultOwnership::Owned,
            }) if row == "extern:Array.ugetBorrowed"
        ));
    }

    const CEILING: u64 = 8 * 1024 * 1024;

    fn invoke(row: &'static str, args: &[Obj]) -> Result<Obj, VmRefusal> {
        let implementation = IntrinsicImplementation::for_row(row);
        assert!(
            implementation != IntrinsicImplementation::Unsupported,
            "{row} must be registered"
        );
        let generated = EXTERN_ROWS
            .iter()
            .find(|candidate| candidate.id == row)
            .expect("the row exists in the generated census");
        let expected_ownership = match ExternOwnership::parse(generated.ownership)
            .expect("the census ownership form parses")
            .result_ownership()
            .expect("the census result ownership is executable")
        {
            ContractResultOwnership::Owned => ResultOwnership::Owned,
            ContractResultOwnership::Borrowed => ResultOwnership::Borrowed,
            ContractResultOwnership::Scalar => ResultOwnership::Scalar,
            ContractResultOwnership::RawObject => ResultOwnership::RawObject,
        };
        finish_intrinsic_result(
            row,
            expected_ownership,
            invoke_intrinsic(
                implementation,
                row,
                args.iter().map(Obj::clone_ref).collect(),
                CEILING,
            )
            .map_err(|failure| match failure {
                IntrinsicFailure::Refused(refusal) => refusal,
                other => panic!(
                    "unexpected intrinsic failure class: {name}",
                    name = std::any::type_name_of_val(&other)
                ),
            })?,
        )
    }

    fn s(value: &str) -> Obj {
        Obj::mk_string(value)
    }

    fn n(value: usize) -> Obj {
        Obj::mk_nat(value)
    }

    fn owned_string(result: Result<Obj, VmRefusal>) -> String {
        let object = result.expect("the intrinsic answers");
        string_value(&object, "test projection", 0).expect("a string result")
    }

    fn owned_usize(result: Result<Obj, VmRefusal>) -> usize {
        let object = result.expect("the intrinsic answers");
        nat_as_usize(&object, "test projection", 0)
            .expect("a well-typed Nat")
            .expect("a machine-word Nat")
    }

    #[test]
    fn string_navigation_walks_utf8_scalars_like_the_pin() {
        // "héllo" — é is two bytes, so positions are 0, 1, 3, 4, 5, 6.
        let text = s("héllo");
        assert_eq!(
            owned_usize(invoke("extern:String.next", &[text.clone_ref(), n(0)])),
            1
        );
        assert_eq!(
            owned_usize(invoke("extern:String.next", &[text.clone_ref(), n(1)])),
            3
        );
        // At the end the pin advances by the default Char's one byte
        // (`object.cpp:2341`; the pin's `("héllo".next ⟨6⟩).byteIdx` is 7).
        assert_eq!(
            owned_usize(invoke("extern:String.next", &[text.clone_ref(), n(6)])),
            7
        );
        assert_eq!(
            owned_usize(invoke("extern:String.next", &[text.clone_ref(), n(99)])),
            100
        );
        assert_eq!(
            owned_usize(invoke("extern:String.prev", &[text.clone_ref(), n(3)])),
            1
        );
        assert_eq!(
            owned_usize(invoke("extern:String.prev", &[text.clone_ref(), n(0)])),
            0
        );
        // The pin returns i-1 without walking when i is past the end.
        assert_eq!(
            owned_usize(invoke("extern:String.prev", &[text, n(99)])),
            98
        );
    }

    /// Every value is the pinned v4.32.0 runtime's own answer, measured with
    /// `#eval`/`#eval!` over the same string and positions.
    #[test]
    fn positioned_string_rows_port_the_pin_runtime() {
        // "aλ😀z": a@0, λ@1..3 (CE BB), 😀@3..7 (F0 9F 98 80), z@7; size 8.
        let text = || s("aλ😀z");
        let big = || Obj::mk_mpz(&[0, 64], false);
        for row in [
            "extern:String.Pos.Raw.get",
            "extern:String.Internal.get",
            "extern:String.get",
        ] {
            let got: Vec<usize> = (0..10)
                .map(|index| owned_usize(invoke(row, &[text(), n(index)])))
                .collect();
            assert_eq!(
                got,
                [97, 955, 65, 128_512, 65, 65, 65, 122, 65, 65],
                "{row}"
            );
            assert_eq!(owned_usize(invoke(row, &[text(), big()])), 65, "{row}");
        }
        for row in [
            "extern:String.decodeChar",
            "extern:String.Pos.Raw.get'",
            "extern:String.get'",
        ] {
            let got: Vec<usize> = (0..9)
                .map(|index| owned_usize(invoke(row, &[text(), n(index)])))
                .collect();
            // The terminator itself is a defined read; it decodes to '\0'.
            assert_eq!(got, [97, 955, 65, 128_512, 65, 65, 65, 122, 0], "{row}");
        }
        for row in [
            "extern:String.getUTF8Byte",
            "extern:String.getUtf8Byte",
            "extern:String.Internal.getUTF8Byte",
        ] {
            let got: Vec<usize> = (0..9)
                .map(|index| owned_usize(invoke(row, &[text(), n(index)])))
                .collect();
            assert_eq!(got, [97, 206, 187, 240, 159, 152, 128, 122, 0], "{row}");
        }
        for row in [
            "extern:String.Pos.Raw.next'",
            "extern:String.next'",
            "extern:String.Pos.next",
        ] {
            let got: Vec<usize> = (0..9)
                .map(|index| owned_usize(invoke(row, &[text(), n(index)])))
                .collect();
            assert_eq!(got, [1, 3, 3, 7, 5, 6, 7, 8, 9], "{row}");
        }
        // Past the terminator the pin reads out of bounds: undefined there,
        // a typed range refusal here, for a word or a non-scalar position.
        for row in [
            "extern:String.decodeChar",
            "extern:String.getUTF8Byte",
            "extern:String.Pos.Raw.next'",
        ] {
            assert_eq!(
                invoke(row, &[text(), n(9)]).map(|_| ()),
                Err(VmRefusal::ArrayIndexOutOfBounds { index: 9, size: 9 }),
                "{row}"
            );
            assert!(
                matches!(
                    invoke(row, &[text(), big()]),
                    Err(VmRefusal::ArrayIndexOutOfBounds { size: 9, .. })
                ),
                "{row}"
            );
        }
        for row in [
            "extern:String.Pos.Raw.set",
            "extern:String.set",
            "extern:String.Pos.set",
        ] {
            let set = |index: Obj, character: char| {
                owned_string(invoke(row, &[text(), index, n(character as usize)]))
            };
            let got: Vec<String> = (0..10).map(|index| set(n(index), 'X')).collect();
            assert_eq!(
                got,
                [
                    "Xλ😀z", "aX😀z", "aλ😀z", "aλXz", "aλ😀z", "aλ😀z", "aλ😀z", "aλ😀X", "aλ😀z",
                    "aλ😀z"
                ],
                "{row}"
            );
            assert_eq!(set(n(3), 'é'), "aλéz", "{row}");
            assert_eq!(set(n(0), '😀'), "😀λ😀z", "{row}");
            assert_eq!(set(n(7), 'λ'), "aλ😀λ", "{row}");
            assert_eq!(set(big(), 'X'), "aλ😀z", "{row}");
            assert_eq!(
                invoke(row, &[text(), n(1), n(0xD800)]).map(|_| ()),
                Err(VmRefusal::NatOverflow {
                    operation: "String.Pos.Raw.set"
                }),
                "{row}"
            );
        }
    }

    #[test]
    fn string_data_lists_scalars_with_compiled_list_constructors() {
        // Lean v4.36.0 removed `String.data` and made `String.toList` a
        // noncomputable definition, so neither appears in `EXTERN_ROWS`;
        // retain coverage of the compat intrinsic implementation directly.
        for row in ["extern:String.toList", "extern:String.data"] {
            let implementation = IntrinsicImplementation::for_row(row);
            assert_ne!(
                implementation,
                IntrinsicImplementation::Unsupported,
                "{row}"
            );
            let mut cell = finish_intrinsic_result(
                row,
                ResultOwnership::Owned,
                invoke_intrinsic(implementation, row, vec![s("aλ😀z")], CEILING)
                    .expect("the intrinsic answers"),
            )
            .expect("owned result");
            let mut scalars = Vec::new();
            while value_kind(&cell) == ValueKind::Ctor(1) {
                scalars.push(owned_usize(Ok(cell.ctor_child(0))));
                cell = cell.ctor_child(1);
            }
            assert_eq!(scalars, [97, 955, 128_512, 122], "{row}");
            assert_eq!(value_kind(&cell), ValueKind::Ctor(0), "{row}");
            assert_eq!(cell.header().other, 0, "{row}: List.nil is fieldless");
            let empty = finish_intrinsic_result(
                row,
                ResultOwnership::Owned,
                invoke_intrinsic(implementation, row, vec![s("")], CEILING)
                    .expect("the intrinsic answers"),
            )
            .expect("owned empty result");
            assert_eq!(value_kind(&empty), ValueKind::Ctor(0), "{row}");
        }
    }

    #[test]
    fn string_push_appends_one_utf8_scalar() {
        let pushed = owned_string(invoke("extern:String.push", &[s("héllo"), n('!' as usize)]));
        assert_eq!(pushed, "héllo!");
        let snowman = owned_string(invoke("extern:String.push", &[s(""), n('☃' as usize)]));
        assert_eq!(snowman, "☃");
    }

    #[test]
    fn string_push_refuses_out_of_range_scalars_typed() {
        for scalar in [0xD800usize, 0xDFFF, 0x11_0000] {
            let result = invoke("extern:String.push", &[s("x"), n(scalar)]);
            assert!(
                matches!(
                    result,
                    Err(VmRefusal::NatOverflow {
                        operation: "String.push"
                    })
                ),
                "scalar {scalar:#x} must refuse as a range fault"
            );
        }
    }

    #[test]
    fn string_extract_ports_the_pin_quirks() {
        let text = s("héllo");
        // A finite Nat far past the end clamps to empty; the pin's
        // non-scalar whole-string branch is unreachable through well-typed
        // machine-word Nats in this VM and stays defensive totality.
        let big = Obj::mk_mpz(&[u64::from(u32::MAX) + 1], false);
        assert_eq!(
            owned_string(invoke(
                "extern:String.extract",
                &[text.clone_ref(), big, n(2)]
            )),
            ""
        );
        // Empty on begin >= end and on begin past the end.
        assert_eq!(
            owned_string(invoke(
                "extern:String.extract",
                &[text.clone_ref(), n(3), n(1)]
            )),
            ""
        );
        assert_eq!(
            owned_string(invoke(
                "extern:String.extract",
                &[text.clone_ref(), n(9), n(10)]
            )),
            ""
        );
        // End clamps to the string; mid-character end means "to the end".
        assert_eq!(
            owned_string(invoke(
                "extern:String.extract",
                &[text.clone_ref(), n(1), n(99)]
            )),
            "éllo"
        );
        assert_eq!(
            owned_string(invoke(
                "extern:String.extract",
                &[text.clone_ref(), n(1), n(2)]
            )),
            "éllo"
        );
        assert_eq!(
            owned_string(invoke("extern:String.extract", &[text, n(1), n(3)])),
            "é"
        );
    }

    #[test]
    fn string_drop_drop_right_trim_capitalize_match_the_pin() {
        let text = s("héllo");
        assert_eq!(
            owned_string(invoke(
                "extern:String.Internal.drop",
                &[text.clone_ref(), n(2)]
            )),
            "llo"
        );
        assert_eq!(
            owned_string(invoke(
                "extern:String.Internal.drop",
                &[text.clone_ref(), n(99)]
            )),
            ""
        );
        assert_eq!(
            owned_string(invoke(
                "extern:String.Internal.dropRight",
                &[text.clone_ref(), n(2)]
            )),
            "hél"
        );
        assert_eq!(
            owned_string(invoke(
                "extern:String.Internal.trim",
                &[s("  \t héllo \r\n")],
            )),
            "héllo"
        );
        assert_eq!(
            owned_string(invoke("extern:String.Internal.capitalize", &[s("hello")])),
            "Hello"
        );
        // Only 'a'..='z' capitalizes; multi-byte first scalars pass through.
        assert_eq!(
            owned_string(invoke("extern:String.Internal.capitalize", &[s("élan")])),
            "élan"
        );
        assert_eq!(
            owned_string(invoke("extern:String.Internal.capitalize", &[s("")])),
            ""
        );
    }

    #[test]
    fn string_predicates_report_bool_scalars() {
        assert_eq!(
            owned_usize(invoke("extern:String.Internal.isEmpty", &[s("")])),
            1
        );
        assert_eq!(
            owned_usize(invoke("extern:String.Internal.isEmpty", &[s("x")])),
            0
        );
        assert_eq!(
            owned_usize(invoke(
                "extern:String.Internal.isPrefixOf",
                &[s("hél"), s("héllo")]
            )),
            1
        );
        assert_eq!(
            owned_usize(invoke(
                "extern:String.Internal.isPrefixOf",
                &[s("helo"), s("héllo")]
            )),
            0
        );
        assert_eq!(
            owned_usize(invoke(
                "extern:String.Internal.contains",
                &[s("héllo"), n('ł' as usize)]
            )),
            0
        );
        assert_eq!(
            owned_usize(invoke(
                "extern:String.Internal.contains",
                &[s("héllo"), n('é' as usize)]
            )),
            1
        );
    }

    #[test]
    fn every_registered_row_resolves_and_every_string_row_has_an_owner() {
        let rows = [
            "extern:String.Internal.capitalize",
            "extern:String.Internal.contains",
            "extern:String.Internal.drop",
            "extern:String.Internal.dropRight",
            "extern:String.Internal.extract",
            "extern:String.Internal.isEmpty",
            "extern:String.Internal.isPrefixOf",
            "extern:String.Internal.next",
            "extern:String.Pos.Raw.extract",
            "extern:String.Pos.Raw.next",
            "extern:String.Pos.Raw.prev",
            "extern:String.Internal.prev",
            "extern:String.Internal.trim",
            "extern:String.extract",
            "extern:String.next",
            "extern:String.prev",
            "extern:String.push",
            "extern:String.Internal.get",
            "extern:String.Pos.Raw.get",
            "extern:String.get",
            "extern:String.decodeChar",
            "extern:String.Pos.Raw.get'",
            "extern:String.get'",
            "extern:String.getUTF8Byte",
            "extern:String.getUtf8Byte",
            "extern:String.Internal.getUTF8Byte",
            "extern:String.Pos.Raw.next'",
            "extern:String.next'",
            "extern:String.Pos.next",
            "extern:String.Pos.Raw.set",
            "extern:String.set",
            "extern:String.Pos.set",
            "extern:String.toList",
            "extern:String.data",
        ];
        for row in rows {
            assert_ne!(
                IntrinsicImplementation::for_row(row),
                IntrinsicImplementation::Unsupported,
                "{row} must resolve"
            );
        }
    }

    #[test]
    fn every_byte_array_and_nat_decidable_row_resolves() {
        let rows = [
            "extern:ByteArray.beq",
            "extern:ByteArray.copySlice",
            "extern:ByteArray.data",
            "extern:ByteArray.decEq",
            "extern:ByteArray.emptyWithCapacity",
            "extern:ByteArray.get",
            "extern:ByteArray.get!",
            "extern:ByteArray.hash",
            "extern:ByteArray.mk",
            "extern:ByteArray.push",
            "extern:ByteArray.set",
            "extern:ByteArray.set!",
            "extern:ByteArray.size",
            "extern:ByteArray.usize",
            "extern:ByteArray.uget",
            "extern:ByteArray.uset",
            "extern:ByteArray.validateUTF8",
            "extern:Nat.decEq",
            "extern:Nat.decLe",
            "extern:Nat.decLt",
        ];
        for row in rows {
            assert_ne!(
                IntrinsicImplementation::for_row(row),
                IntrinsicImplementation::Unsupported,
                "{row} must resolve"
            );
        }
    }

    fn ba(bytes: &[u8]) -> Obj {
        mk_byte_array(bytes)
    }

    fn ba_bytes(result: Result<Obj, VmRefusal>) -> Vec<u8> {
        let object = result.expect("the intrinsic answers");
        byte_array_bytes(&object, "test projection", 0)
            .expect("a byte-array result")
            .to_vec()
    }

    #[test]
    fn byte_array_observation_borrows_live_storage_and_keeps_shared_updates_independent() {
        let input: Vec<_> = (0..8192).map(|index| (index % 256) as u8).collect();
        let array = ba(&input);
        let alias = array.clone_ref();
        for owner in [&array, &alias] {
            let source = owner.try_borrow_sarray_view().unwrap().3;
            let observed = byte_array_bytes(owner, "test borrowed bytes", 0).unwrap();
            assert!(
                std::ptr::eq(source, observed),
                "observing a byte array must borrow its live buffer"
            );
            assert_eq!(observed, input.as_slice());
        }
        let observed = byte_array_bytes(&array, "test retained bytes", 0).unwrap();
        for row in [
            "extern:ByteArray.set",
            "extern:ByteArray.set!",
            "extern:ByteArray.uset",
        ] {
            let updated = invoke(row, &[alias.clone_ref(), n(1), n(255)]).unwrap();
            let bytes = byte_array_bytes(&updated, "test updated bytes", 0).unwrap();
            assert_eq!(bytes.len(), input.len());
            assert_eq!(bytes[1], 255);
            assert_eq!(&bytes[2..], &input[2..]);
            assert_eq!(observed, input.as_slice());
        }
        assert_eq!(
            byte_array_bytes(&alias, "test unchanged alias", 0).unwrap(),
            input.as_slice()
        );
    }

    #[test]
    fn byte_array_observers_validate_categories_before_exposing_bytes() {
        let wrong_width = Obj::mk_sarray(2, &[1, 2, 3, 4]);
        for row in [
            "extern:ByteArray.size",
            "extern:ByteArray.usize",
            "extern:ByteArray.data",
            "extern:ByteArray.hash",
            "extern:ByteArray.validateUTF8",
        ] {
            assert!(matches!(
                invoke(row, &[wrong_width.clone_ref()]),
                Err(VmRefusal::InvalidByteArrayObject)
            ));
            assert!(matches!(
                invoke(row, &[n(0)]),
                Err(VmRefusal::TypeMismatch {
                    expected: "ByteArray",
                    ..
                })
            ));
        }
        for row in [
            "extern:ByteArray.get",
            "extern:ByteArray.get!",
            "extern:ByteArray.uget",
        ] {
            assert!(matches!(
                invoke(row, &[wrong_width.clone_ref(), n(0)]),
                Err(VmRefusal::InvalidByteArrayObject)
            ));
        }
        for row in ["extern:ByteArray.beq", "extern:ByteArray.decEq"] {
            assert!(matches!(
                invoke(row, &[ba(&[1, 2, 3, 4]), wrong_width.clone_ref()]),
                Err(VmRefusal::InvalidByteArrayObject)
            ));
        }
    }

    #[test]
    fn byte_array_construction_and_access_follow_the_pin() {
        let source = invoke(
            "extern:ByteArray.mk",
            &[Obj::mk_array(vec![n(104), n(105), n(255)])],
        );
        assert_eq!(ba_bytes(source), [104, 105, 255]);

        let array = ba(&[104, 105, 255]);
        assert_eq!(
            owned_usize(invoke("extern:ByteArray.size", &[array.clone_ref()])),
            3
        );
        // get! answers 0 out of bounds; proof-bearing reads refuse typed.
        assert_eq!(
            owned_usize(invoke("extern:ByteArray.get", &[array.clone_ref(), n(1)])),
            105
        );
        assert_eq!(
            owned_usize(invoke("extern:ByteArray.get!", &[array.clone_ref(), n(9)])),
            0
        );
        assert!(matches!(
            invoke("extern:ByteArray.get", &[array.clone_ref(), n(9)]),
            Err(VmRefusal::ArrayIndexOutOfBounds { index: 9, size: 3 })
        ));
        assert!(matches!(
            invoke("extern:ByteArray.uget", &[array.clone_ref(), n(9)]),
            Err(VmRefusal::ArrayIndexOutOfBounds { index: 9, size: 3 })
        ));
        assert_eq!(
            owned_usize(invoke(
                "extern:ByteArray.get!",
                &[array, Obj::mk_mpz(&[u64::from(u32::MAX) + 1], false)]
            )),
            0
        );
    }

    #[test]
    fn byte_array_set_uset_push_copy_slice_port_the_pin() {
        let array = ba(&[104, 105]);
        // set in range replaces; set! out of range leaves the array unchanged.
        assert_eq!(
            ba_bytes(invoke(
                "extern:ByteArray.set",
                &[array.clone_ref(), n(1), n(98)]
            )),
            [104, 98]
        );
        assert_eq!(
            ba_bytes(invoke(
                "extern:ByteArray.set!",
                &[array.clone_ref(), n(9), n(98)]
            )),
            [104, 105]
        );
        assert!(matches!(
            invoke("extern:ByteArray.set", &[array.clone_ref(), n(9), n(98)]),
            Err(VmRefusal::ArrayIndexOutOfBounds { index: 9, size: 2 })
        ));
        assert_eq!(
            ba_bytes(invoke(
                "extern:ByteArray.uset",
                &[array.clone_ref(), n(0), n(42)]
            )),
            [42, 105]
        );
        assert_eq!(
            ba_bytes(invoke(
                "extern:ByteArray.push",
                &[array.clone_ref(), n(255)]
            )),
            [104, 105, 255]
        );

        let destination = ba(&[1, 2]);
        // dest_off past the destination clamps to its end (the pin's rule).
        assert_eq!(
            ba_bytes(invoke(
                "extern:ByteArray.copySlice",
                &[
                    ba(&[9, 9, 9]),
                    n(1),
                    destination.clone_ref(),
                    n(4),
                    n(2),
                    n(0)
                ]
            )),
            [1, 2, 9, 9]
        );
        assert_eq!(
            ba_bytes(invoke(
                "extern:ByteArray.copySlice",
                &[ba(&[7]), n(5), destination, n(0), n(1), n(0)]
            )),
            [1, 2]
        );
    }

    #[test]
    fn byte_array_predicates_hash_and_validate_like_the_pin() {
        assert_eq!(
            owned_usize(invoke("extern:ByteArray.beq", &[ba(&[1, 2]), ba(&[1, 2])])),
            1
        );
        assert_eq!(
            owned_usize(invoke("extern:ByteArray.decEq", &[ba(&[1]), ba(&[2])])),
            0
        );

        let mut saw_high_bit = false;
        for seed_byte in 0u8..=255 {
            let input = [seed_byte];
            let expected = fln_core::lean_hash::murmur_hash_64a(&input, 11);
            let hash = invoke("extern:ByteArray.hash", &[ba(&input)]).expect("UInt64 hash");
            assert_eq!(hash.try_ctor_scalar_u64(0), Some(expected));
            saw_high_bit |= expected > (usize::MAX >> 1) as u64;
        }
        assert!(saw_high_bit);

        assert_eq!(
            owned_usize(invoke(
                "extern:ByteArray.validateUTF8",
                &[ba("héllo".as_bytes())]
            )),
            1
        );
        // Overlong encoding of 'a' (c0 80) and a surrogate (ed a0 80) fail.
        assert_eq!(
            owned_usize(invoke(
                "extern:ByteArray.validateUTF8",
                &[ba(&[0xc0, 0x80])]
            )),
            0
        );
        assert_eq!(
            owned_usize(invoke(
                "extern:ByteArray.validateUTF8",
                &[ba(&[0xed, 0xa0, 0x80])]
            )),
            0
        );
        assert_eq!(
            ba_bytes(invoke("extern:ByteArray.emptyWithCapacity", &[n(64)])),
            []
        );
    }

    #[test]
    fn nat_decidable_rows_report_bool_scalars() {
        assert_eq!(owned_usize(invoke("extern:Nat.decEq", &[n(5), n(5)])), 1);
        assert_eq!(owned_usize(invoke("extern:Nat.decEq", &[n(5), n(6)])), 0);
        assert_eq!(owned_usize(invoke("extern:Nat.decLe", &[n(5), n(5)])), 1);
        assert_eq!(owned_usize(invoke("extern:Nat.decLe", &[n(6), n(5)])), 0);
        assert_eq!(owned_usize(invoke("extern:Nat.decLt", &[n(5), n(6)])), 1);
        assert_eq!(owned_usize(invoke("extern:Nat.decLt", &[n(5), n(5)])), 0);
        // Arbitrary-precision operands compare by value, not representation.
        let big = Obj::mk_mpz(&[u64::from(u32::MAX) + 1], false);
        assert_eq!(
            owned_usize(invoke("extern:Nat.decEq", &[big.clone_ref(), big])),
            1
        );
    }

    #[test]
    fn nat_div_exact_shares_div_runtime_including_zero_divisor() {
        assert_eq!(
            owned_usize(invoke("extern:Nat.divExact", &[n(100), n(4)])),
            25
        );
        // The pin's div answers 0 for a zero divisor; divExact is `x / y`
        // with only the proof erased, so the runtime contract is identical.
        assert_eq!(owned_usize(invoke("extern:Nat.divExact", &[n(7), n(0)])), 0);
    }

    #[test]
    fn nat_mod_core_matches_mod_with_zero_divisor_identity() {
        assert_eq!(owned_usize(invoke("extern:Nat.modCore", &[n(17), n(5)])), 2);
        // Init/Prelude.lean:2196 — the zero divisor yields the dividend.
        assert_eq!(
            owned_usize(invoke("extern:Nat.modCore", &[n(17), n(0)])),
            17
        );
        assert_eq!(owned_usize(invoke("extern:Nat.modCore", &[n(0), n(3)])), 0);
    }

    #[test]
    fn nat_arith_rows_resolve_and_stay_off_managerless_task_path() {
        for row in ["extern:Nat.divExact", "extern:Nat.modCore"] {
            assert_ne!(
                IntrinsicImplementation::for_row(row),
                IntrinsicImplementation::Unsupported,
                "{row} must resolve"
            );
            assert!(!IntrinsicImplementation::for_row(row).is_managerless_task());
        }
    }
    /// Decode an Int result the way the pin's consumers read it back: scalar
    /// via `(int)((unsigned)lean_unbox(a))`, mpz by sign + magnitude limbs.
    fn int_words(result: Result<Obj, VmRefusal>) -> (bool, Vec<u64>, bool) {
        let object = result.expect("the intrinsic answers");
        if object.is_scalar() {
            let signed = object.unbox() as u32 as i32;
            (signed < 0, vec![signed.unsigned_abs() as u64], true)
        } else {
            let (_, size, limbs) = object.mpz_view();
            (size < 0, limbs.to_vec(), false)
        }
    }

    fn int_i64(result: Result<Obj, VmRefusal>) -> i64 {
        let object = result.expect("the intrinsic answers");
        assert!(object.is_scalar(), "expected a scalar-plane Int");
        i64::from(object.unbox() as u32 as i32)
    }

    fn i(value: i64) -> Obj {
        Obj::mk_int(value)
    }

    #[test]
    fn int_arithmetic_matches_the_pin_scalar_plane() {
        assert_eq!(int_i64(invoke("extern:Int.add", &[i(7), i(-3)])), 4);
        assert_eq!(int_i64(invoke("extern:Int.sub", &[i(7), i(-3)])), 10);
        assert_eq!(int_i64(invoke("extern:Int.mul", &[i(-6), i(-4)])), 24);
        assert_eq!(
            int_i64(invoke("extern:Int.neg", &[i(-2147483647)])),
            2147483647
        );
        // lean_int64_to_int re-boxes past the i32 scalar plane, so boundary
        // arithmetic must land in the mpz plane rather than wrap.
        let overflow = invoke("extern:Int.add", &[i(i64::from(i32::MAX)), i(1)]);
        assert!(!overflow.as_ref().expect("answers").is_scalar());
        let (negative, limbs, _) = int_words(overflow);
        assert!(!negative);
        assert_eq!(
            BigNat::from_limbs_le(limbs),
            BigNat::from_u64(2_147_483_648)
        );
        let underflow = invoke("extern:Int.sub", &[i(i64::from(i32::MIN)), i(1)]);
        let (negative, _, _) = int_words(underflow);
        assert!(negative);
        for minimum in [
            invoke("extern:Int.sub", &[i(-2_147_483_647), i(1)]),
            invoke("extern:Int.add", &[i(i64::from(i32::MIN)), i(0)]),
            invoke("extern:Int.neg", &[Obj::mk_mpz(&[2_147_483_648], false)]),
        ] {
            let minimum = minimum.expect("minimum i32 answers");
            assert!(
                minimum.is_scalar(),
                "the pin includes -2^31 in its scalar Int range"
            );
            assert_eq!(minimum.unbox() as u32 as i32, i32::MIN);
        }
    }

    #[test]
    fn int_big_operands_take_the_exact_mpz_plane() {
        // Operands beyond u64: (2^128 + 1) - 1 == 2^128 must not lose a limb.
        let huge = Obj::mk_mpz(&[1, 0, 1], false);
        let one = Obj::mk_mpz(&[1], false);
        let (negative, limbs, _) = int_words(invoke("extern:Int.sub", &[huge.clone_ref(), one]));
        assert!(!negative);
        assert_eq!(BigNat::from_limbs_le(limbs), BigNat::from_u64(1).shl(128));
        let (negative, limbs, _) =
            int_words(invoke("extern:Int.mul", &[huge, Obj::mk_mpz(&[3], true)]));
        assert!(negative);
        assert_eq!(
            BigNat::from_limbs_le(limbs),
            BigNat::from_u64(3).mul(&BigNat::from_limbs_le(vec![1, 0, 1]))
        );
    }

    #[test]
    fn int_tdiv_tmod_follow_the_pin_truncation_contracts() {
        // Sign matrices quoted verbatim from Init/Data/Int/DivMod/Basic.lean.
        for (x, y, q, r) in [
            (12, 7, 1, 5),
            (12, -7, -1, 5),
            (-12, 7, -1, -5),
            (-12, -7, 1, -5),
        ] {
            assert_eq!(
                int_i64(invoke("extern:Int.tdiv", &[i(x), i(y)])),
                q,
                "tdiv {x} {y}"
            );
            assert_eq!(
                int_i64(invoke("extern:Int.tmod", &[i(x), i(y)])),
                r,
                "tmod {x} {y}"
            );
        }
        // A zero divisor: tdiv answers box(0); tmod returns the dividend.
        assert_eq!(int_i64(invoke("extern:Int.tdiv", &[i(7), i(0)])), 0);
        assert_eq!(int_i64(invoke("extern:Int.tmod", &[i(7), i(0)])), 7);
        assert_eq!(int_i64(invoke("extern:Int.tmod", &[i(-7), i(0)])), -7);
    }
    #[test]
    fn int_ediv_emod_follow_the_pin_euclidean_contracts() {
        for (x, y, q, r) in [(12, -7, -1, 5), (-12, 7, -2, 2), (-12, -7, 2, 2)] {
            assert_eq!(
                int_i64(invoke("extern:Int.ediv", &[i(x), i(y)])),
                q,
                "ediv {x} {y}"
            );
            assert_eq!(
                int_i64(invoke("extern:Int.emod", &[i(x), i(y)])),
                r,
                "emod {x} {y}"
            );
        }
        assert_eq!(int_i64(invoke("extern:Int.ediv", &[i(-12), i(7)])), -2);
        // A zero divisor: ediv answers box(0); emod returns the dividend.
        assert_eq!(int_i64(invoke("extern:Int.ediv", &[i(7), i(0)])), 0);
        assert_eq!(int_i64(invoke("extern:Int.emod", &[i(-7), i(0)])), -7);
    }

    #[test]
    fn int_div_exact_shares_tdiv_runtime() {
        assert_eq!(int_i64(invoke("extern:Int.divExact", &[i(21), i(3)])), 7);
        assert_eq!(int_i64(invoke("extern:Int.divExact", &[i(-21), i(3)])), -7);
        assert_eq!(int_i64(invoke("extern:Int.divExact", &[i(21), i(-3)])), -7);
        assert_eq!(int_i64(invoke("extern:Int.divExact", &[i(0), i(22)])), 0);
        assert_eq!(int_i64(invoke("extern:Int.divExact", &[i(9), i(0)])), 0);
    }

    #[test]
    fn int_neg_succ_of_nat_and_nat_abs_convert_like_the_pin() {
        // negSucc n = -(n + 1): Basic.lean:61.
        assert_eq!(int_i64(invoke("extern:Int.negSucc", &[n(0)])), -1);
        assert_eq!(int_i64(invoke("extern:Int.negSucc", &[n(5)])), -6);
        let minimum = invoke("extern:Int.negSucc", &[n(2_147_483_647)]).unwrap();
        assert!(
            minimum.is_scalar(),
            "negSucc reaches the scalar Int lower endpoint"
        );
        assert_eq!(minimum.unbox() as u32 as i32, i32::MIN);
        assert_eq!(int_i64(invoke("extern:Int.ofNat", &[n(5)])), 5);
        assert_eq!(int_i64(invoke("extern:Int.natAbs", &[i(-9)])), 9);
        assert_eq!(owned_usize(invoke("extern:Int.natAbs", &[i(5)])), 5);
        // natAbs of a big negative keeps the exact magnitude in the Nat
        // plane: |-(2^64)| = 2^64, one limb past the scalar Nat ceiling.
        let big_negative = Obj::mk_mpz(&[0, 1], true);
        let absolute = invoke("extern:Int.natAbs", &[big_negative]).expect("answers");
        let (_, size, limbs) = absolute.mpz_view();
        assert_eq!(size, 2);
        assert_eq!(limbs, &[0u64, 1u64]);
        // ofNat over a big Nat re-boxes without changing the magnitude.
        let big_nat = Obj::mk_mpz(&[0, 1], false);
        let widened = invoke("extern:Int.ofNat", &[big_nat]).expect("answers");
        let (negative, limbs, _) = int_words(Ok(widened));
        assert!(!negative);
        assert_eq!(limbs, vec![0u64, 1u64]);
    }

    #[test]
    fn int_decidables_span_both_planes() {
        assert_eq!(owned_usize(invoke("extern:Int.decEq", &[i(-3), i(-3)])), 1);
        assert_eq!(owned_usize(invoke("extern:Int.decEq", &[i(-3), i(3)])), 0);
        assert_eq!(owned_usize(invoke("extern:Int.decLt", &[i(-4), i(-3)])), 1);
        assert_eq!(owned_usize(invoke("extern:Int.decLt", &[i(-3), i(-4)])), 0);
        assert_eq!(owned_usize(invoke("extern:Int.decLe", &[i(-4), i(3)])), 1);
        // Scalar vs mpz representation of the same value compares by value.
        let big_five = Obj::mk_mpz(&[5], false);
        assert_eq!(
            owned_usize(invoke("extern:Int.decEq", &[big_five, i(5)])),
            1
        );
        assert_eq!(owned_usize(invoke("extern:Int.decNonneg", &[i(0)])), 1);
        assert_eq!(owned_usize(invoke("extern:Int.decNonneg", &[i(-1)])), 0);
    }

    #[test]
    fn int_zero_results_stay_positive_and_canonical() {
        let product = invoke("extern:Int.mul", &[i(-5), i(0)]);
        assert_eq!(int_i64(product), 0);
        let difference = invoke("extern:Int.sub", &[i(-2), i(-2)]);
        assert_eq!(int_i64(difference), 0);
        // neg of zero keeps the canonical positive scalar.
        assert_eq!(int_i64(invoke("extern:Int.neg", &[i(0)])), 0);
    }

    #[test]
    fn int_rows_resolve_and_stay_off_managerless_task_path() {
        for row in [
            "extern:Int.add",
            "extern:Int.sub",
            "extern:Int.mul",
            "extern:Int.neg",
            "extern:Int.negSucc",
            "extern:Int.ofNat",
            "extern:Int.natAbs",
            "extern:Int.decEq",
            "extern:Int.decLe",
            "extern:Int.decLt",
            "extern:Int.decNonneg",
            "extern:Int.ediv",
            "extern:Int.emod",
            "extern:Int.tdiv",
            "extern:Int.tmod",
            "extern:Int.divExact",
        ] {
            assert_ne!(
                IntrinsicImplementation::for_row(row),
                IntrinsicImplementation::Unsupported,
                "{row} must resolve"
            );
            assert!(!IntrinsicImplementation::for_row(row).is_managerless_task());
        }
    }

    fn b(value: u8) -> Obj {
        Obj::mk_nat(usize::from(value))
    }

    /// Decode a byte-plane result: the storage word is the unsigned pattern.
    fn byte_word(result: Result<Obj, VmRefusal>) -> u8 {
        let object = result.expect("the intrinsic answers");
        assert!(object.is_scalar(), "expected a scalar-plane result");
        object.unbox() as u8
    }

    fn signed_byte(result: Result<Obj, VmRefusal>) -> i8 {
        i8::from_ne_bytes([byte_word(result)])
    }

    #[test]
    fn uint8_arithmetic_wraps_in_the_storage_plane() {
        assert_eq!(byte_word(invoke("extern:UInt8.add", &[b(255), b(1)])), 0);
        assert_eq!(byte_word(invoke("extern:UInt8.sub", &[b(0), b(1)])), 255);
        assert_eq!(byte_word(invoke("extern:UInt8.mul", &[b(16), b(16)])), 0);
        assert_eq!(byte_word(invoke("extern:UInt8.neg", &[b(0)])), 0);
        assert_eq!(byte_word(invoke("extern:UInt8.neg", &[b(1)])), 255);
        assert_eq!(byte_word(invoke("extern:UInt8.complement", &[b(0)])), 255);
    }

    #[test]
    fn uint8_div_mod_follow_the_pin_zero_contracts() {
        assert_eq!(byte_word(invoke("extern:UInt8.div", &[b(7), b(2)])), 3);
        assert_eq!(byte_word(invoke("extern:UInt8.mod", &[b(7), b(2)])), 1);
        // lean_uint8_div: divisor zero answers 0; mod returns the dividend.
        assert_eq!(byte_word(invoke("extern:UInt8.div", &[b(5), b(0)])), 0);
        assert_eq!(byte_word(invoke("extern:UInt8.mod", &[b(5), b(0)])), 5);
    }

    #[test]
    fn uint8_shifts_reduce_amounts_modulo_eight() {
        // 1 << 8 wraps to 1 through the pin's `a << (b % 8)`.
        assert_eq!(
            byte_word(invoke("extern:UInt8.shiftLeft", &[b(1), b(8)])),
            1
        );
        assert_eq!(
            byte_word(invoke("extern:UInt8.shiftLeft", &[b(1), b(4)])),
            16
        );
        assert_eq!(
            byte_word(invoke("extern:UInt8.shiftRight", &[b(255), b(4)])),
            15
        );
        assert_eq!(byte_word(invoke("extern:UInt8.log2", &[b(255)])), 7);
        assert_eq!(byte_word(invoke("extern:UInt8.log2", &[b(1)])), 0);
        assert_eq!(byte_word(invoke("extern:UInt8.log2", &[b(0)])), 0);
        assert_eq!(
            byte_word(invoke("extern:UInt8.land", &[b(0b1100), b(0b1010)])),
            0b1000
        );
        assert_eq!(
            byte_word(invoke("extern:UInt8.xor", &[b(0xFF), b(0x0F)])),
            0xF0
        );
    }

    #[test]
    fn uint8_of_nat_truncates_big_operands_to_the_low_byte() {
        assert_eq!(byte_word(invoke("extern:UInt8.ofNat", &[n(300)])), 44);
        assert_eq!(byte_word(invoke("extern:UInt8.ofNatLT", &[n(7)])), 7);
        // ofBitVec shares of_nat_mk: truncate the wrapped Nat field.
        assert_eq!(byte_word(invoke("extern:UInt8.ofBitVec", &[n(256 + 9)])), 9);
        // A big mpz truncates to its magnitude's low limb low byte.
        let big = Obj::mk_mpz(&[0x88], false);
        assert_eq!(byte_word(invoke("extern:UInt8.ofNat", &[big])), 0x88);
        assert_eq!(owned_usize(invoke("extern:UInt8.toNat", &[b(200)])), 200);
        // toBitVec shares lean_uint8_to_nat.
        assert_eq!(owned_usize(invoke("extern:UInt8.toBitVec", &[b(200)])), 200);
    }

    #[test]
    fn uint8_widening_and_decidables_match_the_pin() {
        for row in [
            "extern:UInt8.toUInt16",
            "extern:UInt8.toUInt32",
            "extern:UInt8.toUInt64",
            "extern:UInt8.toUSize",
        ] {
            assert_eq!(u64_val(invoke(row, &[b(250)])), 250, "{row}");
        }
        assert_eq!(owned_usize(invoke("extern:UInt8.decEq", &[b(5), b(5)])), 1);
        assert_eq!(owned_usize(invoke("extern:UInt8.decLt", &[b(6), b(5)])), 0);
        assert_eq!(owned_usize(invoke("extern:UInt8.decLe", &[b(5), b(6)])), 1);
    }

    #[test]
    fn int8_signed_arithmetic_wraps_like_the_unsigned_c() {
        // The C computes add/sub/mul/neg on the unsigned storage byte; the
        // byte-plane constructor `b` is how an Int8 value reaches the VM.
        assert_eq!(
            signed_byte(invoke("extern:Int8.add", &[b(255), b(255)])),
            -2
        );
        assert_eq!(signed_byte(invoke("extern:Int8.sub", &[b(128), b(1)])), 127);
        assert_eq!(signed_byte(invoke("extern:Int8.mul", &[b(240), b(16)])), 0);
        assert_eq!(
            signed_byte(invoke("extern:Int8.mul", &[b(255), b(128)])),
            -128
        );
        assert_eq!(signed_byte(invoke("extern:Int8.neg", &[b(128)])), -128);
        assert_eq!(signed_byte(invoke("extern:Int8.abs", &[b(251)])), 5);
        // abs(INT8_MIN) wraps back to INT8_MIN via the unsigned negate.
        assert_eq!(signed_byte(invoke("extern:Int8.abs", &[b(128)])), -128);
        assert_eq!(signed_byte(invoke("extern:Int8.complement", &[b(0)])), -1);
    }

    #[test]
    fn int8_division_widens_to_avoid_the_int_min_trap() {
        assert_eq!(signed_byte(invoke("extern:Int8.div", &[b(249), b(2)])), -3);
        assert_eq!(signed_byte(invoke("extern:Int8.mod", &[b(249), b(2)])), -1);
        // The pin widens to int16 exactly so this does not trap: 128 wraps.
        assert_eq!(
            signed_byte(invoke("extern:Int8.div", &[b(128), b(255)])),
            -128
        );
        assert_eq!(signed_byte(invoke("extern:Int8.mod", &[b(128), b(255)])), 0);
        // Zero divisors mirror the uint plane: div answers 0, mod identity.
        assert_eq!(signed_byte(invoke("extern:Int8.div", &[b(251), b(0)])), 0);
        assert_eq!(signed_byte(invoke("extern:Int8.mod", &[b(251), b(0)])), -5);
    }

    #[test]
    fn int8_shifts_use_smod_amounts_and_arithmetic_right() {
        // smod 8 keeps negative amounts in [0, 8): ((255 as i8 = -1) % 8 + 8) % 8 == 7.
        assert_eq!(
            signed_byte(invoke("extern:Int8.shiftLeft", &[b(255), b(255)])),
            -128
        );
        assert_eq!(
            signed_byte(invoke("extern:Int8.shiftRight", &[b(240), b(1)])),
            -8
        );
        // shiftLeft stays logical on the storage byte: sign bits spill.
        assert_eq!(
            signed_byte(invoke("extern:Int8.shiftLeft", &[b(64), b(1)])),
            -128
        );
    }

    #[test]
    fn int8_of_nat_of_int_truncate_low_bits_with_sign() {
        assert_eq!(signed_byte(invoke("extern:Int8.ofNat", &[n(129)])), -127);
        // (int8_t)(-257): the low two's-complement byte is 0xFF, i.e. -1.
        assert_eq!(signed_byte(invoke("extern:Int8.ofInt", &[i(-257)])), -1);
        assert_eq!(signed_byte(invoke("extern:Int8.ofInt", &[i(127)])), 127);
        // Big operands fold the sign into the magnitude's low byte: -(257)
        // has low byte 0x01 negated, i.e. 0xFF = -1.
        let big_negative = Obj::mk_mpz(&[257], true);
        assert_eq!(
            signed_byte(invoke("extern:Int8.ofInt", &[big_negative])),
            -1
        );
    }

    #[test]
    fn int8_widening_sign_extends_into_the_int_plane() {
        assert_eq!(int_i64(invoke("extern:Int8.toInt", &[b(254)])), -2);
        assert_eq!(i16_val(invoke("extern:Int8.toInt16", &[b(254)])), -2);
        assert_eq!(i32_val(invoke("extern:Int8.toInt32", &[b(254)])), -2);
        assert_eq!(i64_val(invoke("extern:Int8.toInt64", &[b(254)])), -2);
        assert_eq!(isize_val(invoke("extern:Int8.toISize", &[b(254)])), -2);
    }

    #[test]
    fn int8_decidables_compare_signed_values() {
        assert_eq!(owned_usize(invoke("extern:Int8.decLt", &[b(255), b(1)])), 1);
        // Unsigned comparison would read 255 < 1 again here: -1 < -128 is
        // false on the signed plane.
        assert_eq!(
            owned_usize(invoke("extern:Int8.decLt", &[b(255), b(128)])),
            0
        );
        assert_eq!(
            owned_usize(invoke("extern:Int8.decLe", &[b(128), b(127)])),
            1
        );
        assert_eq!(
            owned_usize(invoke("extern:Int8.decEq", &[b(128), b(128)])),
            1
        );
    }

    #[test]
    fn every_eight_bit_row_resolves_and_stays_off_managerless_task_path() {
        for row in [
            "extern:UInt8.add",
            "extern:UInt8.sub",
            "extern:UInt8.mul",
            "extern:UInt8.div",
            "extern:UInt8.mod",
            "extern:UInt8.land",
            "extern:UInt8.lor",
            "extern:UInt8.xor",
            "extern:UInt8.shiftLeft",
            "extern:UInt8.shiftRight",
            "extern:UInt8.complement",
            "extern:UInt8.neg",
            "extern:UInt8.log2",
            "extern:UInt8.decEq",
            "extern:UInt8.decLe",
            "extern:UInt8.decLt",
            "extern:UInt8.ofNat",
            "extern:UInt8.ofNatLT",
            "extern:UInt8.ofBitVec",
            "extern:UInt8.toNat",
            "extern:UInt8.toBitVec",
            "extern:UInt8.toUInt16",
            "extern:UInt8.toUInt32",
            "extern:UInt8.toUInt64",
            "extern:UInt8.toUSize",
            "extern:Int8.add",
            "extern:Int8.sub",
            "extern:Int8.mul",
            "extern:Int8.div",
            "extern:Int8.mod",
            "extern:Int8.land",
            "extern:Int8.lor",
            "extern:Int8.xor",
            "extern:Int8.shiftLeft",
            "extern:Int8.shiftRight",
            "extern:Int8.complement",
            "extern:Int8.neg",
            "extern:Int8.abs",
            "extern:Int8.decEq",
            "extern:Int8.decLe",
            "extern:Int8.decLt",
            "extern:Int8.ofNat",
            "extern:Int8.ofInt",
            "extern:Int8.toInt",
            "extern:Int8.toInt16",
            "extern:Int8.toInt32",
            "extern:Int8.toInt64",
            "extern:Int8.toISize",
        ] {
            assert_ne!(
                IntrinsicImplementation::for_row(row),
                IntrinsicImplementation::Unsupported,
                "{row} must resolve"
            );
            assert!(!IntrinsicImplementation::for_row(row).is_managerless_task());
        }
    }

    fn u16_val(result: Result<Obj, VmRefusal>) -> u16 {
        owned_usize(result) as u16
    }
    fn i16_val(result: Result<Obj, VmRefusal>) -> i16 {
        u16_val(result) as i16
    }
    fn u32_val(result: Result<Obj, VmRefusal>) -> u32 {
        owned_usize(result) as u32
    }
    fn i32_val(result: Result<Obj, VmRefusal>) -> i32 {
        u32_val(result) as i32
    }
    fn u64_val(result: Result<Obj, VmRefusal>) -> u64 {
        let obj = result.expect("intrinsic result");
        if obj.is_scalar() {
            obj.unbox() as u64
        } else if matches!(value_kind(&obj), ValueKind::Ctor(0)) {
            obj.try_ctor_scalar_u64(0).expect("boxed 64-bit scalar")
        } else {
            with_nat_view(&obj, "test", 0, |view| view.to_u64())
                .unwrap()
                .unwrap()
        }
    }
    fn i64_val(result: Result<Obj, VmRefusal>) -> i64 {
        u64_val(result) as i64
    }
    fn usize_val(result: Result<Obj, VmRefusal>) -> usize {
        u64_val(result) as usize
    }
    fn isize_val(result: Result<Obj, VmRefusal>) -> isize {
        usize_val(result) as isize
    }
    fn str_val(result: Result<Obj, VmRefusal>) -> String {
        let obj = result.expect("intrinsic result");
        string_value(&obj, "test", 0).unwrap()
    }

    #[test]
    fn uint16_arithmetic_and_conversions() {
        assert_eq!(u16_val(invoke("extern:UInt16.add", &[n(65535), n(1)])), 0);
        assert_eq!(u16_val(invoke("extern:UInt16.sub", &[n(0), n(1)])), 65535);
        assert_eq!(
            u16_val(invoke("extern:UInt16.mul", &[n(300), n(300)])),
            (300u32 * 300u32) as u16
        );
        assert_eq!(u16_val(invoke("extern:UInt16.div", &[n(100), n(7)])), 14);
        assert_eq!(u16_val(invoke("extern:UInt16.mod", &[n(100), n(7)])), 2);
        assert_eq!(u16_val(invoke("extern:UInt16.div", &[n(100), n(0)])), 0);
        assert_eq!(u16_val(invoke("extern:UInt16.mod", &[n(100), n(0)])), 100);
        assert_eq!(
            u16_val(invoke("extern:UInt16.shiftLeft", &[n(1), n(16)])),
            1
        );
        assert_eq!(
            u16_val(invoke("extern:UInt16.shiftLeft", &[n(1), n(4)])),
            16
        );
        assert_eq!(
            u16_val(invoke("extern:UInt16.shiftRight", &[n(65535), n(4)])),
            4095
        );
        assert_eq!(u16_val(invoke("extern:UInt16.complement", &[n(0)])), 65535);
        assert_eq!(u16_val(invoke("extern:UInt16.neg", &[n(1)])), 65535);
        assert_eq!(u16_val(invoke("extern:UInt16.log2", &[n(65535)])), 15);
        assert_eq!(u16_val(invoke("extern:UInt16.log2", &[n(0)])), 0);
        assert_eq!(
            owned_usize(invoke("extern:UInt16.decEq", &[n(42), n(42)])),
            1
        );
        assert_eq!(
            owned_usize(invoke("extern:UInt16.decLt", &[n(42), n(43)])),
            1
        );
        assert_eq!(
            owned_usize(invoke("extern:UInt16.decLe", &[n(43), n(42)])),
            0
        );
        assert_eq!(
            u16_val(invoke("extern:UInt16.ofNat", &[n(70000)])),
            (70000 % 65536) as u16
        );
        assert_eq!(owned_usize(invoke("extern:UInt16.toNat", &[n(500)])), 500);
        assert_eq!(
            byte_word(invoke("extern:UInt16.toUInt8", &[n(0x1234)])),
            0x34
        );
        assert_eq!(
            u32_val(invoke("extern:UInt16.toUInt32", &[n(0x1234)])),
            0x1234
        );
        assert_eq!(
            u64_val(invoke("extern:UInt16.toUInt64", &[n(0x1234)])),
            0x1234
        );
        assert_eq!(
            usize_val(invoke("extern:UInt16.toUSize", &[n(0x1234)])),
            0x1234
        );
    }

    #[test]
    fn int16_arithmetic_widening_and_conversions() {
        assert_eq!(
            i16_val(invoke("extern:Int16.add", &[n(32767), n(1)])),
            -32768
        );
        assert_eq!(i16_val(invoke("extern:Int16.sub", &[n(0), n(1)])), -1);
        assert_eq!(
            i16_val(invoke("extern:Int16.div", &[n(32768), n(65535)])),
            -32768
        ); // INT16_MIN / -1
        assert_eq!(
            i16_val(invoke("extern:Int16.mod", &[n(32768), n(65535)])),
            0
        );
        assert_eq!(i16_val(invoke("extern:Int16.div", &[n(100), n(0)])), 0);
        assert_eq!(i16_val(invoke("extern:Int16.mod", &[n(100), n(0)])), 100);
        assert_eq!(
            i16_val(invoke("extern:Int16.shiftLeft", &[n(65535), n(65535)])),
            -32768
        );
        assert_eq!(
            i16_val(invoke("extern:Int16.shiftRight", &[n(65535), n(1)])),
            -1
        );
        assert_eq!(i16_val(invoke("extern:Int16.abs", &[n(65535)])), 1);
        assert_eq!(i16_val(invoke("extern:Int16.abs", &[n(32768)])), -32768); // INT16_MIN abs wraps
        assert_eq!(i16_val(invoke("extern:Int16.neg", &[n(32768)])), -32768);
        assert_eq!(i16_val(invoke("extern:Int16.complement", &[n(0)])), -1);
        assert_eq!(
            owned_usize(invoke("extern:Int16.decLt", &[n(65535), n(1)])),
            1
        ); // -1 < 1
        assert_eq!(
            owned_usize(invoke("extern:Int16.decLe", &[n(1), n(65535)])),
            0
        ); // 1 <= -1
        assert_eq!(i16_val(invoke("extern:Int16.ofInt", &[i(-300)])), -300);
        assert_eq!(int_i64(invoke("extern:Int16.toInt", &[n(65535)])), -1);
    }

    #[test]
    fn uint32_arithmetic_and_conversions() {
        assert_eq!(
            u32_val(invoke("extern:UInt32.add", &[n(0xFFFF_FFFF), n(1)])),
            0
        );
        assert_eq!(
            u32_val(invoke("extern:UInt32.sub", &[n(0), n(1)])),
            0xFFFF_FFFF
        );
        assert_eq!(
            u32_val(invoke("extern:UInt32.mul", &[n(0x10000), n(0x10000)])),
            0
        );
        assert_eq!(u32_val(invoke("extern:UInt32.div", &[n(100), n(3)])), 33);
        assert_eq!(u32_val(invoke("extern:UInt32.mod", &[n(100), n(3)])), 1);
        assert_eq!(u32_val(invoke("extern:UInt32.div", &[n(100), n(0)])), 0);
        assert_eq!(u32_val(invoke("extern:UInt32.mod", &[n(100), n(0)])), 100);
        assert_eq!(
            u32_val(invoke("extern:UInt32.shiftLeft", &[n(1), n(32)])),
            1
        );
        assert_eq!(
            u32_val(invoke("extern:UInt32.shiftLeft", &[n(1), n(8)])),
            256
        );
        assert_eq!(
            u32_val(invoke("extern:UInt32.shiftRight", &[n(0xFFFF_FFFF), n(8)])),
            0x00FF_FFFF
        );
        assert_eq!(
            u32_val(invoke("extern:UInt32.complement", &[n(0)])),
            0xFFFF_FFFF
        );
        assert_eq!(u32_val(invoke("extern:UInt32.neg", &[n(1)])), 0xFFFF_FFFF);
        assert_eq!(u32_val(invoke("extern:UInt32.log2", &[n(0xFFFF_FFFF)])), 31);
        assert_eq!(u32_val(invoke("extern:UInt32.log2", &[n(0)])), 0);
        assert_eq!(
            owned_usize(invoke("extern:UInt32.decEq", &[n(12345), n(12345)])),
            1
        );
        assert_eq!(
            owned_usize(invoke("extern:UInt32.decLt", &[n(12345), n(12346)])),
            1
        );
        assert_eq!(
            owned_usize(invoke("extern:UInt32.decLe", &[n(12346), n(12345)])),
            0
        );
        assert_eq!(
            u32_val(invoke("extern:UInt32.ofNat", &[n(0x1_0000_0005)])),
            5
        );
        for (input, expected) in [(0, 0), (0x10FFFF, 0x10FFFF), (0x1_0000_0041, 65)] {
            assert_eq!(
                u32_val(invoke("extern:Char.ofNatAux", &[n(input)])),
                expected,
                "the shared UInt32 ABI truncates before rebuilding a logical Char",
            );
        }
        assert_eq!(owned_usize(invoke("extern:UInt32.toNat", &[n(777)])), 777);
        assert_eq!(
            byte_word(invoke("extern:UInt32.toUInt8", &[n(0x1234_5678)])),
            0x78
        );
        assert_eq!(
            u16_val(invoke("extern:UInt32.toUInt16", &[n(0x1234_5678)])),
            0x5678
        );
        assert_eq!(
            u64_val(invoke("extern:UInt32.toUInt64", &[n(0x1234_5678)])),
            0x1234_5678
        );
        assert_eq!(
            usize_val(invoke("extern:UInt32.toUSize", &[n(0x1234_5678)])),
            0x1234_5678
        );
    }

    #[test]
    fn int32_arithmetic_widening_and_conversions() {
        assert_eq!(
            i32_val(invoke("extern:Int32.add", &[n(0x7FFF_FFFF), n(1)])),
            i32::MIN
        );
        assert_eq!(i32_val(invoke("extern:Int32.sub", &[n(0), n(1)])), -1);
        assert_eq!(
            i32_val(invoke(
                "extern:Int32.div",
                &[n(0x8000_0000), n(0xFFFF_FFFF)]
            )),
            i32::MIN
        ); // INT32_MIN / -1
        assert_eq!(
            i32_val(invoke(
                "extern:Int32.mod",
                &[n(0x8000_0000), n(0xFFFF_FFFF)]
            )),
            0
        );
        assert_eq!(i32_val(invoke("extern:Int32.div", &[n(100), n(0)])), 0);
        assert_eq!(i32_val(invoke("extern:Int32.mod", &[n(100), n(0)])), 100);
        assert_eq!(
            i32_val(invoke(
                "extern:Int32.shiftLeft",
                &[n(0xFFFF_FFFF), n(0xFFFF_FFFF)]
            )),
            i32::MIN
        );
        assert_eq!(
            i32_val(invoke("extern:Int32.shiftRight", &[n(0xFFFF_FFFF), n(1)])),
            -1
        );
        assert_eq!(i32_val(invoke("extern:Int32.abs", &[n(0xFFFF_FFFF)])), 1);
        assert_eq!(
            i32_val(invoke("extern:Int32.abs", &[n(0x8000_0000)])),
            i32::MIN
        );
        assert_eq!(
            i32_val(invoke("extern:Int32.neg", &[n(0x8000_0000)])),
            i32::MIN
        );
        assert_eq!(i32_val(invoke("extern:Int32.complement", &[n(0)])), -1);
        assert_eq!(
            owned_usize(invoke("extern:Int32.decLt", &[n(0xFFFF_FFFF), n(1)])),
            1
        ); // -1 < 1
        assert_eq!(i32_val(invoke("extern:Int32.ofInt", &[i(-50000)])), -50000);
        assert_eq!(int_i64(invoke("extern:Int32.toInt", &[n(0xFFFF_FFFF)])), -1);
    }

    #[test]
    fn uint64_mix_hash_matches_pinned_vectors_and_native_ownership() {
        // Exact Lean v4.32.0 executable observations, including zero, input
        // order, the high bit, and a nested product hash. Inputs use the real
        // boxed UInt64 carrier, so scalar result validation runs as well.
        let word = |value: u64| Obj::mk_ctor(0, Vec::new(), &value.to_ne_bytes());
        for (left, right, expected) in [
            (0, 0, 3_866_779_316_627_607_737),
            (7, 11, 14_200_442_188_093_677_519),
            (11, 7, 16_711_882_385_117_503_612),
            (u64::MAX, 1_u64 << 63, 3_117_938_936_229_954_994),
        ] {
            assert_eq!(
                u64_val(invoke("extern:mixHash", &[word(left), word(right)])),
                expected,
                "mixHash({left}, {right})",
            );
        }
        let first = invoke("extern:mixHash", &[word(0), word(7)]).unwrap();
        assert_eq!(
            u64_val(invoke("extern:mixHash", &[first, word(11)])),
            6_296_794_202_839_683_667,
        );
        assert!(matches!(
            invoke("extern:mixHash", &[word(0)]),
            Err(VmRefusal::IntrinsicArity {
                expected: 2,
                actual: 1,
                ..
            }),
        ));
    }

    #[test]
    fn uint64_arithmetic_and_conversions() {
        let zero = n(0);
        let one = n(1);
        assert_eq!(u64_val(invoke("extern:UInt64.add", &[n(100), n(200)])), 300);
        assert_eq!(u64_val(invoke("extern:UInt64.sub", &[n(200), n(50)])), 150);
        assert_eq!(
            u64_val(invoke("extern:UInt64.mul", &[n(1000), n(2000)])),
            2_000_000
        );
        assert_eq!(u64_val(invoke("extern:UInt64.div", &[n(100), n(7)])), 14);
        assert_eq!(u64_val(invoke("extern:UInt64.mod", &[n(100), n(7)])), 2);
        assert_eq!(
            u64_val(invoke("extern:UInt64.div", &[n(100), zero.clone_ref()])),
            0
        );
        assert_eq!(
            u64_val(invoke("extern:UInt64.mod", &[n(100), zero.clone_ref()])),
            100
        );
        assert_eq!(
            u64_val(invoke("extern:UInt64.shiftLeft", &[one.clone_ref(), n(16)])),
            0x10000
        );
        assert_eq!(
            u64_val(invoke("extern:UInt64.shiftRight", &[n(0x10000), n(8)])),
            0x100
        );
        assert_eq!(u64_val(invoke("extern:UInt64.log2", &[n(0x10000)])), 16);
        assert_eq!(
            u64_val(invoke("extern:UInt64.log2", &[zero.clone_ref()])),
            0
        );
        assert_ne!(u64_val(invoke("extern:mixHash", &[n(12345), n(67890)])), 0);
        assert_eq!(
            owned_usize(invoke("extern:UInt64.decEq", &[n(999), n(999)])),
            1
        );
        assert_eq!(
            owned_usize(invoke("extern:UInt64.decLt", &[n(999), n(1000)])),
            1
        );
        assert_eq!(
            owned_usize(invoke("extern:UInt64.decLe", &[n(1000), n(999)])),
            0
        );
        assert_eq!(
            byte_word(invoke("extern:UInt64.toUInt8", &[n(0x1234_5678)])),
            0x78
        );
        assert_eq!(
            u16_val(invoke("extern:UInt64.toUInt16", &[n(0x1234_5678)])),
            0x5678
        );
        assert_eq!(
            u32_val(invoke("extern:UInt64.toUInt32", &[n(0x1234_5678)])),
            0x1234_5678
        );
        assert_eq!(
            u64_val(invoke("extern:UInt64.toNat", &[n(0x1234_5678)])),
            0x1234_5678
        );
    }

    #[test]
    fn int64_arithmetic_widening_and_conversions() {
        assert_eq!(i64_val(invoke("extern:Int64.add", &[n(100), n(200)])), 300);
        assert_eq!(i64_val(invoke("extern:Int64.mul", &[n(50), n(40)])), 2000);
        assert_eq!(i64_val(invoke("extern:Int64.div", &[n(100), n(7)])), 14);
        assert_eq!(i64_val(invoke("extern:Int64.mod", &[n(100), n(7)])), 2);
        assert_eq!(i64_val(invoke("extern:Int64.div", &[n(100), n(0)])), 0);
        assert_eq!(i64_val(invoke("extern:Int64.mod", &[n(100), n(0)])), 100);
        assert_eq!(
            i64_val(invoke("extern:Int64.shiftLeft", &[n(1), n(8)])),
            256
        );
        assert_eq!(
            i64_val(invoke("extern:Int64.shiftRight", &[n(256), n(4)])),
            16
        );
        assert_eq!(i64_val(invoke("extern:Int64.abs", &[n(50)])), 50);
        assert_eq!(
            owned_usize(invoke("extern:Int64.decLt", &[n(10), n(20)])),
            1
        );
        assert_eq!(
            i64_val(invoke("extern:Int64.ofInt", &[i(-999999)])),
            -999999
        );
        assert_eq!(int_i64(invoke("extern:Int64.toInt", &[n(42)])), 42);
    }

    #[test]
    fn wide_signed_of_nat_preserves_the_full_scalar_payload() {
        // Nat uses all 63 payload bits on the pinned 64-bit runtime. Int
        // immediates instead represent i32, so the same payload has a
        // different mathematical value once bit 31 is set.
        let values = [
            0,
            (1_u64 << 31) - 1,
            1_u64 << 31,
            (1_u64 << 32) - 1,
            1_u64 << 32,
            (1_u64 << 32) + 7,
            1_u64 << 62,
            (usize::MAX >> 1) as u64,
        ];
        for row in ["extern:Int64.ofNat", "extern:ISize.ofNat"] {
            for value in values {
                let input = Obj::mk_nat(value as usize);
                assert!(input.is_scalar());
                for _ in 0..2 {
                    assert_eq!(
                        u64_val(invoke(row, std::slice::from_ref(&input))),
                        value,
                        "{row}: Nat {value}"
                    );
                    assert_eq!(input.unbox() as u64, value);
                }
            }
        }
    }

    #[test]
    fn wide_signed_conversions_distinguish_nat_and_int_representations() {
        for (of_nat, of_int) in [
            ("extern:Int64.ofNat", "extern:Int64.ofInt"),
            ("extern:ISize.ofNat", "extern:ISize.ofInt"),
        ] {
            // Higher limbs are discarded modulo 2^64; the low limb may
            // itself have the sign bit set or be zero.
            for low in [0, 7, 1_u64 << 63, u64::MAX] {
                let positive = Obj::mk_mpz(&[low, 3], false);
                for row in [of_nat, of_int] {
                    assert_eq!(
                        u64_val(invoke(row, std::slice::from_ref(&positive))),
                        low,
                        "{row}: positive mpz"
                    );
                }
                assert_eq!(positive.try_mpz_view().unwrap().2, &[low, 3]);

                let negative = Obj::mk_mpz(&[low, 3], true);
                assert_eq!(
                    u64_val(invoke(of_int, std::slice::from_ref(&negative))),
                    low.wrapping_neg(),
                    "{of_int}: negative mpz"
                );
                assert!(matches!(
                    invoke(of_nat, std::slice::from_ref(&negative)),
                    Err(VmRefusal::TypeMismatch {
                        expected: "Nat",
                        ..
                    })
                ));
            }
            for value in [
                -1,
                i64::from(i32::MIN),
                i64::from(i32::MIN) - 1,
                i64::from(i32::MAX) + 1,
                i64::MIN,
                i64::MAX,
            ] {
                assert_eq!(
                    i64_val(invoke(of_int, &[Obj::mk_int(value)])),
                    value,
                    "{of_int}: Int {value}"
                );
            }
        }
    }

    #[test]
    fn usize_and_isize_arithmetic_and_conversions() {
        assert_eq!(usize_val(invoke("extern:USize.add", &[n(10), n(20)])), 30);
        assert_eq!(usize_val(invoke("extern:USize.sub", &[n(50), n(20)])), 30);
        assert_eq!(usize_val(invoke("extern:USize.div", &[n(100), n(0)])), 0);
        assert_eq!(usize_val(invoke("extern:USize.mod", &[n(100), n(0)])), 100);
        assert_eq!(str_val(invoke("extern:USize.repr", &[n(42)])), "42");
        assert_eq!(isize_val(invoke("extern:ISize.add", &[n(10), n(20)])), 30);
        assert_eq!(isize_val(invoke("extern:ISize.sub", &[n(50), n(20)])), 30);
        assert_eq!(isize_val(invoke("extern:ISize.div", &[n(100), n(0)])), 0);
        assert_eq!(isize_val(invoke("extern:ISize.mod", &[n(100), n(0)])), 100);
        assert_eq!(isize_val(invoke("extern:ISize.ofInt", &[i(-42)])), -42);
        assert_eq!(int_i64(invoke("extern:ISize.toInt", &[n(42)])), 42);
    }

    #[test]
    fn all_fixed_width_integer_families_resolve_and_stay_off_managerless_task_path() {
        let all_rows = [
            "extern:UInt16.add",
            "extern:UInt16.sub",
            "extern:UInt16.mul",
            "extern:UInt16.div",
            "extern:UInt16.mod",
            "extern:UInt16.land",
            "extern:UInt16.lor",
            "extern:UInt16.xor",
            "extern:UInt16.shiftLeft",
            "extern:UInt16.shiftRight",
            "extern:UInt16.complement",
            "extern:UInt16.neg",
            "extern:UInt16.log2",
            "extern:UInt16.decEq",
            "extern:UInt16.decLe",
            "extern:UInt16.decLt",
            "extern:UInt16.ofNat",
            "extern:UInt16.ofNatLT",
            "extern:UInt16.ofBitVec",
            "extern:UInt16.toNat",
            "extern:UInt16.toBitVec",
            "extern:UInt16.toUInt8",
            "extern:UInt16.toUInt32",
            "extern:UInt16.toUInt64",
            "extern:UInt16.toUSize",
            "extern:UInt32.add",
            "extern:UInt32.sub",
            "extern:UInt32.mul",
            "extern:UInt32.div",
            "extern:UInt32.mod",
            "extern:UInt32.land",
            "extern:UInt32.lor",
            "extern:UInt32.xor",
            "extern:UInt32.shiftLeft",
            "extern:UInt32.shiftRight",
            "extern:UInt32.complement",
            "extern:UInt32.neg",
            "extern:UInt32.log2",
            "extern:UInt32.decEq",
            "extern:UInt32.decLe",
            "extern:UInt32.decLt",
            "extern:UInt32.ofNat",
            "extern:UInt32.ofNatLT",
            "extern:UInt32.ofBitVec",
            "extern:Char.ofNatAux",
            "extern:UInt32.toNat",
            "extern:UInt32.toBitVec",
            "extern:UInt32.toUInt8",
            "extern:UInt32.toUInt16",
            "extern:UInt32.toUInt64",
            "extern:UInt32.toUSize",
            "extern:UInt64.add",
            "extern:UInt64.sub",
            "extern:UInt64.mul",
            "extern:UInt64.div",
            "extern:UInt64.mod",
            "extern:UInt64.land",
            "extern:UInt64.lor",
            "extern:UInt64.xor",
            "extern:UInt64.shiftLeft",
            "extern:UInt64.shiftRight",
            "extern:UInt64.complement",
            "extern:UInt64.neg",
            "extern:UInt64.log2",
            "extern:UInt64.decEq",
            "extern:UInt64.decLe",
            "extern:UInt64.decLt",
            "extern:UInt64.ofNat",
            "extern:UInt64.ofNatLT",
            "extern:UInt64.ofBitVec",
            "extern:UInt64.toNat",
            "extern:UInt64.toBitVec",
            "extern:UInt64.toUInt8",
            "extern:UInt64.toUInt16",
            "extern:UInt64.toUInt32",
            "extern:UInt64.toUSize",
            "extern:mixHash",
            "extern:USize.add",
            "extern:USize.sub",
            "extern:USize.mul",
            "extern:USize.div",
            "extern:USize.mod",
            "extern:USize.land",
            "extern:USize.lor",
            "extern:USize.xor",
            "extern:USize.shiftLeft",
            "extern:USize.shiftRight",
            "extern:USize.complement",
            "extern:USize.neg",
            "extern:USize.log2",
            "extern:USize.decEq",
            "extern:USize.decLe",
            "extern:USize.decLt",
            "extern:USize.ofNat",
            "extern:USize.ofNatLT",
            "extern:USize.ofNat32",
            "extern:USize.ofBitVec",
            "extern:USize.toNat",
            "extern:USize.toBitVec",
            "extern:USize.toUInt8",
            "extern:USize.toUInt16",
            "extern:USize.toUInt32",
            "extern:USize.toUInt64",
            "extern:USize.repr",
            "extern:Int16.add",
            "extern:Int16.sub",
            "extern:Int16.mul",
            "extern:Int16.div",
            "extern:Int16.mod",
            "extern:Int16.land",
            "extern:Int16.lor",
            "extern:Int16.xor",
            "extern:Int16.shiftLeft",
            "extern:Int16.shiftRight",
            "extern:Int16.complement",
            "extern:Int16.neg",
            "extern:Int16.abs",
            "extern:Int16.decEq",
            "extern:Int16.decLe",
            "extern:Int16.decLt",
            "extern:Int16.ofNat",
            "extern:Int16.ofInt",
            "extern:Int16.toInt",
            "extern:Int16.toInt8",
            "extern:Int16.toInt32",
            "extern:Int16.toInt64",
            "extern:Int16.toISize",
            "extern:Int32.add",
            "extern:Int32.sub",
            "extern:Int32.mul",
            "extern:Int32.div",
            "extern:Int32.mod",
            "extern:Int32.land",
            "extern:Int32.lor",
            "extern:Int32.xor",
            "extern:Int32.shiftLeft",
            "extern:Int32.shiftRight",
            "extern:Int32.complement",
            "extern:Int32.neg",
            "extern:Int32.abs",
            "extern:Int32.decEq",
            "extern:Int32.decLe",
            "extern:Int32.decLt",
            "extern:Int32.ofNat",
            "extern:Int32.ofInt",
            "extern:Int32.toInt",
            "extern:Int32.toInt8",
            "extern:Int32.toInt16",
            "extern:Int32.toInt64",
            "extern:Int32.toISize",
            "extern:Int64.add",
            "extern:Int64.sub",
            "extern:Int64.mul",
            "extern:Int64.div",
            "extern:Int64.mod",
            "extern:Int64.land",
            "extern:Int64.lor",
            "extern:Int64.xor",
            "extern:Int64.shiftLeft",
            "extern:Int64.shiftRight",
            "extern:Int64.complement",
            "extern:Int64.neg",
            "extern:Int64.abs",
            "extern:Int64.decEq",
            "extern:Int64.decLe",
            "extern:Int64.decLt",
            "extern:Int64.ofNat",
            "extern:Int64.ofInt",
            "extern:Int64.toInt",
            "extern:Int64.toInt8",
            "extern:Int64.toInt16",
            "extern:Int64.toInt32",
            "extern:Int64.toISize",
            "extern:ISize.add",
            "extern:ISize.sub",
            "extern:ISize.mul",
            "extern:ISize.div",
            "extern:ISize.mod",
            "extern:ISize.land",
            "extern:ISize.lor",
            "extern:ISize.xor",
            "extern:ISize.shiftLeft",
            "extern:ISize.shiftRight",
            "extern:ISize.complement",
            "extern:ISize.neg",
            "extern:ISize.abs",
            "extern:ISize.decEq",
            "extern:ISize.decLe",
            "extern:ISize.decLt",
            "extern:ISize.ofNat",
            "extern:ISize.ofInt",
            "extern:ISize.toInt",
            "extern:ISize.toInt8",
            "extern:ISize.toInt16",
            "extern:ISize.toInt32",
            "extern:ISize.toInt64",
        ];
        for row in all_rows {
            assert_ne!(
                IntrinsicImplementation::for_row(row),
                IntrinsicImplementation::Unsupported,
                "{row} must resolve"
            );
            assert!(!IntrinsicImplementation::for_row(row).is_managerless_task());
        }
    }

    fn io_initializing_probe_program() -> ValidatedProgram {
        use fln_comp::flbc::{Function, Program};

        fln_comp::flbc::validate(Program::new(
            FunctionId::new(0),
            vec![Function {
                id: FunctionId::new(0),
                arity: 0,
                parameter_ownership: vec![],
                result_ownership: CallableResultOwnership::Scalar,
                register_count: 1,
                code: vec![
                    Instruction::Intrinsic {
                        dst: Register::new(0),
                        row: "extern:IO.initializing".to_owned(),
                        args: vec![],
                        argument_ownership: vec![],
                        result_ownership: ResultOwnership::Owned,
                    },
                    Instruction::Return {
                        src: Register::new(0),
                    },
                ],
            }],
        ))
        .expect("valid IO.initializing probe program")
    }

    #[test]
    fn module_initializers_observe_io_initializing_true_in_dag_order_and_false_outside() {
        let probe = io_initializing_probe_program();

        // Ordinary post-init execution observes IO.initializing == 0 (false).
        match execute(&probe, ExecutionLimits::default(), None) {
            Outcome::Complete(VmExit::Returned(done)) => {
                assert!(done.value.is_scalar());
                assert_eq!(done.value.unbox(), 0);
            }
            other => panic!("expected scalar 0 outside initializers, got {other:?}"),
        }

        // Acyclic diamond module DAG executes in deterministic topological order with
        // IO.initializing == 1 (true) for every initializer.
        let specs = [
            ModuleInitializerSpec {
                module: "App.Main",
                deps: &["Std.B", "Std.A"],
                program: &probe,
                builtin: false,
            },
            ModuleInitializerSpec {
                module: "Std.B",
                deps: &["Init.Core"],
                program: &probe,
                builtin: false,
            },
            ModuleInitializerSpec {
                module: "Std.A",
                deps: &["Init.Core"],
                program: &probe,
                builtin: false,
            },
            ModuleInitializerSpec {
                module: "Init.Core",
                deps: &[],
                program: &probe,
                builtin: true,
            },
        ];
        let receipts = execute_module_initializers(
            &specs,
            ExecutionLimits::default(),
            CommandExecutionContext::UNLIMITED,
            None,
        )
        .expect("acyclic initializer DAG executes cleanly");

        let names: Vec<&str> = receipts.iter().map(|r| r.module.as_str()).collect();
        assert_eq!(names, vec!["Init.Core", "Std.A", "Std.B", "App.Main"]);
        assert!(receipts[0].builtin);
        assert!(!receipts[3].builtin);
        for rec in &receipts {
            assert!(rec.completed.value.is_scalar());
            assert_eq!(
                rec.completed.value.unbox(),
                1,
                "IO.initializing must be 1 during module initializer {}",
                rec.module
            );
        }

        // After execute_module_initializers completes, IO.initializing is restored to 0!
        match execute(&probe, ExecutionLimits::default(), None) {
            Outcome::Complete(VmExit::Returned(done)) => {
                assert_eq!(done.value.unbox(), 0);
            }
            other => panic!("expected scalar 0 after initializers, got {other:?}"),
        }
    }

    #[test]
    fn cyclic_module_initializer_dag_refuses_before_executing_any_initializer() {
        let probe = io_initializing_probe_program();
        let specs = [
            ModuleInitializerSpec {
                module: "Mod.A",
                deps: &["Mod.C"],
                program: &probe,
                builtin: false,
            },
            ModuleInitializerSpec {
                module: "Mod.B",
                deps: &["Mod.A"],
                program: &probe,
                builtin: false,
            },
            ModuleInitializerSpec {
                module: "Mod.C",
                deps: &["Mod.B"],
                program: &probe,
                builtin: false,
            },
        ];
        match execute_module_initializers(
            &specs,
            ExecutionLimits::default(),
            CommandExecutionContext::UNLIMITED,
            None,
        ) {
            Err(InitializerExecutionError::CyclicDag { cycle }) => {
                assert_eq!(cycle, vec!["Mod.A", "Mod.B", "Mod.C"]);
            }
            other => panic!("expected CyclicDag refusal, got {other:?}"),
        }
    }

    #[test]
    fn v436_float_runtime_platform_and_bytearray_externs_resolve_and_execute() {
        let new_rows = [
            "extern:Float.minimum",
            "extern:Float.minimumNumber",
            "extern:Float.maximum",
            "extern:Float.maximumNumber",
            "extern:Float.fma",
            "extern:Float32.minimum",
            "extern:Float32.minimumNumber",
            "extern:Float32.maximum",
            "extern:Float32.maximumNumber",
            "extern:Float32.fma",
            "extern:ByteArray.compare",
            "extern:ByteArray.decidableLT",
            "extern:System.Platform.getTarget",
            "extern:System.Platform.Internal.getHardwareConcurrency",
            "extern:Runtime.hold",
            "extern:Runtime.forget",
            "extern:Runtime.markMultiThreaded",
            "extern:Runtime.markPersistent",
            "extern:Lean.closureMaxArgsFn",
            "extern:Lean.maxSmallNatFn",
            "extern:Lean.Internal.isStage0",
            "extern:Lean.Internal.hasLLVMBackend",
            "extern:_private.Init.Meta.Defs.0.Lean.version.getMajor",
            "extern:_private.Init.Meta.Defs.0.Lean.version.getMinor",
            "extern:_private.Init.Meta.Defs.0.Lean.version.getPatch",
            "extern:Lean.version.getIsRelease",
            "extern:Lean.version.getSpecialDesc",
            "extern:IO.Process.getPID",
            "extern:IO.getTID",
        ];
        let program = io_initializing_probe_program();
        for row in new_rows {
            let implementation = IntrinsicImplementation::for_row(row);
            assert_ne!(
                implementation,
                IntrinsicImplementation::Unsupported,
                "{row} must resolve natively"
            );
            // Ordinary externs must never request a callback frame.
            assert!(!implementation.is_managerless_task(), "{row}");
            assert!(matches!(
                closure_intrinsic_application(&program, implementation, row, vec![]),
                Err(VmRefusal::UnsupportedIntrinsic { row: refused }) if refused == row
            ));
        }

        // Execute ByteArray.compare & ByteArray.decidableLT directly via dispatch_intrinsic.
        let a = mk_byte_array(b"abc");
        let b = mk_byte_array(b"abd");
        let cmp = dispatch_intrinsic(
            IntrinsicImplementation::ByteArrayCompare,
            "extern:ByteArray.compare",
            &[a.clone_ref(), b.clone_ref()],
            u64::MAX,
        )
        .expect("ByteArray.compare")
        .into_object();
        assert_eq!(cmp.unbox(), 0, "abc < abd must return Ordering.lt (0)");
        let lt = dispatch_intrinsic(
            IntrinsicImplementation::ByteArrayDecLt,
            "extern:ByteArray.decidableLT",
            &[a, b],
            u64::MAX,
        )
        .expect("ByteArray.decidableLT")
        .into_object();
        assert_eq!(lt.unbox(), 1, "abc < abd must return Bool.true (1)");

        // Execute Lean.version.getMajor / Minor / Patch -> 4.36.0
        let maj = dispatch_intrinsic(
            IntrinsicImplementation::LeanVersionGetMajor,
            "extern:_private.Init.Meta.Defs.0.Lean.version.getMajor",
            &[Obj::mk_nat(0)],
            u64::MAX,
        )
        .unwrap()
        .into_object();
        let min = dispatch_intrinsic(
            IntrinsicImplementation::LeanVersionGetMinor,
            "extern:_private.Init.Meta.Defs.0.Lean.version.getMinor",
            &[Obj::mk_nat(0)],
            u64::MAX,
        )
        .unwrap()
        .into_object();
        assert_eq!((maj.unbox(), min.unbox()), (4, 36));
    }

    #[test]
    fn v436_runtime_native_batch_resolves_and_executes() {
        let rows = [
            "extern:Float.ofModel",
            "extern:Float32.ofModel",
            "extern:Nat.gcd._unary",
            "extern:Nat.powMod._unary",
            "extern:Array.markLinear",
            "extern:Array.propagateMark",
            "extern:ByteArray.markLinear",
            "extern:ByteArray.propagateMark",
            "extern:FloatArray.markLinear",
            "extern:FloatArray.propagateMark",
            "extern:String.markLinear",
            "extern:String.propagateMark",
            "extern:ByteSlice.beq",
            "extern:String.Internal.ugetUTF8Byte",
            "extern:Lean.BinderInfo.toUInt64",
            "extern:Lean.getMaxCtorNumObjs",
            "extern:Lean.getMaxCtorScalarsSize",
            "extern:Lean.getMaxCtorTag",
            "extern:Lean.getUSizeSize",
            "extern:Lean.getGithash",
            "extern:Lean.libUVVersionFn",
            "extern:Lean.openSSLVersionFn",
            "extern:Lean.getNumBuiltinAttributes",
            "extern:Lean.displayCumulativeProfilingTimes",
            "extern:Lean.hasCompileError",
            "extern:getObjTagNat",
            "extern:ptrAddrUnsafe",
            "extern:dbgTraceIfShared",
            "extern:ShareCommon.Object.eq",
            "extern:ShareCommon.Object.hash",
            "extern:ShareCommon.shareCommon'",
            "extern:ShareCommon.State.shareCommon",
            "extern:Std.Net.IPv4Addr.ofString",
            "extern:Std.Net.IPv4Addr.toString",
            "extern:Std.Net.IPv6Addr.ofString",
            "extern:Std.Net.IPv6Addr.toString",
            "extern:Std.Time.Timestamp.now",
            "extern:IO.appPath",
            "extern:IO.getRandomBytes",
            "extern:IO.Prim.setAccessRights",
            "extern:IO.FS.createTempDir",
            "extern:IO.FS.createTempFile",
            "extern:Std.Time.Database.Windows.getLocalTimeZoneIdentifierAt",
            "extern:Std.Time.Database.Windows.getNextTransition",
            "extern:IO.Process.getCurrentDir",
            "extern:IO.Process.setCurrentDir",
            "extern:IO.Process.spawn",
            "extern:IO.Process.Child.pid",
            "extern:IO.Process.Child.wait",
            "extern:IO.Process.Child.tryWait",
            "extern:IO.Process.Child.kill",
            "extern:IO.Process.Child.takeStdin",
            "extern:sorryAx",
            "extern:IO.Promise.new",
            "extern:IO.Promise.resolve",
            "extern:IO.Promise.result?",
            "extern:_private.Init.System.Promise.0.IO.Option.getOrBlock!",
            "extern:Std.BaseMutex.new",
            "extern:Std.BaseMutex.lock",
            "extern:Std.BaseMutex.tryLock",
            "extern:Std.BaseMutex.unlock",
            "extern:Std.BaseRecursiveMutex.new",
            "extern:Std.BaseRecursiveMutex.lock",
            "extern:Std.BaseRecursiveMutex.tryLock",
            "extern:Std.BaseRecursiveMutex.unlock",
            "extern:Std.BaseSharedMutex.new",
            "extern:Std.BaseSharedMutex.read",
            "extern:Std.BaseSharedMutex.tryRead",
            "extern:Std.BaseSharedMutex.unlockRead",
            "extern:Std.BaseSharedMutex.write",
            "extern:Std.BaseSharedMutex.tryWrite",
            "extern:Std.BaseSharedMutex.unlockWrite",
            "extern:Std.Condvar.new",
            "extern:Std.Condvar.wait",
            "extern:Std.Condvar.notifyOne",
            "extern:Std.Condvar.notifyAll",
        ];
        for row in rows {
            assert_ne!(
                IntrinsicImplementation::for_row(row),
                IntrinsicImplementation::Unsupported,
                "{row} must resolve natively"
            );
        }

        let call = |row: &str, args: &[Obj]| -> Obj {
            dispatch_intrinsic(IntrinsicImplementation::for_row(row), row, args, u64::MAX)
                .unwrap_or_else(|err| panic!("{row} failed: {err:?}"))
                .into_object()
        };

        // 1. ByteSlice.beq compares slices accurately.
        let ba = mk_byte_array(b"xxhello_yy");
        let s1 = Obj::mk_ctor(0, vec![ba.clone_ref(), Obj::mk_nat(2), Obj::mk_nat(7)], &[]);
        let ba2 = mk_byte_array(b"hello");
        let s2 = Obj::mk_ctor(0, vec![ba2, Obj::mk_nat(0), Obj::mk_nat(5)], &[]);
        assert_eq!(call("extern:ByteSlice.beq", &[s1, s2]).unbox(), 1);

        // 1. Object introspection (isScalarObj / isExclusiveUnsafe) + ShareCommon.
        assert_eq!(call("extern:isScalarObj", &[Obj::mk_nat(42)]).unbox(), 1);
        assert_eq!(
            call("extern:isScalarObj", &[Obj::mk_string("heap")]).unbox(),
            0
        );
        let uniq = Obj::mk_string("unique");
        assert_eq!(
            call("extern:isExclusiveUnsafe", &[uniq.clone_ref()]).unbox(),
            0,
            "cloned is shared"
        );
        drop(uniq);
        assert_eq!(
            call("extern:isExclusiveUnsafe", &[Obj::mk_nat(7)]).unbox(),
            0,
            "scalar not exclusive"
        );
        assert_eq!(
            call("extern:isExclusiveUnsafe", &[Obj::mk_string("solo")]).unbox(),
            1,
            "sole handle is exclusive"
        );

        // 2. Std.Net IPv4 & IPv6 round-trip.
        let ip4_opt = call(
            "extern:Std.Net.IPv4Addr.ofString",
            &[Obj::mk_string("192.168.1.42")],
        );
        assert_eq!(ip4_opt.header().tag, 1, "Option.some");
        let ip4_str = call("extern:Std.Net.IPv4Addr.toString", &[ip4_opt.ctor_child(0)]);
        assert_eq!(string_value(&ip4_str, "test", 0).unwrap(), "192.168.1.42");

        let ip6_opt = call(
            "extern:Std.Net.IPv6Addr.ofString",
            &[Obj::mk_string("2001:db8::1")],
        );
        assert_eq!(ip6_opt.header().tag, 1, "Option.some");
        let ip6_str = call("extern:Std.Net.IPv6Addr.toString", &[ip6_opt.ctor_child(0)]);
        assert_eq!(string_value(&ip6_str, "test", 0).unwrap(), "2001:db8::1");

        // 3. IO.Promise first-write-wins + Option.getOrBlock!.
        let p = call("extern:IO.Promise.new", &[]);
        let _ = call(
            "extern:IO.Promise.resolve",
            &[Obj::mk_nat(77), p.clone_ref()],
        );
        let _ = call(
            "extern:IO.Promise.resolve",
            &[Obj::mk_nat(99), p.clone_ref()],
        );
        let task = call("extern:IO.Promise.result?", &[p]);
        let opt = task.finished_task_value().expect("finished task");
        let val = call(
            "extern:_private.Init.System.Promise.0.IO.Option.getOrBlock!",
            &[opt],
        );
        assert_eq!(val.unbox(), 77, "first-write-wins");

        // 4. BaseMutex, RecursiveMutex, SharedMutex tryLock/unlock cycle.
        let bm = call("extern:Std.BaseMutex.new", &[]);
        assert_eq!(
            call("extern:Std.BaseMutex.tryLock", &[bm.clone_ref()]).unbox(),
            1
        );
        assert_eq!(
            call("extern:Std.BaseMutex.tryLock", &[bm.clone_ref()]).unbox(),
            0
        );
        let _ = call("extern:Std.BaseMutex.unlock", &[bm.clone_ref()]);
        assert_eq!(
            call("extern:Std.BaseMutex.tryLock", &[bm.clone_ref()]).unbox(),
            1
        );
        let _ = call("extern:Std.BaseMutex.unlock", &[bm]);

        let rm = call("extern:Std.BaseRecursiveMutex.new", &[]);
        assert_eq!(
            call("extern:Std.BaseRecursiveMutex.tryLock", &[rm.clone_ref()]).unbox(),
            1
        );
        assert_eq!(
            call("extern:Std.BaseRecursiveMutex.tryLock", &[rm.clone_ref()]).unbox(),
            1
        );
        let _ = call("extern:Std.BaseRecursiveMutex.unlock", &[rm.clone_ref()]);
        let _ = call("extern:Std.BaseRecursiveMutex.unlock", &[rm]);

        let sm = call("extern:Std.BaseSharedMutex.new", &[]);
        assert_eq!(
            call("extern:Std.BaseSharedMutex.tryRead", &[sm.clone_ref()]).unbox(),
            1
        );
        assert_eq!(
            call("extern:Std.BaseSharedMutex.tryWrite", &[sm.clone_ref()]).unbox(),
            0
        );
        let _ = call("extern:Std.BaseSharedMutex.unlockRead", &[sm.clone_ref()]);
        assert_eq!(
            call("extern:Std.BaseSharedMutex.tryWrite", &[sm.clone_ref()]).unbox(),
            1
        );
        let _ = call("extern:Std.BaseSharedMutex.unlockWrite", &[sm]);

        // 5. Std.Time.Timestamp.now + IO.getRandomBytes.
        let ts_io = call("extern:Std.Time.Timestamp.now", &[]);
        assert_eq!(ts_io.header().tag, 0, "IO.Result.ok");
        let rnd_io = call(
            "extern:IO.getRandomBytes",
            &[Obj::mk_ctor(0, Vec::new(), &16usize.to_ne_bytes())],
        );
        assert_eq!(rnd_io.header().tag, 0, "IO.Result.ok");
        assert_eq!(
            byte_array_bytes(&rnd_io.ctor_child(0), "test", 0)
                .unwrap()
                .len(),
            16
        );

        // 6. Live IO.Process.getCurrentDir + IO.Process.spawn/pid/wait against /bin/sh.
        let cwd_io = call("extern:IO.Process.getCurrentDir", &[]);
        assert_eq!(cwd_io.header().tag, 0, "IO.Process.getCurrentDir ok");
        let stdio_null = Obj::mk_ctor(0, Vec::new(), &[2u8, 2u8, 2u8]);
        let spawn_args = Obj::mk_ctor(
            0,
            vec![
                stdio_null,
                Obj::mk_string("/bin/sh"),
                Obj::mk_array(vec![Obj::mk_string("-c"), Obj::mk_string("exit 7")]),
                Obj::mk_nat(0),
                Obj::mk_array(Vec::new()),
            ],
            &[1u8, 0u8],
        );
        let child_io = call("extern:IO.Process.spawn", &[spawn_args]);
        assert_eq!(child_io.header().tag, 0, "IO.Process.spawn ok");
        let child = child_io.ctor_child(0);
        let pid = call("extern:IO.Process.Child.pid", &[child.clone_ref()]);
        assert!(pid.unbox() > 0, "spawned child pid must be > 0");
        let exit_io = call("extern:IO.Process.Child.wait", &[child]);
        assert_eq!(exit_io.header().tag, 0, "IO.Process.Child.wait ok");
        assert_eq!(
            exit_io.ctor_child(0).unbox(),
            7,
            "exit code must match /bin/sh exit 7"
        );
    }

    #[test]
    fn golem_hot_loop_fast_paths_preserve_exact_semantics_and_cache_stats() {
        use fln_comp::flbc::{self, Function, Pc, Program};

        let r = Register::new;
        let f = FunctionId::new;

        // Build sumTo(n, acc) = if n == 0 then acc else sumTo(n - 1, acc + n)
        // using Nat.sub, Nat.add, JumpIfZero, and self-TailCall.
        let sum_program = flbc::validate(Program::new(
            f(0),
            vec![
                Function {
                    id: f(0),
                    arity: 0,
                    parameter_ownership: Vec::new(),
                    result_ownership: CallableResultOwnership::OwnedOrScalar,
                    register_count: 3,
                    code: vec![
                        Instruction::Nat {
                            dst: r(0),
                            value: 10_000,
                        },
                        Instruction::Nat {
                            dst: r(1),
                            value: 0,
                        },
                        Instruction::TailCall {
                            function: f(1),
                            args: vec![r(0), r(1)],
                            argument_ownership: vec![
                                ArgumentOwnership::Owned,
                                ArgumentOwnership::Owned,
                            ],
                            result_ownership: CallableResultOwnership::OwnedOrScalar,
                        },
                    ],
                },
                Function {
                    id: f(1),
                    arity: 2,
                    parameter_ownership: vec![ArgumentOwnership::Owned, ArgumentOwnership::Owned],
                    result_ownership: CallableResultOwnership::OwnedOrScalar,
                    register_count: 5,
                    code: vec![
                        Instruction::JumpIfZero {
                            cond: r(0),
                            zero: Pc::new(1),
                            nonzero: Pc::new(2),
                        },
                        Instruction::Return { src: r(1) },
                        Instruction::Intrinsic {
                            dst: r(2),
                            row: "extern:Nat.add".to_string(),
                            args: vec![r(1), r(0)],
                            argument_ownership: vec![
                                ArgumentOwnership::Borrowed,
                                ArgumentOwnership::Borrowed,
                            ],
                            result_ownership: ResultOwnership::Owned,
                        },
                        Instruction::Nat {
                            dst: r(3),
                            value: 1,
                        },
                        Instruction::Intrinsic {
                            dst: r(4),
                            row: "extern:Nat.sub".to_string(),
                            args: vec![r(0), r(3)],
                            argument_ownership: vec![
                                ArgumentOwnership::Borrowed,
                                ArgumentOwnership::Borrowed,
                            ],
                            result_ownership: ResultOwnership::Owned,
                        },
                        Instruction::TailCall {
                            function: f(1),
                            args: vec![r(4), r(2)],
                            argument_ownership: vec![
                                ArgumentOwnership::Owned,
                                ArgumentOwnership::Owned,
                            ],
                            result_ownership: CallableResultOwnership::OwnedOrScalar,
                        },
                    ],
                },
            ],
        ))
        .expect("valid sumTo FLBC program");

        let limits = ExecutionLimits {
            max_steps: 200_000,
            ..ExecutionLimits::default()
        };
        let uncached = execute(&sum_program, limits, None)
            .into_complete()
            .expect("uncached completes");
        let VmExit::Returned(uncached_done) = uncached else {
            panic!("expected Returned from uncached sumTo");
        };
        assert_eq!(uncached_done.value.unbox(), 50_005_000);

        // 1. Power-of-two inline cache (4096 slots): 2 misses (Nat.add, Nat.sub), 19,998 hits.
        let ctx = ExecutionCacheContext::new(
            ContentRoot::new([0u8; 32]),
            BuildProfileId::new(0),
            Mode::Sound,
        );
        let mut caches = InlineCaches::try_new(4096).unwrap();
        let cached = execute_cached(&sum_program, limits, None, ctx, &mut caches)
            .into_complete()
            .expect("cached completes");
        let VmExit::Returned(cached_done) = cached else {
            panic!("expected Returned from cached sumTo");
        };
        assert_eq!(cached_done.value.unbox(), 50_005_000);
        assert_eq!(cached_done.usage.steps, uncached_done.usage.steps);
        assert_eq!(caches.stats().lookups, 20_000);
        assert_eq!(caches.stats().misses, 2);
        assert_eq!(caches.stats().hits, 19_998);

        // 2. 1-slot thrashing cache: Nat.add and Nat.sub evict each other on EVERY step,
        // proving prehashed site caching preserves exact InlineCacheStats even on collisions.
        let mut tiny_caches = InlineCaches::try_new(1).unwrap();
        let thrash = execute_cached(&sum_program, limits, None, ctx, &mut tiny_caches)
            .into_complete()
            .expect("1-slot thrash completes");
        let VmExit::Returned(thrash_done) = thrash else {
            panic!("expected Returned from 1-slot thrash");
        };
        assert_eq!(thrash_done.value.unbox(), 50_005_000);
        assert_eq!(tiny_caches.stats().lookups, 20_000);
        assert_eq!(tiny_caches.stats().misses, 20_000);
        assert_eq!(tiny_caches.stats().hits, 0);
        assert_eq!(tiny_caches.stats().replacements, 19_999);

        // 3. Overflow past MAX_SMALL_NAT falls through cleanly to Mpz bignum.
        let overflow_prog = flbc::validate(Program::new(
            f(0),
            vec![Function {
                id: f(0),
                arity: 0,
                parameter_ownership: Vec::new(),
                result_ownership: CallableResultOwnership::OwnedOrScalar,
                register_count: 3,
                code: vec![
                    Instruction::Nat {
                        dst: r(0),
                        value: MAX_SMALL_NAT_USIZE as u64,
                    },
                    Instruction::Nat {
                        dst: r(1),
                        value: 1,
                    },
                    Instruction::Intrinsic {
                        dst: r(2),
                        row: "extern:Nat.add".to_string(),
                        args: vec![r(0), r(1)],
                        argument_ownership: vec![
                            ArgumentOwnership::Borrowed,
                            ArgumentOwnership::Borrowed,
                        ],
                        result_ownership: ResultOwnership::Owned,
                    },
                    Instruction::Return { src: r(2) },
                ],
            }],
        ))
        .expect("valid overflow program");
        let overflow_exit = execute(&overflow_prog, ExecutionLimits::default(), None)
            .into_complete()
            .expect("overflow completes");
        let VmExit::Returned(overflow_done) = overflow_exit else {
            panic!("expected Returned from overflow");
        };
        assert!(
            !overflow_done.value.is_scalar(),
            "MAX_SMALL_NAT + 1 must promote to Mpz"
        );
        let (_, sign, limbs) = overflow_done.value.try_mpz_view().expect("mpz view");
        assert!(sign > 0);
        assert_eq!(limbs, &[MAX_SMALL_NAT_USIZE as u64 + 1]);

        // 4. Tight max_nat_magnitude_bytes = 0 boundary falls through to exact Inconclusive.
        let tight_limits = ExecutionLimits {
            max_nat_magnitude_bytes: 0,
            ..ExecutionLimits::default()
        };
        assert!(
            matches!(
                execute(&overflow_prog, tight_limits, None),
                Outcome::Inconclusive(_)
            ),
            "max_nat_magnitude_bytes = 0 must still stop with Inconclusive on 64-bit estimate"
        );
    }

    #[test]
    fn fast_loop_matches_canonical_slow_loop_and_executes_real_fbip_list_map_reuse() {
        use fln_comp::flbc::{self, Function, Pc, Program};

        let f = FunctionId::new;
        let r = Register::new;
        let limits = ExecutionLimits::default();

        // Build `mkList` (f1), `mapInc` (f2), `sumList` (f3), and `main` (f0):
        //   mkList n acc  = if n == 0 then acc else mkList (n - 1) (cons n acc)
        //   mapInc xs     = match xs | nil => nil | cons h t => cons (h + 1) (mapInc t)
        //   sumList xs a  = match xs | nil => a   | cons h t => sumList t (a + h)
        // Notice `mapInc` drops `r0` right after projecting `h` and `t` and BEFORE
        // recursing on `t`, so Perceus FBIP resets `r0` -> rc(t) drops 2 -> 1 ->
        // every single cons cell in the spine is reused in place!
        let mk_list = Function {
            id: f(1),
            arity: 2,
            parameter_ownership: vec![ArgumentOwnership::Owned, ArgumentOwnership::Owned],
            result_ownership: CallableResultOwnership::Erased,
            register_count: 6,
            code: vec![
                // 0: if n == 0 -> return acc (pc 7), else cons (pc 1)
                Instruction::JumpIfZero {
                    cond: r(0),
                    zero: Pc::new(7),
                    nonzero: Pc::new(1),
                },
                // 1: r2 = 1
                Instruction::Nat {
                    dst: r(2),
                    value: 1,
                },
                // 2: r3 = n - 1
                Instruction::Intrinsic {
                    dst: r(3),
                    row: "extern:Nat.sub".to_string(),
                    args: vec![r(0), r(2)],
                    argument_ownership: vec![
                        ArgumentOwnership::Borrowed,
                        ArgumentOwnership::Borrowed,
                    ],
                    result_ownership: ResultOwnership::Owned,
                },
                // 3: r4 = cons(n, acc)
                Instruction::Ctor {
                    dst: r(4),
                    tag: 1,
                    fields: vec![r(0), r(1)],
                    scalar_bytes: Vec::new(),
                },
                // 4: drop r0, r1, r2
                Instruction::Drop { src: r(0) },
                Instruction::Drop { src: r(1) },
                // 6: tailcall mkList(r3, r4)
                Instruction::TailCall {
                    function: f(1),
                    args: vec![r(3), r(4)],
                    argument_ownership: vec![ArgumentOwnership::Owned, ArgumentOwnership::Owned],
                    result_ownership: CallableResultOwnership::Erased,
                },
                // 7: return acc
                Instruction::Return { src: r(1) },
            ],
        };

        let map_inc = Function {
            id: f(2),
            arity: 1,
            parameter_ownership: vec![ArgumentOwnership::Owned],
            result_ownership: CallableResultOwnership::Erased,
            register_count: 8,
            code: vec![
                // 0: r1 = is_scalar(r0) == 0 (nil)
                Instruction::ScalarTagTest {
                    dst: r(1),
                    src: r(0),
                    expected_tag: 0,
                },
                // 1: if is_nil == 0 -> cons (pc 2), else nil (pc 12)
                Instruction::JumpIfZero {
                    cond: r(1),
                    zero: Pc::new(2),
                    nonzero: Pc::new(12),
                },
                // 2: r2 = head (field 0)
                Instruction::CtorField {
                    dst: r(2),
                    src: r(0),
                    expected_tag: 1,
                    expected_fields: 2,
                    field: 0,
                },
                // 3: r3 = tail (field 1)
                Instruction::CtorField {
                    dst: r(3),
                    src: r(0),
                    expected_tag: 1,
                    expected_fields: 2,
                    field: 1,
                },
                // 4: drop r0 BEFORE recursing -> FastOp::ResetCtor!
                Instruction::Drop { src: r(0) },
                // 5: r4 = 1
                Instruction::Nat {
                    dst: r(4),
                    value: 1,
                },
                // 6: r5 = head + 1
                Instruction::Intrinsic {
                    dst: r(5),
                    row: "extern:Nat.add".to_string(),
                    args: vec![r(2), r(4)],
                    argument_ownership: vec![
                        ArgumentOwnership::Borrowed,
                        ArgumentOwnership::Borrowed,
                    ],
                    result_ownership: ResultOwnership::Owned,
                },
                // 7: r6 = mapInc(tail)
                Instruction::Call {
                    dst: r(6),
                    function: f(2),
                    args: vec![r(3)],
                    argument_ownership: vec![ArgumentOwnership::Owned],
                    result_ownership: CallableResultOwnership::Erased,
                },
                // 8: r7 = cons(r5, r6) -> FastOp::ReuseCtorSmall!
                Instruction::Ctor {
                    dst: r(7),
                    tag: 1,
                    fields: vec![r(5), r(6)],
                    scalar_bytes: Vec::new(),
                },
                // 9: drop r2, r5, r6
                Instruction::Drop { src: r(2) },
                Instruction::Drop { src: r(6) },
                // 11: return r7
                Instruction::Return { src: r(7) },
                // 12: return nil (r0)
                Instruction::Return { src: r(0) },
            ],
        };

        let sum_list = Function {
            id: f(3),
            arity: 2,
            parameter_ownership: vec![ArgumentOwnership::Owned, ArgumentOwnership::Owned],
            result_ownership: CallableResultOwnership::OwnedOrScalar,
            register_count: 6,
            code: vec![
                Instruction::ScalarTagTest {
                    dst: r(2),
                    src: r(0),
                    expected_tag: 0,
                },
                Instruction::JumpIfZero {
                    cond: r(2),
                    zero: Pc::new(2),
                    nonzero: Pc::new(8),
                },
                Instruction::CtorField {
                    dst: r(3),
                    src: r(0),
                    expected_tag: 1,
                    expected_fields: 2,
                    field: 0,
                },
                Instruction::CtorField {
                    dst: r(4),
                    src: r(0),
                    expected_tag: 1,
                    expected_fields: 2,
                    field: 1,
                },
                Instruction::Drop { src: r(0) },
                Instruction::Intrinsic {
                    dst: r(5),
                    row: "extern:Nat.add".to_string(),
                    args: vec![r(1), r(3)],
                    argument_ownership: vec![
                        ArgumentOwnership::Borrowed,
                        ArgumentOwnership::Borrowed,
                    ],
                    result_ownership: ResultOwnership::Owned,
                },
                Instruction::Drop { src: r(1) },
                Instruction::TailCall {
                    function: f(3),
                    args: vec![r(4), r(5)],
                    argument_ownership: vec![ArgumentOwnership::Owned, ArgumentOwnership::Owned],
                    result_ownership: CallableResultOwnership::OwnedOrScalar,
                },
                Instruction::Return { src: r(1) },
            ],
        };

        // Exclusive list: n = 64 -> sum_{i=1..64} (i + 1) = 64*65/2 + 64 = 2144,
        // and ALL 64 cons cells must be reused in place!
        let main_exclusive = Function {
            id: f(0),
            arity: 0,
            parameter_ownership: Vec::new(),
            result_ownership: CallableResultOwnership::OwnedOrScalar,
            register_count: 6,
            code: vec![
                Instruction::Nat {
                    dst: r(0),
                    value: 64,
                },
                Instruction::Nat {
                    dst: r(1),
                    value: 0,
                },
                Instruction::Call {
                    dst: r(2),
                    function: f(1),
                    args: vec![r(0), r(1)],
                    argument_ownership: vec![ArgumentOwnership::Owned, ArgumentOwnership::Owned],
                    result_ownership: CallableResultOwnership::Erased,
                },
                Instruction::Call {
                    dst: r(3),
                    function: f(2),
                    args: vec![r(2)],
                    argument_ownership: vec![ArgumentOwnership::Owned],
                    result_ownership: CallableResultOwnership::Erased,
                },
                Instruction::Nat {
                    dst: r(4),
                    value: 0,
                },
                Instruction::Call {
                    dst: r(5),
                    function: f(3),
                    args: vec![r(3), r(4)],
                    argument_ownership: vec![ArgumentOwnership::Owned, ArgumentOwnership::Owned],
                    result_ownership: CallableResultOwnership::OwnedOrScalar,
                },
                Instruction::Return { src: r(5) },
            ],
        };

        let exclusive_prog = flbc::validate(Program::new(
            f(0),
            vec![
                main_exclusive,
                mk_list.clone(),
                map_inc.clone(),
                sum_list.clone(),
            ],
        ))
        .expect("valid exclusive list-map program");

        // Run through FastOp path (`execute`) and canonical slow path (`execute_cached`
        // with inline caches enabled) and assert 100% bit-identical output, steps,
        // system_polls, and peak_stack_depth, plus exact 64/64 FBIP reuses on FastOp!
        let fast_exit = execute(&exclusive_prog, limits, None)
            .into_complete()
            .expect("fast loop completes");
        let reuses_exclusive = last_run_fbip_reuses();

        let mut caches = InlineCaches::try_new(64).expect("inline caches");
        let ctx = ExecutionCacheContext::new(
            ContentRoot::new([1u8; 32]),
            BuildProfileId::new(1),
            Mode::Sound,
        );
        let slow_exit = execute_cached(&exclusive_prog, limits, None, ctx, &mut caches)
            .into_complete()
            .expect("slow loop completes");

        let (VmExit::Returned(fast_done), VmExit::Returned(slow_done)) = (fast_exit, slow_exit)
        else {
            panic!("expected Returned from both fast and slow loops");
        };
        assert_eq!(fast_done.value.unbox(), 2144);
        assert_eq!(slow_done.value.unbox(), 2144);
        assert_eq!(
            fast_done.usage, slow_done.usage,
            "FastOp loop must preserve exact steps, system_polls, and peak_stack_depth"
        );
        assert_eq!(
            reuses_exclusive, 64,
            "exclusive 64-element mapInc must reuse all 64 cons cells in place"
        );

        // Shared list: retain a live alias of `r2` across `mapInc(copy r2)` ->
        // every cell in the spine has rc == 2 (head has rc == 2, then tail still
        // held by live original list), so ZERO cells are reused and the retained
        // original list keeps its exact unmodified sum (2080) while mapped list = 2144!
        let main_shared = Function {
            id: f(0),
            arity: 0,
            parameter_ownership: Vec::new(),
            result_ownership: CallableResultOwnership::OwnedOrScalar,
            register_count: 9,
            code: vec![
                Instruction::Nat {
                    dst: r(0),
                    value: 64,
                },
                Instruction::Nat {
                    dst: r(1),
                    value: 0,
                },
                Instruction::Call {
                    dst: r(2),
                    function: f(1),
                    args: vec![r(0), r(1)],
                    argument_ownership: vec![ArgumentOwnership::Owned, ArgumentOwnership::Owned],
                    result_ownership: CallableResultOwnership::Erased,
                },
                // Clone r2 -> r3 so original list stays live at rc == 2!
                Instruction::Copy {
                    dst: r(3),
                    src: r(2),
                },
                Instruction::Call {
                    dst: r(4),
                    function: f(2),
                    args: vec![r(3)],
                    argument_ownership: vec![ArgumentOwnership::Owned],
                    result_ownership: CallableResultOwnership::Erased,
                },
                Instruction::Nat {
                    dst: r(5),
                    value: 0,
                },
                Instruction::Call {
                    dst: r(6),
                    function: f(3),
                    args: vec![r(4), r(5)],
                    argument_ownership: vec![ArgumentOwnership::Owned, ArgumentOwnership::Owned],
                    result_ownership: CallableResultOwnership::OwnedOrScalar,
                },
                Instruction::Nat {
                    dst: r(5),
                    value: 0,
                },
                Instruction::Call {
                    dst: r(7),
                    function: f(3),
                    args: vec![r(2), r(5)],
                    argument_ownership: vec![ArgumentOwnership::Owned, ArgumentOwnership::Owned],
                    result_ownership: CallableResultOwnership::OwnedOrScalar,
                },
                Instruction::Intrinsic {
                    dst: r(8),
                    row: "extern:Nat.add".to_string(),
                    args: vec![r(6), r(7)],
                    argument_ownership: vec![
                        ArgumentOwnership::Borrowed,
                        ArgumentOwnership::Borrowed,
                    ],
                    result_ownership: ResultOwnership::Owned,
                },
                Instruction::Return { src: r(8) },
            ],
        };
        let shared_prog = flbc::validate(Program::new(
            f(0),
            vec![main_shared, mk_list, map_inc, sum_list],
        ))
        .expect("valid shared list-map program");
        let shared_exit = execute(&shared_prog, limits, None)
            .into_complete()
            .expect("shared list-map completes");
        let reuses_shared = last_run_fbip_reuses();
        let VmExit::Returned(shared_done) = shared_exit else {
            panic!("expected Returned from shared list-map");
        };
        // 2144 (mapped) + 2080 (unmodified original) = 4224
        assert_eq!(shared_done.value.unbox(), 4224);
        assert_eq!(
            reuses_shared, 0,
            "shared list with live alias must NOT reuse cells in place (rc == 2)"
        );
    }
}
