//! Functional-But-In-Place (FBIP) Perceus constructor `reset`/`reuse` analysis
//! pass for validated FIR programs (plan §11, PG-7; bead
//! `fln-rc1218-bridge-program-gtxv.17`).
//!
//! # Soundness & Exact-Geometry Invariants
//! 1. **Exact Marrow cell geometry:** A dead constructor value `src` of layout
//!    `(obj_fields, static_scalar_bytes.len())` may be recycled into a fresh
//!    `Operation::Ctor` or `Operation::CtorPacked` target ONLY when both
//!    `obj_fields` and `scalar_bytes` match identically AND `obj_fields + scalar_bytes > 0`
//!    (zero-field, zero-scalar constructors are tagged scalars, never heap cells).
//! 2. **Strict ownership & non-escape:** `src` must be either an
//!    `ArgumentOwnership::Owned` function parameter or a locally allocated
//!    `Operation::Ctor`/`CtorPacked`, and must NOT escape via `Call`, `Apply`,
//!    `Intrinsic`, `Closure`, `Array`, `Alias`, `Box`, `Unbox`, `Return`, or `Panic`
//!    before its `Reset` point.
//! 3. **Exact CFG backward liveness:** `src` must have zero remaining reads
//!    after the `Reset` binding inside the block AND must not be live-in at any
//!    successor basic block.
//! 4. **Linearity (use-at-most-once):** Each dead constructor cell is paired
//!    with AT MOST ONE `Reuse` target allocation.
//! 5. **G0-6 heartbeat preservation:** Every emitted [`FbipReusePair`] marks
//!    `preserves_g0_6_heartbeat_accounting = true`: in `faithful` mode the VM
//!    `Reuse` opcode still charges the exact Marrow allocation heartbeat while
//!    avoiding heap `free`/`malloc` round-trips.

use std::collections::{BTreeMap, BTreeSet};

use crate::flbc;

use super::{
    BlockId, ConstructorDecl, ConstructorId, Function, Operation, Program, ValidatedProgram,
    ValueId,
};

/// Exact Marrow heap-cell geometry key for constructor recycling compatibility.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct CtorCellGeometry {
    pub obj_fields: usize,
    pub scalar_bytes: usize,
}

impl CtorCellGeometry {
    pub fn from_decl(decl: &ConstructorDecl) -> Self {
        Self {
            obj_fields: decl.fields.len(),
            scalar_bytes: decl.static_scalar_bytes.len(),
        }
    }

    /// True iff this constructor allocates a heap object (rather than a tagged scalar).
    pub const fn is_heap_allocated(self) -> bool {
        self.obj_fields > 0 || self.scalar_bytes > 0
    }
}

/// Reason a candidate constructor value could not be recycled via FBIP `reset`/`reuse`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FbipRejectionReason {
    BorrowedParameter,
    ZeroFieldScalarCtor,
    EscapedBeforeSite,
    LiveAfterSite,
    GeometryMismatch,
    AlreadyConsumed,
}

/// One proven-safe FBIP `reset`/`reuse` pairing inside a single FIR basic block.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FbipReusePair {
    pub block: BlockId,
    /// The dead owned constructor value recycled by `Reset(source_value)`.
    pub source_value: ValueId,
    /// Binding index in `block.bindings` immediately after which `source_value`
    /// is last read (so `Reset` fires strictly after all projections of `source_value`).
    pub reset_after_binding_idx: usize,
    /// Binding index in `block.bindings` whose `Ctor`/`CtorPacked` becomes `Reuse`.
    pub reuse_binding_idx: usize,
    pub reuse_value: ValueId,
    pub source_ctor: ConstructorId,
    pub target_ctor: ConstructorId,
    pub geometry: CtorCellGeometry,
    pub preserves_g0_6_heartbeat_accounting: bool,
}

/// Diagnostic record explaining why a dead or projected candidate was not reused.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FbipRejectedCandidate {
    pub block: BlockId,
    pub source_value: ValueId,
    pub target_binding_idx: Option<usize>,
    pub reason: FbipRejectionReason,
}

/// Per-function deterministic FBIP `reset`/`reuse` plan.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FbipFunctionPlan {
    pub function_index: usize,
    pub reuse_pairs: Vec<FbipReusePair>,
    pub rejected: Vec<FbipRejectedCandidate>,
}

/// Whole-program FBIP analysis summary.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FbipProgramPlan {
    pub functions: Vec<FbipFunctionPlan>,
    pub total_reuse_pairs: usize,
    pub total_rejected_candidates: usize,
}

/// Compute FBIP `reset`/`reuse` pairings across a validated FIR program.
pub fn analyze_program_fbip(validated: &ValidatedProgram) -> FbipProgramPlan {
    let program = &validated.program;
    let mut functions = Vec::with_capacity(program.functions.len());
    let mut total_reuse_pairs = 0usize;
    let mut total_rejected_candidates = 0usize;
    for idx in 0..program.functions.len() {
        let plan = analyze_function_fbip(program, idx);
        total_reuse_pairs = total_reuse_pairs.saturating_add(plan.reuse_pairs.len());
        total_rejected_candidates = total_rejected_candidates.saturating_add(plan.rejected.len());
        functions.push(plan);
    }
    FbipProgramPlan {
        functions,
        total_reuse_pairs,
        total_rejected_candidates,
    }
}

/// Compute exact backward CFG liveness (`live_in`, `live_out`) for a function.
fn compute_liveness(
    func: &Function,
) -> (
    BTreeMap<BlockId, BTreeSet<ValueId>>,
    BTreeMap<BlockId, BTreeSet<ValueId>>,
) {
    let mut block_use: BTreeMap<BlockId, BTreeSet<ValueId>> = BTreeMap::new();
    let mut block_def: BTreeMap<BlockId, BTreeSet<ValueId>> = BTreeMap::new();
    let mut succs: BTreeMap<BlockId, Vec<BlockId>> = BTreeMap::new();

    for block in &func.blocks {
        let mut uses = BTreeSet::new();
        let mut defs = BTreeSet::new();
        for binding in &block.bindings {
            for r in binding.operation.reads() {
                if !defs.contains(&r) {
                    uses.insert(r);
                }
            }
            defs.insert(binding.id);
        }
        for &r in block.terminator.reads() {
            if !defs.contains(&r) {
                uses.insert(r);
            }
        }
        let s: Vec<BlockId> = block
            .terminator
            .successors()
            .into_iter()
            .flatten()
            .collect();
        block_use.insert(block.id, uses);
        block_def.insert(block.id, defs);
        succs.insert(block.id, s);
    }

    let mut live_in: BTreeMap<BlockId, BTreeSet<ValueId>> = func
        .blocks
        .iter()
        .map(|b| (b.id, BTreeSet::new()))
        .collect();
    let mut live_out: BTreeMap<BlockId, BTreeSet<ValueId>> = func
        .blocks
        .iter()
        .map(|b| (b.id, BTreeSet::new()))
        .collect();

    loop {
        let mut changed = false;
        for block in func.blocks.iter().rev() {
            let mut new_out = BTreeSet::new();
            if let Some(s_list) = succs.get(&block.id) {
                for s in s_list {
                    if let Some(s_in) = live_in.get(s) {
                        new_out.extend(s_in.iter().copied());
                    }
                }
            }
            let mut new_in = block_use[&block.id].clone();
            let defs = &block_def[&block.id];
            for v in &new_out {
                if !defs.contains(v) {
                    new_in.insert(*v);
                }
            }
            if new_out != live_out[&block.id] {
                live_out.insert(block.id, new_out);
                changed = true;
            }
            if new_in != live_in[&block.id] {
                live_in.insert(block.id, new_in);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    (live_in, live_out)
}

/// Analyze one FIR function for proven-safe intra-block FBIP `reset`/`reuse` pairings.
pub fn analyze_function_fbip(program: &Program, function_index: usize) -> FbipFunctionPlan {
    let func = &program.functions[function_index];
    let (_live_in, live_out) = compute_liveness(func);

    let ctor_by_id: BTreeMap<ConstructorId, &ConstructorDecl> =
        program.constructors.iter().map(|c| (c.id, c)).collect();
    let proj_ctor: BTreeMap<_, ConstructorId> = program
        .projections
        .iter()
        .map(|p| (p.id, p.constructor))
        .collect();

    // Ownership classification for every ValueId in the function.
    // Owned parameters and locally created Ctors are eligible for Reset; Borrowed params are NOT.
    let mut is_owned_eligible: BTreeMap<ValueId, bool> = BTreeMap::new();
    let mut known_ctor: BTreeMap<ValueId, ConstructorId> = BTreeMap::new();

    for (idx, ownership) in func.parameter_ownership.iter().enumerate() {
        let vid = ValueId::new(idx as u32);
        is_owned_eligible.insert(vid, *ownership == flbc::ArgumentOwnership::Owned);
    }
    for block in &func.blocks {
        for binding in &block.bindings {
            match &binding.operation {
                Operation::Ctor { constructor, .. } | Operation::CtorPacked { constructor, .. } => {
                    is_owned_eligible.insert(binding.id, true);
                    known_ctor.insert(binding.id, *constructor);
                }
                Operation::Project { projection, value } => {
                    if let Some(&cid) = proj_ctor.get(projection) {
                        known_ctor.entry(*value).or_insert(cid);
                    }
                }
                Operation::CtorTest { constructor, value }
                | Operation::CtorLayoutTest { constructor, value } => {
                    known_ctor.entry(*value).or_insert(*constructor);
                }
                _ => {}
            }
        }
    }

    let mut reuse_pairs = Vec::new();
    let mut rejected = Vec::new();

    for block in &func.blocks {
        let out_set = &live_out[&block.id];

        // Compute last read index and escape index for every ValueId read inside this block.
        let mut last_read_idx: BTreeMap<ValueId, usize> = BTreeMap::new();
        let mut escaped_at: BTreeMap<ValueId, usize> = BTreeMap::new();
        let mut projected_candidates: BTreeSet<ValueId> = BTreeSet::new();

        for (bidx, binding) in block.bindings.iter().enumerate() {
            let is_non_escaping_read = matches!(
                binding.operation,
                Operation::Project { .. }
                    | Operation::ProjectObject { .. }
                    | Operation::ProjectScalar { .. }
                    | Operation::CtorTest { .. }
                    | Operation::CtorLayoutTest { .. }
                    | Operation::CtorShapeTest { .. }
            );
            if matches!(
                binding.operation,
                Operation::Project { .. }
                    | Operation::ProjectObject { .. }
                    | Operation::ProjectScalar { .. }
            ) {
                for r in binding.operation.reads() {
                    projected_candidates.insert(r);
                }
            }
            for r in binding.operation.reads() {
                last_read_idx.insert(r, bidx);
                if !is_non_escaping_read {
                    escaped_at.entry(r).or_insert(bidx);
                }
            }
        }

        // Values read by the terminator are live past all bindings in this block.
        let mut live_past_bindings: BTreeSet<ValueId> = out_set.clone();
        for &r in block.terminator.reads() {
            live_past_bindings.insert(r);
        }

        // Track consumed source cells so linearity (at-most-once reuse) is strictly enforced.
        let mut consumed: BTreeSet<ValueId> = BTreeSet::new();

        // Scan allocations in deterministic binding order.
        for (target_idx, binding) in block.bindings.iter().enumerate() {
            let target_ctor_id = match &binding.operation {
                Operation::Ctor { constructor, .. } | Operation::CtorPacked { constructor, .. } => {
                    *constructor
                }
                _ => continue,
            };
            let Some(target_decl) = ctor_by_id.get(&target_ctor_id) else {
                continue;
            };
            let target_geom = CtorCellGeometry::from_decl(target_decl);
            if !target_geom.is_heap_allocated() {
                continue;
            }

            // Pick the lowest-ValueId eligible dead candidate whose last read strictly
            // precedes `target_idx`, has matching geometry, is owned, unescaped, and unused.
            let mut matched = false;
            for &cand in &projected_candidates {
                let Some(&src_ctor_id) = known_ctor.get(&cand) else {
                    continue;
                };
                let Some(src_decl) = ctor_by_id.get(&src_ctor_id) else {
                    continue;
                };
                let src_geom = CtorCellGeometry::from_decl(src_decl);
                if !src_geom.is_heap_allocated() {
                    rejected.push(FbipRejectedCandidate {
                        block: block.id,
                        source_value: cand,
                        target_binding_idx: Some(target_idx),
                        reason: FbipRejectionReason::ZeroFieldScalarCtor,
                    });
                    continue;
                }
                if !is_owned_eligible.get(&cand).copied().unwrap_or(false) {
                    rejected.push(FbipRejectedCandidate {
                        block: block.id,
                        source_value: cand,
                        target_binding_idx: Some(target_idx),
                        reason: FbipRejectionReason::BorrowedParameter,
                    });
                    continue;
                }
                if consumed.contains(&cand) {
                    rejected.push(FbipRejectedCandidate {
                        block: block.id,
                        source_value: cand,
                        target_binding_idx: Some(target_idx),
                        reason: FbipRejectionReason::AlreadyConsumed,
                    });
                    continue;
                }
                if escaped_at.get(&cand).is_some_and(|&e| e <= target_idx) {
                    rejected.push(FbipRejectedCandidate {
                        block: block.id,
                        source_value: cand,
                        target_binding_idx: Some(target_idx),
                        reason: FbipRejectionReason::EscapedBeforeSite,
                    });
                    continue;
                }
                let Some(&last_use) = last_read_idx.get(&cand) else {
                    continue;
                };
                if live_past_bindings.contains(&cand) || last_use >= target_idx {
                    rejected.push(FbipRejectedCandidate {
                        block: block.id,
                        source_value: cand,
                        target_binding_idx: Some(target_idx),
                        reason: FbipRejectionReason::LiveAfterSite,
                    });
                    continue;
                }
                if src_geom != target_geom {
                    rejected.push(FbipRejectedCandidate {
                        block: block.id,
                        source_value: cand,
                        target_binding_idx: Some(target_idx),
                        reason: FbipRejectionReason::GeometryMismatch,
                    });
                    continue;
                }

                // Exact match! Claim `cand` linearly for this `target_idx`.
                consumed.insert(cand);
                reuse_pairs.push(FbipReusePair {
                    block: block.id,
                    source_value: cand,
                    reset_after_binding_idx: last_use,
                    reuse_binding_idx: target_idx,
                    reuse_value: binding.id,
                    source_ctor: src_ctor_id,
                    target_ctor: target_ctor_id,
                    geometry: target_geom,
                    preserves_g0_6_heartbeat_accounting: true,
                });
                matched = true;
                break;
            }
            let _ = matched;
        }
    }

    FbipFunctionPlan {
        function_index,
        reuse_pairs,
        rejected,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fir::{
        Binding, Block, BlockId, ConstructorDecl, ConstructorId, Function, FunctionId, Operation,
        Program, ProjectionDecl, ProjectionId, Terminator, ValidationLimits, ValueId, ValueType,
        validate,
    };

    fn pair_swap_program(
        param_ownership: flbc::ArgumentOwnership,
        target_fields: usize,
        keep_input_live: bool,
        duplicate_target: bool,
    ) -> Program {
        let ctors = vec![
            ConstructorDecl {
                id: ConstructorId::new(0),
                tag: 0,
                fields: vec![ValueType::Nat, ValueType::Nat],
                static_scalar_bytes: Vec::new(),
            },
            ConstructorDecl {
                id: ConstructorId::new(1),
                tag: 1,
                fields: vec![ValueType::Nat; target_fields],
                static_scalar_bytes: Vec::new(),
            },
        ];
        let projs = vec![
            ProjectionDecl {
                id: ProjectionId::new(0),
                constructor: ConstructorId::new(0),
                field: 0,
            },
            ProjectionDecl {
                id: ProjectionId::new(1),
                constructor: ConstructorId::new(0),
                field: 1,
            },
        ];
        let mut bindings = vec![
            Binding {
                id: ValueId::new(1),
                ty: ValueType::Nat,
                operation: Operation::Project {
                    projection: ProjectionId::new(0),
                    value: ValueId::new(0),
                },
            },
            Binding {
                id: ValueId::new(2),
                ty: ValueType::Nat,
                operation: Operation::Project {
                    projection: ProjectionId::new(1),
                    value: ValueId::new(0),
                },
            },
            Binding {
                id: ValueId::new(3),
                ty: ValueType::Constructor,
                operation: Operation::Ctor {
                    constructor: ConstructorId::new(1),
                    fields: (0..target_fields)
                        .map(|i| {
                            if i % 2 == 0 {
                                ValueId::new(2)
                            } else {
                                ValueId::new(1)
                            }
                        })
                        .collect(),
                },
            },
        ];
        let ret_val = if duplicate_target {
            bindings.push(Binding {
                id: ValueId::new(4),
                ty: ValueType::Constructor,
                operation: Operation::Ctor {
                    constructor: ConstructorId::new(1),
                    fields: (0..target_fields)
                        .map(|i| {
                            if i % 2 == 0 {
                                ValueId::new(1)
                            } else {
                                ValueId::new(2)
                            }
                        })
                        .collect(),
                },
            });
            ValueId::new(4)
        } else if keep_input_live {
            ValueId::new(0)
        } else {
            ValueId::new(3)
        };

        let swap = Function {
            id: FunctionId::new(0),
            parameters: vec![ValueType::Constructor],
            parameter_ownership: vec![param_ownership],
            result: ValueType::Constructor,
            result_ownership: flbc::CallableResultOwnership::Owned,
            blocks: vec![Block {
                id: BlockId::new(0),
                bindings,
                terminator: Terminator::Return { value: ret_val },
            }],
        };
        // FIR entry points are nullary. Exercise the parameter ownership of
        // the worker by calling it with a freshly constructed pair.
        let entry = Function {
            id: FunctionId::new(1),
            parameters: vec![],
            parameter_ownership: vec![],
            result: ValueType::Constructor,
            result_ownership: flbc::CallableResultOwnership::Owned,
            blocks: vec![Block {
                id: BlockId::new(0),
                bindings: vec![
                    Binding {
                        id: ValueId::new(0),
                        ty: ValueType::Nat,
                        operation: Operation::Nat(7),
                    },
                    Binding {
                        id: ValueId::new(1),
                        ty: ValueType::Constructor,
                        operation: Operation::Ctor {
                            constructor: ConstructorId::new(0),
                            fields: vec![ValueId::new(0), ValueId::new(0)],
                        },
                    },
                    Binding {
                        id: ValueId::new(2),
                        ty: ValueType::Constructor,
                        operation: Operation::Call {
                            function: swap.id,
                            args: vec![ValueId::new(1)],
                        },
                    },
                ],
                terminator: Terminator::Return {
                    value: ValueId::new(2),
                },
            }],
        };
        Program::new(entry.id, ctors, projs, Vec::new(), vec![swap, entry])
    }

    #[test]
    fn fbip_pairs_dead_owned_ctor_with_same_geometry_allocation_in_place() {
        let validated = validate(
            pair_swap_program(flbc::ArgumentOwnership::Owned, 2, false, false),
            ValidationLimits::default(),
        )
        .expect("valid FIR");
        let plan = analyze_program_fbip(&validated);
        assert_eq!(plan.total_reuse_pairs, 1);
        let pair = &plan.functions[0].reuse_pairs[0];
        assert_eq!(pair.source_value, ValueId::new(0));
        assert_eq!(pair.reset_after_binding_idx, 1);
        assert_eq!(pair.reuse_binding_idx, 2);
        assert_eq!(pair.reuse_value, ValueId::new(3));
        assert_eq!(
            pair.geometry,
            CtorCellGeometry {
                obj_fields: 2,
                scalar_bytes: 0
            }
        );
        assert!(pair.preserves_g0_6_heartbeat_accounting);
    }

    #[test]
    fn fbip_refuses_borrowed_parameter_and_live_after_use_and_geometry_mismatch() {
        // 1. Borrowed parameter cannot be reset.
        let borrowed = validate(
            pair_swap_program(flbc::ArgumentOwnership::Borrowed, 2, false, false),
            ValidationLimits::default(),
        )
        .expect("valid FIR");
        let p_borrowed = analyze_program_fbip(&borrowed);
        assert_eq!(p_borrowed.total_reuse_pairs, 0);
        assert!(
            p_borrowed.functions[0]
                .rejected
                .iter()
                .any(|r| r.reason == FbipRejectionReason::BorrowedParameter)
        );

        // 2. Value returned by terminator is live past the allocation site.
        let live = validate(
            pair_swap_program(flbc::ArgumentOwnership::Owned, 2, true, false),
            ValidationLimits::default(),
        )
        .expect("valid FIR");
        let p_live = analyze_program_fbip(&live);
        assert_eq!(p_live.total_reuse_pairs, 0);
        assert!(
            p_live.functions[0]
                .rejected
                .iter()
                .any(|r| r.reason == FbipRejectionReason::LiveAfterSite)
        );

        // 3. Target constructor with 3 fields cannot reuse a 2-field source cell.
        let mismatch = validate(
            pair_swap_program(flbc::ArgumentOwnership::Owned, 3, false, false),
            ValidationLimits::default(),
        )
        .expect("valid FIR");
        let p_mismatch = analyze_program_fbip(&mismatch);
        assert_eq!(p_mismatch.total_reuse_pairs, 0);
        assert!(
            p_mismatch.functions[0]
                .rejected
                .iter()
                .any(|r| r.reason == FbipRejectionReason::GeometryMismatch)
        );
    }

    #[test]
    fn fbip_linearity_consumes_each_dead_cell_at_most_once() {
        let validated = validate(
            pair_swap_program(flbc::ArgumentOwnership::Owned, 2, false, true),
            ValidationLimits::default(),
        )
        .expect("valid FIR");
        let plan = analyze_program_fbip(&validated);
        assert_eq!(
            plan.total_reuse_pairs, 1,
            "one dead source cell must pair with at most one target allocation"
        );
        assert_eq!(plan.functions[0].reuse_pairs[0].reuse_binding_idx, 2);
        assert!(
            plan.functions[0]
                .rejected
                .iter()
                .any(|r| r.target_binding_idx == Some(3)
                    && r.reason == FbipRejectionReason::AlreadyConsumed)
        );
    }
}
