//! Static Automatic Amortized Resource Analysis (AARA) linear resource-potential
//! pass for FIR basic blocks and acyclic regions (plan §11.1, G0-6, PG-7;
//! bead `fln-rc1218-bridge-program-gtxv.17`, Ambition Round S7).
//!
//! # Soundness & Exact G0-6 Accounting Invariant
//! - Inside a pure, acyclic FIR region free of `Call`, `Apply`, `CheckSystem`,
//!   `CheckSystemValue`, and non-pure intrinsics, every straight-line block
//!   executes an exact statically known count of work steps (`bindings.len() + 1`)
//!   and allocation heartbeats (1 per heap-allocating operation: `Ctor`,
//!   `CtorPacked`, `Array`, `Closure`, `String`, `NatBig`).
//! - This pass computes the exact linear potential `Phi(block)` (entry step +
//!   heartbeat charge covering every path through an acyclic pure sub-CFG) so
//!   redundant per-instruction fuel polls can be hoisted to a single region-entry
//!   charge without ever undercharging G0-6 heartbeats or dropping a `CheckSystem`
//!   checkpoint.
//! - Any block belonging to a cycle (loop backedge), calling another function or
//!   closure (`Call`/`Apply`), performing an effectful intrinsic, or containing a
//!   `CheckSystem` checkpoint is classified as [`AaraBlockClass::FallbackPerBackedge`]
//!   and retains standard per-backedge / per-instruction polling.

use std::collections::{BTreeMap, BTreeSet};

use super::{
    Block, BlockId, EffectClass, Function, Operation, Program, Terminator, ValidatedProgram,
};

/// Exact statically derived linear resource cost of executing one FIR block.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct LinearResourceCost {
    /// Deterministic VM work steps (`bindings.len() + 1` terminator step).
    pub work_steps: u64,
    /// Exact Marrow allocation-linked heartbeat bumps (G0-6).
    pub alloc_heartbeats: u64,
}

impl LinearResourceCost {
    pub const fn add(self, rhs: Self) -> Self {
        Self {
            work_steps: self.work_steps.saturating_add(rhs.work_steps),
            alloc_heartbeats: self.alloc_heartbeats.saturating_add(rhs.alloc_heartbeats),
        }
    }

    pub const fn max_upper_bound(self, rhs: Self) -> Self {
        Self {
            work_steps: if self.work_steps >= rhs.work_steps {
                self.work_steps
            } else {
                rhs.work_steps
            },
            alloc_heartbeats: if self.alloc_heartbeats >= rhs.alloc_heartbeats {
                self.alloc_heartbeats
            } else {
                rhs.alloc_heartbeats
            },
        }
    }
}

/// Reason why a block stays on standard per-backedge/per-instruction fuel polling.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AaraFallbackReason {
    LoopCycleMember,
    ContainsCallOrApply,
    ContainsCheckSystem,
    ContainsEffectfulIntrinsic,
    ReachesNonHoistableSuccessor,
}

/// Classification of one FIR basic block under the static AARA potential analysis.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AaraBlockClass {
    /// Block is pure and acyclic; all internal per-instruction polls hoist into
    /// a single entry charge carrying exact `block_cost` and acyclic region upper
    /// bound `region_potential`.
    HoistedLinear {
        block_cost: LinearResourceCost,
        region_potential: LinearResourceCost,
        hoisted_checks_saved: u64,
    },
    /// Block falls back cleanly to standard per-backedge / per-instruction polling.
    FallbackPerBackedge {
        block_cost: LinearResourceCost,
        reason: AaraFallbackReason,
    },
}

/// Per-function AARA resource-potential summary.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AaraFunctionReport {
    pub function_index: usize,
    pub blocks: BTreeMap<BlockId, AaraBlockClass>,
    pub total_hoisted_blocks: usize,
    pub total_fallback_blocks: usize,
    pub total_checks_saved: u64,
    pub entry_potential: Option<LinearResourceCost>,
}

/// Whole-program AARA analysis summary across all validated FIR functions.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AaraProgramReport {
    pub functions: Vec<AaraFunctionReport>,
    pub total_hoisted_blocks: usize,
    pub total_fallback_blocks: usize,
    pub total_checks_saved: u64,
}

/// Exact allocation-heartbeat cost of one FIR operation under Marrow G0-6.
pub fn operation_alloc_heartbeats(op: &Operation) -> u64 {
    match op {
        Operation::Ctor { .. }
        | Operation::CtorPacked { .. }
        | Operation::Array { .. }
        | Operation::Closure { .. }
        | Operation::String(_)
        | Operation::NatBig(_) => 1,
        Operation::Unit
        | Operation::Bool(_)
        | Operation::Nat(_)
        | Operation::Alias(_)
        | Operation::Box(_)
        | Operation::Unbox { .. }
        | Operation::CtorTest { .. }
        | Operation::CtorLayoutTest { .. }
        | Operation::CtorShapeTest { .. }
        | Operation::ScalarTagTest { .. }
        | Operation::Project { .. }
        | Operation::ProjectObject { .. }
        | Operation::ProjectScalar { .. }
        | Operation::Intrinsic { .. }
        | Operation::CheckSystem { .. }
        | Operation::CheckSystemValue { .. }
        | Operation::Call { .. }
        | Operation::Apply { .. } => 0,
    }
}

/// Exact local step and allocation-heartbeat cost of one basic block.
pub fn block_local_cost(block: &Block) -> LinearResourceCost {
    let mut alloc_heartbeats = 0u64;
    for binding in &block.bindings {
        alloc_heartbeats =
            alloc_heartbeats.saturating_add(operation_alloc_heartbeats(&binding.operation));
    }
    LinearResourceCost {
        // Each binding + 1 terminator dispatch step.
        work_steps: (block.bindings.len() as u64).saturating_add(1),
        alloc_heartbeats,
    }
}

fn block_intrinsic_barrier(program: &Program, block: &Block) -> Option<AaraFallbackReason> {
    for binding in &block.bindings {
        match &binding.operation {
            Operation::CheckSystem { .. } | Operation::CheckSystemValue { .. } => {
                return Some(AaraFallbackReason::ContainsCheckSystem);
            }
            Operation::Call { .. } | Operation::Apply { .. } => {
                return Some(AaraFallbackReason::ContainsCallOrApply);
            }
            Operation::Intrinsic { intrinsic, .. } => {
                let is_pure = program
                    .intrinsics
                    .get(intrinsic.get() as usize)
                    .is_some_and(|decl| decl.effect == EffectClass::Pure);
                if !is_pure {
                    return Some(AaraFallbackReason::ContainsEffectfulIntrinsic);
                }
            }
            _ => {}
        }
    }
    None
}

fn block_successors(term: &Terminator) -> Vec<BlockId> {
    match term {
        Terminator::Jump { target } => vec![*target],
        Terminator::BranchZero { zero, nonzero, .. } => {
            if zero == nonzero {
                vec![*zero]
            } else {
                vec![*zero, *nonzero]
            }
        }
        Terminator::Return { .. } | Terminator::Panic { .. } => Vec::new(),
    }
}

/// Detect every block that can reach a cycle (including self-loops and multi-block loops).
fn find_cycle_blocks(function: &Function) -> BTreeSet<BlockId> {
    let mut adj: BTreeMap<BlockId, Vec<BlockId>> = BTreeMap::new();
    for block in &function.blocks {
        adj.insert(block.id, block_successors(&block.terminator));
    }

    // Iterative three-color DFS (0 = unvisited, 1 = on stack, 2 = finished).
    let mut color: BTreeMap<BlockId, u8> = BTreeMap::new();
    let mut cycle_members: BTreeSet<BlockId> = BTreeSet::new();

    for block in &function.blocks {
        if color.get(&block.id).copied().unwrap_or(0) != 0 {
            continue;
        }
        let mut stack: Vec<(BlockId, usize)> = vec![(block.id, 0)];
        let mut path: Vec<BlockId> = vec![block.id];
        color.insert(block.id, 1);

        while let Some((cur, next_idx)) = stack.pop() {
            let succs = adj.get(&cur).map(Vec::as_slice).unwrap_or(&[]);
            if next_idx < succs.len() {
                stack.push((cur, next_idx + 1));
                let target = succs[next_idx];
                match color.get(&target).copied().unwrap_or(0) {
                    0 => {
                        color.insert(target, 1);
                        path.push(target);
                        stack.push((target, 0));
                    }
                    1 => {
                        // Backedge target..cur is a live cycle: mark every member on path from target.
                        if let Some(pos) = path.iter().position(|&b| b == target) {
                            for &member in &path[pos..] {
                                cycle_members.insert(member);
                            }
                        }
                    }
                    _ => {}
                }
            } else {
                color.insert(cur, 2);
                path.pop();
            }
        }
    }
    cycle_members
}

/// Run static AARA linear resource-potential analysis on one FIR function.
pub fn analyze_function_aara(program: &Program, function_index: usize) -> AaraFunctionReport {
    let function = &program.functions[function_index];
    let cycle_blocks = find_cycle_blocks(function);

    let mut local_costs: BTreeMap<BlockId, LinearResourceCost> = BTreeMap::new();
    let mut local_barrier: BTreeMap<BlockId, Option<AaraFallbackReason>> = BTreeMap::new();
    let mut succ_map: BTreeMap<BlockId, Vec<BlockId>> = BTreeMap::new();

    for block in &function.blocks {
        local_costs.insert(block.id, block_local_cost(block));
        let barrier = if cycle_blocks.contains(&block.id) {
            Some(AaraFallbackReason::LoopCycleMember)
        } else {
            block_intrinsic_barrier(program, block)
        };
        local_barrier.insert(block.id, barrier);
        succ_map.insert(block.id, block_successors(&block.terminator));
    }

    // Bottom-up fixed-point over acyclic pure blocks:
    // Phi(b) = local_cost(b) + max_{s in succ(b)} Phi(s) if all successors are hoisted.
    let mut potentials: BTreeMap<BlockId, LinearResourceCost> = BTreeMap::new();
    let mut fallback_reasons: BTreeMap<BlockId, AaraFallbackReason> = BTreeMap::new();

    for (&bid, &barrier) in &local_barrier {
        if let Some(reason) = barrier {
            fallback_reasons.insert(bid, reason);
        }
    }

    loop {
        let mut progressed = false;
        for block in &function.blocks {
            let bid = block.id;
            if potentials.contains_key(&bid) || fallback_reasons.contains_key(&bid) {
                continue;
            }
            let succs = &succ_map[&bid];
            if succs.iter().any(|s| fallback_reasons.contains_key(s)) {
                fallback_reasons.insert(bid, AaraFallbackReason::ReachesNonHoistableSuccessor);
                progressed = true;
                continue;
            }
            if succs.iter().all(|s| potentials.contains_key(s)) {
                let mut tail = LinearResourceCost::default();
                for s in succs {
                    tail = tail.max_upper_bound(potentials[s]);
                }
                potentials.insert(bid, local_costs[&bid].add(tail));
                progressed = true;
            }
        }
        if !progressed {
            break;
        }
    }

    let mut blocks = BTreeMap::new();
    let mut total_hoisted_blocks = 0usize;
    let mut total_fallback_blocks = 0usize;
    let mut total_checks_saved = 0u64;

    for block in &function.blocks {
        let bid = block.id;
        let cost = local_costs[&bid];
        if let Some(&pot) = potentials.get(&bid) {
            // Hoisting replaces `work_steps` per-instruction checks with 1 entry check.
            let saved = cost.work_steps.saturating_sub(1);
            total_hoisted_blocks += 1;
            total_checks_saved = total_checks_saved.saturating_add(saved);
            blocks.insert(
                bid,
                AaraBlockClass::HoistedLinear {
                    block_cost: cost,
                    region_potential: pot,
                    hoisted_checks_saved: saved,
                },
            );
        } else {
            let reason = fallback_reasons
                .get(&bid)
                .copied()
                .unwrap_or(AaraFallbackReason::LoopCycleMember);
            total_fallback_blocks += 1;
            blocks.insert(
                bid,
                AaraBlockClass::FallbackPerBackedge {
                    block_cost: cost,
                    reason,
                },
            );
        }
    }

    let entry_potential = function
        .blocks
        .first()
        .and_then(|entry| potentials.get(&entry.id).copied());

    AaraFunctionReport {
        function_index,
        blocks,
        total_hoisted_blocks,
        total_fallback_blocks,
        total_checks_saved,
        entry_potential,
    }
}

/// Run static AARA linear resource-potential analysis across a validated FIR program.
pub fn analyze_program_aara(validated: &ValidatedProgram) -> AaraProgramReport {
    let mut functions = Vec::with_capacity(validated.program.functions.len());
    let mut total_hoisted_blocks = 0usize;
    let mut total_fallback_blocks = 0usize;
    let mut total_checks_saved = 0u64;

    for idx in 0..validated.program.functions.len() {
        let rep = analyze_function_aara(&validated.program, idx);
        total_hoisted_blocks += rep.total_hoisted_blocks;
        total_fallback_blocks += rep.total_fallback_blocks;
        total_checks_saved = total_checks_saved.saturating_add(rep.total_checks_saved);
        functions.push(rep);
    }

    AaraProgramReport {
        functions,
        total_hoisted_blocks,
        total_fallback_blocks,
        total_checks_saved,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fir::{
        Binding, Block, BlockId, ConstructorDecl, ConstructorId, FIR_SCHEMA_VERSION, Function,
        FunctionId, Program, ValidationLimits, ValueId, ValueType, validate,
    };
    use crate::flbc::CallableResultOwnership;

    #[test]
    fn aara_hoists_pure_diamond_dag_with_exact_upper_bound_and_g0_6_heartbeats() {
        // Entry block (b0) branches to b1 (1 alloc + 2 bindings + jump) or b2 (0 allocs + 1 binding + jump),
        // merging into b3 (return).
        let program = Program {
            schema_version: FIR_SCHEMA_VERSION,
            entry: FunctionId::new(0),
            constructors: vec![ConstructorDecl {
                id: ConstructorId::new(0),
                tag: 0,
                fields: vec![ValueType::Nat],
                static_scalar_bytes: vec![],
            }],
            projections: vec![],
            closure_types: vec![],
            intrinsics: vec![],
            functions: vec![Function {
                id: FunctionId::new(0),
                parameters: vec![],
                parameter_ownership: vec![],
                result: ValueType::Nat,
                result_ownership: CallableResultOwnership::OwnedOrScalar,
                blocks: vec![
                    Block {
                        id: BlockId::new(0),
                        bindings: vec![Binding {
                            id: ValueId::new(0),
                            ty: ValueType::Nat,
                            operation: Operation::Nat(7),
                        }],
                        terminator: Terminator::BranchZero {
                            condition: ValueId::new(0),
                            zero: BlockId::new(1),
                            nonzero: BlockId::new(2),
                        },
                    },
                    Block {
                        id: BlockId::new(1),
                        bindings: vec![
                            Binding {
                                id: ValueId::new(1),
                                ty: ValueType::Constructor,
                                operation: Operation::Ctor {
                                    constructor: ConstructorId::new(0),
                                    fields: vec![ValueId::new(0)],
                                },
                            },
                            Binding {
                                id: ValueId::new(2),
                                ty: ValueType::String,
                                operation: Operation::String("alloc".to_owned()),
                            },
                        ],
                        terminator: Terminator::Jump {
                            target: BlockId::new(3),
                        },
                    },
                    Block {
                        id: BlockId::new(2),
                        bindings: vec![Binding {
                            id: ValueId::new(3),
                            ty: ValueType::Nat,
                            operation: Operation::Nat(9),
                        }],
                        terminator: Terminator::Jump {
                            target: BlockId::new(3),
                        },
                    },
                    Block {
                        id: BlockId::new(3),
                        bindings: vec![],
                        terminator: Terminator::Return {
                            value: ValueId::new(0),
                        },
                    },
                ],
            }],
        };

        let validated = validate(program, ValidationLimits::default()).expect("valid FIR");
        let report = analyze_program_aara(&validated);
        assert_eq!(report.total_hoisted_blocks, 4);
        assert_eq!(report.total_fallback_blocks, 0);
        // Entry potential covers heavier branch b0 (2 steps, 0 hb) + b1 (3 steps, 2 hb) + b3 (1 step, 0 hb).
        assert_eq!(
            report.functions[0].entry_potential,
            Some(LinearResourceCost {
                work_steps: 6,
                alloc_heartbeats: 2,
            })
        );
        // Saved checks = (2-1) + (3-1) + (2-1) + (1-1) = 4 hoisted checks!
        assert_eq!(report.total_checks_saved, 4);
    }

    #[test]
    fn aara_falls_back_cleanly_on_loops_and_check_system_barriers() {
        // b0 -> b1 (self-loop), b2 (CheckSystem) -> b3 (return).
        let program = Program {
            schema_version: FIR_SCHEMA_VERSION,
            entry: FunctionId::new(0),
            constructors: vec![],
            projections: vec![],
            closure_types: vec![],
            intrinsics: vec![],
            functions: vec![Function {
                id: FunctionId::new(0),
                parameters: vec![],
                parameter_ownership: vec![],
                result: ValueType::Nat,
                result_ownership: CallableResultOwnership::OwnedOrScalar,
                blocks: vec![
                    Block {
                        id: BlockId::new(0),
                        bindings: vec![],
                        terminator: Terminator::Jump {
                            target: BlockId::new(1),
                        },
                    },
                    Block {
                        id: BlockId::new(1),
                        bindings: vec![Binding {
                            id: ValueId::new(0),
                            ty: ValueType::Nat,
                            operation: Operation::Nat(1),
                        }],
                        terminator: Terminator::BranchZero {
                            condition: ValueId::new(0),
                            zero: BlockId::new(2),
                            nonzero: BlockId::new(1),
                        },
                    },
                    Block {
                        id: BlockId::new(2),
                        bindings: vec![Binding {
                            id: ValueId::new(1),
                            ty: ValueType::Unit,
                            operation: Operation::CheckSystem {
                                module_name: "Test.Loop".to_owned(),
                            },
                        }],
                        terminator: Terminator::Jump {
                            target: BlockId::new(3),
                        },
                    },
                    Block {
                        id: BlockId::new(3),
                        bindings: vec![],
                        terminator: Terminator::Return {
                            value: ValueId::new(0),
                        },
                    },
                ],
            }],
        };

        let validated = validate(program, ValidationLimits::default()).expect("valid loop FIR");
        let report = analyze_program_aara(&validated);
        let f = &report.functions[0];
        // b3 is pure terminal return (hoisted), while b1 (cycle), b2 (CheckSystem), b0 (reaches cycle) fall back.
        assert_eq!(f.entry_potential, None);
        assert!(matches!(
            f.blocks[&BlockId::new(1)],
            AaraBlockClass::FallbackPerBackedge {
                reason: AaraFallbackReason::LoopCycleMember,
                ..
            }
        ));
        assert!(matches!(
            f.blocks[&BlockId::new(2)],
            AaraBlockClass::FallbackPerBackedge {
                reason: AaraFallbackReason::ContainsCheckSystem,
                ..
            }
        ));
        assert!(matches!(
            f.blocks[&BlockId::new(3)],
            AaraBlockClass::HoistedLinear { .. }
        ));
    }
}
