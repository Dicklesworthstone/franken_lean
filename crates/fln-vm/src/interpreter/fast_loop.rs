//! Compact 16-byte decoded bytecode loop with flat register stack and
//! Perceus FBIP `reset`/`reuse` cell recycling for Golem (plan §11, PG-7;
//! bead `fln-rc1218-bridge-program-gtxv.18`).
//!
//! This module is `#![forbid(unsafe_code)]` (inherited from `fln-vm`). It
//! operates strictly on [`ValidatedProgram`] and Marrow's safe [`Obj`] API,
//! delegating any rare, dynamic, refusal, or stateful continuation opcode back
//! to the canonical interpreter loop in `super::run` with zero divergence in
//! `steps`, `system_polls`, `peak_stack_depth`, G0-6 heartbeats, or `VmExit`.

use super::*;
use std::collections::HashMap;

/// Compact binary arithmetic/comparison operation on tagged-scalar `Nat`/`Bool`/`UInt*`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub(super) enum FastNatBinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Land,
    Lor,
    Xor,
    Beq,
    Ble,
    Lt,
    StrictAnd,
    StrictOr,
    UInt8Add,
    UInt8Sub,
    UInt8Mul,
    UInt8DecEq,
    UInt8DecLe,
    UInt8DecLt,
    UInt32Add,
    UInt32Sub,
    UInt32Mul,
}

/// Pre-decoded [`CallableResultOwnership`] for O(1) return validation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub(super) enum FastResultKind {
    Owned,
    Scalar,
    OwnedOrScalar,
    Erased,
}

impl FastResultKind {
    #[inline(always)]
    const fn from_ownership(ownership: CallableResultOwnership) -> Self {
        match ownership {
            CallableResultOwnership::Owned => Self::Owned,
            CallableResultOwnership::Scalar => Self::Scalar,
            CallableResultOwnership::OwnedOrScalar => Self::OwnedOrScalar,
            CallableResultOwnership::Erased => Self::Erased,
        }
    }

    #[inline(always)]
    fn matches(self, value: &Obj) -> bool {
        match self {
            Self::Owned => !value.is_scalar(),
            Self::Scalar => value.is_scalar(),
            Self::OwnedOrScalar => is_nat_abi(value),
            Self::Erased => true,
        }
    }
}

/// Compact 16-byte decoded Golem opcode (4 instructions per 64-byte L1 line).
#[derive(Clone, Copy, Debug)]
pub(super) enum FastOp {
    /// `dst = Obj::mk_nat(value)`
    NatSmall { dst: u16, value: u32 },
    /// `dst = clone(src)`
    Copy { dst: u16, src: u16 },
    /// `dst = move(src)` (no-op when `dst == src`)
    Move { dst: u16, src: u16 },
    /// `drop(src)`
    Drop { src: u16 },
    /// Perceus FBIP `reset`: take `src`, attempt `try_reset_ctor(num_objs, 0)`,
    /// store live exclusive shell (or `None`) into frame-private `slot`.
    ResetCtor { src: u16, slot: u16, num_objs: u8 },
    /// Unconditional branch to `target`.
    Jump { target: u32 },
    /// Conditional branch on zero vs nonzero tagged scalar (delegates non-scalar to Slow).
    JumpIfZero { cond: u16, zero: u32, nonzero: u32 },
    /// `dst = mk_nat(src.is_scalar() && src.unbox() == expected_tag)`
    ScalarTagTest {
        dst: u16,
        src: u16,
        expected_tag: u32,
    },
    /// `dst = mk_nat(!is_scalar && tag == expected_tag && fields == expected_fields)`
    CtorTest {
        dst: u16,
        src: u16,
        expected_tag: u8,
        expected_fields: u16,
    },
    /// `dst = mk_nat(!is_scalar && tag == expected_tag && fields == expected_fields && byte_size == expected_bytes)`
    CtorLayoutTest {
        dst: u16,
        src: u16,
        expected_tag: u8,
        expected_fields: u16,
        expected_bytes: u16,
    },
    /// `dst = mk_nat(!is_scalar && tag <= TAG_MAX_CTOR_TAG && fields == expected_fields && byte_size == expected_bytes)`
    CtorShapeTest {
        dst: u16,
        src: u16,
        expected_fields: u16,
        expected_bytes: u16,
    },
    /// `dst = src.ctor_checked_field(expected_tag, expected_fields, field)` (Slow on mismatch)
    CtorField {
        dst: u16,
        src: u16,
        expected_tag: u8,
        expected_fields: u16,
        field: u16,
    },
    /// `dst = src.try_ctor_child(field)` (Slow on mismatch)
    CtorFieldDynamic { dst: u16, src: u16, field: u16 },
    /// Zero-Vec small constructor (`1 <= arity <= 4`, `scalar_bytes == []`).
    CtorSmall {
        dst: u16,
        tag: u8,
        arity: u8,
        fields: [u16; 4],
    },
    /// Perceus FBIP `reuse`: populate `slot` in place or fall back to `mk_ctor_inline`.
    ReuseCtorSmall {
        dst: u16,
        slot: u16,
        tag: u8,
        arity: u8,
        fields: [u16; 4],
    },
    /// Tagged-scalar binary op; `consume_mask`: bit 0 consumes `a`, bit 1 consumes `b`.
    NatBinOp {
        dst: u16,
        a: u16,
        b: u16,
        op: FastNatBinOp,
        consume_mask: u8,
    },
    /// Pre-validated direct call (`arity <= 4`, no consumed-register aliasing).
    CallSmall {
        dst: u16,
        func: u16,
        arity: u8,
        consume_mask: u8,
        args: [u16; 4],
    },
    /// Pre-validated tail call (`arity <= 4`, no consumed-register aliasing).
    /// `flags`: bits 0..4 = `consume_mask`, bit 7 = `same_func`.
    TailCallSmall {
        func: u16,
        arity: u8,
        flags: u8,
        args: [u16; 4],
    },
    /// Return `src` with pre-decoded result ownership contract.
    Return {
        src: u16,
        result_kind: FastResultKind,
    },
    /// Delegate this PC cleanly to canonical slow execution.
    Slow,
}

const _: () = assert!(std::mem::size_of::<FastOp>() <= 16);

const TAIL_SAME_FUNC_FLAG: u8 = 0x80;

pub(super) struct FastFunction {
    pub(super) id: FunctionId,
    pub(super) base_regs: usize,
    pub(super) fast_regs: usize,
    pub(super) code: Vec<FastOp>,
}

pub(super) struct FastProgram {
    pub(super) functions: Vec<FastFunction>,
    dense_ids: bool,
    sparse_map: HashMap<FunctionId, usize>,
}

/// Reusable scratch buffers for flat register-stack execution across `Slow`
/// transitions, avoiding per-segment heap allocations.
pub(super) struct FastState {
    reg_stack: Vec<Option<Obj>>,
    call_stack: Vec<FastFrame>,
}

impl FastState {
    pub(super) fn new() -> Self {
        Self {
            reg_stack: Vec::new(),
            call_stack: Vec::new(),
        }
    }
}

struct FastFrame {
    fn_idx: usize,
    pc: usize,
    base: usize,
    ret_dst: Register,
}

pub(super) enum FastOutcome {
    /// Entry function returned cleanly.
    Returned(Obj),
    /// The top frame returned into an outer slow frame on `stack`; continue in `run`.
    Continue,
    /// Current instruction requires canonical slow execution (flushed to `stack`,
    /// `steps` NOT incremented for the current PC).
    FallbackToSlow,
    /// Terminal non-authoritative stop (`max_steps` / `max_stack_depth` / fault).
    Stop(Stop),
}

fn has_consumed_alias(args: &[Register], ownership: &[ArgumentOwnership]) -> bool {
    for i in 0..args.len() {
        for j in (i + 1)..args.len() {
            if args[i] == args[j] && (ownership[i].consumes() || ownership[j].consumes()) {
                return true;
            }
        }
    }
    false
}

fn decode_fast_nat_binop(
    implementation: IntrinsicImplementation,
    result_ownership: ResultOwnership,
    max_nat_magnitude_bytes: u64,
) -> Option<FastNatBinOp> {
    match implementation {
        IntrinsicImplementation::NatAdd
            if result_ownership == ResultOwnership::Owned && max_nat_magnitude_bytes >= 8 =>
        {
            Some(FastNatBinOp::Add)
        }
        IntrinsicImplementation::NatSub if result_ownership == ResultOwnership::Owned => {
            Some(FastNatBinOp::Sub)
        }
        IntrinsicImplementation::NatMul
            if result_ownership == ResultOwnership::Owned && max_nat_magnitude_bytes >= 16 =>
        {
            Some(FastNatBinOp::Mul)
        }
        IntrinsicImplementation::NatDiv | IntrinsicImplementation::NatDivExact
            if result_ownership == ResultOwnership::Owned =>
        {
            Some(FastNatBinOp::Div)
        }
        IntrinsicImplementation::NatMod | IntrinsicImplementation::NatModCore
            if result_ownership == ResultOwnership::Owned =>
        {
            Some(FastNatBinOp::Mod)
        }
        IntrinsicImplementation::NatLand if result_ownership == ResultOwnership::Owned => {
            Some(FastNatBinOp::Land)
        }
        IntrinsicImplementation::NatLor if result_ownership == ResultOwnership::Owned => {
            Some(FastNatBinOp::Lor)
        }
        IntrinsicImplementation::NatXor if result_ownership == ResultOwnership::Owned => {
            Some(FastNatBinOp::Xor)
        }
        IntrinsicImplementation::NatBeq | IntrinsicImplementation::NatDecEq
            if result_ownership == ResultOwnership::Scalar =>
        {
            Some(FastNatBinOp::Beq)
        }
        IntrinsicImplementation::NatBle | IntrinsicImplementation::NatDecLe
            if result_ownership == ResultOwnership::Scalar =>
        {
            Some(FastNatBinOp::Ble)
        }
        IntrinsicImplementation::NatDecLt if result_ownership == ResultOwnership::Scalar => {
            Some(FastNatBinOp::Lt)
        }
        IntrinsicImplementation::StrictAnd if result_ownership == ResultOwnership::Scalar => {
            Some(FastNatBinOp::StrictAnd)
        }
        IntrinsicImplementation::StrictOr if result_ownership == ResultOwnership::Scalar => {
            Some(FastNatBinOp::StrictOr)
        }
        IntrinsicImplementation::UInt8Add if result_ownership == ResultOwnership::Scalar => {
            Some(FastNatBinOp::UInt8Add)
        }
        IntrinsicImplementation::UInt8Sub if result_ownership == ResultOwnership::Scalar => {
            Some(FastNatBinOp::UInt8Sub)
        }
        IntrinsicImplementation::UInt8Mul if result_ownership == ResultOwnership::Scalar => {
            Some(FastNatBinOp::UInt8Mul)
        }
        IntrinsicImplementation::UInt8DecEq if result_ownership == ResultOwnership::Scalar => {
            Some(FastNatBinOp::UInt8DecEq)
        }
        IntrinsicImplementation::UInt8DecLe if result_ownership == ResultOwnership::Scalar => {
            Some(FastNatBinOp::UInt8DecLe)
        }
        IntrinsicImplementation::UInt8DecLt if result_ownership == ResultOwnership::Scalar => {
            Some(FastNatBinOp::UInt8DecLt)
        }
        IntrinsicImplementation::UInt32Add if result_ownership == ResultOwnership::Scalar => {
            Some(FastNatBinOp::UInt32Add)
        }
        IntrinsicImplementation::UInt32Sub if result_ownership == ResultOwnership::Scalar => {
            Some(FastNatBinOp::UInt32Sub)
        }
        IntrinsicImplementation::UInt32Mul if result_ownership == ResultOwnership::Scalar => {
            Some(FastNatBinOp::UInt32Mul)
        }
        _ => None,
    }
}

impl FastProgram {
    pub(super) fn compile(program: &ValidatedProgram, max_nat_magnitude_bytes: u64) -> Self {
        let raw_funcs = program.functions();
        let dense_ids = raw_funcs
            .iter()
            .enumerate()
            .all(|(idx, func)| func.id.get() as usize == idx);
        let mut sparse_map = HashMap::new();
        if !dense_ids {
            sparse_map.reserve(raw_funcs.len());
            for (idx, func) in raw_funcs.iter().enumerate() {
                sparse_map.insert(func.id, idx);
            }
        }
        let lookup_idx = |id: FunctionId| -> Option<usize> {
            if dense_ids {
                let idx = id.get() as usize;
                (idx < raw_funcs.len()).then_some(idx)
            } else {
                sparse_map.get(&id).copied()
            }
        };

        let mut functions = Vec::with_capacity(raw_funcs.len());
        let word = std::mem::size_of::<usize>();

        for (caller_idx, func) in raw_funcs.iter().enumerate() {
            let base_regs = usize::from(func.register_count);
            let result_kind = FastResultKind::from_ownership(func.result_ownership);
            let mut code = Vec::with_capacity(func.code.len());

            for instr in &func.code {
                let reg_ok = |r: Register| -> Option<u16> {
                    let idx = r.index();
                    (idx < base_regs).then(|| u16::try_from(idx).ok()).flatten()
                };
                let op = match instr {
                    Instruction::Nat { dst, value } => {
                        if let (Some(dst), Ok(v32)) = (reg_ok(*dst), u32::try_from(*value)) {
                            FastOp::NatSmall { dst, value: v32 }
                        } else {
                            FastOp::Slow
                        }
                    }
                    Instruction::Copy { dst, src } => {
                        if let (Some(dst), Some(src)) = (reg_ok(*dst), reg_ok(*src)) {
                            FastOp::Copy { dst, src }
                        } else {
                            FastOp::Slow
                        }
                    }
                    Instruction::Move { dst, src } => {
                        if let (Some(dst), Some(src)) = (reg_ok(*dst), reg_ok(*src)) {
                            FastOp::Move { dst, src }
                        } else {
                            FastOp::Slow
                        }
                    }
                    Instruction::Drop { src } => {
                        if let Some(src) = reg_ok(*src) {
                            FastOp::Drop { src }
                        } else {
                            FastOp::Slow
                        }
                    }
                    Instruction::Jump { target } => {
                        let t = target.get();
                        if (t as usize) < func.code.len() {
                            FastOp::Jump { target: t }
                        } else {
                            FastOp::Slow
                        }
                    }
                    Instruction::JumpIfZero {
                        cond,
                        zero,
                        nonzero,
                    } => {
                        let z = zero.get();
                        let nz = nonzero.get();
                        if let Some(cond) = reg_ok(*cond)
                            && (z as usize) < func.code.len()
                            && (nz as usize) < func.code.len()
                        {
                            FastOp::JumpIfZero {
                                cond,
                                zero: z,
                                nonzero: nz,
                            }
                        } else {
                            FastOp::Slow
                        }
                    }
                    Instruction::ScalarTagTest {
                        dst,
                        src,
                        expected_tag,
                    } => {
                        if let (Some(dst), Some(src), Ok(tag32)) =
                            (reg_ok(*dst), reg_ok(*src), u32::try_from(*expected_tag))
                        {
                            FastOp::ScalarTagTest {
                                dst,
                                src,
                                expected_tag: tag32,
                            }
                        } else {
                            FastOp::Slow
                        }
                    }
                    Instruction::CtorTest {
                        dst,
                        src,
                        expected_tag,
                        expected_fields,
                    } => {
                        if let (Some(dst), Some(src)) = (reg_ok(*dst), reg_ok(*src))
                            && *expected_tag <= abi::TAG_MAX_CTOR_TAG
                        {
                            FastOp::CtorTest {
                                dst,
                                src,
                                expected_tag: *expected_tag,
                                expected_fields: *expected_fields,
                            }
                        } else {
                            FastOp::Slow
                        }
                    }
                    Instruction::CtorLayoutTest {
                        dst,
                        src,
                        expected_tag,
                        expected_fields,
                        expected_scalar_bytes,
                    } => {
                        let expected_bytes = (word
                            + usize::from(*expected_fields) * word
                            + usize::from(*expected_scalar_bytes))
                        .div_ceil(word)
                            * word;
                        if let (Some(dst), Some(src), Ok(expected_bytes)) =
                            (reg_ok(*dst), reg_ok(*src), u16::try_from(expected_bytes))
                            && *expected_tag <= abi::TAG_MAX_CTOR_TAG
                        {
                            FastOp::CtorLayoutTest {
                                dst,
                                src,
                                expected_tag: *expected_tag,
                                expected_fields: *expected_fields,
                                expected_bytes,
                            }
                        } else {
                            FastOp::Slow
                        }
                    }
                    Instruction::CtorShapeTest {
                        dst,
                        src,
                        expected_fields,
                        expected_scalar_bytes,
                    } => {
                        let expected_bytes = (word
                            + usize::from(*expected_fields) * word
                            + usize::from(*expected_scalar_bytes))
                        .div_ceil(word)
                            * word;
                        if let (Some(dst), Some(src), Ok(expected_bytes)) =
                            (reg_ok(*dst), reg_ok(*src), u16::try_from(expected_bytes))
                        {
                            FastOp::CtorShapeTest {
                                dst,
                                src,
                                expected_fields: *expected_fields,
                                expected_bytes,
                            }
                        } else {
                            FastOp::Slow
                        }
                    }
                    Instruction::CtorField {
                        dst,
                        src,
                        expected_tag,
                        expected_fields,
                        field,
                    } => {
                        if let (Some(dst), Some(src)) = (reg_ok(*dst), reg_ok(*src))
                            && *expected_tag <= abi::TAG_MAX_CTOR_TAG
                            && *field < *expected_fields
                        {
                            FastOp::CtorField {
                                dst,
                                src,
                                expected_tag: *expected_tag,
                                expected_fields: *expected_fields,
                                field: *field,
                            }
                        } else {
                            FastOp::Slow
                        }
                    }
                    Instruction::CtorFieldDynamic { dst, src, field } => {
                        if let (Some(dst), Some(src)) = (reg_ok(*dst), reg_ok(*src)) {
                            FastOp::CtorFieldDynamic {
                                dst,
                                src,
                                field: *field,
                            }
                        } else {
                            FastOp::Slow
                        }
                    }
                    Instruction::Ctor {
                        dst,
                        tag,
                        fields,
                        scalar_bytes,
                    } => {
                        if let Some(dst) = reg_ok(*dst)
                            && *tag <= abi::TAG_MAX_CTOR_TAG
                            && scalar_bytes.is_empty()
                            && !fields.is_empty()
                            && fields.len() <= 4
                        {
                            let mut packed = [0u16; 4];
                            let mut all_ok = true;
                            for (i, &f) in fields.iter().enumerate() {
                                if let Some(r) = reg_ok(f) {
                                    packed[i] = r;
                                } else {
                                    all_ok = false;
                                    break;
                                }
                            }
                            if all_ok {
                                FastOp::CtorSmall {
                                    dst,
                                    tag: *tag,
                                    arity: fields.len() as u8,
                                    fields: packed,
                                }
                            } else {
                                FastOp::Slow
                            }
                        } else {
                            FastOp::Slow
                        }
                    }
                    Instruction::Intrinsic {
                        dst,
                        row,
                        args,
                        argument_ownership,
                        result_ownership,
                    } => {
                        if args.len() == 2
                            && argument_ownership.len() == 2
                            && let (Some(dst), Some(a), Some(b)) =
                                (reg_ok(*dst), reg_ok(args[0]), reg_ok(args[1]))
                            && let Ok(plan) =
                                resolve_intrinsic_plan(row, argument_ownership, *result_ownership)
                            && let Some(bin_op) = decode_fast_nat_binop(
                                plan.implementation,
                                *result_ownership,
                                max_nat_magnitude_bytes,
                            )
                        {
                            let c0 = argument_ownership[0].consumes();
                            let c1 = argument_ownership[1].consumes();
                            if a == b && c0 && c1 {
                                FastOp::Slow
                            } else {
                                let consume_mask = u8::from(c0) | (u8::from(c1) << 1);
                                FastOp::NatBinOp {
                                    dst,
                                    a,
                                    b,
                                    op: bin_op,
                                    consume_mask,
                                }
                            }
                        } else {
                            FastOp::Slow
                        }
                    }
                    Instruction::Call {
                        dst,
                        function,
                        args,
                        argument_ownership,
                        result_ownership,
                    } => {
                        if let (Some(dst), Some(callee_idx)) = (reg_ok(*dst), lookup_idx(*function))
                            && let Ok(callee_u16) = u16::try_from(callee_idx)
                            && args.len() <= 4
                            && !has_consumed_alias(args, argument_ownership)
                        {
                            let callee = &raw_funcs[callee_idx];
                            if callee.arity as usize == args.len()
                                && callee.parameter_ownership.as_slice()
                                    == argument_ownership.as_slice()
                                && callee.result_ownership == *result_ownership
                            {
                                let mut packed = [0u16; 4];
                                let mut consume_mask = 0u8;
                                let mut all_ok = true;
                                for (i, &arg) in args.iter().enumerate() {
                                    if let Some(r) = reg_ok(arg) {
                                        packed[i] = r;
                                        if argument_ownership[i].consumes() {
                                            consume_mask |= 1u8 << i;
                                        }
                                    } else {
                                        all_ok = false;
                                        break;
                                    }
                                }
                                if all_ok {
                                    FastOp::CallSmall {
                                        dst,
                                        func: callee_u16,
                                        arity: args.len() as u8,
                                        consume_mask,
                                        args: packed,
                                    }
                                } else {
                                    FastOp::Slow
                                }
                            } else {
                                FastOp::Slow
                            }
                        } else {
                            FastOp::Slow
                        }
                    }
                    Instruction::TailCall {
                        function,
                        args,
                        argument_ownership,
                        result_ownership,
                    } => {
                        if let Some(callee_idx) = lookup_idx(*function)
                            && let Ok(callee_u16) = u16::try_from(callee_idx)
                            && args.len() <= 4
                            && !has_consumed_alias(args, argument_ownership)
                        {
                            let callee = &raw_funcs[callee_idx];
                            if callee.arity as usize == args.len()
                                && callee.parameter_ownership.as_slice()
                                    == argument_ownership.as_slice()
                                && callee.result_ownership == *result_ownership
                                && func.result_ownership == callee.result_ownership
                            {
                                let mut packed = [0u16; 4];
                                let mut flags = if callee_idx == caller_idx {
                                    TAIL_SAME_FUNC_FLAG
                                } else {
                                    0
                                };
                                let mut all_ok = true;
                                for (i, &arg) in args.iter().enumerate() {
                                    if let Some(r) = reg_ok(arg) {
                                        packed[i] = r;
                                        if argument_ownership[i].consumes() {
                                            flags |= 1u8 << i;
                                        }
                                    } else {
                                        all_ok = false;
                                        break;
                                    }
                                }
                                if all_ok {
                                    FastOp::TailCallSmall {
                                        func: callee_u16,
                                        arity: args.len() as u8,
                                        flags,
                                        args: packed,
                                    }
                                } else {
                                    FastOp::Slow
                                }
                            } else {
                                FastOp::Slow
                            }
                        } else {
                            FastOp::Slow
                        }
                    }
                    Instruction::Return { src } => {
                        if let Some(src) = reg_ok(*src) {
                            FastOp::Return { src, result_kind }
                        } else {
                            FastOp::Slow
                        }
                    }
                    _ => FastOp::Slow,
                };
                code.push(op);
            }

            // Intra-block Perceus FBIP `ResetCtor` / `ReuseCtorSmall` pass.
            let extra_slots = apply_intra_block_fbip(&func.code, &mut code, base_regs);
            functions.push(FastFunction {
                id: func.id,
                base_regs,
                fast_regs: base_regs + extra_slots,
                code,
            });
        }

        Self {
            functions,
            dense_ids,
            sparse_map,
        }
    }

    #[inline(always)]
    pub(super) fn function_index(&self, id: FunctionId) -> Option<usize> {
        if self.dense_ids {
            let idx = id.get() as usize;
            (idx < self.functions.len()).then_some(idx)
        } else {
            self.sparse_map.get(&id).copied()
        }
    }

    #[inline(always)]
    pub(super) fn is_fast_op(&self, id: FunctionId, pc: usize) -> bool {
        self.function_index(id)
            .and_then(|idx| self.functions[idx].code.get(pc))
            .is_some_and(|op| !matches!(op, FastOp::Slow))
    }
}

/// Pair proven intra-block `Drop { src }` (of a constructor-shaped register)
/// with a subsequent `CtorSmall { arity, .. }` of identical object-slot count
/// inside the same straight-line basic block — including across recursive
/// `CallSmall` instructions (e.g., `List.map` resetting the `cons` cell BEFORE
/// recursing on `tail`, so `rc(tail)` drops from 2 to 1 and every cell in the
/// spine is recycled in place!).
fn apply_intra_block_fbip(raw: &[Instruction], code: &mut [FastOp], base_regs: usize) -> usize {
    let n = code.len();
    if n < 2 {
        return 0;
    }
    let mut is_block_start = vec![false; n];
    is_block_start[0] = true;
    for (pc, instr) in raw.iter().enumerate() {
        match instr {
            Instruction::Jump { target } => {
                if let Some(slot) = is_block_start.get_mut(target.get() as usize) {
                    *slot = true;
                }
                if pc + 1 < n {
                    is_block_start[pc + 1] = true;
                }
            }
            Instruction::JumpIfZero { zero, nonzero, .. } => {
                if let Some(slot) = is_block_start.get_mut(zero.get() as usize) {
                    *slot = true;
                }
                if let Some(slot) = is_block_start.get_mut(nonzero.get() as usize) {
                    *slot = true;
                }
                if pc + 1 < n {
                    is_block_start[pc + 1] = true;
                }
            }
            Instruction::Return { .. }
            | Instruction::TailCall { .. }
            | Instruction::TailApply { .. }
            | Instruction::Panic { .. }
                if pc + 1 < n =>
            {
                is_block_start[pc + 1] = true;
            }
            _ => {}
        }
    }

    // Function-wide ctor-arity hints from CtorTest / CtorLayoutTest /
    // CtorShapeTest / CtorField / CtorSmall so basic blocks separated from
    // their tag test still recognize candidate constructor registers.
    // Runtime safety is always enforced by `try_reset_ctor(num_objs, 0)`.
    let mut fn_ctor_arity: HashMap<u16, u8> = HashMap::new();
    for op in code.iter() {
        match *op {
            FastOp::CtorTest {
                src,
                expected_fields,
                ..
            }
            | FastOp::CtorLayoutTest {
                src,
                expected_fields,
                ..
            }
            | FastOp::CtorShapeTest {
                src,
                expected_fields,
                ..
            }
            | FastOp::CtorField {
                src,
                expected_fields,
                ..
            } if (1..=4).contains(&expected_fields) => {
                fn_ctor_arity.entry(src).or_insert(expected_fields as u8);
            }
            FastOp::CtorSmall { dst, arity, .. } => {
                fn_ctor_arity.entry(dst).or_insert(arity);
            }
            _ => {}
        }
    }

    let mut next_extra_slot = base_regs;
    let mut pc = 0usize;
    while pc < n {
        let block_start = pc;
        let mut block_end = pc + 1;
        while block_end < n && !is_block_start[block_end] {
            block_end += 1;
        }
        // Within `block_start..block_end`:
        // 1. Seed with function-wide hints, refined by intra-block defs/uses.
        // 2. When a `Drop { src }` drops a constructor-shaped register, look
        //    ahead inside this basic block for the first unpaired `CtorSmall`
        //    of matching `arity == k` (1..=4).
        let mut known_ctor_arity: HashMap<u16, u8> = fn_ctor_arity.clone();
        let mut paired_ctors = vec![false; block_end - block_start];

        for cur in block_start..block_end {
            match code[cur] {
                FastOp::CtorField {
                    dst,
                    src,
                    expected_fields,
                    ..
                } => {
                    if dst != src && (1..=4).contains(&expected_fields) {
                        known_ctor_arity.insert(src, expected_fields as u8);
                    }
                    known_ctor_arity.remove(&dst);
                }
                FastOp::CtorSmall { dst, arity, .. } => {
                    known_ctor_arity.insert(dst, arity);
                }
                FastOp::Move { dst, src } => {
                    if let Some(arity) = known_ctor_arity.remove(&src) {
                        known_ctor_arity.insert(dst, arity);
                    } else {
                        known_ctor_arity.remove(&dst);
                    }
                }
                FastOp::Copy { dst, src } => {
                    if let Some(&arity) = known_ctor_arity.get(&src) {
                        known_ctor_arity.insert(dst, arity);
                    } else {
                        known_ctor_arity.remove(&dst);
                    }
                }
                FastOp::NatSmall { dst, .. }
                | FastOp::ScalarTagTest { dst, .. }
                | FastOp::CtorTest { dst, .. }
                | FastOp::CtorLayoutTest { dst, .. }
                | FastOp::CtorShapeTest { dst, .. }
                | FastOp::CtorFieldDynamic { dst, .. }
                | FastOp::NatBinOp { dst, .. }
                | FastOp::CallSmall { dst, .. } => {
                    known_ctor_arity.remove(&dst);
                }
                FastOp::Drop { src } => {
                    let Some(dead_arity) = known_ctor_arity.remove(&src) else {
                        continue;
                    };
                    let Ok(reuse_slot) = u16::try_from(next_extra_slot) else {
                        continue;
                    };
                    // Find the earliest unpaired matching `CtorSmall` in this basic block.
                    let mut target_pc = None;
                    for probe in (cur + 1)..block_end {
                        if paired_ctors[probe - block_start] {
                            continue;
                        }
                        if matches!(code[probe], FastOp::CtorSmall { arity, .. } if arity == dead_arity)
                        {
                            target_pc = Some(probe);
                            break;
                        }
                    }
                    if let Some(ctor_pc) = target_pc
                        && let FastOp::CtorSmall {
                            dst,
                            tag,
                            arity,
                            fields,
                        } = code[ctor_pc]
                    {
                        code[cur] = FastOp::ResetCtor {
                            src,
                            slot: reuse_slot,
                            num_objs: dead_arity,
                        };
                        code[ctor_pc] = FastOp::ReuseCtorSmall {
                            dst,
                            slot: reuse_slot,
                            tag,
                            arity,
                            fields,
                        };
                        paired_ctors[ctor_pc - block_start] = true;
                        next_extra_slot += 1;
                    }
                }
                _ => {}
            }
        }
        pc = block_end;
    }

    next_extra_slot - base_regs
}

#[inline(always)]
fn eval_fast_nat_binop(op: FastNatBinOp, av: usize, bv: usize) -> Option<usize> {
    match op {
        FastNatBinOp::Add => {
            let sum = av + bv;
            (sum <= MAX_SMALL_NAT_USIZE).then_some(sum)
        }
        FastNatBinOp::Sub => Some(av.saturating_sub(bv)),
        FastNatBinOp::Mul => {
            let prod = av.checked_mul(bv)?;
            (prod <= MAX_SMALL_NAT_USIZE).then_some(prod)
        }
        FastNatBinOp::Div => Some(av.checked_div(bv).unwrap_or(0)),
        FastNatBinOp::Mod => Some(if bv == 0 { av } else { av % bv }),
        FastNatBinOp::Land => Some(av & bv),
        FastNatBinOp::Lor => Some(av | bv),
        FastNatBinOp::Xor => Some(av ^ bv),
        FastNatBinOp::Beq => Some(usize::from(av == bv)),
        FastNatBinOp::Ble => Some(usize::from(av <= bv)),
        FastNatBinOp::Lt => Some(usize::from(av < bv)),
        FastNatBinOp::StrictAnd => (av <= 1 && bv <= 1).then_some(av & bv),
        FastNatBinOp::StrictOr => (av <= 1 && bv <= 1).then_some(av | bv),
        FastNatBinOp::UInt8Add => {
            (av <= 0xFF && bv <= 0xFF).then(|| usize::from((av as u8).wrapping_add(bv as u8)))
        }
        FastNatBinOp::UInt8Sub => {
            (av <= 0xFF && bv <= 0xFF).then(|| usize::from((av as u8).wrapping_sub(bv as u8)))
        }
        FastNatBinOp::UInt8Mul => {
            (av <= 0xFF && bv <= 0xFF).then(|| usize::from((av as u8).wrapping_mul(bv as u8)))
        }
        FastNatBinOp::UInt8DecEq => (av <= 0xFF && bv <= 0xFF).then(|| usize::from(av == bv)),
        FastNatBinOp::UInt8DecLe => (av <= 0xFF && bv <= 0xFF).then(|| usize::from(av <= bv)),
        FastNatBinOp::UInt8DecLt => (av <= 0xFF && bv <= 0xFF).then(|| usize::from(av < bv)),
        FastNatBinOp::UInt32Add => (av <= u32::MAX as usize && bv <= u32::MAX as usize)
            .then(|| (av as u32).wrapping_add(bv as u32) as usize),
        FastNatBinOp::UInt32Sub => (av <= u32::MAX as usize && bv <= u32::MAX as usize)
            .then(|| (av as u32).wrapping_sub(bv as u32) as usize),
        FastNatBinOp::UInt32Mul => (av <= u32::MAX as usize && bv <= u32::MAX as usize)
            .then(|| (av as u32).wrapping_mul(bv as u32) as usize),
    }
}

/// Flush all active fast frames back onto the canonical `stack` (oldest first),
/// clearing every slot of `reg_stack` (including private FBIP reuse shells).
#[expect(
    clippy::too_many_arguments,
    reason = "the current frame lives in the loop's locals, which are passed as they are"
)]
fn flush_fast_frames(
    fast: &FastProgram,
    state: &mut FastState,
    stack: &mut Vec<Frame>,
    register_pool: &mut Vec<Vec<Option<Obj>>>,
    mut top_return_to: Option<ReturnTo>,
    cur_fn_idx: usize,
    cur_pc: usize,
    cur_base: usize,
) {
    let mut push_one = |fn_idx: usize, pc: usize, base: usize, return_to: Option<ReturnTo>| {
        let f = &fast.functions[fn_idx];
        let mut regs = register_pool
            .pop()
            .unwrap_or_else(|| Vec::with_capacity(f.base_regs));
        regs.clear();
        regs.reserve(f.base_regs);
        for slot in &mut state.reg_stack[base..base + f.base_regs] {
            regs.push(slot.take());
        }
        // Drop any private FBIP reuse shells cleanly so nothing leaks.
        for slot in &mut state.reg_stack[base + f.base_regs..base + f.fast_regs] {
            *slot = None;
        }
        stack.push(Frame {
            function: f.id,
            pc,
            registers: regs,
            return_to,
            pending_tail_return: None,
        });
    };

    let caller_count = state.call_stack.len();
    for i in 0..caller_count {
        let caller = &state.call_stack[i];
        let ret = if i == 0 {
            top_return_to.take()
        } else {
            Some(ReturnTo::Store(state.call_stack[i - 1].ret_dst))
        };
        push_one(caller.fn_idx, caller.pc, caller.base, ret);
    }
    let cur_ret = if caller_count == 0 {
        top_return_to.take()
    } else {
        Some(ReturnTo::Store(state.call_stack[caller_count - 1].ret_dst))
    };
    push_one(cur_fn_idx, cur_pc, cur_base, cur_ret);
    state.call_stack.clear();
}

/// Drop all live handles in `reg_stack` when exiting with an error/stop.
fn clear_fast_state(fast: &FastProgram, state: &mut FastState, cur_fn_idx: usize, cur_base: usize) {
    let cur_end = cur_base + fast.functions[cur_fn_idx].fast_regs;
    if cur_end <= state.reg_stack.len() {
        for slot in &mut state.reg_stack[cur_base..cur_end] {
            *slot = None;
        }
    }
    for caller in state.call_stack.drain(..) {
        let end = caller.base + fast.functions[caller.fn_idx].fast_regs;
        if end <= state.reg_stack.len() {
            for slot in &mut state.reg_stack[caller.base..end] {
                *slot = None;
            }
        }
    }
}

/// Execute as many compact [`FastOp`] steps as possible starting from the top
/// frame of `stack`, returning cleanly to canonical [`super::run`] on any slow
/// opcode, dynamic fallback, or terminal completion.
pub(super) fn run_fast_segment(
    fast: &FastProgram,
    state: &mut FastState,
    stack: &mut Vec<Frame>,
    register_pool: &mut Vec<Vec<Option<Obj>>>,
    steps: &mut u64,
    peak_stack_depth: &mut u64,
    limits: ExecutionLimits,
) -> FastOutcome {
    let Some(mut top) = stack.pop() else {
        return FastOutcome::FallbackToSlow;
    };
    let Some(mut cur_fn_idx) = fast.function_index(top.function) else {
        stack.push(top);
        return FastOutcome::FallbackToSlow;
    };
    let mut pc = top.pc;
    let mut top_return_to = top.return_to.take();
    let base_depth = stack.len() as u64;

    // Seed `reg_stack[0..fast_regs]` from `top.registers` and recycle the Vec.
    let mut base = 0usize;
    let init_fast_regs = fast.functions[cur_fn_idx].fast_regs;
    if state.reg_stack.len() < init_fast_regs {
        state.reg_stack.resize_with(init_fast_regs, || None);
    }
    for (dst_slot, src_slot) in state.reg_stack[..top.registers.len()]
        .iter_mut()
        .zip(top.registers.iter_mut())
    {
        *dst_slot = src_slot.take();
    }
    for extra in &mut state.reg_stack[top.registers.len()..init_fast_regs] {
        *extra = None;
    }
    recycle_registers(register_pool, top.registers);
    state.call_stack.clear();

    let mut cur_code: &[FastOp] = &fast.functions[cur_fn_idx].code;
    let mut cur_fast_regs: usize = fast.functions[cur_fn_idx].fast_regs;
    let mut local_steps = *steps;
    let mut local_peak = *peak_stack_depth;
    let mut fbip_reuses = 0u64;
    let max_steps = limits.max_steps;
    let max_stack_depth = limits.max_stack_depth;

    macro_rules! fallback {
        () => {{
            *steps = local_steps;
            *peak_stack_depth = local_peak;
            if fbip_reuses > 0 {
                record_fbip_reuses(fbip_reuses);
            }
            flush_fast_frames(
                fast,
                state,
                stack,
                register_pool,
                top_return_to,
                cur_fn_idx,
                pc,
                base,
            );
            return FastOutcome::FallbackToSlow;
        }};
    }

    macro_rules! charge_step {
        () => {{
            let Some(next) = local_steps.checked_add(1) else {
                *steps = local_steps;
                *peak_stack_depth = local_peak;
                if fbip_reuses > 0 {
                    record_fbip_reuses(fbip_reuses);
                }
                clear_fast_state(fast, state, cur_fn_idx, base);
                return FastOutcome::Stop(Stop::InternalFault(InternalFault::new(
                    "FLBC-RESOURCE-ACCOUNTING",
                    "step counter overflowed",
                )));
            };
            if next > max_steps {
                *steps = local_steps;
                *peak_stack_depth = local_peak;
                if fbip_reuses > 0 {
                    record_fbip_reuses(fbip_reuses);
                }
                let location = StepLocation {
                    function: fast.functions[cur_fn_idx].id,
                    pc,
                };
                clear_fast_state(fast, state, cur_fn_idx, base);
                return FastOutcome::Stop(execution_steps_exhausted(
                    max_steps,
                    next,
                    &location.to_string(),
                ));
            }
            next
        }};
    }

    loop {
        let Some(&op) = cur_code.get(pc) else {
            fallback!();
        };

        match op {
            FastOp::Slow => fallback!(),
            FastOp::NatSmall { dst, value } => {
                let observed_steps = charge_step!();
                state.reg_stack[base + usize::from(dst)] = Some(Obj::mk_nat(value as usize));
                local_steps = observed_steps;
                pc += 1;
            }
            FastOp::Copy { dst, src } => {
                let observed_steps = charge_step!();
                let Some(ref val) = state.reg_stack[base + usize::from(src)] else {
                    fallback!();
                };
                let cloned = val.clone_ref();
                state.reg_stack[base + usize::from(dst)] = Some(cloned);
                local_steps = observed_steps;
                pc += 1;
            }
            FastOp::Move { dst, src } => {
                let observed_steps = charge_step!();
                if dst != src {
                    let Some(val) = state.reg_stack[base + usize::from(src)].take() else {
                        fallback!();
                    };
                    state.reg_stack[base + usize::from(dst)] = Some(val);
                }
                local_steps = observed_steps;
                pc += 1;
            }
            FastOp::Drop { src } => {
                let observed_steps = charge_step!();
                let Some(val) = state.reg_stack[base + usize::from(src)].take() else {
                    fallback!();
                };
                drop(val);
                local_steps = observed_steps;
                pc += 1;
            }
            FastOp::ResetCtor {
                src,
                slot,
                num_objs,
            } => {
                let observed_steps = charge_step!();
                let Some(val) = state.reg_stack[base + usize::from(src)].take() else {
                    fallback!();
                };
                state.reg_stack[base + usize::from(slot)] = val.try_reset_ctor(num_objs, 0);
                local_steps = observed_steps;
                pc += 1;
            }
            FastOp::Jump { target } => {
                let observed_steps = charge_step!();
                local_steps = observed_steps;
                pc = target as usize;
            }
            FastOp::JumpIfZero {
                cond,
                zero,
                nonzero,
            } => {
                let observed_steps = charge_step!();
                let Some(ref val) = state.reg_stack[base + usize::from(cond)] else {
                    fallback!();
                };
                if !val.is_scalar() {
                    fallback!();
                }
                let is_zero = val.unbox() == 0;
                local_steps = observed_steps;
                pc = if is_zero {
                    zero as usize
                } else {
                    nonzero as usize
                };
            }
            FastOp::ScalarTagTest {
                dst,
                src,
                expected_tag,
            } => {
                let observed_steps = charge_step!();
                let Some(ref val) = state.reg_stack[base + usize::from(src)] else {
                    fallback!();
                };
                let matches = val.is_scalar() && val.unbox() == expected_tag as usize;
                state.reg_stack[base + usize::from(dst)] = Some(Obj::mk_nat(usize::from(matches)));
                local_steps = observed_steps;
                pc += 1;
            }
            FastOp::CtorTest {
                dst,
                src,
                expected_tag,
                expected_fields,
            } => {
                let observed_steps = charge_step!();
                let Some(ref val) = state.reg_stack[base + usize::from(src)] else {
                    fallback!();
                };
                let matches = if val.is_scalar() {
                    false
                } else {
                    let h = val.header();
                    h.tag == expected_tag && u16::from(h.other) == expected_fields
                };
                state.reg_stack[base + usize::from(dst)] = Some(Obj::mk_nat(usize::from(matches)));
                local_steps = observed_steps;
                pc += 1;
            }
            FastOp::CtorLayoutTest {
                dst,
                src,
                expected_tag,
                expected_fields,
                expected_bytes,
            } => {
                let observed_steps = charge_step!();
                let Some(ref val) = state.reg_stack[base + usize::from(src)] else {
                    fallback!();
                };
                let matches = if val.is_scalar() {
                    false
                } else {
                    let h = val.header();
                    h.tag == expected_tag
                        && u16::from(h.other) == expected_fields
                        && val.byte_size() == usize::from(expected_bytes)
                };
                state.reg_stack[base + usize::from(dst)] = Some(Obj::mk_nat(usize::from(matches)));
                local_steps = observed_steps;
                pc += 1;
            }
            FastOp::CtorShapeTest {
                dst,
                src,
                expected_fields,
                expected_bytes,
            } => {
                let observed_steps = charge_step!();
                let Some(ref val) = state.reg_stack[base + usize::from(src)] else {
                    fallback!();
                };
                let matches = if val.is_scalar() {
                    false
                } else {
                    let h = val.header();
                    h.tag <= abi::TAG_MAX_CTOR_TAG
                        && u16::from(h.other) == expected_fields
                        && val.byte_size() == usize::from(expected_bytes)
                };
                state.reg_stack[base + usize::from(dst)] = Some(Obj::mk_nat(usize::from(matches)));
                local_steps = observed_steps;
                pc += 1;
            }
            FastOp::CtorField {
                dst,
                src,
                expected_tag,
                expected_fields,
                field,
            } => {
                let observed_steps = charge_step!();
                let Some(ref val) = state.reg_stack[base + usize::from(src)] else {
                    fallback!();
                };
                let Some(child) = val.ctor_checked_field(expected_tag, expected_fields, field)
                else {
                    fallback!();
                };
                state.reg_stack[base + usize::from(dst)] = Some(child);
                local_steps = observed_steps;
                pc += 1;
            }
            FastOp::CtorFieldDynamic { dst, src, field } => {
                let observed_steps = charge_step!();
                let Some(ref val) = state.reg_stack[base + usize::from(src)] else {
                    fallback!();
                };
                let Some(child) = val.try_ctor_child(usize::from(field)) else {
                    fallback!();
                };
                state.reg_stack[base + usize::from(dst)] = Some(child);
                local_steps = observed_steps;
                pc += 1;
            }
            FastOp::CtorSmall {
                dst,
                tag,
                arity,
                fields,
            } => {
                let observed_steps = charge_step!();
                let ctor = if arity == 2 {
                    let (Some(a), Some(b)) = (
                        &state.reg_stack[base + usize::from(fields[0])],
                        &state.reg_stack[base + usize::from(fields[1])],
                    ) else {
                        fallback!();
                    };
                    let mut children = [Some(a.clone_ref()), Some(b.clone_ref())];
                    Obj::mk_ctor_inline(tag, &mut children, &[])
                } else {
                    let arity_usize = usize::from(arity);
                    let mut children: [Option<Obj>; 4] = [const { None }; 4];
                    for i in 0..arity_usize {
                        let Some(ref val) = state.reg_stack[base + usize::from(fields[i])] else {
                            fallback!();
                        };
                        children[i] = Some(val.clone_ref());
                    }
                    Obj::mk_ctor_inline(tag, &mut children[..arity_usize], &[])
                };
                state.reg_stack[base + usize::from(dst)] = Some(ctor);
                local_steps = observed_steps;
                pc += 1;
            }
            FastOp::ReuseCtorSmall {
                dst,
                slot,
                tag,
                arity,
                fields,
            } => {
                let observed_steps = charge_step!();
                let (ctor, reused) = if arity == 2 {
                    let (Some(a), Some(b)) = (
                        &state.reg_stack[base + usize::from(fields[0])],
                        &state.reg_stack[base + usize::from(fields[1])],
                    ) else {
                        fallback!();
                    };
                    let mut children = [Some(a.clone_ref()), Some(b.clone_ref())];
                    let shell = state.reg_stack[base + usize::from(slot)].take();
                    Obj::reuse_or_mk_ctor_inline(shell, tag, &mut children, &[])
                } else {
                    let arity_usize = usize::from(arity);
                    let mut children: [Option<Obj>; 4] = [const { None }; 4];
                    for i in 0..arity_usize {
                        let Some(ref val) = state.reg_stack[base + usize::from(fields[i])] else {
                            fallback!();
                        };
                        children[i] = Some(val.clone_ref());
                    }
                    let shell = state.reg_stack[base + usize::from(slot)].take();
                    Obj::reuse_or_mk_ctor_inline(shell, tag, &mut children[..arity_usize], &[])
                };
                if reused {
                    fbip_reuses += 1;
                }
                state.reg_stack[base + usize::from(dst)] = Some(ctor);
                local_steps = observed_steps;
                pc += 1;
            }
            FastOp::NatBinOp {
                dst,
                a,
                b,
                op: bin_op,
                consume_mask,
            } => {
                let observed_steps = charge_step!();
                let idx_a = base + usize::from(a);
                let idx_b = base + usize::from(b);
                let (Some(va), Some(vb)) = (&state.reg_stack[idx_a], &state.reg_stack[idx_b])
                else {
                    fallback!();
                };
                if !va.is_scalar() || !vb.is_scalar() {
                    fallback!();
                }
                let Some(res) = eval_fast_nat_binop(bin_op, va.unbox(), vb.unbox()) else {
                    fallback!();
                };
                if consume_mask & 1 != 0 {
                    state.reg_stack[idx_a] = None;
                }
                if consume_mask & 2 != 0 {
                    state.reg_stack[idx_b] = None;
                }
                state.reg_stack[base + usize::from(dst)] = Some(Obj::mk_nat(res));
                local_steps = observed_steps;
                pc += 1;
            }
            FastOp::CallSmall {
                dst,
                func,
                arity,
                consume_mask,
                args,
            } => {
                let observed_steps = charge_step!();
                let next_depth = base_depth + (state.call_stack.len() as u64) + 2;
                if next_depth > max_stack_depth {
                    *steps = observed_steps;
                    *peak_stack_depth = local_peak;
                    if fbip_reuses > 0 {
                        record_fbip_reuses(fbip_reuses);
                    }
                    let location = StepLocation {
                        function: fast.functions[cur_fn_idx].id,
                        pc,
                    };
                    clear_fast_state(fast, state, cur_fn_idx, base);
                    return FastOutcome::Stop(stack_exhausted(
                        max_stack_depth,
                        next_depth,
                        &location.to_string(),
                    ));
                }
                let callee_idx = usize::from(func);
                let next_base = base + cur_fast_regs;
                let callee = &fast.functions[callee_idx];
                let needed_len = next_base + callee.fast_regs;
                if state.reg_stack.len() < needed_len {
                    state.reg_stack.resize_with(needed_len, || None);
                }
                if arity == 1 {
                    let s0 = base + usize::from(args[0]);
                    if state.reg_stack[s0].is_none() {
                        fallback!();
                    }
                    state.reg_stack[next_base] = if (consume_mask & 1) != 0 {
                        state.reg_stack[s0].take()
                    } else {
                        state.reg_stack[s0].as_ref().map(Obj::clone_ref)
                    };
                } else if arity == 2 {
                    let s0 = base + usize::from(args[0]);
                    let s1 = base + usize::from(args[1]);
                    if state.reg_stack[s0].is_none() || state.reg_stack[s1].is_none() {
                        fallback!();
                    }
                    state.reg_stack[next_base] = if (consume_mask & 1) != 0 {
                        state.reg_stack[s0].take()
                    } else {
                        state.reg_stack[s0].as_ref().map(Obj::clone_ref)
                    };
                    state.reg_stack[next_base + 1] = if (consume_mask & 2) != 0 {
                        state.reg_stack[s1].take()
                    } else {
                        state.reg_stack[s1].as_ref().map(Obj::clone_ref)
                    };
                } else {
                    let arity_usize = usize::from(arity);
                    for &arg in &args[..arity_usize] {
                        if state.reg_stack[base + usize::from(arg)].is_none() {
                            fallback!();
                        }
                    }
                    for i in 0..arity_usize {
                        let src_idx = base + usize::from(args[i]);
                        let val = if (consume_mask >> i) & 1 != 0 {
                            state.reg_stack[src_idx].take()
                        } else {
                            state.reg_stack[src_idx].as_ref().map(Obj::clone_ref)
                        };
                        state.reg_stack[next_base + i] = val;
                    }
                }
                state.call_stack.push(FastFrame {
                    fn_idx: cur_fn_idx,
                    pc: pc + 1,
                    base,
                    ret_dst: Register::new(dst),
                });
                local_steps = observed_steps;
                if next_depth > local_peak {
                    local_peak = next_depth;
                }
                cur_fn_idx = callee_idx;
                cur_code = &callee.code;
                cur_fast_regs = callee.fast_regs;
                base = next_base;
                pc = 0;
            }
            FastOp::TailCallSmall {
                func,
                arity,
                flags,
                args,
            } => {
                let observed_steps = charge_step!();
                let same_func = (flags & TAIL_SAME_FUNC_FLAG) != 0;
                if same_func && arity == 2 {
                    let s0 = base + usize::from(args[0]);
                    let s1 = base + usize::from(args[1]);
                    if state.reg_stack[s0].is_none() || state.reg_stack[s1].is_none() {
                        fallback!();
                    }
                    let v0 = if (flags & 1) != 0 {
                        state.reg_stack[s0].take()
                    } else {
                        state.reg_stack[s0].as_ref().map(Obj::clone_ref)
                    };
                    let v1 = if (flags & 2) != 0 {
                        state.reg_stack[s1].take()
                    } else {
                        state.reg_stack[s1].as_ref().map(Obj::clone_ref)
                    };
                    state.reg_stack[base] = v0;
                    state.reg_stack[base + 1] = v1;
                    for slot in &mut state.reg_stack[base + 2..base + cur_fast_regs] {
                        if slot.is_some() {
                            *slot = None;
                        }
                    }
                } else if same_func && arity == 1 {
                    let s0 = base + usize::from(args[0]);
                    if state.reg_stack[s0].is_none() {
                        fallback!();
                    }
                    let v0 = if (flags & 1) != 0 {
                        state.reg_stack[s0].take()
                    } else {
                        state.reg_stack[s0].as_ref().map(Obj::clone_ref)
                    };
                    state.reg_stack[base] = v0;
                    for slot in &mut state.reg_stack[base + 1..base + cur_fast_regs] {
                        if slot.is_some() {
                            *slot = None;
                        }
                    }
                } else {
                    let arity_usize = usize::from(arity);
                    for &arg in &args[..arity_usize] {
                        if state.reg_stack[base + usize::from(arg)].is_none() {
                            fallback!();
                        }
                    }
                    let mut incoming: [Option<Obj>; 4] = [const { None }; 4];
                    for i in 0..arity_usize {
                        let src_idx = base + usize::from(args[i]);
                        incoming[i] = if (flags >> i) & 1 != 0 {
                            state.reg_stack[src_idx].take()
                        } else {
                            state.reg_stack[src_idx].as_ref().map(Obj::clone_ref)
                        };
                    }
                    if same_func {
                        for i in 0..arity_usize {
                            state.reg_stack[base + i] = incoming[i].take();
                        }
                        for slot in &mut state.reg_stack[base + arity_usize..base + cur_fast_regs] {
                            if slot.is_some() {
                                *slot = None;
                            }
                        }
                    } else {
                        let callee_idx = usize::from(func);
                        let callee = &fast.functions[callee_idx];
                        let old_regs = cur_fast_regs;
                        let new_regs = callee.fast_regs;
                        let needed = base + new_regs;
                        if state.reg_stack.len() < needed {
                            state.reg_stack.resize_with(needed, || None);
                        }
                        let clear_end = base + old_regs.max(new_regs);
                        for slot in &mut state.reg_stack[base..clear_end] {
                            if slot.is_some() {
                                *slot = None;
                            }
                        }
                        for i in 0..arity_usize {
                            state.reg_stack[base + i] = incoming[i].take();
                        }
                        cur_fn_idx = callee_idx;
                        cur_code = &callee.code;
                        cur_fast_regs = new_regs;
                    }
                }
                local_steps = observed_steps;
                pc = 0;
            }
            FastOp::Return { src, result_kind } => {
                if state.call_stack.is_empty()
                    && !matches!(top_return_to, None | Some(ReturnTo::Store(_)))
                {
                    fallback!();
                }
                let observed_steps = charge_step!();
                let Some(ref val_ref) = state.reg_stack[base + usize::from(src)] else {
                    fallback!();
                };
                if !result_kind.matches(val_ref) {
                    fallback!();
                }
                let value = state.reg_stack[base + usize::from(src)]
                    .take()
                    .expect("checked occupied return slot");
                // Clear all remaining registers in the returning frame (including
                // private FBIP reuse shells) so `reg_stack` stays clean for reuse.
                let frame_end = base + cur_fast_regs;
                for slot in &mut state.reg_stack[base..frame_end] {
                    if slot.is_some() {
                        *slot = None;
                    }
                }
                local_steps = observed_steps;
                if let Some(caller) = state.call_stack.pop() {
                    state.reg_stack[caller.base + caller.ret_dst.index()] = Some(value);
                    let caller_fn = &fast.functions[caller.fn_idx];
                    cur_fn_idx = caller.fn_idx;
                    cur_code = &caller_fn.code;
                    cur_fast_regs = caller_fn.fast_regs;
                    base = caller.base;
                    pc = caller.pc;
                } else {
                    *steps = local_steps;
                    *peak_stack_depth = local_peak;
                    if fbip_reuses > 0 {
                        record_fbip_reuses(fbip_reuses);
                    }
                    match top_return_to.take() {
                        None => {
                            if !stack.is_empty() {
                                return FastOutcome::Stop(Stop::InternalFault(InternalFault::new(
                                    "FLBC-FRAME-RETURN",
                                    "non-entry frame has no return action",
                                )));
                            }
                            return FastOutcome::Returned(value);
                        }
                        Some(ReturnTo::Store(destination)) => {
                            let Some(caller_frame) = stack.last_mut() else {
                                return FastOutcome::Stop(Stop::InternalFault(InternalFault::new(
                                    "FLBC-FRAME-RETURN",
                                    "entry frame unexpectedly has a return action",
                                )));
                            };
                            if let Err(err) = set_register(caller_frame, destination, value) {
                                return FastOutcome::Stop(err);
                            }
                            return FastOutcome::Continue;
                        }
                        Some(_) => unreachable!("non-Store top_return_to handled before Return"),
                    }
                }
            }
        }
    }
}
