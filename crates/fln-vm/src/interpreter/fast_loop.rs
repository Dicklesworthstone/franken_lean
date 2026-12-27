//! Compact 16-byte decoded bytecode loop with flat register stack and
//! Perceus FBIP `reset`/`reuse` cell recycling for Golem (plan §11, PG-7;
//! bead `fln-rc1218-bridge-program-gtxv.18`).
//!
//! This module is `#![forbid(unsafe_code)]` (inherited from `fln-vm`). It
//! operates strictly on [`ValidatedProgram`] and Marrow's safe [`Obj`] API,
//! delegating any rare, dynamic, refusal, or stateful continuation opcode back
//! to the canonical interpreter loop in `super::run` with zero divergence in
//! `steps`, `system_polls`, `peak_stack_depth`, G0-6 heartbeats, or `VmExit`.

use super::closure_call::{ClosureCall, ClosureMaker};
use super::native_call::{NativeCall, Unfinished};
use super::wide_call::{self, WideCall};
use super::word_lane::{self, WordProgram};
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
    UInt32DecEq,
    UInt32DecLe,
    UInt32DecLt,
}

/// Compact unary operation on tagged-scalar `Nat` (e.g., `Nat.pred` emitted
/// by every `| k + 1 => ...` pattern match in Lean 4!).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub(super) enum FastNatUnOp {
    Pred,
    Log2,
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
    pub(super) fn matches(self, value: &Obj) -> bool {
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
    NatSmall { dst: u16, value: u64 },
    /// `dst =` a number of one limb that is too large for a tagged scalar.
    NatBig { dst: u16, value: u64 },
    /// `dst = ` the value of the parameterless function with this id (Slow until it has run)
    Constant { dst: u16, index: u32 },
    /// `dst =` a new string with the text of this literal.
    Literal { dst: u16, index: u32 },
    /// `dst = clone(src)`
    Copy { dst: u16, src: u16 },
    /// `dst = move(src)` (no-op when `dst == src`)
    Move { dst: u16, src: u16 },
    /// `drop(src)`
    Drop { src: u16 },
    /// Fused adjacent `Drop { src: a }` + `Drop { src: b }` (charges 2 steps).
    Drop2 { a: u16, b: u16 },
    /// Fused `Drop { src }` + `Jump { target }` (charges 2 steps).
    DropJump { src: u16, target: u32 },
    /// Perceus FBIP `reset`: take `src`, attempt `try_reset_ctor(num_objs, 0)`,
    /// store live exclusive shell (or `None`) into frame-private `slot`.
    ResetCtor { src: u16, slot: u16, num_objs: u8 },
    /// Unconditional branch to `target`.
    Jump { target: u32 },
    /// Conditional branch on zero vs nonzero tagged scalar (delegates non-scalar to Slow).
    JumpIfZero { cond: u16, zero: u32, nonzero: u32 },
    /// Fused `ScalarTagTest` + `JumpIfZero` (writes `dst`, branches directly, charges 2 steps).
    BranchScalarTagEq {
        expected_tag: u8,
        dst: u16,
        src: u16,
        zero: u32,
        nonzero: u32,
    },
    /// Fused `CtorTest` + `JumpIfZero` (writes `dst`, branches directly, charges 2 steps).
    BranchCtorTest {
        expected_tag: u8,
        expected_fields: u8,
        dst: u16,
        src: u16,
        zero: u32,
        nonzero: u32,
    },
    /// Fused `CtorLayoutTest` + `JumpIfZero` (writes `dst`, branches directly, charges 2 steps).
    BranchCtorLayoutTest {
        expected_tag: u8,
        expected_fields: u8,
        expected_bytes: u8,
        dst: u16,
        src: u16,
        zero: u32,
        nonzero: u32,
    },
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
    /// Fused pair of `CtorField` projections on the same `src` with identical header check.
    CtorField2 {
        dst0: u16,
        dst1: u16,
        src: u16,
        expected_tag: u8,
        expected_fields: u8,
        field0: u8,
        field1: u8,
    },
    /// `dst = src.try_ctor_child(field)` (Slow on mismatch)
    CtorFieldDynamic { dst: u16, src: u16, field: u16 },
    /// Zero-field, zero-scalar constructor allocation (`List.nil` / unit-like heap ctor).
    CtorEmpty { dst: u16, tag: u8 },
    /// Zero-Vec small constructor (`1 <= arity <= 4`, `scalar_bytes == []`).
    /// If `drop_after` is `1..=4`, field index `drop_after - 1` is immediately
    /// dropped by `code[pc + 1]` and moved directly (zero inc_ref/dec_ref, 2 steps).
    CtorSmall {
        dst: u16,
        tag: u8,
        arity: u8,
        drop_after: u8,
        fields: [u16; 4],
    },
    /// Perceus FBIP `reuse`: populate `slot` in place or fall back to `mk_ctor_inline`.
    /// `arity_and_drops`: low 3 bits = `arity` (`1..=4`), bits 3..7 = `drop_mask`
    /// (bit `i` set iff `fields[i]` is immediately dropped right after and moved directly).
    ReuseCtorSmall {
        dst: u16,
        slot: u16,
        tag: u8,
        arity_and_drops: u8,
        fields: [u16; 4],
    },
    /// Tagged-scalar binary op; `consume_mask`: bit 0 consumes `a`, bit 1 consumes `b`;
    /// `drop_after_mask`: bit 0 fuses an immediate `Drop a`, bit 1 fuses an immediate `Drop b`.
    /// `arithmetic[site]` answers where a number is no tagged scalar.
    NatBinOp {
        dst: u16,
        a: u16,
        b: u16,
        op: FastNatBinOp,
        consume_mask: u8,
        drop_after_mask: u8,
        site: u32,
    },
    /// Tagged-scalar unary op (`Nat.pred`, `Nat.log2`), with `site` as in `NatBinOp`.
    NatUnOp {
        dst: u16,
        a: u16,
        op: FastNatUnOp,
        consume_a: bool,
        site: u32,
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
    /// Pre-validated direct call `wide[site]`, with more than four arguments.
    CallWide { dst: u16, site: u32 },
    /// Pre-validated tail call `wide[site]`, with more than four arguments.
    TailCallWide { site: u32 },
    /// Make the closure `makers[site]`.
    Closure { dst: u16, site: u32 },
    /// Call the closure `closures[site]` names, if that is an exact call.
    Apply { dst: u16, site: u32 },
    /// As `Apply`, in place of this frame.
    TailApply { site: u32 },
    /// Return `src` with pre-decoded result ownership contract.
    Return {
        src: u16,
        result_kind: FastResultKind,
    },
    /// Perform the native operation `natives[site]` on this frame's registers.
    Native { dst: u16, site: u32 },
    /// Delegate this PC cleanly to canonical slow execution.
    Slow,
}

const _: () = assert!(std::mem::size_of::<FastOp>() <= 16);

const TAIL_SAME_FUNC_FLAG: u8 = 0x80;

pub(super) struct FastFunction {
    pub(super) id: FunctionId,
    pub(super) arity: usize,
    pub(super) parameter_ownership: Box<[ArgumentOwnership]>,
    pub(super) result_ownership: CallableResultOwnership,
    pub(super) base_regs: usize,
    pub(super) fast_regs: usize,
    pub(super) code: Vec<FastOp>,
}

pub(super) struct FastProgram {
    pub(super) functions: Vec<FastFunction>,
    natives: Vec<NativeCall>,
    /// The operations behind `NatBinOp` and `NatUnOp`, each once.
    arithmetic: Vec<NativeCall>,
    wide: Vec<WideCall>,
    makers: Vec<ClosureMaker>,
    closures: Vec<ClosureCall>,
    words: WordProgram,
    /// The string literals, each once.
    literals: Vec<Box<str>>,
    dense_ids: bool,
    sparse_map: HashMap<FunctionId, usize>,
}

/// Reusable scratch buffers for flat register-stack execution across `Slow`
/// transitions, avoiding per-segment heap allocations.
pub(super) struct FastState {
    reg_stack: Vec<Option<Obj>>,
    call_stack: Vec<FastFrame>,
    /// The value of each parameterless function that has run, by function id.
    constants: Vec<Option<Obj>>,
    /// Arguments of a wide tail call between two frames; empty otherwise.
    waiting: Vec<Option<Obj>>,
    machine: word_lane::Machine,
}

impl FastState {
    pub(super) fn new() -> Self {
        Self {
            reg_stack: Vec::new(),
            call_stack: Vec::new(),
            constants: Vec::new(),
            waiting: Vec::new(),
            machine: word_lane::Machine::default(),
        }
    }

    pub(super) fn constant(&self, index: usize) -> Option<Obj> {
        self.constants.get(index)?.as_ref().map(Obj::clone_ref)
    }

    pub(super) fn keep_constant(&mut self, index: usize, value: &Obj) {
        if self.constants.len() <= index {
            self.constants.resize_with(index + 1, || None);
        }
        self.constants[index] = Some(value.clone_ref());
    }
}

struct FastFrame {
    fn_idx: u32,
    pc: u32,
    base: u32,
    ret_dst: u16,
}

const _: () = assert!(std::mem::size_of::<FastFrame>() <= 16);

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
    /// The run is over without an answer: a native operation refused.
    Exit(VmExit),
}

pub(super) fn has_consumed_alias(args: &[Register], ownership: &[ArgumentOwnership]) -> bool {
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
        IntrinsicImplementation::UInt32DecEq if result_ownership == ResultOwnership::Scalar => {
            Some(FastNatBinOp::UInt32DecEq)
        }
        IntrinsicImplementation::UInt32DecLe if result_ownership == ResultOwnership::Scalar => {
            Some(FastNatBinOp::UInt32DecLe)
        }
        IntrinsicImplementation::UInt32DecLt if result_ownership == ResultOwnership::Scalar => {
            Some(FastNatBinOp::UInt32DecLt)
        }
        _ => None,
    }
}

fn decode_fast_nat_unop(
    implementation: IntrinsicImplementation,
    result_ownership: ResultOwnership,
) -> Option<FastNatUnOp> {
    if result_ownership != ResultOwnership::Owned {
        return None;
    }
    match implementation {
        IntrinsicImplementation::NatPred => Some(FastNatUnOp::Pred),
        IntrinsicImplementation::NatLog2 => Some(FastNatUnOp::Log2),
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
        let mut sources = Vec::with_capacity(raw_funcs.len());
        let mut natives = Vec::new();
        let mut arithmetic = Vec::new();
        let mut wide = Vec::new();
        let mut makers = Vec::new();
        let mut closures = Vec::new();
        let mut literals: Vec<Box<str>> = Vec::new();
        let mut literal_places: HashMap<&str, usize> = HashMap::new();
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
                        if let Some(dst) = reg_ok(*dst)
                            && usize::try_from(*value).is_ok()
                        {
                            FastOp::NatSmall { dst, value: *value }
                        } else {
                            FastOp::Slow
                        }
                    }
                    Instruction::NatBig { dst, limbs_le } => match (reg_ok(*dst), &limbs_le[..]) {
                        (Some(dst), &[value]) if max_nat_magnitude_bytes >= 8 => {
                            FastOp::NatBig { dst, value }
                        }
                        _ => FastOp::Slow,
                    },
                    Instruction::String { dst, value } => {
                        let place = *literal_places.entry(value).or_insert_with(|| {
                            literals.push(value.as_str().into());
                            literals.len() - 1
                        });
                        match (reg_ok(*dst), u32::try_from(place)) {
                            (Some(dst), Ok(index)) => FastOp::Literal { dst, index },
                            _ => FastOp::Slow,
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
                            && fields.len() <= 4
                        {
                            if fields.is_empty() {
                                FastOp::CtorEmpty { dst, tag: *tag }
                            } else {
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
                                        drop_after: 0,
                                        fields: packed,
                                    }
                                } else {
                                    FastOp::Slow
                                }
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
                                    drop_after_mask: 0,
                                    site: NativeCall::shared(
                                        &mut arithmetic,
                                        plan,
                                        *result_ownership,
                                    ),
                                }
                            }
                        } else if args.len() == 1
                            && argument_ownership.len() == 1
                            && let (Some(dst), Some(a)) = (reg_ok(*dst), reg_ok(args[0]))
                            && let Ok(plan) =
                                resolve_intrinsic_plan(row, argument_ownership, *result_ownership)
                            && let Some(un_op) =
                                decode_fast_nat_unop(plan.implementation, *result_ownership)
                        {
                            FastOp::NatUnOp {
                                dst,
                                a,
                                op: un_op,
                                consume_a: argument_ownership[0].consumes(),
                                site: NativeCall::shared(&mut arithmetic, plan, *result_ownership),
                            }
                        } else if let Some(dst) = reg_ok(*dst)
                            && let Ok(site) = u32::try_from(natives.len())
                            && let Some(native) = NativeCall::decode(
                                row,
                                args,
                                argument_ownership,
                                *result_ownership,
                                base_regs,
                            )
                        {
                            natives.push(native);
                            FastOp::Native { dst, site }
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
                        if args.is_empty() {
                            reg_ok(*dst).map_or(FastOp::Slow, |dst| FastOp::Constant {
                                dst,
                                index: function.get(),
                            })
                        } else if let (Some(dst), Some(callee_idx)) =
                            (reg_ok(*dst), lookup_idx(*function))
                            && let Ok(callee_u16) = u16::try_from(callee_idx)
                            && !has_consumed_alias(args, argument_ownership)
                        {
                            let callee = &raw_funcs[callee_idx];
                            let agrees = callee.arity as usize == args.len()
                                && callee.parameter_ownership.as_slice()
                                    == argument_ownership.as_slice()
                                && callee.result_ownership == *result_ownership;
                            if agrees && args.len() > 4 {
                                let registers: Option<Vec<u16>> =
                                    args.iter().map(|arg| reg_ok(*arg)).collect();
                                match (registers, u32::try_from(wide.len())) {
                                    (Some(registers), Ok(site)) => {
                                        wide.push(WideCall::call(
                                            callee_idx,
                                            &registers,
                                            argument_ownership,
                                        ));
                                        FastOp::CallWide { dst, site }
                                    }
                                    _ => FastOp::Slow,
                                }
                            } else if agrees {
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
                            && !has_consumed_alias(args, argument_ownership)
                        {
                            let callee = &raw_funcs[callee_idx];
                            let agrees = callee.arity as usize == args.len()
                                && callee.parameter_ownership.as_slice()
                                    == argument_ownership.as_slice()
                                && callee.result_ownership == *result_ownership
                                && func.result_ownership == callee.result_ownership;
                            if agrees && args.len() > 4 {
                                let registers: Option<Vec<u16>> =
                                    args.iter().map(|arg| reg_ok(*arg)).collect();
                                match (registers, u32::try_from(wide.len())) {
                                    (Some(registers), Ok(site)) => {
                                        wide.push(WideCall::tail_call(
                                            callee_idx,
                                            &registers,
                                            callee_idx == caller_idx,
                                        ));
                                        FastOp::TailCallWide { site }
                                    }
                                    _ => FastOp::Slow,
                                }
                            } else if agrees {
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
                    Instruction::Closure {
                        dst,
                        function,
                        captures,
                        capture_ownership,
                    } => {
                        let registers: Option<Vec<u16>> =
                            captures.iter().map(|capture| reg_ok(*capture)).collect();
                        if let (Some(dst), Some(registers), Some(callee), Ok(site)) = (
                            reg_ok(*dst),
                            registers,
                            lookup_idx(*function).map(|index| &raw_funcs[index]),
                            u32::try_from(makers.len()),
                        ) && !has_consumed_alias(captures, capture_ownership)
                            && let Some(maker) = ClosureMaker::decode(
                                *function,
                                callee,
                                &registers,
                                capture_ownership,
                            )
                        {
                            makers.push(maker);
                            FastOp::Closure { dst, site }
                        } else {
                            FastOp::Slow
                        }
                    }
                    Instruction::Apply {
                        closure,
                        args,
                        argument_ownership,
                        result_ownership,
                        ..
                    }
                    | Instruction::TailApply {
                        closure,
                        args,
                        argument_ownership,
                        result_ownership,
                    } => {
                        let registers: Option<Vec<u16>> =
                            args.iter().map(|arg| reg_ok(*arg)).collect();
                        let dst = match instr {
                            Instruction::Apply { dst, .. } => reg_ok(*dst).map(Some),
                            _ => Some(None),
                        };
                        if let (Some(dst), Some(closure), Some(registers), Ok(site)) = (
                            dst,
                            reg_ok(*closure),
                            registers,
                            u32::try_from(closures.len()),
                        ) && argument_ownership.len() == args.len()
                            && !has_consumed_alias(args, argument_ownership)
                        {
                            let make = if dst.is_some() {
                                ClosureCall::call
                            } else {
                                ClosureCall::tail_call
                            };
                            closures.push(make(
                                closure,
                                &registers,
                                argument_ownership,
                                *result_ownership,
                            ));
                            match dst {
                                Some(dst) => FastOp::Apply { dst, site },
                                None => FastOp::TailApply { site },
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

            sources.push(word_lane::Source::is_candidate(&code, base_regs).then(|| {
                word_lane::Source {
                    code: code.clone(),
                    registers: base_regs,
                    arity: usize::from(func.arity),
                }
            }));
            // Intra-block Perceus FBIP `ResetCtor` / `ReuseCtorSmall` pass.
            let extra_slots = apply_intra_block_fbip(&func.code, &mut code, base_regs);
            // Exact-step superinstruction fusion (`ScalarTagTest+JumpIfZero`,
            // `CtorTest+JumpIfZero`, adjacent same-src `CtorField+CtorField`).
            apply_superinstructions(&func.code, &mut code);
            functions.push(FastFunction {
                id: func.id,
                arity: usize::from(func.arity),
                parameter_ownership: func.parameter_ownership.as_slice().into(),
                result_ownership: func.result_ownership,
                base_regs,
                fast_regs: base_regs + extra_slots,
                code,
            });
        }

        let tables = word_lane::Tables {
            natives: &natives,
            wide: &wide,
        };
        let words = WordProgram::of(sources, tables);
        Self {
            functions,
            natives,
            arithmetic,
            wide,
            makers,
            closures,
            words,
            literals,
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

    #[cfg(test)]
    pub(super) fn words(&self) -> &WordProgram {
        &self.words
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
                | FastOp::NatBig { dst, .. }
                | FastOp::Literal { dst, .. }
                | FastOp::ScalarTagTest { dst, .. }
                | FastOp::CtorTest { dst, .. }
                | FastOp::CtorLayoutTest { dst, .. }
                | FastOp::CtorShapeTest { dst, .. }
                | FastOp::CtorFieldDynamic { dst, .. }
                | FastOp::NatBinOp { dst, .. }
                | FastOp::NatUnOp { dst, .. }
                | FastOp::Native { dst, .. }
                | FastOp::CallWide { dst, .. }
                | FastOp::Closure { dst, .. }
                | FastOp::Apply { dst, .. }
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
                            ..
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
                            arity_and_drops: arity,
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

/// Fuse adjacent straight-line fast opcodes into 16-byte superinstructions
/// without altering `code[pc + 1]` (so exact `max_steps` exhaustion and slow
/// fallbacks always land on the exact original instruction and `StepLocation`).
fn apply_superinstructions(raw: &[Instruction], code: &mut [FastOp]) {
    let n = code.len();
    if n < 2 {
        return;
    }
    let mut is_jump_target = vec![false; n];
    for instr in raw {
        match instr {
            Instruction::Jump { target } => {
                if let Some(slot) = is_jump_target.get_mut(target.get() as usize) {
                    *slot = true;
                }
            }
            Instruction::JumpIfZero { zero, nonzero, .. } => {
                if let Some(slot) = is_jump_target.get_mut(zero.get() as usize) {
                    *slot = true;
                }
                if let Some(slot) = is_jump_target.get_mut(nonzero.get() as usize) {
                    *slot = true;
                }
            }
            _ => {}
        }
    }

    let mut pc = 0usize;
    while pc + 1 < n {
        if is_jump_target[pc + 1] {
            pc += 1;
            continue;
        }
        match (code[pc], code[pc + 1]) {
            (
                FastOp::ScalarTagTest {
                    dst,
                    src,
                    expected_tag,
                },
                FastOp::JumpIfZero {
                    cond,
                    zero,
                    nonzero,
                },
            ) if cond == dst && expected_tag <= u32::from(u8::MAX) => {
                code[pc] = FastOp::BranchScalarTagEq {
                    expected_tag: expected_tag as u8,
                    dst,
                    src,
                    zero,
                    nonzero,
                };
                pc += 2;
            }
            (
                FastOp::CtorTest {
                    dst,
                    src,
                    expected_tag,
                    expected_fields,
                },
                FastOp::JumpIfZero {
                    cond,
                    zero,
                    nonzero,
                },
            ) if cond == dst && expected_fields <= u16::from(u8::MAX) => {
                code[pc] = FastOp::BranchCtorTest {
                    expected_tag,
                    expected_fields: expected_fields as u8,
                    dst,
                    src,
                    zero,
                    nonzero,
                };
                pc += 2;
            }
            (
                FastOp::CtorLayoutTest {
                    dst,
                    src,
                    expected_tag,
                    expected_fields,
                    expected_bytes,
                },
                FastOp::JumpIfZero {
                    cond,
                    zero,
                    nonzero,
                },
            ) if cond == dst
                && expected_fields <= u16::from(u8::MAX)
                && expected_bytes <= u16::from(u8::MAX) =>
            {
                code[pc] = FastOp::BranchCtorLayoutTest {
                    expected_tag,
                    expected_fields: expected_fields as u8,
                    expected_bytes: expected_bytes as u8,
                    dst,
                    src,
                    zero,
                    nonzero,
                };
                pc += 2;
            }
            (
                FastOp::CtorSmall {
                    dst,
                    tag,
                    arity,
                    drop_after: 0,
                    fields,
                },
                FastOp::Drop { src },
            ) if src != dst => {
                let arity_usize = usize::from(arity);
                // Safe to move `src` directly into `CtorSmall` iff `src` appears
                // in `fields[..arity]` exactly once (so no other field still needs it).
                let mut found_idx = None;
                let mut count = 0usize;
                for (i, &f) in fields[..arity_usize].iter().enumerate() {
                    if f == src {
                        found_idx = Some(i);
                        count += 1;
                    }
                }
                if count == 1
                    && let Some(idx) = found_idx
                {
                    code[pc] = FastOp::CtorSmall {
                        dst,
                        tag,
                        arity,
                        drop_after: (idx + 1) as u8,
                        fields,
                    };
                    pc += 2;
                } else {
                    pc += 1;
                }
            }
            (
                FastOp::ReuseCtorSmall {
                    dst,
                    slot,
                    tag,
                    arity_and_drops,
                    fields,
                },
                FastOp::Drop { src: d0 },
            ) if (arity_and_drops >> 3) == 0 && d0 != dst && d0 != slot => {
                let arity = arity_and_drops & 0x7;
                let arity_usize = usize::from(arity);
                let unique_field_idx = |reg: u16| -> Option<usize> {
                    let mut found = None;
                    let mut count = 0usize;
                    for (i, &f) in fields[..arity_usize].iter().enumerate() {
                        if f == reg {
                            found = Some(i);
                            count += 1;
                        }
                    }
                    (count == 1).then_some(found).flatten()
                };
                if let Some(i0) = unique_field_idx(d0) {
                    let mut drop_mask = 1u8 << i0;
                    let mut advance = 2usize;
                    if pc + 2 < n
                        && !is_jump_target[pc + 2]
                        && let FastOp::Drop { src: d1 } = code[pc + 2]
                        && d1 != dst
                        && d1 != slot
                        && d1 != d0
                        && let Some(i1) = unique_field_idx(d1)
                    {
                        drop_mask |= 1u8 << i1;
                        advance = 3;
                    }
                    code[pc] = FastOp::ReuseCtorSmall {
                        dst,
                        slot,
                        tag,
                        arity_and_drops: arity | (drop_mask << 3),
                        fields,
                    };
                    pc += advance;
                } else {
                    pc += 1;
                }
            }
            (
                FastOp::NatBinOp {
                    dst,
                    a,
                    b,
                    op,
                    consume_mask,
                    drop_after_mask: 0,
                    site,
                },
                FastOp::Drop { src: d0 },
            ) if d0 != dst => {
                let bit_for = |reg: u16| -> u8 {
                    if reg == a && (consume_mask & 1) == 0 {
                        1
                    } else if reg == b && (consume_mask & 2) == 0 {
                        2
                    } else {
                        0
                    }
                };
                let b0 = bit_for(d0);
                if b0 != 0 {
                    let mut mask = b0;
                    let mut advance = 2usize;
                    if pc + 2 < n
                        && !is_jump_target[pc + 2]
                        && let FastOp::Drop { src: d1 } = code[pc + 2]
                        && d1 != dst
                        && d1 != d0
                    {
                        let b1 = bit_for(d1);
                        if b1 != 0 && (mask & b1) == 0 {
                            mask |= b1;
                            advance = 3;
                        }
                    }
                    code[pc] = FastOp::NatBinOp {
                        dst,
                        a,
                        b,
                        op,
                        consume_mask,
                        drop_after_mask: mask,
                        site,
                    };
                    pc += advance;
                } else {
                    pc += 1;
                }
            }
            (FastOp::Drop { src: a }, FastOp::Drop { src: b }) => {
                code[pc] = FastOp::Drop2 { a, b };
                pc += 2;
            }
            (FastOp::Drop { src }, FastOp::Jump { target }) => {
                code[pc] = FastOp::DropJump { src, target };
                pc += 2;
            }
            (
                FastOp::CtorField {
                    dst: dst0,
                    src: src0,
                    expected_tag: tag0,
                    expected_fields: fields0,
                    field: field0,
                },
                FastOp::CtorField {
                    dst: dst1,
                    src: src1,
                    expected_tag: tag1,
                    expected_fields: fields1,
                    field: field1,
                },
            ) if src0 == src1
                && dst0 != src0
                && tag0 == tag1
                && fields0 == fields1
                && fields0 <= u16::from(u8::MAX)
                && field0 <= u16::from(u8::MAX)
                && field1 <= u16::from(u8::MAX) =>
            {
                code[pc] = FastOp::CtorField2 {
                    dst0,
                    dst1,
                    src: src0,
                    expected_tag: tag0,
                    expected_fields: fields0 as u8,
                    field0: field0 as u8,
                    field1: field1 as u8,
                };
                pc += 2;
            }
            _ => {
                pc += 1;
            }
        }
    }
}

/// The value of a normal number of at most one limb.
#[inline]
fn one_limb(number: &Obj) -> Option<u64> {
    if number.is_scalar() {
        return Some(number.unbox() as u64);
    }
    if value_kind(number) != ValueKind::Mpz {
        return None;
    }
    match number.try_mpz_view()? {
        (_, 1, &[limb]) if limb > MAX_SMALL_NAT_USIZE as u64 => Some(limb),
        _ => None,
    }
}

/// `op` on two numbers of one limb, if it is one on `Nat` and its result has one limb too.
#[inline]
fn eval_one_limb(op: FastNatBinOp, a: u64, b: u64) -> Option<u64> {
    match op {
        FastNatBinOp::Add => a.checked_add(b),
        FastNatBinOp::Sub => Some(a.saturating_sub(b)),
        FastNatBinOp::Mul => a.checked_mul(b),
        FastNatBinOp::Div => Some(a.checked_div(b).unwrap_or(0)),
        FastNatBinOp::Mod => Some(a.checked_rem(b).unwrap_or(a)),
        FastNatBinOp::Land => Some(a & b),
        FastNatBinOp::Lor => Some(a | b),
        FastNatBinOp::Xor => Some(a ^ b),
        FastNatBinOp::Beq => Some(u64::from(a == b)),
        FastNatBinOp::Ble => Some(u64::from(a <= b)),
        FastNatBinOp::Lt => Some(u64::from(a < b)),
        _ => None,
    }
}

#[inline(always)]
pub(super) fn eval_fast_nat_binop(op: FastNatBinOp, av: usize, bv: usize) -> Option<usize> {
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
        FastNatBinOp::UInt32DecEq => {
            (av <= u32::MAX as usize && bv <= u32::MAX as usize).then(|| usize::from(av == bv))
        }
        FastNatBinOp::UInt32DecLe => {
            (av <= u32::MAX as usize && bv <= u32::MAX as usize).then(|| usize::from(av <= bv))
        }
        FastNatBinOp::UInt32DecLt => {
            (av <= u32::MAX as usize && bv <= u32::MAX as usize).then(|| usize::from(av < bv))
        }
    }
}

#[inline(always)]
pub(super) fn eval_fast_nat_unop(op: FastNatUnOp, av: usize) -> usize {
    match op {
        FastNatUnOp::Pred => av.saturating_sub(1),
        FastNatUnOp::Log2 => {
            if av == 0 {
                0
            } else {
                (usize::BITS - 1 - av.leading_zeros()) as usize
            }
        }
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
            Some(ReturnTo::Store(Register::new(
                state.call_stack[i - 1].ret_dst,
            )))
        };
        push_one(
            caller.fn_idx as usize,
            caller.pc as usize,
            caller.base as usize,
            ret,
        );
    }
    let cur_ret = if caller_count == 0 {
        top_return_to.take()
    } else {
        Some(ReturnTo::Store(Register::new(
            state.call_stack[caller_count - 1].ret_dst,
        )))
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
        let c_base = caller.base as usize;
        let end = c_base + fast.functions[caller.fn_idx as usize].fast_regs;
        if end <= state.reg_stack.len() {
            for slot in &mut state.reg_stack[c_base..end] {
                *slot = None;
            }
        }
    }
}

enum OnWords {
    Returned(Obj),
    /// The frames are back in `state`; this one runs next.
    Early {
        fn_idx: usize,
        pc: usize,
        base: usize,
    },
    /// A native operation of this function refused.
    Failed {
        failure: IntrinsicFailure,
        fn_idx: usize,
        pc: usize,
    },
}

/// Run the call set up at `base` in the word lane, if its arguments allow it.
/// `None` leaves everything as it was.
fn run_on_words(
    fast: &FastProgram,
    state: &mut FastState,
    fn_idx: usize,
    base: usize,
    max_nat_magnitude_bytes: u64,
    allowance: &mut word_lane::Allowance,
) -> Option<OnWords> {
    let FastState {
        reg_stack,
        call_stack,
        constants,
        machine,
        ..
    } = state;
    let arguments = &mut reg_stack[base..base + fast.functions[fn_idx].arity];
    if !fast.words.begin(machine, fn_idx, arguments) {
        return None;
    }
    let surroundings = word_lane::Surroundings {
        natives: &fast.natives,
        literals: &fast.literals,
        constants,
        max_nat_magnitude_bytes,
    };
    let mut next_base = base;
    let mut running = None;
    let words = &fast.words;
    let exit = words.run(machine, fn_idx, surroundings, allowance, |mut frame| {
        let function = &fast.functions[frame.function];
        let end = next_base + function.fast_regs;
        if reg_stack.len() < end {
            reg_stack.resize_with(end, || None);
        }
        let slots = &mut reg_stack[next_base..next_base + function.base_regs];
        for (register, slot) in slots.iter_mut().enumerate() {
            *slot = Some(frame.take(register));
        }
        match frame.awaits {
            Some(ret_dst) => call_stack.push(FastFrame {
                fn_idx: frame.function as u32,
                pc: frame.pc as u32,
                base: next_base as u32,
                ret_dst,
            }),
            None => running = Some((frame.function, frame.pc, next_base)),
        }
        next_base = end;
    });
    debug_assert!(machine.is_clear(), "a run on words left an object behind");
    Some(match exit {
        word_lane::Exit::Returned(value) => {
            let registers = base..base + fast.functions[fn_idx].fast_regs;
            for slot in &mut reg_stack[registers] {
                *slot = None;
            }
            OnWords::Returned(value)
        }
        word_lane::Exit::Early => {
            let (fn_idx, pc, base) = running.expect("an early exit hands back the running frame");
            OnWords::Early { fn_idx, pc, base }
        }
        word_lane::Exit::Failed {
            failure,
            function,
            pc,
        } => OnWords::Failed {
            failure,
            fn_idx: function,
            pc,
        },
    })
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
            if local_steps >= max_steps {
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
                if let Some(observed) = local_steps.checked_add(1) {
                    return FastOutcome::Stop(execution_steps_exhausted(
                        max_steps,
                        observed,
                        &location.to_string(),
                    ));
                } else {
                    return FastOutcome::Stop(Stop::InternalFault(InternalFault::new(
                        "FLBC-RESOURCE-ACCOUNTING",
                        "step counter overflowed",
                    )));
                }
            }
            local_steps + 1
        }};
    }

    macro_rules! deliver {
        ($value:expr) => {
            if let Some(caller) = state.call_stack.pop() {
                let caller_base = caller.base as usize;
                let caller_fn_idx = caller.fn_idx as usize;
                state.reg_stack[caller_base + usize::from(caller.ret_dst)] = Some($value);
                let caller_fn = &fast.functions[caller_fn_idx];
                cur_fn_idx = caller_fn_idx;
                cur_code = &caller_fn.code;
                cur_fast_regs = caller_fn.fast_regs;
                base = caller_base;
                pc = caller.pc as usize;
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
                        return FastOutcome::Returned($value);
                    }
                    Some(ReturnTo::Store(destination)) => {
                        let Some(caller_frame) = stack.last_mut() else {
                            return FastOutcome::Stop(Stop::InternalFault(InternalFault::new(
                                "FLBC-FRAME-RETURN",
                                "entry frame unexpectedly has a return action",
                            )));
                        };
                        if let Err(err) = set_register(caller_frame, destination, $value) {
                            return FastOutcome::Stop(err);
                        }
                        return FastOutcome::Continue;
                    }
                    Some(_) => unreachable!("non-Store top_return_to handled before Return"),
                }
            }
        };
    }

    // The run is over: a native operation of this function refused.
    macro_rules! refused {
        ($failure:expr, $fn_idx:expr, $pc:expr) => {{
            *steps = local_steps;
            *peak_stack_depth = local_peak;
            if fbip_reuses > 0 {
                record_fbip_reuses(fbip_reuses);
            }
            let location = StepLocation {
                function: fast.functions[$fn_idx].id,
                pc: $pc,
            };
            clear_fast_state(fast, state, cur_fn_idx, base);
            return match intrinsic_stopped($failure, local_steps, local_peak, location) {
                Ok(exit) => FastOutcome::Exit(exit),
                Err(stop) => FastOutcome::Stop(stop),
            };
        }};
    }

    // Arithmetic on this frame's registers where a number is no tagged scalar: the
    // general loop's own operation, without handing every frame over to that loop.
    macro_rules! in_place {
        ($call:expr, $operands:expr, $observed_steps:expr, $dst:expr) => {{
            let registers = &mut state.reg_stack[base..base + cur_fast_regs];
            match $call.perform_with($operands, registers, limits.max_nat_magnitude_bytes) {
                Ok(value) => registers[usize::from($dst)] = Some(value),
                Err(Unfinished::Missing) => fallback!(),
                Err(Unfinished::Failed(failure)) => {
                    local_steps = $observed_steps;
                    refused!(failure, cur_fn_idx, pc);
                }
            }
            local_steps = $observed_steps;
            pc += 1;
        }};
    }

    // A call has just been set up: most run faster in the word lane.
    macro_rules! on_words {
        () => {
            if fast.words.runs(cur_fn_idx) && state.machine.trusts(cur_fn_idx) {
                let mut allowance = word_lane::Allowance {
                    steps: local_steps,
                    max_steps,
                    depth: base_depth + state.call_stack.len() as u64 + 1,
                    max_depth: max_stack_depth,
                    peak: local_peak,
                    delivers: !state.call_stack.is_empty()
                        || matches!(top_return_to, None | Some(ReturnTo::Store(_))),
                };
                if let Some(outcome) = run_on_words(
                    fast,
                    state,
                    cur_fn_idx,
                    base,
                    limits.max_nat_magnitude_bytes,
                    &mut allowance,
                ) {
                    local_steps = allowance.steps;
                    local_peak = allowance.peak;
                    fbip_reuses += std::mem::take(&mut state.machine.reuses);
                    match outcome {
                        OnWords::Returned(value) => deliver!(value),
                        OnWords::Early {
                            fn_idx,
                            pc: next_pc,
                            base: next_base,
                        } => {
                            cur_fn_idx = fn_idx;
                            cur_code = &fast.functions[fn_idx].code;
                            cur_fast_regs = fast.functions[fn_idx].fast_regs;
                            pc = next_pc;
                            base = next_base;
                        }
                        OnWords::Failed {
                            failure,
                            fn_idx,
                            pc: failed,
                        } => refused!(failure, fn_idx, failed),
                    }
                }
            }
        };
    }

    if pc == 0 {
        on_words!();
    }
    loop {
        let Some(&op) = cur_code.get(pc) else {
            fallback!();
        };

        match op {
            FastOp::Slow => fallback!(),
            FastOp::Native { dst, site } => {
                let observed_steps = charge_step!();
                let registers = &mut state.reg_stack[base..base + cur_fast_regs];
                match fast.natives[site as usize].perform(registers, limits.max_nat_magnitude_bytes)
                {
                    Ok(value) => registers[usize::from(dst)] = Some(value),
                    Err(Unfinished::Missing) => fallback!(),
                    Err(Unfinished::Failed(failure)) => {
                        local_steps = observed_steps;
                        refused!(failure, cur_fn_idx, pc);
                    }
                }
                local_steps = observed_steps;
                pc += 1;
            }
            FastOp::NatSmall { dst, value } => {
                let observed_steps = charge_step!();
                state.reg_stack[base + usize::from(dst)] = Some(Obj::mk_nat(value as usize));
                local_steps = observed_steps;
                pc += 1;
            }
            FastOp::NatBig { dst, value } => {
                let observed_steps = charge_step!();
                state.reg_stack[base + usize::from(dst)] = Some(Obj::mk_mpz(&[value], false));
                local_steps = observed_steps;
                pc += 1;
            }
            FastOp::Constant { dst, index } => {
                let Some(value) = state.constant(index as usize) else {
                    fallback!();
                };
                let observed_steps = charge_step!();
                state.reg_stack[base + usize::from(dst)] = Some(value);
                local_steps = observed_steps;
                pc += 1;
            }
            FastOp::Literal { dst, index } => {
                let observed_steps = charge_step!();
                let text = Obj::mk_string(&fast.literals[index as usize]);
                state.reg_stack[base + usize::from(dst)] = Some(text);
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
            FastOp::Drop2 { a, b } => {
                let observed_1 = charge_step!();
                let Some(va) = state.reg_stack[base + usize::from(a)].take() else {
                    fallback!();
                };
                drop(va);
                if observed_1 < max_steps {
                    let Some(vb) = state.reg_stack[base + usize::from(b)].take() else {
                        local_steps = observed_1;
                        pc += 1;
                        fallback!();
                    };
                    drop(vb);
                    local_steps = observed_1 + 1;
                    pc += 2;
                } else {
                    local_steps = observed_1;
                    pc += 1;
                }
            }
            FastOp::DropJump { src, target } => {
                let observed_1 = charge_step!();
                let Some(val) = state.reg_stack[base + usize::from(src)].take() else {
                    fallback!();
                };
                drop(val);
                if observed_1 < max_steps {
                    local_steps = observed_1 + 1;
                    pc = target as usize;
                } else {
                    local_steps = observed_1;
                    pc += 1;
                }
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
            FastOp::BranchScalarTagEq {
                expected_tag,
                dst,
                src,
                zero,
                nonzero,
            } => {
                let observed_1 = charge_step!();
                let Some(ref val) = state.reg_stack[base + usize::from(src)] else {
                    fallback!();
                };
                let matches = val.is_scalar() && val.unbox() == usize::from(expected_tag);
                state.reg_stack[base + usize::from(dst)] = Some(Obj::mk_nat(usize::from(matches)));
                if observed_1 < max_steps {
                    local_steps = observed_1 + 1;
                    pc = if matches {
                        nonzero as usize
                    } else {
                        zero as usize
                    };
                } else {
                    local_steps = observed_1;
                    pc += 1;
                }
            }
            FastOp::BranchCtorTest {
                expected_tag,
                expected_fields,
                dst,
                src,
                zero,
                nonzero,
            } => {
                let observed_1 = charge_step!();
                let Some(ref val) = state.reg_stack[base + usize::from(src)] else {
                    fallback!();
                };
                let matches = if val.is_scalar() {
                    false
                } else {
                    let h = val.header();
                    h.tag == expected_tag && h.other == expected_fields
                };
                state.reg_stack[base + usize::from(dst)] = Some(Obj::mk_nat(usize::from(matches)));
                if observed_1 < max_steps {
                    local_steps = observed_1 + 1;
                    pc = if matches {
                        nonzero as usize
                    } else {
                        zero as usize
                    };
                } else {
                    local_steps = observed_1;
                    pc += 1;
                }
            }
            FastOp::BranchCtorLayoutTest {
                expected_tag,
                expected_fields,
                expected_bytes,
                dst,
                src,
                zero,
                nonzero,
            } => {
                let observed_1 = charge_step!();
                let Some(ref val) = state.reg_stack[base + usize::from(src)] else {
                    fallback!();
                };
                let matches = if val.is_scalar() {
                    false
                } else {
                    let h = val.header();
                    h.tag == expected_tag
                        && h.other == expected_fields
                        && val.byte_size() == usize::from(expected_bytes)
                };
                state.reg_stack[base + usize::from(dst)] = Some(Obj::mk_nat(usize::from(matches)));
                if observed_1 < max_steps {
                    local_steps = observed_1 + 1;
                    pc = if matches {
                        nonzero as usize
                    } else {
                        zero as usize
                    };
                } else {
                    local_steps = observed_1;
                    pc += 1;
                }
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
            FastOp::CtorField2 {
                dst0,
                dst1,
                src,
                expected_tag,
                expected_fields,
                field0,
                field1,
            } => {
                let observed_1 = charge_step!();
                let Some(ref val) = state.reg_stack[base + usize::from(src)] else {
                    fallback!();
                };
                let Some(c0) = val.ctor_checked_field(
                    expected_tag,
                    u16::from(expected_fields),
                    u16::from(field0),
                ) else {
                    fallback!();
                };
                if observed_1 < max_steps {
                    let Some(c1) = val.ctor_checked_field(
                        expected_tag,
                        u16::from(expected_fields),
                        u16::from(field1),
                    ) else {
                        fallback!();
                    };
                    state.reg_stack[base + usize::from(dst0)] = Some(c0);
                    state.reg_stack[base + usize::from(dst1)] = Some(c1);
                    local_steps = observed_1 + 1;
                    pc += 2;
                } else {
                    state.reg_stack[base + usize::from(dst0)] = Some(c0);
                    local_steps = observed_1;
                    pc += 1;
                }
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
            FastOp::CtorEmpty { dst, tag } => {
                let observed_steps = charge_step!();
                state.reg_stack[base + usize::from(dst)] =
                    Some(Obj::mk_ctor_inline(tag, &mut [], &[]));
                local_steps = observed_steps;
                pc += 1;
            }
            FastOp::CtorSmall {
                dst,
                tag,
                arity,
                drop_after,
                fields,
            } => {
                let observed_steps = charge_step!();
                let fuse_drop = drop_after != 0 && observed_steps < max_steps;
                let move_idx = usize::from(drop_after).wrapping_sub(1);
                let ctor = if arity == 2 {
                    let i0 = base + usize::from(fields[0]);
                    let i1 = base + usize::from(fields[1]);
                    if state.reg_stack[i0].is_none() || state.reg_stack[i1].is_none() {
                        fallback!();
                    }
                    let c0 = if fuse_drop && move_idx == 0 {
                        state.reg_stack[i0].take()
                    } else {
                        state.reg_stack[i0].as_ref().map(Obj::clone_ref)
                    };
                    let c1 = if fuse_drop && move_idx == 1 {
                        state.reg_stack[i1].take()
                    } else {
                        state.reg_stack[i1].as_ref().map(Obj::clone_ref)
                    };
                    let mut children = [c0, c1];
                    Obj::mk_ctor_inline(tag, &mut children, &[])
                } else {
                    let arity_usize = usize::from(arity);
                    for &f in &fields[..arity_usize] {
                        if state.reg_stack[base + usize::from(f)].is_none() {
                            fallback!();
                        }
                    }
                    let mut children: [Option<Obj>; 4] = [const { None }; 4];
                    for i in 0..arity_usize {
                        let idx = base + usize::from(fields[i]);
                        children[i] = if fuse_drop && move_idx == i {
                            state.reg_stack[idx].take()
                        } else {
                            state.reg_stack[idx].as_ref().map(Obj::clone_ref)
                        };
                    }
                    Obj::mk_ctor_inline(tag, &mut children[..arity_usize], &[])
                };
                state.reg_stack[base + usize::from(dst)] = Some(ctor);
                if fuse_drop {
                    local_steps = observed_steps + 1;
                    pc += 2;
                } else {
                    local_steps = observed_steps;
                    pc += 1;
                }
            }
            FastOp::ReuseCtorSmall {
                dst,
                slot,
                tag,
                arity_and_drops,
                fields,
            } => {
                let observed_steps = charge_step!();
                let arity = arity_and_drops & 0x7;
                let raw_drop_mask = arity_and_drops >> 3;
                let drop_count = raw_drop_mask.count_ones() as u64;
                let fuse_drops = drop_count != 0 && observed_steps + drop_count <= max_steps;
                let active_mask = if fuse_drops { raw_drop_mask } else { 0 };
                let (ctor, reused) = if arity == 2 {
                    let i0 = base + usize::from(fields[0]);
                    let i1 = base + usize::from(fields[1]);
                    if state.reg_stack[i0].is_none() || state.reg_stack[i1].is_none() {
                        fallback!();
                    }
                    let c0 = if (active_mask & 1) != 0 {
                        state.reg_stack[i0].take()
                    } else {
                        state.reg_stack[i0].as_ref().map(Obj::clone_ref)
                    };
                    let c1 = if (active_mask & 2) != 0 {
                        state.reg_stack[i1].take()
                    } else {
                        state.reg_stack[i1].as_ref().map(Obj::clone_ref)
                    };
                    let mut children = [c0, c1];
                    let shell = state.reg_stack[base + usize::from(slot)].take();
                    Obj::reuse_or_mk_ctor_inline(shell, tag, &mut children, &[])
                } else {
                    let arity_usize = usize::from(arity);
                    for &f in &fields[..arity_usize] {
                        if state.reg_stack[base + usize::from(f)].is_none() {
                            fallback!();
                        }
                    }
                    let mut children: [Option<Obj>; 4] = [const { None }; 4];
                    for i in 0..arity_usize {
                        let idx = base + usize::from(fields[i]);
                        children[i] = if ((active_mask >> i) & 1) != 0 {
                            state.reg_stack[idx].take()
                        } else {
                            state.reg_stack[idx].as_ref().map(Obj::clone_ref)
                        };
                    }
                    let shell = state.reg_stack[base + usize::from(slot)].take();
                    Obj::reuse_or_mk_ctor_inline(shell, tag, &mut children[..arity_usize], &[])
                };
                if reused {
                    fbip_reuses += 1;
                }
                state.reg_stack[base + usize::from(dst)] = Some(ctor);
                if fuse_drops {
                    local_steps = observed_steps + drop_count;
                    pc += 1 + (drop_count as usize);
                } else {
                    local_steps = observed_steps;
                    pc += 1;
                }
            }
            FastOp::NatBinOp {
                dst,
                a,
                b,
                op: bin_op,
                consume_mask,
                drop_after_mask,
                site,
            } => {
                let observed_steps = charge_step!();
                let idx_a = base + usize::from(a);
                let idx_b = base + usize::from(b);
                let (Some(va), Some(vb)) = (&state.reg_stack[idx_a], &state.reg_stack[idx_b])
                else {
                    fallback!();
                };
                let small = (va.is_scalar() && vb.is_scalar())
                    .then(|| eval_fast_nat_binop(bin_op, va.unbox(), vb.unbox()))
                    .flatten();
                let Some(res) = small else {
                    // Under a narrower limit the general implementation decides.
                    let one = (limits.max_nat_magnitude_bytes >= 16)
                        .then(|| eval_one_limb(bin_op, one_limb(va)?, one_limb(vb)?))
                        .flatten();
                    if let Some(value) = one {
                        if consume_mask & 1 != 0 {
                            state.reg_stack[idx_a] = None;
                        }
                        if consume_mask & 2 != 0 {
                            state.reg_stack[idx_b] = None;
                        }
                        state.reg_stack[base + usize::from(dst)] = Some(nat_from_u64(value));
                        local_steps = observed_steps;
                        pc += 1;
                        continue;
                    }
                    if a == b && consume_mask != 0 {
                        fallback!();
                    }
                    let operands = [(a, consume_mask & 1 != 0), (b, consume_mask & 2 != 0)];
                    in_place!(
                        fast.arithmetic[site as usize],
                        &operands,
                        observed_steps,
                        dst
                    );
                    continue;
                };
                let drop_count = drop_after_mask.count_ones() as u64;
                let fuse_drops = drop_count != 0 && observed_steps + drop_count <= max_steps;
                let clear_mask = consume_mask | if fuse_drops { drop_after_mask } else { 0 };
                if clear_mask & 1 != 0 {
                    state.reg_stack[idx_a] = None;
                }
                if clear_mask & 2 != 0 {
                    state.reg_stack[idx_b] = None;
                }
                state.reg_stack[base + usize::from(dst)] = Some(Obj::mk_nat(res));
                if fuse_drops {
                    local_steps = observed_steps + drop_count;
                    pc += 1 + (drop_count as usize);
                } else {
                    local_steps = observed_steps;
                    pc += 1;
                }
            }
            FastOp::NatUnOp {
                dst,
                a,
                op: un_op,
                consume_a,
                site,
            } => {
                let observed_steps = charge_step!();
                let idx_a = base + usize::from(a);
                let Some(ref va) = state.reg_stack[idx_a] else {
                    fallback!();
                };
                if !va.is_scalar() {
                    let operands = [(a, consume_a)];
                    in_place!(
                        fast.arithmetic[site as usize],
                        &operands,
                        observed_steps,
                        dst
                    );
                    continue;
                }
                let res = eval_fast_nat_unop(un_op, va.unbox());
                if consume_a {
                    state.reg_stack[idx_a] = None;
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
                let (Ok(fn_idx_u32), Ok(pc_u32), Ok(base_u32)) = (
                    u32::try_from(cur_fn_idx),
                    u32::try_from(pc + 1),
                    u32::try_from(base),
                ) else {
                    fallback!();
                };
                state.call_stack.push(FastFrame {
                    fn_idx: fn_idx_u32,
                    pc: pc_u32,
                    base: base_u32,
                    ret_dst: dst,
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
                on_words!();
            }
            FastOp::CallWide { dst, site } => {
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
                let call = &fast.wide[site as usize];
                let next_base = base + cur_fast_regs;
                let callee = &fast.functions[call.callee];
                let needed_len = next_base + callee.fast_regs;
                if state.reg_stack.len() < needed_len {
                    state.reg_stack.resize_with(needed_len, || None);
                }
                let (Ok(fn_idx_u32), Ok(pc_u32), Ok(base_u32)) = (
                    u32::try_from(cur_fn_idx),
                    u32::try_from(pc + 1),
                    u32::try_from(base),
                ) else {
                    fallback!();
                };
                if let Err(wide_call::Missing) = call.pass(&mut state.reg_stack, base, next_base) {
                    fallback!();
                }
                state.call_stack.push(FastFrame {
                    fn_idx: fn_idx_u32,
                    pc: pc_u32,
                    base: base_u32,
                    ret_dst: dst,
                });
                local_steps = observed_steps;
                local_peak = local_peak.max(next_depth);
                cur_fn_idx = call.callee;
                cur_code = &callee.code;
                cur_fast_regs = callee.fast_regs;
                base = next_base;
                pc = 0;
            }
            FastOp::TailCallWide { site } => {
                let observed_steps = charge_step!();
                let call = &fast.wide[site as usize];
                let callee = &fast.functions[call.callee];
                let end = base + cur_fast_regs.max(callee.fast_regs);
                if state.reg_stack.len() < end {
                    state.reg_stack.resize_with(end, || None);
                }
                let frame = &mut state.reg_stack[base..end];
                if let Err(wide_call::Missing) = call.replace(frame, &mut state.waiting) {
                    fallback!();
                }
                cur_fn_idx = call.callee;
                cur_code = &callee.code;
                cur_fast_regs = callee.fast_regs;
                local_steps = observed_steps;
                pc = 0;
            }
            FastOp::Closure { dst, site } => {
                let observed_steps = charge_step!();
                let Some(value) = fast.makers[site as usize]
                    .make(&mut state.reg_stack[base..base + cur_fast_regs])
                else {
                    fallback!();
                };
                state.reg_stack[base + usize::from(dst)] = Some(value);
                local_steps = observed_steps;
                pc += 1;
            }
            FastOp::Apply { dst, site } => {
                let observed_steps = charge_step!();
                let call = &fast.closures[site as usize];
                let next_base = base + cur_fast_regs;
                let next_depth = base_depth + (state.call_stack.len() as u64) + 2;
                let (Ok(fn_idx_u32), Ok(pc_u32), Ok(base_u32)) = (
                    u32::try_from(cur_fn_idx),
                    u32::try_from(pc + 1),
                    u32::try_from(base),
                ) else {
                    fallback!();
                };
                // Too deep a stack is the general loop's to report.
                let Some(target) = call
                    .target(fast, &state.reg_stack[base..next_base])
                    .filter(|_| next_depth <= max_stack_depth)
                else {
                    fallback!();
                };
                let callee_idx = target.callee;
                let callee = &fast.functions[callee_idx];
                let needed_len = next_base + callee.fast_regs;
                if state.reg_stack.len() < needed_len {
                    state.reg_stack.resize_with(needed_len, || None);
                }
                call.pass(target, &mut state.reg_stack, base, next_base);
                state.call_stack.push(FastFrame {
                    fn_idx: fn_idx_u32,
                    pc: pc_u32,
                    base: base_u32,
                    ret_dst: dst,
                });
                local_steps = observed_steps;
                local_peak = local_peak.max(next_depth);
                cur_fn_idx = callee_idx;
                cur_code = &callee.code;
                cur_fast_regs = callee.fast_regs;
                base = next_base;
                pc = 0;
            }
            FastOp::TailApply { site } => {
                let observed_steps = charge_step!();
                let call = &fast.closures[site as usize];
                let Some(target) = call.target(fast, &state.reg_stack[base..base + cur_fast_regs])
                else {
                    fallback!();
                };
                let callee_idx = target.callee;
                let callee = &fast.functions[callee_idx];
                let end = base + cur_fast_regs.max(callee.fast_regs);
                if state.reg_stack.len() < end {
                    state.reg_stack.resize_with(end, || None);
                }
                call.replace(target, &mut state.reg_stack[base..end], &mut state.waiting);
                cur_fn_idx = callee_idx;
                cur_code = &callee.code;
                cur_fast_regs = callee.fast_regs;
                local_steps = observed_steps;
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
                // Since every register in the departing frame `base..base+cur_fast_regs`
                // is unconditionally dropped right below, moving a unique argument
                // (`.take()`) instead of cloning-then-dropping is 100% observationally
                // equivalent and eliminates millions of redundant heap RC writes.
                if same_func && arity == 2 {
                    let s0 = base + usize::from(args[0]);
                    let s1 = base + usize::from(args[1]);
                    if state.reg_stack[s0].is_none() || state.reg_stack[s1].is_none() {
                        fallback!();
                    }
                    let (v0, v1) = if s0 != s1 {
                        (state.reg_stack[s0].take(), state.reg_stack[s1].take())
                    } else {
                        let first = state.reg_stack[s0].take();
                        let second = first.as_ref().map(Obj::clone_ref);
                        (first, second)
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
                    let v0 = state.reg_stack[s0].take();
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
                        let used_later = args[i + 1..arity_usize].contains(&args[i]);
                        incoming[i] = if !used_later {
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
                on_words!();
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
                deliver!(value);
            }
        }
    }
}
