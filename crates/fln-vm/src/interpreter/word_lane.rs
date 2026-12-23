//! Machine-word execution of functions that only handle small numbers.
//!
//! A loop over `Nat`, `Bool` or fixed-width integers never touches the heap while
//! its numbers stay small, yet the general loops move every one of them through a
//! reference-counted handle. Here such a function runs on plain words: dropping
//! is free, literals sit inside the instructions, a comparison and the branch on
//! it are one instruction, and a call copies its arguments and nothing else.
//!
//! The answer, the step count, the peak depth and every stop are those of the
//! general loop. Steps are charged for a whole block when it is entered. Whatever
//! this loop does not do itself (a number that outgrows a word, the last steps or
//! frames of an allowance) leaves before it happens: the frames go back to the
//! general loop as they stand, and that loop performs the instruction. A register
//! handed back may hold a number the program has already dropped; validated code
//! never reads it again.

use super::MAX_SMALL_NAT_USIZE;
use super::fast_loop::{
    FastNatBinOp, FastNatUnOp, FastOp, FastResultKind, eval_fast_nat_binop, eval_fast_nat_unop,
};
use std::collections::BTreeMap;

#[cfg(test)]
mod tests;

/// Registers one frame can name. A frame is read through an array of exactly this
/// length, so a one-byte register number is always inside it.
const WINDOW: usize = 1 << u8::BITS;

/// After this many early exits a function's numbers are evidently not small.
const PATIENCE: u8 = 16;

type Reg = u8;
type BlockId = u16;

#[derive(Clone, Copy, Debug)]
enum Op {
    Set {
        dst: Reg,
        value: u32,
    },
    Copy {
        dst: Reg,
        src: Reg,
    },
    Add {
        dst: Reg,
        a: Reg,
        b: Reg,
    },
    AddImm {
        dst: Reg,
        a: Reg,
        imm: u32,
    },
    Sub {
        dst: Reg,
        a: Reg,
        b: Reg,
    },
    SubImm {
        dst: Reg,
        a: Reg,
        imm: u32,
    },
    Mul {
        dst: Reg,
        a: Reg,
        b: Reg,
    },
    MulImm {
        dst: Reg,
        a: Reg,
        imm: u32,
    },
    /// `imm` is not zero.
    DivImm {
        dst: Reg,
        a: Reg,
        imm: u32,
    },
    /// `imm` is not zero.
    ModImm {
        dst: Reg,
        a: Reg,
        imm: u32,
    },
    Binary {
        op: FastNatBinOp,
        dst: Reg,
        a: Reg,
        b: Reg,
    },
    BinaryImm {
        op: FastNatBinOp,
        dst: Reg,
        a: Reg,
        imm: u32,
    },
    Unary {
        op: FastNatUnOp,
        dst: Reg,
        a: Reg,
    },
    Goto {
        block: BlockId,
    },
    IfZero {
        a: Reg,
        yes: BlockId,
        no: BlockId,
    },
    IfLess {
        a: Reg,
        b: Reg,
        yes: BlockId,
        no: BlockId,
    },
    IfLessImm {
        a: Reg,
        imm: u32,
        yes: BlockId,
        no: BlockId,
    },
    IfAtMost {
        a: Reg,
        b: Reg,
        yes: BlockId,
        no: BlockId,
    },
    IfAtMostImm {
        a: Reg,
        imm: u32,
        yes: BlockId,
        no: BlockId,
    },
    IfEqual {
        a: Reg,
        b: Reg,
        yes: BlockId,
        no: BlockId,
    },
    IfEqualImm {
        a: Reg,
        imm: u32,
        yes: BlockId,
        no: BlockId,
    },
    Call {
        dst: Reg,
        /// Registers of the calling frame, less one.
        frame: u8,
        args: [Reg; 4],
        entry: BlockId,
        next: BlockId,
    },
    TailCall {
        args: [Reg; 4],
        entry: BlockId,
    },
    Return {
        src: Reg,
    },
    ReturnImm {
        value: u32,
    },
}

const _: () = assert!(std::mem::size_of::<Op>() <= 12);

/// Where an instruction came from, for leaving just before it.
#[derive(Clone, Copy, Debug)]
struct Origin {
    pc: u32,
    /// The steps already charged for its block that belong to it and to what follows.
    refund: u32,
    function: u32,
}

#[derive(Clone, Copy, Debug)]
struct Block {
    start: u32,
    cost: u32,
    pc: u32,
    function: u32,
}

/// One function as the general loop decodes it, before any instructions are fused.
pub(super) struct Source {
    pub(super) code: Vec<FastOp>,
    pub(super) registers: usize,
    pub(super) arity: usize,
}

#[derive(Default)]
pub(super) struct WordProgram {
    ops: Vec<Op>,
    origins: Vec<Origin>,
    blocks: Vec<Block>,
    /// By function index: its first block, when it runs here.
    entries: Vec<Option<BlockId>>,
    /// By function index: the literals its instructions carry instead of reading them.
    literals: Vec<Vec<(Reg, u32)>>,
}

/// A frame whose call has not returned.
#[derive(Clone, Copy, Debug)]
struct Caller {
    base: u32,
    next: BlockId,
    dst: Reg,
}

#[derive(Default)]
pub(super) struct Machine {
    words: Vec<usize>,
    callers: Vec<Caller>,
    /// By function index: how often a run that began there left early.
    exits: Vec<u8>,
}

/// One frame handed back to the general loop, oldest first.
pub(super) struct Handed<'a> {
    pub(super) function: usize,
    pub(super) pc: usize,
    /// The caller's register awaiting the result; `None` for the running frame.
    pub(super) awaits: Option<u16>,
    pub(super) words: &'a [usize],
    pub(super) literals: &'a [(Reg, u32)],
}

pub(super) enum Exit {
    Returned(usize),
    /// Every frame stands before the instruction it names.
    Early,
}

/// What the run may still use, and what it has used.
pub(super) struct Allowance {
    pub(super) steps: u64,
    pub(super) max_steps: u64,
    /// The depth of the frame that starts the run.
    pub(super) depth: u64,
    pub(super) max_depth: u64,
    pub(super) peak: u64,
    /// Whether the first frame's result can be delivered without the general loop.
    pub(super) delivers: bool,
}

fn runs_here(op: &FastOp) -> bool {
    match op {
        FastOp::NatSmall { .. }
        | FastOp::Copy { .. }
        | FastOp::Move { .. }
        | FastOp::Drop { .. }
        | FastOp::Jump { .. }
        | FastOp::JumpIfZero { .. }
        | FastOp::ScalarTagTest { .. }
        | FastOp::NatBinOp { .. }
        | FastOp::NatUnOp { .. }
        | FastOp::CallSmall { .. }
        | FastOp::TailCallSmall { .. } => true,
        // An owned result is a heap object, which no word is.
        FastOp::Return { result_kind, .. } => !matches!(result_kind, FastResultKind::Owned),
        _ => false,
    }
}

impl Source {
    /// Whether every instruction works on words, leaving the callees to be judged.
    pub(super) fn is_candidate(code: &[FastOp], registers: usize) -> bool {
        registers <= WINDOW && !code.is_empty() && code.iter().all(runs_here)
    }

    fn callees(&self) -> impl Iterator<Item = usize> + '_ {
        self.code.iter().filter_map(|op| match op {
            FastOp::CallSmall { func, .. } | FastOp::TailCallSmall { func, .. } => {
                Some(usize::from(*func))
            }
            _ => None,
        })
    }
}

/// A comparison whose only reader may be the branch that follows it.
#[derive(Clone, Copy)]
struct Comparison {
    op: FastNatBinOp,
    dst: Reg,
    a: Reg,
    right: Operand,
    pc: u32,
    before: u32,
}

#[derive(Clone, Copy)]
enum Operand {
    Register(Reg),
    Literal(u32),
}

struct Builder<'a> {
    program: &'a mut WordProgram,
    function: u32,
    source: &'a Source,
    literal: [Option<u32>; WINDOW],
    reads: [u32; WINDOW],
    /// Ways to reach each instruction.
    arrivals: Vec<u32>,
    blocks: BTreeMap<u32, BlockId>,
    pending: Vec<(u32, BlockId)>,
}

impl WordProgram {
    /// Translate the functions that, with everything they call, stay on words.
    pub(super) fn of(mut sources: Vec<Option<Source>>) -> Self {
        let mut callers: Vec<Vec<usize>> = Vec::new();
        callers.resize_with(sources.len(), Vec::new);
        let mut refused = Vec::new();
        for (index, source) in sources.iter().enumerate() {
            match source {
                None => refused.push(index),
                Some(source) => {
                    for callee in source.callees() {
                        if let Some(list) = callers.get_mut(callee) {
                            list.push(index);
                        }
                    }
                }
            }
        }
        while let Some(index) = refused.pop() {
            for caller in std::mem::take(&mut callers[index]) {
                if sources[caller].take().is_some() {
                    refused.push(caller);
                }
            }
        }
        // Every block starts at its own instruction, so block numbers fit too.
        let size: usize = sources
            .iter()
            .flatten()
            .map(|source| source.code.len())
            .sum();
        if size == 0 || size > usize::from(BlockId::MAX) {
            return Self::default();
        }
        let mut program = Self::default();
        program.literals.resize_with(sources.len(), Vec::new);
        for (index, source) in sources.iter().enumerate() {
            let entry = source
                .as_ref()
                .map(|_| program.reserve_block(index as u32, 0));
            program.entries.push(entry);
        }
        for (index, source) in sources.iter().enumerate() {
            if let (Some(source), Some(entry)) = (source, program.entries[index]) {
                Builder::new(&mut program, index as u32, source).translate(entry);
            }
        }
        program
    }

    pub(super) fn runs(&self, function: usize) -> bool {
        self.entries.get(function).is_some_and(Option::is_some)
    }

    fn reserve_block(&mut self, function: u32, pc: u32) -> BlockId {
        let id = self.blocks.len() as BlockId;
        self.blocks.push(Block {
            start: 0,
            cost: 0,
            pc,
            function,
        });
        id
    }
}

impl<'a> Builder<'a> {
    fn new(program: &'a mut WordProgram, function: u32, source: &'a Source) -> Self {
        let mut defined = [0u32; WINDOW];
        let mut value = [None; WINDOW];
        let mut reads = [0u32; WINDOW];
        let mut arrivals = vec![0u32; source.code.len() + 1];
        arrivals[0] = 1;
        defined[..source.arity].fill(1);
        let read = |reads: &mut [u32; WINDOW], register: u16| reads[usize::from(register)] += 1;
        for (pc, op) in source.code.iter().enumerate() {
            let mut falls_through = true;
            match *op {
                FastOp::NatSmall { dst, value: number } => {
                    defined[usize::from(dst)] += 1;
                    value[usize::from(dst)] = Some(number);
                }
                FastOp::Copy { dst, src } | FastOp::Move { dst, src } => {
                    defined[usize::from(dst)] += 1;
                    read(&mut reads, src);
                }
                FastOp::ScalarTagTest { dst, src, .. } => {
                    defined[usize::from(dst)] += 1;
                    read(&mut reads, src);
                }
                FastOp::NatBinOp { dst, a, b, .. } => {
                    defined[usize::from(dst)] += 1;
                    read(&mut reads, a);
                    read(&mut reads, b);
                }
                FastOp::NatUnOp { dst, a, .. } => {
                    defined[usize::from(dst)] += 1;
                    read(&mut reads, a);
                }
                FastOp::CallSmall {
                    dst, arity, args, ..
                } => {
                    defined[usize::from(dst)] += 1;
                    for register in &args[..usize::from(arity)] {
                        read(&mut reads, *register);
                    }
                }
                FastOp::TailCallSmall { arity, args, .. } => {
                    for register in &args[..usize::from(arity)] {
                        read(&mut reads, *register);
                    }
                    falls_through = false;
                }
                FastOp::Return { src, .. } => {
                    read(&mut reads, src);
                    falls_through = false;
                }
                FastOp::Jump { target } => {
                    arrivals[target as usize] += 1;
                    falls_through = false;
                }
                FastOp::JumpIfZero {
                    cond,
                    zero,
                    nonzero,
                } => {
                    read(&mut reads, cond);
                    arrivals[zero as usize] += 1;
                    arrivals[nonzero as usize] += 1;
                    falls_through = false;
                }
                _ => {}
            }
            arrivals[pc + 1] += u32::from(falls_through);
        }
        // A register written once, by a literal, holds it wherever it is read.
        let mut literal = [None; WINDOW];
        for register in 0..WINDOW {
            if defined[register] == 1 {
                literal[register] = value[register];
            }
        }
        program.literals[function as usize] = literal
            .iter()
            .enumerate()
            .filter_map(|(register, number)| number.map(|number| (register as Reg, number)))
            .collect();
        Self {
            program,
            function,
            source,
            literal,
            reads,
            arrivals,
            blocks: BTreeMap::new(),
            pending: Vec::new(),
        }
    }

    fn translate(mut self, entry: BlockId) {
        self.blocks.insert(0, entry);
        self.pending.push((0, entry));
        while let Some((pc, id)) = self.pending.pop() {
            self.block(pc, id);
        }
    }

    fn block_at(&mut self, pc: u32) -> BlockId {
        if let Some(id) = self.blocks.get(&pc) {
            return *id;
        }
        let id = self.program.reserve_block(self.function, pc);
        self.blocks.insert(pc, id);
        self.pending.push((pc, id));
        id
    }

    /// Until its block is complete, an origin's `refund` counts the steps before it.
    fn emit(&mut self, pc: u32, before: u32, op: Op) {
        self.program.ops.push(op);
        self.program.origins.push(Origin {
            pc,
            refund: before,
            function: self.function,
        });
    }

    /// The register itself, holding its literal if it has one.
    fn register(&mut self, pc: u32, before: u32, register: u16) -> Reg {
        let dst = register as Reg;
        if let Some(value) = self.literal[usize::from(dst)] {
            self.emit(pc, before, Op::Set { dst, value });
        }
        dst
    }

    fn arguments(&mut self, pc: u32, before: u32, args: [u16; 4], arity: u8) -> [Reg; 4] {
        let mut registers = [0; 4];
        for (slot, register) in registers.iter_mut().zip(&args[..usize::from(arity)]) {
            *slot = self.register(pc, before, *register);
        }
        registers
    }

    fn binary(&mut self, pc: u32, before: u32, op: FastNatBinOp, dst: Reg, a: Reg, right: Operand) {
        let op = match (op, right) {
            (FastNatBinOp::Add, Operand::Register(b)) => Op::Add { dst, a, b },
            (FastNatBinOp::Add, Operand::Literal(imm)) => Op::AddImm { dst, a, imm },
            (FastNatBinOp::Sub, Operand::Register(b)) => Op::Sub { dst, a, b },
            (FastNatBinOp::Sub, Operand::Literal(imm)) => Op::SubImm { dst, a, imm },
            (FastNatBinOp::Mul, Operand::Register(b)) => Op::Mul { dst, a, b },
            (FastNatBinOp::Mul, Operand::Literal(imm)) => Op::MulImm { dst, a, imm },
            (FastNatBinOp::Div, Operand::Literal(imm)) if imm != 0 => Op::DivImm { dst, a, imm },
            (FastNatBinOp::Mod, Operand::Literal(imm)) if imm != 0 => Op::ModImm { dst, a, imm },
            (op, Operand::Register(b)) => Op::Binary { op, dst, a, b },
            (op, Operand::Literal(imm)) => Op::BinaryImm { op, dst, a, imm },
        };
        self.emit(pc, before, op);
    }

    fn settle(&mut self, waiting: &mut Option<Comparison>) {
        if let Some(comparison) = waiting.take() {
            self.binary(
                comparison.pc,
                comparison.before,
                comparison.op,
                comparison.dst,
                comparison.a,
                comparison.right,
            );
        }
    }

    fn block(&mut self, start: u32, id: BlockId) {
        let source = self.source;
        let first = self.program.ops.len();
        let mut waiting: Option<Comparison> = None;
        let mut cost = 0u32;
        let mut pc = start;
        loop {
            let before = cost;
            cost += 1;
            match source.code[pc as usize] {
                FastOp::Drop { .. } => {}
                FastOp::NatSmall { dst, value } => {
                    if self.literal[usize::from(dst)].is_none() {
                        self.settle(&mut waiting);
                        let dst = dst as Reg;
                        self.emit(pc, before, Op::Set { dst, value });
                    }
                }
                FastOp::Copy { dst, src } | FastOp::Move { dst, src } => {
                    self.settle(&mut waiting);
                    let src = self.register(pc, before, src);
                    let dst = dst as Reg;
                    self.emit(pc, before, Op::Copy { dst, src });
                }
                FastOp::ScalarTagTest {
                    dst,
                    src,
                    expected_tag,
                } => {
                    self.settle(&mut waiting);
                    let a = self.register(pc, before, src);
                    waiting = Some(Comparison {
                        op: FastNatBinOp::Beq,
                        dst: dst as Reg,
                        a,
                        right: Operand::Literal(expected_tag),
                        pc,
                        before,
                    });
                }
                FastOp::NatBinOp { dst, a, b, op, .. } => {
                    self.settle(&mut waiting);
                    let swaps = matches!(
                        op,
                        FastNatBinOp::Add | FastNatBinOp::Mul | FastNatBinOp::Beq
                    );
                    let (a, b) = if swaps && self.literal[usize::from(a)].is_some() {
                        (b, a)
                    } else {
                        (a, b)
                    };
                    let right = match self.literal[usize::from(b)] {
                        Some(value) => Operand::Literal(value),
                        None => Operand::Register(b as Reg),
                    };
                    let a = self.register(pc, before, a);
                    let dst = dst as Reg;
                    if matches!(op, FastNatBinOp::Beq | FastNatBinOp::Ble | FastNatBinOp::Lt) {
                        waiting = Some(Comparison {
                            op,
                            dst,
                            a,
                            right,
                            pc,
                            before,
                        });
                    } else {
                        self.binary(pc, before, op, dst, a, right);
                    }
                }
                FastOp::NatUnOp { dst, a, op, .. } => {
                    self.settle(&mut waiting);
                    let a = self.register(pc, before, a);
                    let dst = dst as Reg;
                    self.emit(pc, before, Op::Unary { op, dst, a });
                }
                FastOp::Jump { target } => {
                    if self.arrivals[target as usize] == 1 {
                        pc = target;
                        continue;
                    }
                    self.settle(&mut waiting);
                    let block = self.block_at(target);
                    self.emit(pc, before, Op::Goto { block });
                    break;
                }
                FastOp::JumpIfZero {
                    cond,
                    zero,
                    nonzero,
                } => {
                    let yes = self.block_at(nonzero);
                    let no = self.block_at(zero);
                    let fused = waiting.filter(|comparison| {
                        u16::from(comparison.dst) == cond && self.reads[usize::from(cond)] == 1
                    });
                    let op = if let Some(Comparison { op, a, right, .. }) = fused {
                        match (op, right) {
                            (FastNatBinOp::Lt, Operand::Register(b)) => {
                                Op::IfLess { a, b, yes, no }
                            }
                            (FastNatBinOp::Lt, Operand::Literal(imm)) => {
                                Op::IfLessImm { a, imm, yes, no }
                            }
                            (FastNatBinOp::Ble, Operand::Register(b)) => {
                                Op::IfAtMost { a, b, yes, no }
                            }
                            (FastNatBinOp::Ble, Operand::Literal(imm)) => {
                                Op::IfAtMostImm { a, imm, yes, no }
                            }
                            (_, Operand::Register(b)) => Op::IfEqual { a, b, yes, no },
                            (_, Operand::Literal(imm)) => Op::IfEqualImm { a, imm, yes, no },
                        }
                    } else {
                        self.settle(&mut waiting);
                        let a = self.register(pc, before, cond);
                        Op::IfZero {
                            a,
                            yes: no,
                            no: yes,
                        }
                    };
                    self.emit(pc, before, op);
                    break;
                }
                FastOp::CallSmall {
                    dst,
                    func,
                    arity,
                    args,
                    ..
                } => {
                    self.settle(&mut waiting);
                    let args = self.arguments(pc, before, args, arity);
                    let entry = self.program.entries[usize::from(func)]
                        .expect("a function runs here only with everything it calls");
                    let next = self.block_at(pc + 1);
                    let frame = (source.registers.max(1) - 1) as u8;
                    let dst = dst as Reg;
                    self.emit(
                        pc,
                        before,
                        Op::Call {
                            dst,
                            frame,
                            args,
                            entry,
                            next,
                        },
                    );
                    break;
                }
                FastOp::TailCallSmall {
                    func, arity, args, ..
                } => {
                    self.settle(&mut waiting);
                    let args = self.arguments(pc, before, args, arity);
                    let entry = self.program.entries[usize::from(func)]
                        .expect("a function runs here only with everything it calls");
                    self.emit(pc, before, Op::TailCall { args, entry });
                    break;
                }
                FastOp::Return { src, .. } => {
                    self.settle(&mut waiting);
                    let op = match self.literal[usize::from(src)] {
                        Some(value) => Op::ReturnImm { value },
                        None => Op::Return { src: src as Reg },
                    };
                    self.emit(pc, before, op);
                    break;
                }
                _ => unreachable!("only functions made of word instructions are translated"),
            }
            pc += 1;
        }
        for origin in &mut self.program.origins[first..] {
            origin.refund = cost - origin.refund;
        }
        self.program.blocks[usize::from(id)] = Block {
            start: first as u32,
            cost,
            pc: start,
            function: self.function,
        };
    }
}

fn window(words: &mut [usize], base: usize) -> &mut [usize; WINDOW] {
    (&mut words[base..base + WINDOW])
        .try_into()
        .expect("a slice of exactly one window")
}

impl Machine {
    /// Whether a run may begin with `function`, whose numbers have been small so far.
    pub(super) fn trusts(&self, function: usize) -> bool {
        self.exits.get(function).copied().unwrap_or(0) < PATIENCE
    }

    /// Place the arguments of the next run.
    pub(super) fn begin(&mut self) -> &mut [usize; WINDOW] {
        self.callers.clear();
        if self.words.len() < WINDOW {
            self.words.resize(WINDOW, 0);
        }
        window(&mut self.words, 0)
    }

    fn left_early(&mut self, function: usize) {
        if self.exits.len() <= function {
            self.exits.resize(function + 1, 0);
        }
        self.exits[function] = self.exits[function].saturating_add(1);
    }
}

impl WordProgram {
    /// Run `function` on the arguments placed by [`Machine::begin`].
    ///
    /// On an early exit `hand` receives every frame, oldest first.
    pub(super) fn run(
        &self,
        machine: &mut Machine,
        function: usize,
        allowance: &mut Allowance,
        mut hand: impl FnMut(Handed<'_>),
    ) -> Exit {
        let Some(entry) = self.entries.get(function).copied().flatten() else {
            unreachable!("the caller asked whether this function runs here");
        };
        let mut left = allowance.max_steps.saturating_sub(allowance.steps);
        let mut peak = allowance.peak;
        let room = usize::try_from(allowance.max_depth.saturating_sub(allowance.depth))
            .unwrap_or(usize::MAX);
        let mut deepest = 0usize;
        let mut base = 0usize;
        let mut ip;
        let mut frame = window(&mut machine.words, base);

        // Where an early exit leaves the running frame.
        let (function_at, pc_at) = 'run: {
            macro_rules! enter {
                ($block:expr) => {{
                    let block = &self.blocks[usize::from($block)];
                    let cost = u64::from(block.cost);
                    if left < cost {
                        break 'run (block.function, block.pc);
                    }
                    left -= cost;
                    ip = block.start as usize;
                    continue;
                }};
            }
            macro_rules! leave {
                () => {{
                    let origin = self.origins[ip];
                    left += u64::from(origin.refund);
                    break 'run (origin.function, origin.pc);
                }};
            }
            macro_rules! small {
                ($dst:expr, $value:expr) => {{
                    let value = $value;
                    if value > MAX_SMALL_NAT_USIZE {
                        leave!();
                    }
                    frame[usize::from($dst)] = value;
                    ip += 1;
                }};
            }
            // One value at a time: gathering them in memory and copying that as a
            // whole would wait for each of the small writes to reach the cache.
            macro_rules! read {
                ($registers:expr) => {{
                    let [a, b, c, d] = $registers;
                    (
                        frame[usize::from(a)],
                        frame[usize::from(b)],
                        frame[usize::from(c)],
                        frame[usize::from(d)],
                    )
                }};
            }
            macro_rules! write {
                ($values:expr) => {{
                    let (a, b, c, d) = $values;
                    frame[0] = a;
                    frame[1] = b;
                    frame[2] = c;
                    frame[3] = d;
                }};
            }
            macro_rules! branch {
                ($holds:expr, $yes:expr, $no:expr) => {{
                    let target = if $holds { $yes } else { $no };
                    enter!(target)
                }};
            }
            macro_rules! deliver {
                ($value:expr) => {{
                    let value = $value;
                    let Some(caller) = machine.callers.pop() else {
                        if !allowance.delivers {
                            leave!();
                        }
                        allowance.steps = allowance.max_steps - left;
                        allowance.peak = peak.max(allowance.depth + deepest as u64);
                        return Exit::Returned(value);
                    };
                    base = caller.base as usize;
                    frame = window(&mut machine.words, base);
                    frame[usize::from(caller.dst)] = value;
                    enter!(caller.next)
                }};
            }

            let first = &self.blocks[usize::from(entry)];
            if left < u64::from(first.cost) {
                break 'run (first.function, first.pc);
            }
            left -= u64::from(first.cost);
            ip = first.start as usize;
            loop {
                match self.ops[ip] {
                    Op::Set { dst, value } => {
                        frame[usize::from(dst)] = value as usize;
                        ip += 1;
                    }
                    Op::Copy { dst, src } => {
                        frame[usize::from(dst)] = frame[usize::from(src)];
                        ip += 1;
                    }
                    Op::Add { dst, a, b } => {
                        small!(dst, frame[usize::from(a)] + frame[usize::from(b)]);
                    }
                    Op::AddImm { dst, a, imm } => {
                        small!(dst, frame[usize::from(a)] + imm as usize);
                    }
                    Op::Sub { dst, a, b } => {
                        frame[usize::from(dst)] =
                            frame[usize::from(a)].saturating_sub(frame[usize::from(b)]);
                        ip += 1;
                    }
                    Op::SubImm { dst, a, imm } => {
                        frame[usize::from(dst)] =
                            frame[usize::from(a)].saturating_sub(imm as usize);
                        ip += 1;
                    }
                    Op::Mul { dst, a, b } => {
                        small!(
                            dst,
                            frame[usize::from(a)].saturating_mul(frame[usize::from(b)])
                        );
                    }
                    Op::MulImm { dst, a, imm } => {
                        small!(dst, frame[usize::from(a)].saturating_mul(imm as usize));
                    }
                    Op::DivImm { dst, a, imm } => {
                        frame[usize::from(dst)] = frame[usize::from(a)] / imm as usize;
                        ip += 1;
                    }
                    Op::ModImm { dst, a, imm } => {
                        frame[usize::from(dst)] = frame[usize::from(a)] % imm as usize;
                        ip += 1;
                    }
                    Op::Binary { op, dst, a, b } => {
                        let Some(value) =
                            eval_fast_nat_binop(op, frame[usize::from(a)], frame[usize::from(b)])
                        else {
                            leave!();
                        };
                        frame[usize::from(dst)] = value;
                        ip += 1;
                    }
                    Op::BinaryImm { op, dst, a, imm } => {
                        let Some(value) =
                            eval_fast_nat_binop(op, frame[usize::from(a)], imm as usize)
                        else {
                            leave!();
                        };
                        frame[usize::from(dst)] = value;
                        ip += 1;
                    }
                    Op::Unary { op, dst, a } => {
                        frame[usize::from(dst)] = eval_fast_nat_unop(op, frame[usize::from(a)]);
                        ip += 1;
                    }
                    Op::Goto { block } => enter!(block),
                    Op::IfZero { a, yes, no } => branch!(frame[usize::from(a)] == 0, yes, no),
                    Op::IfLess { a, b, yes, no } => {
                        branch!(frame[usize::from(a)] < frame[usize::from(b)], yes, no)
                    }
                    Op::IfLessImm { a, imm, yes, no } => {
                        branch!(frame[usize::from(a)] < imm as usize, yes, no)
                    }
                    Op::IfAtMost { a, b, yes, no } => {
                        branch!(frame[usize::from(a)] <= frame[usize::from(b)], yes, no)
                    }
                    Op::IfAtMostImm { a, imm, yes, no } => {
                        branch!(frame[usize::from(a)] <= imm as usize, yes, no)
                    }
                    Op::IfEqual { a, b, yes, no } => {
                        branch!(frame[usize::from(a)] == frame[usize::from(b)], yes, no)
                    }
                    Op::IfEqualImm { a, imm, yes, no } => {
                        branch!(frame[usize::from(a)] == imm as usize, yes, no)
                    }
                    Op::Call {
                        dst,
                        frame: registers,
                        args,
                        entry,
                        next,
                    } => {
                        let depth = machine.callers.len() + 1;
                        let callee = base + usize::from(registers) + 1;
                        if depth > room || callee > u32::MAX as usize {
                            leave!();
                        }
                        let values = read!(args);
                        machine.callers.push(Caller {
                            base: base as u32,
                            next,
                            dst,
                        });
                        deepest = deepest.max(depth);
                        base = callee;
                        if machine.words.len() < base + WINDOW {
                            let length = (base + WINDOW).max(2 * machine.words.len());
                            machine.words.resize(length, 0);
                        }
                        frame = window(&mut machine.words, base);
                        write!(values);
                        enter!(entry)
                    }
                    Op::TailCall { args, entry } => {
                        let values = read!(args);
                        write!(values);
                        enter!(entry)
                    }
                    Op::Return { src } => deliver!(frame[usize::from(src)]),
                    Op::ReturnImm { value } => deliver!(value as usize),
                }
            }
        };

        peak = peak.max(allowance.depth + deepest as u64);
        allowance.steps = allowance.max_steps - left;
        allowance.peak = peak;
        machine.left_early(function);
        for index in 0..machine.callers.len() {
            let caller = machine.callers[index];
            let block = &self.blocks[usize::from(caller.next)];
            hand(Handed {
                function: block.function as usize,
                pc: block.pc as usize,
                awaits: Some(u16::from(caller.dst)),
                words: &machine.words[caller.base as usize..],
                literals: &self.literals[block.function as usize],
            });
        }
        machine.callers.clear();
        hand(Handed {
            function: function_at as usize,
            pc: pc_at as usize,
            awaits: None,
            words: &machine.words[base..],
            literals: &self.literals[function_at as usize],
        });
        Exit::Early
    }
}
