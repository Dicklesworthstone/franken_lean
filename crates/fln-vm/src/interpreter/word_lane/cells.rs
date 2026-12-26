//! Which constructors are built in the memory of one that was just taken apart.
//!
//! `map`, `insert` and every other function that rebuilds what it reads drops a
//! cell and soon after makes one of the same size. When nothing else holds the old
//! cell, the new one can be written over it. The pairs are settled here, along
//! every stretch of instructions that runs from its first to its last. Until it is
//! filled again the empty cell waits in a register past the program's own.

use super::super::fast_loop::FastOp;
use super::Reg;
use super::kinds::{Body, Next, RegisterSet};
use std::collections::{BTreeMap, VecDeque};

#[derive(Default)]
pub(super) struct Cells {
    /// By the instruction that drops a cell: its fields, and where its memory waits.
    pub(super) emptied: BTreeMap<u32, (u8, Reg)>,
    /// By the instruction that makes a constructor: where its memory waits.
    pub(super) filled: BTreeMap<u32, Reg>,
    /// How many registers the waiting cells need.
    pub(super) registers: usize,
}

/// The drops after a constructor that only release its own fields, so that the
/// fields can move into it instead: these registers, and how many instructions.
pub(super) fn fields_dropped(
    code: &[FastOp],
    after: usize,
    fields: &[u16],
    words: &RegisterSet,
) -> (Vec<u16>, usize) {
    let mut taken = Vec::new();
    let mut further = 0;
    while let Some(FastOp::Drop { src }) = code.get(after + further) {
        if !words.contains(*src) {
            let mentions = fields.iter().filter(|field| *field == src).count();
            if mentions != 1 || taken.contains(src) {
                break;
            }
            taken.push(*src);
        }
        further += 1;
    }
    (taken, further)
}

/// By register: how many fields a constructor in it has, where the code tells.
fn sizes(code: &[FastOp], registers: usize) -> Vec<Option<u8>> {
    let mut sizes = vec![None; registers];
    let mut changed = true;
    while changed {
        changed = false;
        for op in code {
            let (register, size) = match *op {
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
                } => (src, u8::try_from(expected_fields).ok()),
                FastOp::CtorSmall { dst, arity, .. } => (dst, Some(arity)),
                FastOp::Copy { dst, src } | FastOp::Move { dst, src } => {
                    (dst, sizes[usize::from(src)])
                }
                _ => continue,
            };
            let known = &mut sizes[usize::from(register)];
            if known.is_none() && size.is_some_and(|size| (1..=4).contains(&size)) {
                *known = size;
                changed = true;
            }
        }
    }
    sizes
}

impl Cells {
    /// `arrivals` counts the ways to reach each instruction. The cells wait in at most
    /// `room` registers from `first` on.
    pub(super) fn of(
        body: &Body<'_>,
        words: &RegisterSet,
        arrivals: &[u32],
        first: usize,
        room: usize,
    ) -> Self {
        let code = &body.source.code;
        let mut cells = Self::default();
        if !code.iter().any(|op| matches!(op, FastOp::CtorSmall { .. })) {
            return cells;
        }
        let sizes = sizes(code, body.source.registers);
        let mut starts = vec![0usize];
        for effect in &body.effects {
            match effect.next {
                Next::Branch(zero, nonzero) => starts.extend([zero as usize, nonzero as usize]),
                Next::Jump(target) if arrivals[target as usize] > 1 => {
                    starts.push(target as usize);
                }
                _ => {}
            }
        }
        starts.sort_unstable();
        starts.dedup();
        for start in starts {
            for (emptied, filled, size, index) in pairs(body, words, arrivals, &sizes, start) {
                if index < room {
                    let register = (first + index) as Reg;
                    cells.registers = cells.registers.max(index + 1);
                    cells.emptied.insert(emptied as u32, (size, register));
                    cells.filled.insert(filled as u32, register);
                }
            }
        }
        cells
    }
}

/// Pair every dropped cell with the next constructor of its size, from `start` on for
/// as long as one instruction can only follow the other: the instruction that empties
/// it, the one that fills it, its size, and which of the waiting places it takes.
fn pairs(
    body: &Body<'_>,
    words: &RegisterSet,
    arrivals: &[u32],
    sizes: &[Option<u8>],
    start: usize,
) -> Vec<(usize, usize, u8, usize)> {
    let code = &body.source.code;
    let mut dropped: VecDeque<(usize, usize, u8)> = VecDeque::new();
    // With the positions along the way at which each cell is emptied and filled.
    let mut found = Vec::new();
    let mut pc = start;
    for position in 0..code.len() {
        match code[pc] {
            FastOp::Drop { src } if !words.contains(src) => {
                if let Some(size) = sizes[usize::from(src)] {
                    dropped.push_back((position, pc, size));
                }
            }
            FastOp::CtorSmall { arity, fields, .. } => {
                if let Some(at) = dropped.iter().position(|(.., size)| *size == arity)
                    && let Some((since, emptied, size)) = dropped.remove(at)
                {
                    found.push((since, position, emptied, pc, size));
                }
                let fields = &fields[..usize::from(arity)];
                pc += fields_dropped(code, pc + 1, fields, words).1;
            }
            _ => {}
        }
        pc = match body.effects[pc].next {
            Next::Following => pc + 1,
            Next::Jump(target) => target as usize,
            _ => break,
        };
        if arrivals.get(pc).is_none_or(|ways| *ways != 1) || pc >= code.len() {
            break;
        }
    }
    // A place is free again once its cell is filled.
    found.sort_unstable();
    let mut busy: Vec<usize> = Vec::new();
    found
        .into_iter()
        .map(|(since, until, emptied, filled, size)| {
            let index = busy.iter().position(|busy| *busy < since);
            let index = index.unwrap_or_else(|| {
                busy.push(0);
                busy.len() - 1
            });
            busy[index] = until;
            (emptied, filled, size, index)
        })
        .collect()
}
