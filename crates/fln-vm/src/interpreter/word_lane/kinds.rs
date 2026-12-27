//! What each instruction does to its registers, and which registers hold plain words.
//!
//! A register is a word when every way of writing it yields a small number, or every
//! way yields an integer of 64 bits, which other code keeps in a box. An element of
//! an array and a field could be anything; they count as numbers when some
//! instruction uses them as one, and the run leaves the lane if one of them turns out
//! not to be. So do parameters, which can also be wide integers. Every other register
//! holds an object, which may itself be a small number or a box.

use super::super::fast_loop::{FastOp, FastResultKind};
use super::super::native_call::{Direct, NativeCall};
use super::super::wide_call::WideCall;
use super::Source;
use super::fixed::Width;

/// The side tables the fast loop's instructions point into.
#[derive(Clone, Copy)]
pub(in super::super) struct Tables<'a> {
    pub(in super::super) natives: &'a [NativeCall],
    pub(in super::super) wide: &'a [WideCall],
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct RegisterSet(Box<[u64]>);

impl RegisterSet {
    pub(super) fn empty(registers: usize) -> Self {
        Self(vec![0; registers.div_ceil(64)].into())
    }

    pub(super) fn contains(&self, register: u16) -> bool {
        self.0
            .get(usize::from(register) / 64)
            .is_some_and(|word| word >> (register % 64) & 1 != 0)
    }

    /// Whether the register was not there before.
    pub(super) fn insert(&mut self, register: u16) -> bool {
        let is_new = !self.contains(register);
        self.0[usize::from(register) / 64] |= 1 << (register % 64);
        is_new
    }

    /// Whether the register was there before.
    pub(super) fn remove(&mut self, register: u16) -> bool {
        let was_there = self.contains(register);
        self.0[usize::from(register) / 64] &= !(1 << (register % 64));
        was_there
    }

    pub(super) fn clear(&mut self) {
        self.0.fill(0);
    }

    pub(super) fn remove_all(&mut self, others: &Self) {
        for (word, other) in self.0.iter_mut().zip(&others.0) {
            *word &= !other;
        }
    }

    /// Whether anything was new.
    pub(super) fn absorb(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for (word, more) in self.0.iter_mut().zip(&other.0) {
            changed |= more & !*word != 0;
            *word |= more;
        }
        changed
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = u16> + '_ {
        self.0.iter().enumerate().flat_map(|(index, word)| {
            let mut left = *word;
            std::iter::from_fn(move || {
                let bit = (left != 0).then(|| left.trailing_zeros())?;
                left &= left - 1;
                Some((64 * index) as u16 + bit as u16)
            })
        })
    }
}

/// How an instruction reads a register.
#[derive(Clone, Copy, Debug)]
pub(super) enum Use {
    /// As a small number.
    Number,
    /// As a number, and the register is empty afterwards.
    GiveNumber,
    /// As an integer of 64 bits.
    Wide,
    /// The register keeps what it holds.
    Look,
    /// The register is empty afterwards.
    Take,
    /// As a parameter of a function.
    Pass {
        callee: usize,
        parameter: u16,
        taken: bool,
    },
}

/// What an instruction puts into the register it writes.
#[derive(Clone, Copy, Debug)]
pub(super) enum Made {
    Number,
    Wide,
    Object,
    /// A part of an object: a number where it is wanted as one.
    Part,
    /// Whatever this register held.
    Same(u16),
    /// Whatever this function returns.
    Result(usize),
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Next {
    Following,
    Jump(u32),
    Branch(u32, u32),
    Return(FastResultKind),
    TailCall(usize),
    /// The general loop performs this instruction.
    Leave,
}

pub(super) struct Effect {
    pub(super) reads: Vec<(u16, Use)>,
    pub(super) writes: Option<(u16, Made)>,
    pub(super) next: Next,
}

/// The registers a call passes, and which of them it empties.
pub(super) fn arguments(op: &FastOp, tables: Tables<'_>) -> Option<(usize, Vec<(u16, bool)>)> {
    let small = |args: &[u16; 4], arity: u8, mask: u8| {
        args[..usize::from(arity)]
            .iter()
            .enumerate()
            .map(|(index, register)| (*register, mask >> index & 1 != 0))
            .collect()
    };
    match op {
        FastOp::CallSmall {
            func,
            arity,
            consume_mask,
            args,
            ..
        } => Some((usize::from(*func), small(args, *arity, *consume_mask))),
        FastOp::TailCallSmall {
            func, arity, args, ..
        } => Some((usize::from(*func), small(args, *arity, u8::MAX))),
        FastOp::CallWide { site, .. } | FastOp::TailCallWide { site } => {
            let call = tables.wide.get(*site as usize)?;
            Some((call.callee, call.registers().collect()))
        }
        _ => None,
    }
}

/// How an operand of this width is read.
fn read_as(width: Option<Width>, taken: bool) -> Use {
    match width {
        Some(width) if width.is_boxed() => Use::Wide,
        _ if taken => Use::GiveNumber,
        _ => Use::Number,
    }
}

impl Effect {
    /// `once` tells whether a register is written in one place only.
    fn of(op: &FastOp, tables: Tables<'_>, once: impl Fn(u16) -> bool) -> Self {
        let mut reads = Vec::new();
        let mut writes = None;
        let mut next = Next::Following;
        match *op {
            FastOp::NatSmall { dst, .. } => writes = Some((dst, Made::Number)),
            // Written once it is a literal, which needs no register.
            FastOp::NatBig { dst, .. } if once(dst) => writes = Some((dst, Made::Number)),
            FastOp::NatBig { dst, .. } => writes = Some((dst, Made::Object)),
            FastOp::Constant { dst, .. }
            | FastOp::Literal { dst, .. }
            | FastOp::CtorEmpty { dst, .. } => {
                writes = Some((dst, Made::Object));
            }
            FastOp::Copy { dst, src } => {
                reads.push((src, Use::Look));
                writes = Some((dst, Made::Same(src)));
            }
            FastOp::Move { dst, src } => {
                reads.push((src, Use::Take));
                writes = Some((dst, Made::Same(src)));
            }
            FastOp::Drop { src } => reads.push((src, Use::Take)),
            FastOp::Jump { target } => next = Next::Jump(target),
            FastOp::JumpIfZero {
                cond,
                zero,
                nonzero,
            } => {
                reads.push((cond, Use::Number));
                next = Next::Branch(zero, nonzero);
            }
            FastOp::ScalarTagTest { dst, src, .. }
            | FastOp::CtorTest { dst, src, .. }
            | FastOp::CtorLayoutTest { dst, src, .. }
            | FastOp::CtorShapeTest { dst, src, .. } => {
                reads.push((src, Use::Look));
                writes = Some((dst, Made::Number));
            }
            FastOp::CtorField { dst, src, .. } | FastOp::CtorFieldDynamic { dst, src, .. } => {
                reads.push((src, Use::Look));
                writes = Some((dst, Made::Part));
            }
            FastOp::CtorSmall {
                dst, arity, fields, ..
            } => {
                reads.extend(fields[..usize::from(arity)].iter().map(|r| (*r, Use::Look)));
                writes = Some((dst, Made::Object));
            }
            FastOp::NatBinOp { dst, a, b, .. } => {
                reads.extend([(a, Use::Number), (b, Use::Number)]);
                writes = Some((dst, Made::Number));
            }
            FastOp::NatUnOp { dst, a, .. } => {
                reads.push((a, Use::Number));
                writes = Some((dst, Made::Number));
            }
            FastOp::Native { dst, site }
                if let Some(fixed) = tables.natives[site as usize].fixed() =>
            {
                let operands = tables.natives[site as usize].operands().iter();
                reads.extend(
                    operands.map(|(register, taken)| (*register, read_as(fixed.takes(), *taken))),
                );
                let is_wide = fixed.gives().is_some_and(Width::is_boxed);
                writes = Some((dst, if is_wide { Made::Wide } else { Made::Number }));
            }
            FastOp::Native { dst, site } => {
                let native = &tables.natives[site as usize];
                let index = match native.direct() {
                    Some(Direct::Get | Direct::Set) => Some(1),
                    Some(Direct::GetOrDefault) => Some(2),
                    Some(
                        Direct::Size
                        | Direct::Push
                        | Direct::Append
                        | Direct::Word
                        | Direct::Digits,
                    )
                    | None => None,
                };
                reads.extend(native.operands().iter().enumerate().map(
                    |(operand, (register, taken))| {
                        let how = if Some(operand) == index {
                            Use::Number
                        } else if *taken {
                            Use::Take
                        } else {
                            Use::Look
                        };
                        (*register, how)
                    },
                ));
                let made = match native.direct() {
                    Some(Direct::Size) => Made::Number,
                    Some(Direct::Get | Direct::GetOrDefault) => Made::Part,
                    Some(
                        Direct::Set | Direct::Push | Direct::Append | Direct::Word | Direct::Digits,
                    ) => Made::Object,
                    None if native.answers_a_small_number() => Made::Number,
                    None => Made::Object,
                };
                writes = Some((dst, made));
            }
            FastOp::CallSmall { dst, .. } | FastOp::CallWide { dst, .. } => {
                if let Some((callee, registers)) = arguments(op, tables) {
                    reads.extend(passed(callee, registers));
                    writes = Some((dst, Made::Result(callee)));
                } else {
                    next = Next::Leave;
                }
            }
            FastOp::TailCallSmall { .. } | FastOp::TailCallWide { .. } => {
                if let Some((callee, registers)) = arguments(op, tables) {
                    reads.extend(passed(callee, registers));
                    next = Next::TailCall(callee);
                } else {
                    next = Next::Leave;
                }
            }
            FastOp::Return { src, result_kind } => {
                reads.push((src, Use::Take));
                next = Next::Return(result_kind);
            }
            // The fused forms are made after the lane has taken its copy.
            _ => next = Next::Leave,
        }
        Self {
            reads,
            writes,
            next,
        }
    }
}

fn passed(callee: usize, registers: Vec<(u16, bool)>) -> impl Iterator<Item = (u16, Use)> {
    registers
        .into_iter()
        .enumerate()
        .map(move |(parameter, (register, taken))| {
            let parameter = parameter as u16;
            (
                register,
                Use::Pass {
                    callee,
                    parameter,
                    taken,
                },
            )
        })
}

/// A function, instruction by instruction.
pub(super) struct Body<'a> {
    pub(super) source: &'a Source,
    pub(super) effects: Vec<Effect>,
    /// By register: in how many places it is written, the call being one for a parameter.
    pub(super) defined: Vec<u32>,
}

impl<'a> Body<'a> {
    pub(super) fn of(source: &'a Source, tables: Tables<'_>) -> Self {
        let effects = |once: &dyn Fn(u16) -> bool| -> Vec<Effect> {
            let code = source.code.iter();
            code.map(|op| Effect::of(op, tables, once)).collect()
        };
        let mut defined = vec![0u32; source.registers];
        defined[..source.arity].fill(1);
        for (register, _) in effects(&|_| true).iter().filter_map(|effect| effect.writes) {
            defined[usize::from(register)] += 1;
        }
        let effects = effects(&|register| defined[usize::from(register)] == 1);
        Self {
            source,
            effects,
            defined,
        }
    }

    /// For each instruction, the registers written before it and not emptied since.
    pub(super) fn holds(&self) -> Vec<RegisterSet> {
        let mut holds = vec![RegisterSet::empty(self.source.registers); self.effects.len()];
        let mut seen = vec![false; self.effects.len()];
        for parameter in 0..self.source.arity as u16 {
            holds[0].insert(parameter);
        }
        let mut waiting = vec![0usize];
        while let Some(pc) = waiting.pop() {
            seen[pc] = true;
            let effect = &self.effects[pc];
            let mut after = holds[pc].clone();
            for (register, how) in &effect.reads {
                if matches!(
                    how,
                    Use::Take | Use::GiveNumber | Use::Pass { taken: true, .. }
                ) {
                    after.remove(*register);
                }
            }
            if let Some((register, _)) = effect.writes {
                after.insert(register);
            }
            let mut arrive = |target: usize| {
                if target < holds.len() && (holds[target].absorb(&after) || !seen[target]) {
                    waiting.push(target);
                }
            };
            match effect.next {
                Next::Following => arrive(pc + 1),
                Next::Jump(target) => arrive(target as usize),
                Next::Branch(zero, nonzero) => {
                    arrive(zero as usize);
                    arrive(nonzero as usize);
                }
                Next::Return(_) | Next::TailCall(_) | Next::Leave => {}
            }
        }
        holds
    }
}

/// What a register or a result is while the lane runs.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Kind {
    /// A small number, as a word.
    Number,
    /// An integer of 64 bits, as a word.
    Wide,
    Object,
}

pub(super) struct Kinds {
    /// By function: the registers that hold words of either kind.
    pub(super) words: Vec<RegisterSet>,
    /// By function: those of them that hold wide integers.
    pub(super) wide: Vec<RegisterSet>,
    /// By function: what it returns.
    pub(super) results: Vec<Kind>,
}

/// Which kinds of word something could still be. If neither is left, it is an object.
#[derive(Clone, Copy, Eq, PartialEq)]
struct Could {
    number: bool,
    wide: bool,
}

impl Could {
    const NEITHER: Self = Self {
        number: false,
        wide: false,
    };
    const EITHER: Self = Self {
        number: true,
        wide: true,
    };

    const fn and(self, other: Self) -> Self {
        Self {
            number: self.number && other.number,
            wide: self.wide && other.wide,
        }
    }

    /// Whether this rules anything out that was possible before.
    fn narrow(&mut self, other: Self) -> bool {
        let before = *self;
        *self = before.and(other);
        before != *self
    }

    /// What nothing has decided is never written, or only from itself.
    const fn settled(self) -> Kind {
        if self.number {
            Kind::Number
        } else if self.wide {
            Kind::Wide
        } else {
            Kind::Object
        }
    }
}

impl Kinds {
    /// `bodies` lists the functions the lane translates; calls of others leave it.
    pub(super) fn of(bodies: &[Option<Body<'_>>]) -> Self {
        let numbers = wanted(bodies, |how| matches!(how, Use::Number | Use::GiveNumber));
        let wides = wanted(bodies, |how| matches!(how, Use::Wide));
        let mut registers: Vec<Vec<Could>> = bodies
            .iter()
            .enumerate()
            .map(|(function, body)| {
                let Some(body) = body else { return Vec::new() };
                let mut registers = vec![Could::EITHER; body.source.registers];
                for (parameter, could) in registers[..body.source.arity].iter_mut().enumerate() {
                    let number = numbers[function].contains(parameter as u16);
                    let wide = !number && wides[function].contains(parameter as u16);
                    *could = Could { number, wide };
                }
                registers
            })
            .collect();
        let mut results: Vec<Could> = bodies
            .iter()
            .map(|body| match body {
                Some(_) => Could::EITHER,
                None => Could::NEITHER,
            })
            .collect();
        // Each round only ever rules kinds out.
        let mut changed = true;
        while changed {
            changed = false;
            for (function, body) in bodies.iter().enumerate() {
                let Some(body) = body else { continue };
                let registers = &mut registers[function];
                for effect in &body.effects {
                    if let Some((register, made)) = effect.writes {
                        let could = match made {
                            Made::Number => Could {
                                number: true,
                                wide: false,
                            },
                            Made::Wide => Could {
                                number: false,
                                wide: true,
                            },
                            Made::Object => Could::NEITHER,
                            Made::Part => Could {
                                number: numbers[function].contains(register),
                                wide: false,
                            },
                            Made::Same(source) => registers[usize::from(source)],
                            Made::Result(callee) => {
                                results.get(callee).copied().unwrap_or(Could::NEITHER)
                            }
                        };
                        let register = &mut registers[usize::from(register)];
                        changed |= register.narrow(could);
                        // One register cannot receive some results as words, others as objects.
                        if let Made::Result(callee) = made
                            && let Some(result) = results.get_mut(callee)
                        {
                            changed |= result.narrow(*register);
                        }
                    }
                    match effect.next {
                        Next::Return(kind) => {
                            let promised = Could {
                                number: !matches!(kind, FastResultKind::Owned),
                                wide: admits_box(kind),
                            };
                            let returned = effect
                                .reads
                                .iter()
                                .map(|(register, _)| registers[usize::from(*register)])
                                .fold(promised, Could::and);
                            changed |= results[function].narrow(returned);
                        }
                        // The callee answers this function's caller.
                        Next::TailCall(callee) => {
                            let answer = results.get(callee).copied().unwrap_or(Could::NEITHER);
                            changed |= results[function].narrow(answer);
                            let answer = results[function];
                            if let Some(result) = results.get_mut(callee) {
                                changed |= result.narrow(answer);
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        let those = |chosen: fn(Kind) -> bool| -> Vec<RegisterSet> {
            registers
                .iter()
                .map(|registers| {
                    let mut set = RegisterSet::empty(registers.len());
                    for (register, could) in registers.iter().enumerate() {
                        if chosen(could.settled()) {
                            set.insert(register as u16);
                        }
                    }
                    set
                })
                .collect()
        };
        Self {
            words: those(|kind| kind != Kind::Object),
            wide: those(|kind| kind == Kind::Wide),
            results: results.into_iter().map(Could::settled).collect(),
        }
    }

    pub(super) fn of_register(&self, function: usize, register: u16) -> Kind {
        if self.wide[function].contains(register) {
            Kind::Wide
        } else if self.words[function].contains(register) {
            Kind::Number
        } else {
            Kind::Object
        }
    }
}

/// Whether a function that promises such a result may return a box.
pub(super) const fn admits_box(kind: FastResultKind) -> bool {
    matches!(kind, FastResultKind::Owned | FastResultKind::Erased)
}

/// By function: the registers some instruction uses in this way, directly or through a
/// copy or a parameter.
fn wanted(bodies: &[Option<Body<'_>>], uses: impl Fn(&Use) -> bool) -> Vec<RegisterSet> {
    let mut callers = vec![Vec::new(); bodies.len()];
    for (function, body) in bodies.iter().enumerate() {
        for (_, how) in body
            .iter()
            .flat_map(|body| &body.effects)
            .flat_map(|e| &e.reads)
        {
            if let Use::Pass { callee, .. } = how
                && let Some(callers) = callers.get_mut(*callee)
                && callers.last() != Some(&function)
            {
                callers.push(function);
            }
        }
    }
    let mut wanted: Vec<_> = bodies
        .iter()
        .map(|body| RegisterSet::empty(body.as_ref().map_or(0, |body| body.source.registers)))
        .collect();
    let mut waiting: Vec<usize> = (0..bodies.len()).collect();
    while let Some(function) = waiting.pop() {
        let Some(body) = &bodies[function] else {
            continue;
        };
        let mut found = false;
        loop {
            let mut changed = false;
            for effect in body.effects.iter().rev() {
                for (register, how) in &effect.reads {
                    let is_wanted = match how {
                        Use::Pass {
                            callee, parameter, ..
                        } => wanted
                            .get(*callee)
                            .is_some_and(|wanted| wanted.contains(*parameter)),
                        how => uses(how),
                    };
                    if is_wanted {
                        changed |= wanted[function].insert(*register);
                    }
                }
                if let Some((register, Made::Same(source))) = effect.writes
                    && wanted[function].contains(register)
                {
                    changed |= wanted[function].insert(source);
                }
            }
            found |= changed;
            if !changed {
                break;
            }
        }
        if found {
            waiting.extend(&callers[function]);
        }
    }
    wanted
}
