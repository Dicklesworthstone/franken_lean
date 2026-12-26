//! Where each of the program's registers lives while the lane runs its function.
//!
//! The program writes a register once and seldom reads it for long, so a function
//! with hundreds of registers needs a few dozen places. A word that is a literal or
//! a copy needs none at all. Every other register gets a place that is free from
//! where it is written until it is last read or emptied. Its writing comes before
//! every reading on every path, so whatever is alive where a stretch of instructions
//! begins already has its place, and taking the first free place is always right.
//!
//! A register that a function passes on as a parameter, most of all to its own next
//! turn, takes that parameter's place whenever it is free: then nothing moves.

use super::super::fast_loop::FastOp;
use super::cells::Cells;
use super::fixed::{Fixed, Width};
use super::kinds::{Body, Next, RegisterSet, Tables, Use};
use super::{Reg, WINDOW};

/// Literals that an instruction needs in registers are put past everything else.
pub(super) const SCRATCH: usize = 4;

/// A value that belongs to the instructions reading it and needs no place.
#[derive(Clone, Copy, Debug)]
pub(super) enum Literal {
    /// A number of one limb, which may be too large for a word.
    Number(u64),
    /// An integer of 64 bits.
    Wide(u64),
}

/// Where a register of the program is when its frame is handed back.
#[derive(Clone, Copy, Debug)]
pub(super) enum Home {
    Literal(Literal),
    /// A small number.
    Word(Reg),
    /// An integer of 64 bits.
    Wide(Reg),
    Object(Reg),
}

pub(super) struct Plan {
    /// By register, what holds its value.
    pub(super) homes: Vec<Home>,
    /// How often each register is read.
    pub(super) reads: Vec<u32>,
    /// In how many places each register is written.
    pub(super) defined: Vec<u32>,
    /// Ways to reach each instruction.
    pub(super) arrivals: Vec<u32>,
    /// The objects each instruction may find.
    pub(super) holds: Vec<RegisterSet>,
    pub(super) cells: Cells,
    /// The places of a frame that outlast an instruction.
    pub(super) frame: usize,
}

/// By register: another name for a word, or nothing.
struct Names {
    literal: Vec<Option<Literal>>,
    /// The register whose word this one's is; itself if it is no copy.
    root: Vec<u16>,
}

impl Names {
    fn of(body: &Body<'_>, words: &RegisterSet, tables: Tables<'_>) -> Self {
        let registers = body.source.registers;
        let once =
            |register: u16| body.defined[usize::from(register)] == 1 && words.contains(register);
        let mut literal = vec![None; registers];
        let mut copied: Vec<Option<u16>> = vec![None; registers];
        for op in &body.source.code {
            match *op {
                FastOp::NatSmall { dst, value } | FastOp::NatBig { dst, value } if once(dst) => {
                    literal[usize::from(dst)] = Some(Literal::Number(value));
                }
                FastOp::Native { dst, site } if once(dst) => {
                    let native = &tables.natives[site as usize];
                    if let Some(Fixed::FromNumber(width)) = native.fixed()
                        && let Some(Literal::Number(value)) =
                            literal[usize::from(native.operands()[0].0)]
                    {
                        literal[usize::from(dst)] = Some(lowest_bits(value, width));
                    }
                }
                FastOp::Copy { dst, src } | FastOp::Move { dst, src }
                    if dst != src && once(dst) && once(src) =>
                {
                    copied[usize::from(dst)] = Some(src);
                }
                _ => {}
            }
        }
        let mut root: Vec<u16> = (0..registers as u16).collect();
        for register in 0..registers {
            let mut at = register as u16;
            // Code that cannot run may name registers in a circle.
            for _ in 0..=registers {
                match copied[usize::from(at)] {
                    Some(source) => at = source,
                    None => break,
                }
            }
            if copied[usize::from(at)].is_none() {
                root[register] = at;
                literal[register] = literal[usize::from(at)];
            }
        }
        Self { literal, root }
    }

    /// The register that has to hold this one's word, if any has to.
    fn stored(&self, register: u16) -> Option<u16> {
        self.literal[usize::from(register)]
            .is_none()
            .then(|| self.root[usize::from(register)])
    }
}

/// The integer of this width that a number of one limb becomes.
fn lowest_bits(number: u64, width: Width) -> Literal {
    if width.is_boxed() {
        Literal::Wide(number)
    } else {
        Literal::Number(number & width.largest() as u64)
    }
}

fn successors(next: Next, pc: usize) -> [Option<usize>; 2] {
    match next {
        Next::Following => [Some(pc + 1), None],
        Next::Jump(target) => [Some(target as usize), None],
        Next::Branch(zero, nonzero) => [Some(zero as usize), Some(nonzero as usize)],
        Next::Return(_) | Next::TailCall(_) | Next::Leave => [None, None],
    }
}

/// Whether the instruction only empties a word, which takes no work and no value.
fn drops_word(op: &FastOp, words: &RegisterSet) -> bool {
    matches!(op, FastOp::Drop { src } if words.contains(*src))
}

/// For each instruction, the words read after it. Where the general loop takes over,
/// it may read all that `holds` lists.
fn words_after(
    body: &Body<'_>,
    words: &RegisterSet,
    names: &Names,
    holds: &[RegisterSet],
) -> Vec<RegisterSet> {
    let registers = body.source.registers;
    let count = body.effects.len();
    let mut before = vec![RegisterSet::empty(registers); count + 1];
    let mut after = before.clone();
    let mut changed = true;
    // One round settles code without backward jumps, two show it.
    while changed {
        changed = false;
        for (pc, effect) in body.effects.iter().enumerate().rev() {
            for next in successors(effect.next, pc).into_iter().flatten() {
                changed |= after[pc].absorb(&before[next]);
            }
            let mut alive = after[pc].clone();
            if let Some((register, _)) = effect.writes
                && words.contains(register)
                && names.root[usize::from(register)] == register
            {
                alive.remove(register);
            }
            let mut read = |register: u16| {
                if words.contains(register)
                    && let Some(stored) = names.stored(register)
                {
                    alive.insert(stored);
                }
            };
            if let Next::Leave = effect.next {
                holds[pc].iter().for_each(read);
            } else if !drops_word(&body.source.code[pc], words) {
                effect
                    .reads
                    .iter()
                    .for_each(|(register, _)| read(*register));
            }
            changed |= before[pc].absorb(&alive);
        }
    }
    after
}

/// By register: the parameter it becomes, here or under another name.
fn becomes(body: &Body<'_>, names: &Names) -> Vec<Option<u16>> {
    let mut becomes = vec![None; body.source.registers];
    for effect in &body.effects {
        if let Next::TailCall(_) = effect.next {
            for (register, how) in &effect.reads {
                if let Use::Pass { parameter, .. } = how {
                    let register = names.root[usize::from(*register)];
                    becomes[usize::from(register)].get_or_insert(*parameter);
                }
            }
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for op in body.source.code.iter().rev() {
            if let FastOp::Move { dst, src } = *op
                && becomes[usize::from(src)].is_none()
                && becomes[usize::from(dst)].is_some()
            {
                becomes[usize::from(src)] = becomes[usize::from(dst)];
                changed = true;
            }
        }
    }
    becomes
}

impl Plan {
    /// `None` when a frame would not fit into one window.
    pub(super) fn of(
        body: &Body<'_>,
        words: &RegisterSet,
        wide: &RegisterSet,
        tables: Tables<'_>,
    ) -> Option<Self> {
        let source = body.source;
        let count = body.effects.len();
        let mut reads = vec![0u32; source.registers];
        let mut arrivals = vec![0u32; count + 1];
        arrivals[0] = 1;
        for (pc, effect) in body.effects.iter().enumerate() {
            if !drops_word(&source.code[pc], words) {
                for (register, _) in &effect.reads {
                    reads[usize::from(*register)] += 1;
                }
            }
            for next in successors(effect.next, pc).into_iter().flatten() {
                arrivals[next] += 1;
            }
        }
        let names = Names::of(body, words, tables);
        let mut holds = body.holds();
        let after = words_after(body, words, &names, &holds);
        for held in &mut holds {
            held.remove_all(words);
        }
        let places = places(body, words, &names, &holds, &after)?;
        let used = places.iter().flatten().max().map_or(0, |place| place + 1);
        let used = used.max(source.arity);
        // The last place breaks circles of parameters.
        let room = WINDOW.checked_sub(used + SCRATCH + 1)?;
        let cells = Cells::of(body, words, &arrivals, used, room);
        let frame = used + cells.registers;
        let homes = (0..source.registers as u16)
            .map(|register| {
                let place = |register: u16| places[usize::from(register)].unwrap_or(0) as Reg;
                if !words.contains(register) {
                    return Home::Object(place(register));
                }
                match names.literal[usize::from(register)] {
                    Some(literal) => Home::Literal(literal),
                    None if wide.contains(register) => {
                        Home::Wide(place(names.root[usize::from(register)]))
                    }
                    None => Home::Word(place(names.root[usize::from(register)])),
                }
            })
            .collect();
        Some(Self {
            homes,
            reads,
            defined: body.defined.clone(),
            arrivals,
            holds,
            cells,
            frame,
        })
    }
}

/// By register: its place, for those that need one and are ever written.
fn places(
    body: &Body<'_>,
    words: &RegisterSet,
    names: &Names,
    holds: &[RegisterSet],
    after: &[RegisterSet],
) -> Option<Vec<Option<usize>>> {
    let source = body.source;
    let defined = &body.defined;
    let count = body.effects.len();
    let becomes = becomes(body, names);
    let mut places: Vec<Option<usize>> = vec![None; source.registers];
    for (parameter, place) in places.iter_mut().enumerate().take(source.arity) {
        *place = Some(parameter);
    }
    // A register written more than once keeps a place to itself.
    let mut own = source.arity;
    for register in source.arity..source.registers {
        if defined[register] > 1 {
            places[register] = Some(own);
            own += 1;
        }
    }
    let shared = own;
    let mut reserved = [false; WINDOW];
    reserved.get_mut(source.arity..shared)?.fill(true);
    for parameter in 0..source.arity {
        reserved[parameter] = defined[parameter] > 1;
    }
    let mut seen = vec![false; count + 1];
    seen[count] = true;
    let mut waiting = vec![0usize];
    while let Some(pc) = waiting.pop() {
        if std::mem::replace(&mut seen[pc], true) {
            continue;
        }
        let effect = &body.effects[pc];
        let next = successors(effect.next, pc);
        waiting.extend(next.into_iter().flatten().filter(|next| !seen[*next]));
        let Some((register, _)) = effect.writes else {
            continue;
        };
        let is_word = words.contains(register);
        let needs_none = is_word && names.stored(register) != Some(register);
        if needs_none || places[usize::from(register)].is_some() {
            continue;
        }
        let mut busy = reserved;
        let mut occupy = |others: &RegisterSet| {
            for other in others.iter().filter(|other| *other != register) {
                if let Some(place) = places[usize::from(other)] {
                    busy[place] = true;
                }
            }
        };
        occupy(&after[pc]);
        for next in next.into_iter().flatten().filter(|next| *next < count) {
            occupy(&holds[next]);
        }
        // Better in the place of the parameter it becomes, or where it already is.
        let parameter = becomes[usize::from(register)].map(usize::from);
        let already = match source.code[pc] {
            FastOp::Move { src, .. } => places[usize::from(src)],
            _ => None,
        };
        let place = [parameter, already]
            .into_iter()
            .flatten()
            .find(|place| busy.get(*place) == Some(&false))
            .or_else(|| busy.iter().position(|busy| !busy))?;
        places[usize::from(register)] = Some(place);
    }
    Some(places)
}
