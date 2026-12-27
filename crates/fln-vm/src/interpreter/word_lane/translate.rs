//! From the fast loop's instructions to the lane's.
//!
//! A function never jumps backwards (its loops are calls of itself), and the plan of
//! its registers has settled what needs a place at all, so much falls away here:
//! literals and copies of words, most moves, and drops of words. A test waits for the
//! branch on it, a constructor takes the fields that are dropped after it, and reading
//! the fields of a constructor that is then dropped moves them out.

use super::super::fast_loop::{FastNatBinOp, FastOp, FastResultKind};
use super::super::native_call::Direct;
use super::cells::fields_dropped;
use super::fixed::{Fixed, Width};
use super::kinds::{Kind, Kinds, RegisterSet, Tables, admits_box, arguments};
use super::plan::{Home, Literal, Plan, SCRATCH};
use super::{
    Block, BlockId, CallSite, MAX_SMALL_NAT_USIZE, Make, NativeSite, Op, Open, Origin, Passed, Reg,
    Source, WordProgram, boxed, is_constructor,
};
use std::collections::BTreeMap;

/// Matches any constructor tag, which are all smaller.
pub(super) const ANY_TAG: u8 = u8::MAX;

/// Where an instruction stands: its number, and the steps of its block before it.
#[derive(Clone, Copy)]
struct At {
    pc: u32,
    before: u32,
}

#[derive(Clone, Copy)]
enum Operand {
    Register(Reg),
    Literal(u32),
}

#[derive(Clone, Copy)]
enum Test {
    Numbers {
        op: FastNatBinOp,
        a: Reg,
        right: Operand,
    },
    Tag {
        a: Reg,
        number: u32,
    },
    Constructor {
        a: Reg,
        tag: u8,
        fields: u8,
        bytes: u16,
    },
}

/// A test whose only reader may be the branch that follows it.
#[derive(Clone, Copy)]
struct WaitingTest {
    test: Test,
    register: u16,
    at: At,
}

/// What a parameter of the next turn, or of the function called last, receives.
#[derive(Clone, Copy, Eq, PartialEq)]
enum Incoming {
    Register(Reg),
    Literal(u32),
    /// One of the program's large words: as it is, or as the number or box it stands for.
    Large(u32),
    BoxedWideLiteral(u32),
    /// The number in this register, as an object.
    Boxed(Reg),
    /// The integer of 64 bits in this register, as an object.
    BoxedWide(Reg),
}

/// The integer in `a`, as one of another width.
fn resized(dst: Reg, a: Reg, from: Width, to: Width) -> Op {
    if to.largest() >= from.largest() {
        Op::Copy { dst, src: a }
    } else {
        Op::Narrow { width: to, dst, a }
    }
}

pub(super) struct Builder<'a> {
    program: &'a mut WordProgram,
    tables: Tables<'a>,
    kinds: &'a Kinds,
    function: usize,
    source: &'a Source,
    words: &'a RegisterSet,
    plan: Plan,
    /// Which of the scratch registers was given out last.
    scratched: usize,
    blocks: BTreeMap<u32, BlockId>,
    pending: Vec<(u32, BlockId)>,
    // Of the block at hand:
    test: Option<WaitingTest>,
    /// Objects known to be small numbers, which the words of the same registers hold.
    unboxed: RegisterSet,
    /// Objects known to be boxes, likewise.
    unboxed_wide: RegisterSet,
    /// Numbers that were found to be integers of a width.
    checked: BTreeMap<u16, Width>,
    // Of the whole function:
    /// Registers written once, with an integer of this width.
    widths: BTreeMap<u16, Width>,
}

impl<'a> Builder<'a> {
    pub(super) fn new(
        program: &'a mut WordProgram,
        tables: Tables<'a>,
        kinds: &'a Kinds,
        function: usize,
        source: &'a Source,
        plan: Plan,
    ) -> Self {
        Self {
            program,
            tables,
            kinds,
            function,
            source,
            words: &kinds.words[function],
            unboxed: RegisterSet::empty(source.registers),
            unboxed_wide: RegisterSet::empty(source.registers),
            checked: BTreeMap::new(),
            widths: BTreeMap::new(),
            plan,
            scratched: 0,
            blocks: BTreeMap::new(),
            pending: Vec::new(),
            test: None,
        }
    }

    pub(super) fn translate(mut self, entry: BlockId) {
        self.blocks.insert(0, entry);
        self.pending.push((0, entry));
        while let Some((pc, id)) = self.pending.pop() {
            self.block(pc, id);
        }
        let shape = &mut self.program.shapes[self.function];
        shape.homes = self.plan.homes;
        shape.cells = self.plan.frame - self.plan.cells.registers..self.plan.frame;
    }

    fn block_at(&mut self, pc: u32) -> BlockId {
        if let Some(id) = self.blocks.get(&pc) {
            return *id;
        }
        let id = self.program.reserve_block(self.function as u32, pc);
        self.blocks.insert(pc, id);
        self.pending.push((pc, id));
        id
    }

    /// Until its block is complete, an origin's `refund` counts the steps before it.
    fn emit(&mut self, at: At, op: Op) {
        self.program.ops.push(op);
        self.program.origins.push(Origin {
            pc: at.pc,
            refund: at.before,
            function: self.function as u32,
        });
    }

    /// Carry out what waits, before anything that does not take part in it.
    fn settle(&mut self) {
        if let Some(WaitingTest { test, register, at }) = self.test.take() {
            let dst = self.place(register);
            match test {
                Test::Numbers { op, a, right } => self.binary(at, op, dst, a, right),
                Test::Tag { a, number } => self.emit(at, Op::TestTag { dst, a, number }),
                Test::Constructor {
                    a,
                    tag,
                    fields,
                    bytes,
                } => self.emit(
                    at,
                    Op::TestConstructor {
                        dst,
                        a,
                        tag,
                        fields,
                        bytes,
                    },
                ),
            }
            self.wrote_word(at, register);
        }
    }

    /// The place of a register's value. A literal has none.
    fn place(&self, register: u16) -> Reg {
        match self.plan.homes[usize::from(register)] {
            Home::Word(place) | Home::Wide(place) | Home::Object(place) => place,
            Home::Literal(_) => unreachable!("a literal is part of the instruction that reads it"),
        }
    }

    /// A register for a number that one instruction needs in a register.
    fn scratch(&mut self) -> Reg {
        self.scratched = (self.scratched + 1) % SCRATCH;
        (self.plan.frame + self.scratched) as Reg
    }

    fn is_word(&self, register: u16) -> bool {
        self.words.contains(register)
    }

    fn kind(&self, register: u16) -> Kind {
        self.kinds.of_register(self.function, register)
    }

    fn literal(&self, register: u16) -> Option<Literal> {
        match self.plan.homes[usize::from(register)] {
            Home::Literal(literal) => Some(literal),
            Home::Word(_) | Home::Wide(_) | Home::Object(_) => None,
        }
    }

    /// The number that is always in this register, if an instruction has room for it.
    fn literal_of(&self, register: u16) -> Option<u32> {
        match self.literal(register) {
            Some(Literal::Number(value)) => u32::try_from(value).ok(),
            _ => None,
        }
    }

    /// Where instructions find a word they have no room for.
    fn large(&mut self, value: u64) -> u32 {
        self.program.large.push(value);
        (self.program.large.len() - 1) as u32
    }

    fn set(&mut self, at: At, dst: Reg, value: u64) {
        let op = match u32::try_from(value) {
            Ok(value) => Op::Set { dst, value },
            Err(_) => Op::SetLarge {
                dst,
                index: self.large(value),
            },
        };
        self.emit(at, op);
    }

    fn set_object(&mut self, at: At, dst: Reg, literal: Literal) {
        let op = match literal {
            Literal::Number(value) => match u32::try_from(value) {
                Ok(value) => Op::SetObj { dst, value },
                Err(_) => Op::SetObjLarge {
                    dst,
                    index: self.large(value),
                },
            },
            Literal::Wide(value) => Op::SetObjWide {
                dst,
                index: self.large(value),
            },
        };
        self.emit(at, op);
    }

    fn loaded(&mut self, at: At, value: u64) -> Reg {
        let dst = self.scratch();
        self.set(at, dst, value);
        dst
    }

    /// What was found out about the value of a register, which is written again.
    fn forget(&mut self, register: u16) {
        self.unboxed.remove(register);
        self.unboxed_wide.remove(register);
        self.checked.remove(&register);
    }

    /// The place of this register's number, which an object must turn out to be.
    fn word(&mut self, at: At, register: u16) -> Reg {
        match self.literal(register) {
            Some(Literal::Number(value)) if value <= MAX_SMALL_NAT_USIZE as u64 => {
                return self.loaded(at, value);
            }
            Some(_) => {
                self.emit(at, Op::Leave);
                return self.scratch();
            }
            None => {}
        }
        let place = self.place(register);
        match self.kind(register) {
            Kind::Number => {}
            Kind::Wide => self.emit(at, Op::Leave),
            Kind::Object => {
                if self.unboxed.insert(register) {
                    let (dst, src) = (place, place);
                    self.emit(at, Op::Unbox { dst, src });
                }
            }
        }
        place
    }

    /// The place of this register's integer of 64 bits, which an object must be the box of.
    fn wide(&mut self, at: At, register: u16) -> Reg {
        match self.literal(register) {
            Some(Literal::Wide(value)) => return self.loaded(at, value),
            Some(Literal::Number(_)) => {
                self.emit(at, Op::Leave);
                return self.scratch();
            }
            None => {}
        }
        let place = self.place(register);
        match self.kind(register) {
            Kind::Number => self.emit(at, Op::Leave),
            Kind::Wide => {}
            Kind::Object => {
                if self.unboxed_wide.insert(register) {
                    let (dst, src) = (place, place);
                    self.emit(at, Op::UnboxWide { dst, src });
                }
            }
        }
        place
    }

    /// The place of this register's integer of so many bits.
    fn integer(&mut self, at: At, register: u16, width: Width) -> Reg {
        if width.is_boxed() {
            return self.wide(at, register);
        }
        let a = self.word(at, register);
        let fits = |known: Option<&Width>| known.is_some_and(|k| k.largest() <= width.largest());
        let is_known = match self.literal(register) {
            Some(Literal::Number(value)) => value <= width.largest() as u64,
            _ => fits(self.widths.get(&register)) || fits(self.checked.get(&register)),
        };
        if !is_known {
            self.emit(at, Op::Within { width, a });
            self.checked.insert(register, width);
        }
        a
    }

    /// The integer of so many bits that is always in this register.
    fn integer_literal(&self, register: u16, width: Width) -> Option<u64> {
        match self.literal(register)? {
            Literal::Wide(value) => width.is_boxed().then_some(value),
            Literal::Number(value) => {
                (!width.is_boxed() && value <= width.largest() as u64).then_some(value)
            }
        }
    }

    /// An integer has just been written to a register that may have to hold an object.
    fn wrote_integer(&mut self, at: At, register: u16, width: Width) {
        if width.is_boxed() {
            self.forget(register);
            if self.kind(register) == Kind::Object {
                let (dst, src) = (self.place(register), self.place(register));
                self.emit(at, Op::BoxWide { dst, src });
            }
            return;
        }
        self.wrote_word(at, register);
        if self.plan.defined[usize::from(register)] == 1 {
            self.widths.insert(register, width);
        }
    }

    fn operand(&mut self, at: At, register: u16) -> Operand {
        match self.literal_of(register) {
            Some(value) => Operand::Literal(value),
            None => Operand::Register(self.word(at, register)),
        }
    }

    /// A number has just been written to a register that may have to hold an object.
    fn wrote_word(&mut self, at: At, register: u16) {
        self.forget(register);
        if !self.is_word(register) {
            let place = self.place(register);
            self.emit(
                at,
                Op::Box {
                    dst: place,
                    src: place,
                },
            );
        }
    }

    fn binary(&mut self, at: At, op: FastNatBinOp, dst: Reg, a: Reg, right: Operand) {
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
        self.emit(at, op);
    }

    fn wait_for_branch(&mut self, at: At, dst: u16, test: Test) {
        self.test = Some(WaitingTest {
            test,
            register: dst,
            at,
        });
        self.forget(dst);
    }

    fn constructor_test(
        &mut self,
        at: At,
        dst: u16,
        src: u16,
        tag: u8,
        fields: u16,
        bytes: Option<u16>,
    ) {
        self.settle();
        let fields = u8::try_from(fields).ok();
        match fields {
            // An object is never of zero bytes, so zero can stand for any size.
            Some(fields) if self.kind(src) == Kind::Object && bytes != Some(0) => {
                let test = Test::Constructor {
                    a: self.place(src),
                    tag,
                    fields,
                    bytes: bytes.unwrap_or(0),
                };
                self.wait_for_branch(at, dst, test);
            }
            // No number is a constructor, and none has so many fields. A box is one.
            _ => {
                let holds = self.kind(src) == Kind::Wide
                    && bytes != Some(0)
                    && fields.is_some_and(|fields| {
                        is_constructor(&boxed(0), tag, fields, bytes.unwrap_or(0))
                    });
                self.decided(at, dst, holds);
            }
        }
    }

    /// A test whose outcome is always the same.
    fn decided(&mut self, at: At, dst: u16, holds: bool) {
        let place = self.place(dst);
        self.set(at, place, holds.into());
        self.wrote_word(at, dst);
    }

    /// The objects this instruction finds and does not pass on: nothing reads them again.
    fn drop_all_but(&mut self, at: At, pc: u32, kept: &[u16]) {
        for register in self.plan.holds[pc as usize].clone().iter() {
            if !kept.contains(&register) {
                let src = self.place(register);
                self.emit(at, Op::DropObj { src });
            }
        }
    }

    /// How a register's value is handed to something that wants an object.
    fn as_object(&mut self, register: u16, taken: bool) -> Passed {
        match self.literal(register) {
            Some(Literal::Number(value)) => match u32::try_from(value) {
                Ok(value) => Passed::BoxedLiteral(value),
                Err(_) => Passed::BoxedLarge(self.large(value)),
            },
            Some(Literal::Wide(value)) => Passed::BoxedWideLiteral(self.large(value)),
            None => {
                let place = self.place(register);
                match self.kind(register) {
                    Kind::Number => Passed::Boxed(place),
                    Kind::Wide => Passed::BoxedWide(place),
                    Kind::Object if taken => Passed::Moved(place),
                    Kind::Object => Passed::Cloned(place),
                }
            }
        }
    }

    /// Arithmetic on fixed-width integers. `false` leaves it to the native operation.
    fn fixed(&mut self, at: At, dst: u16, fixed: Fixed, operands: &[(u16, bool)]) -> bool {
        // The instructions that read a literal have it already.
        if self.literal(dst).is_some() {
            return true;
        }
        let operand = |index: usize| operands[index].0;
        if let Fixed::FromNumber(_) = fixed
            && self.kind(operand(0)) == Kind::Object
        {
            return false;
        }
        let to = self.place(dst);
        match fixed {
            Fixed::Binary(op, width) => {
                let (mut left, mut right) = (operand(0), operand(1));
                if op.commutes() && self.literal(left).is_some() {
                    (left, right) = (right, left);
                }
                let a = self.integer(at, left, width);
                let op = match self.integer_literal(right, width) {
                    Some(value) => Op::FixedImm {
                        op,
                        width,
                        dst: to,
                        a,
                        index: self.large(value),
                    },
                    None => Op::Fixed {
                        op,
                        width,
                        dst: to,
                        a,
                        b: self.integer(at, right, width),
                    },
                };
                self.emit(at, op);
            }
            Fixed::Unary(op, width) => {
                let a = self.integer(at, operand(0), width);
                self.emit(
                    at,
                    Op::FixedUnary {
                        op,
                        width,
                        dst: to,
                        a,
                    },
                );
            }
            Fixed::Compare(op, width) => {
                let a = self.integer(at, operand(0), width);
                let literal = self.integer_literal(operand(1), width);
                let right = match literal.and_then(|value| u32::try_from(value).ok()) {
                    Some(value) => Operand::Literal(value),
                    None => Operand::Register(self.integer(at, operand(1), width)),
                };
                self.wait_for_branch(at, dst, Test::Numbers { op, a, right });
                return true;
            }
            Fixed::FromNumber(width) => {
                if let Some(Literal::Number(value)) = self.literal(operand(0)) {
                    self.set(at, to, value & width.largest() as u64);
                } else {
                    let a = self.word(at, operand(0));
                    self.emit(at, resized(to, a, Width::SixtyFour, width));
                }
            }
            Fixed::ToNumber(width) => {
                let a = self.integer(at, operand(0), width);
                self.emit(
                    at,
                    if width.is_boxed() {
                        Op::Small { dst: to, a }
                    } else {
                        Op::Copy { dst: to, src: a }
                    },
                );
            }
            Fixed::Convert { from, to: width } => {
                let a = self.integer(at, operand(0), from);
                self.emit(at, resized(to, a, from, width));
            }
        }
        match fixed.gives() {
            Some(width) => self.wrote_integer(at, dst, width),
            None => self.wrote_word(at, dst),
        }
        true
    }

    fn native(&mut self, at: At, dst: u16, site: u32) {
        let tables = self.tables;
        let native = &tables.natives[site as usize];
        let operands = native.operands();
        let register = |operand: usize| operands[operand].0;
        if let Some(fixed) = native.fixed()
            && self.fixed(at, dst, fixed, operands)
        {
            return;
        }
        let to = self.place(dst);
        match native.direct() {
            Some(Direct::Size) if !self.is_word(register(0)) => {
                let array = self.place(register(0));
                self.emit(at, Op::Size { dst: to, array });
                self.wrote_word(at, dst);
            }
            Some(direct @ (Direct::Get | Direct::GetOrDefault))
                if !self.is_word(register(usize::from(direct == Direct::GetOrDefault))) =>
            {
                let first = usize::from(direct == Direct::GetOrDefault);
                let index = self.word(at, register(first + 1));
                let array = self.place(register(first));
                if self.is_word(dst) {
                    self.emit(
                        at,
                        Op::LoadWord {
                            dst: to,
                            array,
                            index,
                        },
                    );
                    self.forget(dst);
                } else {
                    self.emit(
                        at,
                        Op::Load {
                            dst: to,
                            array,
                            index,
                        },
                    );
                    self.forget(dst);
                }
            }
            Some(Direct::Set) if !self.is_word(register(0)) => {
                let index = self.word(at, register(1));
                let array = self.place(register(0));
                let value = register(2);
                let op = match (self.literal_of(value), self.kind(value)) {
                    (Some(value), _) => Op::StoreImm {
                        dst: to,
                        array,
                        index,
                        value,
                    },
                    (None, Kind::Number) => Op::StoreWord {
                        dst: to,
                        array,
                        index,
                        value: self.word(at, value),
                    },
                    (None, Kind::Wide) => Op::StoreWide {
                        dst: to,
                        array,
                        index,
                        value: self.wide(at, value),
                    },
                    (None, Kind::Object) => Op::StoreObj {
                        dst: to,
                        array,
                        index,
                        value: self.place(value),
                    },
                };
                self.emit(at, op);
                self.forget(dst);
            }
            Some(Direct::Push) if !self.is_word(register(0)) => {
                let array = self.place(register(0));
                let value = register(1);
                let op = match self.kind(value) {
                    Kind::Number => Op::PushWord {
                        dst: to,
                        array,
                        value: self.word(at, value),
                    },
                    Kind::Wide => Op::PushWide {
                        dst: to,
                        array,
                        value: self.wide(at, value),
                    },
                    Kind::Object => Op::PushObj {
                        dst: to,
                        array,
                        value: self.place(value),
                    },
                };
                self.emit(at, op);
                self.forget(dst);
            }
            _ => {
                let values = operands
                    .iter()
                    .map(|(register, taken)| self.as_object(*register, *taken))
                    .collect();
                let index = self.program.natives.len() as u32;
                self.program.natives.push(NativeSite {
                    native: site,
                    values,
                    pc: at.pc,
                    refund: at.before + 1,
                });
                self.emit(
                    at,
                    Op::Native {
                        dst: to,
                        site: index,
                    },
                );
                self.forget(dst);
                // The operation promises its result to be of the kind that this takes.
                match self.kind(dst) {
                    Kind::Number => self.emit(at, Op::Unbox { dst: to, src: to }),
                    Kind::Wide => {
                        self.emit(at, Op::UnboxWide { dst: to, src: to });
                        self.emit(at, Op::DropObj { src: to });
                    }
                    Kind::Object => {}
                }
            }
        }
    }

    /// A small constructor. The drops of its own fields that follow make those moves.
    /// Answers how many instructions that took besides the constructor.
    fn make(&mut self, at: At, dst: u16, tag: u8, fields: &[u16]) -> u32 {
        let after = at.pc as usize + 1;
        let (taken, further) = fields_dropped(&self.source.code, after, fields, self.words);
        self.settle();
        let mut values = [Passed::BoxedLiteral(0); 4];
        for (value, field) in values.iter_mut().zip(fields) {
            *value = self.as_object(*field, taken.contains(field));
        }
        let site = self.program.makes.len() as u32;
        self.program.makes.push(Make {
            tag,
            arity: fields.len() as u8,
            values,
        });
        let to = self.place(dst);
        let op = match self.plan.cells.filled.get(&at.pc) {
            Some(cell) => Op::Remake {
                dst: to,
                cell: *cell,
                site,
            },
            None => Op::Make { dst: to, site },
        };
        self.emit(at, op);
        self.forget(dst);
        further as u32
    }

    /// Reading fields of a constructor and then dropping it: the fields move out.
    /// Answers how many instructions that is besides the first.
    fn open(&mut self, at: At, object: u16, tag: u8, fields: u8) -> Option<u32> {
        let code = &self.source.code;
        let mut words = Vec::new();
        let mut objects = Vec::new();
        let mut seen = [false; 256];
        let mut last = at.pc;
        loop {
            match *code.get(last as usize)? {
                FastOp::CtorField {
                    dst,
                    src,
                    expected_tag,
                    expected_fields,
                    field,
                } if src == object
                    && dst != object
                    && expected_tag == tag
                    && expected_fields == u16::from(fields)
                    && field < expected_fields
                    && !std::mem::replace(&mut seen[usize::from(field)], true) =>
                {
                    let kind = if self.is_word(dst) {
                        &mut words
                    } else {
                        &mut objects
                    };
                    kind.push((field as u8, dst));
                }
                FastOp::Drop { src } if src == object => break,
                FastOp::Drop { src } if self.is_word(src) => {}
                _ => return None,
            }
            last += 1;
        }
        let cell = self.plan.cells.emptied.get(&last).map(|(_, cell)| *cell);
        for (_, dst) in words.iter().chain(&objects) {
            self.forget(*dst);
        }
        let placed = |parts: Vec<(u8, u16)>| {
            parts
                .into_iter()
                .map(|(field, dst)| (field, self.place(dst)))
                .collect()
        };
        let (words, objects) = (placed(words), placed(objects));
        let site = self.program.opens.len() as u32;
        self.program.opens.push(Open {
            tag,
            fields,
            words,
            objects,
            cell,
        });
        let object = self.place(object);
        self.emit(at, Op::Open { object, site });
        Some(last - at.pc)
    }

    fn call(&mut self, at: At, op: &FastOp, dst: u16) {
        let Some((callee, registers)) = arguments(op, self.tables) else {
            return self.leave(at);
        };
        let Some(entry) = self.program.entries.get(callee).copied().flatten() else {
            return self.leave(at);
        };
        let wanted: Vec<Kind> = (0..registers.len() as u16)
            .map(|parameter| self.kinds.of_register(callee, parameter))
            .collect();
        // A box that is given away for the word in it still has to be dropped.
        let empties = |builder: &Self, (register, taken): (u16, bool), wanted: Kind| {
            taken && wanted == Kind::Wide && builder.kind(register) == Kind::Object
        };
        let takes_words = wanted
            .iter()
            .zip(&registers)
            .all(|(wanted, given)| *wanted != Kind::Object && !empties(self, *given, *wanted));
        let frame = self.plan.frame as u8;
        let shape = &mut self.program.shapes[self.function];
        shape.awaits.insert(at.pc + 1, dst);
        let dst = self.place(dst);
        if takes_words && registers.len() <= 4 {
            self.settle();
            let mut args = [0; 4];
            for ((slot, (register, _)), wanted) in args.iter_mut().zip(&registers).zip(&wanted) {
                *slot = self.word_of(at, *register, *wanted);
            }
            let next = self.block_at(at.pc + 1);
            return self.emit(
                at,
                Op::Call {
                    dst,
                    frame,
                    args,
                    entry,
                    next,
                },
            );
        }
        self.settle();
        let mut values = Vec::with_capacity(registers.len());
        for (given @ (register, taken), wanted) in registers.into_iter().zip(wanted) {
            values.push(if wanted == Kind::Object {
                self.as_object(register, taken)
            } else if let Some(value) = self.word_literal(register, wanted) {
                match u32::try_from(value) {
                    Ok(value) => Passed::Literal(value),
                    Err(_) => Passed::Large(self.large(value)),
                }
            } else {
                let is_emptied = empties(self, given, wanted);
                let word = self.word_of(at, register, wanted);
                if is_emptied {
                    Passed::Emptied(word)
                } else {
                    Passed::Word(word)
                }
            });
        }
        let next = self.block_at(at.pc + 1);
        let site = self.program.calls.len() as u32;
        self.program.calls.push(CallSite {
            dst,
            frame,
            entry,
            next,
            values: values.into(),
        });
        self.emit(at, Op::CallSite { site });
    }

    /// The word of a register for a parameter of this kind.
    fn word_of(&mut self, at: At, register: u16, wanted: Kind) -> Reg {
        if wanted == Kind::Wide {
            self.wide(at, register)
        } else {
            self.word(at, register)
        }
    }

    /// The word that is always in this register, for a parameter of this kind.
    fn word_literal(&self, register: u16, wanted: Kind) -> Option<u64> {
        match (self.literal(register)?, wanted) {
            (Literal::Number(value), Kind::Number) if value <= MAX_SMALL_NAT_USIZE as u64 => {
                Some(value)
            }
            (Literal::Wide(value), Kind::Wide) => Some(value),
            _ => None,
        }
    }

    fn tail_call(&mut self, at: At, op: &FastOp) {
        let Some((callee, registers)) = arguments(op, self.tables) else {
            return self.leave(at);
        };
        let Some(entry) = self.program.entries.get(callee).copied().flatten() else {
            return self.leave(at);
        };
        let registers: Vec<u16> = registers
            .into_iter()
            .map(|(register, _)| register)
            .collect();
        let wanted: Vec<Kind> = (0..registers.len() as u16)
            .map(|parameter| self.kinds.of_register(callee, parameter))
            .collect();
        let takes_words = wanted.iter().all(|wanted| *wanted != Kind::Object);
        let holds_nothing = self.plan.holds[at.pc as usize].iter().next().is_none();
        if takes_words && holds_nothing && registers.len() <= 4 {
            self.settle();
            let mut args = [0; 4];
            for ((slot, register), wanted) in args.iter_mut().zip(&registers).zip(&wanted) {
                *slot = self.word_of(at, *register, *wanted);
            }
            return self.emit(at, Op::TailCall { args, entry });
        }
        let spare = (self.plan.frame + SCRATCH) as Reg;
        self.settle();
        // Finding a word can still leave; from there on nothing does.
        let mut words = Vec::new();
        let mut objects = Vec::new();
        for (index, (register, wanted)) in registers.iter().zip(&wanted).enumerate() {
            let parameter = index as Reg;
            if *wanted == Kind::Object {
                let source = match self.as_object(*register, true) {
                    Passed::BoxedLiteral(value) => Incoming::Literal(value),
                    Passed::BoxedLarge(index) => Incoming::Large(index),
                    Passed::BoxedWideLiteral(index) => Incoming::BoxedWideLiteral(index),
                    Passed::Boxed(place) => Incoming::Boxed(place),
                    Passed::BoxedWide(place) => Incoming::BoxedWide(place),
                    _ => Incoming::Register(self.place(*register)),
                };
                objects.push((parameter, source));
            } else {
                let source = match self.word_literal(*register, *wanted) {
                    Some(value) => match u32::try_from(value) {
                        Ok(value) => Incoming::Literal(value),
                        Err(_) => Incoming::Large(self.large(value)),
                    },
                    None => Incoming::Register(self.word_of(at, *register, *wanted)),
                };
                words.push((parameter, source));
            }
        }
        let passed: Vec<u16> = registers
            .iter()
            .zip(&wanted)
            .filter(|(_, wanted)| **wanted == Kind::Object)
            .map(|(register, _)| *register)
            .collect();
        self.drop_all_but(at, at.pc, &passed);
        // The boxed words are read before any word changes.
        self.assign(at, objects, spare, |source, again| match source {
            (dst, Incoming::Register(src)) if again => Op::CloneObj { dst, src },
            (dst, Incoming::Register(src)) => Op::MoveObj { dst, src },
            (dst, Incoming::Boxed(src)) => Op::Box { dst, src },
            (dst, Incoming::BoxedWide(src)) => Op::BoxWide { dst, src },
            (dst, Incoming::Literal(value)) => Op::SetObj { dst, value },
            (dst, Incoming::Large(index)) => Op::SetObjLarge { dst, index },
            (dst, Incoming::BoxedWideLiteral(index)) => Op::SetObjWide { dst, index },
        });
        self.assign(at, words, spare, |source, _| match source {
            (dst, Incoming::Literal(value)) => Op::Set { dst, value },
            (dst, Incoming::Large(index) | Incoming::BoxedWideLiteral(index)) => {
                Op::SetLarge { dst, index }
            }
            (dst, Incoming::Register(src) | Incoming::Boxed(src) | Incoming::BoxedWide(src)) => {
                Op::Copy { dst, src }
            }
        });
        self.emit(at, Op::Goto { block: entry });
    }

    /// Give every parameter its value as if all at once. `op` is told whether the
    /// source is read again.
    fn assign(
        &mut self,
        at: At,
        mut wanted: Vec<(Reg, Incoming)>,
        spare: Reg,
        op: impl Fn((Reg, Incoming), bool) -> Op,
    ) {
        let stays = |(dst, source): &(Reg, Incoming)| *source == Incoming::Register(*dst);
        while !wanted.iter().all(stays) {
            let reads = |register: Reg, except: usize| {
                wanted.iter().enumerate().any(|(index, (_, source))| {
                    index != except && *source == Incoming::Register(register)
                })
            };
            let free = (0..wanted.len())
                .find(|index| !stays(&wanted[*index]) && !reads(wanted[*index].0, *index));
            if let Some(index) = free {
                let again = match wanted[index].1 {
                    Incoming::Register(src) => reads(src, index),
                    _ => false,
                };
                let next = wanted.swap_remove(index);
                self.emit(at, op(next, again));
                continue;
            }
            // Everything left waits for something else: a circle. Set one value aside.
            let first = wanted.iter().position(|wanted| !stays(wanted));
            let Some((_, Incoming::Register(aside))) = first.map(|index| wanted[index]) else {
                unreachable!("a value that is no register waits for its own parameter only");
            };
            self.emit(at, op((spare, Incoming::Register(aside)), false));
            for (_, source) in &mut wanted {
                if *source == Incoming::Register(aside) {
                    *source = Incoming::Register(spare);
                }
            }
        }
    }

    fn answer(&mut self, at: At, src: u16, kind: FastResultKind) {
        self.settle();
        let wanted = self.kinds.results[self.function];
        if wanted != Kind::Object {
            let op = match self.literal_of(src) {
                Some(value) => Op::ReturnImm { value },
                None if wanted == Kind::Wide => Op::ReturnWide {
                    src: self.wide(at, src),
                },
                None => Op::Return {
                    src: self.word(at, src),
                },
            };
            self.drop_all_but(at, at.pc, &[]);
            return self.emit(at, op);
        }
        match self.kind(src) {
            Kind::Number => {
                if matches!(kind, FastResultKind::Owned) {
                    return self.leave(at);
                }
                let word = self.word(at, src);
                self.drop_all_but(at, at.pc, &[]);
                let dst = self.scratch();
                self.emit(at, Op::Box { dst, src: word });
                self.emit(at, Op::ReturnObj { src: dst, kind });
            }
            Kind::Wide => {
                if !admits_box(kind) {
                    return self.leave(at);
                }
                let src = self.wide(at, src);
                self.drop_all_but(at, at.pc, &[]);
                self.emit(at, Op::ReturnBoxed { src });
            }
            Kind::Object => {
                self.drop_all_but(at, at.pc, &[src]);
                let src = self.place(src);
                self.emit(at, Op::ReturnObj { src, kind });
            }
        }
    }

    fn leave(&mut self, at: At) {
        self.settle();
        self.emit(at, Op::Leave);
    }

    fn block(&mut self, start: u32, id: BlockId) {
        let source = self.source;
        let first = self.program.ops.len();
        let first_native = self.program.natives.len();
        self.unboxed.clear();
        self.unboxed_wide.clear();
        self.checked.clear();
        let mut cost = 0u32;
        let mut pc = start;
        loop {
            let at = At { pc, before: cost };
            cost += 1;
            let op = &source.code[pc as usize];
            match *op {
                FastOp::Drop { src } => {
                    if !self.is_word(src) {
                        self.settle();
                        let from = self.place(src);
                        let op = match self.plan.cells.emptied.get(&pc) {
                            Some((fields, cell)) => Op::Empty {
                                src: from,
                                cell: *cell,
                                fields: *fields,
                            },
                            None => Op::DropObj { src: from },
                        };
                        self.emit(at, op);
                        self.forget(src);
                    }
                }
                FastOp::NatSmall { dst, value } | FastOp::NatBig { dst, value } => {
                    if self.literal(dst).is_none() {
                        self.settle();
                        let to = self.place(dst);
                        if self.is_word(dst) {
                            self.set(at, to, value);
                        } else {
                            self.set_object(at, to, Literal::Number(value));
                        }
                        self.forget(dst);
                    }
                }
                FastOp::Copy { dst, src } | FastOp::Move { dst, src } => {
                    if dst != src {
                        self.copy(at, dst, src, matches!(op, FastOp::Move { .. }));
                    }
                }
                FastOp::Constant { dst, index } => {
                    self.settle();
                    let to = self.place(dst);
                    self.emit(at, Op::Constant { dst: to, index });
                    self.forget(dst);
                }
                FastOp::Literal { dst, index } => {
                    self.settle();
                    let to = self.place(dst);
                    self.emit(at, Op::Literal { dst: to, index });
                    self.forget(dst);
                }
                FastOp::ScalarTagTest {
                    dst,
                    src,
                    expected_tag,
                } => {
                    self.settle();
                    if self.kind(src) == Kind::Wide {
                        self.decided(at, dst, false);
                        pc += 1;
                        continue;
                    }
                    let test = if self.is_word(src) {
                        Test::Numbers {
                            op: FastNatBinOp::Beq,
                            a: self.word(at, src),
                            right: Operand::Literal(expected_tag),
                        }
                    } else {
                        Test::Tag {
                            a: self.place(src),
                            number: expected_tag,
                        }
                    };
                    self.wait_for_branch(at, dst, test);
                }
                FastOp::CtorTest {
                    dst,
                    src,
                    expected_tag,
                    expected_fields,
                } => self.constructor_test(at, dst, src, expected_tag, expected_fields, None),
                FastOp::CtorLayoutTest {
                    dst,
                    src,
                    expected_tag,
                    expected_fields,
                    expected_bytes,
                } => self.constructor_test(
                    at,
                    dst,
                    src,
                    expected_tag,
                    expected_fields,
                    Some(expected_bytes),
                ),
                FastOp::CtorShapeTest {
                    dst,
                    src,
                    expected_fields,
                    expected_bytes,
                } => self.constructor_test(
                    at,
                    dst,
                    src,
                    ANY_TAG,
                    expected_fields,
                    Some(expected_bytes),
                ),
                FastOp::CtorField {
                    dst,
                    src,
                    expected_tag,
                    expected_fields,
                    field,
                } => {
                    self.settle();
                    let (Ok(fields), Ok(field), false) = (
                        u8::try_from(expected_fields),
                        u8::try_from(field),
                        self.is_word(src),
                    ) else {
                        cost -= 1;
                        self.leave(at);
                        break;
                    };
                    if let Some(further) = self.open(at, src, expected_tag, fields) {
                        cost += further;
                        pc += further + 1;
                        continue;
                    }
                    let (to, object, tag) = (self.place(dst), self.place(src), expected_tag);
                    let op = if self.is_word(dst) {
                        Op::FieldWord {
                            dst: to,
                            object,
                            tag,
                            fields,
                            field,
                        }
                    } else {
                        Op::Field {
                            dst: to,
                            object,
                            tag,
                            fields,
                            field,
                        }
                    };
                    self.emit(at, op);
                    self.forget(dst);
                }
                FastOp::CtorFieldDynamic { dst, src, field } => {
                    self.settle();
                    if self.is_word(src) {
                        cost -= 1;
                        self.leave(at);
                        break;
                    }
                    let (to, object) = (self.place(dst), self.place(src));
                    let op = if self.is_word(dst) {
                        Op::AnyFieldWord {
                            dst: to,
                            object,
                            field,
                        }
                    } else {
                        Op::AnyField {
                            dst: to,
                            object,
                            field,
                        }
                    };
                    self.emit(at, op);
                    self.forget(dst);
                }
                FastOp::CtorEmpty { dst, tag } => {
                    self.settle();
                    let to = self.place(dst);
                    self.emit(at, Op::MakeEmpty { dst: to, tag });
                    self.forget(dst);
                }
                FastOp::CtorSmall {
                    dst,
                    tag,
                    arity,
                    fields,
                    ..
                } => {
                    let further = self.make(at, dst, tag, &fields[..usize::from(arity)]);
                    cost += further;
                    pc += further;
                }
                FastOp::NatBinOp { dst, a, b, op, .. }
                    if let Some(fixed) = Fixed::of_decoded(op) =>
                {
                    self.settle();
                    self.fixed(at, dst, fixed, &[(a, false), (b, false)]);
                }
                FastOp::NatBinOp { dst, a, b, op, .. } => {
                    self.settle();
                    let swaps = matches!(
                        op,
                        FastNatBinOp::Add | FastNatBinOp::Mul | FastNatBinOp::Beq
                    );
                    let (a, b) = if swaps && self.literal(a).is_some() {
                        (b, a)
                    } else {
                        (a, b)
                    };
                    let right = self.operand(at, b);
                    let a = self.word(at, a);
                    if matches!(op, FastNatBinOp::Beq | FastNatBinOp::Ble | FastNatBinOp::Lt) {
                        self.wait_for_branch(at, dst, Test::Numbers { op, a, right });
                    } else {
                        let to = self.place(dst);
                        self.binary(at, op, to, a, right);
                        self.wrote_word(at, dst);
                    }
                }
                FastOp::NatUnOp { dst, a, op, .. } => {
                    self.settle();
                    let a = self.word(at, a);
                    let to = self.place(dst);
                    self.emit(at, Op::Unary { op, dst: to, a });
                    self.wrote_word(at, dst);
                }
                FastOp::Native { dst, site } => {
                    self.settle();
                    self.native(at, dst, site);
                }
                FastOp::Jump { target } => {
                    if self.plan.arrivals[target as usize] == 1 {
                        pc = target;
                        continue;
                    }
                    self.settle();
                    let block = self.block_at(target);
                    self.emit(at, Op::Goto { block });
                    break;
                }
                FastOp::JumpIfZero {
                    cond,
                    zero,
                    nonzero,
                } => {
                    self.branch(at, cond, zero, nonzero);
                    break;
                }
                FastOp::CallSmall { dst, .. } | FastOp::CallWide { dst, .. } => {
                    let calls = self.program.ops.len();
                    self.call(at, op, dst);
                    cost -= self.left_since(calls);
                    break;
                }
                FastOp::TailCallSmall { .. } | FastOp::TailCallWide { .. } => {
                    let calls = self.program.ops.len();
                    self.tail_call(at, op);
                    cost -= self.left_since(calls);
                    break;
                }
                FastOp::Return { src, result_kind } => {
                    let returns = self.program.ops.len();
                    self.answer(at, src, result_kind);
                    cost -= self.left_since(returns);
                    break;
                }
                _ => {
                    cost -= 1;
                    self.leave(at);
                    break;
                }
            }
            pc += 1;
        }
        let held = &mut self.program.shapes[self.function].held;
        let stands = self.program.origins[first..].iter().map(|origin| origin.pc);
        for pc in stands.chain([start]) {
            let registers = &self.plan.holds[pc as usize];
            if registers.iter().next().is_some() {
                held.entry(pc).or_insert_with(|| registers.iter().collect());
            }
        }
        for origin in &mut self.program.origins[first..] {
            origin.refund = cost - origin.refund;
        }
        for site in &mut self.program.natives[first_native..] {
            site.refund = cost - site.refund;
        }
        self.program.blocks[usize::from(id)] = Block {
            start: first as u32,
            cost,
            pc: start,
            function: self.function as u32,
        };
    }

    /// 1 when the instruction translated since then ends in leaving, which is no step.
    fn left_since(&self, ops: usize) -> u32 {
        u32::from(matches!(self.program.ops[ops..].last(), Some(Op::Leave)))
    }

    fn copy(&mut self, at: At, dst: u16, src: u16, moves: bool) {
        if self.literal(dst).is_some() {
            return;
        }
        let to = self.place(dst);
        if self.is_word(src) {
            let literal = self.literal(src);
            // A copy of a word that is written once has that word's place.
            if literal.is_none() && self.is_word(dst) && self.place(src) == to {
                return;
            }
            self.settle();
            match (self.is_word(dst), literal) {
                (true, Some(Literal::Number(value))) if value > MAX_SMALL_NAT_USIZE as u64 => {
                    self.emit(at, Op::Leave);
                }
                (true, Some(Literal::Number(value) | Literal::Wide(value))) => {
                    self.set(at, to, value);
                }
                (true, None) => {
                    let src = self.place(src);
                    self.emit(at, Op::Copy { dst: to, src });
                }
                (false, Some(literal)) => self.set_object(at, to, literal),
                (false, None) => {
                    let is_wide = self.kind(src) == Kind::Wide;
                    let (dst, src) = (to, self.place(src));
                    let op = if is_wide {
                        Op::BoxWide { dst, src }
                    } else {
                        Op::Box { dst, src }
                    };
                    self.emit(at, op);
                }
            }
        } else {
            let from = self.place(src);
            if !moves {
                self.settle();
                self.emit(at, Op::CloneObj { dst: to, src: from });
            } else if from != to {
                self.settle();
                self.emit(at, Op::MoveObj { dst: to, src: from });
            }
        }
        self.forget(dst);
    }

    fn branch(&mut self, at: At, cond: u16, zero: u32, nonzero: u32) {
        let yes = self.block_at(nonzero);
        let no = self.block_at(zero);
        let fused = self.test.filter(|waiting| {
            waiting.register == cond
                && self.plan.reads[usize::from(cond)] == 1
                && self.is_word(cond)
        });
        let Some(WaitingTest { test, .. }) = fused else {
            self.settle();
            let a = self.word(at, cond);
            return self.emit(
                at,
                Op::IfZero {
                    a,
                    yes: no,
                    no: yes,
                },
            );
        };
        self.test = None;
        let op = match test {
            Test::Numbers { op, a, right } => match (op, right) {
                (FastNatBinOp::Lt, Operand::Register(b)) => Op::IfLess { a, b, yes, no },
                (FastNatBinOp::Lt, Operand::Literal(imm)) => Op::IfLessImm { a, imm, yes, no },
                (FastNatBinOp::Ble, Operand::Register(b)) => Op::IfAtMost { a, b, yes, no },
                (FastNatBinOp::Ble, Operand::Literal(imm)) => Op::IfAtMostImm { a, imm, yes, no },
                (_, Operand::Register(b)) => Op::IfEqual { a, b, yes, no },
                (_, Operand::Literal(imm)) => Op::IfEqualImm { a, imm, yes, no },
            },
            Test::Tag { a, number } => Op::IfTag { a, number, yes, no },
            Test::Constructor {
                a,
                tag,
                fields,
                bytes,
            } => Op::IfConstructor {
                a,
                tag,
                fields,
                bytes,
                yes,
                no,
            },
        };
        self.emit(at, op);
    }
}
