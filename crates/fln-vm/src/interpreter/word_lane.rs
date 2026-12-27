//! Execution on machine words and bare object handles.
//!
//! The general loops keep every value in an optional reference-counted handle and
//! look at one instruction at a time. Here each register is known in advance to
//! hold either a plain word or an object. Dropping a word is free, literals sit
//! inside the instructions, a comparison and the branch on it are one instruction,
//! a loop's next turn moves only what changed, and an array of numbers is read and
//! written without touching a reference count. A word is a small number or an integer
//! of 64 bits, which the general loops keep in a box of its own.
//!
//! The answer, the step count, the peak depth and every stop are those of the
//! general loop. Steps are charged for a whole block when it is entered. Whatever
//! this loop does not do itself (a number that outgrows a word, an index outside
//! its array, an instruction it does not know, the last steps or frames of an
//! allowance) leaves before it happens: the frames go back to the general loop as
//! they stand, and that loop performs the instruction. A register handed back may
//! hold a number where the program has already dropped its value; validated code
//! never reads it again.

use super::fast_loop::{
    FastNatBinOp, FastNatUnOp, FastOp, FastResultKind, eval_fast_nat_binop, eval_fast_nat_unop,
};
use super::native_call::NativeCall;
use super::{IntrinsicFailure, MAX_SMALL_NAT_USIZE, abi, floats, nat_from_u64};
use fixed::{Alone, Arithmetic};
use fln_rt::obj::Obj;
use kinds::{Body, Kinds, RegisterSet};
use plan::{Home, Literal, Plan};
use std::collections::BTreeMap;
use translate::{ANY_TAG, Builder};

mod cells;
mod fixed;
mod kinds;
mod plan;
#[cfg(test)]
mod tests;
mod translate;

pub(super) use fixed::{Fixed, Width};
pub(super) use kinds::Tables;

/// Functions with more registers, or with more registers times instructions, are left
/// alone: planning them would take too long.
const MANY_REGISTERS: usize = 4_096;
const LARGE: usize = 1 << 24;

/// Registers one frame can name. A frame is read through an array of exactly this
/// length, so a one-byte register number is always inside it.
const WINDOW: usize = 1 << u8::BITS;

/// After this many runs that left early and achieved little, a function is left alone.
const PATIENCE: u8 = 16;

/// A run of so many steps was worth its beginning and end.
const WORTHWHILE: u64 = 256;

type Reg = u8;
type BlockId = u16;

#[derive(Clone, Copy, Debug)]
enum Op {
    Set {
        dst: Reg,
        value: u32,
    },
    /// One of the program's large words.
    SetLarge {
        dst: Reg,
        index: u32,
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
    Fixed {
        op: Arithmetic,
        width: Width,
        dst: Reg,
        a: Reg,
        b: Reg,
    },
    /// The right operand is one of the program's large words.
    FixedImm {
        op: Arithmetic,
        width: Width,
        dst: Reg,
        a: Reg,
        index: u32,
    },
    FixedUnary {
        op: Alone,
        width: Width,
        dst: Reg,
        a: Reg,
    },
    /// The low bits of a word.
    Narrow {
        width: Width,
        dst: Reg,
        a: Reg,
    },
    /// The word must be an integer of this width.
    Within {
        width: Width,
        a: Reg,
    },
    /// The word must be small enough for a number.
    Small {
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
        /// Registers of the calling frame.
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
    /// An integer of 64 bits, to a caller that wants the word.
    ReturnWide {
        src: Reg,
    },
    /// An integer of 64 bits, to a caller that wants an object.
    ReturnBoxed {
        src: Reg,
    },
    /// The object must be a small number.
    Unbox {
        dst: Reg,
        src: Reg,
    },
    Box {
        dst: Reg,
        src: Reg,
    },
    /// The object must be a box of 64 bits.
    UnboxWide {
        dst: Reg,
        src: Reg,
    },
    BoxWide {
        dst: Reg,
        src: Reg,
    },
    SetObj {
        dst: Reg,
        value: u32,
    },
    /// The number that is one of the program's large words.
    SetObjLarge {
        dst: Reg,
        index: u32,
    },
    SetObjWide {
        dst: Reg,
        index: u32,
    },
    MoveObj {
        dst: Reg,
        src: Reg,
    },
    CloneObj {
        dst: Reg,
        src: Reg,
    },
    DropObj {
        src: Reg,
    },
    Constant {
        dst: Reg,
        index: u32,
    },
    /// A new string with the text of this literal.
    Literal {
        dst: Reg,
        index: u32,
    },
    TestTag {
        dst: Reg,
        a: Reg,
        number: u32,
    },
    IfTag {
        a: Reg,
        number: u32,
        yes: BlockId,
        no: BlockId,
    },
    /// `bytes` is zero when the size does not matter.
    TestConstructor {
        dst: Reg,
        a: Reg,
        tag: u8,
        fields: u8,
        bytes: u16,
    },
    IfConstructor {
        a: Reg,
        tag: u8,
        fields: u8,
        bytes: u16,
        yes: BlockId,
        no: BlockId,
    },
    Field {
        dst: Reg,
        object: Reg,
        tag: u8,
        fields: u8,
        field: u8,
    },
    FieldWord {
        dst: Reg,
        object: Reg,
        tag: u8,
        fields: u8,
        field: u8,
    },
    AnyField {
        dst: Reg,
        object: Reg,
        field: u16,
    },
    AnyFieldWord {
        dst: Reg,
        object: Reg,
        field: u16,
    },
    /// Move the fields out of a constructor that is dropped.
    Open {
        object: Reg,
        site: u32,
    },
    /// Drop a constructor, keeping its memory for one of the same size.
    Empty {
        src: Reg,
        cell: Reg,
        fields: u8,
    },
    MakeEmpty {
        dst: Reg,
        tag: u8,
    },
    Make {
        dst: Reg,
        site: u32,
    },
    /// Make a constructor in the memory that waits in `cell`, if any does.
    Remake {
        dst: Reg,
        cell: Reg,
        site: u32,
    },
    Size {
        dst: Reg,
        array: Reg,
    },
    Load {
        dst: Reg,
        array: Reg,
        index: Reg,
    },
    LoadWord {
        dst: Reg,
        array: Reg,
        index: Reg,
    },
    StoreImm {
        dst: Reg,
        array: Reg,
        index: Reg,
        value: u32,
    },
    StoreWord {
        dst: Reg,
        array: Reg,
        index: Reg,
        value: Reg,
    },
    StoreWide {
        dst: Reg,
        array: Reg,
        index: Reg,
        value: Reg,
    },
    StoreObj {
        dst: Reg,
        array: Reg,
        index: Reg,
        value: Reg,
    },
    PushWord {
        dst: Reg,
        array: Reg,
        value: Reg,
    },
    PushWide {
        dst: Reg,
        array: Reg,
        value: Reg,
    },
    PushObj {
        dst: Reg,
        array: Reg,
        value: Reg,
    },
    Native {
        dst: Reg,
        site: u32,
    },
    CallSite {
        site: u32,
    },
    ReturnObj {
        src: Reg,
        kind: FastResultKind,
    },
    /// The general loop performs the instruction.
    Leave,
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

/// How a value reaches the callee, constructor or native operation that receives it.
#[derive(Clone, Copy, Debug)]
enum Passed {
    /// A word as a word.
    Word(Reg),
    Literal(u32),
    /// One of the program's large words.
    Large(u32),
    /// The word that was in the box in this register, which is dropped.
    Emptied(Reg),
    /// A number as an object.
    Boxed(Reg),
    BoxedLiteral(u32),
    BoxedLarge(u32),
    /// An integer of 64 bits as an object.
    BoxedWide(Reg),
    BoxedWideLiteral(u32),
    Moved(Reg),
    Cloned(Reg),
}

struct Make {
    tag: u8,
    arity: u8,
    values: [Passed; 4],
}

struct Open {
    tag: u8,
    fields: u8,
    /// Each field that is read, and the register it goes to.
    words: Box<[(u8, Reg)]>,
    objects: Box<[(u8, Reg)]>,
    /// Where the memory waits for a constructor of the same size.
    cell: Option<Reg>,
}

struct NativeSite {
    native: u32,
    values: Box<[Passed]>,
    /// Where the operation itself stands, for one that fails.
    pc: u32,
    /// The steps already charged for its block that belong to what follows it.
    refund: u32,
}

struct CallSite {
    dst: Reg,
    /// Registers of the calling frame.
    frame: u8,
    entry: BlockId,
    next: BlockId,
    values: Box<[Passed]>,
}

/// What a frame of one function looks like.
#[derive(Default)]
struct Shape {
    arity: usize,
    /// The registers in which empty constructors wait.
    cells: std::ops::Range<usize>,
    /// The parameters it wants as words, and those of them that are no numbers.
    words: RegisterSet,
    wide: RegisterSet,
    /// By register of the program, where its value is.
    homes: Vec<Home>,
    /// By instruction before which a run may leave: the registers that hold objects.
    held: BTreeMap<u32, Box<[u16]>>,
    /// By instruction after a call: the register that receives its result.
    awaits: BTreeMap<u32, u16>,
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
    /// By function index.
    shapes: Vec<Shape>,
    makes: Vec<Make>,
    opens: Vec<Open>,
    natives: Vec<NativeSite>,
    calls: Vec<CallSite>,
    /// Words that do not fit into an instruction.
    large: Vec<u64>,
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
    /// A frame is a window into `words` and the same window into `objects`, which are
    /// equally long. An object register that is empty holds the number 0.
    words: Vec<usize>,
    objects: Vec<Obj>,
    callers: Vec<Caller>,
    /// How many constructors were made in the memory of another.
    pub(super) reuses: u64,
    /// By function index: how often a run that began there left early.
    exits: Vec<u8>,
}

/// One frame handed back to the general loop, oldest first.
pub(super) struct Handed<'a> {
    pub(super) function: usize,
    pub(super) pc: usize,
    /// The caller's register awaiting the result; `None` for the running frame.
    pub(super) awaits: Option<u16>,
    words: &'a [usize],
    objects: &'a mut [Obj],
    homes: &'a [Home],
    held: &'a [u16],
}

impl Handed<'_> {
    /// Take what `register` holds. One that nothing reads again yields anything.
    pub(super) fn take(&mut self, register: usize) -> Obj {
        match self.homes[register] {
            Home::Literal(Literal::Number(number)) => nat_from_u64(number),
            Home::Literal(Literal::Wide(bits)) => boxed(bits as usize),
            Home::Word(place) => match self.words[usize::from(place)] {
                number @ 0..=MAX_SMALL_NAT_USIZE => Obj::mk_nat(number),
                // Left there by an integer of 64 bits that shared the place.
                _ => Obj::mk_nat(0),
            },
            Home::Wide(place) => boxed(self.words[usize::from(place)]),
            Home::Object(place) if self.held.contains(&(register as u16)) => {
                take(&mut self.objects[usize::from(place)])
            }
            Home::Object(_) => Obj::mk_nat(0),
        }
    }
}

pub(super) enum Exit {
    Returned(Obj),
    /// Every frame stands before the instruction it names.
    Early,
    /// A native operation refused, which ends the program.
    Failed {
        failure: IntrinsicFailure,
        function: usize,
        pc: usize,
    },
}

/// What instructions use besides the frames.
#[derive(Clone, Copy)]
pub(super) struct Surroundings<'a> {
    pub(super) natives: &'a [NativeCall],
    pub(super) literals: &'a [Box<str>],
    /// The value of each parameterless function that has run, by function id.
    pub(super) constants: &'a [Option<Obj>],
    pub(super) max_nat_magnitude_bytes: u64,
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

impl Source {
    /// Whether a run beginning with this function could do anything.
    pub(super) fn is_candidate(code: &[FastOp], registers: usize) -> bool {
        registers <= MANY_REGISTERS
            && registers * code.len() <= LARGE
            && !matches!(code.first(), None | Some(FastOp::Slow))
    }
}

impl WordProgram {
    /// Translate every function there is room for. A call of any other leaves the lane.
    pub(super) fn of(mut sources: Vec<Option<Source>>, tables: Tables<'_>) -> Self {
        // Every block starts at its own instruction, so block numbers fit too.
        let mut room = usize::from(BlockId::MAX);
        for source in &mut sources {
            match source {
                Some(there) if there.code.len() <= room => room -= there.code.len(),
                _ => *source = None,
            }
        }
        let bodies: Vec<_> = sources
            .iter()
            .map(|source| source.as_ref().map(|source| Body::of(source, tables)))
            .collect();
        let kinds = Kinds::of(&bodies);
        let mut program = Self::default();
        let mut plans: Vec<_> = bodies
            .iter()
            .zip(kinds.words.iter().zip(&kinds.wide))
            .map(|(body, (words, wide))| Plan::of(body.as_ref()?, words, wide, tables))
            .collect();
        for (index, plan) in plans.iter().enumerate() {
            let entry = plan
                .as_ref()
                .map(|_| program.reserve_block(index as u32, 0));
            program.entries.push(entry);
            program.shapes.push(Shape {
                arity: sources[index].as_ref().map_or(0, |source| source.arity),
                words: kinds.words[index].clone(),
                wide: kinds.wide[index].clone(),
                ..Shape::default()
            });
        }
        for (index, plan) in plans.iter_mut().enumerate() {
            if let (Some(plan), Some(source), Some(entry)) =
                (plan.take(), &sources[index], program.entries[index])
            {
                Builder::new(&mut program, tables, &kinds, index, source, plan).translate(entry);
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

fn window(words: &mut [usize], base: usize) -> &mut [usize; WINDOW] {
    (&mut words[base..base + WINDOW])
        .try_into()
        .expect("a slice of exactly one window")
}

/// Leave the register empty.
#[inline(always)]
fn take(register: &mut Obj) -> Obj {
    std::mem::replace(register, Obj::mk_nat(0))
}

/// An integer of 64 bits as every other loop keeps it.
#[inline(always)]
fn boxed(bits: usize) -> Obj {
    Obj::mk_ctor_inline(0, &mut [], &(bits as u64).to_ne_bytes())
}

/// The word in a box of 64 bits.
#[inline(always)]
fn unboxed(value: &Obj) -> Option<usize> {
    floats::boxed_bits(value).map(|bits| bits as usize)
}

impl Passed {
    /// The value as an object.
    #[inline(always)]
    fn object(self, words: &[usize], objects: &mut [Obj], base: usize, large: &[u64]) -> Obj {
        match self {
            Self::Boxed(register) | Self::Word(register) | Self::Emptied(register) => {
                Obj::mk_nat(words[base + usize::from(register)])
            }
            Self::BoxedLiteral(value) | Self::Literal(value) => Obj::mk_nat(value as usize),
            Self::BoxedLarge(index) | Self::Large(index) => nat_from_u64(large[index as usize]),
            Self::BoxedWide(register) => boxed(words[base + usize::from(register)]),
            Self::BoxedWideLiteral(index) => boxed(large[index as usize] as usize),
            Self::Moved(register) => take(&mut objects[base + usize::from(register)]),
            Self::Cloned(register) => objects[base + usize::from(register)].clone_ref(),
        }
    }
}

impl Make {
    #[inline(always)]
    fn fields<'a>(
        &self,
        fields: &'a mut [Option<Obj>; 4],
        words: &[usize],
        objects: &mut [Obj],
        large: &[u64],
    ) -> &'a mut [Option<Obj>] {
        let fields = &mut fields[..usize::from(self.arity)];
        for (field, value) in fields.iter_mut().zip(self.values) {
            *field = Some(value.object(words, objects, 0, large));
        }
        fields
    }
}

/// `bytes` is zero when the size does not matter.
#[inline(always)]
fn is_constructor(value: &Obj, tag: u8, fields: u8, bytes: u16) -> bool {
    if value.is_scalar() {
        return false;
    }
    let header = value.header();
    let is_tagged = if tag == ANY_TAG {
        header.tag <= abi::TAG_MAX_CTOR_TAG
    } else {
        header.tag == tag
    };
    is_tagged && header.other == fields && (bytes == 0 || value.byte_size() == usize::from(bytes))
}

impl Machine {
    /// Whether a run may begin with `function`, which has been worthwhile so far.
    pub(super) fn trusts(&self, function: usize) -> bool {
        self.exits.get(function).copied().unwrap_or(0) < PATIENCE
    }

    /// Whether the registers of the outermost frame are empty, as they have to be
    /// between two runs: a run answers with, hands back or drops all it holds.
    pub(super) fn is_clear(&self) -> bool {
        self.objects.iter().take(WINDOW).all(Obj::is_scalar)
    }

    fn make_room(&mut self, length: usize) {
        if self.words.len() < length {
            self.words.resize(length, 0);
            self.objects.resize_with(length, || Obj::mk_nat(0));
        }
    }

    fn left_early(&mut self, function: usize) {
        if self.exits.len() <= function {
            self.exits.resize(function + 1, 0);
        }
        self.exits[function] = self.exits[function].saturating_add(1);
    }
}

impl WordProgram {
    /// Move the arguments of a call of `function` into the machine for the next run.
    /// Unless every one of them is there and of the kind the function wants, nothing
    /// happens.
    pub(super) fn begin(
        &self,
        machine: &mut Machine,
        function: usize,
        arguments: &mut [Option<Obj>],
    ) -> bool {
        let shape = &self.shapes[function];
        let suits = |(index, argument): (usize, &Option<Obj>)| {
            argument.as_ref().is_some_and(|value| {
                if shape.wide.contains(index as u16) {
                    unboxed(value).is_some()
                } else {
                    value.is_scalar() || !shape.words.contains(index as u16)
                }
            })
        };
        if arguments.len() != shape.arity || !arguments.iter().enumerate().all(suits) {
            return false;
        }
        machine.callers.clear();
        machine.make_room(WINDOW);
        for (index, argument) in arguments.iter_mut().enumerate() {
            if shape.wide.contains(index as u16) {
                machine.words[index] = argument.take().as_ref().and_then(unboxed).unwrap_or(0);
            } else if shape.words.contains(index as u16) {
                machine.words[index] = argument.as_ref().map_or(0, Obj::unbox);
            } else if let Some(value) = argument.take() {
                machine.objects[index] = value;
            }
        }
        true
    }

    /// Run `function` on the arguments placed by [`Self::begin`].
    ///
    /// On an early exit `hand` receives every frame, oldest first.
    pub(super) fn run(
        &self,
        machine: &mut Machine,
        function: usize,
        surroundings: Surroundings<'_>,
        allowance: &mut Allowance,
        mut hand: impl FnMut(Handed<'_>),
    ) -> Exit {
        let Some(entry) = self.entries.get(function).copied().flatten() else {
            unreachable!("the caller asked whether this function runs here");
        };
        let available = allowance.max_steps.saturating_sub(allowance.steps);
        let mut left = available;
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
            macro_rules! finish {
                ($value:expr) => {{
                    if !allowance.delivers {
                        leave!();
                    }
                    allowance.steps = allowance.max_steps - left;
                    allowance.peak = peak.max(allowance.depth + deepest as u64);
                    return Exit::Returned($value);
                }};
            }
            macro_rules! deliver {
                ($value:expr, $object:path) => {{
                    let value = $value;
                    let Some(caller) = machine.callers.pop() else {
                        finish!($object(value));
                    };
                    base = caller.base as usize;
                    frame = window(&mut machine.words, base);
                    frame[usize::from(caller.dst)] = value;
                    enter!(caller.next)
                }};
            }
            macro_rules! object {
                ($register:expr) => {
                    machine.objects[base + usize::from($register)]
                };
            }
            macro_rules! number {
                ($dst:expr, $value:expr) => {{
                    let Some(value) = $value else {
                        leave!();
                    };
                    frame[usize::from($dst)] = value;
                    ip += 1;
                }};
            }
            macro_rules! part {
                ($dst:expr, $value:expr) => {{
                    let Some(value) = $value else {
                        leave!();
                    };
                    object!($dst) = value;
                    ip += 1;
                }};
            }
            // The array moves to the destination once the change is made.
            macro_rules! changed {
                ($dst:expr, $array:expr) => {{
                    if $dst != $array {
                        let array = take(&mut object!($array));
                        object!($dst) = array;
                    }
                    ip += 1;
                }};
            }
            macro_rules! callee_frame {
                ($registers:expr, $dst:expr, $next:expr) => {{
                    let depth = machine.callers.len() + 1;
                    let callee = base + usize::from($registers);
                    if depth > room || callee > u32::MAX as usize {
                        leave!();
                    }
                    machine.callers.push(Caller {
                        base: base as u32,
                        next: $next,
                        dst: $dst,
                    });
                    deepest = deepest.max(depth);
                    if machine.words.len() < callee + WINDOW {
                        machine.make_room((callee + WINDOW).max(2 * machine.words.len()));
                    }
                    callee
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
                    Op::SetLarge { dst, index } => {
                        frame[usize::from(dst)] = self.large[index as usize] as usize;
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
                    Op::Fixed {
                        op,
                        width,
                        dst,
                        a,
                        b,
                    } => {
                        frame[usize::from(dst)] =
                            op.on(width, frame[usize::from(a)], frame[usize::from(b)]);
                        ip += 1;
                    }
                    Op::FixedImm {
                        op,
                        width,
                        dst,
                        a,
                        index,
                    } => {
                        let b = self.large[index as usize] as usize;
                        frame[usize::from(dst)] = op.on(width, frame[usize::from(a)], b);
                        ip += 1;
                    }
                    Op::FixedUnary { op, width, dst, a } => {
                        frame[usize::from(dst)] = op.on(width, frame[usize::from(a)]);
                        ip += 1;
                    }
                    Op::Narrow { width, dst, a } => {
                        frame[usize::from(dst)] = frame[usize::from(a)] & width.largest();
                        ip += 1;
                    }
                    Op::Within { width, a } => {
                        if frame[usize::from(a)] > width.largest() {
                            leave!();
                        }
                        ip += 1;
                    }
                    Op::Small { dst, a } => small!(dst, frame[usize::from(a)]),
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
                        let values = read!(args);
                        base = callee_frame!(registers, dst, next);
                        frame = window(&mut machine.words, base);
                        write!(values);
                        enter!(entry)
                    }
                    Op::TailCall { args, entry } => {
                        let values = read!(args);
                        write!(values);
                        enter!(entry)
                    }
                    Op::Return { src } => deliver!(frame[usize::from(src)], Obj::mk_nat),
                    Op::ReturnImm { value } => deliver!(value as usize, Obj::mk_nat),
                    Op::ReturnWide { src } => deliver!(frame[usize::from(src)], boxed),
                    Op::ReturnBoxed { src } => {
                        let value = frame[usize::from(src)];
                        let Some(caller) = machine.callers.pop() else {
                            finish!(boxed(value));
                        };
                        base = caller.base as usize;
                        object!(caller.dst) = boxed(value);
                        frame = window(&mut machine.words, base);
                        enter!(caller.next)
                    }
                    Op::Unbox { dst, src } => {
                        let value = &object!(src);
                        if !value.is_scalar() {
                            leave!();
                        }
                        frame[usize::from(dst)] = value.unbox();
                        ip += 1;
                    }
                    Op::Box { dst, src } => {
                        object!(dst) = Obj::mk_nat(frame[usize::from(src)]);
                        ip += 1;
                    }
                    Op::UnboxWide { dst, src } => number!(dst, unboxed(&object!(src))),
                    Op::BoxWide { dst, src } => {
                        object!(dst) = boxed(frame[usize::from(src)]);
                        ip += 1;
                    }
                    Op::SetObj { dst, value } => {
                        object!(dst) = Obj::mk_nat(value as usize);
                        ip += 1;
                    }
                    Op::SetObjLarge { dst, index } => {
                        object!(dst) = nat_from_u64(self.large[index as usize]);
                        ip += 1;
                    }
                    Op::SetObjWide { dst, index } => {
                        object!(dst) = boxed(self.large[index as usize] as usize);
                        ip += 1;
                    }
                    Op::MoveObj { dst, src } => {
                        let value = take(&mut object!(src));
                        object!(dst) = value;
                        ip += 1;
                    }
                    Op::CloneObj { dst, src } => {
                        let value = object!(src).clone_ref();
                        object!(dst) = value;
                        ip += 1;
                    }
                    Op::DropObj { src } => {
                        object!(src) = Obj::mk_nat(0);
                        ip += 1;
                    }
                    Op::Constant { dst, index } => {
                        let value = surroundings.constants.get(index as usize);
                        part!(dst, value.and_then(|v| v.as_ref().map(Obj::clone_ref)));
                    }
                    Op::Literal { dst, index } => {
                        object!(dst) = Obj::mk_string(&surroundings.literals[index as usize]);
                        ip += 1;
                    }
                    Op::TestTag { dst, a, number } => {
                        let value = &object!(a);
                        frame[usize::from(dst)] =
                            usize::from(value.is_scalar() && value.unbox() == number as usize);
                        ip += 1;
                    }
                    Op::IfTag { a, number, yes, no } => {
                        let value = &object!(a);
                        let holds = value.is_scalar() && value.unbox() == number as usize;
                        branch!(holds, yes, no)
                    }
                    Op::TestConstructor {
                        dst,
                        a,
                        tag,
                        fields,
                        bytes,
                    } => {
                        let holds = is_constructor(&object!(a), tag, fields, bytes);
                        frame[usize::from(dst)] = usize::from(holds);
                        ip += 1;
                    }
                    Op::IfConstructor {
                        a,
                        tag,
                        fields,
                        bytes,
                        yes,
                        no,
                    } => {
                        let holds = is_constructor(&object!(a), tag, fields, bytes);
                        branch!(holds, yes, no)
                    }
                    Op::Field {
                        dst,
                        object,
                        tag,
                        fields,
                        field,
                    } => part!(
                        dst,
                        object!(object).ctor_checked_field(tag, fields.into(), field.into())
                    ),
                    Op::FieldWord {
                        dst,
                        object,
                        tag,
                        fields,
                        field,
                    } => number!(dst, object!(object).ctor_word(tag, fields, field)),
                    Op::AnyField { dst, object, field } => {
                        part!(dst, object!(object).try_ctor_child(field.into()));
                    }
                    Op::AnyFieldWord { dst, object, field } => number!(
                        dst,
                        object!(object)
                            .try_ctor_child(field.into())
                            .filter(Obj::is_scalar)
                            .map(|field| field.unbox())
                    ),
                    Op::Open { object, site } => {
                        let open = &self.opens[site as usize];
                        let objects = &mut machine.objects[base..base + WINDOW];
                        let object = usize::from(object);
                        if !is_constructor(&objects[object], open.tag, open.fields, 0) {
                            leave!();
                        }
                        // Only a field that is no number can still make the run leave.
                        for (field, dst) in &open.words {
                            let held = &objects[object];
                            let Some(word) = held.ctor_word(open.tag, open.fields, *field) else {
                                leave!();
                            };
                            frame[usize::from(*dst)] = word;
                        }
                        let mut held = take(&mut objects[object]);
                        let is_ours = held.is_exclusive_ctor(open.tag, open.fields);
                        for (field, dst) in &open.objects {
                            let field = usize::from(*field);
                            objects[usize::from(*dst)] = if is_ours {
                                held.take_ctor_child(field)
                            } else {
                                held.try_ctor_child(field)
                            }
                            .expect("a constructor has the fields of its shape");
                        }
                        if let Some(cell) = open.cell
                            && is_ours
                            && let Some(empty) = held.try_reset_ctor(open.fields, 0)
                        {
                            objects[usize::from(cell)] = empty;
                        }
                        ip += 1;
                    }
                    Op::Empty { src, cell, fields } => {
                        let held = take(&mut object!(src));
                        if let Some(empty) = held.try_reset_ctor(fields, 0) {
                            object!(cell) = empty;
                        }
                        ip += 1;
                    }
                    Op::MakeEmpty { dst, tag } => {
                        object!(dst) = Obj::mk_ctor_inline(tag, &mut [], &[]);
                        ip += 1;
                    }
                    Op::Make { dst, site } => {
                        let make = &self.makes[site as usize];
                        let mut fields = [const { None }; 4];
                        let objects = &mut machine.objects[base..];
                        let fields = make.fields(&mut fields, frame, objects, &self.large);
                        object!(dst) = Obj::mk_ctor_inline(make.tag, fields, &[]);
                        ip += 1;
                    }
                    Op::Remake { dst, cell, site } => {
                        let make = &self.makes[site as usize];
                        let mut fields = [const { None }; 4];
                        let objects = &mut machine.objects[base..];
                        let fields = make.fields(&mut fields, frame, objects, &self.large);
                        let cell = take(&mut object!(cell));
                        let (made, reused) =
                            Obj::reuse_or_mk_ctor_inline(Some(cell), make.tag, fields, &[]);
                        machine.reuses += u64::from(reused);
                        object!(dst) = made;
                        ip += 1;
                    }
                    Op::Size { dst, array } => number!(
                        dst,
                        object!(array)
                            .try_array_view()
                            .map(|(size, _)| size)
                            .filter(|size| *size <= MAX_SMALL_NAT_USIZE)
                    ),
                    Op::Load { dst, array, index } => {
                        let index = frame[usize::from(index)];
                        part!(dst, object!(array).try_array_child(index));
                    }
                    Op::LoadWord { dst, array, index } => {
                        let index = frame[usize::from(index)];
                        number!(dst, object!(array).array_word(index));
                    }
                    Op::StoreImm {
                        dst,
                        array,
                        index,
                        value,
                    } => {
                        let index = frame[usize::from(index)];
                        let value = Obj::mk_nat(value as usize);
                        if object!(array).store_array_child(index, value).is_err() {
                            leave!();
                        }
                        changed!(dst, array);
                    }
                    Op::StoreWord {
                        dst,
                        array,
                        index,
                        value,
                    } => {
                        let index = frame[usize::from(index)];
                        let value = Obj::mk_nat(frame[usize::from(value)]);
                        if object!(array).store_array_child(index, value).is_err() {
                            leave!();
                        }
                        changed!(dst, array);
                    }
                    Op::StoreWide {
                        dst,
                        array,
                        index,
                        value,
                    } => {
                        let index = frame[usize::from(index)];
                        let value = boxed(frame[usize::from(value)]);
                        if object!(array).store_array_child(index, value).is_err() {
                            leave!();
                        }
                        changed!(dst, array);
                    }
                    Op::StoreObj {
                        dst,
                        array,
                        index,
                        value,
                    } => {
                        let index = frame[usize::from(index)];
                        let element = take(&mut object!(value));
                        if let Err(back) = object!(array).store_array_child(index, element) {
                            object!(value) = back;
                            leave!();
                        }
                        changed!(dst, array);
                    }
                    Op::PushWord { dst, array, value } => {
                        let value = Obj::mk_nat(frame[usize::from(value)]);
                        if object!(array).push_array_child(value).is_err() {
                            leave!();
                        }
                        changed!(dst, array);
                    }
                    Op::PushWide { dst, array, value } => {
                        let value = boxed(frame[usize::from(value)]);
                        if object!(array).push_array_child(value).is_err() {
                            leave!();
                        }
                        changed!(dst, array);
                    }
                    Op::PushObj { dst, array, value } => {
                        let element = take(&mut object!(value));
                        if let Err(back) = object!(array).push_array_child(element) {
                            object!(value) = back;
                            leave!();
                        }
                        changed!(dst, array);
                    }
                    Op::Native { dst, site } => {
                        let site = &self.natives[site as usize];
                        let objects = &mut machine.objects[base..];
                        let values = site
                            .values
                            .iter()
                            .map(|value| value.object(frame, objects, 0, &self.large))
                            .collect();
                        let native = &surroundings.natives[site.native as usize];
                        match native.perform_on(values, surroundings.max_nat_magnitude_bytes) {
                            Ok(value) => object!(dst) = value,
                            Err(failure) => {
                                left += u64::from(site.refund);
                                allowance.steps = allowance.max_steps - left;
                                allowance.peak = peak.max(allowance.depth + deepest as u64);
                                for object in &mut machine.objects[..base + WINDOW] {
                                    *object = Obj::mk_nat(0);
                                }
                                return Exit::Failed {
                                    failure,
                                    function: self.origins[ip].function as usize,
                                    pc: site.pc as usize,
                                };
                            }
                        }
                        ip += 1;
                    }
                    Op::CallSite { site } => {
                        let site = &self.calls[site as usize];
                        let callee = callee_frame!(site.frame, site.dst, site.next);
                        for (parameter, value) in (callee..).zip(&site.values) {
                            match *value {
                                Passed::Word(register) => {
                                    let number = machine.words[base + usize::from(register)];
                                    machine.words[parameter] = number;
                                }
                                Passed::Literal(number) => {
                                    machine.words[parameter] = number as usize;
                                }
                                Passed::Large(index) => {
                                    machine.words[parameter] = self.large[index as usize] as usize;
                                }
                                Passed::Emptied(register) => {
                                    let word = machine.words[base + usize::from(register)];
                                    machine.words[parameter] = word;
                                    object!(register) = Obj::mk_nat(0);
                                }
                                value => {
                                    machine.objects[parameter] = value.object(
                                        &machine.words,
                                        &mut machine.objects,
                                        base,
                                        &self.large,
                                    );
                                }
                            }
                        }
                        base = callee;
                        frame = window(&mut machine.words, base);
                        enter!(site.entry)
                    }
                    Op::ReturnObj { src, kind } => {
                        if !kind.matches(&object!(src)) {
                            leave!();
                        }
                        let Some(caller) = machine.callers.pop() else {
                            finish!(take(&mut object!(src)));
                        };
                        let value = take(&mut object!(src));
                        base = caller.base as usize;
                        object!(caller.dst) = value;
                        frame = window(&mut machine.words, base);
                        enter!(caller.next)
                    }
                    Op::Leave => leave!(),
                }
            }
        };

        peak = peak.max(allowance.depth + deepest as u64);
        allowance.steps = allowance.max_steps - left;
        allowance.peak = peak;
        if available - left < WORTHWHILE {
            machine.left_early(function);
        }
        let Machine {
            words,
            objects,
            callers,
            ..
        } = machine;
        let mut hand_back = |function: u32, pc: u32, awaits: Option<u16>, base: usize| {
            let shape = &self.shapes[function as usize];
            for cell in &mut objects[base..][shape.cells.clone()] {
                *cell = Obj::mk_nat(0);
            }
            hand(Handed {
                function: function as usize,
                pc: pc as usize,
                awaits,
                words: &words[base..],
                objects: &mut objects[base..],
                homes: &shape.homes,
                held: shape.held.get(&pc).map_or(&[], |held| held),
            });
        };
        for caller in callers.drain(..) {
            let block = &self.blocks[usize::from(caller.next)];
            let awaits = self.shapes[block.function as usize].awaits[&block.pc];
            hand_back(block.function, block.pc, Some(awaits), caller.base as usize);
        }
        hand_back(function_at, pc_at, None, base);
        Exit::Early
    }
}
