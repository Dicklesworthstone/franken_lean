//! The fast loops are invisible: generated programs of several functions answer,
//! count, stop and release exactly as in the general loop.
//!
//! Functions take up to nine parameters (numbers, integers of 8, 32 and 64 bits, arrays,
//! records, lists), moved or lent, branch on what they compute, and call each other, last or
//! not, by name or through a closure over some of the arguments, supplied at once or in two
//! steps.
#![forbid(unsafe_code)]

use fln_comp::flbc::{
    self, ArgumentOwnership as A, CallableResultOwnership as C, Function, FunctionId,
    Instruction as I, OwnershipLimits, Pc, Program, Register, ResultOwnership as R,
    ValidatedProgram,
};
use fln_core::outcome::Outcome;
use fln_rt::obj::{Obj, shadow};
use fln_vm::extern_row::{ArgumentOwnership as CA, Ownership, ResultOwnership as CR};
use fln_vm::extern_table_generated::EXTERN_ROWS;
use fln_vm::interpreter::{
    CancellationProbe, ExecutionLimits, ValueKind, VmExit, execute, value_kind,
};
use std::sync::{Mutex, PoisonError};

/// Never cancels, but keeps a run in the general loop.
struct NeverCancelled;

impl CancellationProbe for NeverCancelled {
    fn is_cancelled(&self) -> bool {
        false
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Kind {
    Number,
    /// Of numbers.
    Array,
    /// Of arrays of numbers.
    Rows,
    /// A number and an array.
    Record,
    /// Empty is the scalar 0; otherwise a number and a list.
    List,
    /// Integers of 8, 32 and 64 bits. Only the last is kept in a box.
    Byte,
    Half,
    Wide,
    /// Of integers of 64 bits.
    Words,
    /// An integer of 64 bits and a number.
    Seal,
}

const KINDS: [Kind; 10] = [
    Kind::Number,
    Kind::Array,
    Kind::Rows,
    Kind::Record,
    Kind::List,
    Kind::Byte,
    Kind::Half,
    Kind::Wide,
    Kind::Words,
    Kind::Seal,
];
const PLAIN: &[Kind] = KINDS.first_chunk::<5>().unwrap();
const INTEGERS: &[Kind] = &[
    Kind::Number,
    Kind::Byte,
    Kind::Half,
    Kind::Wide,
    Kind::Wide,
    Kind::Words,
    Kind::Seal,
];
const RECORD: u8 = 0;
const CONS: u8 = 1;
const SEAL: u8 = 2;

impl Kind {
    fn result(self) -> C {
        match self {
            Self::Array | Self::Rows | Self::Record => C::Owned,
            Self::Wide | Self::Words | Self::Seal => C::Owned,
            Self::Number | Self::List => C::OwnedOrScalar,
            Self::Byte | Self::Half => C::Scalar,
        }
    }

    /// The library's name of an integer type.
    fn family(self) -> &'static str {
        match self {
            Self::Byte => "UInt8",
            Self::Half => "UInt32",
            _ => "UInt64",
        }
    }
}

struct Random(u64);

impl Random {
    fn below(&mut self, bound: usize) -> usize {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        (self.0.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 33) as usize % bound
    }

    fn number(&mut self) -> u64 {
        const EDGES: [u64; 5] = [0, 1, u32::MAX as u64, 3_037_000_500, (1 << 63) - 1];
        if self.below(8) == 0 {
            EDGES[self.below(EDGES.len())]
        } else {
            self.below(9) as u64
        }
    }

    /// Of any size up to 64 bits.
    fn bits(&mut self) -> u64 {
        match self.below(3) {
            0 => self.number(),
            1 => [255, 256, 1 << 32, 1 << 63, u64::MAX, 0x9E37_79B9_7F4A_7C15][self.below(6)],
            _ => self.0 >> self.below(64),
        }
    }
}

struct Signature {
    parameters: Vec<(Kind, A)>,
    result: Kind,
}

/// The values a point of the program can still read.
type Values = Vec<(u16, Kind)>;

struct Body<'a> {
    random: &'a mut Random,
    signatures: &'a [Signature],
    kinds: &'static [Kind],
    code: Vec<I>,
    next: u16,
    fuel: u16,
    result: Kind,
    /// Whether a register may be written again while it can still be read.
    rewrites: bool,
}

const fn r(index: u16) -> Register {
    Register::new(index)
}

fn native(dst: u16, name: &str, args: &[u16]) -> I {
    let row = EXTERN_ROWS.iter().find(|row| row.id == name).unwrap();
    let ownership = Ownership::parse(row.ownership).unwrap();
    I::Intrinsic {
        dst: r(dst),
        row: name.to_owned(),
        args: args.iter().copied().map(r).collect(),
        argument_ownership: ownership
            .argument_ownership(args.len())
            .unwrap()
            .into_iter()
            .map(|argument| match argument {
                CA::Borrowed => A::Borrowed,
                CA::Owned => A::Owned,
                CA::Unique => A::Unique,
                CA::Scalar => A::Scalar,
            })
            .collect(),
        result_ownership: match ownership.result_ownership().unwrap() {
            CR::Borrowed => R::Borrowed,
            CR::Owned => R::Owned,
            CR::Scalar => R::Scalar,
            CR::RawObject => R::RawObject,
        },
    }
}

fn made(dst: u16, tag: u8, fields: &[u16]) -> I {
    I::Ctor {
        dst: r(dst),
        tag,
        fields: fields.iter().copied().map(r).collect(),
        scalar_bytes: Vec::new(),
    }
}

fn part(dst: u16, src: u16, tag: u8, field: u16) -> I {
    I::CtorField {
        dst: r(dst),
        src: r(src),
        expected_tag: tag,
        expected_fields: 2,
        field,
    }
}

impl Body<'_> {
    fn fresh(&mut self) -> u16 {
        self.next += 1;
        self.next - 1
    }

    fn nat(&mut self, value: u64) -> u16 {
        let dst = self.fresh();
        self.code.push(I::Nat { dst: r(dst), value });
        dst
    }

    fn row(&mut self, name: &str, args: &[u16]) -> u16 {
        let dst = self.fresh();
        self.code.push(native(dst, name, args));
        dst
    }

    /// An integer of this kind, from a number that may be too large for it.
    fn integer(&mut self, kind: Kind) -> u16 {
        let value = self.random.bits();
        let number = if value >> 63 == 0 {
            self.nat(value)
        } else {
            let dst = self.fresh();
            let limbs_le = vec![value];
            self.code.push(I::NatBig {
                dst: r(dst),
                limbs_le,
            });
            dst
        };
        self.row(&format!("extern:{}.ofNat", kind.family()), &[number])
    }

    fn make(&mut self, tag: u8, fields: &[u16]) -> u16 {
        let dst = self.fresh();
        self.code.push(made(dst, tag, fields));
        dst
    }

    fn field(&mut self, src: u16, tag: u8, field: u16) -> u16 {
        let dst = self.fresh();
        self.code.push(part(dst, src, tag, field));
        dst
    }

    /// Any value of this kind, made on the spot when there is none.
    fn read(&mut self, values: &mut Values, kind: Kind) -> u16 {
        let found: Vec<u16> = values
            .iter()
            .filter(|value| value.1 == kind)
            .map(|value| value.0)
            .collect();
        if !found.is_empty() && self.random.below(12) != 0 {
            let first = if self.random.below(2) == 0 {
                found.len().saturating_sub(2)
            } else {
                0
            };
            return found[first + self.random.below(found.len() - first)];
        }
        let made = match kind {
            Kind::Number => {
                let value = self.random.number();
                self.nat(value)
            }
            Kind::Byte | Kind::Half | Kind::Wide => self.integer(kind),
            Kind::Array | Kind::Rows | Kind::Words => {
                let item = match kind {
                    Kind::Rows => Kind::Array,
                    Kind::Words => Kind::Wide,
                    _ => Kind::Number,
                };
                let items: Vec<Register> = (0..self.random.below(5))
                    .map(|_| r(self.read(values, item)))
                    .collect();
                let dst = self.fresh();
                self.code.push(I::Array { dst: r(dst), items });
                dst
            }
            Kind::Record => {
                let fields = [
                    self.read(values, Kind::Number),
                    self.read(values, Kind::Array),
                ];
                self.make(RECORD, &fields)
            }
            Kind::Seal => {
                let fields = [
                    self.read(values, Kind::Wide),
                    self.read(values, Kind::Number),
                ];
                self.make(SEAL, &fields)
            }
            Kind::List => self.nat(0),
        };
        values.push((made, kind));
        made
    }

    /// A value to be consumed: a copy, or the value itself, which is then gone.
    fn take(&mut self, values: &mut Values, kind: Kind) -> u16 {
        let value = self.read(values, kind);
        if self.random.below(2) == 0 {
            values.retain(|kept| kept.0 != value);
            return value;
        }
        self.copy(value)
    }

    fn copy(&mut self, value: u16) -> u16 {
        let dst = self.fresh();
        self.code.push(I::Copy {
            dst: r(dst),
            src: r(value),
        });
        dst
    }

    /// Arguments for `target`, whose first is this function's fuel, already spent.
    fn arguments(&mut self, values: &mut Values, target: usize) -> (Vec<Register>, Vec<A>) {
        let signatures = self.signatures;
        let mut taken: Vec<Register> = vec![r(self.fuel)];
        for (kind, ownership) in &signatures[target].parameters[1..] {
            // Two arguments may share a register only when both are lent.
            let mut argument = if ownership.consumes() {
                self.take(values, *kind)
            } else {
                self.read(values, *kind)
            };
            let modes = signatures[target].parameters.iter().map(|(_, mode)| mode);
            if taken.iter().zip(modes).any(|(other, mode)| {
                *other == r(argument) && (mode.consumes() || ownership.consumes())
            }) {
                values.retain(|kept| kept.0 != argument);
                argument = self.copy(argument);
            }
            taken.push(r(argument));
        }
        let ownership = signatures[target]
            .parameters
            .iter()
            .map(|parameter| parameter.1)
            .collect();
        (taken, ownership)
    }

    /// Call `target`, or a closure over it that already has the first arguments. As the last
    /// thing this function does, there is no result to name.
    fn call(&mut self, values: &mut Values, target: usize, last: bool) -> Option<u16> {
        let (args, argument_ownership) = self.arguments(values, target);
        let function = FunctionId::new(target as u32);
        let result_ownership = self.signatures[target].result.result();
        if self.random.below(3) != 0 {
            let dst = (!last).then(|| self.fresh());
            self.code.push(match dst {
                Some(dst) => I::Call {
                    dst: r(dst),
                    function,
                    args,
                    argument_ownership,
                    result_ownership,
                },
                None => I::TailCall {
                    function,
                    args,
                    argument_ownership,
                    result_ownership,
                },
            });
            return dst;
        }
        let mut given = self.random.below(args.len());
        let mut closure = self.fresh();
        self.code.push(I::Closure {
            dst: r(closure),
            function,
            captures: args[..given].to_vec(),
            capture_ownership: argument_ownership[..given].to_vec(),
        });
        if args.len() - given > 1 && self.random.below(3) == 0 {
            let more = given + 1 + self.random.below(args.len() - given - 1);
            let partial = self.fresh();
            self.code.push(I::Apply {
                dst: r(partial),
                closure: r(closure),
                args: args[given..more].to_vec(),
                argument_ownership: argument_ownership[given..more].to_vec(),
                result_ownership: C::Owned,
            });
            (closure, given) = (partial, more);
        }
        let dst = (!last).then(|| self.fresh());
        let (closure, args) = (r(closure), args[given..].to_vec());
        let mut argument_ownership = argument_ownership[given..].to_vec();
        // Now and then the call and the closure disagree, which only the running program shows.
        // A last call's result is this function's own, so that disagreement is refused earlier.
        let mut result_ownership = result_ownership;
        match self.random.below(60) {
            0 if !last => result_ownership = C::Erased,
            1 => argument_ownership[0] = A::Borrowed,
            _ => {}
        }
        self.code.push(match dst {
            Some(dst) => I::Apply {
                dst: r(dst),
                closure,
                args,
                argument_ownership,
                result_ownership,
            },
            None => I::TailApply {
                closure,
                args,
                argument_ownership,
                result_ownership,
            },
        });
        dst
    }

    fn operation(&mut self, values: &mut Values) {
        if self.rewrites && self.random.below(8) == 0 {
            let numbers = values.iter().filter(|value| value.1 == Kind::Number);
            let numbers: Vec<u16> = numbers.map(|value| value.0).collect();
            if !numbers.is_empty() {
                let dst = r(numbers[self.random.below(numbers.len())]);
                let value = self.random.number();
                self.code.push(I::Nat { dst, value });
            }
        }
        let has_integers = self.kinds.contains(&Kind::Wide);
        if has_integers && self.random.below(3) != 0 {
            let made = self.integer_operation(values);
            values.push(made);
            return;
        }
        let (item, holder) = match self.random.below(3) {
            0 if has_integers => (Kind::Wide, Kind::Words),
            0 => (Kind::Array, Kind::Rows),
            _ => (Kind::Number, Kind::Array),
        };
        let (made, kind) = match self.random.below(13) {
            0..=3 => {
                const ROWS: [&str; 7] = [
                    "extern:Nat.add",
                    "extern:Nat.sub",
                    "extern:Nat.mul",
                    "extern:Nat.div",
                    "extern:Nat.mod",
                    "extern:Nat.decLt",
                    "extern:Nat.decEq",
                ];
                let row = ROWS[self.random.below(ROWS.len())];
                let args = [
                    self.read(values, Kind::Number),
                    self.read(values, Kind::Number),
                ];
                (self.row(row, &args), Kind::Number)
            }
            4 => {
                let array = self.read(values, holder);
                (self.row("extern:Array.size", &[array]), Kind::Number)
            }
            5 if self.random.below(2) == 0 => {
                // Outside its array this one reports a panic, so there is an element.
                let value = self.take(values, item);
                let array = self.take(values, holder);
                let array = self.row("extern:Array.push", &[array, value]);
                values.push((array, holder));
                let number = self.read(values, Kind::Number);
                let size = self.row("extern:Array.size", &[array]);
                let index = self.row("extern:Nat.mod", &[number, size]);
                let default = self.read(values, item);
                (
                    self.row("extern:Array.get!Internal", &[default, array, index]),
                    item,
                )
            }
            5 | 6 => {
                let array = self.read(values, holder);
                let index = self.index(values, array);
                (self.row("extern:Array.getInternal", &[array, index]), item)
            }
            7 => {
                let array = self.read(values, holder);
                let index = self.index(values, array);
                let mut value = self.take(values, item);
                let changed = self.copy(array);
                if value == index {
                    value = self.copy(value);
                } else if self.random.below(2) == 0 {
                    values.retain(|kept| kept.0 != array);
                }
                (
                    self.row("extern:Array.set", &[changed, index, value]),
                    holder,
                )
            }
            8 => {
                let value = self.take(values, item);
                let array = self.take(values, holder);
                (self.row("extern:Array.push", &[array, value]), holder)
            }
            9 => {
                let fields = [
                    self.read(values, Kind::Number),
                    self.read(values, Kind::Array),
                ];
                (self.make(RECORD, &fields), Kind::Record)
            }
            10 => {
                let record = self.read(values, Kind::Record);
                if self.random.below(2) == 0 {
                    (self.field(record, RECORD, 0), Kind::Number)
                } else {
                    (self.field(record, RECORD, 1), Kind::Array)
                }
            }
            11 => {
                let fields = [
                    self.read(values, Kind::Number),
                    self.read(values, Kind::List),
                ];
                (self.make(CONS, &fields), Kind::List)
            }
            _ => {
                let kind = self.kinds[self.random.below(self.kinds.len())];
                let src = self.read(values, kind);
                let dst = self.fresh();
                self.code.push(I::Copy {
                    dst: r(dst),
                    src: r(src),
                });
                (dst, kind)
            }
        };
        values.push((made, kind));
    }

    fn integer_operation(&mut self, values: &mut Values) -> (u16, Kind) {
        const BINARY: [&str; 10] = [
            "add",
            "sub",
            "mul",
            "div",
            "mod",
            "land",
            "lor",
            "xor",
            "shiftLeft",
            "shiftRight",
        ];
        const INTEGER: [Kind; 5] = [Kind::Wide, Kind::Wide, Kind::Wide, Kind::Half, Kind::Byte];
        let kind = INTEGER[self.random.below(INTEGER.len())];
        let family = kind.family();
        let any = |names: &[&str], random: &mut Random| {
            format!("extern:{family}.{}", names[random.below(names.len())])
        };
        match self.random.below(12) {
            0..=4 => {
                let row = any(&BINARY, self.random);
                let args = [self.read(values, kind), self.read(values, kind)];
                (self.row(&row, &args), kind)
            }
            5 => {
                let row = any(&["complement", "neg", "log2"], self.random);
                let args = [self.read(values, kind)];
                (self.row(&row, &args), kind)
            }
            6 => {
                let row = any(&["decEq", "decLe", "decLt"], self.random);
                let args = [self.read(values, kind), self.read(values, kind)];
                (self.row(&row, &args), Kind::Number)
            }
            7 => {
                let args = [self.read(values, kind)];
                let row = format!("extern:{family}.toNat");
                (self.row(&row, &args), Kind::Number)
            }
            8 => {
                let args = [self.read(values, Kind::Number)];
                let row = format!("extern:{family}.ofNat");
                (self.row(&row, &args), kind)
            }
            9 => {
                let others = [Kind::Byte, Kind::Half, Kind::Wide].map(|to| (to, to.family()));
                let others = others.into_iter().filter(|(to, _)| *to != kind);
                let (to, name) = others.clone().nth(self.random.below(2)).unwrap();
                let args = [self.read(values, kind)];
                let row = format!("extern:{family}.to{name}");
                (self.row(&row, &args), to)
            }
            10 => {
                let args = [self.read(values, Kind::Wide), self.read(values, Kind::Wide)];
                (self.row("extern:mixHash", &args), Kind::Wide)
            }
            _ => {
                let seal = self.read(values, Kind::Seal);
                if self.random.below(3) == 0 {
                    (self.field(seal, SEAL, 1), Kind::Number)
                } else {
                    (self.field(seal, SEAL, 0), Kind::Wide)
                }
            }
        }
    }

    /// Inside the array, unless it is empty; now and then any number at all.
    fn index(&mut self, values: &mut Values, array: u16) -> u16 {
        let number = self.read(values, Kind::Number);
        if self.random.below(40) == 0 {
            return number;
        }
        let size = self.row("extern:Array.size", &[array]);
        self.row("extern:Nat.mod", &[number, size])
    }

    fn block(&mut self, mut values: Values, height: usize) {
        for _ in 0..1 + self.random.below(5) {
            self.operation(&mut values);
            if height == 3 && self.random.below(5) == 0 {
                let target = 1 + self.random.below(self.signatures.len() - 1);
                let kind = self.signatures[target].result;
                let result = self.call(&mut values, target, false);
                values.extend(result.map(|dst| (dst, kind)));
            }
        }
        if height > 0 && self.random.below(3) != 0 {
            let list = (self.random.below(3) == 0).then(|| self.read(&mut values, Kind::List));
            // One test holds for the empty list, the other for any other.
            let mut by_shape = false;
            let condition = match list {
                Some(list) => {
                    let (dst, src) = (r(self.fresh()), r(list));
                    by_shape = self.random.below(2) == 0;
                    self.code.push(if by_shape {
                        I::CtorTest {
                            dst,
                            src,
                            expected_tag: CONS,
                            expected_fields: 2,
                        }
                    } else {
                        I::ScalarTagTest {
                            dst,
                            src,
                            expected_tag: 0,
                        }
                    });
                    dst.get()
                }
                None => {
                    let kind = match self.random.below(3) {
                        0 | 1 if self.kinds.contains(&Kind::Wide) => {
                            [Kind::Wide, Kind::Wide, Kind::Byte, Kind::Half][self.random.below(4)]
                        }
                        _ => Kind::Number,
                    };
                    let family = match kind {
                        Kind::Number => "Nat",
                        kind => kind.family(),
                    };
                    let args = [self.read(&mut values, kind), self.read(&mut values, kind)];
                    let test = ["decLe", "decEq", "decLt"][self.random.below(3)];
                    self.row(&format!("extern:{family}.{test}"), &args)
                }
            };
            let branch = self.code.len();
            let target = |at: usize| Pc::new(at as u32);
            self.code.push(I::JumpIfZero {
                cond: r(condition),
                zero: target(branch + 1),
                nonzero: target(branch + 1),
            });
            let mut full = values.clone();
            let open = |body: &mut Self, values: &mut Values| {
                if let Some(list) = list {
                    let head = body.field(list, CONS, 0);
                    let tail = body.field(list, CONS, 1);
                    values.extend([(head, Kind::Number), (tail, Kind::List)]);
                }
            };
            if !by_shape {
                open(self, &mut full);
            }
            self.block(full, height - 1);
            self.code[branch] = I::JumpIfZero {
                cond: r(condition),
                zero: target(branch + 1),
                nonzero: target(self.code.len()),
            };
            if by_shape {
                open(self, &mut values);
            }
            self.block(values, height - 1);
            return;
        }
        let targets: Vec<usize> = (1..self.signatures.len())
            .filter(|index| self.signatures[*index].result == self.result)
            .collect();
        if !targets.is_empty() && self.random.below(5) != 0 {
            let target = targets[self.random.below(targets.len())];
            self.call(&mut values, target, true);
            return;
        }
        let src = self.read(&mut values, self.result);
        self.code.push(I::Return { src: r(src) });
    }
}

/// Each function's first argument is fuel, so every program ends.
fn generated(seed: u64) -> ValidatedProgram {
    let mut random = Random(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let kinds = match seed % 3 {
        0 => PLAIN,
        1 => INTEGERS,
        _ => &KINDS,
    };
    let mut signatures = vec![Signature {
        parameters: Vec::new(),
        result: Kind::Number,
    }];
    for _ in 0..1 + random.below(3) {
        let parameters = std::iter::once((Kind::Number, A::Borrowed))
            .chain((0..random.below(9)).map(|_| {
                let kind = kinds[random.below(kinds.len())];
                let is_number = matches!(kind, Kind::Number | Kind::Byte | Kind::Half);
                let mode = if is_number || random.below(2) == 0 {
                    A::Borrowed
                } else {
                    A::Owned
                };
                (kind, mode)
            }))
            .collect();
        signatures.push(Signature {
            parameters,
            result: kinds[random.below(kinds.len())],
        });
    }
    signatures[0].result = signatures[1].result;
    let mut functions = Vec::new();
    for index in 0..signatures.len() {
        let signature = &signatures[index];
        let arity = signature.parameters.len() as u16;
        let mut body = Body {
            random: &mut random,
            signatures: &signatures,
            kinds,
            code: Vec::new(),
            next: arity,
            fuel: 0,
            result: signature.result,
            rewrites: seed.is_multiple_of(4),
        };
        let mut values: Values = signature
            .parameters
            .iter()
            .enumerate()
            .map(|(register, (kind, _))| (register as u16, *kind))
            .collect();
        if index == 0 {
            body.fuel = body.nat(2 + seed % 9);
            let (args, argument_ownership) = body.arguments(&mut values, 1);
            let dst = body.fresh();
            body.code.extend([
                I::Call {
                    dst: r(dst),
                    function: FunctionId::new(1),
                    args,
                    argument_ownership,
                    result_ownership: signature.result.result(),
                },
                I::Return { src: r(dst) },
            ]);
        } else {
            body.code.push(I::JumpIfZero {
                cond: r(0),
                zero: Pc::new(1),
                nonzero: Pc::new(1),
            });
            let src = body.read(&mut values.clone(), signature.result);
            body.code.push(I::Return { src: r(src) });
            body.code[0] = I::JumpIfZero {
                cond: r(0),
                zero: Pc::new(1),
                nonzero: Pc::new(body.code.len() as u32),
            };
            body.fuel = body.row("extern:Nat.pred", &[0]);
            body.block(values, 3);
        }
        functions.push(Function {
            id: FunctionId::new(index as u32),
            arity,
            parameter_ownership: signature.parameters.iter().map(|p| p.1).collect(),
            result_ownership: signature.result.result(),
            register_count: body.next,
            code: body.code,
        });
    }
    let program = flbc::validate(Program::new(FunctionId::new(0), functions)).unwrap();
    // Without drops of its own, a program leaves its dead values to the loop.
    if seed.is_multiple_of(4) {
        return program;
    }
    flbc::insert_ownership(&program, OwnershipLimits::default())
        .unwrap()
        .into_program()
}

/// A value written out, up to a size that keeps shared parts from exploding.
fn written(value: &Obj, room: &mut usize) -> String {
    if *room == 0 {
        return "…".to_owned();
    }
    *room -= 1;
    if value.is_scalar() {
        return value.unbox().to_string();
    }
    if let Some((_, _, limbs)) = value.try_mpz_view() {
        return format!("large {limbs:?}");
    }
    if value_kind(value) == ValueKind::String {
        let (size, _, _, bytes) = value.string_view();
        return format!("{:?}", String::from_utf8_lossy(&bytes[..size - 1]));
    }
    if let Some((size, _)) = value.try_array_view() {
        let items: Vec<_> = (0..size.min(*room))
            .map(|index| written(&value.array_child(index), room))
            .collect();
        return format!("[{size}: {}]", items.join(", "));
    }
    if let Some(bits) = value.try_ctor_scalar_u64(0)
        && value.header().other == 0
    {
        return format!("box {bits}");
    }
    format!(
        "{}({}, {})",
        value.obj_tag(),
        written(&value.ctor_child(0), room),
        written(&value.ctor_child(1), room)
    )
}

fn run(
    program: &ValidatedProgram,
    limits: ExecutionLimits,
    probe: Option<&dyn CancellationProbe>,
) -> (String, Option<(u64, u64)>) {
    match execute(program, limits, probe) {
        Outcome::Complete(VmExit::Returned(done)) => (
            written(&done.value, &mut 400),
            Some((done.usage.steps, done.usage.peak_stack_depth)),
        ),
        Outcome::Complete(VmExit::Refused { refusal, usage }) => (
            format!("refused {refusal:?}"),
            Some((usage.steps, usage.peak_stack_depth)),
        ),
        other => (format!("{other:?}"), None),
    }
}

/// The record of live objects is one for the whole process, and tests run at once.
static RECORDING: Mutex<()> = Mutex::new(());

/// What the fast loop makes of the program, checked against the general one.
fn agree(
    program: &ValidatedProgram,
    limits: ExecutionLimits,
    name: &str,
) -> (String, Option<(u64, u64)>) {
    let _alone = RECORDING.lock().unwrap_or_else(PoisonError::into_inner);
    shadow::enable();
    let fast = run(program, limits, None);
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "{name} keeps objects under {limits:?}");
    assert!(
        events.iter().all(|event| !matches!(
            event.kind,
            shadow::EventKind::DoubleRelease | shadow::EventKind::ForeignPointer
        )),
        "{name} releases twice under {limits:?}"
    );
    let general = run(program, limits, Some(&NeverCancelled));
    assert_eq!(fast, general, "{name} under {limits:?}");
    fast
}

#[test]
fn generated_programs_of_many_functions_end_alike_in_every_loop() {
    let (mut answers, mut refusals, mut wide, mut closures) = (0, 0, 0, 0);
    for seed in 1..=2400u64 {
        let program = generated(seed);
        let name = format!("program {seed}");
        wide += usize::from(program.functions().iter().any(|function| {
            function.code.iter().any(
                |instruction| matches!(instruction, I::TailCall { args, .. } if args.len() > 4),
            )
        }));
        closures += usize::from(program.functions().iter().any(|function| {
            function
                .code
                .iter()
                .any(|instruction| matches!(instruction, I::TailApply { .. }))
        }));
        let limits = ExecutionLimits {
            max_steps: 20_000,
            ..ExecutionLimits::default()
        };
        let (answer, usage) = agree(&program, limits, &name);
        let Some((steps, depth)) = usage else {
            continue;
        };
        if answer.starts_with("refused") {
            refusals += 1;
        } else {
            answers += 1;
        }
        for max_steps in (0..steps).step_by(1 + steps as usize / 25) {
            let limits = ExecutionLimits {
                max_steps,
                ..limits
            };
            agree(&program, limits, &name);
        }
        for max_stack_depth in 0..depth.min(8) {
            let limits = ExecutionLimits {
                max_stack_depth,
                ..limits
            };
            agree(&program, limits, &name);
        }
    }
    assert!(answers > 1200, "{answers} programs answer");
    assert!(refusals > 30, "{refusals} programs are refused");
    assert!(wide > 300, "{wide} programs have a wide tail call");
    assert!(
        closures > 300,
        "{closures} programs end in a closure's call"
    );
}

/// Arity, registers and code.
type Written = (u16, u16, Vec<I>);

/// A program that calls the first of these functions with `argument`, for such a `result`.
fn by_hand(argument: u64, functions: &[Written], result: C) -> Program {
    let entry = vec![
        I::Nat {
            dst: r(0),
            value: argument,
        },
        I::Call {
            dst: r(1),
            function: FunctionId::new(1),
            args: vec![r(0)],
            argument_ownership: vec![A::Borrowed],
            result_ownership: result,
        },
        I::Return { src: r(1) },
    ];
    let functions = std::iter::once((0, 2, entry))
        .chain(functions.iter().cloned())
        .enumerate()
        .map(|(index, (arity, register_count, code))| Function {
            id: FunctionId::new(index as u32),
            arity,
            parameter_ownership: vec![A::Borrowed; arity.into()],
            result_ownership: if index == 1 { result } else { C::OwnedOrScalar },
            register_count,
            code,
        })
        .collect();
    Program::new(FunctionId::new(0), functions)
}

fn call(dst: u16, function: u32, argument: u16) -> I {
    I::Call {
        dst: r(dst),
        function: FunctionId::new(function),
        args: vec![r(argument)],
        argument_ownership: vec![A::Borrowed],
        result_ownership: C::OwnedOrScalar,
    }
}

/// Shapes that the generated programs do not happen to have.
#[test]
fn unusual_programs_end_alike_in_every_loop() {
    let nat = |dst, value| I::Nat { dst: r(dst), value };
    let add = |dst, a, b| native(dst, "extern:Nat.add", &[a, b]);
    let give = |src| I::Return { src: r(src) };
    let to_last = |args: &[u16]| I::TailCall {
        function: FunctionId::new(2),
        args: args.iter().copied().map(r).collect(),
        argument_ownership: vec![A::Borrowed; args.len()],
        result_ownership: C::OwnedOrScalar,
    };
    let unless_zero = |cond, zero, nonzero| I::JumpIfZero {
        cond: r(cond),
        zero: Pc::new(zero),
        nonzero: Pc::new(nonzero),
    };
    let cases: Vec<(&str, u64, Vec<Written>, &str)> = vec![
        (
            // Register 2 is free while 3 is written, and is then written again.
            "a register written twice",
            10,
            vec![(
                1,
                6,
                vec![
                    nat(1, 1),
                    add(2, 0, 1),
                    add(3, 2, 1),
                    nat(4, 5),
                    add(2, 0, 4),
                    add(5, 3, 2),
                    give(5),
                ],
            )],
            "27",
        ),
        (
            // Of the two results, one is an object and the other could be a word.
            "a register that receives two results",
            10,
            vec![
                (
                    1,
                    4,
                    vec![
                        call(1, 2, 0),
                        add(2, 1, 0),
                        call(1, 3, 0),
                        add(3, 1, 2),
                        give(3),
                    ],
                ),
                (
                    1,
                    3,
                    vec![nat(1, 15), native(2, "extern:Nat.gcd", &[0, 1]), give(2)],
                ),
                (1, 3, vec![nat(1, 1), add(2, 0, 1), give(2)]),
            ],
            "26",
        ),
        (
            "one value in two fields",
            7,
            vec![(
                1,
                8,
                vec![
                    made(1, RECORD, &[0, 0]),
                    made(2, RECORD, &[1, 1]),
                    part(3, 2, RECORD, 0),
                    part(4, 2, RECORD, 1),
                    part(5, 3, RECORD, 0),
                    part(6, 4, RECORD, 1),
                    add(7, 5, 6),
                    give(7),
                ],
            )],
            "14",
        ),
        (
            "one value for two parameters of the next turn",
            3,
            vec![
                (1, 2, vec![made(1, RECORD, &[0, 0]), to_last(&[0, 1, 1])]),
                (
                    3,
                    8,
                    vec![
                        unless_zero(0, 1, 5),
                        part(3, 1, RECORD, 0),
                        part(4, 2, RECORD, 1),
                        add(5, 3, 4),
                        give(5),
                        native(6, "extern:Nat.pred", &[0]),
                        made(7, RECORD, &[0, 0]),
                        to_last(&[6, 7, 7]),
                    ],
                ),
            ],
            "2",
        ),
        (
            "a native operation that is refused in the middle of a block",
            7,
            vec![(
                1,
                3,
                vec![
                    native(1, "extern:String.length", &[0]),
                    add(2, 0, 1),
                    give(2),
                ],
            )],
            "refused",
        ),
    ];
    // Both ways out of a branch use one object as a number.
    let either = |argument, answer| {
        let code = vec![
            nat(1, 12),
            native(2, "extern:Nat.gcd", &[0, 1]),
            unless_zero(0, 3, 5),
            add(3, 2, 1),
            give(3),
            add(4, 2, 2),
            give(4),
        ];
        let name = "an object that is a number on both ways";
        (name, argument, vec![(1, 5, code)], answer)
    };
    let mut programs: Vec<(&str, Program, &str)> = cases
        .into_iter()
        .chain([either(0, "24"), either(8, "8")])
        .map(|(name, argument, functions, answer)| {
            (
                name,
                by_hand(argument, &functions, C::OwnedOrScalar),
                answer,
            )
        })
        .collect();
    let number = by_hand(7, &[(1, 1, vec![give(0)])], C::Owned);
    programs.push(("a number returned for an object", number, "refused"));
    for (name, program, answer) in programs {
        let program = flbc::validate(program).unwrap();
        let mut forms = vec![program.clone()];
        // The rewritten registers cannot get drops.
        if let Ok(owned) = flbc::insert_ownership(&program, OwnershipLimits::default()) {
            forms.push(owned.into_program());
        }
        for program in &forms {
            let limits = ExecutionLimits::default();
            let (ending, usage) = agree(program, limits, name);
            assert!(ending.starts_with(answer), "{name}: {ending}");
            let (steps, depth) = usage.expect("the default allowance is enough");
            for max_steps in 0..steps {
                let limits = ExecutionLimits {
                    max_steps,
                    ..limits
                };
                agree(program, limits, name);
            }
            for max_stack_depth in 0..depth {
                let limits = ExecutionLimits {
                    max_stack_depth,
                    ..limits
                };
                agree(program, limits, name);
            }
        }
    }
}

/// Every operation on two numbers of which one or both need a limb of their own, and on their
/// neighbours: the answer has the form that the general loop gives it, under every limit on the
/// size of a number.
#[test]
fn numbers_of_one_limb_end_alike_in_every_loop() {
    const NAMES: [&str; 13] = [
        "add", "sub", "mul", "div", "mod", "land", "lor", "xor", "beq", "ble", "decEq", "decLe",
        "decLt",
    ];
    let numbers: [&[u64]; 9] = [
        &[],
        &[1],
        &[3],
        &[(1 << 63) - 1],
        &[1 << 63],
        &[(1 << 63) + 1],
        &[u64::MAX],
        &[0, 1],
        &[u64::MAX, 7],
    ];
    let load = |dst, limbs: &[u64]| match limbs {
        [] => I::Nat {
            dst: r(dst),
            value: 0,
        },
        [value] if *value < 1 << 63 => I::Nat {
            dst: r(dst),
            value: *value,
        },
        limbs => I::NatBig {
            dst: r(dst),
            limbs_le: limbs.to_vec(),
        },
    };
    let mut large = 0;
    for name in NAMES {
        for left in numbers {
            for right in numbers {
                let code = vec![
                    load(1, left),
                    load(2, right),
                    native(3, &format!("extern:Nat.{name}"), &[1, 2]),
                    I::Return { src: r(3) },
                ];
                let program = by_hand(0, &[(1, 4, code)], C::OwnedOrScalar);
                let program = flbc::validate(program).unwrap();
                for max_nat_magnitude_bytes in [7, 8, 15, 16, 24, 1 << 20] {
                    let limits = ExecutionLimits {
                        max_nat_magnitude_bytes,
                        ..ExecutionLimits::default()
                    };
                    let case = format!("Nat.{name} {left:?} {right:?}");
                    let (answer, _) = agree(&program, limits, &case);
                    large += usize::from(answer.starts_with("large"));
                }
            }
        }
    }
    assert!(large > 100, "{large} answers need a limb of their own");
}

/// A loop that writes numbers into a string, as `s ++ toString n ++ ","` does.
#[test]
fn text_built_in_a_loop_ends_alike_in_every_loop() {
    let turn = |args: [u16; 3], moved: bool| I::TailCall {
        function: FunctionId::new(2),
        args: args.map(r).to_vec(),
        argument_ownership: vec![
            A::Borrowed,
            A::Borrowed,
            if moved { A::Owned } else { A::Borrowed },
        ],
        result_ownership: C::Owned,
    };
    let text = |dst, value: &str| I::String {
        dst: r(dst),
        value: value.to_owned(),
    };
    for moved in [false, true] {
        for (width, first) in [
            ("USize", 0),
            ("USize", 9),
            ("USize", (1 << 63) - 1),
            ("UInt64", 9),
        ] {
            let functions = [
                (
                    1,
                    3,
                    vec![text(1, "é:"), text(2, ""), turn([0, 0, 1], moved)],
                ),
                (
                    3,
                    11,
                    vec![
                        // The number above the second parameter by at most six.
                        native(3, "extern:Nat.sub", &[0, 1]),
                        I::Nat {
                            dst: r(4),
                            value: 6,
                        },
                        native(5, "extern:Nat.decLt", &[3, 4]),
                        I::JumpIfZero {
                            cond: r(5),
                            zero: Pc::new(4),
                            nonzero: Pc::new(6),
                        },
                        I::Copy {
                            dst: r(10),
                            src: r(2),
                        },
                        I::Return { src: r(10) },
                        native(6, &format!("extern:{width}.ofNat"), &[0]),
                        native(7, "extern:USize.repr", &[6]),
                        I::Copy {
                            dst: r(8),
                            src: r(2),
                        },
                        native(8, "extern:String.append", &[8, 7]),
                        text(9, ","),
                        native(8, "extern:String.append", &[8, 9]),
                        I::Nat {
                            dst: r(4),
                            value: 1,
                        },
                        native(3, "extern:Nat.add", &[0, 4]),
                        turn([3, 1, 8], moved),
                    ],
                ),
            ];
            let mut program = by_hand(first, &functions, C::Owned);
            for function in &mut program.functions {
                function.result_ownership = C::Owned;
            }
            if moved {
                program.functions[2].parameter_ownership[2] = A::Owned;
            }
            let name = format!("text of {width} from {first}, moved: {moved}");
            let program = match flbc::validate(program.clone()) {
                Ok(program) => program,
                Err(error) => panic!("{name}: {error:?}"),
            };
            let limits = ExecutionLimits::default();
            let (answer, usage) = agree(&program, limits, &name);
            let expected: String = (0..6).map(|turn| format!("{},", first + turn)).collect();
            assert_eq!(answer, format!("{:?}", format!("é:{expected}")), "{name}");
            for max_steps in 0..usage.unwrap().0 {
                let limits = ExecutionLimits {
                    max_steps,
                    ..limits
                };
                agree(&program, limits, &name);
            }
        }
    }
}
