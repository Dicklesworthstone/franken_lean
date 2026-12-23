//! The fast loops are invisible: generated programs of several functions answer,
//! count, stop and release exactly as in the general loop.
//!
//! Functions take up to nine parameters (numbers, arrays, records, lists), moved
//! or lent, branch on what they compute, and call each other, last or not, by name
//! or through a closure over some of the arguments, supplied at once or in two steps.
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
use fln_vm::interpreter::{CancellationProbe, ExecutionLimits, VmExit, execute};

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
    /// A number and an array.
    Record,
    /// Empty is the scalar 0; otherwise a number and a list.
    List,
}

const KINDS: [Kind; 4] = [Kind::Number, Kind::Array, Kind::Record, Kind::List];
const RECORD: u8 = 0;
const CONS: u8 = 1;

impl Kind {
    fn result(self) -> C {
        match self {
            Self::Array | Self::Record => C::Owned,
            Self::Number | Self::List => C::OwnedOrScalar,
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
    code: Vec<I>,
    next: u16,
    fuel: u16,
    result: Kind,
}

const fn r(index: u16) -> Register {
    Register::new(index)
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
        let row = EXTERN_ROWS.iter().find(|row| row.id == name).unwrap();
        let ownership = Ownership::parse(row.ownership).unwrap();
        self.code.push(I::Intrinsic {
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
        });
        dst
    }

    fn make(&mut self, tag: u8, fields: &[u16]) -> u16 {
        let dst = self.fresh();
        self.code.push(I::Ctor {
            dst: r(dst),
            tag,
            fields: fields.iter().copied().map(r).collect(),
            scalar_bytes: Vec::new(),
        });
        dst
    }

    fn field(&mut self, src: u16, tag: u8, field: u16) -> u16 {
        let dst = self.fresh();
        self.code.push(I::CtorField {
            dst: r(dst),
            src: r(src),
            expected_tag: tag,
            expected_fields: 2,
            field,
        });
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
            Kind::Array => {
                let items: Vec<Register> = (0..self.random.below(5))
                    .map(|_| r(self.read(values, Kind::Number)))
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
                let array = self.read(values, Kind::Array);
                (self.row("extern:Array.size", &[array]), Kind::Number)
            }
            5 | 6 => {
                let array = self.read(values, Kind::Array);
                let index = self.index(values, array);
                (
                    self.row("extern:Array.getInternal", &[array, index]),
                    Kind::Number,
                )
            }
            7 => {
                let array = self.read(values, Kind::Array);
                let index = self.index(values, array);
                let value = self.take(values, Kind::Number);
                let dst = self.fresh();
                self.code.push(I::Copy {
                    dst: r(dst),
                    src: r(array),
                });
                if value != index && self.random.below(2) == 0 {
                    values.retain(|kept| kept.0 != array);
                }
                let value = if value == index {
                    let dst = self.fresh();
                    self.code.push(I::Copy {
                        dst: r(dst),
                        src: r(value),
                    });
                    dst
                } else {
                    value
                };
                (
                    self.row("extern:Array.set", &[dst, index, value]),
                    Kind::Array,
                )
            }
            8 => {
                let value = self.take(values, Kind::Number);
                let array = self.take(values, Kind::Array);
                (self.row("extern:Array.push", &[array, value]), Kind::Array)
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
                let kind = KINDS[self.random.below(KINDS.len())];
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
            let condition = match list {
                Some(list) => {
                    let dst = self.fresh();
                    self.code.push(I::ScalarTagTest {
                        dst: r(dst),
                        src: r(list),
                        expected_tag: 0,
                    });
                    dst
                }
                None => {
                    let args = [
                        self.read(&mut values, Kind::Number),
                        self.read(&mut values, Kind::Number),
                    ];
                    let tests = ["extern:Nat.decLe", "extern:Nat.decEq", "extern:Nat.decLt"];
                    let test = tests[self.random.below(tests.len())];
                    self.row(test, &args)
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
            if let Some(list) = list {
                let head = self.field(list, CONS, 0);
                let tail = self.field(list, CONS, 1);
                full.extend([(head, Kind::Number), (tail, Kind::List)]);
            }
            self.block(full, height - 1);
            self.code[branch] = I::JumpIfZero {
                cond: r(condition),
                zero: target(branch + 1),
                nonzero: target(self.code.len()),
            };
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
    let mut signatures = vec![Signature {
        parameters: Vec::new(),
        result: Kind::Number,
    }];
    for _ in 0..1 + random.below(3) {
        let parameters = std::iter::once((Kind::Number, A::Borrowed))
            .chain((0..random.below(9)).map(|_| {
                let kind = KINDS[random.below(KINDS.len())];
                let mode = if kind == Kind::Number || random.below(2) == 0 {
                    A::Borrowed
                } else {
                    A::Owned
                };
                (kind, mode)
            }))
            .collect();
        signatures.push(Signature {
            parameters,
            result: KINDS[random.below(KINDS.len())],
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
            code: Vec::new(),
            next: arity,
            fuel: 0,
            result: signature.result,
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
    if let Some((size, _)) = value.try_array_view() {
        let items: Vec<_> = (0..size.min(*room))
            .map(|index| written(&value.array_child(index), room))
            .collect();
        return format!("[{size}: {}]", items.join(", "));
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

/// What the fast loop makes of the program, checked against the general one.
fn agree(
    program: &ValidatedProgram,
    limits: ExecutionLimits,
    name: &str,
) -> (String, Option<(u64, u64)>) {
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
    for seed in 1..=1200u64 {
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
    assert!(answers > 600, "{answers} programs answer");
    assert!(refusals > 30, "{refusals} programs are refused");
    assert!(wide > 300, "{wide} programs have a wide tail call");
    assert!(
        closures > 300,
        "{closures} programs end in a closure's call"
    );
}
