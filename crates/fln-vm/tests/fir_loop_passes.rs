//! Turning a library loop into the loop its source describes is invisible to the program's answer
//! (bead `fln-golem-ordinary-loops-fbj6`).
//!
//! `for i in [0:n] do …` reaches FIR as a driver that takes the loop body as a closure, threads
//! the state as a tuple and receives each step wrapped in `yield` or `done`. This suite builds
//! such programs from a seed (random bodies, early exits, helpers with several branches, nested
//! loops, panics) and runs each on Golem as written and as `fir::optimize` rewrites it. The two
//! must return the same number, or panic with the same message: every panic in a program has its
//! own message, so an effect that moved ahead of another is a different answer.
//!
//! The state also carries a text. Appending consumes its first operand and extends it in place
//! when nothing else holds it, so a rewrite that lost a copy shows up as another text's length.
#![forbid(unsafe_code)]

use fln_comp::fir::{
    self, Binding, Block, BlockId, ClosureTypeDecl, ClosureTypeId, ConstructorDecl, ConstructorId,
    EffectClass, Function, FunctionId, IntrinsicDecl, IntrinsicId, Operation, Program,
    ProjectionDecl, ProjectionId, Terminator, ValidatedProgram, ValidationLimits, ValueId,
    ValueType,
};
use fln_comp::flbc::{
    self, ArgumentOwnership as A, CallableResultOwnership as R, CodecLimits, ResultOwnership,
};
use fln_core::outcome::Outcome;
use fln_vm::interpreter::{self, ExecutionLimits, VmExit};

const BODY: ClosureTypeId = ClosureTypeId::new(0);
const ADD: IntrinsicId = IntrinsicId::new(0);
const MUL: IntrinsicId = IntrinsicId::new(1);
const PRED: IntrinsicId = IntrinsicId::new(2);
const APPEND: IntrinsicId = IntrinsicId::new(3);
const LENGTH: IntrinsicId = IntrinsicId::new(4);
/// The loop state `(a, b, text)`.
const PAIR: ConstructorId = ConstructorId::new(0);
const DONE: ConstructorId = ConstructorId::new(1);
const YIELD: ConstructorId = ConstructorId::new(2);
const FIRST: ProjectionId = ProjectionId::new(0);
const SECOND: ProjectionId = ProjectionId::new(1);
const DONE_STATE: ProjectionId = ProjectionId::new(2);
const YIELD_STATE: ProjectionId = ProjectionId::new(3);
const TEXT: ProjectionId = ProjectionId::new(4);

const ENTRY: u32 = 0;
const DRIVER: u32 = 1;
const START: u32 = 2;
const HELPER: u32 = 3;
const OUTER_BODY: u32 = 4;
const INNER_BODY: u32 = 5;
/// A function without parameters: a constant that takes work to compute.
const CONSTANT: u32 = 6;

/// A small deterministic generator (xorshift64*).
struct Random(u64);

impl Random {
    fn below(&mut self, bound: usize) -> usize {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        let word = self.0.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 33;
        usize::try_from(word).unwrap() % bound
    }

    fn one_in(&mut self, bound: usize) -> bool {
        self.below(bound) == 0
    }

    /// One of `values`; as often as not one of the last three, so that work feeds later work.
    fn pick(&mut self, values: &[ValueId]) -> ValueId {
        let first = if self.one_in(2) {
            values.len().saturating_sub(3)
        } else {
            0
        };
        values[first + self.below(values.len() - first)]
    }
}

/// A function under construction. Blocks are completed in order, so value identifiers follow the
/// order of the bindings.
struct Body {
    parameters: Vec<ValueType>,
    blocks: Vec<(Vec<Binding>, Option<Terminator>)>,
    next: u32,
}

/// The values a block can read.
#[derive(Clone)]
struct Scope {
    numbers: Vec<ValueId>,
    pairs: Vec<ValueId>,
    texts: Vec<ValueId>,
}

impl Body {
    fn new(parameters: Vec<ValueType>) -> Self {
        Self {
            next: u32::try_from(parameters.len()).unwrap(),
            parameters,
            blocks: Vec::new(),
        }
    }

    fn open(&mut self) -> usize {
        self.blocks.push((Vec::new(), None));
        self.blocks.len() - 1
    }

    fn bind(&mut self, block: usize, ty: ValueType, operation: Operation) -> ValueId {
        assert_eq!(block + 1, self.blocks.len(), "blocks are filled in order");
        let id = ValueId::new(self.next);
        self.next += 1;
        self.blocks[block].0.push(Binding { id, ty, operation });
        id
    }

    fn end(&mut self, block: usize, terminator: Terminator) {
        let slot = &mut self.blocks[block].1;
        assert!(slot.is_none(), "a block ends once");
        *slot = Some(terminator);
    }

    fn nat(&mut self, block: usize, value: u64) -> ValueId {
        self.bind(block, ValueType::Nat, Operation::Nat(value))
    }

    fn intrinsic(&mut self, block: usize, intrinsic: IntrinsicId, args: &[ValueId]) -> ValueId {
        self.bind(
            block,
            ValueType::Nat,
            Operation::Intrinsic {
                intrinsic,
                args: args.to_vec(),
            },
        )
    }

    fn text(&mut self, block: usize, value: &str) -> ValueId {
        self.bind(
            block,
            ValueType::String,
            Operation::String(value.to_string()),
        )
    }

    /// `text ++ more`, consuming a copy of `text` as ingress writes it.
    fn append(&mut self, block: usize, text: ValueId, more: ValueId) -> ValueId {
        let own = self.bind(block, ValueType::String, Operation::Alias(text));
        self.bind(
            block,
            ValueType::String,
            Operation::Intrinsic {
                intrinsic: APPEND,
                args: vec![own, more],
            },
        )
    }

    fn call(&mut self, block: usize, ty: ValueType, target: u32, args: &[ValueId]) -> ValueId {
        self.bind(
            block,
            ty,
            Operation::Call {
                function: FunctionId::new(target),
                args: args.to_vec(),
            },
        )
    }

    fn ctor(&mut self, block: usize, constructor: ConstructorId, fields: &[ValueId]) -> ValueId {
        self.bind(
            block,
            ValueType::Constructor,
            Operation::Ctor {
                constructor,
                fields: fields.to_vec(),
            },
        )
    }

    fn project(
        &mut self,
        block: usize,
        ty: ValueType,
        projection: ProjectionId,
        value: ValueId,
    ) -> ValueId {
        self.bind(block, ty, Operation::Project { projection, value })
    }

    fn closure(&mut self, block: usize, target: u32, captures: &[ValueId]) -> ValueId {
        self.bind(
            block,
            ValueType::Closure(BODY),
            Operation::Closure {
                closure_type: BODY,
                function: FunctionId::new(target),
                captures: captures.to_vec(),
                capture_ownership: vec![A::Borrowed; captures.len()],
            },
        )
    }

    fn finish(self, id: u32, result: ValueType) -> Function {
        Function {
            id: FunctionId::new(id),
            parameter_ownership: vec![A::Borrowed; self.parameters.len()],
            parameters: self.parameters,
            result,
            result_ownership: match result {
                ValueType::Nat => R::OwnedOrScalar,
                _ => R::Owned,
            },
            blocks: self
                .blocks
                .into_iter()
                .enumerate()
                .map(|(index, (bindings, terminator))| Block {
                    id: BlockId::new(u32::try_from(index).unwrap()),
                    bindings,
                    terminator: terminator.expect("every block ends"),
                })
                .collect(),
        }
    }
}

fn block_id(index: usize) -> BlockId {
    BlockId::new(u32::try_from(index).unwrap())
}

/// What a function being generated may call, and what its leaves return.
#[derive(Clone, Copy)]
enum Role {
    /// Returns a number.
    Helper,
    /// Returns a state; may call the helper.
    Constant,
    /// Returns a step; may call the helper and the constant.
    Inner,
    /// Returns a step; may call the helper and the constant, and run the inner loop.
    Outer,
}

struct Generator {
    random: Random,
    panics: usize,
}

impl Generator {
    /// A text in scope, or a new one.
    fn text(&mut self, body: &mut Body, block: usize, scope: &mut Scope) -> ValueId {
        if scope.texts.is_empty() || self.random.one_in(5) {
            let text = body.text(block, ["", "x", "yz"][self.random.below(3)]);
            scope.texts.push(text);
        }
        self.random.pick(&scope.texts)
    }

    fn state(&mut self, body: &mut Body, block: usize, scope: &mut Scope) -> ValueId {
        let text = self.text(body, block, scope);
        let fields = [
            self.random.pick(&scope.numbers),
            self.random.pick(&scope.numbers),
            text,
        ];
        body.ctor(block, PAIR, &fields)
    }

    /// Random work in `block`, extending what is in scope.
    fn work(&mut self, body: &mut Body, block: usize, scope: &mut Scope, role: Role) {
        for _ in 0..1 + self.random.below(5) {
            match self.random.below(13) {
                0 => {
                    let value = u64::try_from(self.random.below(7)).unwrap();
                    let value = body.nat(block, value);
                    scope.numbers.push(value);
                }
                1..=3 => {
                    let args = [
                        self.random.pick(&scope.numbers),
                        self.random.pick(&scope.numbers),
                    ];
                    let value = body.intrinsic(block, ADD, &args);
                    scope.numbers.push(value);
                }
                4 => {
                    // A bounded product: `x * 3` never needs more than a few limbs.
                    let three = body.nat(block, 3);
                    let factor = self.random.pick(&scope.numbers);
                    let value = body.intrinsic(block, MUL, &[factor, three]);
                    scope.numbers.push(value);
                }
                5 => {
                    let value = self.random.pick(&scope.numbers);
                    let value = body.intrinsic(block, PRED, &[value]);
                    scope.numbers.push(value);
                }
                6 => {
                    let pair = self.state(body, block, scope);
                    scope.pairs.push(pair);
                }
                7 | 8 => {
                    let text = self.text(body, block, scope);
                    let more = body.text(block, ["a", "bc"][self.random.below(2)]);
                    let text = body.append(block, text, more);
                    scope.texts.push(text);
                }
                9 => {
                    let text = self.text(body, block, scope);
                    let value = body.intrinsic(block, LENGTH, &[text]);
                    scope.numbers.push(value);
                }
                10 if !scope.pairs.is_empty() => {
                    let pair = self.random.pick(&scope.pairs);
                    let text = body.project(block, ValueType::String, TEXT, pair);
                    scope.texts.push(text);
                }
                11 if !scope.pairs.is_empty() => {
                    let pair = self.random.pick(&scope.pairs);
                    let side = [FIRST, SECOND][self.random.below(2)];
                    let value = body.project(block, ValueType::Nat, side, pair);
                    scope.numbers.push(value);
                }
                _ => self.call(body, block, scope, role),
            }
        }
    }

    fn call(&mut self, body: &mut Body, block: usize, scope: &mut Scope, role: Role) {
        if matches!(role, Role::Helper) {
            return;
        }
        if !matches!(role, Role::Constant) && self.random.one_in(4) {
            let state = body.call(block, ValueType::Constructor, CONSTANT, &[]);
            scope.pairs.push(state);
        }
        let pair = if scope.pairs.is_empty() || self.random.one_in(3) {
            self.state(body, block, scope)
        } else {
            self.random.pick(&scope.pairs)
        };
        if matches!(role, Role::Outer) && self.random.one_in(2) {
            let captured = self.random.pick(&scope.numbers);
            let closure = body.closure(block, INNER_BODY, &[captured]);
            let count = u64::try_from(self.random.below(4)).unwrap();
            let count = body.nat(block, count);
            let state = body.call(
                block,
                ValueType::Constructor,
                START,
                &[closure, count, pair],
            );
            scope.pairs.push(state);
        } else {
            let number = self.random.pick(&scope.numbers);
            let value = body.call(block, ValueType::Nat, HELPER, &[number, pair]);
            scope.numbers.push(value);
        }
    }

    /// A tree of blocks whose leaves return or, rarely, panic.
    fn tree(&mut self, body: &mut Body, mut scope: Scope, role: Role, depth: usize) -> usize {
        let block = body.open();
        self.work(body, block, &mut scope, role);
        if depth > 0 && !self.random.one_in(3) {
            let condition = self.random.pick(&scope.numbers);
            let zero = self.tree(body, scope.clone(), role, depth - 1);
            let nonzero = self.tree(body, scope, role, depth - 1);
            body.end(
                block,
                Terminator::BranchZero {
                    condition,
                    zero: block_id(zero),
                    nonzero: block_id(nonzero),
                },
            );
            return block;
        }
        if self.random.one_in(12) {
            self.panics += 1;
            let message = body.bind(
                block,
                ValueType::String,
                Operation::String(format!("panic {}", self.panics)),
            );
            body.end(block, Terminator::Panic { message });
            return block;
        }
        let value = match role {
            Role::Helper => self.random.pick(&scope.numbers),
            Role::Constant => self.state(body, block, &mut scope),
            Role::Inner | Role::Outer => {
                let pair = self.state(body, block, &mut scope);
                let step = if self.random.one_in(6) { DONE } else { YIELD };
                body.ctor(block, step, &[pair])
            }
        };
        body.end(block, Terminator::Return { value });
        block
    }

    /// `(captured, index, state) => step`.
    fn loop_body(&mut self, id: u32, role: Role) -> Function {
        let mut body = Body::new(vec![ValueType::Nat, ValueType::Nat, ValueType::Constructor]);
        let scope = Scope {
            numbers: vec![ValueId::new(0), ValueId::new(1)],
            pairs: vec![ValueId::new(2)],
            texts: Vec::new(),
        };
        self.tree(&mut body, scope, role, 2);
        body.finish(id, ValueType::Constructor)
    }

    fn helper(&mut self) -> Function {
        let mut body = Body::new(vec![ValueType::Nat, ValueType::Constructor]);
        let scope = Scope {
            numbers: vec![ValueId::new(0)],
            pairs: vec![ValueId::new(1)],
            texts: Vec::new(),
        };
        self.tree(&mut body, scope, Role::Helper, 3);
        body.finish(HELPER, ValueType::Nat)
    }

    fn constant(&mut self) -> Function {
        let mut body = Body::new(Vec::new());
        let block = body.open();
        let start = body.nat(block, 3);
        let mut scope = Scope {
            numbers: vec![start],
            pairs: Vec::new(),
            texts: Vec::new(),
        };
        self.work(&mut body, block, &mut scope, Role::Constant);
        self.call(&mut body, block, &mut scope, Role::Constant);
        let value = self.state(&mut body, block, &mut scope);
        body.end(block, Terminator::Return { value });
        body.finish(CONSTANT, ValueType::Constructor)
    }
}

/// `driver body fuel index state`: apply the body until it is done or the fuel is spent.
fn driver() -> Function {
    let mut body = Body::new(vec![
        ValueType::Closure(BODY),
        ValueType::Nat,
        ValueType::Nat,
        ValueType::Constructor,
    ]);
    let [step_body, fuel, index, state] = [0, 1, 2, 3].map(ValueId::new);
    let entry = body.open();
    body.end(
        entry,
        Terminator::BranchZero {
            condition: fuel,
            zero: BlockId::new(1),
            nonzero: BlockId::new(2),
        },
    );
    let spent = body.open();
    body.end(spent, Terminator::Return { value: state });
    let again = body.open();
    let step = body.bind(
        again,
        ValueType::Constructor,
        Operation::Apply {
            closure: step_body,
            args: vec![index, state],
            argument_ownership: vec![A::Borrowed; 2],
            result_ownership: R::Owned,
        },
    );
    let yields = body.bind(
        again,
        ValueType::Bool,
        Operation::CtorTest {
            constructor: YIELD,
            value: step,
        },
    );
    body.end(
        again,
        Terminator::BranchZero {
            condition: yields,
            zero: BlockId::new(3),
            nonzero: BlockId::new(4),
        },
    );
    let done = body.open();
    let value = body.project(done, ValueType::Constructor, DONE_STATE, step);
    body.end(done, Terminator::Return { value });
    let next = body.open();
    let state = body.project(next, ValueType::Constructor, YIELD_STATE, step);
    let rest = body.intrinsic(next, PRED, &[fuel]);
    let one = body.nat(next, 1);
    let index = body.intrinsic(next, ADD, &[index, one]);
    let value = body.call(
        next,
        ValueType::Constructor,
        DRIVER,
        &[step_body, rest, index, state],
    );
    body.end(next, Terminator::Return { value });
    body.finish(DRIVER, ValueType::Constructor)
}

/// `start body count state`: the wrapper every loop goes through.
fn start() -> Function {
    let mut body = Body::new(vec![
        ValueType::Closure(BODY),
        ValueType::Nat,
        ValueType::Constructor,
    ]);
    let block = body.open();
    let zero = body.nat(block, 0);
    let [step_body, count, state] = [0, 1, 2].map(ValueId::new);
    let value = body.call(
        block,
        ValueType::Constructor,
        DRIVER,
        &[step_body, count, zero, state],
    );
    body.end(block, Terminator::Return { value });
    body.finish(START, ValueType::Constructor)
}

/// Run the outer loop from `(1, 2, "start")` and combine the parts of the final state.
fn entry(count: u64, captured: u64) -> Function {
    let mut body = Body::new(Vec::new());
    let block = body.open();
    let captured = body.nat(block, captured);
    let closure = body.closure(block, OUTER_BODY, &[captured]);
    let count = body.nat(block, count);
    let initial = [
        body.nat(block, 1),
        body.nat(block, 2),
        body.text(block, "start"),
    ];
    let initial = body.ctor(block, PAIR, &initial);
    let last = body.call(
        block,
        ValueType::Constructor,
        START,
        &[closure, count, initial],
    );
    let first = body.project(block, ValueType::Nat, FIRST, last);
    let second = body.project(block, ValueType::Nat, SECOND, last);
    let thousand = body.nat(block, 1_000_003);
    let scaled = body.intrinsic(block, MUL, &[first, thousand]);
    let sum = body.intrinsic(block, ADD, &[scaled, second]);
    let text = body.project(block, ValueType::String, TEXT, last);
    let length = body.intrinsic(block, LENGTH, &[text]);
    let value = body.intrinsic(block, ADD, &[sum, length]);
    body.end(block, Terminator::Return { value });
    body.finish(ENTRY, ValueType::Nat)
}

fn program(functions: Vec<Function>) -> ValidatedProgram {
    let constructor = |id, tag, fields| ConstructorDecl {
        id,
        tag,
        fields,
        static_scalar_bytes: Vec::new(),
    };
    let projection = |id, constructor, field| ProjectionDecl {
        id,
        constructor,
        field,
    };
    let intrinsic = |id, row: &str, arguments: Vec<(ValueType, A)>, result| IntrinsicDecl {
        id,
        row: row.to_string(),
        arguments: arguments.iter().map(|(ty, _)| *ty).collect(),
        argument_ownership: arguments.iter().map(|(_, ownership)| *ownership).collect(),
        result,
        result_ownership: ResultOwnership::Owned,
        effect: EffectClass::Pure,
    };
    let number = (ValueType::Nat, A::Borrowed);
    let text = (ValueType::String, A::Borrowed);
    let program = Program::new_with_closures(
        FunctionId::new(ENTRY),
        vec![
            constructor(
                PAIR,
                0,
                vec![ValueType::Nat, ValueType::Nat, ValueType::String],
            ),
            constructor(DONE, 0, vec![ValueType::Constructor]),
            constructor(YIELD, 1, vec![ValueType::Constructor]),
        ],
        vec![
            projection(FIRST, PAIR, 0),
            projection(SECOND, PAIR, 1),
            projection(DONE_STATE, DONE, 0),
            projection(YIELD_STATE, YIELD, 0),
            projection(TEXT, PAIR, 2),
        ],
        vec![ClosureTypeDecl {
            id: BODY,
            parameters: vec![ValueType::Nat, ValueType::Constructor],
            parameter_ownership: vec![A::Borrowed; 2],
            result: ValueType::Constructor,
            result_ownership: R::Owned,
        }],
        vec![
            intrinsic(ADD, "extern:Nat.add", vec![number; 2], ValueType::Nat),
            intrinsic(MUL, "extern:Nat.mul", vec![number; 2], ValueType::Nat),
            intrinsic(PRED, "extern:Nat.pred", vec![number], ValueType::Nat),
            intrinsic(
                APPEND,
                "extern:String.append",
                vec![(ValueType::String, A::Owned), text],
                ValueType::String,
            ),
            intrinsic(LENGTH, "extern:String.length", vec![text], ValueType::Nat),
        ],
        functions,
    );
    fir::validate(program, ValidationLimits::default()).unwrap()
}

fn generated(seed: u64) -> ValidatedProgram {
    let mut generator = Generator {
        random: Random(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1),
        panics: 0,
    };
    // The first outputs for neighbouring seeds are alike; draw past them.
    for _ in 0..8 {
        generator.random.below(2);
    }
    let count = u64::try_from(generator.random.below(8)).unwrap();
    let captured = u64::try_from(generator.random.below(50)).unwrap();
    let helper = generator.helper();
    let outer = generator.loop_body(OUTER_BODY, Role::Outer);
    let inner = generator.loop_body(INNER_BODY, Role::Inner);
    let constant = generator.constant();
    program(vec![
        entry(count, captured),
        driver(),
        start(),
        helper,
        outer,
        inner,
        constant,
    ])
}

/// `for i in [0:n] do a := a + i; b := b + 1`, as the library spells it.
fn plain_loop(count: u64) -> ValidatedProgram {
    program(plain_loop_functions(count))
}

fn plain_loop_functions(count: u64) -> Vec<Function> {
    let step = |id| {
        let mut body = Body::new(vec![ValueType::Nat, ValueType::Nat, ValueType::Constructor]);
        let [_, index, state] = [0, 1, 2].map(ValueId::new);
        let block = body.open();
        let first = body.project(block, ValueType::Nat, FIRST, state);
        let second = body.project(block, ValueType::Nat, SECOND, state);
        let one = body.nat(block, 1);
        let first = body.intrinsic(block, ADD, &[first, index]);
        let second = body.intrinsic(block, ADD, &[second, one]);
        let text = body.project(block, ValueType::String, TEXT, state);
        let state = body.ctor(block, PAIR, &[first, second, text]);
        let value = body.ctor(block, YIELD, &[state]);
        body.end(block, Terminator::Return { value });
        body.finish(id, ValueType::Constructor)
    };
    let mut helper = Body::new(vec![ValueType::Nat, ValueType::Constructor]);
    let block = helper.open();
    helper.end(
        block,
        Terminator::Return {
            value: ValueId::new(0),
        },
    );
    vec![
        entry(count, 0),
        driver(),
        start(),
        helper.finish(HELPER, ValueType::Nat),
        step(OUTER_BODY),
        step(INNER_BODY),
    ]
}

#[derive(Debug, PartialEq, Eq)]
enum Answer {
    Number(String),
    Panic(String),
}

/// The numbers after each `v` in `text`.
fn values(text: &str) -> Vec<u32> {
    text.split(|c: char| !c.is_ascii_alphanumeric())
        .filter_map(|word| word.strip_prefix('v')?.parse().ok())
        .collect()
}

/// The bracketed list that follows `label` in `line`.
fn list<'a>(line: &'a str, label: &str) -> Option<&'a str> {
    let rest = &line[line.find(label)? + label.len()..];
    rest.strip_prefix('[')?.split(']').next()
}

/// An operand that its operation consumes although something else can still read it. The value
/// may be moved or updated in place, so it has to be a copy that nothing but this one operand
/// reads; that is what lets the rewrites treat every other value as immutable.
fn shared_consumed_operand(text: &str) -> Option<String> {
    let ownership: std::collections::BTreeMap<&str, &str> = text
        .lines()
        .filter(|line| line.starts_with("function f") || line.starts_with("intrinsic i"))
        .filter_map(|line| Some((line.split(' ').nth(1)?, list(line, "ownership=")?)))
        .collect();
    for function in text.split("\nfunction ").skip(1) {
        let mut definitions = std::collections::BTreeMap::new();
        let mut reads = std::collections::BTreeMap::<u32, usize>::new();
        for line in function.lines().skip(1) {
            let operation = match line.split_once(" = ") {
                Some((defined, operation)) => {
                    definitions.insert(values(defined)[0], operation);
                    operation
                }
                None => line,
            };
            for value in values(operation) {
                *reads.entry(value).or_default() += 1;
            }
        }
        for operation in definitions.values() {
            let (operands, modes) = match operation.split(' ').next() {
                Some("intrinsic" | "call") => (
                    list(operation, operation.split_inclusive(' ').nth(1)?),
                    ownership.get(operation.split(' ').nth(1)?).copied(),
                ),
                Some("closure") => (list(operation, "captures="), list(operation, "ownership=")),
                Some("apply") => (list(operation, "args="), list(operation, "ownership=")),
                _ => continue,
            };
            let (Some(operands), Some(modes)) = (operands, modes) else {
                return Some(format!("unreadable operation: {operation}"));
            };
            for (operand, mode) in values(operands).into_iter().zip(modes.split(',')) {
                let private = reads.get(&operand) == Some(&1)
                    && definitions
                        .get(&operand)
                        .is_some_and(|definition| definition.starts_with("alias "));
                if matches!(mode, "owned" | "unique") && !private {
                    return Some(format!(
                        "v{operand} in `{operation}` of function {function}"
                    ));
                }
            }
        }
    }
    None
}

/// What the engine executes: lowering, ownership, then the canonical codec.
fn run(program: &ValidatedProgram) -> (Answer, u64) {
    run_with(program, None)
}

fn execute(
    program: &ValidatedProgram,
    cancellation: Option<&dyn interpreter::CancellationProbe>,
) -> Outcome<VmExit> {
    let lowered = fir::lower_to_flbc(program).unwrap();
    let owned = flbc::insert_ownership(&lowered, flbc::OwnershipLimits::default())
        .unwrap()
        .into_program();
    let bytes = flbc::encode_canonical(&owned, CodecLimits::default()).unwrap();
    let decoded = flbc::decode_canonical(&bytes, CodecLimits::default()).unwrap();
    interpreter::execute(&decoded, ExecutionLimits::default(), cancellation)
}

fn run_with(
    program: &ValidatedProgram,
    cancellation: Option<&dyn interpreter::CancellationProbe>,
) -> (Answer, u64) {
    match execute(program, cancellation) {
        Outcome::Complete(VmExit::Returned(done)) => (
            Answer::Number(interpreter::nat_decimal(&done.value).expect("a number")),
            done.usage.steps,
        ),
        Outcome::Complete(VmExit::Panicked { message, usage }) => {
            (Answer::Panic(message), usage.steps)
        }
        other => panic!("execution stopped: {other:?}\n{}", program.canonical_text()),
    }
}

fn optimized(program: &ValidatedProgram) -> ValidatedProgram {
    fir::optimize(program, ValidationLimits::default()).unwrap()
}

#[test]
fn generated_loops_answer_alike_as_written_and_as_rewritten() {
    let (mut numbers, mut panics, mut distinct) = (0, 0, std::collections::BTreeSet::new());
    let (mut written_steps, mut rewritten_steps) = (0, 0);
    for seed in 1..=3_000 {
        let written = generated(seed);
        let rewritten = optimized(&written);
        assert_eq!(
            shared_consumed_operand(&rewritten.canonical_text()),
            None,
            "seed {seed}"
        );
        let (expected, steps) = run(&written);
        let (found, fewer) = run(&rewritten);
        assert_eq!(
            found,
            expected,
            "seed {seed}\n--- as written\n{}\n--- as rewritten\n{}",
            written.canonical_text(),
            rewritten.canonical_text()
        );
        written_steps += steps;
        rewritten_steps += fewer;
        match &expected {
            Answer::Number(_) => numbers += 1,
            Answer::Panic(_) => panics += 1,
        }
        distinct.insert(format!("{expected:?}"));
    }
    // The corpus exercises what it is for: both kinds of answer, and many different ones.
    assert!(numbers > 1_000, "{numbers} programs return");
    assert!(panics > 200, "{panics} programs panic");
    assert!(distinct.len() > 500, "{} different answers", distinct.len());
    assert!(
        rewritten_steps < written_steps,
        "{rewritten_steps} steps against {written_steps}"
    );
}

/// `check` sees an operand that is consumed while something else reads it.
#[test]
fn a_shared_consumed_operand_is_noticed() {
    let written = generated(1).canonical_text();
    assert_eq!(shared_consumed_operand(&written), None);
    // Appending to a literal itself, or to a copy that is read again, is not allowed.
    for body in [
        "  v0:string = string 61\n  v1:string = intrinsic i3 [v0,v0]\n  return v1\n",
        "  v0:string = string 61\n  v1:string = alias v0\n  v2:string = intrinsic i3 [v1,v1]\n  return v2\n",
    ] {
        let text = format!(
            "intrinsic i3 row=00 args=[string,string] ownership=[owned,borrowed] result=string\n\
             function f0 params=[] ownership=[] result=string\n block b0\n{body}"
        );
        assert!(shared_consumed_operand(&text).is_some(), "{text}");
    }
}

/// A function without parameters is evaluated by its first call only, and an update of the value
/// one call returned reaches no later call.
#[test]
fn a_constant_runs_once_and_keeps_its_value() {
    // The constant runs a loop of its own and ends in a tail call; a second one reads it.
    const SECOND_CONSTANT: u32 = 7;
    let uses = |count: u64, work: u64| {
        let mut constant = Body::new(Vec::new());
        let block = constant.open();
        let captured = constant.nat(block, 0);
        let closure = constant.closure(block, INNER_BODY, &[captured]);
        let count_down = constant.nat(block, work);
        let fields = [
            constant.nat(block, 1),
            constant.nat(block, 2),
            constant.text(block, "constant"),
        ];
        let state = constant.ctor(block, PAIR, &fields);
        let value = constant.call(
            block,
            ValueType::Constructor,
            START,
            &[closure, count_down, state],
        );
        constant.end(block, Terminator::Return { value });

        let mut second = Body::new(Vec::new());
        let block = second.open();
        let value = second.call(block, ValueType::Constructor, CONSTANT, &[]);
        second.end(block, Terminator::Return { value });

        // Each step appends to the constant's text and adds the length of the result.
        let mut step = Body::new(vec![ValueType::Nat, ValueType::Nat, ValueType::Constructor]);
        let block = step.open();
        let state = ValueId::new(2);
        let constant_state = step.call(block, ValueType::Constructor, SECOND_CONSTANT, &[]);
        let text = step.project(block, ValueType::String, TEXT, constant_state);
        let more = step.text(block, "!");
        let longer = step.append(block, text, more);
        let length = step.intrinsic(block, LENGTH, &[longer]);
        let sum = step.project(block, ValueType::Nat, FIRST, state);
        let sum = step.intrinsic(block, ADD, &[sum, length]);
        let second_field = step.project(block, ValueType::Nat, SECOND, state);
        let text = step.project(block, ValueType::String, TEXT, state);
        let state = step.ctor(block, PAIR, &[sum, second_field, text]);
        let value = step.ctor(block, YIELD, &[state]);
        step.end(block, Terminator::Return { value });

        let mut functions = plain_loop_functions(count);
        functions[OUTER_BODY as usize] = step.finish(OUTER_BODY, ValueType::Constructor);
        functions.push(constant.finish(CONSTANT, ValueType::Constructor));
        functions.push(second.finish(SECOND_CONSTANT, ValueType::Constructor));
        program(functions)
    };
    let running = || false;
    for cancellation in [None, Some(&running as &dyn interpreter::CancellationProbe)] {
        for (count, work) in [(1, 400), (30, 400), (30, 0)] {
            let written = uses(count, work);
            let expected = (1 + count * 9) * 1_000_003 + 2 + 5;
            for program in [&written, &optimized(&written)] {
                let (answer, _) = run_with(program, cancellation);
                assert_eq!(answer, Answer::Number(expected.to_string()));
            }
        }
        // Thirty uses cost what one costs, plus the same loop around a constant without work.
        let steps = |count, work| run_with(&uses(count, work), cancellation).1;
        assert_eq!(
            steps(30, 400) - steps(30, 0),
            steps(1, 400) - steps(1, 0),
            "the constant's own work is done once"
        );
        assert!(steps(1, 400) - steps(1, 0) > 1_000);
    }
}

/// Functions that only pass an argument around lose it, and so become constants, whose calls are
/// ordinary ones. An endless loop among them must still run into the step limit: it never deepened
/// the stack as written.
#[test]
fn a_loop_that_lost_its_arguments_does_not_deepen_the_stack() {
    let running = || false;
    for cycle in 1..=3 {
        let mut functions = Vec::new();
        for id in 0..=cycle {
            let parameters = if id == ENTRY {
                Vec::new()
            } else {
                vec![ValueType::Nat]
            };
            let mut body = Body::new(parameters);
            let block = body.open();
            let argument = if id == ENTRY {
                body.nat(block, 5)
            } else {
                ValueId::new(0)
            };
            let next = if id == cycle { 1 } else { id + 1 };
            let value = body.call(block, ValueType::Nat, next, &[argument]);
            body.end(block, Terminator::Return { value });
            functions.push(body.finish(id, ValueType::Nat));
        }
        let written = program(functions);
        let rewritten = optimized(&written);
        assert!(
            rewritten.functions()[1].parameters.is_empty(),
            "{}",
            rewritten.canonical_text()
        );
        for program in [&written, &rewritten] {
            for cancellation in [None, Some(&running as &dyn interpreter::CancellationProbe)] {
                let outcome = execute(program, cancellation);
                assert!(
                    matches!(&outcome, Outcome::Inconclusive(stop)
                        if format!("{stop:?}").contains("ExecutionSteps")),
                    "{outcome:?}\n{}",
                    program.canonical_text()
                );
            }
        }
    }
}

/// The point of the rewrites: no closure, no tuple and no step wrapper survives in the loop.
#[test]
fn a_plain_loop_runs_without_closures_or_state_tuples() {
    for count in [0, 1, 2, 1_000] {
        let written = plain_loop(count);
        let rewritten = optimized(&written);
        let (expected, _) = run(&written);
        let (found, steps) = run(&rewritten);
        assert_eq!(found, expected, "n = {count}");
        let first = 1 + (0..count).sum::<u64>();
        assert_eq!(
            found,
            // The last term is the length of the text the loop carries along, "start".
            Answer::Number((first * 1_000_003 + 2 + count + 5).to_string()),
            "n = {count}"
        );
        let text = rewritten.canonical_text();
        assert!(!text.contains("closure f"), "{text}");
        assert!(!text.contains("apply"), "{text}");
        // Test the fuel, two sums, the index, the fuel's predecessor, two literals, the call,
        // and at most one release or move each.
        assert!(
            steps <= 16 * count + 40,
            "n = {count}: {steps} steps\n{text}"
        );
    }
}
