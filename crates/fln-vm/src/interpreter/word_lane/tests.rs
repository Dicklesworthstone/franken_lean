//! Running on words is invisible: same answer, same steps, same depth, same stop.

use super::super::fast_loop::FastProgram;
use super::{Allowance, Exit, Machine, Surroundings, boxed, unboxed};
use crate::interpreter::{
    CancellationProbe, CompletedExecution, ExecutionLimits, MAX_SMALL_NAT_USIZE, VmExit, execute,
    execute_function,
};
use fln_comp::fir::{
    self, Binding, Block, BlockId, EffectClass, Function, FunctionId, IntrinsicDecl, IntrinsicId,
    Operation, Program, Terminator, ValidationLimits, ValueId, ValueType,
};
use fln_comp::flbc::{
    self, ArgumentOwnership as A, CallableResultOwnership as R, Instruction as I, Pc, Register,
    ResultOwnership, ValidatedProgram,
};
use fln_core::outcome::Outcome;
use fln_rt::obj::Obj;

/// Being asked to poll for cancellation keeps a run in the canonical loop.
struct NeverCancelled;

impl CancellationProbe for NeverCancelled {
    fn is_cancelled(&self) -> bool {
        false
    }
}

/// Row, arity, and whether it answers a test. The program orders its rows by name.
const ROWS: [(&str, usize, bool); 15] = [
    ("extern:Nat.add", 2, false),
    ("extern:Nat.beq", 2, true),
    ("extern:Nat.ble", 2, true),
    ("extern:Nat.decEq", 2, true),
    ("extern:Nat.decLe", 2, true),
    ("extern:Nat.decLt", 2, true),
    ("extern:Nat.div", 2, false),
    ("extern:Nat.land", 2, false),
    ("extern:Nat.log2", 1, false),
    ("extern:Nat.lor", 2, false),
    ("extern:Nat.mod", 2, false),
    ("extern:Nat.mul", 2, false),
    ("extern:Nat.pred", 1, false),
    ("extern:Nat.sub", 2, false),
    ("extern:Nat.xor", 2, false),
];
const MUL: usize = 11;
const ADD: usize = 0;
const PRED: usize = 12;
const LESS: usize = 5;
const TESTS: std::ops::RangeInclusive<usize> = 1..=5;

struct Random {
    state: u64,
    /// Work near the largest small number, so that it is often outgrown midway.
    large: bool,
}

impl Random {
    fn below(&mut self, bound: usize) -> usize {
        self.state ^= self.state >> 12;
        self.state ^= self.state << 25;
        self.state ^= self.state >> 27;
        (self.state.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 33) as usize % bound
    }

    /// As often as not one of the last three, so that work feeds later work.
    fn pick(&mut self, values: &[ValueId]) -> ValueId {
        let first = if self.below(2) == 0 {
            values.len().saturating_sub(3)
        } else {
            0
        };
        values[first + self.below(values.len() - first)]
    }

    /// Mostly ordinary numbers, some at the edges of a word.
    fn number(&mut self) -> u64 {
        if self.large && self.below(2) == 0 {
            return u64::from(u32::MAX) - self.below(4) as u64;
        }
        const EDGES: [u64; 8] = [
            0,
            1,
            u32::MAX as u64,
            u32::MAX as u64 + 1,
            1 << 62,
            (1 << 63) - 1,
            (1 << 32) - 2,
            3_037_000_500,
        ];
        if self.below(5) == 0 {
            EDGES[self.below(EDGES.len())]
        } else {
            self.below(12) as u64
        }
    }
}

struct Body {
    arity: usize,
    next: u32,
    blocks: Vec<Block>,
}

impl Body {
    fn new(arity: usize) -> Self {
        Self {
            arity,
            next: arity as u32,
            blocks: Vec::new(),
        }
    }

    fn open(&mut self) -> usize {
        self.blocks.push(Block {
            id: BlockId::new(self.blocks.len() as u32),
            bindings: Vec::new(),
            terminator: Terminator::Return {
                value: ValueId::new(0),
            },
        });
        self.blocks.len() - 1
    }

    fn bind(&mut self, block: usize, ty: ValueType, operation: Operation) -> ValueId {
        let id = ValueId::new(self.next);
        self.next += 1;
        self.blocks[block]
            .bindings
            .push(Binding { id, ty, operation });
        id
    }

    fn nat(&mut self, block: usize, value: u64) -> ValueId {
        self.bind(block, ValueType::Nat, Operation::Nat(value))
    }

    fn row(&mut self, block: usize, row: usize, args: &[ValueId]) -> ValueId {
        let ty = if ROWS[row].2 {
            ValueType::Bool
        } else {
            ValueType::Nat
        };
        let operation = Operation::Intrinsic {
            intrinsic: IntrinsicId::new(row as u32),
            args: args.to_vec(),
        };
        self.bind(block, ty, operation)
    }

    fn call(&mut self, block: usize, function: usize, args: Vec<ValueId>) -> ValueId {
        let operation = Operation::Call {
            function: FunctionId::new(function as u32),
            args,
        };
        self.bind(block, ValueType::Nat, operation)
    }

    fn finish(mut self, id: usize) -> Function {
        // Values are numbered in the order of the blocks, not in that of their making.
        let mut number: Vec<ValueId> = (0..self.next).map(ValueId::new).collect();
        let bindings = self.blocks.iter_mut().flat_map(|block| &mut block.bindings);
        for (binding, id) in bindings.zip(self.arity as u32..) {
            number[binding.id.get() as usize] = ValueId::new(id);
            binding.id = ValueId::new(id);
        }
        let renumber = |value: &mut ValueId| *value = number[value.get() as usize];
        for block in &mut self.blocks {
            for binding in &mut block.bindings {
                if let Operation::Intrinsic { args, .. } | Operation::Call { args, .. } =
                    &mut binding.operation
                {
                    args.iter_mut().for_each(renumber);
                }
            }
            match &mut block.terminator {
                Terminator::Return { value } => renumber(value),
                Terminator::BranchZero { condition, .. } => renumber(condition),
                _ => {}
            }
        }
        Function {
            id: FunctionId::new(id as u32),
            parameters: vec![ValueType::Nat; self.arity],
            parameter_ownership: vec![A::Borrowed; self.arity],
            result: ValueType::Nat,
            result_ownership: R::OwnedOrScalar,
            blocks: self.blocks,
        }
    }
}

fn compiled(functions: Vec<Function>) -> ValidatedProgram {
    let intrinsics = ROWS
        .iter()
        .enumerate()
        .map(|(index, (row, arity, test))| IntrinsicDecl {
            id: IntrinsicId::new(index as u32),
            row: (*row).to_owned(),
            arguments: vec![ValueType::Nat; *arity],
            argument_ownership: vec![A::Borrowed; *arity],
            result: if *test {
                ValueType::Bool
            } else {
                ValueType::Nat
            },
            result_ownership: if *test {
                ResultOwnership::Scalar
            } else {
                ResultOwnership::Owned
            },
            effect: EffectClass::Pure,
        })
        .collect();
    let program = Program {
        schema_version: fir::FIR_SCHEMA_VERSION,
        entry: FunctionId::new(0),
        constructors: Vec::new(),
        projections: Vec::new(),
        closure_types: Vec::new(),
        intrinsics,
        functions,
    };
    let program = fir::validate(program, ValidationLimits::default()).unwrap();
    let lowered = fir::lower_to_flbc(&program).unwrap();
    flbc::insert_ownership(&lowered, flbc::OwnershipLimits::default())
        .unwrap()
        .into_program()
}

/// Each function's first argument is fuel, so every program ends.
fn generated(seed: u64) -> ValidatedProgram {
    let mut random = Random {
        state: seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1,
        large: seed.is_multiple_of(3),
    };
    let arities: Vec<usize> = std::iter::once(0)
        .chain((0..1 + random.below(3)).map(|_| 1 + random.below(4)))
        .collect();
    let mut entry = Body::new(0);
    let block = entry.open();
    let mut args = vec![entry.nat(block, 1 + seed % 7)];
    for _ in 1..arities[1] {
        let value = random.number();
        args.push(entry.nat(block, value));
    }
    let value = entry.call(block, 1, args);
    entry.blocks[block].terminator = Terminator::Return { value };
    let mut functions = vec![entry.finish(0)];
    for id in 1..arities.len() {
        let mut body = Body::new(arities[id]);
        let first = body.open();
        let spent = body.open();
        let parameters: Vec<ValueId> = (0..arities[id] as u32).map(ValueId::new).collect();
        let result = random.pick(&parameters);
        body.blocks[spent].terminator = Terminator::Return { value: result };
        let work = body.open();
        body.blocks[first].terminator = Terminator::BranchZero {
            condition: parameters[0],
            zero: BlockId::new(spent as u32),
            nonzero: BlockId::new(work as u32),
        };
        let fuel = body.row(work, PRED, &parameters[..1]);
        fill(&mut random, &mut body, work, parameters, fuel, &arities, 2);
        functions.push(body.finish(id));
    }
    compiled(functions)
}

fn fill(
    random: &mut Random,
    body: &mut Body,
    block: usize,
    mut numbers: Vec<ValueId>,
    fuel: ValueId,
    arities: &[usize],
    height: usize,
) {
    let arguments = |random: &mut Random, numbers: &[ValueId], target: usize| {
        std::iter::once(fuel)
            .chain((1..arities[target]).map(|_| random.pick(numbers)))
            .collect::<Vec<_>>()
    };
    for _ in 0..1 + random.below(5) {
        let value = match random.below(9) {
            0 | 1 => {
                let value = random.number();
                body.nat(block, value)
            }
            2 if height == 2 => {
                let target = 1 + random.below(arities.len() - 1);
                let args = arguments(random, &numbers, target);
                body.call(block, target, args)
            }
            _ => {
                let numeric: Vec<usize> =
                    (0..ROWS.len()).filter(|row| !TESTS.contains(row)).collect();
                let row = if random.large && random.below(2) == 0 {
                    MUL
                } else {
                    numeric[random.below(numeric.len())]
                };
                let args: Vec<_> = (0..ROWS[row].1).map(|_| random.pick(&numbers)).collect();
                body.row(block, row, &args)
            }
        };
        numbers.push(value);
    }
    if height > 0 && random.below(4) != 0 {
        let row = TESTS.start() + random.below(TESTS.count());
        let args = [random.pick(&numbers), random.pick(&numbers)];
        let condition = body.row(block, row, &args);
        // The operands may be read again, or not, after the test; so may work done before it.
        if random.below(3) == 0 {
            let args = [random.pick(&numbers), random.pick(&numbers)];
            numbers.push(body.row(block, ADD, &args));
        }
        let children = [body.open(), body.open()];
        body.blocks[block].terminator = Terminator::BranchZero {
            condition,
            zero: BlockId::new(children[0] as u32),
            nonzero: BlockId::new(children[1] as u32),
        };
        for child in children {
            fill(
                random,
                body,
                child,
                numbers.clone(),
                fuel,
                arities,
                height - 1,
            );
        }
        return;
    }
    let value = if random.below(3) == 0 {
        random.pick(&numbers)
    } else {
        let target = 1 + random.below(arities.len() - 1);
        let args = arguments(random, &numbers, target);
        body.call(block, target, args)
    };
    body.blocks[block].terminator = Terminator::Return { value };
}

/// A run as text: its answer and usage, or exactly how it stopped.
fn shown(outcome: Outcome<VmExit>) -> (String, Option<(u64, u64)>) {
    match outcome {
        Outcome::Complete(VmExit::Returned(CompletedExecution { value, usage })) => (
            match value.try_mpz_view() {
                Some((_, _, limbs)) => format!("large {limbs:?}"),
                None => value.unbox().to_string(),
            },
            Some((usage.steps, usage.peak_stack_depth)),
        ),
        other => (format!("{other:?}"), None),
    }
}

fn agree(program: &ValidatedProgram, limits: ExecutionLimits, name: &str) -> Option<(u64, u64)> {
    let words = shown(execute(program, limits, None));
    let canonical = shown(execute(program, limits, Some(&NeverCancelled)));
    assert_eq!(words, canonical, "{name} under {limits:?}");
    canonical.1
}

#[test]
fn generated_programs_end_alike_under_every_allowance() {
    let mut on_words = 0;
    let mut outgrown = 0;
    for seed in 1..=1500u64 {
        let program = generated(seed);
        let name = format!("program {seed}");
        let limits = ExecutionLimits {
            max_steps: 20_000,
            ..ExecutionLimits::default()
        };
        let fast = FastProgram::compile(&program, limits.max_nat_magnitude_bytes);
        on_words += usize::from(fast.words().runs(1));
        let Some((steps, depth)) = agree(&program, limits, &name) else {
            continue;
        };
        let answer = shown(execute(&program, limits, None)).0;
        outgrown += usize::from(answer.starts_with("large"));
        // Every allowance of a short run, and a spread of those of a long one.
        let stride = 1 + steps / 60;
        for max_steps in (0..=steps).step_by(stride as usize).chain([steps - 1]) {
            agree(
                &program,
                ExecutionLimits {
                    max_steps,
                    ..limits
                },
                &name,
            );
        }
        for max_stack_depth in 0..depth.min(12) {
            let limits = ExecutionLimits {
                max_stack_depth,
                ..limits
            };
            agree(&program, limits, &name);
        }
    }
    assert_eq!(on_words, 1500, "every program runs on words");
    assert!(outgrown > 20, "{outgrown} answers outgrew a word");
}

#[test]
fn a_test_read_again_after_its_branch_keeps_its_answer() {
    for n in [0, 4, 5, 6, 90] {
        let mut entry = Body::new(0);
        let block = entry.open();
        let argument = entry.nat(block, n);
        let operation = Operation::Call {
            function: FunctionId::new(1),
            args: vec![argument],
        };
        let value = entry.bind(block, ValueType::Bool, operation);
        entry.blocks[block].terminator = Terminator::Return { value };
        let mut body = Body::new(1);
        let (first, no, yes) = (body.open(), body.open(), body.open());
        let five = body.nat(first, 5);
        let condition = body.row(first, LESS, &[ValueId::new(0), five]);
        body.blocks[first].terminator = Terminator::BranchZero {
            condition,
            zero: BlockId::new(no as u32),
            nonzero: BlockId::new(yes as u32),
        };
        for block in [no, yes] {
            body.blocks[block].terminator = Terminator::Return { value: condition };
        }
        let functions = [entry.finish(0), body.finish(1)].map(|mut function| {
            function.result = ValueType::Bool;
            function.result_ownership = R::Scalar;
            function
        });
        let program = compiled(functions.into());
        let limits = ExecutionLimits::default();
        let fast = FastProgram::compile(&program, limits.max_nat_magnitude_bytes);
        assert!(fast.words().runs(1));
        assert_eq!(
            shown(execute(&program, limits, None)).0,
            u8::from(n < 5).to_string()
        );
        agree(&program, limits, "a test returned by both branches");
    }
}

fn fibonacci() -> ValidatedProgram {
    let mut entry = Body::new(0);
    let block = entry.open();
    let n = entry.nat(block, 15);
    let value = entry.call(block, 1, vec![n]);
    entry.blocks[block].terminator = Terminator::Return { value };
    let mut body = Body::new(1);
    let n = ValueId::new(0);
    let [first, small, large] = [body.open(), body.open(), body.open()];
    let two = body.nat(first, 2);
    let condition = body.row(first, LESS, &[n, two]);
    body.blocks[first].terminator = Terminator::BranchZero {
        condition,
        zero: BlockId::new(large as u32),
        nonzero: BlockId::new(small as u32),
    };
    body.blocks[small].terminator = Terminator::Return { value: n };
    let n_1 = body.row(large, PRED, &[n]);
    let n_2 = body.row(large, PRED, &[n_1]);
    let left = body.call(large, 1, vec![n_1]);
    let right = body.call(large, 1, vec![n_2]);
    let value = body.row(large, ADD, &[left, right]);
    body.blocks[large].terminator = Terminator::Return { value };
    compiled(vec![entry.finish(0), body.finish(1)])
}

#[test]
fn a_whole_run_stays_on_words_and_an_outgrown_number_hands_back_every_frame() {
    let program = fibonacci();
    let limits = ExecutionLimits::default();
    let fast = FastProgram::compile(&program, limits.max_nat_magnitude_bytes);
    // What the two calls pass and where their results go. The parameter itself is
    // dropped before them, so a frame need not keep it.
    let calls: Vec<_> = program.functions()[1]
        .code
        .iter()
        .filter_map(|op| match op {
            flbc::Instruction::Call { dst, args, .. } => Some((dst.get(), args[0].get())),
            _ => None,
        })
        .collect();
    let [(left, _), (right, n_2)] = calls[..] else {
        panic!("two calls");
    };
    let run = |argument: usize, max_steps: u64| {
        let mut machine = Machine::default();
        let mut arguments = [Some(Obj::mk_nat(argument))];
        assert!(fast.words().begin(&mut machine, 1, &mut arguments));
        let surroundings = Surroundings {
            natives: &[],
            literals: &[],
            constants: &[],
            max_nat_magnitude_bytes: limits.max_nat_magnitude_bytes,
        };
        let mut allowance = Allowance {
            steps: 0,
            max_steps,
            depth: 1,
            max_depth: 1_000,
            peak: 1,
            delivers: true,
        };
        let mut frames = Vec::new();
        let words = fast.words();
        let exit = words.run(
            &mut machine,
            1,
            surroundings,
            &mut allowance,
            |mut frame| {
                let mut number = |register: u16| frame.take(usize::from(register)).unbox();
                let numbers = [number(n_2), number(left), number(right)];
                frames.push((frame.function, frame.awaits, numbers));
            },
        );
        (exit, allowance, frames)
    };
    let (exit, allowance, frames) = run(15, u64::MAX);
    assert!(matches!(exit, Exit::Returned(value) if value.unbox() == 610));
    assert!(frames.is_empty());
    let canonical = shown(execute_function(
        &program,
        flbc::FunctionId::new(1),
        vec![Obj::mk_nat(15)],
        limits,
        Some(&NeverCancelled),
    ));
    assert_eq!(canonical.1, Some((allowance.steps, allowance.peak)));

    // One step short of the whole run, only the outermost frame is left.
    let (exit, short, frames) = run(15, allowance.steps - 1);
    assert!(matches!(exit, Exit::Early));
    assert!(short.steps < allowance.steps);
    let [(1, None, [_, 377, 233])] = frames[..] else {
        panic!("both results wait to be added: {frames:?}");
    };
    // Stopped on the way down, every open call is handed back, oldest first.
    let (exit, _, frames) = run(15, 40);
    assert!(matches!(exit, Exit::Early));
    let open: Vec<_> = frames.iter().map(|frame| (frame.1, frame.2[0])).collect();
    assert_eq!(
        open[..3],
        [(Some(left), 13), (Some(left), 12), (Some(left), 11)]
    );
    assert_eq!(open.iter().filter(|frame| frame.0.is_none()).count(), 1);
}

/// Run a function of so many parameters on its own, from the first of its instructions.
/// Returns how the run ended, what the registers held if it left, and the reuses.
fn alone(code: Vec<I>, registers: u16, arguments: Vec<Obj>) -> (Exit, Vec<Obj>, u64) {
    promising(R::Erased, code, registers, arguments).expect("the arguments are of the wanted kinds")
}

/// [`alone`] for a function that promises such a result; nothing if the run cannot begin.
fn promising(
    result_ownership: R,
    code: Vec<I>,
    registers: u16,
    arguments: Vec<Obj>,
) -> Option<(Exit, Vec<Obj>, u64)> {
    let arity = arguments.len() as u16;
    let function = |id, arity, result_ownership, register_count, code| flbc::Function {
        id: flbc::FunctionId::new(id),
        arity,
        parameter_ownership: vec![A::Owned; usize::from(arity)],
        result_ownership,
        register_count,
        code,
    };
    let dst = Register::new(0);
    let entry = vec![I::Nat { dst, value: 0 }, I::Return { src: dst }];
    let functions = vec![
        function(0, 0, R::Erased, 1, entry),
        function(1, arity, result_ownership, registers, code),
    ];
    let program = flbc::validate(flbc::Program::new(flbc::FunctionId::new(0), functions)).unwrap();
    let limits = ExecutionLimits::default();
    let fast = FastProgram::compile(&program, limits.max_nat_magnitude_bytes);
    let mut machine = Machine::default();
    let mut arguments: Vec<_> = arguments.into_iter().map(Some).collect();
    if !fast.words().begin(&mut machine, 1, &mut arguments) {
        assert!(arguments.iter().all(Option::is_some), "nothing has moved");
        return None;
    }
    let surroundings = Surroundings {
        natives: &[],
        literals: &[],
        constants: &[],
        max_nat_magnitude_bytes: limits.max_nat_magnitude_bytes,
    };
    let mut allowance = Allowance {
        steps: 0,
        max_steps: limits.max_steps,
        depth: 1,
        max_depth: 100,
        peak: 1,
        delivers: true,
    };
    let mut held = Vec::new();
    let exit = fast.words().run(
        &mut machine,
        1,
        surroundings,
        &mut allowance,
        |mut frame| {
            held = (0..usize::from(registers))
                .map(|register| frame.take(register))
                .collect();
        },
    );
    assert!(machine.is_clear());
    Some((exit, held, machine.reuses))
}

fn row(dst: u16, name: &str, args: &[u16], argument_ownership: &[A]) -> I {
    native(
        dst,
        name,
        args,
        argument_ownership,
        ResultOwnership::RawObject,
    )
}

fn native(
    dst: u16,
    name: &str,
    args: &[u16],
    argument_ownership: &[A],
    result_ownership: ResultOwnership,
) -> I {
    I::Intrinsic {
        dst: Register::new(dst),
        row: name.to_owned(),
        args: args.iter().copied().map(Register::new).collect(),
        argument_ownership: argument_ownership.to_vec(),
        result_ownership,
    }
}

/// An operation on fixed-width integers.
fn integers(dst: u16, name: &str, args: &[u16]) -> I {
    let ownership = vec![A::Scalar; args.len()];
    native(dst, name, args, &ownership, ResultOwnership::Scalar)
}

/// The integer of that width which this number stands for.
fn of_number(dst: u16, family: &str, number: u16) -> I {
    let row = format!("extern:{family}.ofNat");
    native(
        dst,
        &row,
        &[number],
        &[A::Borrowed],
        ResultOwnership::Scalar,
    )
}

fn pair() -> Obj {
    Obj::mk_ctor(0, vec![Obj::mk_nat(3), Obj::mk_nat(4)], &[])
}

/// An instruction the lane leaves to the general loop has not happened at all.
#[test]
fn a_value_that_cannot_be_stored_is_handed_back() {
    let answer = |src| I::Return {
        src: Register::new(src),
    };
    let store = row(
        3,
        "extern:Array.set!",
        &[0, 1, 2],
        &[A::Owned, A::Borrowed, A::Owned],
    );
    let array = || Obj::mk_array(vec![pair()]);
    let arguments = |index| vec![array(), Obj::mk_nat(index), pair()];
    let (exit, _, _) = alone(vec![store.clone(), answer(3)], 4, arguments(0));
    assert!(matches!(exit, Exit::Returned(_)));
    let (exit, held, _) = alone(vec![store, answer(3)], 4, arguments(1));
    assert!(matches!(exit, Exit::Early));
    assert!(held[0].try_array_view().is_some_and(|(size, _)| size == 1));
    assert!(held[2].is_exclusive_ctor(0, 2), "the value is still there");

    let push = row(2, "extern:Array.push", &[0, 1], &[A::Owned, A::Owned]);
    let (exit, _, _) = alone(vec![push.clone(), answer(2)], 3, vec![array(), pair()]);
    assert!(matches!(exit, Exit::Returned(_)));
    let no_array = vec![Obj::mk_nat(5), pair()];
    let (exit, held, _) = alone(vec![push, answer(2)], 3, no_array);
    assert!(matches!(exit, Exit::Early));
    assert_eq!(held[0].unbox(), 5);
    assert!(held[1].is_exclusive_ctor(0, 2), "the value is still there");
}

/// Two cells wait at once, each in a place of its own.
#[test]
fn every_cell_taken_apart_is_built_over() {
    let r = Register::new;
    let part = |dst, src, field| I::CtorField {
        dst: r(dst),
        src: r(src),
        expected_tag: 0,
        expected_fields: 2,
        field,
    };
    let make = |dst, fields: [u16; 2]| I::Ctor {
        dst: r(dst),
        tag: 0,
        fields: fields.map(r).to_vec(),
        scalar_bytes: Vec::new(),
    };
    let code = vec![
        part(2, 0, 0),
        part(3, 1, 1),
        I::Drop { src: r(0) },
        I::Drop { src: r(1) },
        make(4, [2, 3]),
        make(5, [3, 2]),
        make(6, [4, 5]),
        I::Return { src: r(6) },
    ];
    let (exit, _, reuses) = alone(code.clone(), 7, vec![pair(), pair()]);
    let Exit::Returned(value) = exit else {
        panic!("nothing here leaves the lane");
    };
    let numbers =
        [0, 1].map(|side| [0, 1].map(|field| value.ctor_child(side).ctor_child(field).unbox()));
    assert_eq!(numbers, [[3, 4], [4, 3]]);
    assert_eq!(reuses, 2);
    // A cell that somebody else still holds is left alone.
    let shared = pair();
    let (_, _, reuses) = alone(code, 7, vec![shared.clone_ref(), pair()]);
    assert_eq!(reuses, 1);
    assert_eq!(shared.ctor_child(0).unbox(), 3);
}

/// Turns of a loop over one integer, first of 64 bits and then of 8, end to end.
#[test]
fn integers_stay_words_from_the_first_turn_to_the_last() {
    const FACTOR: u64 = 0xD134_2543_DE82_EF95;
    let r = Register::new;
    let next = |family: &str, factor: I| {
        vec![
            I::JumpIfZero {
                cond: r(0),
                zero: Pc::new(9),
                nonzero: Pc::new(1),
            },
            factor,
            of_number(3, family, 2),
            integers(4, &format!("extern:{family}.mul"), &[1, 3]),
            integers(5, &format!("extern:{family}.xor"), &[4, 1]),
            integers(6, &format!("extern:{family}.add"), &[5, 3]),
            I::Drop { src: r(1) },
            native(
                7,
                "extern:Nat.pred",
                &[0],
                &[A::Borrowed],
                ResultOwnership::Owned,
            ),
            I::TailCall {
                function: flbc::FunctionId::new(1),
                args: vec![r(7), r(6)],
                argument_ownership: vec![A::Owned; 2],
                result_ownership: R::Erased,
            },
            I::Return { src: r(1) },
        ]
    };
    let large = I::NatBig {
        dst: r(2),
        limbs_le: vec![FACTOR],
    };
    let turn = |state: u64, factor: u64| (state.wrapping_mul(factor) ^ state).wrapping_add(factor);
    let expected = (0..50).fold(7u64, |state, _| turn(state, FACTOR));
    let (exit, _, _) = alone(next("UInt64", large), 8, vec![Obj::mk_nat(50), boxed(7)]);
    let Exit::Returned(value) = exit else {
        panic!("a loop over integers of 64 bits leaves the lane");
    };
    assert_eq!(unboxed(&value), Some(expected as usize));

    let small = I::Nat {
        dst: r(2),
        value: 77,
    };
    let expected = (0..50).fold(7u64, |state, _| turn(state, 77) & 0xFF);
    let (exit, _, _) = alone(
        next("UInt8", small),
        8,
        vec![Obj::mk_nat(50), Obj::mk_nat(7)],
    );
    let Exit::Returned(value) = exit else {
        panic!("a loop over bytes leaves the lane");
    };
    assert_eq!(value.unbox() as u64, expected);
}

/// What is no integer of the width at hand is left as it was found.
#[test]
fn a_value_that_is_no_such_integer_is_handed_back() {
    let r = Register::new;
    let get = |dst| {
        native(
            dst,
            "extern:Array.getInternal",
            &[0, 1],
            &[A::Borrowed, A::Borrowed],
            ResultOwnership::Owned,
        )
    };
    let doubled = vec![
        get(2),
        integers(3, "extern:UInt64.add", &[2, 2]),
        I::Return { src: r(3) },
    ];
    let array = |item| vec![Obj::mk_array(vec![item]), Obj::mk_nat(0)];
    let (exit, _, _) = alone(doubled.clone(), 4, array(boxed(usize::MAX)));
    assert!(matches!(exit, Exit::Returned(value) if unboxed(&value) == Some(usize::MAX - 1)));
    for other in [Obj::mk_nat(5), pair()] {
        let shape = other.is_scalar();
        let (exit, held, _) = alone(doubled.clone(), 4, array(other));
        assert!(matches!(exit, Exit::Early));
        assert_eq!(held[2].is_scalar(), shape, "the element is still there");
    }

    let byte = vec![
        integers(1, "extern:UInt8.complement", &[0]),
        I::Return { src: r(1) },
    ];
    let (exit, _, _) = alone(byte.clone(), 2, vec![Obj::mk_nat(255)]);
    assert!(matches!(exit, Exit::Returned(value) if value.unbox() == 0));
    let (exit, held, _) = alone(byte, 2, vec![Obj::mk_nat(256)]);
    assert!(matches!(exit, Exit::Early));
    assert_eq!(held[0].unbox(), 256);

    // A number has less room than an integer of 64 bits.
    let number = vec![
        native(
            1,
            "extern:UInt64.toNat",
            &[0],
            &[A::Scalar],
            ResultOwnership::Owned,
        ),
        I::Return { src: r(1) },
    ];
    let most = MAX_SMALL_NAT_USIZE;
    let (exit, _, _) = alone(number.clone(), 2, vec![boxed(most)]);
    assert!(matches!(exit, Exit::Returned(value) if value.unbox() == most));
    let (exit, held, _) = alone(number, 2, vec![boxed(most + 1)]);
    assert!(matches!(exit, Exit::Early));
    assert_eq!(unboxed(&held[0]), Some(most + 1));
}

/// What is known of a register's value ends with that value and with the block that found it out,
/// and what is known of a literal is no more than what it is.
#[test]
fn nothing_is_known_of_a_value_for_longer_than_it_lasts() {
    let r = Register::new;
    let flip = |dst, src| integers(dst, "extern:UInt8.complement", &[src]);
    let left_at = |code: Vec<I>, registers, arguments, register: usize, value| {
        let (exit, held, _) = alone(code, registers, arguments);
        assert!(matches!(exit, Exit::Early));
        assert_eq!(held[register].unbox(), value);
    };

    // The register is written again, with a number that is no byte.
    let sum = native(
        0,
        "extern:Nat.add",
        &[0, 0],
        &[A::Borrowed, A::Borrowed],
        ResultOwnership::Owned,
    );
    let again = vec![flip(1, 0), sum, flip(2, 0), I::Return { src: r(2) }];
    left_at(again, 3, vec![Obj::mk_nat(200)], 0, 400);

    // Only one of the two ways to the last block has looked at the number.
    let joined = vec![
        I::JumpIfZero {
            cond: r(0),
            zero: Pc::new(3),
            nonzero: Pc::new(1),
        },
        flip(2, 1),
        I::Jump { target: Pc::new(3) },
        flip(3, 1),
        I::Return { src: r(3) },
    ];
    let run = |way, number| vec![Obj::mk_nat(way), Obj::mk_nat(number)];
    left_at(joined.clone(), 4, run(0, 300), 1, 300);
    for way in [0, 1] {
        let (exit, _, _) = alone(joined.clone(), 4, run(way, 5));
        assert!(matches!(exit, Exit::Returned(value) if value.unbox() == 250));
    }

    let literal = vec![
        I::Nat {
            dst: r(0),
            value: 300,
        },
        flip(1, 0),
        I::Return { src: r(1) },
    ];
    left_at(literal, 2, Vec::new(), 0, 300);
    // The same number as the second operand, where a literal has its own way in.
    let literal = vec![
        I::Nat {
            dst: r(1),
            value: 300,
        },
        integers(2, "extern:UInt8.add", &[0, 1]),
        I::Return { src: r(2) },
    ];
    left_at(literal, 3, vec![Obj::mk_nat(5)], 0, 5);

    // Each of two ways looks at the number for itself, whichever of them is translated first.
    let apart = vec![
        I::JumpIfZero {
            cond: r(0),
            zero: Pc::new(3),
            nonzero: Pc::new(1),
        },
        flip(2, 1),
        I::Return { src: r(2) },
        flip(3, 1),
        I::Return { src: r(3) },
    ];
    for way in [0, 1] {
        left_at(apart.clone(), 4, run(way, 300), 1, 300);
    }

    // A register that holds a byte first and a larger number later.
    let doubled = native(
        1,
        "extern:Nat.add",
        &[0, 0],
        &[A::Borrowed, A::Borrowed],
        ResultOwnership::Owned,
    );
    let later = vec![flip(1, 0), doubled, flip(2, 1), I::Return { src: r(2) }];
    left_at(later, 3, vec![Obj::mk_nat(200)], 1, 400);

    // A literal that no word can stand for, read as a number and copied to one.
    for limb in [u64::MAX, 1 << 63] {
        let large = I::NatBig {
            dst: r(1),
            limbs_le: vec![limb],
        };
        let less = |dst, from| {
            native(
                dst,
                "extern:Nat.sub",
                &[from, 0],
                &[A::Borrowed, A::Borrowed],
                ResultOwnership::Owned,
            )
        };
        let copy = I::Copy {
            dst: r(2),
            src: r(1),
        };
        let read = vec![large.clone(), less(2, 1), I::Return { src: r(2) }];
        left_at(read, 3, vec![Obj::mk_nat(1)], 0, 1);
        let copied = vec![large, copy, less(3, 2), I::Return { src: r(3) }];
        left_at(copied, 4, vec![Obj::mk_nat(1)], 0, 1);
    }

    // A register that is an integer of 64 bits on one way and a number on the other.
    let either = vec![
        I::JumpIfZero {
            cond: r(0),
            zero: Pc::new(3),
            nonzero: Pc::new(1),
        },
        integers(2, "extern:UInt64.complement", &[1]),
        I::Jump { target: Pc::new(4) },
        I::Nat {
            dst: r(2),
            value: 7,
        },
        I::Return { src: r(2) },
    ];
    let way = |way| alone(either.clone(), 3, vec![Obj::mk_nat(way), boxed(5)]).0;
    assert!(matches!(way(1), Exit::Returned(value) if unboxed(&value) == Some(!5)));
    assert!(matches!(way(0), Exit::Returned(value) if value.is_scalar() && value.unbox() == 7));

    // Two elements of an array, one after the other in the same register.
    let get = |index| {
        native(
            3,
            "extern:Array.getInternal",
            &[0, index],
            &[A::Borrowed, A::Borrowed],
            ResultOwnership::Owned,
        )
    };
    let both = vec![
        get(1),
        integers(4, "extern:UInt64.complement", &[3]),
        I::Drop { src: r(3) },
        get(2),
        integers(5, "extern:UInt64.xor", &[4, 3]),
        I::Return { src: r(5) },
    ];
    let items = Obj::mk_array(vec![boxed(5), boxed(7)]);
    let (exit, _, _) = alone(both, 6, vec![items, Obj::mk_nat(0), Obj::mk_nat(1)]);
    assert!(matches!(exit, Exit::Returned(value) if unboxed(&value) == Some(!5 ^ 7)));
}

/// What the general loop would refuse stays with the general loop: an argument that is no such
/// integer, and a box where the function promises a scalar.
#[test]
fn an_integer_enters_and_leaves_only_as_what_it_is() {
    let r = Register::new;
    let flipped = vec![
        integers(1, "extern:UInt64.complement", &[0]),
        I::Return { src: r(1) },
    ];
    let run = |promise, argument| promising(promise, flipped.clone(), 2, vec![argument]);
    for other in [pair(), Obj::mk_nat(5)] {
        assert!(run(R::Erased, other).is_none());
    }
    for promise in [R::Erased, R::Owned] {
        let (exit, _, _) = run(promise, boxed(5)).unwrap();
        assert!(matches!(exit, Exit::Returned(value) if unboxed(&value) == Some(!5)));
    }
    // The box of a zero is not the number zero.
    let mut tested = flipped.clone();
    tested[1] = I::ScalarTagTest {
        dst: r(2),
        src: r(1),
        expected_tag: 0,
    };
    tested.push(I::Return { src: r(2) });
    let (exit, _, _) = alone(tested, 3, vec![boxed(usize::MAX)]);
    assert!(matches!(exit, Exit::Returned(value) if value.unbox() == 0));
    for promise in [R::Scalar, R::OwnedOrScalar] {
        let (exit, held, _) = run(promise, boxed(5)).unwrap();
        assert!(matches!(exit, Exit::Early));
        assert_eq!(unboxed(&held[1]), Some(!5), "the result is not lost");
    }
}

/// Every operation at every width, on the values at the edges, against the machine's own integers
/// of that width. A shift takes its distance modulo the width, and nothing divided by zero is zero.
#[test]
fn each_width_computes_like_the_machine() {
    use super::fixed::{Alone, Arithmetic, Width};
    macro_rules! check {
        ($width:expr, $int:ty) => {{
            let bits = <$int>::BITS as $int;
            let edges = [
                0,
                1,
                2,
                bits - 1,
                bits,
                bits + 1,
                bits + bits / 2,
                <$int>::MAX / 3,
                <$int>::MAX / 2,
                <$int>::MAX / 2 + 1,
                <$int>::MAX - 1,
                <$int>::MAX,
            ];
            assert_eq!($width.largest(), <$int>::MAX as usize);
            for a in edges {
                for (operation, expected) in [
                    (Alone::Complement, !a),
                    (Alone::Negate, a.wrapping_neg()),
                    (Alone::Log2, a.checked_ilog2().unwrap_or(0) as $int),
                ] {
                    assert_eq!(
                        operation.on($width, a as usize),
                        expected as usize,
                        "{operation:?} at {:?} of {a}",
                        $width
                    );
                }
                for b in edges {
                    for (operation, expected) in [
                        (Arithmetic::Add, a.wrapping_add(b)),
                        (Arithmetic::Sub, a.wrapping_sub(b)),
                        (Arithmetic::Mul, a.wrapping_mul(b)),
                        (Arithmetic::Div, a.checked_div(b).unwrap_or(0)),
                        (Arithmetic::Mod, a.checked_rem(b).unwrap_or(a)),
                        (Arithmetic::And, a & b),
                        (Arithmetic::Or, a | b),
                        (Arithmetic::Xor, a ^ b),
                        (Arithmetic::ShiftLeft, a << (b % bits)),
                        (Arithmetic::ShiftRight, a >> (b % bits)),
                    ] {
                        let answer = operation.on($width, a as usize, b as usize);
                        assert_eq!(
                            answer, expected as usize,
                            "{operation:?} at {:?} of {a} and {b}",
                            $width
                        );
                        if operation.commutes() {
                            assert_eq!(answer, operation.on($width, b as usize, a as usize));
                        }
                    }
                }
            }
        }};
    }
    check!(Width::Eight, u8);
    check!(Width::Sixteen, u16);
    check!(Width::ThirtyTwo, u32);
    check!(Width::SixtyFour, u64);
}

/// The fast loop decodes some of these operations itself. Each still means what its row says.
#[test]
fn a_decoded_operation_is_the_one_of_its_row() {
    use super::super::fast_loop::FastNatBinOp as Op;
    use super::fixed::Fixed;
    for (operation, row) in [
        (Op::UInt8Add, "extern:UInt8.add"),
        (Op::UInt8Sub, "extern:UInt8.sub"),
        (Op::UInt8Mul, "extern:UInt8.mul"),
        (Op::UInt8DecEq, "extern:UInt8.decEq"),
        (Op::UInt8DecLe, "extern:UInt8.decLe"),
        (Op::UInt8DecLt, "extern:UInt8.decLt"),
        (Op::UInt32Add, "extern:UInt32.add"),
        (Op::UInt32Sub, "extern:UInt32.sub"),
        (Op::UInt32Mul, "extern:UInt32.mul"),
        (Op::UInt32DecEq, "extern:UInt32.decEq"),
        (Op::UInt32DecLe, "extern:UInt32.decLe"),
        (Op::UInt32DecLt, "extern:UInt32.decLt"),
    ] {
        let decoded = Fixed::of_decoded(operation);
        assert!(decoded.is_some(), "{row}");
        assert_eq!(decoded, Fixed::of(row), "{row}");
    }
    assert_eq!(Fixed::of_decoded(Op::Add), None);
}
