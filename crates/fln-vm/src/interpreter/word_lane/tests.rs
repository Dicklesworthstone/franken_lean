//! Running on words is invisible: same answer, same steps, same depth, same stop.

use super::super::fast_loop::FastProgram;
use super::{Allowance, Exit, Machine};
use crate::interpreter::{
    CancellationProbe, CompletedExecution, ExecutionLimits, VmExit, execute, execute_function,
};
use fln_comp::fir::{
    self, Binding, Block, BlockId, EffectClass, Function, FunctionId, IntrinsicDecl, IntrinsicId,
    Operation, Program, Terminator, ValidationLimits, ValueId, ValueType,
};
use fln_comp::flbc::{
    self, ArgumentOwnership as A, CallableResultOwnership as R, ResultOwnership, ValidatedProgram,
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
    // The others hold a literal of more than 32 bits, which the fast loop does not decode.
    assert!(on_words > 900, "{on_words} programs ran on words");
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
    let run = |argument: usize, max_steps: u64| {
        let mut machine = Machine::default();
        machine.begin()[0] = argument;
        let mut allowance = Allowance {
            steps: 0,
            max_steps,
            depth: 1,
            max_depth: 1_000,
            peak: 1,
            delivers: true,
        };
        let mut frames = Vec::new();
        let exit = fast.words().run(&mut machine, 1, &mut allowance, |frame| {
            frames.push((frame.function, frame.awaits.is_some(), frame.words[0]));
        });
        (exit, allowance, frames)
    };
    let (exit, allowance, frames) = run(15, u64::MAX);
    assert!(matches!(exit, Exit::Returned(610)) && frames.is_empty());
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
    assert_eq!(frames, [(1, false, 15)]);
    // Stopped on the way down, every open call is handed back, oldest first.
    let (exit, _, frames) = run(15, 40);
    assert!(matches!(exit, Exit::Early));
    let open: Vec<_> = frames.iter().map(|frame| (frame.1, frame.2)).collect();
    assert_eq!(open[..3], [(true, 15), (true, 14), (true, 13)]);
    assert_eq!(open.iter().filter(|frame| !frame.0).count(), 1);
}
