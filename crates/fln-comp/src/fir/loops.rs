//! Whole-program rewrites that turn a library loop into the loop the source describes.
//!
//! `for i in [0:n] do …` reaches FIR as a chain of small functions which pass the loop body along
//! as a closure, the loop state as a tuple and each test as a freshly built `Decidable`. None of
//! that is in the program's text. These rewrites remove it, one fact at a time:
//!
//! - a parameter that every call fills with the same closure, constructor or literal is replaced by
//!   that value's own parts ([`unpack_arguments`]);
//! - a projection from, or a test of, a constructor built in the same function reads its operands
//!   instead ([`forward_constructors`]), and a branch on a known condition is a jump
//!   ([`fold_branches`]);
//! - work that follows a call to a function with several blocks becomes a function of its own, so
//!   that the callee can be absorbed and each of its results continues directly
//!   ([`split_continuations`]);
//! - a parameter nobody reads is not passed ([`drop_unread_parameters`]).
//!
//! Every operation that can run code, stop or fail stays, once, in its original order: only
//! allocations, copies, tests of known values and argument passing go. The rewrites assume, like
//! the rest of the optimizer, that no operand is consumed; functions for which this is false are
//! left alone, and the caller validates the result.
use super::optimize::{
    binding_count, borrows_parameters, function_at, known_callables, next_value_id,
    rename_function, rename_operation, rename_terminator, renumber, retarget,
};
use super::{
    Binding, Block, BlockId, ClosureTypeId, ConstructorId, Function, FunctionId, Operation,
    Program, Terminator, ValueId, ValueType,
};
use crate::flbc::ArgumentOwnership;
use std::collections::{BTreeMap, BTreeSet};

/// The program may grow to this many bindings, or to this multiple of its first size.
const PROGRAM_BINDINGS: usize = 8_192;
const PROGRAM_GROWTH: usize = 4;

/// Who calls whom, among the functions the entry reaches.
pub(super) struct CallGraph {
    reachable: Vec<bool>,
    /// A function whose parameters are fixed from outside: the entry and every closure target.
    root: Vec<bool>,
    callers: Vec<BTreeSet<FunctionId>>,
    sites: Vec<usize>,
}

impl CallGraph {
    pub(super) fn of(program: &Program) -> Self {
        let count = program.functions.len();
        let mut graph = Self {
            reachable: vec![false; count],
            root: vec![false; count],
            callers: vec![BTreeSet::new(); count],
            sites: vec![0; count],
        };
        let mut pending = Vec::new();
        if let Some(entry) = program.entry.index().filter(|entry| *entry < count) {
            graph.reachable[entry] = true;
            graph.root[entry] = true;
            pending.push(entry);
        }
        while let Some(index) = pending.pop() {
            let function = &program.functions[index];
            for binding in function.blocks.iter().flat_map(|block| &block.bindings) {
                let target = match &binding.operation {
                    Operation::Call { function, .. } | Operation::Closure { function, .. } => {
                        function.index().filter(|target| *target < count)
                    }
                    _ => None,
                };
                let Some(target) = target else { continue };
                if matches!(binding.operation, Operation::Closure { .. }) {
                    graph.root[target] = true;
                } else {
                    graph.sites[target] += 1;
                    graph.callers[target].insert(function.id);
                }
                if !graph.reachable[target] {
                    graph.reachable[target] = true;
                    pending.push(target);
                }
            }
        }
        graph
    }

    /// Whether `caller` holds every call of `target`, which is no root: absorbing it merges two
    /// functions of the program and unrolls nothing. The number of calls comes with it.
    pub(super) fn only_called_from(&self, target: FunctionId, caller: FunctionId) -> Option<usize> {
        let index = target.index()?;
        (target != caller
            && !*self.root.get(index)?
            && self.callers[index].len() == 1
            && self.callers[index].contains(&caller))
        .then(|| self.sites[index])
    }

    fn is_reachable(&self, id: FunctionId) -> bool {
        id.index()
            .is_some_and(|index| self.reachable.get(index) == Some(&true))
    }

    fn is_root(&self, id: FunctionId) -> bool {
        id.index()
            .is_none_or(|index| self.root.get(index) != Some(&false))
    }
}

/// Give every function that nothing reaches an empty body, so that its calls constrain no other
/// function. [`remove_unreached`] later takes them out of the program.
pub(super) fn retire_unreached(program: &mut Program, graph: &CallGraph) {
    for function in &mut program.functions {
        if !graph.is_reachable(function.id) {
            let message = ValueId(u32::try_from(function.parameters.len()).unwrap_or(u32::MAX));
            function.blocks = vec![Block {
                id: BlockId(0),
                bindings: vec![Binding {
                    id: message,
                    ty: ValueType::String,
                    operation: Operation::String("function is never called".to_owned()),
                }],
                terminator: Terminator::Panic { message },
            }];
        }
    }
}

/// Drop the functions nothing reaches and number the others in their order.
pub(super) fn remove_unreached(program: &mut Program) {
    let graph = CallGraph::of(program);
    if graph.reachable.iter().all(|reached| *reached) || !graph.is_reachable(program.entry) {
        return;
    }
    let mut ids = BTreeMap::new();
    for function in &program.functions {
        if graph.is_reachable(function.id) {
            ids.insert(
                function.id,
                FunctionId(u32::try_from(ids.len()).unwrap_or(u32::MAX)),
            );
        }
    }
    let renamed = |id: FunctionId| ids.get(&id).copied().unwrap_or(id);
    program
        .functions
        .retain(|function| ids.contains_key(&function.id));
    program.entry = renamed(program.entry);
    for function in &mut program.functions {
        function.id = renamed(function.id);
        for binding in function
            .blocks
            .iter_mut()
            .flat_map(|block| &mut block.bindings)
        {
            if let Operation::Call { function, .. } | Operation::Closure { function, .. } =
                &mut binding.operation
            {
                *function = renamed(*function);
            }
        }
    }
}

pub(super) fn program_size(program: &Program) -> usize {
    program.functions.iter().map(binding_count).sum()
}

pub(super) fn size_limit(program: &Program) -> usize {
    program_size(program)
        .saturating_mul(PROGRAM_GROWTH)
        .max(PROGRAM_BINDINGS)
}

pub(super) fn value_types(function: &Function) -> BTreeMap<ValueId, ValueType> {
    let parameters = function
        .parameters
        .iter()
        .enumerate()
        .map(|(index, ty)| (ValueId(index as u32), *ty));
    let bindings = function
        .blocks
        .iter()
        .flat_map(|block| &block.bindings)
        .map(|binding| (binding.id, binding.ty));
    parameters.chain(bindings).collect()
}

/// Read through what this function itself built: copies, boxes, and constructors with their fields.
pub(super) fn forward_constructors(program: &Program, function: &mut Function) -> bool {
    let types = value_types(function);
    let mut known: BTreeMap<ValueId, Operation> = BTreeMap::new();
    for binding in function.blocks.iter().flat_map(|block| &block.bindings) {
        if matches!(
            binding.operation,
            Operation::Alias(_)
                | Operation::Box(_)
                | Operation::Unbox { .. }
                | Operation::Ctor { .. }
        ) {
            known.insert(binding.id, binding.operation.clone());
        }
    }
    if known.is_empty() {
        return false;
    }
    let resolve = |mut value: ValueId| {
        while let Some(Operation::Alias(source)) = known.get(&value) {
            value = *source;
        }
        value
    };
    let constructor = |value: ValueId| match known.get(&resolve(value)) {
        Some(Operation::Ctor {
            constructor,
            fields,
        }) => Some((*constructor, fields)),
        _ => None,
    };
    let mut changed = false;
    for binding in function
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.bindings)
    {
        let replacement = match &binding.operation {
            Operation::Project { projection, value } => {
                constructor(*value).and_then(|(id, fields)| {
                    let slot = program.projections.get(projection.index()?)?;
                    let field = *fields.get(usize::from(slot.field))?;
                    (slot.constructor == id && types.get(&field) == Some(&binding.ty))
                        .then_some(Operation::Alias(field))
                })
            }
            Operation::CtorTest {
                constructor: tested,
                value,
            } => constructor(*value).and_then(|(id, _)| {
                let shape = |id: ConstructorId| {
                    let declaration = program.constructors.get(id.index()?)?;
                    Some((declaration.tag, declaration.fields.len()))
                };
                Some(Operation::Bool(shape(id)? == shape(*tested)?))
            }),
            Operation::Unbox { value, ty } => match known.get(&resolve(*value)) {
                Some(Operation::Box(inner)) if types.get(inner) == Some(ty) => {
                    Some(Operation::Alias(*inner))
                }
                _ => None,
            },
            Operation::Box(value) => match known.get(&resolve(*value)) {
                Some(Operation::Unbox { value: inner, .. }) => Some(Operation::Alias(*inner)),
                _ => None,
            },
            Operation::ProjectObject { value, field } => match known.get(&resolve(*value)) {
                Some(Operation::Box(inner)) => constructor(*inner).and_then(|(_, fields)| {
                    let field = *fields.get(usize::from(*field))?;
                    Some(if types.get(&field)? == &ValueType::Abi {
                        Operation::Alias(field)
                    } else {
                        Operation::Box(field)
                    })
                }),
                _ => None,
            },
            _ => None,
        };
        if let Some(replacement) = replacement {
            binding.operation = replacement;
            changed = true;
        }
    }
    // A copy of a value nobody consumes is that value. The copy itself is dropped once unread.
    let copied = |value: ValueId| resolve(value) != value;
    let read = function.blocks.iter().any(|block| {
        block.terminator.reads().iter().any(|value| copied(*value))
            || block.bindings.iter().any(|binding| {
                !matches!(binding.operation, Operation::Alias(_))
                    && binding.operation.reads().any(copied)
            })
    });
    if read {
        rename_function(function, &resolve);
        changed = true;
    }
    changed
}

fn is_acyclic(function: &Function) -> bool {
    let mut incoming = vec![0usize; function.blocks.len()];
    let successors = |index: usize| {
        function.blocks[index]
            .terminator
            .successors()
            .into_iter()
            .flatten()
            .filter_map(BlockId::index)
            .filter(|target| *target < function.blocks.len())
            .collect::<Vec<_>>()
    };
    for index in 0..function.blocks.len() {
        for target in successors(index) {
            incoming[target] += 1;
        }
    }
    let mut ready: Vec<usize> = (0..incoming.len())
        .filter(|index| incoming[*index] == 0)
        .collect();
    let mut seen = 0;
    while let Some(index) = ready.pop() {
        seen += 1;
        for target in successors(index) {
            incoming[target] -= 1;
            if incoming[target] == 0 {
                ready.push(target);
            }
        }
    }
    seen == function.blocks.len()
}

/// Take a branch whose condition is a literal, skip blocks that only jump, join a block to its only
/// predecessor, and drop the blocks this leaves unreachable.
pub(super) fn fold_branches(function: &mut Function) -> bool {
    let literal: BTreeMap<ValueId, bool> = function
        .blocks
        .iter()
        .flat_map(|block| &block.bindings)
        .filter_map(|binding| match binding.operation {
            Operation::Bool(value) => Some((binding.id, value)),
            Operation::Nat(value) => Some((binding.id, value != 0)),
            _ => None,
        })
        .collect();
    let mut changed = false;
    for block in &mut function.blocks {
        if let Terminator::BranchZero {
            condition,
            zero,
            nonzero,
        } = &block.terminator
        {
            let target = match literal.get(condition) {
                Some(true) => *nonzero,
                Some(false) => *zero,
                None if zero == nonzero => *zero,
                None => continue,
            };
            block.terminator = Terminator::Jump { target };
            changed = true;
        }
    }
    let count = function.blocks.len();
    let forwarded: Vec<BlockId> = (0..count)
        .map(|index| {
            let mut target = BlockId(index as u32);
            for _ in 0..count {
                match target.index().and_then(|index| function.blocks.get(index)) {
                    Some(Block {
                        bindings,
                        terminator: Terminator::Jump { target: next },
                        ..
                    }) if bindings.is_empty() && target != BlockId(0) => {
                        target = *next;
                    }
                    _ => break,
                }
            }
            target
        })
        .collect();
    for block in &mut function.blocks {
        let before = block.terminator.successors();
        retarget(&mut block.terminator, &|target: BlockId| {
            target
                .index()
                .and_then(|index| forwarded.get(index))
                .copied()
                .unwrap_or(target)
        });
        changed |= before != block.terminator.successors();
    }
    let reach = |function: &Function| {
        let mut reached = vec![false; function.blocks.len()];
        let mut pending = vec![0usize];
        while let Some(index) = pending.pop() {
            if index < reached.len() && !std::mem::replace(&mut reached[index], true) {
                let next = function.blocks[index].terminator.successors();
                pending.extend(next.into_iter().flatten().filter_map(BlockId::index));
            }
        }
        reached
    };
    let live = reach(function);
    let mut predecessors = vec![0usize; count];
    for (block, live) in function.blocks.iter().zip(&live) {
        if *live {
            for target in block.terminator.successors().into_iter().flatten() {
                if let Some(slot) = target.index().and_then(|index| predecessors.get_mut(index)) {
                    *slot += 1;
                }
            }
        }
    }
    // Only a live block counts as a predecessor, so only a live one may take its successor in.
    for index in (0..count).filter(|index| live[*index]) {
        while let Terminator::Jump { target } = function.blocks[index].terminator {
            let Some(next) = target.index().filter(|next| {
                *next != index && *next != 0 && *next < count && predecessors[*next] == 1
            }) else {
                break;
            };
            let bindings = std::mem::take(&mut function.blocks[next].bindings);
            // The joined block is now unreachable; leave it a terminator without successors.
            let terminator = std::mem::replace(
                &mut function.blocks[next].terminator,
                Terminator::Return { value: ValueId(0) },
            );
            predecessors[next] = 0;
            function.blocks[index].bindings.extend(bindings);
            function.blocks[index].terminator = terminator;
            changed = true;
        }
    }
    let reached = reach(function);
    if reached.iter().all(|reached| *reached) {
        return changed;
    }
    let mut ids = vec![BlockId(0); count];
    let mut next = 0;
    for (id, reached) in ids.iter_mut().zip(&reached) {
        if *reached {
            *id = BlockId(next);
            next += 1;
        }
    }
    let mut keep = reached.iter();
    function.blocks.retain(|_| keep.next() == Some(&true));
    for (index, block) in function.blocks.iter_mut().enumerate() {
        block.id = BlockId(index as u32);
        retarget(&mut block.terminator, &|target: BlockId| {
            target
                .index()
                .and_then(|index| ids.get(index))
                .copied()
                .unwrap_or(target)
        });
    }
    true
}

/// Whether `operation` only makes a value of its operands: it may be made later, or not at all.
const fn allocates_only(operation: &Operation) -> bool {
    matches!(
        operation,
        Operation::Unit
            | Operation::Bool(_)
            | Operation::Nat(_)
            | Operation::NatBig(_)
            | Operation::String(_)
            | Operation::Box(_)
            | Operation::Unbox { .. }
            | Operation::Ctor { .. }
            | Operation::Closure { .. }
    )
}

/// Make a value in the only block that reads it, or, when it is only returned, where it is
/// returned: the other paths of a loop do not pay for it.
pub(super) fn sink_allocations(function: &mut Function) -> bool {
    if function.blocks.len() < 2 || !is_acyclic(function) {
        return false;
    }
    let mut changed = false;
    // A sunk value's operands may then sink too.
    for _ in 0..function.blocks.len() {
        let mut readers: BTreeMap<ValueId, BTreeSet<usize>> = BTreeMap::new();
        let mut only_returned: BTreeMap<ValueId, bool> = BTreeMap::new();
        for (index, block) in function.blocks.iter().enumerate() {
            for value in block
                .bindings
                .iter()
                .flat_map(|binding| binding.operation.reads())
            {
                readers.entry(value).or_default().insert(index);
                only_returned.insert(value, false);
            }
            for value in block.terminator.reads() {
                readers.entry(*value).or_default().insert(index);
                if !matches!(block.terminator, Terminator::Return { .. }) {
                    only_returned.insert(*value, false);
                }
                only_returned.entry(*value).or_insert(true);
            }
        }
        let mut next = next_value_id(function);
        let mut moved = false;
        for index in 0..function.blocks.len() {
            let mut position = 0;
            while position < function.blocks[index].bindings.len() {
                let binding = &function.blocks[index].bindings[position];
                let targets = readers.get(&binding.id).filter(|targets| {
                    allocates_only(&binding.operation)
                        && !targets.contains(&index)
                        && (targets.len() == 1 || only_returned.get(&binding.id) == Some(&true))
                });
                let Some(targets) = targets.cloned() else {
                    position += 1;
                    continue;
                };
                let binding = function.blocks[index].bindings.remove(position);
                for (copy, target) in targets.into_iter().enumerate() {
                    let block = &mut function.blocks[target];
                    let mut binding = binding.clone();
                    if copy > 0 {
                        let id = ValueId(next);
                        next = next.saturating_add(1);
                        rename_terminator(&mut block.terminator, &|value| {
                            if value == binding.id { id } else { value }
                        });
                        binding.id = id;
                    }
                    let first = block
                        .bindings
                        .iter()
                        .position(|reader| {
                            reader.operation.reads().any(|value| value == binding.id)
                        })
                        .unwrap_or(block.bindings.len());
                    block.bindings.insert(first, binding);
                }
                moved = true;
            }
            if moved {
                // `readers` no longer describes the operands of what moved.
                break;
            }
        }
        if !moved {
            break;
        }
        changed = true;
    }
    changed
}

/// A value whose structure is known where it is passed.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Shape {
    Nat(u64),
    Bool(bool),
    Ctor(ConstructorId),
    BoxedCtor(ConstructorId),
    Closure {
        ty: ClosureTypeId,
        target: FunctionId,
        prefix: usize,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Fact {
    /// No call has been seen.
    Unseen,
    Known(Shape),
    Varies,
}

/// The values of a function whose shapes are known, with the values they are made of.
fn shapes(program: &Program, function: &Function) -> BTreeMap<ValueId, (Shape, Vec<ValueId>)> {
    let mut shapes = BTreeMap::new();
    let bindings = || function.blocks.iter().flat_map(|block| &block.bindings);
    for binding in bindings() {
        let shape = match &binding.operation {
            Operation::Nat(value) => (Shape::Nat(*value), Vec::new()),
            Operation::Bool(value) => (Shape::Bool(*value), Vec::new()),
            Operation::Ctor {
                constructor,
                fields,
            } => (Shape::Ctor(*constructor), fields.clone()),
            _ => continue,
        };
        shapes.insert(binding.id, shape);
    }
    for (value, callable) in known_callables(program, function) {
        let Some(ValueType::Closure(ty)) = bindings()
            .find(|binding| binding.id == value)
            .map(|binding| binding.ty)
        else {
            continue;
        };
        let shape = Shape::Closure {
            ty,
            target: callable.target,
            prefix: callable.prefix.len(),
        };
        shapes.insert(value, (shape, callable.prefix));
    }
    for binding in bindings() {
        if let Operation::Box(value) = &binding.operation
            && let Some((Shape::Ctor(constructor), fields)) = shapes.get(value).cloned()
        {
            shapes.insert(binding.id, (Shape::BoxedCtor(constructor), fields));
        }
    }
    shapes
}

/// What each parameter always receives.
fn parameter_facts(
    program: &Program,
    graph: &CallGraph,
    known: &[BTreeMap<ValueId, (Shape, Vec<ValueId>)>],
) -> Vec<Vec<Fact>> {
    let mut facts: Vec<Vec<Fact>> = program
        .functions
        .iter()
        .map(|function| {
            let fixed = graph.is_root(function.id) || !borrows_parameters(function);
            vec![if fixed { Fact::Varies } else { Fact::Unseen }; function.parameters.len()]
        })
        .collect();
    loop {
        let mut changed = false;
        for (index, function) in program.functions.iter().enumerate() {
            if !graph.is_reachable(function.id) {
                continue;
            }
            for binding in function.blocks.iter().flat_map(|block| &block.bindings) {
                let Operation::Call {
                    function: target,
                    args,
                } = &binding.operation
                else {
                    continue;
                };
                let Some(target) = target.index().filter(|target| *target < facts.len()) else {
                    continue;
                };
                for (position, arg) in args.iter().enumerate() {
                    let arriving = if let Some((shape, _)) = known[index].get(arg) {
                        Fact::Known(shape.clone())
                    } else {
                        arg.index()
                            .and_then(|parameter| facts[index].get(parameter))
                            .cloned()
                            .unwrap_or(Fact::Varies)
                    };
                    let Some(fact) = facts[target].get_mut(position) else {
                        continue;
                    };
                    let merged = match (&*fact, &arriving) {
                        (_, Fact::Unseen) => continue,
                        (Fact::Unseen, _) => arriving,
                        (old, new) if *old == *new => continue,
                        (Fact::Varies, _) => continue,
                        _ => Fact::Varies,
                    };
                    *fact = merged;
                    changed = true;
                }
            }
        }
        if !changed {
            return facts;
        }
    }
}

/// Replace each parameter that always receives the same closure, constructor or literal by the
/// parts of that value, wherever the function only looks inside it.
///
/// The value is rebuilt at the function's entry; reading through it and dropping or sinking the
/// allocation is left to the function-local rewrites.
pub(super) fn unpack_arguments(program: &mut Program, graph: &CallGraph) -> bool {
    let known: Vec<_> = program
        .functions
        .iter()
        .map(|function| {
            if graph.is_reachable(function.id) {
                shapes(program, function)
            } else {
                BTreeMap::new()
            }
        })
        .collect();
    let facts = parameter_facts(program, graph, &known);
    let mut chosen: Vec<Vec<Option<Shape>>> = facts
        .into_iter()
        .map(|facts| {
            facts
                .into_iter()
                .map(|fact| match fact {
                    Fact::Known(shape) => Some(shape),
                    Fact::Unseen | Fact::Varies => None,
                })
                .collect()
        })
        .collect();
    let selected = |chosen: &[Vec<Option<Shape>>], function: FunctionId, position: usize| {
        function
            .index()
            .and_then(|index| chosen.get(index))
            .and_then(|parameters| parameters.get(position))
            .is_some_and(Option::is_some)
    };
    // Withdraw a parameter whose value is needed whole, or which a caller cannot take apart.
    loop {
        let mut withdrawn = Vec::new();
        for (index, function) in program.functions.iter().enumerate() {
            if !graph.is_reachable(function.id) {
                continue;
            }
            for block in &function.blocks {
                for binding in &block.bindings {
                    if let Operation::Call {
                        function: target,
                        args,
                    } = &binding.operation
                    {
                        for (position, arg) in args.iter().enumerate() {
                            let target_chosen = selected(&chosen, *target, position);
                            let parameter = arg
                                .index()
                                .filter(|parameter| *parameter < function.parameters.len());
                            match parameter {
                                Some(parameter)
                                    if target_chosen
                                        && !selected(&chosen, function.id, parameter) =>
                                {
                                    withdrawn.push((target.index(), position));
                                }
                                Some(parameter) if !target_chosen => {
                                    withdrawn.push((Some(index), parameter));
                                }
                                _ => {}
                            }
                        }
                        continue;
                    }
                    let inspected = match &binding.operation {
                        Operation::Project { value, .. }
                        | Operation::CtorTest { value, .. }
                        | Operation::Unbox { value, .. }
                        | Operation::ProjectObject { value, .. } => Some(*value),
                        Operation::Apply { closure, args, .. } if !args.contains(closure) => {
                            Some(*closure)
                        }
                        _ => None,
                    };
                    for value in binding.operation.reads() {
                        if Some(value) != inspected
                            && let Some(parameter) = value
                                .index()
                                .filter(|parameter| *parameter < function.parameters.len())
                        {
                            withdrawn.push((Some(index), parameter));
                        }
                    }
                }
            }
        }
        let mut changed = false;
        for (function, position) in withdrawn {
            if let Some(slot) = function
                .and_then(|index| chosen.get_mut(index))
                .and_then(|parameters| parameters.get_mut(position))
                // A literal costs nothing to make again, so it may be read by anything.
                && slot
                    .as_ref()
                    .is_some_and(|shape| !matches!(shape, Shape::Nat(_) | Shape::Bool(_)))
            {
                *slot = None;
                changed = true;
            }
        }
        // A literal that reaches a caller's unchosen parameter is not known there as one.
        for function in &program.functions {
            if !graph.is_reachable(function.id) {
                continue;
            }
            for binding in function.blocks.iter().flat_map(|block| &block.bindings) {
                let Operation::Call {
                    function: target,
                    args,
                } = &binding.operation
                else {
                    continue;
                };
                for (position, arg) in args.iter().enumerate() {
                    let parameter = arg
                        .index()
                        .filter(|index| *index < function.parameters.len());
                    if let Some(parameter) = parameter
                        && selected(&chosen, *target, position)
                        && !selected(&chosen, function.id, parameter)
                        && let Some(slot) = target
                            .index()
                            .and_then(|index| chosen.get_mut(index))
                            .and_then(|parameters| parameters.get_mut(position))
                    {
                        *slot = None;
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    if !chosen.iter().flatten().any(Option::is_some) {
        return false;
    }
    let part_types = |shape: &Shape| -> Vec<(ValueType, ArgumentOwnership)> {
        match shape {
            Shape::Nat(_) | Shape::Bool(_) => Vec::new(),
            Shape::Ctor(constructor) | Shape::BoxedCtor(constructor) => constructor
                .index()
                .and_then(|index| program.constructors.get(index))
                .into_iter()
                .flat_map(|declaration| &declaration.fields)
                .map(|ty| (*ty, ArgumentOwnership::Borrowed))
                .collect(),
            Shape::Closure { target, prefix, .. } => function_at(program, *target)
                .into_iter()
                .flat_map(|target| target.parameters.iter().zip(&target.parameter_ownership))
                .take(*prefix)
                .map(|(ty, ownership)| (*ty, *ownership))
                .collect(),
        }
    };
    let mut functions = program.functions.clone();
    for (index, function) in functions.iter_mut().enumerate() {
        if !graph.is_reachable(function.id) {
            // Its signature must still be its own; nothing calls it, and it calls nothing.
            continue;
        }
        let old_parameters = function.parameters.len();
        let mut parameters = Vec::new();
        // Where each old parameter's value, or its parts, are among the new parameters.
        let mut places: Vec<Vec<ValueId>> = Vec::new();
        for position in 0..old_parameters {
            let types = match &chosen[index][position] {
                Some(shape) => part_types(shape),
                None => vec![(
                    function.parameters[position],
                    function.parameter_ownership[position],
                )],
            };
            let start = parameters.len();
            parameters.extend(types);
            places.push(
                (start..parameters.len())
                    .map(|at| ValueId(at as u32))
                    .collect(),
            );
        }
        let shift = parameters.len() as u32;
        let mut next = next_value_id(function).saturating_add(shift);
        let mut rename: BTreeMap<ValueId, ValueId> = function
            .blocks
            .iter()
            .flat_map(|block| &block.bindings)
            .map(|binding| (binding.id, ValueId(binding.id.get().saturating_add(shift))))
            .collect();
        let mut rebuilt = Vec::new();
        for (position, parts) in places.iter().enumerate() {
            let old = ValueId(position as u32);
            let Some(shape) = &chosen[index][position] else {
                rename.insert(old, parts[0]);
                continue;
            };
            let mut make = |ty: ValueType, operation: Operation| {
                let id = ValueId(next);
                next = next.saturating_add(1);
                rebuilt.push(Binding { id, ty, operation });
                id
            };
            let value = match shape {
                Shape::Nat(value) => make(ValueType::Nat, Operation::Nat(*value)),
                Shape::Bool(value) => make(ValueType::Bool, Operation::Bool(*value)),
                Shape::Ctor(constructor) | Shape::BoxedCtor(constructor) => {
                    let fields = parts.clone();
                    let value = make(
                        ValueType::Constructor,
                        Operation::Ctor {
                            constructor: *constructor,
                            fields,
                        },
                    );
                    if matches!(shape, Shape::BoxedCtor(_)) {
                        make(ValueType::Abi, Operation::Box(value))
                    } else {
                        value
                    }
                }
                Shape::Closure { ty, target, .. } => make(
                    ValueType::Closure(*ty),
                    Operation::Closure {
                        closure_type: *ty,
                        function: *target,
                        captures: parts.clone(),
                        capture_ownership: part_types(shape)
                            .into_iter()
                            .map(|(_, ownership)| ownership)
                            .collect(),
                    },
                ),
            };
            rename.insert(old, value);
        }
        let renamed = |value: ValueId| rename.get(&value).copied().unwrap_or(value);
        for block in &mut function.blocks {
            for binding in &mut block.bindings {
                binding.id = renamed(binding.id);
                let Operation::Call {
                    function: target,
                    args,
                } = &mut binding.operation
                else {
                    rename_operation(&mut binding.operation, &renamed);
                    continue;
                };
                let mut passed = Vec::new();
                for (position, arg) in args.iter().enumerate() {
                    if !selected(&chosen, *target, position) {
                        passed.push(renamed(*arg));
                    } else if let Some((_, parts)) = known[index].get(arg) {
                        passed.extend(parts.iter().copied().map(renamed));
                    } else if let Some(parts) = arg.index().and_then(|at| places.get(at)) {
                        passed.extend(parts);
                    }
                }
                *args = passed;
            }
            rename_terminator(&mut block.terminator, &renamed);
        }
        rebuilt.append(&mut function.blocks[0].bindings);
        function.blocks[0].bindings = rebuilt;
        (function.parameters, function.parameter_ownership) = parameters.into_iter().unzip();
        renumber(function);
    }
    program.functions = functions;
    true
}

/// Stop passing what no function reads. A parameter that is only handed to another unread one,
/// around a loop for instance, is unread as well.
pub(super) fn drop_unread_parameters(program: &mut Program, graph: &CallGraph) -> bool {
    let mut read: Vec<Vec<bool>> = program
        .functions
        .iter()
        .map(|function| {
            let fixed = !graph.is_reachable(function.id)
                || graph.is_root(function.id)
                || !borrows_parameters(function);
            vec![fixed; function.parameters.len()]
        })
        .collect();
    loop {
        let mut changed = false;
        for (index, function) in program.functions.iter().enumerate() {
            let mut mark = |value: ValueId, read: &mut Vec<Vec<bool>>| {
                if let Some(slot) = value.index().and_then(|at| read[index].get_mut(at)) {
                    changed |= !std::mem::replace(slot, true);
                }
            };
            for block in &function.blocks {
                for binding in &block.bindings {
                    if let Operation::Call {
                        function: target,
                        args,
                    } = &binding.operation
                    {
                        for (position, arg) in args.iter().enumerate() {
                            let unread = target
                                .index()
                                .and_then(|index| read.get(index))
                                .and_then(|parameters| parameters.get(position))
                                == Some(&false);
                            if !unread {
                                mark(*arg, &mut read);
                            }
                        }
                    } else {
                        for value in binding.operation.reads() {
                            mark(value, &mut read);
                        }
                    }
                }
                for value in block.terminator.reads() {
                    mark(*value, &mut read);
                }
            }
        }
        if !changed {
            break;
        }
    }
    if read.iter().flatten().all(|read| *read) {
        return false;
    }
    for (index, function) in program.functions.iter_mut().enumerate() {
        for binding in function
            .blocks
            .iter_mut()
            .flat_map(|block| &mut block.bindings)
        {
            if let Operation::Call {
                function: target,
                args,
            } = &mut binding.operation
                && let Some(read) = target.index().and_then(|index| read.get(index))
            {
                let mut keep = read.iter();
                args.retain(|_| keep.next() != Some(&false));
            }
        }
        let kept = &read[index];
        if kept.iter().all(|kept| *kept) {
            continue;
        }
        let shift = kept.len() as u32;
        let mut parameters = BTreeMap::new();
        for (old, kept) in kept.iter().enumerate() {
            if *kept {
                parameters.insert(ValueId(old as u32), ValueId(parameters.len() as u32));
            }
        }
        let renamed = |value: ValueId| {
            if value.get() < shift {
                parameters.get(&value).copied().unwrap_or(value)
            } else {
                value
            }
        };
        rename_function(function, &renamed);
        for keep in [0, 1] {
            let mut kept = kept.iter();
            if keep == 0 {
                function.parameters.retain(|_| kept.next() == Some(&true));
            } else {
                function
                    .parameter_ownership
                    .retain(|_| kept.next() == Some(&true));
            }
        }
        renumber(function);
    }
    true
}

/// Turn what follows one call into a function that receives the call's result, and absorb the
/// callee with each of its returns continuing there. `absorbable` says which callees qualify.
///
/// The continuation starts as a tail call, so nothing deepens the stack, and the inliner takes it
/// back when it is small or has one caller left. Repeats until nothing qualifies or the program has
/// reached `limit` bindings.
pub(super) fn split_continuations(
    program: &mut Program,
    limit: usize,
    absorbable: &dyn Fn(&Program, &Function, FunctionId) -> bool,
) -> bool {
    let mut changed = false;
    for index in 0..program.functions.len() {
        if program_size(program) >= limit {
            break;
        }
        let function = &program.functions[index];
        if !is_acyclic(function) {
            continue;
        }
        let site = function.blocks.iter().enumerate().find_map(|(block, contents)| {
            contents.bindings.iter().enumerate().find_map(|(position, binding)| {
                let Operation::Call { function: target, .. } = &binding.operation else {
                    return None;
                };
                let last = position + 1 == contents.bindings.len();
                let tail = last
                    && matches!(contents.terminator, Terminator::Return { value } if value == binding.id);
                let callee = function_at(program, *target)?;
                (!tail
                    && callee.blocks.len() > 1
                    && is_acyclic(callee)
                    && absorbable(program, function, *target))
                .then_some((block, position))
            })
        });
        let Some((block, position)) = site else {
            continue;
        };
        if split_at(program, index, block, position).is_some() {
            changed = true;
        }
    }
    changed
}

fn split_at(program: &mut Program, index: usize, block: usize, position: usize) -> Option<()> {
    let mut function = program.functions[index].clone();
    let types = value_types(&function);
    let continuation = function.blocks[block].bindings.split_off(position + 1);
    let call = function.blocks[block].bindings.pop()?;
    let Operation::Call {
        function: target,
        args,
    } = &call.operation
    else {
        return None;
    };
    let callee = function_at(program, *target)?.clone();
    // The continuation: the rest of this block, then every block it leads to.
    let mut order = Vec::new();
    let mut pending: Vec<usize> = Vec::new();
    let next = |terminator: &Terminator| {
        terminator
            .successors()
            .into_iter()
            .flatten()
            .filter_map(BlockId::index)
            .collect::<Vec<_>>()
    };
    pending.extend(next(&function.blocks[block].terminator));
    while let Some(at) = pending.pop() {
        if at == block {
            return None;
        }
        if !order.contains(&at) {
            order.push(at);
            pending.extend(next(&function.blocks[at].terminator));
        }
    }
    order.sort_unstable();
    let mut blocks = vec![Block {
        id: BlockId(0),
        bindings: continuation,
        terminator: function.blocks[block].terminator.clone(),
    }];
    blocks.extend(order.iter().map(|at| function.blocks[*at].clone()));
    for (at, block) in blocks.iter_mut().enumerate() {
        block.id = BlockId(at as u32);
        retarget(&mut block.terminator, &|target: BlockId| {
            let place = target
                .index()
                .and_then(|target| order.iter().position(|at| *at == target));
            BlockId(place.map_or(u32::MAX, |place| place as u32 + 1))
        });
    }
    // Its free values, after the call's result.
    let made: BTreeSet<ValueId> = blocks
        .iter()
        .flat_map(|block| &block.bindings)
        .map(|binding| binding.id)
        .collect();
    let mut free = BTreeSet::new();
    for block in &blocks {
        free.extend(
            block
                .bindings
                .iter()
                .flat_map(|binding| binding.operation.reads()),
        );
        free.extend(block.terminator.reads().iter().copied());
    }
    free.remove(&call.id);
    let free: Vec<ValueId> = free
        .into_iter()
        .filter(|value| !made.contains(value))
        .collect();
    let mut parameters = vec![call.ty];
    for value in &free {
        parameters.push(*types.get(value)?);
    }
    let shift = parameters.len() as u32;
    let mut rename: BTreeMap<ValueId, ValueId> = made
        .iter()
        .map(|value| (*value, ValueId(value.get().saturating_add(shift))))
        .collect();
    rename.insert(call.id, ValueId(0));
    for (at, value) in free.iter().enumerate() {
        rename.insert(*value, ValueId(at as u32 + 1));
    }
    let renamed = |value: ValueId| rename.get(&value).copied().unwrap_or(value);
    for block in &mut blocks {
        for binding in &mut block.bindings {
            binding.id = renamed(binding.id);
            rename_operation(&mut binding.operation, &renamed);
        }
        rename_terminator(&mut block.terminator, &renamed);
    }
    let id = FunctionId(u32::try_from(program.functions.len()).ok()?);
    let mut join = Function {
        id,
        parameter_ownership: vec![ArgumentOwnership::Borrowed; parameters.len()],
        parameters,
        result: function.result,
        result_ownership: function.result_ownership,
        blocks,
    };
    renumber(&mut join);
    // The callee in place of the call, each return handing its value to the continuation.
    let mut next_value = next_value_id(&program.functions[index]);
    let mut body = super::optimize::instantiate(&callee, args, &mut next_value);
    let base = function.blocks.len() as u32;
    for (at, inlined) in body.iter_mut().enumerate() {
        retarget(&mut inlined.terminator, &|target: BlockId| {
            BlockId(base + target.get().saturating_sub(1))
        });
        if let Terminator::Return { value } = inlined.terminator {
            let result = ValueId(next_value);
            next_value = next_value.saturating_add(1);
            inlined.bindings.push(Binding {
                id: result,
                ty: function.result,
                operation: Operation::Call {
                    function: id,
                    args: std::iter::once(value).chain(free.iter().copied()).collect(),
                },
            });
            inlined.terminator = Terminator::Return { value: result };
        }
        inlined.id = BlockId(base + (at as u32).saturating_sub(1));
    }
    let entry = body.remove(0);
    function.blocks[block].bindings.extend(entry.bindings);
    function.blocks[block].terminator = entry.terminator;
    function.blocks.extend(body);
    fold_branches(&mut function);
    renumber(&mut function);
    program.functions[index] = function;
    program.functions.push(join);
    Some(())
}
