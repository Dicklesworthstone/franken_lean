//! Verdict-preserving FIR simplification before FLBC lowering (bead
//! `fln-golem-ordinary-loops-fbj6`).
//!
//! Ingress lowers a `match` through its matcher function, whose alternatives
//! arrive as closures, and recursion through a closure over the function
//! itself. Run as written, one step of `go (n + 1) acc => go n (acc + n)`
//! allocates four closures and executes eighteen instructions. The pin's
//! compiler never builds that shape: it inlines matchers before its IR exists
//! and calls a known function directly. These rewrites do the same to FIR:
//!
//! - a saturated `Apply` of a closure built in the same function, directly or
//!   through partial applications or projections from known constructors,
//!   becomes a direct `Call`;
//! - a call to a small function that is not recursive is replaced by the
//!   callee's body: in tail position for any callee shape, elsewhere when the
//!   callee is one block;
//! - a returned call followed only by unread work that runs no code moves
//!   after that work, so it becomes a tail call;
//! - a binding that only allocates and whose value nobody reads is dropped;
//! - a fixed-width integer turned into a number and back is that integer;
//! - repeated pure recursive calls on the same projected child share a result.
//!
//! Between rounds of these, the whole-program rewrites of [`loops`] take library loops apart: known
//! closure and tuple arguments, continuations of calls, unread parameters.
//!
//! Like the pin's LCNF `cse`, the last rewrite avoids duplicating recursion
//! after specialization. It is confined to closed, effect-free cycles. Other
//! evaluation counts, including repeated calls to diagnostic code, matter.
//!
//! A first call and every checked projection stay in their original order.
//! With fewer instructions and frames a program can finish under a step or
//! frame ceiling the unoptimized program exceeds.
//! FIR values are immutable; that an operation consumes an operand is its calling
//! convention. The input gives each such operand a copy of its own. The rewrites
//! see through those copies, so one value may stand for two, and every consumed
//! operand gets a fresh copy again before the result is validated.
//! A function without parameters is a constant: the VM runs it once and keeps its
//! value, so work is never absorbed out of one into a place that could repeat it.
//! A separate, bounded ownership rewrite then transfers arrays, strings and
//! constructors through internal calls and closures.
//! Fresh aliases preserve every caller read; FLBC's independent liveness pass
//! subsequently turns only last-use copies into moves. If that candidate does
//! not validate, the already-validated simplified program is retained.

use super::loops::{self, CallGraph};
use super::{
    Binding, Block, BlockId, ClosureTypeId, EffectClass, Function, FunctionId, IntrinsicDecl,
    Operation, Program, Terminator, ValidatedProgram, ValidationError, ValidationLimits, ValueId,
    ValueType, validate,
};
use crate::flbc::ArgumentOwnership;
use std::collections::{BTreeMap, BTreeSet};

/// Rewrite rounds per function. Each round exposes the next link of a
/// closure-passing chain (matcher, then alternative, then recursive call).
const ROUNDS: usize = 8;
/// Rounds over the whole program. Each takes one more function out of a loop's cycle or one more
/// layer off its state.
const PROGRAM_ROUNDS: usize = 16;
/// A callee is absorbed only when it is at most this large...
const INLINE_BINDINGS: usize = 48;
const INLINE_BLOCKS: usize = 8;
/// ...or, when this is its only call in the program, this large: the program does not grow...
const MERGE_BINDINGS: usize = 512;
const MERGE_BLOCKS: usize = 128;
/// ...only while the caller stays below this many bindings...
const CALLER_BINDINGS: usize = 1_024;
/// ...and at most this many times per function and round, never absorbing a
/// function twice into one block in a round, so recursion cannot unroll.
const ABSORPTIONS_PER_ROUND: usize = 16;
/// Maximum new SSA aliases in the whole ownership candidate. This pass cannot
/// grow an operand-heavy program without an independent, explicit bound.
const OWNERSHIP_ALIASES: usize = 65_536;

/// Something known about some values of a function. Values are numbered from zero with few gaps
/// while their function is rewritten, so this is an array.
pub(super) struct ValueMap<T> {
    slots: Vec<Option<T>>,
    len: usize,
}

impl<T> ValueMap<T> {
    pub(super) const fn new() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
        }
    }

    /// Room for every value `function` has now.
    pub(super) fn for_values_of(function: &Function) -> Self {
        let mut map = Self::new();
        map.slots
            .resize_with(next_value_id(function) as usize, || None);
        map
    }

    pub(super) const fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub(super) fn get(&self, value: ValueId) -> Option<&T> {
        self.slots.get(value.index()?)?.as_ref()
    }

    pub(super) fn contains(&self, value: ValueId) -> bool {
        self.get(value).is_some()
    }

    pub(super) fn insert(&mut self, value: ValueId, item: T) {
        let Some(index) = value.index() else {
            return;
        };
        if index >= self.slots.len() {
            self.slots.resize_with(index + 1, || None);
        }
        self.len += usize::from(self.slots[index].replace(item).is_none());
    }
}

impl<T> FromIterator<(ValueId, T)> for ValueMap<T> {
    fn from_iter<I: IntoIterator<Item = (ValueId, T)>>(items: I) -> Self {
        let mut map = Self::new();
        for (value, item) in items {
            map.insert(value, item);
        }
        map
    }
}

/// How often each function of the program has been rewritten.
pub(super) struct Versions(Vec<u32>);

impl Versions {
    /// The function at `index` is not what it was, or is new.
    pub(super) fn touch(&mut self, index: usize) {
        if index >= self.0.len() {
            self.0.resize(index + 1, 0);
        }
        self.0[index] = self.0[index].wrapping_add(1);
    }

    fn of(&self, index: usize) -> u32 {
        self.0.get(index).copied().unwrap_or_default()
    }
}

/// All that the function-local rewrites read of a callee: which version of it, how many calls the
/// caller holds if it holds them all, and whether it is recursive.
type Callee = (FunctionId, u32, Option<usize>, bool);

/// A function to which no local rewrite applied, as long as these stay what they were.
struct Settled {
    version: u32,
    callees: Vec<Callee>,
}

fn callees<'a>(
    function: &'a Function,
    versions: &'a Versions,
    recursive: &'a Cycles,
    graph: &'a CallGraph,
) -> impl Iterator<Item = Callee> + 'a {
    function
        .blocks
        .iter()
        .flat_map(|block| &block.bindings)
        .filter_map(move |binding| match &binding.operation {
            Operation::Call {
                function: target, ..
            }
            | Operation::Closure {
                function: target, ..
            } => Some((
                *target,
                target.index().map_or(0, |index| versions.of(index)),
                graph.only_called_from(*target, function.id),
                recursive.of(*target).is_some(),
            )),
            _ => None,
        })
}

/// Simplify every function of `program`, then validate the result.
pub fn optimize(
    program: &ValidatedProgram,
    limits: ValidationLimits,
) -> Result<ValidatedProgram, ValidationError> {
    let mut work = program.program.clone();
    release_operands(&mut work);
    let size_limit = loops::size_limit(&work);
    let mut versions = Versions(vec![0; work.functions.len()]);
    let mut settled = Vec::new();
    for _ in 0..PROGRAM_ROUNDS {
        let graph = CallGraph::of(&work);
        loops::retire_unreached(&mut work, &graph, &mut versions);
        // Absorbing copies a body, so it never adds a call-graph edge the program
        // lacked; the cycles found here are all the cycles this round will meet.
        let recursive = recursive_components(&work);
        let mut changed =
            simplify_functions(&mut work, &recursive, &graph, &mut versions, &mut settled);
        // Absorbing a last caller leaves its callee unreached, still calling others as they were.
        let graph = CallGraph::of(&work);
        loops::retire_unreached(&mut work, &graph, &mut versions);
        changed |= loops::unpack_arguments(&mut work, &graph, &mut versions);
        changed |= loops::drop_unread_parameters(&mut work, &graph, &mut versions);
        let recursive = recursive_components(&work);
        let graph = CallGraph::of(&work);
        changed |= loops::split_continuations(
            &mut work,
            size_limit,
            &mut versions,
            &|program, caller, target| {
                absorbable(program, &recursive, &graph, caller, target).is_some()
            },
        );
        if !changed {
            break;
        }
    }
    loops::remove_unreached(&mut work);
    let recursive = recursive_components(&work);
    share_recursive_results(&mut work, &recursive);
    if !protect_operands(&mut work, limits) {
        return Ok(program.clone());
    }
    let simplified = validate(work, limits)?;
    // A callback handed to an intrinsic keeps its published convention, and then every type in
    // it has to. Try the widest set of types first.
    let transferred = TRANSFERRED
        .iter()
        .find_map(|types| infer_ownership(&simplified, types, limits));
    Ok(transferred.unwrap_or(simplified))
}

/// The types whose parameters may become owned, widest set first.
const TRANSFERRED: [&[ValueType]; 3] = [
    &[
        ValueType::Array,
        ValueType::String,
        ValueType::Constructor,
        ValueType::Abi,
    ],
    &[ValueType::Array, ValueType::String],
    &[ValueType::Array],
];

/// The positions of the operands that `operation` consumes.
fn consumed_operands(program: &Program, operation: &Operation) -> Vec<usize> {
    let ownership: &[ArgumentOwnership] = match operation {
        Operation::Intrinsic { intrinsic, .. } => intrinsic
            .index()
            .and_then(|index| program.intrinsics.get(index))
            .map_or(&[], |declaration| &declaration.argument_ownership),
        Operation::Call { function, .. } => {
            function_at(program, *function).map_or(&[], |callee| &callee.parameter_ownership)
        }
        Operation::Closure {
            capture_ownership, ..
        } => capture_ownership,
        Operation::Apply {
            argument_ownership, ..
        } => argument_ownership,
        _ => &[],
    };
    (0..ownership.len())
        .filter(|position| ownership[*position].consumes())
        .collect()
}

fn operands_mut(operation: &mut Operation) -> &mut [ValueId] {
    match operation {
        Operation::Intrinsic { args, .. }
        | Operation::Call { args, .. }
        | Operation::Closure { captures: args, .. }
        | Operation::Apply { args, .. } => args,
        _ => &mut [],
    }
}

/// Pass each consumed operand itself rather than a copy made only to be consumed.
fn release_operands(program: &mut Program) {
    for index in 0..program.functions.len() {
        let function = &program.functions[index];
        let copies: ValueMap<ValueId> = function
            .blocks
            .iter()
            .flat_map(|block| &block.bindings)
            .filter_map(|binding| match binding.operation {
                Operation::Alias(source) => Some((binding.id, source)),
                _ => None,
            })
            .collect();
        if copies.is_empty() {
            continue;
        }
        let uses = uses_of(function);
        // Only the signatures of other functions are read meanwhile.
        let mut blocks = std::mem::take(&mut program.functions[index].blocks);
        for binding in blocks.iter_mut().flat_map(|block| &mut block.bindings) {
            let consumed = consumed_operands(program, &binding.operation);
            let operands = operands_mut(&mut binding.operation);
            for position in consumed {
                if let Some(operand) = operands.get_mut(position)
                    && let Some(source) = copies.get(*operand)
                    && operand.index().and_then(|index| uses.get(index)) == Some(&1)
                {
                    *operand = *source;
                }
            }
        }
        program.functions[index].blocks = blocks;
    }
}

/// How often each value of `function` is read.
fn uses_of(function: &Function) -> Vec<u32> {
    let mut uses = vec![0u32; next_value_id(function) as usize];
    let mut read = |value: ValueId| {
        if let Some(uses) = value.index().and_then(|index| uses.get_mut(index)) {
            *uses += 1;
        }
    };
    for block in &function.blocks {
        for binding in &block.bindings {
            binding.operation.reads().for_each(&mut read);
        }
        block.terminator.reads().iter().copied().for_each(&mut read);
    }
    uses
}

/// Give each consumed operand a copy of its own. FLBC's ownership pass turns the copy of a value
/// that is not read again into a move. `false` if the program would exceed its limits.
fn protect_operands(program: &mut Program, limits: ValidationLimits) -> bool {
    let limit = OWNERSHIP_ALIASES
        .min(limits.max_values)
        .min(limits.max_operations);
    let mut aliases = 0usize;
    for index in 0..program.functions.len() {
        let types = loops::value_types(&program.functions[index]);
        let mut next = next_value_id(&program.functions[index]);
        let mut touched = false;
        // Only the signatures of other functions are read meanwhile.
        let mut blocks = std::mem::take(&mut program.functions[index].blocks);
        for block in &mut blocks {
            let mut bindings = Vec::with_capacity(block.bindings.len());
            for mut binding in std::mem::take(&mut block.bindings) {
                for position in consumed_operands(program, &binding.operation) {
                    let Some(operand) = operands_mut(&mut binding.operation).get_mut(position)
                    else {
                        return false;
                    };
                    let Some(ty) = types.get(*operand) else {
                        return false;
                    };
                    aliases += 1;
                    if aliases > limit {
                        return false;
                    }
                    let source = std::mem::replace(operand, ValueId::new(next));
                    bindings.push(Binding {
                        id: ValueId::new(next),
                        ty: *ty,
                        operation: Operation::Alias(source),
                    });
                    next = next.saturating_add(1);
                    touched = true;
                }
                bindings.push(binding);
            }
            block.bindings = bindings;
        }
        program.functions[index].blocks = blocks;
        if touched {
            renumber(&mut program.functions[index]);
        }
    }
    true
}

/// The function-local rewrites, on every function until none applies. One whose last visit ended
/// that way is passed over while neither it nor anything these read of its callees changes.
fn simplify_functions(
    work: &mut Program,
    recursive: &Cycles,
    graph: &CallGraph,
    versions: &mut Versions,
    settled: &mut Vec<Option<Settled>>,
) -> bool {
    let mut any = false;
    settled.resize_with(work.functions.len(), || None);
    for (index, settled) in settled.iter_mut().enumerate() {
        let current = &work.functions[index];
        if settled.as_ref().is_some_and(|settled| {
            settled.version == versions.of(index)
                && callees(current, versions, recursive, graph).eq(settled.callees.iter().copied())
        }) {
            continue;
        }
        let mut function = current.clone();
        let mut touched = false;
        let mut finished = false;
        for _ in 0..ROUNDS {
            let mut changed = direct_calls(work, &mut function);
            changed |= inline_calls(work, recursive, graph, &mut function);
            changed |= join_conversions(work, &mut function);
            changed |= loops::forward_constructors(work, &mut function);
            changed |= loops::fold_branches(&mut function);
            changed |= expose_tail_calls(work, &mut function);
            changed |= drop_dead(work, &mut function);
            changed |= loops::sink_allocations(&mut function);
            touched |= changed;
            if !changed {
                finished = true;
                break;
            }
        }
        if touched {
            renumber(&mut function);
            work.functions[index] = function;
            versions.touch(index);
            any = true;
        }
        *settled = finished.then(|| Settled {
            version: versions.of(index),
            callees: callees(&work.functions[index], versions, recursive, graph).collect(),
        });
    }
    any
}

fn promoted(types: &[ValueType], ty: ValueType, ownership: ArgumentOwnership) -> bool {
    types.contains(&ty) && matches!(ownership, ArgumentOwnership::Borrowed)
}

/// Native callees retain their published ABI, including callback signatures.
/// Do not change a closure contract visible through an intrinsic, even through
/// another callable's parameter or result. Internal closure types may share
/// these ids, so conservatively retain the prior program in that case.
fn intrinsic_exposes_callable(program: &Program, types: &[ValueType]) -> bool {
    let mut pending: Vec<_> = program
        .intrinsics
        .iter()
        .flat_map(|intrinsic| intrinsic.arguments.iter().chain([&intrinsic.result]))
        .filter_map(|ty| match ty {
            ValueType::Closure(id) => Some(*id),
            _ => None,
        })
        .collect();
    let mut visited = BTreeSet::new();
    while let Some(id) = pending.pop() {
        if !visited.insert(id) {
            continue;
        }
        let Some(signature) = id
            .index()
            .and_then(|index| program.closure_types.get(index))
        else {
            return true;
        };
        if signature
            .parameters
            .iter()
            .copied()
            .zip(signature.parameter_ownership.iter().copied())
            .any(|(ty, mode)| promoted(types, ty, mode))
        {
            return true;
        }
        pending.extend(
            signature
                .parameters
                .iter()
                .chain([&signature.result])
                .filter_map(|ty| match ty {
                    ValueType::Closure(id) => Some(*id),
                    _ => None,
                }),
        );
    }
    false
}

/// Closure types, and the functions behind them, whose convention is already published.
///
/// A native object can hold callbacks: `IO.getStdout` answers a structure whose
/// fields are native closures with a fixed convention. Such a callback reaches the
/// program only by reading a field, so every closure type read that way keeps its
/// convention once an effectful intrinsic can hand out objects. So does every
/// function and closure type that shares a contract with one of them. Everything
/// else, loops above all, still learns to consume its arguments.
#[derive(Default)]
struct Published {
    closures: BTreeSet<ClosureTypeId>,
    functions: BTreeSet<FunctionId>,
}

impl Published {
    fn of(program: &Program) -> Self {
        let mut published = Self::default();
        let hands_out_objects = program.intrinsics.iter().any(|intrinsic| {
            matches!(intrinsic.effect, EffectClass::Io | EffectClass::Task)
                && matches!(
                    intrinsic.result,
                    ValueType::Constructor
                        | ValueType::Array
                        | ValueType::Ref
                        | ValueType::Thunk
                        | ValueType::Task
                        | ValueType::Closure(_)
                        | ValueType::Abi
                )
        });
        if !hands_out_objects {
            return published;
        }
        let bindings = || {
            program
                .functions
                .iter()
                .flat_map(|function| &function.blocks)
                .flat_map(|block| &block.bindings)
        };
        let mut pending: Vec<ClosureTypeId> = bindings()
            .filter(|binding| {
                matches!(
                    binding.operation,
                    Operation::Project { .. }
                        | Operation::ProjectObject { .. }
                        | Operation::Unbox { .. }
                        | Operation::Intrinsic { .. }
                )
            })
            .filter_map(|binding| closure_type(binding.ty))
            .collect();
        // Which closure types meet in one contract: a partial application and its
        // remainder, and every closure made from the same function.
        let mut remainders = Vec::new();
        let mut targets = Vec::new();
        for function in &program.functions {
            let types: BTreeMap<_, _> = function
                .parameters
                .iter()
                .enumerate()
                .map(|(index, ty)| (ValueId::new(index as u32), *ty))
                .chain(
                    function
                        .blocks
                        .iter()
                        .flat_map(|block| &block.bindings)
                        .map(|binding| (binding.id, binding.ty)),
                )
                .collect();
            for binding in function.blocks.iter().flat_map(|block| &block.bindings) {
                match &binding.operation {
                    Operation::Closure {
                        closure_type,
                        function,
                        ..
                    } => targets.push((*closure_type, *function)),
                    Operation::Apply { closure, .. } => {
                        if let Some(rest) = closure_type(binding.ty)
                            && let Some(whole) = types.get(closure).copied().and_then(closure_type)
                        {
                            remainders.push((whole, rest));
                        }
                    }
                    _ => {}
                }
            }
        }
        loop {
            while let Some(id) = pending.pop() {
                if !published.closures.insert(id) {
                    continue;
                }
                let signature = id
                    .index()
                    .and_then(|index| program.closure_types.get(index));
                pending.extend(signature.into_iter().flat_map(|signature| {
                    signature
                        .parameters
                        .iter()
                        .chain([&signature.result])
                        .filter_map(|ty| closure_type(*ty))
                }));
            }
            for (left, right) in &remainders {
                match (
                    published.closures.contains(left),
                    published.closures.contains(right),
                ) {
                    (true, false) => pending.push(*right),
                    (false, true) => pending.push(*left),
                    _ => {}
                }
            }
            for (id, function) in &targets {
                if published.closures.contains(id) {
                    published.functions.insert(*function);
                } else if published.functions.contains(function) {
                    pending.push(*id);
                }
            }
            if pending.is_empty() {
                // A function published in this last pass may be the target of a
                // closure type listed before it.
                let missed = targets.iter().any(|(id, function)| {
                    published.functions.contains(function) && !published.closures.contains(id)
                });
                if !missed {
                    return published;
                }
            }
        }
    }
}

const fn closure_type(ty: ValueType) -> Option<ClosureTypeId> {
    match ty {
        ValueType::Closure(id) => Some(id),
        _ => None,
    }
}

/// Infer an internal consuming convention for `types` without promising unique
/// ownership. A borrowed argument is a second reference held by the caller, so
/// a callee that updates one always copies it; an owned one can be updated in place.
/// Shared values remain shared: each newly consuming operand gets
/// its own SSA alias. Only the later independent FLBC ownership pass may
/// remove a retain, and only after proving the original has no remaining use.
fn infer_ownership(
    prior: &ValidatedProgram,
    types: &[ValueType],
    limits: ValidationLimits,
) -> Option<ValidatedProgram> {
    if intrinsic_exposes_callable(&prior.program, types) {
        return None;
    }
    let published = Published::of(&prior.program);
    let owned: Vec<Vec<bool>> = prior
        .program
        .functions
        .iter()
        .map(|function| {
            let open = !published.functions.contains(&function.id);
            function
                .parameters
                .iter()
                .copied()
                .zip(function.parameter_ownership.iter().copied())
                .map(|(ty, mode)| open && promoted(types, ty, mode))
                .collect()
        })
        .collect();
    if !owned.iter().flatten().any(|changed| *changed) {
        return None;
    }
    let mut work = prior.program.clone();
    for (index, signature) in work.closure_types.iter_mut().enumerate() {
        let id = ClosureTypeId::new(u32::try_from(index).ok()?);
        if published.closures.contains(&id) {
            continue;
        }
        for (ty, mode) in signature
            .parameters
            .iter()
            .zip(&mut signature.parameter_ownership)
        {
            if promoted(types, *ty, *mode) {
                *mode = ArgumentOwnership::Owned;
            }
        }
    }
    // A program may already contain distinct Borrowed/Owned signatures with
    // the same types. Promoting them can merge or reorder canonical rows.
    // Preserve that program rather than changing closure identities or
    // weakening the canonical-table validator in this bounded pass.
    super::validate_closure_types(&work.closure_types).ok()?;
    let alias_limit = OWNERSHIP_ALIASES
        .min(limits.max_values)
        .min(limits.max_operations);
    let mut aliases = 0usize;
    for (function, changed_parameters) in work.functions.iter_mut().zip(&owned) {
        let value_types: BTreeMap<_, _> = function
            .parameters
            .iter()
            .enumerate()
            .map(|(index, ty)| (ValueId::new(index as u32), *ty))
            .chain(
                function
                    .blocks
                    .iter()
                    .flat_map(|block| &block.bindings)
                    .map(|binding| (binding.id, binding.ty)),
            )
            .collect();
        let mut next = u32::try_from(
            function
                .parameters
                .len()
                .checked_add(binding_count(function))?,
        )
        .ok()?;
        for (changed, mode) in changed_parameters
            .iter()
            .zip(&mut function.parameter_ownership)
        {
            if *changed {
                *mode = ArgumentOwnership::Owned;
            }
        }
        for block in &mut function.blocks {
            let mut bindings = Vec::new();
            for mut binding in std::mem::take(&mut block.bindings) {
                let keeps_contract = match &binding.operation {
                    Operation::Closure { closure_type, .. } => {
                        published.closures.contains(closure_type)
                    }
                    Operation::Apply { closure, .. } => value_types
                        .get(closure)
                        .copied()
                        .and_then(closure_type)
                        .is_some_and(|id| published.closures.contains(&id)),
                    _ => false,
                };
                let operands: Vec<_> = match &binding.operation {
                    _ if keeps_contract => Vec::new(),
                    Operation::Call { function, args } => args
                        .iter()
                        .copied()
                        .zip(owned.get(function.index()?)?.iter().copied())
                        .enumerate()
                        .filter_map(|(index, (value, changed))| changed.then_some((index, value)))
                        .collect(),
                    Operation::Closure {
                        captures,
                        capture_ownership,
                        ..
                    }
                    | Operation::Apply {
                        args: captures,
                        argument_ownership: capture_ownership,
                        ..
                    } => captures
                        .iter()
                        .copied()
                        .zip(capture_ownership.iter().copied())
                        .enumerate()
                        .filter_map(|(index, (value, mode))| {
                            value_types
                                .get(&value)
                                .is_some_and(|ty| promoted(types, *ty, mode))
                                .then_some((index, value))
                        })
                        .collect(),
                    _ => Vec::new(),
                };
                for (index, source) in operands {
                    aliases = aliases.checked_add(1)?;
                    if aliases > alias_limit {
                        return None;
                    }
                    let id = ValueId::new(next);
                    next = next.checked_add(1)?;
                    bindings.push(Binding {
                        id,
                        ty: *value_types.get(&source)?,
                        operation: Operation::Alias(source),
                    });
                    match &mut binding.operation {
                        Operation::Call { args, .. } => args[index] = id,
                        Operation::Closure {
                            captures,
                            capture_ownership,
                            ..
                        }
                        | Operation::Apply {
                            args: captures,
                            argument_ownership: capture_ownership,
                            ..
                        } => {
                            captures[index] = id;
                            capture_ownership[index] = ArgumentOwnership::Owned;
                        }
                        _ => unreachable!("only calls, captures and applications acquire aliases"),
                    }
                }
                bindings.push(binding);
            }
            block.bindings = bindings;
        }
        renumber(function);
    }
    // This independently checks types and each partial/overapplied callable's
    // complete ownership telescope. FLBC lowering additionally validates
    // definite initialization after consuming operands.
    validate(work, limits).ok()
}

const fn plain(ownership: ArgumentOwnership) -> bool {
    !ownership.consumes()
}

pub(super) fn function_at(program: &Program, id: FunctionId) -> Option<&Function> {
    id.index().and_then(|index| program.functions.get(index))
}

/// No caller hands `function` a reference of its own.
pub(super) fn borrows_parameters(function: &Function) -> bool {
    function.parameter_ownership.iter().copied().all(plain)
}

/// No operand of `function`, and no parameter, is ever consumed.
fn function_is_plain(program: &Program, function: &Function) -> bool {
    function.parameter_ownership.iter().copied().all(plain)
        && function
            .blocks
            .iter()
            .flat_map(|block| &block.bindings)
            .all(|binding| match &binding.operation {
                Operation::Intrinsic { intrinsic, .. } => intrinsic
                    .index()
                    .and_then(|index| program.intrinsics.get(index))
                    .is_some_and(|declaration| {
                        declaration.argument_ownership.iter().copied().all(plain)
                    }),
                Operation::Call { function, .. } => function_at(program, *function)
                    .is_some_and(|callee| callee.parameter_ownership.iter().copied().all(plain)),
                Operation::Closure {
                    capture_ownership, ..
                } => capture_ownership.iter().copied().all(plain),
                Operation::Apply {
                    argument_ownership, ..
                } => argument_ownership.iter().copied().all(plain),
                _ => true,
            })
}

pub(super) fn binding_count(function: &Function) -> usize {
    function
        .blocks
        .iter()
        .map(|block| block.bindings.len())
        .sum()
}

/// A closure value whose target and leading arguments are known statically:
/// a `Closure` binding, a projection carrying one, or a partial application.
#[derive(Clone)]
pub(super) struct KnownCallable {
    pub(super) target: FunctionId,
    pub(super) prefix: Vec<ValueId>,
}

pub(super) fn known_callables(program: &Program, function: &Function) -> ValueMap<KnownCallable> {
    let mut known = ValueMap::new();
    let bindings = || function.blocks.iter().flat_map(|block| &block.bindings);
    if !bindings().any(|binding| matches!(binding.operation, Operation::Closure { .. })) {
        return known;
    }
    let candidates: Vec<&Binding> = bindings()
        .filter(|binding| match binding.operation {
            Operation::Closure { .. } | Operation::Apply { .. } => true,
            Operation::Project { .. } => matches!(binding.ty, ValueType::Closure(_)),
            _ => false,
        })
        .collect();
    let constructors: ValueMap<_> = bindings()
        .filter_map(|binding| match &binding.operation {
            Operation::Ctor {
                constructor,
                fields,
            } => Some((binding.id, (*constructor, fields))),
            _ => None,
        })
        .collect();
    // Bindings may sit in table order after their uses' blocks, so iterate
    // until the map stops growing; each pass adds at least one entry or ends.
    loop {
        let mut grew = false;
        for binding in &candidates {
            if known.contains(binding.id) {
                continue;
            }
            let entry = match &binding.operation {
                Operation::Closure {
                    function: target,
                    captures,
                    ..
                } => Some(KnownCallable {
                    target: *target,
                    prefix: captures.clone(),
                }),
                // A typeclass method is often projected from a dictionary
                // just built by an inlined instance. Only follow the exact
                // constructor and slot. The checked projection itself stays.
                Operation::Project { projection, value }
                    if matches!(binding.ty, ValueType::Closure(_)) =>
                {
                    constructors.get(*value).and_then(|(constructor, fields)| {
                        let slot = program.projections.get(projection.index()?)?;
                        if slot.constructor != *constructor {
                            return None;
                        }
                        known.get(*fields.get(usize::from(slot.field))?).cloned()
                    })
                }
                Operation::Apply { closure, args, .. } => {
                    known.get(*closure).and_then(|inner: &KnownCallable| {
                        let arity = function_at(program, inner.target)?.parameters.len();
                        let prefix: Vec<ValueId> =
                            inner.prefix.iter().chain(args).copied().collect();
                        (prefix.len() < arity).then_some(KnownCallable {
                            target: inner.target,
                            prefix,
                        })
                    })
                }
                _ => None,
            };
            if let Some(entry) = entry {
                known.insert(binding.id, entry);
                grew = true;
            }
        }
        if !grew {
            return known;
        }
    }
}

/// A saturated `Apply` of a known callable becomes the direct `Call` it
/// performs: same target, same arguments, same result contract (FIR validation
/// binds a closure signature to its target's parameters and result). One with
/// more arguments than the target takes becomes that call and an `Apply` of the
/// closure it returns to the rest, which is what the application rule does.
fn direct_calls(program: &Program, function: &mut Function) -> bool {
    let known = known_callables(program, function);
    if known.is_empty() {
        return false;
    }
    let mut next = next_value_id(function);
    let mut changed = false;
    for block in &mut function.blocks {
        let mut position = 0;
        while position < block.bindings.len() {
            let binding = &mut block.bindings[position];
            position += 1;
            let Operation::Apply {
                closure,
                args,
                argument_ownership,
                result_ownership,
            } = &binding.operation
            else {
                continue;
            };
            let Some(callable) = known.get(*closure) else {
                continue;
            };
            let Some(callee) = function_at(program, callable.target) else {
                continue;
            };
            let Some(taken) = callee.parameters.len().checked_sub(callable.prefix.len()) else {
                continue;
            };
            if taken > args.len() {
                continue;
            }
            let call = Operation::Call {
                function: callable.target,
                args: callable
                    .prefix
                    .iter()
                    .chain(&args[..taken])
                    .copied()
                    .collect(),
            };
            if taken == args.len() {
                binding.operation = call;
            } else if matches!(callee.result, ValueType::Closure(_)) {
                let returned = ValueId::new(next);
                next = next.saturating_add(1);
                binding.operation = Operation::Apply {
                    closure: returned,
                    args: args[taken..].to_vec(),
                    argument_ownership: argument_ownership[taken..].to_vec(),
                    result_ownership: *result_ownership,
                };
                let first = Binding {
                    id: returned,
                    ty: callee.result,
                    operation: call,
                };
                block.bindings.insert(position - 1, first);
                position += 1;
            } else {
                continue;
            }
            changed = true;
        }
    }
    changed
}

/// The callee body, with parameters replaced by `args` and every binding given
/// a fresh id from `next_value`. Block ids are left as the callee's own.
pub(super) fn instantiate(callee: &Function, args: &[ValueId], next_value: &mut u32) -> Vec<Block> {
    let mut map = ValueMap::for_values_of(callee);
    for (index, arg) in args.iter().enumerate() {
        if let Ok(raw) = u32::try_from(index) {
            map.insert(ValueId::new(raw), *arg);
        }
    }
    for binding in callee.blocks.iter().flat_map(|block| &block.bindings) {
        map.insert(binding.id, ValueId::new(*next_value));
        *next_value = next_value.saturating_add(1);
    }
    let rename = |value: ValueId| map.get(value).copied().unwrap_or(value);
    callee
        .blocks
        .iter()
        .map(|block| {
            let mut block = block.clone();
            for binding in &mut block.bindings {
                binding.id = rename(binding.id);
                rename_operation(&mut binding.operation, &rename);
            }
            rename_terminator(&mut block.terminator, &rename);
            block
        })
        .collect()
}

/// Which cycle of calls each function of a program is on, if any.
pub(super) struct Cycles(Vec<Option<usize>>);

impl Cycles {
    pub(super) fn of(&self, function: FunctionId) -> Option<usize> {
        self.0.get(function.index()?).copied().flatten()
    }
}

/// Functions on a cycle of direct calls and closure constructions. Absorbing
/// one would unroll its recursion into the caller; it is called instead.
pub(super) fn recursive_components(program: &Program) -> Cycles {
    let edges: Vec<Vec<usize>> = program
        .functions
        .iter()
        .map(|function| {
            let mut targets: Vec<usize> = function
                .blocks
                .iter()
                .flat_map(|block| &block.bindings)
                .filter_map(|binding| match &binding.operation {
                    Operation::Call { function, .. } | Operation::Closure { function, .. } => {
                        function.index()
                    }
                    _ => None,
                })
                .filter(|target| *target < program.functions.len())
                .collect();
            targets.sort_unstable();
            targets.dedup();
            targets
        })
        .collect();
    // Iterative Tarjan: a node is recursive when its component has two nodes
    // or it has an edge to itself.
    let count = edges.len();
    let mut index_of = vec![usize::MAX; count];
    let mut low = vec![0usize; count];
    let mut on_stack = vec![false; count];
    let mut stack = Vec::new();
    let mut next_index = 0usize;
    let mut recursive = vec![None; count];
    for root in 0..count {
        if index_of[root] != usize::MAX {
            continue;
        }
        let mut frames: Vec<(usize, usize)> = vec![(root, 0)];
        index_of[root] = next_index;
        low[root] = next_index;
        next_index += 1;
        stack.push(root);
        on_stack[root] = true;
        while let Some(&mut (node, ref mut edge)) = frames.last_mut() {
            if let Some(&target) = edges[node].get(*edge) {
                *edge += 1;
                if index_of[target] == usize::MAX {
                    index_of[target] = next_index;
                    low[target] = next_index;
                    next_index += 1;
                    stack.push(target);
                    on_stack[target] = true;
                    frames.push((target, 0));
                } else if on_stack[target] {
                    low[node] = low[node].min(index_of[target]);
                }
                continue;
            }
            frames.pop();
            if let Some(&(parent, _)) = frames.last() {
                low[parent] = low[parent].min(low[node]);
            }
            if low[node] == index_of[node] {
                let mut component = Vec::new();
                while let Some(member) = stack.pop() {
                    on_stack[member] = false;
                    component.push(member);
                    if member == node {
                        break;
                    }
                }
                let cyclic = component.len() > 1 || edges[node].contains(&node);
                if cyclic {
                    for member in component {
                        recursive[member] = Some(node);
                    }
                }
            }
        }
    }
    Cycles(recursive)
}

fn absorbable<'a>(
    program: &'a Program,
    recursive: &Cycles,
    graph: &CallGraph,
    caller: &Function,
    target: FunctionId,
) -> Option<&'a Function> {
    let merging = graph.only_called_from(target, caller.id);
    if target == caller.id || (merging.is_none() && recursive.of(target).is_some()) {
        return None;
    }
    let (blocks, bindings) = if merging == Some(1) {
        (MERGE_BLOCKS, MERGE_BINDINGS)
    } else {
        (INLINE_BLOCKS, INLINE_BINDINGS)
    };
    let callee = function_at(program, target)?;
    // The entry runs once, and without loops: a call in it happens at most once.
    let once = caller.id == program.entry && merging == Some(1);
    (callee.blocks.len() <= blocks
        && binding_count(callee) <= bindings
        && (once || !callee.parameters.is_empty() || repeatable(callee)))
    .then_some(callee)
}

/// Whether to build the value of this parameterless function anew at each use. A callable, or a
/// record of callables such as an instance, is worth more in view of its caller, where calls
/// through it become direct, than as one shared value.
fn repeatable(constant: &Function) -> bool {
    let bindings = || constant.blocks.iter().flat_map(|block| &block.bindings);
    matches!(constant.result, ValueType::Closure(_))
        || (bindings().all(|binding| {
            matches!(
                binding.operation,
                Operation::Unit
                    | Operation::Bool(_)
                    | Operation::Nat(_)
                    | Operation::String(_)
                    | Operation::Alias(_)
                    | Operation::Box(_)
                    | Operation::Unbox { .. }
                    | Operation::Ctor { .. }
                    | Operation::Closure { .. }
                    | Operation::Project { .. }
            )
        }) && (bindings().count() <= 2
            || bindings().any(|binding| matches!(binding.operation, Operation::Closure { .. }))))
}

pub(super) fn next_value_id(function: &Function) -> u32 {
    let parameters = u32::try_from(function.parameters.len()).unwrap_or(u32::MAX);
    function
        .blocks
        .iter()
        .flat_map(|block| &block.bindings)
        .map(|binding| binding.id.get().saturating_add(1))
        .max()
        .unwrap_or(0)
        .max(parameters)
}

fn targets_entry(blocks: &[Block]) -> bool {
    blocks.iter().any(|block| match block.terminator {
        Terminator::Jump { target } => target.get() == 0,
        Terminator::BranchZero { zero, nonzero, .. } => zero.get() == 0 || nonzero.get() == 0,
        Terminator::Return { .. } | Terminator::Panic { .. } => false,
    })
}

/// Replace one call per block by the callee's body: a tail call by any small
/// callee, any other call by a single-block callee ending in `Return`.
fn inline_calls(
    program: &Program,
    recursive: &Cycles,
    graph: &CallGraph,
    function: &mut Function,
) -> bool {
    let mut changed = false;
    let mut size = binding_count(function);
    let mut block_index = 0;
    let mut absorptions = 0;
    let mut absorbed: BTreeSet<(usize, FunctionId)> = BTreeSet::new();
    while block_index < function.blocks.len() {
        if size >= CALLER_BINDINGS || absorptions >= ABSORPTIONS_PER_ROUND {
            break;
        }
        let block = &function.blocks[block_index];
        let tail = match (block.bindings.last(), &block.terminator) {
            (Some(binding), Terminator::Return { value }) if *value == binding.id => {
                Some(binding.id)
            }
            _ => None,
        };
        let candidate = block
            .bindings
            .iter()
            .enumerate()
            .find_map(|(position, binding)| {
                let Operation::Call {
                    function: target,
                    args,
                } = &binding.operation
                else {
                    return None;
                };
                if absorbed.contains(&(block_index, *target)) {
                    return None;
                }
                let callee = absorbable(program, recursive, graph, function, *target)?;
                let in_tail = tail == Some(binding.id)
                    && callee.result == function.result
                    && callee.result_ownership == function.result_ownership;
                let single = callee.blocks.len() == 1
                    && matches!(callee.blocks[0].terminator, Terminator::Return { .. });
                // Validated FIR never targets an entry block; refuse rather than
                // misplace one should that ever change.
                ((in_tail || single) && !targets_entry(&callee.blocks))
                    .then(|| (position, args.clone(), callee, in_tail))
            });
        let Some((position, args, callee, in_tail)) = candidate else {
            block_index += 1;
            continue;
        };
        let Ok(base) = u32::try_from(function.blocks.len()) else {
            break;
        };
        absorbed.insert((block_index, callee.id));
        absorptions += 1;
        let mut next_value = next_value_id(function);
        let mut body = instantiate(callee, &args, &mut next_value);
        let entry = body.remove(0);
        let returned = match entry.terminator {
            Terminator::Return { value } => Some(value),
            _ => None,
        };
        if !in_tail && returned.is_none() {
            block_index += 1;
            continue;
        }
        let caller = &mut function.blocks[block_index];
        let call = caller.bindings.remove(position);
        let rest = caller.bindings.split_off(position);
        caller.bindings.extend(entry.bindings);
        if in_tail {
            // The call was the block's last binding, so `rest` is empty. The
            // callee's entry continues this block and its other blocks follow
            // the caller's; FIR gives an entry block no predecessors, so no
            // callee edge needs the entry as a separate block.
            let offset = |target: BlockId| BlockId::new(base + target.get().saturating_sub(1));
            let mut terminator = entry.terminator;
            retarget(&mut terminator, &offset);
            caller.terminator = terminator;
            for (index, mut block) in body.into_iter().enumerate() {
                retarget(&mut block.terminator, &offset);
                block.id = BlockId::new(base + u32::try_from(index).unwrap_or(u32::MAX));
                function.blocks.push(block);
            }
        } else if let Some(value) = returned {
            caller.bindings.extend(rest);
            let rename = |id: ValueId| if id == call.id { value } else { id };
            rename_function(function, &rename);
        }
        changed = true;
        size = binding_count(function);
        // Revisit this block: the absorbed body may itself end in a call.
    }
    changed
}

/// Pure `Nat` primitives that run no code and are total on `Nat`.
const MOVABLE_INTRINSICS: [&str; 8] = [
    "extern:Nat.add",
    "extern:Nat.beq",
    "extern:Nat.ble",
    "extern:Nat.decEq",
    "extern:Nat.decLe",
    "extern:Nat.decLt",
    "extern:Nat.pred",
    "extern:Nat.sub",
];

/// Whether `operation` runs no code and touches nothing but its operands, so
/// it may run before a call instead of after it.
fn movable(program: &Program, operation: &Operation) -> bool {
    match operation {
        Operation::Unit
        | Operation::Bool(_)
        | Operation::Nat(_)
        | Operation::NatBig(_)
        | Operation::String(_)
        | Operation::Alias(_)
        | Operation::Box(_)
        | Operation::Unbox { .. }
        | Operation::Ctor { .. }
        | Operation::CtorTest { .. }
        | Operation::CtorLayoutTest { .. }
        | Operation::CtorShapeTest { .. }
        | Operation::ScalarTagTest { .. }
        | Operation::Array { .. }
        | Operation::Closure { .. } => true,
        Operation::Intrinsic { intrinsic, .. } => intrinsic
            .index()
            .and_then(|index| program.intrinsics.get(index))
            .is_some_and(|declaration| {
                declaration.effect == EffectClass::Pure
                    && MOVABLE_INTRINSICS.contains(&declaration.row.as_str())
            }),
        _ => false,
    }
}

/// Specialization can turn two reads of an induction hypothesis into two
/// recursive calls on separately projected copies of the same child. Check
/// the entire cycle after inlining, including the match alternatives. A call
/// outside it, a checkpoint, an unknown intrinsic or an indirect call anywhere
/// in the cycle disqualifies all its members. A successful first call therefore
/// determines the result of the second, even if a different input could panic.
fn share_recursive_results(program: &mut Program, recursive: &Cycles) {
    let mut excluded = BTreeSet::new();
    for function in &program.functions {
        let Some(component) = recursive.of(function.id) else {
            continue;
        };
        if !function_is_plain(program, function)
            || !function
                .blocks
                .iter()
                .flat_map(|block| &block.bindings)
                .all(|binding| match &binding.operation {
                    Operation::Call { function, .. } => recursive.of(*function) == Some(component),
                    Operation::Project { .. } => true,
                    operation => movable(program, operation),
                })
        {
            excluded.insert(component);
        }
    }
    for function in &mut program.functions {
        if recursive
            .of(function.id)
            .is_none_or(|id| excluded.contains(&id))
        {
            continue;
        }
        for block in &mut function.blocks {
            // Only compare values defined earlier in this block. Keep both
            // checked reads and use an alias so ownership lowering sees both
            // uses, including heap-allocated natural results.
            let mut fields = BTreeMap::new();
            let mut children = BTreeMap::new();
            let mut results = BTreeMap::new();
            for binding in &mut block.bindings {
                match &binding.operation {
                    Operation::Project { projection, value } => {
                        let first = *fields.entry((*projection, *value)).or_insert(binding.id);
                        children.insert(binding.id, first);
                    }
                    Operation::Call { function, args }
                        if matches!(binding.ty, ValueType::Nat | ValueType::Bool)
                            && args.iter().any(|arg| children.contains_key(arg)) =>
                    {
                        let inputs: Vec<_> = args
                            .iter()
                            .map(|arg| children.get(arg).unwrap_or(arg))
                            .copied()
                            .collect();
                        let first = *results.entry((*function, inputs)).or_insert(binding.id);
                        if first != binding.id {
                            binding.operation = Operation::Alias(first);
                        }
                    }
                    _ => {}
                }
            }
        }
    }
}

/// A call whose value its block returns, followed only by unread work that
/// runs no code and reads nothing the call produced, moves after that work:
/// the call then ends its block and lowers to a tail call. The work still runs,
/// once, in the same block, so every evaluation count stays as written.
///
/// Ingress leaves exactly this shape in every structural `succ` case, where the
/// rebuilt `k + 1` follows the recursive call; it is what kept such a loop one
/// frame deeper per iteration. The one ordering change: a `Nat.add` whose
/// magnitude check fails now stops before the call rather than after it,
/// which differs only when that call itself panics or stops first.
fn expose_tail_calls(program: &Program, function: &mut Function) -> bool {
    let mut changed = false;
    for block in &mut function.blocks {
        let Terminator::Return { value } = block.terminator else {
            continue;
        };
        let Some(position) = block
            .bindings
            .iter()
            .position(|binding| binding.id == value)
        else {
            continue;
        };
        if position + 1 == block.bindings.len()
            || !matches!(
                block.bindings[position].operation,
                Operation::Call { .. } | Operation::Apply { .. }
            )
        {
            continue;
        }
        // A returning block has no successors, so its trailing values can be
        // read only by one another; none may read the call's.
        let trailing_is_movable = block.bindings[position + 1..].iter().all(|binding| {
            movable(program, &binding.operation)
                && binding.operation.reads().all(|read| read != value)
        });
        if trailing_is_movable {
            let call = block.bindings.remove(position);
            block.bindings.push(call);
            changed = true;
        }
    }
    changed
}

/// One conversion between fixed-width integers and numbers: its row, the integer type it is
/// about, and its operand.
fn conversion<'a>(
    program: &'a Program,
    operation: &Operation,
) -> Option<(&'a IntrinsicDecl, &'a str, &'a str, ValueId)> {
    let Operation::Intrinsic { intrinsic, args } = operation else {
        return None;
    };
    let ([operand], Some(declaration)) = (
        args.as_slice(),
        intrinsic
            .index()
            .and_then(|index| program.intrinsics.get(index)),
    ) else {
        return None;
    };
    let (family, member) = declaration.row.strip_prefix("extern:")?.split_once('.')?;
    let known = matches!(family, "UInt8" | "UInt16" | "UInt32" | "UInt64" | "USize");
    (known && declaration.effect == EffectClass::Pure).then_some((
        declaration,
        family,
        member,
        *operand,
    ))
}

/// Whether `operation` reads the number of a fixed-width integer, which always has one.
fn reads_a_word(program: &Program, operation: &Operation) -> bool {
    conversion(program, operation).is_some_and(|(_, _, member, _)| member == "toNat")
}

/// The number of a fixed-width integer made into an integer of the same type is that integer.
/// `toString` on a `Nat` ends in `USize.repr (USize.ofBitVec (USize.toNat n))`.
fn join_conversions(program: &Program, function: &mut Function) -> bool {
    let mut words: ValueMap<(&IntrinsicDecl, ValueId)> = ValueMap::new();
    let mut changed = false;
    for binding in function
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.bindings)
    {
        if let Operation::Alias(source) = binding.operation {
            if let Some(known) = words.get(source).copied() {
                words.insert(binding.id, known);
            }
            continue;
        }
        let Some((declaration, family, member, operand)) = conversion(program, &binding.operation)
        else {
            continue;
        };
        match member {
            "toNat" => words.insert(binding.id, (declaration, operand)),
            "ofBitVec" | "ofNat" | "ofNatLT" => {
                if let Some((reading, word)) = words.get(operand)
                    && reading
                        .row
                        .strip_prefix("extern:")
                        .and_then(|row| row.split_once('.'))
                        == Some((family, "toNat"))
                    && reading.arguments.as_slice() == [declaration.result]
                {
                    binding.operation = Operation::Alias(*word);
                    changed = true;
                }
            }
            _ => {}
        }
    }
    changed
}

/// Drop bindings that run no code, cannot fail, and are never read: literals,
/// copies, aggregates and closures only allocate, and so does a partial
/// application of a known closure; the number of a fixed-width integer is a copy
/// in another form. Every call, other intrinsic, projection,
/// checkpoint and any other `Apply` stays, even when unread: each is work the
/// program as written performs, and the engine's evaluation-count tests hold
/// it to performing it.
fn drop_dead(program: &Program, function: &mut Function) -> bool {
    let mut uses = uses_of(function);
    let mut dead = vec![false; uses.len()];
    let mut changed = false;
    let mut partial = None;
    loop {
        let mut removed = false;
        let bindings = function.blocks.iter().rev();
        for binding in bindings.flat_map(|block| block.bindings.iter().rev()) {
            let Some(index) = binding.id.index() else {
                continue;
            };
            if uses[index] != 0 || dead[index] {
                continue;
            }
            let droppable = match &binding.operation {
                Operation::Unit
                | Operation::Bool(_)
                | Operation::Nat(_)
                | Operation::NatBig(_)
                | Operation::String(_)
                | Operation::Alias(_)
                | Operation::Box(_)
                | Operation::Unbox { .. }
                | Operation::Ctor { .. }
                | Operation::CtorTest { .. }
                | Operation::CtorLayoutTest { .. }
                | Operation::CtorShapeTest { .. }
                | Operation::ScalarTagTest { .. }
                | Operation::Array { .. }
                | Operation::Closure { .. } => true,
                // `known_callables` admits an `Apply` only when it supplies fewer arguments than
                // its known target takes: it allocates and runs nothing.
                Operation::Apply { .. } => partial
                    .get_or_insert_with(|| known_callables(program, function))
                    .contains(binding.id),
                operation => reads_a_word(program, operation),
            };
            if droppable {
                dead[index] = true;
                removed = true;
                for value in binding.operation.reads() {
                    if let Some(uses) = value.index().and_then(|index| uses.get_mut(index)) {
                        *uses -= 1;
                    }
                }
            }
        }
        if !removed {
            break;
        }
        changed = true;
    }
    if changed {
        for block in &mut function.blocks {
            block
                .bindings
                .retain(|binding| !binding.id.index().is_some_and(|index| dead[index]));
        }
    }
    changed
}

pub(super) fn rename_operation(operation: &mut Operation, rename: &impl Fn(ValueId) -> ValueId) {
    match operation {
        Operation::Unit
        | Operation::Bool(_)
        | Operation::Nat(_)
        | Operation::NatBig(_)
        | Operation::String(_)
        | Operation::CheckSystem { .. } => {}
        Operation::Alias(value)
        | Operation::Box(value)
        | Operation::Unbox { value, .. }
        | Operation::CtorTest { value, .. }
        | Operation::CtorLayoutTest { value, .. }
        | Operation::CtorShapeTest { value, .. }
        | Operation::ScalarTagTest { value, .. }
        | Operation::Project { value, .. }
        | Operation::ProjectObject { value, .. }
        | Operation::ProjectScalar { value, .. }
        | Operation::CheckSystemValue { module_name: value } => *value = rename(*value),
        Operation::Ctor { fields: values, .. }
        | Operation::Array { items: values }
        | Operation::Intrinsic { args: values, .. }
        | Operation::Call { args: values, .. }
        | Operation::Closure {
            captures: values, ..
        } => {
            for value in values {
                *value = rename(*value);
            }
        }
        Operation::CtorPacked {
            fields, scalars, ..
        } => {
            for value in fields {
                *value = rename(*value);
            }
            for scalar in scalars {
                scalar.value = rename(scalar.value);
            }
        }
        Operation::Apply { closure, args, .. } => {
            *closure = rename(*closure);
            for value in args {
                *value = rename(*value);
            }
        }
    }
}

pub(super) fn rename_terminator(terminator: &mut Terminator, rename: &impl Fn(ValueId) -> ValueId) {
    match terminator {
        Terminator::Jump { .. } => {}
        Terminator::BranchZero { condition, .. } => *condition = rename(*condition),
        Terminator::Return { value } | Terminator::Panic { message: value } => {
            *value = rename(*value);
        }
    }
}

pub(super) fn retarget(terminator: &mut Terminator, offset: &impl Fn(BlockId) -> BlockId) {
    match terminator {
        Terminator::Jump { target } => *target = offset(*target),
        Terminator::BranchZero { zero, nonzero, .. } => {
            *zero = offset(*zero);
            *nonzero = offset(*nonzero);
        }
        Terminator::Return { .. } | Terminator::Panic { .. } => {}
    }
}

pub(super) fn rename_function(function: &mut Function, rename: &impl Fn(ValueId) -> ValueId) {
    for block in &mut function.blocks {
        for binding in &mut block.bindings {
            rename_operation(&mut binding.operation, rename);
        }
        rename_terminator(&mut block.terminator, rename);
    }
}

/// Restore canonical numbering: parameters first, then bindings in
/// block-table order; blocks keep their table positions.
pub(super) fn renumber(function: &mut Function) {
    let mut map = ValueMap::for_values_of(function);
    let mut next = u32::try_from(function.parameters.len()).unwrap_or(u32::MAX);
    let mut renamed = false;
    for binding in function
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.bindings)
    {
        let id = ValueId::new(next);
        renamed |= binding.id != id;
        map.insert(binding.id, id);
        binding.id = id;
        next = next.saturating_add(1);
    }
    if renamed {
        let rename = |value: ValueId| map.get(value).copied().unwrap_or(value);
        rename_function(function, &rename);
    }
    for (position, block) in function.blocks.iter_mut().enumerate() {
        block.id = BlockId::new(u32::try_from(position).unwrap_or(u32::MAX));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fir::{ClosureTypeDecl, ClosureTypeId, IntrinsicDecl, IntrinsicId};
    use crate::flbc::{self, ArgumentOwnership::*, CallableResultOwnership};

    fn value(raw: u32) -> ValueId {
        ValueId::new(raw)
    }

    fn closure(raw: u32) -> ClosureTypeId {
        ClosureTypeId::new(raw)
    }

    fn binding(raw: u32, ty: ValueType, operation: Operation) -> Binding {
        Binding {
            id: value(raw),
            ty,
            operation,
        }
    }

    fn function(
        raw: u32,
        parameters: Vec<ValueType>,
        parameter_ownership: Vec<ArgumentOwnership>,
        result: ValueType,
        bindings: Vec<Binding>,
        returned: u32,
    ) -> Function {
        Function {
            id: FunctionId::new(raw),
            parameters,
            parameter_ownership,
            result,
            result_ownership: CallableResultOwnership::Owned,
            blocks: vec![Block {
                id: BlockId::new(0),
                bindings,
                terminator: Terminator::Return {
                    value: value(returned),
                },
            }],
        }
    }

    fn signature(
        raw: u32,
        parameters: Vec<ValueType>,
        modes: Vec<ArgumentOwnership>,
        result: ValueType,
    ) -> ClosureTypeDecl {
        ClosureTypeDecl {
            id: closure(raw),
            parameters,
            parameter_ownership: modes,
            result,
            result_ownership: CallableResultOwnership::Owned,
        }
    }

    fn validated(
        functions: Vec<Function>,
        closure_types: Vec<ClosureTypeDecl>,
    ) -> ValidatedProgram {
        validate(
            Program::new_with_closures(
                FunctionId::new(0),
                vec![],
                vec![],
                closure_types,
                vec![],
                functions,
            ),
            ValidationLimits::default(),
        )
        .unwrap()
    }

    #[test]
    fn sharing_requires_the_same_projection_and_arguments_and_a_pure_cycle() {
        use crate::fir::{ConstructorDecl, ConstructorId, ProjectionDecl, ProjectionId};
        use ValueType::{Constructor, Nat};

        // A matcher forwards its scrutinee and two accumulators to a branch.
        // Only the branch has duplicate calls. A checkpoint in the matcher
        // must still prevent their merger.
        let call = |id, child, acc| Operation::Call {
            function: FunctionId::new(id),
            args: vec![value(child), value(acc), value(2)],
        };
        let field = |id| Operation::Project {
            projection: ProjectionId::new(id),
            value: value(0),
        };
        let worker = |id, body, returned| {
            let mut f = function(
                id,
                vec![Constructor, Nat, Nat],
                vec![Borrowed; 3],
                Nat,
                body,
                returned,
            );
            f.result_ownership = CallableResultOwnership::OwnedOrScalar;
            f
        };
        for (second_field, second_acc, checkpoint, shared) in [
            (0, 1, false, true),
            (1, 1, false, false),
            (0, 2, false, false),
            (0, 1, true, false),
        ] {
            let mut matcher = vec![binding(3, Nat, call(2, 0, 1))];
            if checkpoint {
                matcher.push(binding(
                    4,
                    ValueType::Unit,
                    Operation::CheckSystem {
                        module_name: "Matcher".to_owned(),
                    },
                ));
            }
            let constructor = ConstructorId::new(0);
            let program = Program::new(
                FunctionId::new(0),
                vec![ConstructorDecl {
                    id: constructor,
                    tag: 0,
                    fields: vec![Constructor, Constructor],
                    static_scalar_bytes: vec![],
                }],
                (0..2)
                    .map(|field| ProjectionDecl {
                        id: ProjectionId::new(u32::from(field)),
                        constructor,
                        field,
                    })
                    .collect(),
                vec![],
                vec![
                    function(
                        0,
                        vec![],
                        vec![],
                        ValueType::Array,
                        vec![binding(
                            0,
                            ValueType::Array,
                            Operation::Array { items: vec![] },
                        )],
                        0,
                    ),
                    worker(1, matcher, 3),
                    worker(
                        2,
                        vec![
                            binding(3, Constructor, field(0)),
                            binding(4, Nat, call(1, 3, 1)),
                            binding(5, Constructor, field(second_field)),
                            binding(6, Nat, call(1, 5, second_acc)),
                        ],
                        6,
                    ),
                ],
            );
            let limits = ValidationLimits::default();
            let input = validate(program, limits).unwrap();
            // The whole optimizer would first drop this cycle: nothing the entry runs reaches it.
            let mut work = input.program.clone();
            let recursive = recursive_components(&work);
            share_recursive_results(&mut work, &recursive);
            let output = validate(work, limits).unwrap();
            let bindings = &output.program.functions[2].blocks[0].bindings;
            assert_eq!(bindings[1].operation, call(1, 3, 1));
            assert_eq!(
                bindings[3].operation,
                if shared {
                    Operation::Alias(value(4))
                } else {
                    call(1, 5, second_acc)
                }
            );
        }
    }

    #[test]
    fn a_word_whose_number_is_made_a_word_again_is_that_word() {
        use ValueType::{Nat, UInt32, UInt64};
        let intrinsic = |id, row: &str, argument, result, effect| IntrinsicDecl {
            id: IntrinsicId::new(id),
            row: format!("extern:{row}"),
            arguments: vec![argument],
            argument_ownership: vec![Borrowed],
            result,
            result_ownership: flbc::ResultOwnership::Owned,
            effect,
        };
        let call = |id, operand| Operation::Intrinsic {
            intrinsic: IntrinsicId::new(id),
            args: vec![value(operand)],
        };
        let pure = EffectClass::Pure;
        for (read, make, joined) in [
            (
                ("UInt64.toNat", UInt64, pure),
                ("UInt64.ofBitVec", UInt64, pure),
                true,
            ),
            (
                ("UInt64.toNat", UInt64, pure),
                ("UInt64.ofNat", UInt64, pure),
                true,
            ),
            (
                ("USize.toNat", UInt64, pure),
                ("USize.ofNatLT", UInt64, pure),
                true,
            ),
            // Another width: the number may not fit, or the word is another value.
            (
                ("UInt64.toNat", UInt64, pure),
                ("UInt32.ofNat", UInt32, pure),
                false,
            ),
            (
                ("UInt32.toNat", UInt32, pure),
                ("UInt64.ofNat", UInt64, pure),
                false,
            ),
            (
                ("USize.toNat", UInt64, pure),
                ("UInt64.ofNat", UInt64, pure),
                false,
            ),
            // Another reading of the word, another operation, or not a pure one.
            (
                ("UInt64.log2", UInt64, pure),
                ("UInt64.ofNat", UInt64, pure),
                false,
            ),
            (
                ("UInt64.toNat", UInt64, pure),
                ("UInt64.complement", UInt64, pure),
                false,
            ),
            (
                ("UInt64.toNat", UInt64, EffectClass::Io),
                ("UInt64.ofNat", UInt64, pure),
                false,
            ),
        ] {
            for through_a_copy in [false, true] {
                let mut bindings = vec![binding(1, Nat, call(0, 0))];
                let mut number = 1;
                if through_a_copy {
                    bindings.push(binding(2, Nat, Operation::Alias(value(1))));
                    number = 2;
                }
                bindings.push(binding(number + 1, make.1, call(1, number)));
                let mut f = function(
                    0,
                    vec![read.1],
                    vec![Borrowed],
                    make.1,
                    bindings,
                    number + 1,
                );
                let program = Program::new(
                    FunctionId::new(0),
                    vec![],
                    vec![],
                    vec![
                        intrinsic(0, read.0, read.1, Nat, read.2),
                        intrinsic(1, make.0, Nat, make.1, make.2),
                    ],
                    vec![f.clone()],
                );
                let before = f.clone();
                assert_eq!(
                    join_conversions(&program, &mut f),
                    joined,
                    "{read:?} {make:?}"
                );
                if joined {
                    let last = f.blocks[0].bindings.last().unwrap();
                    assert_eq!(last.operation, Operation::Alias(value(0)));
                    // Nothing reads the number any more, and reading it ran no code.
                    assert!(drop_dead(&program, &mut f));
                    assert_eq!(f.blocks[0].bindings.len(), 1);
                } else {
                    assert_eq!(f, before, "{read:?} {make:?}");
                }
            }
        }
    }

    fn direct(shared: bool, repeated: bool) -> ValidatedProgram {
        let arity = if repeated { 2 } else { 1 };
        validated(
            vec![
                function(
                    0,
                    vec![],
                    vec![],
                    ValueType::Array,
                    vec![
                        binding(0, ValueType::Array, Operation::Array { items: vec![] }),
                        binding(
                            1,
                            ValueType::Array,
                            Operation::Call {
                                function: FunctionId::new(1),
                                args: vec![value(0); arity],
                            },
                        ),
                    ],
                    if shared { 0 } else { 1 },
                ),
                function(
                    1,
                    vec![ValueType::Array; arity],
                    vec![Borrowed; arity],
                    ValueType::Array,
                    vec![],
                    0,
                ),
            ],
            vec![],
        )
    }

    fn infer_array_ownership(
        prior: &ValidatedProgram,
        limits: ValidationLimits,
    ) -> Option<ValidatedProgram> {
        infer_ownership(prior, &[ValueType::Array], limits)
    }

    fn with_verified_moves(program: &ValidatedProgram) -> flbc::OwnershipProgram {
        let lowered = crate::fir::lower_to_flbc(program).unwrap();
        let result = flbc::insert_ownership(&lowered, flbc::OwnershipLimits::default()).unwrap();
        flbc::validate_ownership_candidate(
            &lowered,
            result.program().clone(),
            result.witness().clone(),
            flbc::OwnershipLimits::default(),
        )
        .unwrap()
    }

    #[test]
    fn array_call_ownership_preserves_shared_reads_and_moves_only_last_uses() {
        for shared in [false, true] {
            for repeated in [false, true] {
                let prior = direct(shared, repeated);
                let optimized = infer_array_ownership(&prior, ValidationLimits::default()).unwrap();
                assert!(
                    prior.functions()[1]
                        .parameter_ownership
                        .iter()
                        .all(|mode| *mode == Borrowed)
                );
                assert!(
                    optimized.functions()[1]
                        .parameter_ownership
                        .iter()
                        .all(|mode| *mode == Owned)
                );
                let lowered = with_verified_moves(&optimized);
                let entry = &lowered.program().functions()[0];
                let moves_from_original = entry.code.iter().filter(|instruction| {
                    matches!(instruction, flbc::Instruction::Move { src, .. } if src.get() == 0)
                }).count();
                assert_eq!(moves_from_original, usize::from(!shared));
                if shared {
                    assert!(entry.code.iter().any(|instruction| {
                        matches!(instruction, flbc::Instruction::Copy { src, .. } if src.get() == 0)
                    }));
                    // FIR checks types and dominance. The separate FLBC
                    // validator checks consuming operands: replacing an alias
                    // with the original makes its later return uninitialized.
                    let mut broken = optimized.program.clone();
                    for binding in &mut broken.functions[0].blocks[0].bindings {
                        if let Operation::Call { args, .. } = &mut binding.operation {
                            args[0] = value(0);
                        }
                    }
                    let broken = validate(broken, ValidationLimits::default())
                        .expect("the ownership mutation preserves FIR types and dominance");
                    let error = crate::fir::lower_to_flbc(&broken)
                        .expect_err("consuming the original before returning it is refused");
                    assert!(matches!(
                        error,
                        crate::fir::LoweringError::FlbcValidation(
                            flbc::ValidationError::ReadBeforeWrite {
                                function,
                                register,
                                ..
                            }
                        ) if function.get() == 0 && register.get() == 0
                    ));
                }
            }
        }
    }

    #[test]
    fn captured_arrays_transfer_a_distinct_alias_without_consuming_the_callers_value() {
        let prior = validated(
            vec![
                function(
                    0,
                    vec![],
                    vec![],
                    ValueType::Array,
                    vec![
                        binding(0, ValueType::Array, Operation::Array { items: vec![] }),
                        binding(
                            1,
                            ValueType::Closure(closure(0)),
                            Operation::Closure {
                                closure_type: closure(0),
                                function: FunctionId::new(1),
                                captures: vec![value(0)],
                                capture_ownership: vec![Borrowed],
                            },
                        ),
                        binding(2, ValueType::Nat, Operation::Nat(0)),
                        binding(
                            3,
                            ValueType::Array,
                            Operation::Apply {
                                closure: value(1),
                                args: vec![value(2)],
                                argument_ownership: vec![Scalar],
                                result_ownership: CallableResultOwnership::Owned,
                            },
                        ),
                    ],
                    0,
                ),
                function(
                    1,
                    vec![ValueType::Array, ValueType::Nat],
                    vec![Borrowed, Scalar],
                    ValueType::Array,
                    vec![],
                    0,
                ),
            ],
            vec![signature(
                0,
                vec![ValueType::Nat],
                vec![Scalar],
                ValueType::Array,
            )],
        );
        let optimized = infer_array_ownership(&prior, ValidationLimits::default()).unwrap();
        let captures = optimized.functions()[0].blocks[0]
            .bindings
            .iter()
            .find_map(|binding| {
                if let Operation::Closure {
                    captures,
                    capture_ownership,
                    ..
                } = &binding.operation
                {
                    Some((captures, capture_ownership))
                } else {
                    None
                }
            })
            .unwrap();
        assert_ne!(captures.0, &[value(0)]);
        assert_eq!(captures.1, &[Owned]);
        let result = with_verified_moves(&optimized);
        assert_eq!(result.witness().functions()[0].consumed_closure_captures, 1);
        assert_eq!(optimized.closure_types(), prior.closure_types());
    }

    #[test]
    fn partial_and_overapplied_array_callables_keep_consistent_ownership_telescopes() {
        for overapplied in [false, true] {
            let array_signature =
                signature(1, vec![ValueType::Array], vec![Borrowed], ValueType::Array);
            let first_signature = if overapplied {
                signature(
                    0,
                    vec![ValueType::Nat],
                    vec![Scalar],
                    ValueType::Closure(closure(1)),
                )
            } else {
                signature(
                    0,
                    vec![ValueType::Nat, ValueType::Array],
                    vec![Scalar, Borrowed],
                    ValueType::Array,
                )
            };
            let mut bindings = vec![
                binding(0, ValueType::Array, Operation::Array { items: vec![] }),
                binding(1, ValueType::Nat, Operation::Nat(7)),
                binding(
                    2,
                    ValueType::Closure(closure(0)),
                    Operation::Closure {
                        closure_type: closure(0),
                        function: FunctionId::new(1),
                        captures: vec![],
                        capture_ownership: vec![],
                    },
                ),
            ];
            if overapplied {
                bindings.push(binding(
                    3,
                    ValueType::Array,
                    Operation::Apply {
                        closure: value(2),
                        args: vec![value(1), value(0)],
                        argument_ownership: vec![Scalar, Borrowed],
                        result_ownership: CallableResultOwnership::Owned,
                    },
                ));
            } else {
                bindings.push(binding(
                    3,
                    ValueType::Closure(closure(1)),
                    Operation::Apply {
                        closure: value(2),
                        args: vec![value(1)],
                        argument_ownership: vec![Scalar],
                        result_ownership: CallableResultOwnership::Owned,
                    },
                ));
                bindings.push(binding(
                    4,
                    ValueType::Array,
                    Operation::Apply {
                        closure: value(3),
                        args: vec![value(0)],
                        argument_ownership: vec![Borrowed],
                        result_ownership: CallableResultOwnership::Owned,
                    },
                ));
            }
            let mut functions = vec![function(0, vec![], vec![], ValueType::Array, bindings, 0)];
            if overapplied {
                functions.push(function(
                    1,
                    vec![ValueType::Nat],
                    vec![Scalar],
                    ValueType::Closure(closure(1)),
                    vec![binding(
                        1,
                        ValueType::Closure(closure(1)),
                        Operation::Closure {
                            closure_type: closure(1),
                            function: FunctionId::new(2),
                            captures: vec![],
                            capture_ownership: vec![],
                        },
                    )],
                    1,
                ));
                functions.push(function(
                    2,
                    vec![ValueType::Array],
                    vec![Borrowed],
                    ValueType::Array,
                    vec![],
                    0,
                ));
            } else {
                functions.push(function(
                    1,
                    vec![ValueType::Nat, ValueType::Array],
                    vec![Scalar, Borrowed],
                    ValueType::Array,
                    vec![],
                    1,
                ));
            }
            let prior = validated(functions, vec![first_signature, array_signature]);
            let optimized = infer_array_ownership(&prior, ValidationLimits::default()).unwrap();
            assert_eq!(optimized.closure_types()[1].parameter_ownership, [Owned]);
            let application = optimized.functions()[0].blocks[0]
                .bindings
                .iter()
                .rev()
                .find_map(|binding| {
                    if let Operation::Apply {
                        argument_ownership, ..
                    } = &binding.operation
                    {
                        Some(argument_ownership)
                    } else {
                        None
                    }
                })
                .unwrap();
            assert_eq!(application.last(), Some(&Owned));
            let result = with_verified_moves(&optimized);
            assert_eq!(result.witness().functions()[0].consumed_apply_args, 1);
        }
    }

    #[test]
    fn array_ownership_keeps_the_prior_program_when_limits_or_public_contracts_prevent_it() {
        let prior = direct(false, false);
        let tight = ValidationLimits {
            max_values: 3,
            ..ValidationLimits::default()
        };
        assert!(validate(prior.program.clone(), tight).is_ok());
        assert!(infer_array_ownership(&prior, tight).is_none());
        let mut external = prior.program.clone();
        external.closure_types = vec![signature(
            0,
            vec![ValueType::Array],
            vec![Borrowed],
            ValueType::Array,
        )];
        external.intrinsics.push(IntrinsicDecl {
            id: IntrinsicId::new(0),
            row: "extern:callback".to_owned(),
            arguments: vec![ValueType::Closure(closure(0))],
            argument_ownership: vec![Borrowed],
            result: ValueType::Array,
            result_ownership: flbc::ResultOwnership::Owned,
            effect: EffectClass::Pure,
        });
        let external = validate(external, ValidationLimits::default()).unwrap();
        assert!(infer_array_ownership(&external, ValidationLimits::default()).is_none());
        let mut collision = prior.program.clone();
        collision.closure_types = vec![
            signature(0, vec![ValueType::Array], vec![Borrowed], ValueType::Array),
            signature(1, vec![ValueType::Array], vec![Owned], ValueType::Array),
        ];
        let collision = validate(collision, ValidationLimits::default()).unwrap();
        assert!(infer_array_ownership(&collision, ValidationLimits::default()).is_none());
        assert!(optimize(&collision, ValidationLimits::default()).is_ok());
        let mut already_owned = prior.program.clone();
        already_owned.functions[1].parameter_ownership[0] = Owned;
        let already_owned = validate(already_owned, ValidationLimits::default()).unwrap();
        assert!(infer_array_ownership(&already_owned, ValidationLimits::default()).is_none());
    }

    /// `IO.getStdout` answers a structure of native closures. Their convention is
    /// the native side's, so a closure type read from a field keeps it, and with it
    /// the functions behind closures of that type. A loop beside them does not.
    #[test]
    fn a_callback_read_from_a_native_object_keeps_its_published_contract() {
        use crate::fir::{ConstructorDecl, ConstructorId, ProjectionDecl, ProjectionId};
        let callback = ValueType::Closure(closure(0));
        let program = |effect| {
            validate(
                Program::new_with_closures(
                    FunctionId::new(0),
                    vec![ConstructorDecl {
                        id: ConstructorId::new(0),
                        tag: 0,
                        fields: vec![callback],
                        static_scalar_bytes: vec![],
                    }],
                    vec![ProjectionDecl {
                        id: ProjectionId::new(0),
                        constructor: ConstructorId::new(0),
                        field: 0,
                    }],
                    vec![signature(
                        0,
                        vec![ValueType::Array],
                        vec![Borrowed],
                        ValueType::Array,
                    )],
                    vec![IntrinsicDecl {
                        id: IntrinsicId::new(0),
                        row: "extern:IO.getStdout".to_string(),
                        arguments: vec![ValueType::Nat],
                        argument_ownership: vec![Scalar],
                        result: ValueType::Constructor,
                        result_ownership: flbc::ResultOwnership::Owned,
                        effect,
                    }],
                    vec![
                        function(
                            0,
                            vec![],
                            vec![],
                            ValueType::Array,
                            vec![
                                binding(0, ValueType::Nat, Operation::Nat(0)),
                                binding(
                                    1,
                                    ValueType::Constructor,
                                    Operation::Intrinsic {
                                        intrinsic: IntrinsicId::new(0),
                                        args: vec![value(0)],
                                    },
                                ),
                                binding(
                                    2,
                                    callback,
                                    Operation::Project {
                                        projection: ProjectionId::new(0),
                                        value: value(1),
                                    },
                                ),
                                binding(3, ValueType::Array, Operation::Array { items: vec![] }),
                                binding(
                                    4,
                                    ValueType::Array,
                                    Operation::Call {
                                        function: FunctionId::new(1),
                                        args: vec![value(3)],
                                    },
                                ),
                                binding(
                                    5,
                                    callback,
                                    Operation::Closure {
                                        closure_type: closure(0),
                                        function: FunctionId::new(2),
                                        captures: vec![],
                                        capture_ownership: vec![],
                                    },
                                ),
                                binding(
                                    6,
                                    ValueType::Array,
                                    Operation::Apply {
                                        closure: value(2),
                                        args: vec![value(4)],
                                        argument_ownership: vec![Borrowed],
                                        result_ownership: CallableResultOwnership::Owned,
                                    },
                                ),
                                binding(
                                    7,
                                    ValueType::Array,
                                    Operation::Apply {
                                        closure: value(5),
                                        args: vec![value(6)],
                                        argument_ownership: vec![Borrowed],
                                        result_ownership: CallableResultOwnership::Owned,
                                    },
                                ),
                            ],
                            7,
                        ),
                        function(
                            1,
                            vec![ValueType::Array],
                            vec![Borrowed],
                            ValueType::Array,
                            vec![],
                            0,
                        ),
                        function(
                            2,
                            vec![ValueType::Array],
                            vec![Borrowed],
                            ValueType::Array,
                            vec![],
                            0,
                        ),
                    ],
                ),
                ValidationLimits::default(),
            )
            .unwrap()
        };
        for (effect, callback_mode) in [(EffectClass::Io, Borrowed), (EffectClass::Pure, Owned)] {
            let optimized =
                infer_array_ownership(&program(effect), ValidationLimits::default()).unwrap();
            assert_eq!(
                optimized.functions()[1].parameter_ownership,
                [Owned],
                "{effect:?}"
            );
            assert_eq!(
                optimized.functions()[2].parameter_ownership,
                [callback_mode],
                "{effect:?}"
            );
            assert_eq!(
                optimized.closure_types()[0].parameter_ownership,
                [callback_mode],
                "{effect:?}"
            );
            for binding in &optimized.functions()[0].blocks[0].bindings {
                if let Operation::Apply {
                    argument_ownership, ..
                } = &binding.operation
                {
                    assert_eq!(argument_ownership, &[callback_mode], "{effect:?}");
                }
            }
        }
    }
}
