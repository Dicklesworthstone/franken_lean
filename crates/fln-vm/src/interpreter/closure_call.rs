//! Making closures and calling them with exactly the arguments they lack.
//!
//! `xs.map f`, a monadic bind and every other higher-order function reach their
//! argument through `Apply`. The general loop inspects the closure, collects
//! its captures and the arguments, and pushes a frame; doing so from the fast
//! loop meant rebuilding every frame first. Here the captures and arguments go
//! straight into the callee's registers. Partial and excess applications,
//! callbacks of the native streams, foreign closures and any disagreement with
//! the callee's contract are left to the general loop, which decides them.

use super::fast_loop::FastProgram;
use super::wide_call::Argument;
use super::*;

/// A closure over a function of this program.
pub(super) struct ClosureMaker {
    function: usize,
    encoded_arity: u16,
    captures: Box<[Argument]>,
}

impl ClosureMaker {
    /// `registers` are inside the frame. `None` when the general loop would refuse.
    pub(super) fn decode(
        function: FunctionId,
        callee: &fln_comp::flbc::Function,
        registers: &[u16],
        ownership: &[ArgumentOwnership],
    ) -> Option<Self> {
        let agrees = callee.parameter_ownership.get(..registers.len()) == Some(ownership)
            && registers.len() < usize::from(callee.arity)
            && !ownership.contains(&ArgumentOwnership::Unique);
        let function = usize::try_from(function.get()).ok()?;
        (agrees && function <= usize::MAX >> 1).then_some(Self {
            function,
            encoded_arity: callee.arity.checked_add(1)?,
            captures: Argument::of_call(registers, ownership),
        })
    }

    /// `None` when a captured register is empty; nothing has been moved then.
    pub(super) fn make(&self, frame: &mut [Option<Obj>]) -> Option<Obj> {
        if !Argument::all_ready(&self.captures, frame) {
            return None;
        }
        let mut fixed = Vec::with_capacity(self.captures.len() + 1);
        fixed.push(Obj::mk_nat(self.function));
        fixed.extend(
            self.captures
                .iter()
                .filter_map(|capture| capture.read(frame)),
        );
        Some(Obj::mk_vm_closure(self.encoded_arity, fixed))
    }
}

/// The call of whatever closure a register holds.
pub(super) struct ClosureCall {
    closure: u16,
    arguments: Box<[Argument]>,
    ownership: Box<[ArgumentOwnership]>,
    result_ownership: CallableResultOwnership,
}

/// A closure whose missing parameters are the arguments of the call at hand.
pub(super) struct Exact {
    pub(super) callee: usize,
    captures: Vec<Obj>,
}

impl ClosureCall {
    pub(super) fn call(
        closure: u16,
        registers: &[u16],
        ownership: &[ArgumentOwnership],
        result_ownership: CallableResultOwnership,
    ) -> Self {
        Self {
            closure,
            arguments: Argument::of_call(registers, ownership),
            ownership: ownership.into(),
            result_ownership,
        }
    }

    /// The departing frame is cleared, so the last mention of a register moves it.
    pub(super) fn tail_call(
        closure: u16,
        registers: &[u16],
        ownership: &[ArgumentOwnership],
        result_ownership: CallableResultOwnership,
    ) -> Self {
        let mut call = Self::call(closure, registers, ownership, result_ownership);
        for (index, argument) in call.arguments.iter_mut().enumerate() {
            argument.moved = !registers[index + 1..].contains(&argument.register);
        }
        call
    }

    /// What this frame calls, if it is an exact call and every register is there.
    pub(super) fn target(&self, fast: &FastProgram, frame: &[Option<Obj>]) -> Option<Exact> {
        let closure = frame[usize::from(self.closure)].as_ref()?;
        if value_kind(closure) != ValueKind::Closure {
            return None;
        }
        let (encoded_arity, mut captures) = closure.closure_shell_parts()?;
        let target = captures.first().filter(|word| word.is_scalar())?.unbox();
        let callee = fast.function_index(FunctionId::new(u32::try_from(target).ok()?))?;
        captures.remove(0);
        let function = &fast.functions[callee];
        let agrees = function.arity + 1 == usize::from(encoded_arity)
            && captures.len() + self.arguments.len() == function.arity
            && !self.arguments.is_empty()
            && function.parameter_ownership[captures.len()..] == *self.ownership
            && function.result_ownership == self.result_ownership;
        (agrees && Argument::all_ready(&self.arguments, frame))
            .then_some(Exact { callee, captures })
    }

    /// Fill the first registers of the frame that starts at `next`.
    pub(super) fn pass(
        &self,
        target: Exact,
        registers: &mut [Option<Obj>],
        base: usize,
        next: usize,
    ) {
        let (callers, callee) = registers.split_at_mut(next);
        let frame = &mut callers[base..];
        let captured = target.captures.len();
        for (slot, capture) in callee.iter_mut().zip(target.captures) {
            *slot = Some(capture);
        }
        for (slot, argument) in callee[captured..].iter_mut().zip(&self.arguments) {
            *slot = argument.read(frame);
        }
    }

    /// Replace the frame, whose registers all fit in `frame`, by the callee's.
    pub(super) fn replace(
        &self,
        target: Exact,
        frame: &mut [Option<Obj>],
        waiting: &mut Vec<Option<Obj>>,
    ) {
        waiting.clear();
        waiting.extend(target.captures.into_iter().map(Some));
        for argument in &self.arguments {
            waiting.push(argument.read(frame));
        }
        frame.fill_with(|| None);
        for (slot, value) in frame.iter_mut().zip(waiting.drain(..)) {
            *slot = value;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The general loop would not notice a value left lying in the replaced frame; it would only
    /// be kept alive too long.
    #[test]
    fn a_replaced_frame_holds_the_captures_the_arguments_and_nothing_else() {
        let boxed = |number| Obj::mk_array(vec![Obj::mk_nat(number)]);
        let registers = [3, 5, 3];
        let ownership = [ArgumentOwnership::Owned; 3];
        let result = CallableResultOwnership::Owned;
        let call = ClosureCall::tail_call(0, &registers, &ownership, result);
        let target = Exact {
            callee: 0,
            captures: vec![boxed(70), boxed(71)],
        };
        let mut frame: Vec<_> = (0..9).map(|number| Some(boxed(number))).collect();
        let mut waiting = Vec::new();
        call.replace(target, &mut frame, &mut waiting);
        let held: Vec<_> = frame
            .iter()
            .map(|slot| slot.as_ref().map(|value| value.array_child(0).unbox()))
            .collect();
        let expected = [70, 71, 3, 5, 3].map(Some);
        assert_eq!(held[..5], expected);
        assert_eq!(held[5..], [None; 4]);
        assert!(waiting.is_empty());
    }
}
