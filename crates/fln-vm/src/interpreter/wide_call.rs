//! Direct calls with more arguments than fit inside one fast instruction.
//!
//! A loop that carries a few variables next to its bounds soon has five or more
//! parameters. Such a call was left to the general loop, which rebuilds every
//! frame on each turn. Its registers are kept in a side table instead, together
//! with what is known about them in advance: which arguments are moved, and, when
//! a function calls itself last, which parameters stay where they are.

use super::*;

pub(super) struct WideCall {
    pub(super) callee: usize,
    arguments: Box<[Argument]>,
    /// This function's own next turn; the parameters that keep their register.
    stays: Option<Box<[bool]>>,
}

pub(super) struct Argument {
    pub(super) register: u16,
    /// Nothing reads the register again before it is overwritten or cleared.
    pub(super) moved: bool,
}

impl Argument {
    /// The arguments of a call: the consumed ones are moved.
    pub(super) fn of_call(registers: &[u16], ownership: &[ArgumentOwnership]) -> Box<[Self]> {
        registers
            .iter()
            .zip(ownership)
            .map(|(register, ownership)| Self {
                register: *register,
                moved: ownership.consumes(),
            })
            .collect()
    }

    pub(super) fn all_ready(arguments: &[Self], frame: &[Option<Obj>]) -> bool {
        arguments
            .iter()
            .all(|argument| frame[usize::from(argument.register)].is_some())
    }

    pub(super) fn read(&self, frame: &mut [Option<Obj>]) -> Option<Obj> {
        let slot = &mut frame[usize::from(self.register)];
        if self.moved {
            slot.take()
        } else {
            slot.as_ref().map(Obj::clone_ref)
        }
    }
}

/// An argument's register is empty; nothing has been moved.
pub(super) struct Missing;

impl WideCall {
    /// `registers` are inside the frame, and none is both consumed and named twice.
    pub(super) fn call(callee: usize, registers: &[u16], ownership: &[ArgumentOwnership]) -> Self {
        Self {
            callee,
            arguments: Argument::of_call(registers, ownership),
            stays: None,
        }
    }

    /// The departing frame is cleared, so the last mention of a register moves it.
    pub(super) fn tail_call(callee: usize, registers: &[u16], same_function: bool) -> Self {
        let stays = |index: usize| same_function && usize::from(registers[index]) == index;
        let arguments = registers
            .iter()
            .enumerate()
            .map(|(index, register)| {
                let stays_put = registers
                    .get(usize::from(*register))
                    .is_some_and(|_| stays(usize::from(*register)));
                Argument {
                    register: *register,
                    moved: !stays_put && !registers[index + 1..].contains(register),
                }
            })
            .collect();
        Self {
            callee,
            arguments,
            stays: same_function.then(|| (0..registers.len()).map(stays).collect()),
        }
    }

    /// Each argument's register, and whether nothing reads it again.
    pub(super) fn registers(&self) -> impl Iterator<Item = (u16, bool)> + '_ {
        self.arguments
            .iter()
            .map(|argument| (argument.register, argument.moved))
    }

    /// Fill the first registers of the frame that starts at `next`.
    pub(super) fn pass(
        &self,
        registers: &mut [Option<Obj>],
        base: usize,
        next: usize,
    ) -> Result<(), Missing> {
        let (callers, callee) = registers.split_at_mut(next);
        let frame = &mut callers[base..];
        if !Argument::all_ready(&self.arguments, frame) {
            return Err(Missing);
        }
        for (slot, argument) in callee.iter_mut().zip(&self.arguments) {
            *slot = argument.read(frame);
        }
        Ok(())
    }

    /// Replace the frame, whose registers all fit in `frame`, by the callee's.
    pub(super) fn replace(
        &self,
        frame: &mut [Option<Obj>],
        waiting: &mut Vec<Option<Obj>>,
    ) -> Result<(), Missing> {
        if !Argument::all_ready(&self.arguments, frame) {
            return Err(Missing);
        }
        let stays = self.stays.as_deref().unwrap_or(&[]);
        let stays_put = |index: usize| stays.get(index).copied().unwrap_or(false);
        waiting.clear();
        for (index, argument) in self.arguments.iter().enumerate() {
            if !stays_put(index) {
                waiting.push(argument.read(frame));
            }
        }
        for (index, slot) in frame.iter_mut().enumerate() {
            if slot.is_some() && !stays_put(index) {
                *slot = None;
            }
        }
        let mut arrived = waiting.drain(..);
        for (index, slot) in frame[..self.arguments.len()].iter_mut().enumerate() {
            if !stays_put(index) {
                *slot = arrived.next().flatten();
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What each register holds: the number of the boxed value put there.
    fn held(frame: &[Option<Obj>]) -> Vec<Option<usize>> {
        frame
            .iter()
            .map(|slot| slot.as_ref().map(|value| value.array_child(0).unbox()))
            .collect()
    }

    fn frame(length: usize) -> Vec<Option<Obj>> {
        (0..length)
            .map(|number| Some(Obj::mk_array(vec![Obj::mk_nat(number)])))
            .collect()
    }

    #[test]
    fn a_replaced_frame_holds_the_arguments_and_nothing_else() {
        let registers = [0, 7, 2, 2, 7, 5];
        for same_function in [false, true] {
            let call = WideCall::tail_call(0, &registers, same_function);
            let mut frame = frame(9);
            let mut waiting = Vec::new();
            assert!(call.replace(&mut frame, &mut waiting).is_ok());
            let mut expected: Vec<_> = registers.iter().map(|r| Some(usize::from(*r))).collect();
            expected.resize(9, None);
            assert_eq!(held(&frame), expected);
            assert!(waiting.is_empty());
        }
    }

    #[test]
    fn an_empty_argument_leaves_the_frame_as_it_was() {
        let call = WideCall::tail_call(0, &[1, 2, 3, 4, 0], true);
        let mut frame = frame(6);
        frame[4] = None;
        let before = held(&frame);
        assert!(call.replace(&mut frame, &mut Vec::new()).is_err());
        assert_eq!(held(&frame), before);
    }
}
