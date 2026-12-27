//! Native operations performed in place by the fast loop.
//!
//! An array or string operation needs its operands and nothing else of the frames,
//! so the fast loop performs it where it stands instead of rebuilding every frame
//! for the general loop. The reading and replacing of array elements is done here
//! directly. Everything else goes through the general loop's own implementation,
//! which also describes every refusal, so both loops answer and stop alike.
//!
//! An operation that runs a program's closure, asks the host for something of this
//! run, or charges steps of its own is not decoded and stays with the general loop.

use super::word_lane::{Fixed, Width};
use super::*;
use std::fmt::NumBuffer;

/// One native instruction, resolved once for all its executions.
pub(super) struct NativeCall {
    plan: IntrinsicPlan,
    result: ResultOwnership,
    /// What a `Scalar` result must look like.
    scalar: Option<ScalarResult>,
    /// Each operand's register, and whether it is moved out.
    operands: Box<[(u16, bool)]>,
    direct: Option<Direct>,
    fixed: Option<Fixed>,
}

/// Operations done here while their operands are ordinary.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Direct {
    Size,
    /// The array, and an index below its size.
    Get,
    /// The value to give outside the array, the array, and an index.
    GetOrDefault,
    /// The array, an index below its size, and the new element.
    Set,
    Push,
    /// The string that grows, and the one it grows by.
    Append,
    /// A `UInt64` or `USize` from a number.
    Word,
    /// The decimal digits of a `USize`.
    Digits,
}

/// Why an operation has no value.
pub(super) enum Unfinished {
    /// An operand's register is empty; nothing has been moved.
    Missing,
    Failed(IntrinsicFailure),
}

fn needs_the_general_loop(implementation: IntrinsicImplementation) -> bool {
    implementation.is_managerless_task()
        || matches!(
            implementation,
            IntrinsicImplementation::ThunkGet
                | IntrinsicImplementation::ExprTraversal(_)
                | IntrinsicImplementation::StringTraversal(_)
                | IntrinsicImplementation::DbgTrace
                | IntrinsicImplementation::NatPowMod
                | IntrinsicImplementation::MacroNative(_)
        )
}

impl NativeCall {
    pub(super) fn decode(
        row: &str,
        registers: &[Register],
        ownership: &[ArgumentOwnership],
        result: ResultOwnership,
        frame: usize,
    ) -> Option<Self> {
        if registers.len() != ownership.len() || fast_loop::has_consumed_alias(registers, ownership)
        {
            return None;
        }
        let operands: Box<[(u16, bool)]> = registers
            .iter()
            .zip(ownership)
            .map(|(register, ownership)| {
                let index = register.index();
                (index < frame)
                    .then(|| u16::try_from(index).ok())
                    .flatten()
                    .map(|index| (index, ownership.consumes()))
            })
            .collect::<Option<_>>()?;
        let plan = resolve_intrinsic_plan(row, ownership, result).ok()?;
        if needs_the_general_loop(plan.implementation) {
            return None;
        }
        let consumed: Vec<bool> = operands.iter().map(|operand| operand.1).collect();
        let direct = match (plan.implementation, result, consumed.as_slice()) {
            (IntrinsicImplementation::ArraySize, ResultOwnership::RawObject, [false]) => {
                Some(Direct::Size)
            }
            (IntrinsicImplementation::ArrayGetInternal, ResultOwnership::Owned, [false, false]) => {
                Some(Direct::Get)
            }
            (
                IntrinsicImplementation::ArrayGetDefault,
                ResultOwnership::RawObject,
                [false, false, false],
            ) => Some(Direct::GetOrDefault),
            (
                IntrinsicImplementation::ArrayExtra(
                    arrays::Intrinsic::Set | arrays::Intrinsic::SetBang,
                ),
                ResultOwnership::RawObject,
                [true, false, true],
            ) => Some(Direct::Set),
            (IntrinsicImplementation::ArrayPush, ResultOwnership::RawObject, [true, true]) => {
                Some(Direct::Push)
            }
            (IntrinsicImplementation::StringAppend, ResultOwnership::Owned, [true, false]) => {
                Some(Direct::Append)
            }
            (
                IntrinsicImplementation::USizeOfNat | IntrinsicImplementation::UInt64OfNat,
                ResultOwnership::Scalar,
                [false],
            ) => Some(Direct::Word),
            (IntrinsicImplementation::USizeRepr, ResultOwnership::Owned, [false]) => {
                Some(Direct::Digits)
            }
            _ => None,
        };
        // Every contract lends the box of an integer, so none has to be dropped here.
        let fixed = Fixed::of(plan.row).filter(|fixed| {
            !fixed.takes().is_some_and(Width::is_boxed) || !consumed.contains(&true)
        });
        Some(Self {
            plan,
            result,
            scalar: (result == ResultOwnership::Scalar).then(|| ScalarResult::of(plan.row)),
            operands,
            direct,
            fixed,
        })
    }

    /// The place in `calls` of an operation whose operands each instruction names itself.
    pub(super) fn shared(
        calls: &mut Vec<Self>,
        plan: IntrinsicPlan,
        result: ResultOwnership,
    ) -> u32 {
        let known = calls
            .iter()
            .position(|call| call.plan == plan && call.result == result);
        let site = known.unwrap_or_else(|| {
            calls.push(Self {
                plan,
                result,
                scalar: (result == ResultOwnership::Scalar).then(|| ScalarResult::of(plan.row)),
                operands: Box::default(),
                direct: None,
                fixed: None,
            });
            calls.len() - 1
        });
        u32::try_from(site).expect("fewer operations than the table of native rows")
    }

    pub(super) fn direct(&self) -> Option<Direct> {
        self.direct
    }

    /// What it does, if that is arithmetic on fixed-width integers.
    pub(super) fn fixed(&self) -> Option<Fixed> {
        self.fixed
    }

    /// Each operand's register, and whether it is moved out.
    pub(super) fn operands(&self) -> &[(u16, bool)] {
        &self.operands
    }

    /// Whether the value, when there is one, is a tagged number.
    pub(super) fn answers_a_small_number(&self) -> bool {
        matches!(self.scalar, Some(ScalarResult::Tagged))
    }

    /// Perform the operation on the running frame's registers.
    #[inline]
    pub(super) fn perform(
        &self,
        registers: &mut [Option<Obj>],
        max_nat_magnitude_bytes: u64,
    ) -> Result<Obj, Unfinished> {
        if let Some(direct) = self.direct
            && let Some(value) = self.perform_directly(direct, registers)
        {
            return Ok(value);
        }
        self.perform_with(&self.operands, registers, max_nat_magnitude_bytes)
    }

    /// The ordinary case, or nothing at all.
    #[inline]
    fn perform_directly(&self, direct: Direct, registers: &mut [Option<Obj>]) -> Option<Obj> {
        let at = |operand: usize| usize::from(self.operands[operand].0);
        let element = |array: usize, index: usize| {
            let array = registers[at(array)].as_ref()?;
            let (size, _) = array.try_array_view()?;
            let index = registers[at(index)].as_ref()?;
            (index.is_scalar() && index.unbox() < size).then(|| (array, index.unbox()))
        };
        match direct {
            Direct::Size => {
                let (size, _) = registers[at(0)].as_ref()?.try_array_view()?;
                (size <= MAX_SMALL_NAT_USIZE).then(|| Obj::mk_nat(size))
            }
            Direct::Get => element(0, 1).map(|(array, index)| array.array_child(index)),
            Direct::GetOrDefault => {
                registers[at(0)].as_ref()?;
                element(1, 2).map(|(array, index)| array.array_child(index))
            }
            Direct::Set => {
                let (_, index) = element(0, 1)?;
                registers[at(2)].as_ref()?;
                let array = registers[at(0)].take()?;
                let value = registers[at(2)].take()?;
                array.try_array_set(index, value)
            }
            Direct::Push => {
                registers[at(0)].as_ref()?.try_array_view()?;
                registers[at(1)].as_ref()?;
                let array = registers[at(0)].take()?;
                let value = registers[at(1)].take()?;
                array.try_array_push(value).ok()
            }
            Direct::Append => {
                string_data(registers[at(0)].as_ref()?, "String.append", 0).ok()?;
                string_bytes(registers[at(1)].as_ref()?, "String.append", 1).ok()?;
                let string = registers[at(0)].take()?;
                string.try_string_append(registers[at(1)].as_ref()?)
            }
            Direct::Word => {
                let number = registers[at(0)].as_ref()?;
                number
                    .is_scalar()
                    .then(|| uint64_result(number.unbox() as u64).into_object())
            }
            Direct::Digits => {
                let word = usize_argument(registers[at(0)].as_ref()?, "USize.repr", 0).ok()?;
                Some(Obj::mk_string(word.format_into(&mut NumBuffer::new())))
            }
        }
    }

    /// Perform the operation on these registers, each with whether it is moved out.
    pub(super) fn perform_with(
        &self,
        operands: &[(u16, bool)],
        registers: &mut [Option<Obj>],
        max_nat_magnitude_bytes: u64,
    ) -> Result<Obj, Unfinished> {
        if operands
            .iter()
            .any(|(register, _)| registers[usize::from(*register)].is_none())
        {
            return Err(Unfinished::Missing);
        }
        let values = operands
            .iter()
            .filter_map(|(register, moved)| {
                let slot = &mut registers[usize::from(*register)];
                if *moved {
                    slot.take()
                } else {
                    slot.as_ref().map(Obj::clone_ref)
                }
            })
            .collect();
        self.perform_on(values, max_nat_magnitude_bytes)
            .map_err(Unfinished::Failed)
    }

    /// Perform the operation on its operands, in order.
    pub(super) fn perform_on(
        &self,
        values: Vec<Obj>,
        max_nat_magnitude_bytes: u64,
    ) -> Result<Obj, IntrinsicFailure> {
        let result = invoke_intrinsic(
            self.plan.implementation,
            self.plan.row,
            values,
            max_nat_magnitude_bytes,
        )?;
        if result.ownership() == self.result
            && self
                .scalar
                .is_none_or(|scalar| scalar.describes(&result.value))
        {
            return Ok(result.into_object());
        }
        finish_intrinsic_result(self.plan.row, self.result, result).map_err(Into::into)
    }
}
