//! Private native scalar calls preserve the imported UInt/BitVec/Fin records.
//! Only complete pinned models authorize these post-admission adapters.
use super::*;
use fln_comp::fir::EffectClass;
use fln_comp::flbc::{ArgumentOwnership, ResultOwnership};
use fln_vm::extern_row::{
    ArgumentOwnership as ContractArgument, EffectClass as ContractEffect,
    Ownership as ContractOwnership, ResultOwnership as ContractResult,
};
use std::collections::BTreeMap;

#[derive(Default)]
pub(in crate::runtime) struct Store {
    checked: bool,
    next_adapter: u64,
    bindings: BTreeMap<Name, (IntrinsicBinding, Expr)>,
    words: [Option<WordLayout>; 2],
}

#[derive(Clone)]
struct WordLayout {
    logical: records::Shape,
    bits: records::Shape,
    finite: records::Shape,
    of_nat: Name,
    to_nat: Name,
}

fn c(label: &str) -> Expr {
    Expr::const_(name(label), Vec::new())
}

fn apply(head: Expr, arguments: impl IntoIterator<Item = Expr>) -> Expr {
    arguments.into_iter().fold(head, Expr::app)
}

fn constructor(shape: &records::ShapeConstructor, fields: impl IntoIterator<Item = Expr>) -> Expr {
    apply(Expr::const_(shape.name.clone(), Vec::new()), fields)
}

fn function(domains: &[Expr], result: Expr) -> Expr {
    domains.iter().rev().fold(result, |body, domain| {
        Expr::forall_e(Name::anonymous(), domain.clone(), body, BinderInfo::Default)
    })
}

fn source_type(value: ValueType) -> Result<Expr, IngressError> {
    Ok(c(match value {
        ValueType::Nat => "Nat",
        ValueType::Bool => "Bool",
        ValueType::String => "String",
        ValueType::Float => "Float",
        ValueType::Float32 => "Float32",
        ValueType::UInt32 => "UInt32",
        ValueType::UInt64 => "UInt64",
        // Only the private Float.scaleB signature uses an ABI-valued input;
        // its source argument is still the checked logical Int family.
        ValueType::Abi => "Int",
        _ => return Err(unsupported("Float primitive scalar interface")),
    }))
}

fn integer_constructor(requested: &Name) -> bool {
    requested == &name("Int.ofNat") || requested == &name("Int.negSucc")
}

/// The seed and imports share scalar signatures. Only the imported model
/// needs the ABI-shaped Int for scaleB and its integer constructors.
fn primitive_binding(requested: &Name) -> Result<IntrinsicBinding, IngressError> {
    if let Some(binding) = generated_source_intrinsic_binding(requested) {
        return Ok(binding);
    }
    let (arguments, result, kind) = if requested == &name("Float.scaleB") {
        (
            vec![ValueType::Float, ValueType::Abi],
            ValueType::Float,
            "opaque",
        )
    } else if requested == &name("Float32.scaleB") {
        (
            vec![ValueType::Float32, ValueType::Abi],
            ValueType::Float32,
            "opaque",
        )
    } else if integer_constructor(requested) {
        (vec![ValueType::Nat], ValueType::Abi, "ctor")
    } else {
        return Err(unsupported("Float generated primitive contract"));
    };
    let spelling = requested.to_display_string();
    let row = fln_vm::extern_table_generated::EXTERN_ROWS
        .iter()
        .find(|row| {
            row.name == spelling
                && row.kind == kind
                && row.levels == 0
                && row.arity as usize == arguments.len()
        })
        .ok_or_else(|| unsupported("Float generated boundary contract"))?;
    if ContractEffect::parse(row.effect).ok() != Some(ContractEffect::Pure) {
        return Err(unsupported("Float boundary effect contract"));
    }
    let ownership = ContractOwnership::parse(row.ownership)
        .map_err(|_| unsupported("Float boundary ownership contract"))?;
    let argument_ownership = ownership
        .argument_ownership(arguments.len())
        .map_err(|_| unsupported("Float boundary argument ownership"))?
        .into_iter()
        .map(|ownership| match ownership {
            ContractArgument::Borrowed => ArgumentOwnership::Borrowed,
            ContractArgument::Owned => ArgumentOwnership::Owned,
            ContractArgument::Unique => ArgumentOwnership::Unique,
            ContractArgument::Scalar => ArgumentOwnership::Scalar,
        })
        .collect();
    let result_ownership = match ownership
        .result_ownership()
        .map_err(|_| unsupported("Float boundary result ownership"))?
    {
        ContractResult::Owned => ResultOwnership::Owned,
        ContractResult::Borrowed => ResultOwnership::Borrowed,
        ContractResult::Scalar => ResultOwnership::Scalar,
        ContractResult::RawObject => ResultOwnership::RawObject,
    };
    Ok(IntrinsicBinding {
        name: requested.clone(),
        universe_arity: 0,
        row: row.id.to_owned(),
        arguments,
        argument_ownership,
        result,
        result_ownership,
        effect: EffectClass::Pure,
    })
}

impl Preparation<'_> {
    pub(crate) fn float_intrinsic_binding(&self, requested: &Name) -> Option<IntrinsicBinding> {
        self.floats
            .bindings
            .get(requested)
            .map(|(binding, _)| binding.clone())
    }

    pub(in crate::runtime) fn float_intrinsic_type(&self, requested: &Name) -> Option<Expr> {
        self.floats
            .bindings
            .get(requested)
            .map(|(_, type_)| type_.clone())
    }

    pub(in crate::runtime) fn imported_float_model(&mut self) -> Result<bool, IngressError> {
        self.tick()?;
        if !self.floats.checked {
            if !source_intrinsics::float::matches(
                self.environment,
                &mut self.externs,
                &mut self.implementations,
                &mut self.visited,
                self.limits,
            )? {
                return Ok(false);
            }
            self.floats.checked = true;
        }
        Ok(true)
    }

    fn float_native_type(&mut self, value: ValueType) -> Result<Expr, IngressError> {
        let label = match value {
            ValueType::UInt32 => "_fln_runtime_float_word32",
            ValueType::UInt64 => "_fln_runtime_float_word64",
            ValueType::Abi => "_fln_runtime_float_int",
            _ => return source_type(value),
        };
        self.tick()?;
        if self.environment.contains(&name(label)) {
            return Err(unsupported("Float private word carrier name collision"));
        }
        let type_ = c(label);
        let representation = (
            value,
            if value == ValueType::Abi {
                CallableResultOwnership::OwnedOrScalar
            } else {
                result_ownership(value)
            },
        );
        if let Some(known) = self.value_types.native.get(&type_) {
            if *known != representation {
                return Err(unsupported("Float private word carrier representation"));
            }
        } else {
            self.value_types.native.try_reserve(1).map_err(|_| {
                IngressError::AllocationFailure {
                    resource: IngressResource::ProgramTables,
                    requested: self.value_types.native.len().saturating_add(1),
                }
            })?;
            self.value_types
                .native
                .insert(type_.clone(), representation);
        }
        Ok(type_)
    }

    pub(super) fn float_bind_primitive(&mut self, requested: &Name) -> Result<Name, IngressError> {
        self.tick()?;
        if !self.floats.checked
            || !(source_intrinsics::float::is_primitive(requested)
                || integer_constructor(requested)
                || source_intrinsics::float::is_scientific_arithmetic(requested))
        {
            return Err(unsupported(
                "Float primitive requires its complete admitted model",
            ));
        }
        self.scalar_bind_primitive(requested, primitive_binding)
    }

    /// The private name of the native function behind `requested`, whose meaning the caller
    /// has checked.
    pub(in crate::runtime) fn scalar_bind_primitive(
        &mut self,
        requested: &Name,
        binding: impl FnOnce(&Name) -> Result<IntrinsicBinding, IngressError>,
    ) -> Result<Name, IngressError> {
        let private = Name::str(
            name("_fln_runtime_float_native"),
            requested.to_display_string(),
        );
        if self.floats.bindings.contains_key(&private) {
            return Ok(private);
        }
        if self.environment.contains(&private) {
            return Err(unsupported("Float private primitive name collision"));
        }
        let mut binding = binding(requested)?;
        let mut domains = Vec::new();
        for &argument in &binding.arguments {
            reserve(&mut domains, self.limits.max_application_args)?;
            domains.push(self.float_native_type(argument)?);
        }
        let result = self.float_native_type(binding.result)?;
        binding.name = private.clone();
        self.floats
            .bindings
            .insert(private.clone(), (binding, function(&domains, result)));
        Ok(private)
    }

    fn float_word_layout(&mut self, value: ValueType) -> Result<WordLayout, IngressError> {
        let (index, label) = match value {
            ValueType::UInt32 => (0, "UInt32"),
            ValueType::UInt64 => (1, "UInt64"),
            _ => return Err(unsupported("Float logical word width")),
        };
        if let Some(layout) = &self.floats.words[index] {
            return Ok(layout.clone());
        }
        let logical = self.io_checked_shape(c(label))?;
        let [word] = logical.constructors.as_slice() else {
            return Err(unsupported("Float logical word constructor"));
        };
        if word.tag != 0 || word.fields.len() != 1 {
            return Err(unsupported("Float logical word field"));
        }
        let bits = self.io_checked_shape(word.fields[0].clone())?;
        let [bit_constructor] = bits.constructors.as_slice() else {
            return Err(unsupported("Float logical BitVec constructor"));
        };
        if bit_constructor.tag != 0 || bit_constructor.fields.len() != 1 {
            return Err(unsupported("Float logical BitVec field"));
        }
        let finite = self.io_checked_shape(bit_constructor.fields[0].clone())?;
        let [fin_constructor] = finite.constructors.as_slice() else {
            return Err(unsupported("Float logical Fin constructor"));
        };
        if fin_constructor.tag != 0 || fin_constructor.fields != [c("Nat"), proofs::erased_type()] {
            return Err(unsupported("Float checked finite word bound"));
        }
        let of_nat = self.float_bind_primitive(&Name::str(name(label), "ofNat"))?;
        let to_nat = self.float_bind_primitive(&Name::str(name(label), "toNat"))?;
        let layout = WordLayout {
            logical,
            bits,
            finite,
            of_nat,
            to_nat,
        };
        self.floats.words[index] = Some(layout.clone());
        Ok(layout)
    }

    fn float_pack_word(&mut self, type_: ValueType, value: Expr) -> Result<Expr, IngressError> {
        if self.word_is_native(type_)? {
            return Ok(value);
        }
        let layout = self.float_word_layout(type_)?;
        let bits = Expr::proj(
            layout.logical.projection(&layout.logical.constructors[0]),
            0,
            value,
        );
        let finite = Expr::proj(
            layout.bits.projection(&layout.bits.constructors[0]),
            0,
            bits,
        );
        let natural = Expr::proj(
            layout.finite.projection(&layout.finite.constructors[0]),
            0,
            finite,
        );
        // The checked Fin bound supplies the range. The real ofNat extern
        // performs native boxing; no logical record is passed as a scalar.
        Ok(Expr::app(Expr::const_(layout.of_nat, Vec::new()), natural))
    }

    fn float_unpack_word(&mut self, type_: ValueType, value: Expr) -> Result<Expr, IngressError> {
        if self.word_is_native(type_)? {
            return Ok(value);
        }
        let layout = self.float_word_layout(type_)?;
        let natural = Expr::app(Expr::const_(layout.to_nat, Vec::new()), value);
        let finite = constructor(
            &layout.finite.constructors[0],
            [natural, proofs::erased_value()],
        );
        let bits = constructor(&layout.bits.constructors[0], [finite]);
        Ok(constructor(&layout.logical.constructors[0], [bits]))
    }

    /// The extern returns a Boolean scalar, whereas source Decidable values
    /// retain a constructor tag and one erased proof field. Reconstruct only
    /// this checked post-admission layout; never fabricate a logical proof.
    fn float_unpack_decision(&mut self, value: Expr) -> Result<(Expr, Expr), IngressError> {
        let shape = self.io_checked_shape(Expr::app(c("Decidable"), c("True")))?;
        let body = match shape.constructors.as_slice() {
            [no, yes] => {
                if no.original != name("Decidable.isFalse")
                    || no.tag != 0
                    || no.fields != [proofs::erased_type()]
                    || yes.original != name("Decidable.isTrue")
                    || yes.tag != 1
                    || yes.fields != [proofs::erased_type()]
                {
                    return Err(unsupported("Float logical decision layout"));
                }
                io_result::choose(
                    shape.source.clone(),
                    value,
                    constructor(no, [proofs::erased_value()]),
                    constructor(yes, [proofs::erased_value()]),
                )
            }
            [intro] => {
                if intro.original != name("Decidable.intro")
                    || intro.tag != 0
                    || intro.fields != [c("Bool"), proofs::erased_type()]
                {
                    return Err(unsupported("Float logical decision layout"));
                }
                constructor(intro, [value, proofs::erased_value()])
            }
            _ => return Err(unsupported("Float logical decision constructors")),
        };
        Ok((shape.source, body))
    }

    fn float_pack_int(&mut self, value: Expr) -> Result<Expr, IngressError> {
        let shape = self.io_checked_shape(c("Int"))?;
        let [positive, negative] = shape.constructors.as_slice() else {
            return Err(unsupported("Float logical Int constructors"));
        };
        if positive.original != name("Int.ofNat")
            || positive.tag != 0
            || positive.fields != [c("Nat")]
            || negative.original != name("Int.negSucc")
            || negative.tag != 1
            || negative.fields != [c("Nat")]
        {
            return Err(unsupported("Float logical Int layout"));
        }
        let native = self.float_native_type(ValueType::Abi)?;
        let positive = self.float_bind_primitive(&name("Int.ofNat"))?;
        let negative = self.float_bind_primitive(&name("Int.negSucc"))?;
        // A checked recursor selects exactly one field. Merely referencing
        // scaleB or partially applying it performs no integer conversion.
        Ok(apply(
            Expr::const_(name("Int.rec"), vec![Level::one()]),
            [
                Expr::lam(Name::anonymous(), c("Int"), native, BinderInfo::Default),
                Expr::const_(positive, Vec::new()),
                Expr::const_(negative, Vec::new()),
                value,
            ],
        ))
    }

    /// Round an exact rational in units of the least positive subnormal.
    /// Emit ordinary Golem arithmetic so calls with runtime parameters and
    /// partial applications retain VM limits and independent FLBC replay.
    fn scientific_adapter(
        &mut self,
        width: ScientificFloatWidth,
        arguments: &[Expr],
    ) -> Result<Expr, IngressError> {
        use fln_core::expr::FVarId;
        let (scalar, fraction, unit, convert, scale) = match width {
            ScientificFloatWidth::Float => ("Float", 52, 1074, "UInt64.toFloat", "Float.scaleB"),
            ScientificFloatWidth::Float32 => {
                ("Float32", 23, 149, "UInt64.toFloat32", "Float32.scaleB")
            }
        };
        let mut primitive = |label| {
            self.float_bind_primitive(&name(label))
                .map(|private| Expr::const_(private, Vec::new()))
        };
        let pow = primitive("Nat.pow")?;
        let mul = primitive("Nat.mul")?;
        let div = primitive("Nat.div")?;
        let add = primitive("Nat.add")?;
        let sub = primitive("Nat.sub")?;
        let rem = primitive("Nat.mod")?;
        let le = primitive("Nat.ble")?;
        let log = primitive("Nat.log2")?;
        let shl = primitive("Nat.shiftLeft")?;
        let word = primitive("UInt64.ofNat")?;
        let convert = primitive(convert)?;
        let scale = primitive(scale)?;
        let positive = primitive("Int.ofNat")?;
        let negative = primitive("Int.negSucc")?;

        // Build a closed function before applying the caller's expressions.
        // Strict lets share the power, numerator and divisor, and avoid
        // duplicating any evaluation of the three source arguments.
        let number = |n| Expr::lit(Literal::Nat(NatLit::from_u64(n)));
        let var = |label| Expr::fvar(FVarId(name(label)));
        let power = apply(pow, [number(10), var("e")]);
        let numerator = io_result::choose(
            c("Nat"),
            var("s"),
            apply(mul, [var("m"), var("power")]),
            var("m"),
        );
        let scaled = apply(shl.clone(), [numerator, number(unit)]);
        let denominator = io_result::choose(c("Nat"), var("s"), number(1), var("power"));
        // Saturating subtraction fixes subnormal spacing at one unit.
        let units = apply(div.clone(), [var("scaled"), var("denominator")]);
        let shift = apply(sub.clone(), [Expr::app(log, units), number(fraction)]);
        let divisor = apply(shl, [var("denominator"), var("shift")]);
        let quotient = apply(div.clone(), [var("scaled"), var("divisor")]);
        // For floor quotient q and divisor d, add floor((d - 1 + q%2)/2)
        // before division. An exact half rounds up precisely when q is odd.
        let odd = apply(rem, [quotient, number(2)]);
        let below = apply(sub.clone(), [var("divisor"), number(1)]);
        let bias = apply(div.clone(), [apply(add.clone(), [below, odd]), number(2)]);
        let rounded = apply(div, [apply(add, [var("scaled"), bias]), var("divisor")]);
        // Even a carry fits exactly (at most 2^53 or 2^24). Scaling once
        // therefore covers the normal boundary and overflow without a second
        // rounding of the significand.
        let significand = Expr::app(convert, Expr::app(word, rounded));
        // Keep the private Int representation local to each scaleB call.
        // Only a source-level scalar can cross the Boolean branch here.
        let mut body = io_result::choose(
            c(scalar),
            apply(le, [number(unit), var("shift")]),
            apply(
                scale.clone(),
                [
                    var("significand"),
                    Expr::app(
                        negative,
                        apply(sub.clone(), [number(unit - 1), var("shift")]),
                    ),
                ],
            ),
            apply(
                scale,
                [
                    var("significand"),
                    Expr::app(positive, apply(sub, [var("shift"), number(unit)])),
                ],
            ),
        );
        for (label, ty, value) in [
            ("significand", scalar, significand),
            ("divisor", "Nat", divisor),
            ("shift", "Nat", shift),
            ("denominator", "Nat", denominator),
            ("scaled", "Nat", scaled),
            ("power", "Nat", power),
        ] {
            body = body
                .abstract_fvar(&FVarId(name(label)), 0)
                .map_err(|_| unsupported("scientific let scope"))?;
            body = Expr::let_e(name(label), c(ty), value, body, false);
        }
        let domains = [c("Nat"), c("Bool"), c("Nat")];
        for (label, domain) in ["m", "s", "e"].into_iter().zip(&domains).rev() {
            body = body
                .abstract_fvar(&FVarId(name(label)), 0)
                .map_err(|_| unsupported("scientific parameter scope"))?;
            body = Expr::lam(name(label), domain.clone(), body, BinderInfo::Default);
        }
        self.float_adapter(function(&domains, c(scalar)), body, arguments)
    }

    pub(in crate::runtime) fn imported_float_call(
        &mut self,
        head: &Expr,
        arguments: &[Expr],
    ) -> Result<Option<Expr>, IngressError> {
        let ExprNode::Const {
            name: requested,
            levels,
        } = head.node()
        else {
            return Ok(None);
        };
        if !levels.is_empty() {
            return Ok(None);
        }
        let scientific = if requested == &name("Float.ofScientific") {
            Some(ScientificFloatWidth::Float)
        } else if requested == &name("Float32.ofScientific") {
            Some(ScientificFloatWidth::Float32)
        } else {
            None
        };
        if scientific.is_none() && !source_intrinsics::float::is_primitive(requested)
            || source_intrinsic_binding(self.environment, requested).is_some()
        {
            return Ok(None);
        }
        if let Some(replacement) = self.implemented_by_call(head, arguments)? {
            return Ok(Some(replacement));
        }
        if !self.imported_float_model()? {
            return Ok(None);
        }
        if let Some(width) = scientific {
            if arguments.len() > 3 {
                return Ok(None);
            }
            if let Some(literal) = self.float_literal(head, arguments)? {
                return Ok(Some(literal));
            }
            return self.scientific_adapter(width, arguments).map(Some);
        }
        let binding = primitive_binding(requested)?;
        if arguments.len() > binding.arguments.len() {
            return Ok(None);
        }
        let primitive = self.float_bind_primitive(requested)?;
        let decision = matches!(
            requested.leaf_view(),
            fln_core::name::LeafView::Str("decLt" | "decLe")
        );
        if decision && binding.result != ValueType::Bool {
            return Err(unsupported("Float native decision result contract"));
        }
        self.scalar_call(primitive, &binding, decision, arguments)
            .map(Some)
    }

    /// `primitive` over the arguments of a source call. Words of a width that is kept as a
    /// structure are converted on the way in and out.
    pub(in crate::runtime) fn scalar_call(
        &mut self,
        primitive: Name,
        binding: &IntrinsicBinding,
        decision: bool,
        arguments: &[Expr],
    ) -> Result<Expr, IngressError> {
        let needs_adapter = decision
            || binding
                .arguments
                .iter()
                .chain(std::iter::once(&binding.result))
                .any(|value| {
                    matches!(
                        value,
                        ValueType::UInt32 | ValueType::UInt64 | ValueType::Abi
                    )
                });
        if !needs_adapter {
            return Ok(apply(
                Expr::const_(primitive, Vec::new()),
                arguments.iter().cloned(),
            ));
        }
        let mut domains = Vec::new();
        let mut operands = Vec::new();
        for (index, &type_) in binding.arguments.iter().enumerate() {
            reserve(&mut domains, self.limits.max_application_args)?;
            reserve(&mut operands, self.limits.max_application_args)?;
            domains.push(source_type(type_)?);
            let index = u32::try_from(binding.arguments.len() - index - 1)
                .map_err(|_| unsupported("Float adapter binder scope"))?;
            let argument =
                Expr::bvar(index).map_err(|_| unsupported("Float adapter binder scope"))?;
            operands.push(if matches!(type_, ValueType::UInt32 | ValueType::UInt64) {
                self.float_pack_word(type_, argument)?
            } else if type_ == ValueType::Abi {
                self.float_pack_int(argument)?
            } else {
                argument
            });
        }
        let mut body = apply(Expr::const_(primitive, Vec::new()), operands);
        if matches!(binding.result, ValueType::UInt32 | ValueType::UInt64) {
            body = self.float_unpack_word(binding.result, body)?;
        }
        let result_type = if decision {
            let (type_, decision_body) = self.float_unpack_decision(body)?;
            body = decision_body;
            type_
        } else {
            source_type(binding.result)?
        };
        let type_ = function(&domains, result_type);
        for domain in domains.into_iter().rev() {
            body = Expr::lam(Name::anonymous(), domain, body, BinderInfo::Default);
        }
        self.float_adapter(type_, body, arguments)
    }

    fn float_adapter(
        &mut self,
        type_: Expr,
        body: Expr,
        arguments: &[Expr],
    ) -> Result<Expr, IngressError> {
        self.tick()?;
        let serial = self.floats.next_adapter;
        self.floats.next_adapter = serial
            .checked_add(1)
            .ok_or_else(|| unsupported("Float adapter identity"))?;
        let label = Name::num(name("_fln_runtime_float_scope"), serial);
        if self.environment.contains(&label) {
            return Err(unsupported("Float adapter name collision"));
        }
        // Keep strict public arguments outside projection discovery, including
        // partially applied and first-class word conversions.
        let wrapper = Expr::let_e(
            label,
            type_,
            body,
            Expr::bvar(0).map_err(|_| unsupported("Float adapter binder scope"))?,
            false,
        );
        Ok(apply(wrapper, arguments.iter().cloned()))
    }
}
