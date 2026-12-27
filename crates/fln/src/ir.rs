//! Native compilation of pure FIR to the pinned boxed IR.
//!
//! The existing FIR lowering and independently checked ownership pass supply
//! the register program. Internal value functions use a boxed calling convention;
//! the named entry has no parameters and returns the compiled expression value.
//! This is not the source declaration's unboxed/exported ABI, nor a certificate
//! of kernel admission or faithful byte identity. Module publication must bind
//! the entry and additional names to its own checked declaration/ABI contract.
//! `compile_source_definition` additionally exports closed Nat/String/Bool/Float/Float32,
//! fieldless enums, Unit and closed data with Nat/String/Bool or direct self fields, under
//! their source names and the pin's object/scalar conventions. Boolean fields
//! use the same packed-byte layout as their persisted compiler metadata.
//! Single-field wrappers erase to their primitive field in a singleton-layout
//! profile, including values passed through higher-order source parameters.
//! For closed values of parameterized wrappers the checked private entry
//! projects the sole field before lowering to the concrete result ABI.
//! Uniform sums with a leading nullary constructor can use boxed parameter
//! fields and direct recursion at closed Nat, String and Bool instantiations.
//! Type-dependent runtime carriers remain unsupported. Acyclic control flow preserves
//! reachable branches and their ownership cleanup; expansion is work/depth bounded.
//! Type/proof slots retain their original source positions.
//! Native unsigned-word, floating-point and hash operations bridge their scalar
//! ABI to boxed FIR values; logical UInt/BitVec/Fin records keep their checked
//! adapters. Float and Float32 remain owned heap boxes at every FIR boundary.
//! Closed source exports may use private boxed data and dictionaries internally.
//! Their object layouts receive private tags, preserving both tag and field-count
//! tests even when unrelated records share a source tag. Checked public data
//! reserves its canonical ordinal tags and field counts across the source ABI;
//! every other layout remains private. Arbitrary FIR cannot enable this profile
//! or claim the pin's source data representation.

use fln_comp::{fir, flbc};
use fln_core::name::Name;
use fln_olean::ir::{
    IrAlt, IrArg, IrBody, IrCtorInfo, IrDecl, IrExpr, IrExternEntry, IrLit, IrModule, IrNat,
    IrParam, IrStmt, IrTerminal, IrType,
};
use fln_olean::write::source::CompilerData;

pub(crate) mod computed;
mod constructor_flow;
mod field_forwarding;
pub(crate) use field_forwarding::indexed_nat_identity;
mod native_scalars;
mod recursive_signatures;
pub(crate) mod source_macros;
pub(crate) mod uniform_sums;

#[derive(Debug, Clone, Copy)]
pub struct CompileLimits {
    pub ownership: flbc::OwnershipLimits,
    pub max_work: u64,
}

impl Default for CompileLimits {
    fn default() -> Self {
        Self {
            ownership: flbc::OwnershipLimits::default(),
            max_work: 64_000_000,
        }
    }
}

#[derive(Debug)]
pub enum CompileError {
    Unsupported { what: &'static str },
    Limit,
    Allocation,
    Invariant { what: &'static str },
    Lowering(fir::LoweringError),
    Validation(fln_olean::ir_types::IrTypeValidationError),
}

impl std::fmt::Display for CompileError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Unsupported { what } => write!(f, "IR compilation does not support {what}"),
            Self::Limit => f.write_str("IR compilation work budget exhausted"),
            Self::Allocation => f.write_str("IR compilation allocation refused"),
            Self::Invariant { what } => write!(f, "IR compiler invariant: {what}"),
            Self::Lowering(error) => error.fmt(f),
            Self::Validation(error) => error.fmt(f),
        }
    }
}
impl std::error::Error for CompileError {}

type Result<T> = std::result::Result<T, CompileError>;
fn unsupported(what: &'static str) -> CompileError {
    CompileError::Unsupported { what }
}
fn invariant(what: &'static str) -> CompileError {
    CompileError::Invariant { what }
}

struct Budget(u64);
impl Budget {
    fn charge(&mut self, n: usize) -> Result<()> {
        self.0 = self.0.checked_sub(n as u64).ok_or(CompileError::Limit)?;
        Ok(())
    }

    fn charge_expression(&mut self, expression: &fln_core::expr::Expr) -> Result<()> {
        use fln_core::expr::ExprNode;
        let mut pending = vec![expression];
        while let Some(expression) = pending.pop() {
            self.charge(1)?;
            pending
                .try_reserve(3)
                .map_err(|_| CompileError::Allocation)?;
            match expression.node() {
                ExprNode::App { f, a } => pending.extend([f, a]),
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => pending.extend([binder_type, body]),
                ExprNode::LetE {
                    type_, value, body, ..
                } => pending.extend([type_, value, body]),
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => pending.push(expr),
                _ => {}
            }
        }
        Ok(())
    }
}

fn carrier(ty: fir::ValueType, internal_constructors: bool) -> Result<()> {
    match ty {
        fir::ValueType::Unit
        | fir::ValueType::Bool
        | fir::ValueType::Nat
        | fir::ValueType::String
        | fir::ValueType::Float
        | fir::ValueType::Float32
        | fir::ValueType::UInt32
        | fir::ValueType::UInt64
        | fir::ValueType::Closure(_) => Ok(()),
        fir::ValueType::Constructor if internal_constructors => Ok(()),
        _ => Err(unsupported("non-pure boxed carrier")),
    }
}

fn operand_policy(ty: fir::ValueType, policy: flbc::ArgumentOwnership) -> Result<()> {
    match policy {
        flbc::ArgumentOwnership::Unique => Err(unsupported("uniqueness preconditions")),
        flbc::ArgumentOwnership::Scalar
            if !matches!(
                ty,
                fir::ValueType::Unit | fir::ValueType::Bool | fir::ValueType::UInt32
            ) =>
        {
            Err(unsupported("unproved scalar operand"))
        }
        _ => Ok(()),
    }
}

fn signature(
    types: &[fir::ValueType],
    ownership: &[flbc::ArgumentOwnership],
    result: fir::ValueType,
    result_ownership: flbc::CallableResultOwnership,
    internal_constructors: bool,
    meter: &mut Budget,
) -> Result<()> {
    meter.charge(types.len().saturating_add(1))?;
    carrier(result, internal_constructors)?;
    let valid_result = match result {
        fir::ValueType::Unit | fir::ValueType::Bool | fir::ValueType::UInt32 => {
            result_ownership == flbc::CallableResultOwnership::Scalar
        }
        fir::ValueType::Nat => result_ownership == flbc::CallableResultOwnership::OwnedOrScalar,
        fir::ValueType::String
        | fir::ValueType::Float
        | fir::ValueType::Float32
        | fir::ValueType::UInt64
        | fir::ValueType::Closure(_)
        | fir::ValueType::Constructor => result_ownership == flbc::CallableResultOwnership::Owned,
        _ => false,
    };
    if !valid_result {
        return Err(unsupported("result carrier/ownership contract"));
    }
    if types.len() != ownership.len() {
        return Err(invariant("parameter ownership arity"));
    }
    for (ty, ownership) in types.iter().zip(ownership) {
        carrier(*ty, internal_constructors)?;
        match ownership {
            flbc::ArgumentOwnership::Unique => return Err(unsupported("uniqueness preconditions")),
            flbc::ArgumentOwnership::Scalar
                if !matches!(
                    ty,
                    fir::ValueType::Unit | fir::ValueType::Bool | fir::ValueType::UInt32
                ) =>
            {
                return Err(unsupported("unproved scalar parameter"));
            }
            _ => {}
        }
    }
    Ok(())
}

/// These operations already have pinned, generated native contracts. Keeping
/// the value types explicit prevents caller-authored FIR from applying a Nat
/// extern to a String merely by choosing a familiar row name.
fn native_signature(row: &str) -> Result<(&'static [fir::ValueType], fir::ValueType)> {
    use fir::ValueType::{Bool, Nat, String as Text};
    match row {
        "extern:Nat.add"
        | "extern:Nat.sub"
        | "extern:Nat.mul"
        | "extern:Nat.div"
        | "extern:Nat.mod"
        | "extern:Nat.gcd"
        | "extern:Nat.pow"
        | "extern:Nat.land"
        | "extern:Nat.lor"
        | "extern:Nat.xor"
        | "extern:Nat.shiftLeft"
        | "extern:Nat.shiftRight" => Ok((&[Nat, Nat], Nat)),
        "extern:Nat.pred" | "extern:Nat.log2" => Ok((&[Nat], Nat)),
        // fs_platform_bits_call verifies the fieldless Unit constructor and
        // rebuilds the checked Subtype around the native Nat after the call.
        "extern:System.Platform.getNumBits" => Ok((&[fir::ValueType::Constructor], Nat)),
        // Preparation has already checked the decision models and adapts
        // their scalar ABI tags to its private Decidable representation. At
        // the pin all three raw decision entries return UInt8, just like beq
        // and ble; no proof field crosses this native call or the source ABI.
        "extern:Nat.beq" | "extern:Nat.ble" | "extern:Nat.decEq" | "extern:Nat.decLe"
        | "extern:Nat.decLt" => Ok((&[Nat, Nat], Bool)),
        // Most native ABIs share the checked FIR ownership. The two consuming
        // Bootstrap predicates below use an explicit borrowed-to-owned bridge.
        "extern:String.append" | "extern:String.Internal.append" => Ok((&[Text, Text], Text)),
        "extern:String.length" | "extern:String.Internal.length" | "extern:String.utf8ByteSize" => {
            Ok((&[Text], Nat))
        }
        "extern:String.decEq" | "extern:String.Internal.isPrefixOf" => Ok((&[Text, Text], Bool)),
        "extern:String.Internal.isEmpty" => Ok((&[Text], Bool)),
        _ => {
            native_scalars::signature(row).ok_or_else(|| unsupported("native intrinsic signature"))
        }
    }
}

// Bootstrap.lean's raw declarations own their String arguments, unlike the
// generated Golem rows. This exception is deliberately exact: other native
// signatures continue to use their validated ownership contracts unchanged.
fn native_consumes_borrowed_strings(row: &str) -> bool {
    matches!(
        row,
        "extern:String.Internal.isEmpty" | "extern:String.Internal.isPrefixOf"
    )
}

fn native_argument_policies(
    operation: &str,
    arity: usize,
    meter: &mut Budget,
) -> Result<Vec<fln_vm::extern_row::ArgumentOwnership>> {
    meter.charge(fln_vm::extern_table_generated::EXTERN_ROWS.len())?;
    let row = fln_vm::extern_table_generated::EXTERN_ROWS
        .iter()
        .find(|row| row.name == operation)
        .ok_or_else(|| invariant("source ownership native row"))?;
    meter.charge(row.ownership.len())?;
    let contract = fln_vm::extern_row::Ownership::parse(row.ownership)
        .map_err(|_| invariant("source native ownership contract"))?;
    contract
        .argument_ownership(arity)
        .map_err(|_| invariant("source native argument ownership"))
}

fn native_name(row: &str) -> Result<Name> {
    native_signature(row)?;
    let generated = fln_vm::extern_table_generated::EXTERN_ROWS
        .iter()
        .find(|candidate| candidate.id == row)
        .ok_or_else(|| invariant("pinned native row"))?;
    Ok(Name::from_components(generated.name.split('.')))
}

fn validate_native(intrinsic: &fir::IntrinsicDecl, meter: &mut Budget) -> Result<()> {
    meter.charge(intrinsic.arguments.len().saturating_add(1))?;
    let (arguments, result) = native_signature(&intrinsic.row)?;
    if intrinsic.arguments != arguments
        || intrinsic.result != result
        || intrinsic.effect != fir::EffectClass::Pure
    {
        return Err(unsupported("native intrinsic type or effect contract"));
    }
    let row = fln_vm::extern_table_generated::EXTERN_ROWS
        .iter()
        .find(|row| row.id == intrinsic.row)
        .ok_or_else(|| invariant("pinned native row"))?;
    if row.effect != "pure" || row.entry_class != "standard" || row.entry_scope != "all" {
        return Err(unsupported("pinned native entry contract"));
    }
    let contract = fln_vm::extern_row::Ownership::parse(row.ownership)
        .map_err(|_| invariant("pinned native ownership"))?;
    let arguments = contract
        .argument_ownership(arguments.len())
        .map_err(|_| invariant("pinned native argument ownership"))?;
    let result = contract
        .result_ownership()
        .map_err(|_| invariant("pinned native result ownership"))?;
    if arguments.len() != intrinsic.argument_ownership.len()
        || arguments
            .iter()
            .zip(&intrinsic.argument_ownership)
            .any(|(expected, actual)| expected.as_str() != actual.token())
        || result.as_str() != intrinsic.result_ownership.token()
    {
        return Err(unsupported("native intrinsic ownership contract"));
    }
    Ok(())
}

/// A fixed-size set covers the pin's complete byte-sized constructor tag space.
/// Empty means that a register has not yet acquired a more precise shape fact.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct ConstructorTags([u64; 4]);

impl ConstructorTags {
    fn singleton(tag: u8) -> Self {
        let mut result = Self::default();
        result.0[usize::from(tag) / 64] = 1 << (tag % 64);
        result
    }
    fn insert(&mut self, tag: u8) {
        self.0[usize::from(tag) / 64] |= 1 << (tag % 64);
    }
    fn contains(self, tag: u8) -> bool {
        self.0[usize::from(tag) / 64] & (1 << (tag % 64)) != 0
    }
    fn without(mut self, tag: u8) -> Self {
        self.0[usize::from(tag) / 64] &= !(1 << (tag % 64));
        self
    }
    fn is_empty(self) -> bool {
        self == Self::default()
    }
}

/// Checked closed data reserves its ordinal tags and field layouts; other
/// layouts stay private and boxed. The Golem producer still uses source-order
/// object slots, so packed public fields require an explicit mapping at both
/// construction and projection rather than an unchecked object cast.
/// Assigning private tags by the *whole* layout preserves the VM's shape tests:
/// two constructors with tag zero but different field counts must stay distinct.
struct InternalConstructors {
    type_name: Name,
    layouts: std::collections::BTreeMap<(u8, u16), u8>,
    packed: std::collections::BTreeMap<u8, PackedConstructor>,
    unboxed: bool,
    /// A generated replacement's record parameters all belong to this
    /// family. The unpacked word records added later are private.
    word_family: Option<ConstructorTags>,
    tags: ConstructorTags,
}

#[derive(Clone, Copy)]
enum ConstructorField {
    Object(u16),
    Bool(u16),
    Word(u16),
}

struct PackedConstructor {
    fields: Vec<ConstructorField>,
    objects: u16,
    bytes: u16,
}

impl PackedConstructor {
    fn from_fields(fields: &[IrType], meter: &mut Budget) -> Result<Option<Self>> {
        meter.charge(fields.len())?;
        if !fields.contains(&IrType::UInt8) && !fields.contains(&IrType::UInt64) {
            return Ok(None);
        }
        // ToImpureType groups scalars by decreasing width, preserving the
        // source order within each group. Object indices are independent.
        meter.charge(fields.len())?;
        let width = u16::try_from(u64::BITS / u8::BITS).map_err(|_| CompileError::Limit)?;
        let mut word = 0_u16;
        let bytes = u16::try_from(fields.iter().filter(|ty| **ty == IrType::UInt64).count())
            .ok()
            .and_then(|count| count.checked_mul(width))
            .ok_or(CompileError::Limit)?;
        let mut layout = Self {
            fields: Vec::new(),
            objects: 0,
            bytes,
        };
        layout
            .fields
            .try_reserve_exact(fields.len())
            .map_err(|_| CompileError::Allocation)?;
        for ty in fields {
            let field = if *ty == IrType::UInt8 {
                let field = ConstructorField::Bool(layout.bytes);
                layout.bytes = layout.bytes.checked_add(1).ok_or(CompileError::Limit)?;
                field
            } else if *ty == IrType::UInt64 {
                let field = ConstructorField::Word(word);
                word = word.checked_add(width).ok_or(CompileError::Limit)?;
                field
            } else {
                let field = ConstructorField::Object(layout.objects);
                layout.objects = layout.objects.checked_add(1).ok_or(CompileError::Limit)?;
                field
            };
            layout.fields.push(field);
        }
        Ok(Some(layout))
    }
}

impl InternalConstructors {
    fn tag(&self, tag: u8, fields: u16) -> Result<u8> {
        self.layouts
            .get(&(tag, fields))
            .copied()
            .ok_or_else(|| unsupported("unproved internal constructor layout"))
    }
    fn info(&self, tag: u8, fields: u16) -> IrCtorInfo {
        let (objects, bytes) = self
            .packed
            .get(&tag)
            .map_or((fields, 0), |layout| (layout.objects, layout.bytes));
        IrCtorInfo {
            name: Name::num(self.type_name.clone(), u64::from(tag)),
            cidx: u64::from(tag),
            size: u64::from(objects),
            usize: 0,
            ssize: u64::from(bytes),
        }
    }

    fn field(&self, tag: u8, index: u16) -> Result<ConstructorField> {
        match self.packed.get(&tag) {
            Some(layout) => layout
                .fields
                .get(usize::from(index))
                .copied()
                .ok_or_else(|| invariant("packed constructor field")),
            None => Ok(ConstructorField::Object(index)),
        }
    }
}

#[derive(Clone, Copy)]
struct Value {
    index: u64,
    owned: bool,
    natural: Option<u64>,
    constructor_tags: ConstructorTags,
}

struct Function<'a> {
    names: &'a [Name],
    registers: Vec<Option<Value>>,
    next: u64,
    stmts: Vec<IrStmt>,
    constructors: &'a InternalConstructors,
    meter: &'a mut Budget,
}

impl Function<'_> {
    fn emit(&mut self, stmt: IrStmt) -> Result<()> {
        self.meter.charge(1)?;
        self.stmts
            .try_reserve(1)
            .map_err(|_| CompileError::Allocation)?;
        self.stmts.push(stmt);
        Ok(())
    }
    fn get(&self, r: flbc::Register) -> Result<Value> {
        self.registers
            .get(usize::from(r.get()))
            .copied()
            .flatten()
            .ok_or_else(|| invariant("empty register"))
    }
    fn take(&mut self, r: flbc::Register) -> Result<Value> {
        self.registers
            .get_mut(usize::from(r.get()))
            .and_then(Option::take)
            .ok_or_else(|| invariant("empty consumed register"))
    }
    fn retain(&mut self, value: Value) -> Result<()> {
        self.emit(IrStmt::Inc {
            x: value.index,
            n: 1,
            checked: true,
            persistent: false,
        })
    }
    fn drop_value(&mut self, value: Value) -> Result<()> {
        if value.owned {
            self.emit(IrStmt::Dec {
                x: value.index,
                n: 1,
                checked: true,
                persistent: false,
            })?;
        }
        Ok(())
    }
    fn set(&mut self, r: flbc::Register, value: Value) -> Result<()> {
        let slot = self
            .registers
            .get_mut(usize::from(r.get()))
            .ok_or_else(|| invariant("destination register"))?;
        let old = slot.replace(value);
        if let Some(old) = old {
            self.drop_value(old)?;
        }
        Ok(())
    }
    fn bind(&mut self, ty: IrType, expr: IrExpr) -> Result<Value> {
        let index = self.next;
        self.next = self.next.checked_add(1).ok_or(CompileError::Limit)?;
        let natural = match &expr {
            IrExpr::Lit(IrLit::Num(IrNat::Small(value))) => Some(*value),
            _ => None,
        };
        self.emit(IrStmt::VDecl { x: index, ty, expr })?;
        Ok(Value {
            index,
            owned: true,
            natural,
            constructor_tags: ConstructorTags::default(),
        })
    }
    fn name(&self, id: flbc::FunctionId) -> Result<Name> {
        self.names
            .get(id.get() as usize)
            .cloned()
            .ok_or_else(|| invariant("callee name"))
    }
    fn snapshot(&mut self) -> Result<Vec<Option<Value>>> {
        self.meter.charge(self.registers.len())?;
        let mut saved = Vec::new();
        saved
            .try_reserve_exact(self.registers.len())
            .map_err(|_| CompileError::Allocation)?;
        saved.extend_from_slice(&self.registers);
        Ok(saved)
    }
    fn refine_constructor(&mut self, index: u64, tags: ConstructorTags) -> Result<()> {
        self.meter.charge(self.registers.len())?;
        for value in self.registers.iter_mut().flatten() {
            if value.index == index {
                value.constructor_tags = tags;
            }
        }
        Ok(())
    }
    fn args(
        &mut self,
        args: &[flbc::Register],
        ownership: &[flbc::ArgumentOwnership],
        boxed: bool,
    ) -> Result<Vec<IrArg>> {
        if args.len() != ownership.len() {
            return Err(invariant("call argument arity"));
        }
        self.meter.charge(args.len())?;
        let mut out = Vec::new();
        out.try_reserve_exact(args.len())
            .map_err(|_| CompileError::Allocation)?;
        // Borrowed arguments can alias an owned operand transferred later in
        // the same call. Read all variables before invalidating any register.
        for (r, policy) in args.iter().zip(ownership) {
            let value = self.get(*r)?;
            if boxed && !policy.consumes() {
                self.retain(value)?;
            }
            out.push(IrArg::Var(value.index));
        }
        for (r, policy) in args.iter().zip(ownership) {
            if policy.consumes() {
                self.take(*r)?;
            }
        }
        Ok(out)
    }
    fn call(
        &mut self,
        function: Name,
        args: &[flbc::Register],
        ownership: &[flbc::ArgumentOwnership],
    ) -> Result<Value> {
        self.call_typed(function, args, ownership, IrType::TObject, None)
    }
    fn call_typed(
        &mut self,
        function: Name,
        args: &[flbc::Register],
        ownership: &[flbc::ArgumentOwnership],
        result: IrType,
        native_arguments: Option<&[fir::ValueType]>,
    ) -> Result<Value> {
        // Golem keeps each borrowed operand alive for the whole call. The
        // same register may also supply a consuming operand, whose callee
        // can drop it before reading the borrow. Preserve that lifetime even
        // when this caller no longer owns a separate reference afterwards.
        self.meter.charge(args.len())?;
        let mut borrowed = Vec::new();
        borrowed
            .try_reserve_exact(args.len())
            .map_err(|_| CompileError::Allocation)?;
        for (r, policy) in args.iter().zip(ownership) {
            if !policy.consumes() {
                let value = self.get(*r)?;
                self.retain(value)?;
                borrowed.push(Value {
                    owned: true,
                    ..value
                });
            }
        }
        let mut args = self.args(args, ownership, false)?;
        if let Some(types) = native_arguments {
            if types.len() != args.len() {
                return Err(invariant("native scalar argument arity"));
            }
            for (arg, ty) in args.iter_mut().zip(types) {
                if let Some((scalar, _)) = native_scalars::representation(*ty) {
                    let IrArg::Var(x) = arg else {
                        return Err(invariant("native scalar argument"));
                    };
                    let value = self.bind(scalar, IrExpr::Unbox { x: *x })?;
                    *arg = IrArg::Var(value.index);
                }
            }
        }
        let constant = args.is_empty();
        let call = if native_arguments.is_some() && self.constructors.word_family.is_some() {
            computed::word_call(function, args, self.meter)?
        } else {
            IrExpr::Fap { function, args }
        };
        let result = self.bind(result, call)?;
        // A nullary FAP loads a borrowed value from the interpreter's
        // constant cache. FLBC calls return an owned value instead.
        if constant {
            self.retain(result)?;
        }
        for value in borrowed {
            self.drop_value(value)?;
        }
        Ok(result)
    }
    fn finish(&mut self, value: Value) -> Result<IrBody> {
        if !value.owned {
            self.retain(value)?;
        }
        for i in 0..self.registers.len() {
            self.meter.charge(1)?;
            if let Some(other) = self.registers[i].take() {
                self.drop_value(other)?;
            }
        }
        Ok(IrBody {
            stmts: std::mem::take(&mut self.stmts),
            terminal: Box::new(IrTerminal::Ret(IrArg::Var(value.index))),
        })
    }
}

fn compile_function(
    function: &flbc::Function,
    names: &[Name],
    constructors: &InternalConstructors,
    constructor_parameters: Option<&[ConstructorTags]>,
    meter: &mut Budget,
) -> Result<IrDecl> {
    if function.parameter_ownership.len() != usize::from(function.arity)
        || constructor_parameters
            .is_some_and(|parameters| parameters.len() != function.parameter_ownership.len())
    {
        return Err(invariant("constructor parameter facts arity"));
    }
    meter.charge(usize::from(function.register_count))?;
    let mut registers = Vec::new();
    registers
        .try_reserve_exact(usize::from(function.register_count))
        .map_err(|_| CompileError::Allocation)?;
    registers.resize(usize::from(function.register_count), None);
    let mut params = Vec::new();
    for (i, policy) in function.parameter_ownership.iter().enumerate() {
        let borrow = !policy.consumes();
        registers[i] = Some(Value {
            index: i as u64 + 1,
            owned: !borrow,
            natural: None,
            constructor_tags: constructor_parameters
                .map_or_else(ConstructorTags::default, |parameters| parameters[i]),
        });
        params.push(IrParam {
            x: i as u64 + 1,
            borrow,
            ty: IrType::TObject,
        });
    }
    let name = names
        .get(function.id.get() as usize)
        .cloned()
        .ok_or_else(|| invariant("function name"))?;
    let mut out = Function {
        names,
        registers,
        next: u64::from(function.arity) + 1,
        stmts: Vec::new(),
        constructors,
        meter,
    };
    let mut active = Vec::new();
    out.meter.charge(function.code.len())?;
    active
        .try_reserve_exact(function.code.len())
        .map_err(|_| CompileError::Allocation)?;
    active.resize(function.code.len(), false);
    let body = compile_body(function, &mut out, 0, &mut active, 0)?;
    Ok(IrDecl::Function {
        name,
        params,
        result: IrType::TObject,
        body,
        sorry_dep: None,
    })
}

/// FLBC has already passed its independent ownership check. Branch expansion
/// copies only the compile-time register map; each runtime path retains its
/// original moves and drops. Global variable numbering is shared by all arms,
/// matching the pin's declaration-wide uniqueness rule.
fn compile_body(
    function: &flbc::Function,
    out: &mut Function<'_>,
    start: usize,
    active: &mut [bool],
    depth: usize,
) -> Result<IrBody> {
    if depth >= 128 {
        return Err(CompileError::Limit);
    }
    let mut path = Vec::new();
    let result = (|| {
        let mut pc = start;
        loop {
            let visiting = active
                .get_mut(pc)
                .ok_or_else(|| invariant("control-flow target"))?;
            if *visiting {
                return Err(unsupported("cyclic control-flow graph"));
            }
            *visiting = true;
            path.try_reserve(1).map_err(|_| CompileError::Allocation)?;
            path.push(pc);
            let instruction = function
                .code
                .get(pc)
                .ok_or_else(|| invariant("control-flow instruction"))?;
            out.meter.charge(1)?;
            use flbc::Instruction as I;
            match instruction {
                I::Nat { dst, value } => {
                    let v = out.bind(
                        IrType::TObject,
                        IrExpr::Lit(IrLit::Num(IrNat::Small(*value))),
                    )?;
                    out.set(*dst, v)?;
                }
                I::NatBig { dst, limbs_le } => {
                    out.meter.charge(limbs_le.len())?;
                    // FLBC boxes naturals above the tagged range. IR uses
                    // the entire u64 range before switching to limbs.
                    let nat = match limbs_le.as_slice() {
                        [word] => IrNat::Small(*word),
                        _ => IrNat::Big(limbs_le.clone()),
                    };
                    let v = out.bind(IrType::TObject, IrExpr::Lit(IrLit::Num(nat)))?;
                    out.set(*dst, v)?;
                }
                I::String { dst, value } => {
                    out.meter.charge(value.len())?;
                    let v = out.bind(IrType::Object, IrExpr::Lit(IrLit::Str(value.clone())))?;
                    out.set(*dst, v)?;
                }
                I::Copy { dst, src } => {
                    let v = out.get(*src)?;
                    out.retain(v)?;
                    out.set(*dst, Value { owned: true, ..v })?;
                }
                I::Move { dst, src } => {
                    let v = out.take(*src)?;
                    if !v.owned {
                        out.retain(v)?;
                    }
                    out.set(*dst, Value { owned: true, ..v })?;
                }
                I::Drop { src } => {
                    let v = out.take(*src)?;
                    out.drop_value(v)?;
                }
                I::Ctor {
                    dst,
                    tag,
                    fields,
                    scalar_bytes,
                } => {
                    if !scalar_bytes.is_empty() {
                        return Err(unsupported("internal constructor scalar payload"));
                    }
                    let field_count =
                        u16::try_from(fields.len()).map_err(|_| CompileError::Limit)?;
                    let tag = out.constructors.tag(*tag, field_count)?;
                    // FIR constructors borrow fields; IR constructors consume
                    // them. Keep an independent owner for every stored slot,
                    // including repeated aliases and captured closures.
                    out.meter.charge(fields.len())?;
                    let mut value = if out.constructors.unboxed {
                        let [field] = fields.as_slice() else {
                            return Err(invariant("unboxed constructor field"));
                        };
                        let value = out.get(*field)?;
                        out.retain(value)?;
                        Value {
                            owned: true,
                            ..value
                        }
                    } else {
                        let mut args = Vec::new();
                        args.try_reserve_exact(fields.len())
                            .map_err(|_| CompileError::Allocation)?;
                        let mut scalars = Vec::new();
                        scalars
                            .try_reserve_exact(fields.len())
                            .map_err(|_| CompileError::Allocation)?;
                        for (index, field) in fields.iter().enumerate() {
                            let value = out.get(*field)?;
                            match out.constructors.field(tag, index as u16)? {
                                ConstructorField::Object(_) => {
                                    out.retain(value)?;
                                    args.push(IrArg::Var(value.index));
                                }
                                ConstructorField::Bool(offset) => {
                                    let value =
                                        out.bind(IrType::UInt8, IrExpr::Unbox { x: value.index })?;
                                    scalars.push((offset, value.index, IrType::UInt8));
                                }
                                ConstructorField::Word(offset) => {
                                    let value = out.bind(
                                        IrType::UInt64,
                                        IrExpr::Fap {
                                            function: computed::pack_name(
                                                &out.constructors.type_name,
                                            ),
                                            args: vec![IrArg::Var(value.index)],
                                        },
                                    )?;
                                    scalars.push((offset, value.index, IrType::UInt64));
                                }
                            }
                        }
                        let info = out.constructors.info(tag, field_count);
                        let object_count = info.size;
                        let value = out.bind(
                            if fields.is_empty() {
                                IrType::Tagged
                            } else {
                                IrType::Object
                            },
                            IrExpr::Ctor { info, args },
                        )?;
                        for (offset, y, ty) in scalars {
                            out.emit(IrStmt::SSet {
                                x: value.index,
                                i: object_count,
                                offset: u64::from(offset),
                                y,
                                ty,
                            })?;
                        }
                        value
                    };
                    value.constructor_tags = ConstructorTags::singleton(tag);
                    out.set(*dst, value)?;
                }
                I::CtorTest {
                    dst,
                    src,
                    expected_tag,
                    expected_fields,
                } => {
                    let tag = out.constructors.tag(*expected_tag, *expected_fields)?;
                    let source = out.get(*src)?;
                    let possible = if source.constructor_tags.is_empty() {
                        out.constructors.tags
                    } else {
                        source.constructor_tags
                    };
                    let matched = ConstructorTags::singleton(tag);
                    if !possible.contains(tag) || possible == matched {
                        let value = out.bind(
                            IrType::Tagged,
                            IrExpr::Lit(IrLit::Num(IrNat::Small(u64::from(possible == matched)))),
                        )?;
                        out.set(*dst, value)?;
                    } else {
                        // Split while the borrowed source is alive. Its register
                        // may be dropped or overwritten before the later branch
                        // reads the independently stored Boolean result.
                        let saved = out.snapshot()?;
                        let prefix = std::mem::take(&mut out.stmts);
                        out.refine_constructor(source.index, matched)?;
                        let value =
                            out.bind(IrType::Tagged, IrExpr::Lit(IrLit::Num(IrNat::Small(1))))?;
                        out.set(*dst, value)?;
                        let yes = compile_body(function, out, pc + 1, active, depth + 1)?;
                        out.registers = saved;
                        out.refine_constructor(source.index, possible.without(tag))?;
                        let value =
                            out.bind(IrType::Tagged, IrExpr::Lit(IrLit::Num(IrNat::Small(0))))?;
                        out.set(*dst, value)?;
                        let no = compile_body(function, out, pc + 1, active, depth + 1)?;
                        return Ok(IrBody {
                            stmts: prefix,
                            terminal: Box::new(IrTerminal::Case {
                                type_name: out.constructors.type_name.clone(),
                                x: source.index,
                                x_type: IrType::TObject,
                                alts: vec![
                                    IrAlt::Ctor {
                                        info: out.constructors.info(tag, *expected_fields),
                                        body: yes,
                                    },
                                    IrAlt::Default { body: no },
                                ],
                            }),
                        });
                    }
                }
                I::CtorField {
                    dst,
                    src,
                    expected_tag,
                    expected_fields,
                    field,
                } => {
                    let tag = out.constructors.tag(*expected_tag, *expected_fields)?;
                    if field >= expected_fields {
                        return Err(invariant("constructor projection field"));
                    }
                    let source = out.get(*src)?;
                    let possible = if source.constructor_tags.is_empty() {
                        out.constructors.tags
                    } else {
                        source.constructor_tags
                    };
                    if !possible.contains(tag) {
                        return Err(unsupported("internal constructor projection shape"));
                    }
                    let matched = ConstructorTags::singleton(tag);
                    let prefix = if possible != matched {
                        Some(std::mem::take(&mut out.stmts))
                    } else {
                        None
                    };
                    out.refine_constructor(source.index, matched)?;
                    // IR projection borrows the field. The FLBC instruction
                    // returns an owner, which must survive releasing its parent
                    // or replacing the source register with the field itself.
                    let mut borrowed = true;
                    let value = if out.constructors.unboxed {
                        // The only constructor is erased to its field. The
                        // checked singleton domain also removes every tag
                        // guard: a large Nat or String has no wrapper header.
                        Value {
                            owned: true,
                            constructor_tags: ConstructorTags::default(),
                            ..source
                        }
                    } else {
                        match out.constructors.field(tag, *field)? {
                            ConstructorField::Object(index) => out.bind(
                                IrType::TObject,
                                IrExpr::Proj {
                                    i: u64::from(index),
                                    x: source.index,
                                },
                            )?,
                            ConstructorField::Bool(offset) => {
                                let value = out.bind(
                                    IrType::UInt8,
                                    IrExpr::SProj {
                                        n: out.constructors.info(tag, *expected_fields).size,
                                        offset: u64::from(offset),
                                        x: source.index,
                                    },
                                )?;
                                out.bind(
                                    IrType::Tagged,
                                    IrExpr::Box {
                                        ty: IrType::UInt8,
                                        x: value.index,
                                    },
                                )?
                            }
                            ConstructorField::Word(offset) => {
                                let value = out.bind(
                                    IrType::UInt64,
                                    IrExpr::SProj {
                                        n: out.constructors.info(tag, *expected_fields).size,
                                        offset: u64::from(offset),
                                        x: source.index,
                                    },
                                )?;
                                // Rebuilding the logical UInt64 creates a new
                                // owner, unlike borrowing an object field.
                                borrowed = false;
                                out.bind(
                                    IrType::Object,
                                    IrExpr::Fap {
                                        function: computed::unpack_name(
                                            &out.constructors.type_name,
                                        ),
                                        args: vec![IrArg::Var(value.index)],
                                    },
                                )?
                            }
                        }
                    };
                    if borrowed {
                        out.retain(value)?;
                    }
                    out.set(*dst, value)?;
                    if let Some(prefix) = prefix {
                        let body = compile_body(function, out, pc + 1, active, depth + 1)?;
                        // A checked source projection selects its constructor.
                        // Retain a runtime tag guard before the unchecked pin
                        // projection when calls have hidden the precise shape.
                        // A wrong tag cannot reach an out-of-bounds field read.
                        return Ok(IrBody {
                            stmts: prefix,
                            terminal: Box::new(IrTerminal::Case {
                                type_name: out.constructors.type_name.clone(),
                                x: source.index,
                                x_type: IrType::TObject,
                                alts: vec![
                                    IrAlt::Ctor {
                                        info: out.constructors.info(tag, *expected_fields),
                                        body,
                                    },
                                    IrAlt::Default {
                                        body: IrBody {
                                            stmts: Vec::new(),
                                            terminal: Box::new(IrTerminal::Unreachable),
                                        },
                                    },
                                ],
                            }),
                        });
                    }
                }
                I::Call {
                    dst,
                    function,
                    args,
                    argument_ownership,
                    ..
                } => {
                    let function = out.name(*function)?;
                    let v = out.call(function, args, argument_ownership)?;
                    out.set(*dst, v)?;
                }
                I::Intrinsic {
                    dst,
                    row,
                    args,
                    argument_ownership,
                    ..
                } => {
                    let (arguments, result) = native_signature(row)?;
                    let function = native_name(row)?;
                    let ty = if let Some((scalar, _)) = native_scalars::representation(result) {
                        scalar
                    } else {
                        match result {
                            fir::ValueType::Nat => IrType::TObject,
                            fir::ValueType::String => IrType::Object,
                            _ => return Err(invariant("native result carrier")),
                        }
                    };
                    let mut value = if native_consumes_borrowed_strings(row) {
                        // Each borrowed occurrence donates its own retained
                        // owner to the consuming native ABI, including aliases.
                        // The callee releases those donations: a post-call Dec
                        // here would invalidate the still-live FIR operands.
                        let args = out.args(args, argument_ownership, true)?;
                        out.bind(ty, IrExpr::Fap { function, args })?
                    } else {
                        out.call_typed(function, args, argument_ownership, ty, Some(arguments))?
                    };
                    if let Some((scalar, boxed)) = native_scalars::representation(result) {
                        value = out.bind(
                            boxed,
                            IrExpr::Box {
                                ty: scalar,
                                x: value.index,
                            },
                        )?;
                    }
                    out.set(*dst, value)?;
                }
                I::Closure {
                    dst,
                    function,
                    captures,
                    capture_ownership,
                } => {
                    // Applying a closure consumes all arguments, including its
                    // captures. The boxed entry releases the base's borrows.
                    let function = Name::str(out.name(*function)?, "_boxed");
                    let args = out.args(captures, capture_ownership, true)?;
                    let v = out.bind(IrType::Object, IrExpr::Pap { function, args })?;
                    out.set(*dst, v)?;
                }
                I::Apply {
                    dst,
                    closure,
                    args,
                    argument_ownership,
                    ..
                } => {
                    let closure = out.get(*closure)?;
                    out.retain(closure)?;
                    let args = out.args(args, argument_ownership, true)?;
                    let v = out.bind(
                        IrType::TObject,
                        IrExpr::Ap {
                            x: closure.index,
                            args,
                        },
                    )?;
                    out.set(*dst, v)?;
                }
                I::TailCall {
                    function,
                    args,
                    argument_ownership,
                    ..
                } => {
                    let function = out.name(*function)?;
                    let v = out.call(function, args, argument_ownership)?;
                    return out.finish(v);
                }
                I::TailApply {
                    closure,
                    args,
                    argument_ownership,
                    ..
                } => {
                    let closure = out.get(*closure)?;
                    out.retain(closure)?;
                    let args = out.args(args, argument_ownership, true)?;
                    let v = out.bind(
                        IrType::TObject,
                        IrExpr::Ap {
                            x: closure.index,
                            args,
                        },
                    )?;
                    return out.finish(v);
                }
                I::Return { src } => {
                    let v = out.take(*src)?;
                    return out.finish(v);
                }
                I::Jump { target } => {
                    pc = usize::try_from(target.get()).map_err(|_| CompileError::Limit)?;
                    continue;
                }
                I::JumpIfZero {
                    cond,
                    zero,
                    nonzero,
                } => {
                    let condition = out.get(*cond)?;
                    if let Some(value) = condition.natural {
                        pc = usize::try_from(if value == 0 { zero } else { nonzero }.get())
                            .map_err(|_| CompileError::Limit)?;
                        continue;
                    }
                    let saved = out.snapshot()?;
                    let prefix = std::mem::take(&mut out.stmts);
                    let zero = compile_body(
                        function,
                        out,
                        usize::try_from(zero.get()).map_err(|_| CompileError::Limit)?,
                        active,
                        depth + 1,
                    )?;
                    out.registers = saved;
                    let nonzero = compile_body(
                        function,
                        out,
                        usize::try_from(nonzero.get()).map_err(|_| CompileError::Limit)?,
                        active,
                        depth + 1,
                    )?;
                    // The FIR validator admits only Nat/Bool conditions. Zero is
                    // the scalar tag zero for both. Every positive Nat, including
                    // heap magnitudes, takes the default arm, as does Bool.true.
                    return Ok(IrBody {
                        stmts: prefix,
                        terminal: Box::new(IrTerminal::Case {
                            type_name: Name::from_components(["Nat"]),
                            x: condition.index,
                            x_type: IrType::TObject,
                            alts: vec![
                                IrAlt::Ctor {
                                    info: IrCtorInfo {
                                        name: Name::from_components(["Nat", "zero"]),
                                        cidx: 0,
                                        size: 0,
                                        usize: 0,
                                        ssize: 0,
                                    },
                                    body: zero,
                                },
                                IrAlt::Default { body: nonzero },
                            ],
                        }),
                    });
                }
                _ => {
                    return Err(unsupported("instruction outside the pure boxed subset"));
                }
            }
            pc = pc.checked_add(1).ok_or(CompileError::Limit)?;
        }
    })();
    for pc in path {
        active[pc] = false;
    }
    result
}

/// The source profile's native scalars and their pinned boxed carriers.
/// Float32 owns an object just like Float; its narrow payload is not a tag.
fn source_scalar_box(ty: &IrType) -> Option<IrType> {
    match ty {
        IrType::UInt8 => Some(IrType::Tagged),
        IrType::Float | IrType::Float32 | IrType::UInt64 => Some(IrType::Object),
        _ => None,
    }
}

fn boxed_wrapper(declaration: &IrDecl, meter: &mut Budget) -> Result<IrDecl> {
    let (name, params, result) = match declaration {
        IrDecl::Function {
            name,
            params,
            result,
            ..
        }
        | IrDecl::Extern {
            name,
            params,
            result,
            ..
        } => (name, params, result),
    };
    meter.charge(params.len().saturating_mul(3).saturating_add(1))?;
    let mut next = params.len() as u64 + 1;
    let mut stmts = Vec::new();
    let mut args = Vec::new();
    // Extern adapters pass each boxed non-scalar slot through to the
    // original telescope, including type parameters. Replacing a slot by
    // erased and releasing its owner here changes the pin's adapter.
    let external = matches!(declaration, IrDecl::Extern { .. });
    for p in params {
        args.push(if p.ty == IrType::Erased && !external {
            IrArg::Erased
        } else if source_scalar_box(&p.ty).is_some() {
            let x = next;
            next = next.checked_add(1).ok_or(CompileError::Limit)?;
            stmts.push(IrStmt::VDecl {
                x,
                ty: p.ty.clone(),
                expr: IrExpr::Unbox { x: p.x },
            });
            IrArg::Var(x)
        } else {
            IrArg::Var(p.x)
        });
    }
    let called = next;
    next = next.checked_add(1).ok_or(CompileError::Limit)?;
    stmts.push(IrStmt::VDecl {
        x: called,
        ty: result.clone(),
        expr: IrExpr::Fap {
            function: name.clone(),
            args,
        },
    });
    // ExplicitRC releases borrowed call operands in reverse argument order.
    // An Object is always a reference. A TObject may also be an immediate.
    for p in params.iter().rev() {
        // The boxed adapter owns float inputs, while its native scalar callee
        // only reads their payloads. Release those owners after the call.
        if p.borrow
            || (p.ty == IrType::Erased && !external)
            || source_scalar_box(&p.ty) == Some(IrType::Object)
        {
            stmts.push(IrStmt::Dec {
                x: p.x,
                n: 1,
                checked: p.ty != IrType::Object,
                persistent: false,
            });
        }
    }
    let returned = if let Some(boxed) = source_scalar_box(result) {
        meter.charge(1)?;
        stmts.push(IrStmt::VDecl {
            x: next,
            ty: boxed,
            expr: IrExpr::Box {
                ty: result.clone(),
                x: called,
            },
        });
        next
    } else {
        called
    };
    Ok(IrDecl::Function {
        name: Name::str(name.clone(), "_boxed"),
        params: params
            .iter()
            .map(|p| IrParam {
                borrow: false,
                ty: if p.ty == IrType::Erased {
                    IrType::TObject
                } else if p.ty == IrType::Void {
                    IrType::Tagged
                } else {
                    source_scalar_box(&p.ty).unwrap_or_else(|| p.ty.clone())
                },
                ..p.clone()
            })
            .collect(),
        result: source_scalar_box(result).unwrap_or_else(|| result.clone()),
        body: IrBody {
            stmts,
            terminal: Box::new(IrTerminal::Ret(IrArg::Var(returned))),
        },
        sorry_dep: None,
    })
}

/// Compile a validated pure FIR program into boxed pinned IR. `entry` names
/// its nullary value entry; all other symbols are deterministic children of it.
/// Callers must include every returned name in their IR extra-name table.
/// Nothing executes here. Refusal returns no partial module. Tail transfers
/// retain ordinary call continuations in this first backend: exact fuel,
/// stack-use parity and source export ABI are not established by this API.
pub fn compile(
    program: &fir::ValidatedProgram,
    entry: &Name,
    limits: CompileLimits,
) -> Result<IrModule> {
    let mut meter = Budget(limits.max_work);
    let module = compile_module(program, entry, limits, None, &mut meter)?;
    validate_module(&module, &meter)?;
    Ok(module)
}

fn compile_module(
    program: &fir::ValidatedProgram,
    entry: &Name,
    limits: CompileLimits,
    source_exports: Option<&SourceSignature>,
    meter: &mut Budget,
) -> Result<IrModule> {
    if entry.is_anonymous() {
        return Err(unsupported("anonymous entry name"));
    }
    // Only checked closed layouts may carry source constructors through this
    // ABI, including callbacks. Reserve their canonical tags and shapes first.
    // Other objects originate in the checked private layouts below; ABI casts
    // and constructor externs remain refused. The arbitrary-FIR API has no
    // source-signature guarantee and keeps this table empty.
    let mut constructors = InternalConstructors {
        type_name: Name::str(entry.clone(), "_fln_data"),
        layouts: std::collections::BTreeMap::new(),
        packed: std::collections::BTreeMap::new(),
        unboxed: false,
        word_family: None,
        tags: ConstructorTags::default(),
    };
    if let Some(source) = source_exports {
        // Caller-supplied data uses the pin's canonical ordinal tags and
        // packed layout, including values constructed only in callbacks.
        for (index, layout) in source.constructor_fields.iter().enumerate() {
            meter.charge(1)?;
            let tag = u8::try_from(index).map_err(|_| CompileError::Limit)?;
            let fields = layout.fields();
            let count = u16::try_from(fields.len()).map_err(|_| CompileError::Limit)?;
            constructors.layouts.insert((tag, count), tag);
            if matches!(layout, SourceConstructor::Unboxed(_)) {
                if source.constructor_fields.len() != 1 || tag != 0 || count != 1 {
                    return Err(invariant("unboxed source constructor shape"));
                }
                constructors.unboxed = true;
            } else if let Some(packed) = PackedConstructor::from_fields(fields, meter)? {
                constructors.packed.insert(tag, packed);
            }
            constructors.tags.insert(tag);
        }
        if constructors.packed.values().any(|layout| {
            layout
                .fields
                .iter()
                .any(|field| matches!(field, ConstructorField::Word(_)))
        }) {
            constructors.word_family = Some(constructors.tags);
        }
        for constructor in program.constructors() {
            meter.charge(constructor.fields.len().saturating_add(1))?;
            if !constructor.static_scalar_bytes.is_empty() {
                return Err(unsupported("internal constructor scalar payload"));
            }
            for field in &constructor.fields {
                carrier(*field, true)?;
            }
            if constructors.unboxed
                && (constructor.tag != 0
                    || !matches!(
                        constructor.fields.as_slice(),
                        [fir::ValueType::Nat | fir::ValueType::String | fir::ValueType::Bool]
                    ))
            {
                // Erased wrappers have no constructor header to inspect. Keep
                // the complete runtime domain at one proven source shape;
                // a private sum or a nested/closure field cannot borrow this
                // representation merely by sharing the source ordinal.
                return Err(unsupported("unboxed source constructor layouts"));
            }
            let fields =
                u16::try_from(constructor.fields.len()).map_err(|_| CompileError::Limit)?;
            let next = constructors.layouts.len();
            if let std::collections::btree_map::Entry::Vacant(layout) =
                constructors.layouts.entry((constructor.tag, fields))
            {
                let tag = u8::try_from(next).map_err(|_| CompileError::Limit)?;
                if tag > fln_rt::abi::TAG_MAX_CTOR_TAG {
                    return Err(unsupported("private constructor tag capacity"));
                }
                layout.insert(tag);
                constructors.tags.insert(tag);
            }
            let tag = constructors.tag(constructor.tag, fields)?;
            if let Some(layout) = constructors.packed.get(&tag) {
                // Golem's private layouts forget source type identities. A
                // coincidentally equal tag/field count is not evidence that
                // an object or closure may be unboxed as a Boolean. Refuse
                // that collision before any packed constructor is emitted.
                for (field, ty) in layout.fields.iter().zip(&constructor.fields) {
                    meter.charge(1)?;
                    if match field {
                        ConstructorField::Bool(_) => *ty != fir::ValueType::Bool,
                        ConstructorField::Word(_) => *ty != fir::ValueType::Constructor,
                        ConstructorField::Object(_) => false,
                    } {
                        return Err(unsupported("conflicting source constructor layouts"));
                    }
                }
            }
        }
    }
    let internal_constructors = !constructors.tags.is_empty();
    for function in program.functions() {
        signature(
            &function.parameters,
            &function.parameter_ownership,
            function.result,
            function.result_ownership,
            internal_constructors,
            meter,
        )?;
        let mut types: std::collections::BTreeMap<_, _> = function
            .parameters
            .iter()
            .enumerate()
            .map(|(i, ty)| (fir::ValueId::new(i as u32), *ty))
            .collect();
        // Canonical block numbering need not be a topological order. FIR has
        // already proved dominance; record every binding's type before looking
        // up captures and application operands on any control-flow path.
        for binding in function.blocks.iter().flat_map(|block| &block.bindings) {
            meter.charge(1)?;
            carrier(binding.ty, internal_constructors)?;
            if binding.ty == fir::ValueType::Constructor
                && !matches!(
                    binding.operation,
                    fir::Operation::Ctor { .. }
                        | fir::Operation::Project { .. }
                        | fir::Operation::Alias(_)
                        | fir::Operation::Call { .. }
                        | fir::Operation::Apply { .. }
                )
            {
                return Err(unsupported("unproved internal constructor producer"));
            }
            types.insert(binding.id, binding.ty);
        }
        for binding in function.blocks.iter().flat_map(|block| &block.bindings) {
            let operands = match &binding.operation {
                fir::Operation::Closure {
                    captures,
                    capture_ownership,
                    ..
                } => Some((captures, capture_ownership)),
                fir::Operation::Apply {
                    args,
                    argument_ownership,
                    ..
                } => Some((args, argument_ownership)),
                _ => None,
            };
            if let Some((args, policies)) = operands {
                meter.charge(args.len())?;
                for (arg, policy) in args.iter().zip(policies) {
                    operand_policy(
                        *types
                            .get(arg)
                            .ok_or_else(|| invariant("FIR operand type"))?,
                        *policy,
                    )?;
                }
            }
        }
    }
    for intrinsic in program.intrinsics() {
        validate_native(intrinsic, meter)?;
    }
    for closure in program.closure_types() {
        signature(
            &closure.parameters,
            &closure.parameter_ownership,
            closure.result,
            closure.result_ownership,
            internal_constructors,
            meter,
        )?;
    }
    // Primitive-only programs need no constructor-flow tables. Source layouts
    // can add unrelated tags, so a private case helper may need a tighter
    // parameter domain proved from actual producers and call sites.
    let constructor_parameters = if internal_constructors {
        Some(constructor_flow::parameters(program, &constructors, meter)?)
    } else {
        None
    };
    let lowered = fir::lower_to_flbc_with_ownership(program, limits.ownership)
        .map_err(CompileError::Lowering)?;
    let mut names = Vec::new();
    for function in lowered.program().functions() {
        meter.charge(1)?;
        names.push(if function.id.get() == program.entry().get() {
            entry.clone()
        } else {
            Name::num(
                Name::str(entry.clone(), "_fln_fn"),
                u64::from(function.id.get()),
            )
        });
    }
    let mut declarations = Vec::new();
    if constructors.word_family.is_some() {
        computed::word_adapters(&constructors, &mut declarations, meter)?;
    }
    for function in lowered.program().functions() {
        let parameters = match &constructor_parameters {
            Some(parameters) => Some(
                parameters
                    .get(function.id.get() as usize)
                    .ok_or_else(|| invariant("constructor parameter facts function"))?
                    .as_slice(),
            ),
            None => None,
        };
        let declaration = compile_function(function, &names, &constructors, parameters, meter)?;
        // A boxed application always owns its operands. The wrapper releases
        // those whose base function borrows them, just as the pin's wrappers do.
        if !function.parameter_ownership.is_empty() {
            declarations.push(boxed_wrapper(&declaration, meter)?);
        }
        declarations.push(declaration);
    }
    declarations.sort_by(|a, b| a.name().quick_cmp(b.name()));
    Ok(IrModule {
        decls: declarations,
        ..IrModule::default()
    })
}

/// ReduceArity may see constructors before executable preparation validates
/// their generated overrides. Keep those assumptions attached to the pending
/// export until the actual checked family can discharge each one.
struct SourceExport {
    signature: SourceSignature,
    /// Only the module producer validates the finite bound and both
    /// replacement interfaces. Ordinary inherited signatures lack that proof.
    word_family: Option<Name>,
    constructors: Vec<(usize, Name, Name)>,
    /// A checked bare argument return or inlined cache slot that returns
    /// the given input verbatim.
    projection: Option<usize>,
    /// Only the checked result family can supply public constructor names.
    /// The private FIR tag table also includes unrelated intermediate types.
    result_layout: Option<CompilerData>,
}

fn compile_source_module(
    prepared: &crate::PreparedDefinition,
    export: SourceExport,
    limits: CompileLimits,
    meter: &mut Budget,
) -> Result<IrModule> {
    let mut source = export.signature;
    for (index, owner, target) in export.constructors {
        meter.charge(1)?;
        if !prepared
            .computed_family
            .as_ref()
            .and_then(|family| family.constructors.get(index))
            .is_some_and(|ctor| ctor.logical == owner && ctor.override_ == target)
        {
            return Err(unsupported("source constructor replacement"));
        }
    }
    if let Some(owner) = &export.word_family {
        let model = prepared
            .computed_family
            .as_ref()
            .filter(|model| model.family == *owner)
            .ok_or_else(|| unsupported("unproved computed word family"))?;
        computed::validate_word_slots(model, &prepared.computed_bindings, meter)?;
    }
    if let Some(model) = &prepared.computed_family {
        source.bind_computed_layout(
            &prepared.runtime_type,
            model,
            export.word_family.is_some(),
            meter,
        )?;
    }
    if let Some(index) = export.projection {
        return computed::emit_projection(source, index, meter);
    }
    let entry = Name::str(source.name.clone(), "_fln_value");
    let mut module = compile_module(&prepared.fir, &entry, limits, Some(&source), meter)?;
    if let Some(direct) = direct_object_call(
        &module,
        &source,
        export
            .result_layout
            .as_ref()
            .filter(|_| prepared.computed_family.is_none()),
        &entry,
        meter,
    )? {
        return Ok(direct);
    }
    if !export_tagged_literal(&mut module.decls, &entry, &source) {
        module.decls.extend(export_source(source, &entry, meter)?);
        module.decls.sort_by(|a, b| a.name().quick_cmp(b.name()));
    }
    Ok(module)
}

/// The C symbol for a checked, pure binary Nat call that borrows both
/// arguments and returns an owned result. Both backends use the same census.
pub fn borrowed_nat_binary_symbol(function: &Name) -> Option<&'static str> {
    use fir::ValueType::Nat;
    use fln_vm::extern_row::{ArgumentOwnership, Ownership, ResultOwnership};
    use std::collections::BTreeMap;
    static SYMBOLS: std::sync::LazyLock<BTreeMap<Name, &'static str>> =
        std::sync::LazyLock::new(|| {
            fln_vm::extern_table_generated::EXTERN_ROWS
                .iter()
                .filter_map(|row| {
                    if row.effect != "pure"
                        || row.entry_class != "standard"
                        || row.entry_scope != "all"
                        || row.arity != 2
                        || row.symbol.is_empty()
                        || !matches!(native_signature(row.id), Ok(([Nat, Nat], Nat)))
                    {
                        return None;
                    }
                    let ownership = Ownership::parse(row.ownership).ok()?;
                    (ownership.argument_ownership(2).ok()? == [ArgumentOwnership::Borrowed; 2]
                        && ownership.result_ownership().ok()? == ResultOwnership::Owned)
                        .then(|| (Name::from_components(row.name.split('.')), row.symbol))
                })
                .collect()
        });
    SYMBOLS.get(function).copied()
}

/// Eliminate the private closure only after FIR preparation and ownership
/// lowering have identified its actual callee. In particular, a source name
/// by itself cannot establish the runtime implementation of a primitive.
fn direct_object_call(
    module: &IrModule,
    source: &SourceSignature,
    layout: Option<&CompilerData>,
    entry: &Name,
    meter: &mut Budget,
) -> Result<Option<IrModule>> {
    let arity = source.params.len();
    let expected = if arity == 0 { 1 } else { 3 };
    if source.reduced.is_some()
        || (module.decls.len() != expected
            && (layout.is_none() || module.decls.len() != expected + 1))
    {
        return Ok(None);
    }
    if layout.is_none()
        && (arity == 0
            || !source.constructor_fields.is_empty()
            || source.result != IrType::TObject
            || source.params.iter().any(|p| p.ty != IrType::TObject))
    {
        return Ok(None);
    }
    meter.charge(module.decls.len())?;
    // A reference to a local value can introduce a private nullary producer
    // next to the closure. Only fold it if its entire body passes the same
    // ownership and constructor checks as the consumer.
    let producer = if module.decls.len() != expected {
        let Some(IrDecl::Function { name, body, .. }) = module.decls.iter().find(|decl| {
            matches!(decl,
                IrDecl::Function { name, params, result: IrType::TObject, sorry_dep: None, .. }
                    if name != entry && params.is_empty()
            )
        }) else {
            return Ok(None);
        };
        meter.charge(body.stmts.len().saturating_mul(6))?;
        Some((name, body))
    } else {
        None
    };
    let find = |name: &Name| module.decls.iter().find(|decl| decl.name() == name);
    let Some(IrDecl::Function {
        params,
        body,
        result: IrType::TObject,
        sorry_dep: None,
        ..
    }) = find(entry)
    else {
        return Ok(None);
    };
    if !params.is_empty() {
        return Ok(None);
    }
    if arity == 0 {
        meter.charge(body.stmts.len().saturating_mul(6))?;
        return Ok(layout.and_then(|data| direct_constructors(source, data, entry, body, producer)));
    }
    let [
        IrStmt::VDecl {
            x,
            ty: IrType::Object,
            expr: IrExpr::Pap { function, args },
        },
    ] = body.stmts.as_slice()
    else {
        return Ok(None);
    };
    if !args.is_empty() || *body.terminal != IrTerminal::Ret(IrArg::Var(*x)) {
        return Ok(None);
    }
    let Some(
        worker @ IrDecl::Function {
            params,
            body,
            result: IrType::TObject,
            sorry_dep: None,
            ..
        },
    ) = find(&function.parent())
    else {
        return Ok(None);
    };
    if params.len() != source.params.len()
        || params
            .iter()
            .zip(&source.params)
            .enumerate()
            .any(|(i, (p, q))| {
                !p.borrow || p.ty != IrType::TObject || p.x != q.x || p.x != i as u64 + 1
            })
        || find(function) != Some(&boxed_wrapper(worker, meter)?)
    {
        return Ok(None);
    }
    if let Some(data) = layout {
        meter.charge(body.stmts.len().saturating_mul(6))?;
        return Ok(direct_constructors(source, data, entry, body, producer));
    }
    meter.charge(body.stmts.len().saturating_mul(3))?;
    let Some(body) = direct_nat_body(params.len(), body) else {
        return Ok(None);
    };
    let direct = IrDecl::Function {
        name: source.name.clone(),
        params: params.clone(),
        result: IrType::TObject,
        body,
        sorry_dep: None,
    };
    let mut decls = vec![boxed_wrapper(&direct, meter)?, direct];
    decls.sort_by(|a, b| a.name().quick_cmp(b.name()));
    Ok(Some(IrModule {
        decls,
        ..IrModule::default()
    }))
}

/// Whether this constructor fits the runtime's ordinary object-only layout.
/// Zero fields denote an immediate tag. This checks physical capacity only,
/// not which family owns the tag or whether the operands are live.
pub fn is_object_constructor(info: &IrCtorInfo, arity: usize) -> bool {
    info.cidx <= u64::from(fln_rt::abi::TAG_MAX_CTOR_TAG)
        && info.usize == 0
        && info.ssize == 0
        && info.size == arity as u64
        && arity <= fln_rt::abi::MAX_CTOR_NUM_OBJS
}

/// Private workers borrow every argument, retain each field and release
/// temporaries. The public constructor entry consumes its arguments. Check
/// the original owner transfers before sharing equal constructor applications,
/// then retain only the additional uses in the resulting graph.
fn direct_constructors(
    source: &SourceSignature,
    layout: &CompilerData,
    entry: &Name,
    body: &IrBody,
    producer: Option<(&Name, &IrBody)>,
) -> Option<IrModule> {
    let private = Name::str(entry.clone(), "_fln_data");
    let constructors = layout.constructors().collect::<Vec<_>>();
    let arity = source.params.len();
    let mut types = vec![IrType::Erased];
    types.extend(source.params.iter().map(|p| p.ty.clone()));
    let mut uses = vec![0_u64; arity + 1];
    let mut shared = std::collections::BTreeMap::new();
    let mut steps = Vec::new();
    let mut cached = None;
    for (current, inputs_len) in producer
        .map(|(_, producer)| (producer, 0))
        .into_iter()
        .chain(std::iter::once((body, arity)))
    {
        let mut bindings = (0..=inputs_len).map(Some).collect::<Vec<_>>();
        bindings[0] = None;
        let mut rest = current.stmts.as_slice();
        while !rest.is_empty() {
            if let [
                IrStmt::VDecl {
                    x,
                    ty: IrType::TObject,
                    expr: IrExpr::Fap { function, args },
                },
                IrStmt::Inc {
                    x: retained,
                    n: 1,
                    checked: true,
                    persistent: false,
                },
                tail @ ..,
            ] = rest
            {
                let (name, slot) = cached?;
                if *x != bindings.len() as u64
                    || retained != x
                    || function != name
                    || !args.is_empty()
                {
                    return None;
                }
                bindings.push(Some(slot));
                rest = tail;
                continue;
            }
            if let [
                IrStmt::Dec {
                    x,
                    n: 1,
                    checked: true,
                    persistent: false,
                },
                tail @ ..,
            ] = rest
            {
                if *x <= inputs_len as u64 {
                    return None;
                }
                bindings.get_mut(usize::try_from(*x).ok()?)?.take()?;
                rest = tail;
                continue;
            }
            let count = rest
                .iter()
                .take_while(|s| matches!(s, IrStmt::Inc { .. }))
                .count();
            let (retains, next) = rest.split_at(count);
            let [
                IrStmt::VDecl {
                    x,
                    ty,
                    expr: IrExpr::Ctor { info, args },
                },
                tail @ ..,
            ] = next
            else {
                return None;
            };
            rest = tail;
            let (name, fields) = *constructors.get(usize::try_from(info.cidx).ok()?)?;
            let expected = if count == 0 {
                IrType::Tagged
            } else {
                IrType::Object
            };
            if *x != bindings.len() as u64
                || *ty != expected
                || !is_object_constructor(info, count)
                || info.name != Name::num(private.clone(), info.cidx)
                || fields.len() != count
                || args.len() != count
            {
                return None;
            }
            let mut inputs = Vec::with_capacity(count);
            for ((arg, retain), field) in args.iter().zip(retains).zip(fields) {
                let IrArg::Var(v) = arg else { return None };
                if !matches!(retain, IrStmt::Inc { x, n: 1, checked: true, persistent: false } if x == v)
                {
                    return None;
                }
                let slot = bindings.get(usize::try_from(*v).ok()?).copied().flatten()?;
                // A nested allocation must be a direct self field. Primitive
                // object fields come from parameters with their original ABI.
                if slot <= arity {
                    if types[slot] != *field {
                        return None;
                    }
                } else if !layout.is_recursive() || field != layout.carrier() {
                    return None;
                }
                inputs.push(slot);
            }
            let canonical = *shared
                .entry((info.cidx, inputs.clone()))
                .or_insert_with(|| {
                    let slot = types.len();
                    types.push(expected);
                    uses.push(0);
                    for &input in &inputs {
                        uses[input] += 1;
                    }
                    let mut info = info.clone();
                    info.name = name.clone();
                    steps.push((info, inputs));
                    slot
                });
            bindings.push(Some(canonical));
        }
        let IrTerminal::Ret(IrArg::Var(ret)) = current.terminal.as_ref() else {
            return None;
        };
        let result = arity + steps.len();
        if steps.is_empty()
            || bindings.get_mut(usize::try_from(*ret).ok()?)?.take()? != result
            || bindings[inputs_len + 1..].iter().any(Option::is_some)
        {
            return None;
        }
        cached = producer.map(|(name, _)| (name, result));
    }
    let result = arity + steps.len();
    if uses[1..result].contains(&0)
        || (types[result] == IrType::Tagged && source.result != IrType::TObject)
    {
        return None;
    }
    // A closed allocation becomes a nullary producer. Keep immediates local
    // to each consumer. A field used only by a producer must not leave a
    // dead load (or an extra owner) in the exported function.
    let mut decls = Vec::new();
    let mut closed = vec![None; types.len()];
    for (i, (_, inputs)) in steps.iter().enumerate() {
        let slot = arity + i + 1;
        if inputs.is_empty()
            || inputs
                .iter()
                .any(|&v| types[v] != IrType::Tagged && closed[v].is_none())
        {
            continue;
        }
        // These graphs bottom out at an immediate constructor of the same
        // family. Its cached references must use the tagged-or-heap ABI.
        if source.result != IrType::TObject {
            return None;
        }
        let name = Name::str(source.name.clone(), format!("_closed_{}", decls.len()));
        let body = closed_constructor(&steps, &closed, arity, slot)?;
        for &v in inputs {
            uses[v] -= 1;
        }
        closed[slot] = Some(name.clone());
        decls.push(IrDecl::Function {
            name,
            params: Vec::new(),
            result: source.result.clone(),
            body,
            sorry_dep: None,
        });
    }
    let mut stmts = Vec::new();
    let mut registers = (0..=arity as u64).collect::<Vec<_>>();
    let mut next = arity as u64;
    for (i, (info, inputs)) in steps.into_iter().enumerate() {
        let slot = arity + i + 1;
        if uses[slot] == 0 && slot != result {
            registers.push(0);
            continue;
        }
        next += 1;
        registers.push(next);
        if let Some(function) = &closed[slot] {
            stmts.push(IrStmt::VDecl {
                x: next,
                ty: source.result.clone(),
                expr: IrExpr::Fap {
                    function: function.clone(),
                    args: Vec::new(),
                },
            });
            if slot == result {
                stmts.push(IrStmt::Inc {
                    x: next,
                    n: 1,
                    checked: true,
                    persistent: true,
                });
            }
            continue;
        }
        for &v in &inputs {
            let persistent = closed[v].is_some();
            let owned = u64::from(!persistent);
            if uses[v] > owned && types[v] != IrType::Tagged {
                stmts.push(IrStmt::Inc {
                    x: registers[v],
                    n: uses[v] - owned,
                    checked: persistent || types[v] == IrType::TObject,
                    persistent,
                });
                uses[v] = owned;
            }
        }
        stmts.push(IrStmt::VDecl {
            x: next,
            ty: types[slot].clone(),
            expr: IrExpr::Ctor {
                info,
                args: inputs
                    .into_iter()
                    .map(|v| IrArg::Var(registers[v]))
                    .collect(),
            },
        });
    }
    let mut params = source.params.clone();
    for param in &mut params {
        param.borrow = false;
    }
    decls.push(IrDecl::Function {
        name: source.name.clone(),
        params,
        result: source.result.clone(),
        body: IrBody {
            stmts,
            terminal: Box::new(IrTerminal::Ret(IrArg::Var(next))),
        },
        sorry_dep: None,
    });
    decls.sort_by(|a, b| a.name().quick_cmp(b.name()));
    Some(IrModule {
        decls,
        ..IrModule::default()
    })
}

/// Construct one level of the closed graph. The slots are already in
/// dependency order, so even deeply nested values need no recursive walk.
fn closed_constructor(
    steps: &[(IrCtorInfo, Vec<usize>)],
    closed: &[Option<Name>],
    arity: usize,
    slot: usize,
) -> Option<IrBody> {
    use std::collections::BTreeMap;
    let (info, inputs) = &steps[slot - arity - 1];
    // The pin loads previously lifted values before introducing immediate
    // tags. Remap the operand positions separately from the load order.
    let order = |v: usize| (closed[v].is_none(), v);
    let mut locals = BTreeMap::new();
    for &v in inputs {
        *locals.entry(order(v)).or_insert(0_u64) += 1;
    }
    let mut stmts = Vec::new();
    let mut retains = Vec::new();
    let mut x = 0_u64;
    for (&(_, v), count) in &mut locals {
        x += 1;
        let (ty, expr) = if let Some(function) = &closed[v] {
            retains.push(IrStmt::Inc {
                x,
                n: *count,
                checked: true,
                persistent: true,
            });
            (
                IrType::TObject,
                IrExpr::Fap {
                    function: function.clone(),
                    args: Vec::new(),
                },
            )
        } else {
            let (tag, fields) = steps.get(v.checked_sub(arity + 1)?)?;
            if !fields.is_empty() {
                return None;
            }
            (
                IrType::Tagged,
                IrExpr::Ctor {
                    info: tag.clone(),
                    args: Vec::new(),
                },
            )
        };
        stmts.push(IrStmt::VDecl { x, ty, expr });
        *count = x;
    }
    stmts.extend(retains);
    x += 1;
    stmts.push(IrStmt::VDecl {
        x,
        ty: IrType::Object,
        expr: IrExpr::Ctor {
            info: info.clone(),
            args: inputs
                .iter()
                .map(|&v| IrArg::Var(locals[&order(v)]))
                .collect(),
        },
    });
    Some(IrBody {
        stmts,
        terminal: Box::new(IrTerminal::Ret(IrArg::Var(x))),
    })
}

/// Recognize the complete ownership-lowered worker before removing its
/// closure. Each call borrows two live slots under matched retains. Temporary
/// owners have a separate release, even for immediate literals. Keep these
/// checks in the original register space when sharing pure subexpressions.
fn direct_nat_body(arity: usize, body: &IrBody) -> Option<IrBody> {
    #[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
    enum Step {
        Literal(u64),
        Call(Name, usize, usize),
    }
    let mut bindings = (0..=arity).map(Some).collect::<Vec<_>>();
    bindings[0] = None;
    let mut shared = std::collections::BTreeMap::new();
    let mut steps = Vec::new();
    let mut rest = body.stmts.as_slice();
    while !rest.is_empty() {
        let (slot, step) = match rest {
            [
                IrStmt::VDecl {
                    x,
                    ty: IrType::TObject,
                    expr: IrExpr::Lit(IrLit::Num(IrNat::Small(n))),
                },
                tail @ ..,
            ] if *n <= (usize::MAX >> 1) as u64 => {
                rest = tail;
                (*x, Step::Literal(*n))
            }
            [
                IrStmt::Inc {
                    x: a,
                    n: 1,
                    checked: true,
                    persistent: false,
                },
                IrStmt::Inc {
                    x: b,
                    n: 1,
                    checked: true,
                    persistent: false,
                },
                IrStmt::VDecl {
                    x,
                    ty: IrType::TObject,
                    expr: IrExpr::Fap { function, args },
                },
                IrStmt::Dec {
                    x: da,
                    n: 1,
                    checked: true,
                    persistent: false,
                },
                IrStmt::Dec {
                    x: db,
                    n: 1,
                    checked: true,
                    persistent: false,
                },
                tail @ ..,
            ] if a == da && b == db && args.as_slice() == [IrArg::Var(*a), IrArg::Var(*b)] => {
                borrowed_nat_binary_symbol(function)?;
                let left = bindings.get(usize::try_from(*a).ok()?).copied().flatten()?;
                let right = bindings.get(usize::try_from(*b).ok()?).copied().flatten()?;
                rest = tail;
                (*x, Step::Call(function.clone(), left, right))
            }
            [
                IrStmt::Dec {
                    x,
                    n: 1,
                    checked: true,
                    persistent: false,
                },
                tail @ ..,
            ] if *x > arity as u64 => {
                bindings.get_mut(usize::try_from(*x).ok()?)?.take()?;
                rest = tail;
                continue;
            }
            _ => return None,
        };
        if slot != bindings.len() as u64 {
            return None;
        }
        let canonical = shared.entry(step.clone()).or_insert_with(|| {
            steps.push(step);
            arity + steps.len()
        });
        bindings.push(Some(*canonical));
    }
    let IrTerminal::Ret(IrArg::Var(ret)) = body.terminal.as_ref() else {
        return None;
    };
    let result = arity + steps.len();
    if !matches!(steps.last(), Some(Step::Call(..)))
        || bindings.get_mut(usize::try_from(*ret).ok()?)?.take()? != result
        || bindings[arity + 1..].iter().any(Option::is_some)
    {
        return None;
    }

    // Scan backwards to find each last borrow. Release right before left
    // in forward order, once even when the operands alias. The caller owns
    // parameters, tagged literals need no RC, and the result escapes.
    let mut used = vec![false; result + 1];
    used[result] = true;
    let mut stmts = Vec::new();
    for (index, step) in steps.iter().enumerate().rev() {
        let x = (arity + index + 1) as u64;
        let (ty, expr) = match step {
            Step::Literal(n) => (IrType::Tagged, IrExpr::Lit(IrLit::Num(IrNat::Small(*n)))),
            Step::Call(function, left, right) => {
                for slot in [*left, *right] {
                    if !used[slot]
                        && slot > arity
                        && matches!(steps[slot - arity - 1], Step::Call(..))
                    {
                        stmts.push(IrStmt::Dec {
                            x: slot as u64,
                            n: 1,
                            checked: true,
                            persistent: false,
                        });
                    }
                    used[slot] = true;
                }
                (
                    IrType::TObject,
                    IrExpr::Fap {
                        function: function.clone(),
                        args: vec![IrArg::Var(*left as u64), IrArg::Var(*right as u64)],
                    },
                )
            }
        };
        stmts.push(IrStmt::VDecl { x, ty, expr });
    }
    if used[1..].contains(&false) {
        return None;
    }
    stmts.reverse();
    Some(IrBody {
        stmts,
        terminal: Box::new(IrTerminal::Ret(IrArg::Var(result as u64))),
    })
}

/// A single immediate literal has neither heap ownership nor a private
/// dependency. Export the producer itself, avoiding a second constant cache,
/// a call and a retain. Even one extra statement requires the ordinary path.
fn export_tagged_literal(
    declarations: &mut [IrDecl],
    entry: &Name,
    source: &SourceSignature,
) -> bool {
    if !source.params.is_empty() || source.result != IrType::TObject {
        return false;
    }
    let [
        IrDecl::Function {
            name,
            params,
            result: IrType::TObject,
            body,
            sorry_dep: None,
        },
    ] = declarations
    else {
        return false;
    };
    let [
        IrStmt::VDecl {
            x,
            ty,
            expr: IrExpr::Lit(IrLit::Num(IrNat::Small(n))),
        },
    ] = body.stmts.as_mut_slice()
    else {
        return false;
    };
    if name != entry
        || !params.is_empty()
        || *ty != IrType::TObject
        || *n > (usize::MAX >> 1) as u64
        || *body.terminal != IrTerminal::Ret(IrArg::Var(*x))
    {
        return false;
    }
    *ty = IrType::Tagged;
    *name = source.name.clone();
    true
}

fn build_validation_externs() -> std::collections::BTreeMap<Name, usize> {
    fln_vm::extern_table_generated::EXTERN_ROWS
        .iter()
        .filter_map(|row| {
            if matches!(row.id, "extern:UInt64.ofNatLT" | "extern:UInt64.toBitVec") {
                // IR keeps the erased proof suffix. The FIR signature table
                // remains restricted to the actual native operands.
                return Some((
                    Name::from_components(row.name.split('.')),
                    row.arity as usize,
                ));
            }
            native_signature(row.id)
                .ok()
                .map(|(arguments, _)| (Name::from_components(row.name.split('.')), arguments.len()))
        })
        .collect()
}

fn validate_module(module: &IrModule, meter: &Budget) -> Result<()> {
    // Only the generated rows and native signatures determine these arities.
    // Each export still validates its own declarations and pays the full
    // census charge against its remaining work budget.
    static EXTERNS: std::sync::OnceLock<std::collections::BTreeMap<Name, usize>> =
        std::sync::OnceLock::new();
    let externs = EXTERNS.get_or_init(build_validation_externs);
    fln_olean::ir_types::validate_ir_types(
        std::slice::from_ref(module),
        externs,
        fln_olean::ir_validate::IrValidationLimits {
            max_declarations: module
                .decls
                .len()
                .checked_add(externs.len())
                .ok_or(CompileError::Limit)?,
            max_work: meter.0,
            one_based_variables: true,
            ..fln_olean::ir_validate::IrValidationLimits::default()
        },
    )
    .map_err(CompileError::Validation)?;
    Ok(())
}

struct SourceSignature {
    name: Name,
    params: Vec<IrParam>,
    result: IrType,
    reduced: Option<Vec<ReducedArgument>>,
    /// Exact inference is currently available for the checked recursive
    /// primitive/enum profile. Other exports retain their owned adapters.
    inferred_borrowing: bool,
    /// Source-order field carriers at each public constructor ordinal,
    /// collected through the complete signature, including callback types.
    /// Boolean slots are packed after all object slots in ordinary constructors;
    /// a trivial wrapper instead has the representation of its only field.
    constructor_fields: Vec<SourceConstructor>,
}

#[derive(Clone)]
enum SourceConstructor {
    Standard(Vec<IrType>),
    Unboxed(IrType),
}

impl SourceConstructor {
    fn fields(&self) -> &[IrType] {
        match self {
            Self::Standard(fields) => fields,
            Self::Unboxed(field) => std::slice::from_ref(field),
        }
    }
}

enum ReducedArgument {
    Parameter(u64),
    Literal(IrLit, IrType),
    Constructor(IrCtorInfo, Vec<(IrLit, IrType)>),
    Erased,
}

impl SourceSignature {
    /// FIR uses the same augmented shape for logical matches and generated
    /// constructors. Reserve that shape at the public ordinal before private
    /// layouts receive tags. Only direct slots of a single regenerated family
    /// are covered here. A callback or second family may require another
    /// representation at the very same ordinal.
    fn bind_computed_layout(
        &mut self,
        ty: &fln_core::expr::Expr,
        model: &fln_elab::computed_fields::ComputedFamily,
        word_cache: bool,
        meter: &mut Budget,
    ) -> Result<()> {
        use fln_core::expr::ExprNode;
        let unsupported_layout = || {
            unsupported(
                "computed-field source representation requires cached constructor and replacement ABI lowering",
            )
        };
        let primitive = |ty: &fln_core::expr::Expr| match ty.node() {
            ExprNode::Const { name, levels } if levels.is_empty() => {
                if name == &Name::from_components(["Nat"]) {
                    Some(IrType::TObject)
                } else if name == &Name::from_components(["String"]) {
                    Some(IrType::Object)
                } else if name == &Name::from_components(["Bool"]) {
                    Some(IrType::UInt8)
                } else if word_cache && name == &Name::from_components(["UInt64"]) {
                    Some(IrType::UInt64)
                } else {
                    None
                }
            }
            _ => None,
        };
        let mut found = false;
        let mut cursor = ty;
        for index in 0..=self.params.len() {
            meter.charge(1)?;
            let current = source_without_metadata(cursor, meter)?;
            let slot = if index == self.params.len() {
                current
            } else {
                let ExprNode::ForallE {
                    binder_type, body, ..
                } = current.node()
                else {
                    return Err(unsupported_layout());
                };
                cursor = body;
                source_without_metadata(binder_type, meter)?
            };
            if matches!(slot.node(), ExprNode::Const { name, levels }
                if levels.is_empty() && name == &model.family)
            {
                // A discarded argument's dummy was built from the logical
                // telescope, which does not supply the cache slots.
                if let Some(argument) = self.reduced.as_ref().and_then(|args| args.get(index))
                    && !matches!(argument, ReducedArgument::Parameter(_))
                {
                    return Err(unsupported_layout());
                }
                found = true;
            } else if primitive(slot).is_none() {
                return Err(unsupported_layout());
            }
        }
        if !found || self.constructor_fields.len() != model.constructors.len() {
            return Err(unsupported_layout());
        }
        meter.charge(model.fields.len())?;
        let mut prefix = Vec::new();
        prefix
            .try_reserve_exact(model.fields.len())
            .map_err(|_| CompileError::Allocation)?;
        for field in &model.fields {
            let result = source_without_metadata(&field.representation, meter)?;
            prefix.push(primitive(result).ok_or_else(unsupported_layout)?);
        }
        for (layout, ctor) in self.constructor_fields.iter_mut().zip(&model.constructors) {
            meter.charge(1)?;
            let SourceConstructor::Standard(fields) = layout else {
                return Err(unsupported_layout());
            };
            if fields.len() != ctor.num_fields as usize {
                return Err(unsupported_layout());
            }
            if ctor.cached {
                meter.charge(prefix.len().saturating_add(fields.len()))?;
                let mut stored = Vec::new();
                stored
                    .try_reserve_exact(prefix.len().saturating_add(fields.len()))
                    .map_err(|_| CompileError::Allocation)?;
                stored.extend_from_slice(&prefix);
                stored.append(fields);
                *fields = stored;
            }
        }
        Ok(())
    }
}

fn source_without_metadata<'a>(
    mut expression: &'a fln_core::expr::Expr,
    meter: &mut Budget,
) -> Result<&'a fln_core::expr::Expr> {
    while let fln_core::expr::ExprNode::MData { expr, .. } = expression.node() {
        meter.charge(1)?;
        expression = expr;
    }
    Ok(expression)
}

/// Resolve transparent aliases only in the type plane. The ordinary runtime
/// normalizer preserves opaque, unsafe and partial declaration barriers; no
/// executable body or logical declaration is replaced by this projection.
fn normalized_source_type(
    ty: &fln_core::expr::Expr,
    environment: &crate::Environment,
    mut ingress: fln_comp::ingress::IngressLimits,
    meter: &mut Budget,
) -> Result<fln_core::expr::Expr> {
    ingress.max_nodes = ingress
        .max_nodes
        .min(usize::try_from(meter.0).unwrap_or(usize::MAX));
    let (normalized, work) = crate::runtime::Preparation::new(environment, ingress)
        .normalize_source_signature(ty)
        .map_err(|error| {
            if error.is_resource_exhaustion() {
                CompileError::Limit
            } else {
                unsupported("source export type normalization")
            }
        })?;
    meter.charge(work)?;
    Ok(normalized)
}

fn source_spine<'a, const N: usize>(
    expression: &'a fln_core::expr::Expr,
    meter: &mut Budget,
) -> Result<Option<(&'a fln_core::expr::Expr, [&'a fln_core::expr::Expr; N])>> {
    use fln_core::expr::ExprNode;
    let mut head = expression;
    let mut arguments = [expression; N];
    for argument in arguments.iter_mut().rev() {
        meter.charge(1)?;
        head = source_without_metadata(head, meter)?;
        let ExprNode::App { f, a } = head.node() else {
            return Ok(None);
        };
        *argument = source_without_metadata(a, meter)?;
        head = f;
    }
    let head = source_without_metadata(head, meter)?;
    Ok((!matches!(head.node(), ExprNode::App { .. })).then_some((head, arguments)))
}

// Reduction metadata can inline the full entry and call `f._redArg` instead.
// Analyze an explicit lambda telescope, with closed let initializers. Calls
// through source parameters stay opaque. A dynamic Boolean conditional uses
// its scrutinee and both arms; its closed motive contributes no runtime uses.
// Other named/local/beta-redex calls refuse when they could change a reduction mask.
// This is a bounded source subset, not a guess about general simplification.
fn source_boolean_case<'a>(
    expression: &'a fln_core::expr::Expr,
    environment: &crate::Environment,
    ingress: fln_comp::ingress::IngressLimits,
    meter: &mut Budget,
) -> Result<Option<[&'a fln_core::expr::Expr; 3]>> {
    use fln_core::expr::ExprNode;
    let mut constructor_fields = Vec::new();
    if let Some((head, [motive, no, yes, condition])) = source_spine::<4>(expression, meter)?
        && matches!(head.node(), ExprNode::Const { name, levels }
            if name == &Name::from_components(["Bool", "rec"]) && levels.len() == 1)
    {
        let ExprNode::Lam { body, .. } = motive.node() else {
            return Err(unsupported("source Boolean case motive"));
        };
        let result = normalized_source_type(body, environment, ingress, meter)?;
        source_carrier(
            &result,
            environment,
            ingress,
            &mut constructor_fields,
            meter,
        )?;
        return Ok(Some([condition, no, yes]));
    }
    let Some((head, [ty, proposition, decision, yes, no])) = source_spine::<5>(expression, meter)?
    else {
        return Ok(None);
    };
    if !matches!(head.node(), ExprNode::Const { name, levels }
        if name == &Name::from_components(["ite"]) && levels.len() == 1)
    {
        return Ok(None);
    }
    let result = normalized_source_type(ty, environment, ingress, meter)?;
    source_carrier(
        &result,
        environment,
        ingress,
        &mut constructor_fields,
        meter,
    )?;
    let Some((equality, [boolean, condition, truth])) = source_spine::<3>(proposition, meter)?
    else {
        return Ok(None);
    };
    let constant = |expr: &fln_core::expr::Expr, parts: &[&str]| {
        matches!(expr.node(), ExprNode::Const { name, levels }
            if name == &Name::from_components(parts.iter().copied()) && levels.is_empty())
    };
    if !matches!(equality.node(), ExprNode::Const { name, levels }
        if name == &Name::from_components(["Eq"]) && levels.len() == 1)
        || !constant(boolean, &["Bool"])
        || !constant(truth, &["Bool", "true"])
    {
        return Ok(None);
    }
    // An arbitrary decision procedure can have additional runtime dependencies.
    // Only the canonical Bool equality application has this exact use mask.
    let Some((dictionary, [left, right])) = source_spine::<2>(decision, meter)? else {
        return Ok(None);
    };
    if !(constant(dictionary, &["instDecidableEqBool"]) || constant(dictionary, &["Bool", "decEq"]))
        || left != condition
        || right != truth
    {
        return Ok(None);
    }
    Ok(Some([condition, no, yes]))
}

fn simple_source_parameter_uses(
    value: &fln_core::expr::Expr,
    arity: usize,
    environment: &crate::Environment,
    ingress: fln_comp::ingress::IngressLimits,
    meter: &mut Budget,
) -> Result<Vec<bool>> {
    use fln_core::expr::ExprNode;
    let mut levels = Vec::new();
    let mut pending = Vec::new();
    let mut depth = 0_u64;
    let mut body = value;
    while levels.len() < arity {
        meter.charge(1)?;
        match body.node() {
            ExprNode::Lam { body: next, .. } => {
                levels
                    .try_reserve(1)
                    .map_err(|_| CompileError::Allocation)?;
                levels.push(depth);
                depth = depth.checked_add(1).ok_or(CompileError::Limit)?;
                body = next;
            }
            ExprNode::LetE {
                value, body: next, ..
            } => {
                pending
                    .try_reserve(1)
                    .map_err(|_| CompileError::Allocation)?;
                pending.push((value, depth, true));
                depth = depth.checked_add(1).ok_or(CompileError::Limit)?;
                body = next;
            }
            ExprNode::MData { expr, .. } => body = expr,
            _ => return Err(unsupported("source export lambda telescope")),
        }
    }
    pending
        .try_reserve(1)
        .map_err(|_| CompileError::Allocation)?;
    pending.push((body, depth, false));
    let mut used = Vec::new();
    used.try_reserve_exact(arity)
        .map_err(|_| CompileError::Allocation)?;
    used.resize(arity, false);
    while let Some((expr, depth, initializer)) = pending.pop() {
        meter.charge(1)?;
        pending
            .try_reserve(2)
            .map_err(|_| CompileError::Allocation)?;
        match expr.node() {
            ExprNode::BVar { idx } => {
                let level = depth
                    .checked_sub(u64::from(*idx) + 1)
                    .ok_or_else(|| unsupported("open source export"))?;
                if let Ok(index) = levels.binary_search(&level) {
                    if initializer && arity > 1 {
                        return Err(unsupported("parameter-dependent source initializer"));
                    }
                    used[index] = true;
                }
            }
            ExprNode::App { f, a } => {
                if let Some([condition, no, yes]) =
                    source_boolean_case(expr, environment, ingress, meter)?
                {
                    // A literal scrutinee can erase an arm before the pin
                    // chooses its reduced entry. Leave that optimization out
                    // of multiargument source exports until it is modeled.
                    if arity > 1 && !matches!(condition.node(), ExprNode::BVar { .. }) {
                        return Err(unsupported("specializable Boolean source case"));
                    }
                    if arity > 1 {
                        let original_parameter = |part: &fln_core::expr::Expr| {
                            let ExprNode::BVar { idx } = part.node() else {
                                return false;
                            };
                            depth
                                .checked_sub(u64::from(*idx) + 1)
                                .is_some_and(|level| levels.binary_search(&level).is_ok())
                        };
                        if !original_parameter(condition) {
                            return Err(unsupported("local Boolean source discriminator"));
                        }
                        for arm in [no, yes] {
                            if matches!(arm.node(), ExprNode::BVar { .. })
                                && !original_parameter(arm)
                            {
                                return Err(unsupported("local Boolean source arm"));
                            }
                        }
                        let leaf = |part: &fln_core::expr::Expr| match part.node() {
                            ExprNode::BVar { .. } => part != condition,
                            ExprNode::Lit { .. } => true,
                            ExprNode::Const { name, levels } => {
                                levels.is_empty()
                                    && (name == &Name::from_components(["Bool", "true"])
                                        || name == &Name::from_components(["Bool", "false"]))
                            }
                            _ => false,
                        };
                        if no == yes || !leaf(no) || !leaf(yes) {
                            return Err(unsupported("specializable Boolean source arms"));
                        }
                    }
                    pending
                        .try_reserve(3)
                        .map_err(|_| CompileError::Allocation)?;
                    for part in [condition, no, yes] {
                        pending.push((part, depth, initializer));
                    }
                    continue;
                }
                if !initializer && arity > 1 {
                    let mut head = f;
                    loop {
                        meter.charge(1)?;
                        match head.node() {
                            ExprNode::App { f, .. } => head = f,
                            ExprNode::MData { expr, .. } => head = expr,
                            _ => break,
                        }
                    }
                    let ExprNode::BVar { idx } = head.node() else {
                        return Err(unsupported("specializable source call"));
                    };
                    let level = depth
                        .checked_sub(u64::from(*idx) + 1)
                        .ok_or_else(|| unsupported("open source call"))?;
                    if levels.binary_search(&level).is_err() {
                        return Err(unsupported("local source call"));
                    }
                }
                pending.push((f, depth, initializer));
                pending.push((a, depth, initializer));
            }
            ExprNode::Lam { body, .. } => pending.push((
                body,
                depth.checked_add(1).ok_or(CompileError::Limit)?,
                initializer,
            )),
            ExprNode::LetE { value, body, .. } => {
                pending.push((value, depth, true));
                pending.push((
                    body,
                    depth.checked_add(1).ok_or(CompileError::Limit)?,
                    initializer,
                ));
            }
            ExprNode::MData { expr, .. } => pending.push((expr, depth, initializer)),
            ExprNode::Const { .. } | ExprNode::Lit { .. } => {}
            _ => return Err(unsupported("source reduction expression")),
        }
    }
    Ok(used)
}

struct SourceUse {
    parameters: Vec<bool>,
    discardable: bool,
}

struct SourceUseBinding {
    parameter: bool,
    /// Exact original source parameter, propagated only through plain let
    /// aliases. A computed expression is never promoted to a source slot.
    origin: Option<usize>,
    value: SourceUse,
}

/// Addition and append preserve dependencies even when their literal operands
/// fold. Other admitted native arithmetic and comparison operations require
/// two independently proven original runtime parameters (including plain let
/// aliases), so ConstantFold cannot silently erase an exported source slot.
/// Specializable calls such as `Nat.mul x 0` continue to refuse.
struct SourceUses<'a, 'b> {
    environment: &'a crate::Environment,
    arity: usize,
    ingress: fln_comp::ingress::IngressLimits,
    meter: &'b mut Budget,
    constructors: Option<&'b mut Vec<(usize, Name, Name)>>,
    direct_ownership: Option<Vec<bool>>,
    externs: Option<fln_elab::externs::ExternTable>,
    replacements: Option<fln_elab::implemented_by::ImplementedByTable>,
    natives: std::collections::BTreeSet<Name>,
    float_model_checked: bool,
}

impl SourceUses<'_, '_> {
    fn empty(&mut self, discardable: bool) -> Result<SourceUse> {
        self.meter.charge(self.arity)?;
        let mut parameters = Vec::new();
        parameters
            .try_reserve_exact(self.arity)
            .map_err(|_| CompileError::Allocation)?;
        parameters.resize(self.arity, false);
        Ok(SourceUse {
            parameters,
            discardable,
        })
    }

    fn merge(&mut self, into: &mut SourceUse, other: &SourceUse) -> Result<()> {
        self.meter.charge(self.arity)?;
        for (left, right) in into.parameters.iter_mut().zip(&other.parameters) {
            *left |= right;
        }
        into.discardable &= other.discardable;
        Ok(())
    }

    fn ingress_error(error: fln_comp::ingress::IngressError) -> CompileError {
        if error.is_resource_exhaustion() {
            CompileError::Limit
        } else {
            unsupported("unproved source operation contract")
        }
    }

    fn metadata(&mut self) -> Result<()> {
        if self.replacements.is_none() {
            use fln_elab::implemented_by::{ImplementedByError, ImplementedByReadError};
            self.replacements = Some(
                fln_elab::implemented_by::ImplementedByTable::read_metered(
                    self.environment,
                    |work| self.meter.charge(work),
                )
                .map_err(|error| match error {
                    ImplementedByReadError::Budget(error) => error,
                    ImplementedByReadError::Registry(ImplementedByError::Limit) => {
                        CompileError::Limit
                    }
                    _ => unsupported("invalid source executable replacement metadata"),
                })?,
            );
        }
        let mut visited = 0;
        let mut limits = self.ingress;
        limits.max_nodes = limits
            .max_nodes
            .min(usize::try_from(self.meter.0).unwrap_or(usize::MAX));
        let result = crate::source_intrinsics::read_extern_attributes(
            self.environment,
            &mut self.externs,
            &mut visited,
            limits,
        );
        self.meter.charge(visited)?;
        result.map_err(Self::ingress_error)
    }

    fn native(&mut self, name: &Name) -> Result<()> {
        if self.natives.contains(name) {
            return self.meter.charge(1);
        }
        self.metadata()?;
        if self.replacements.as_ref().unwrap().get(name).is_some() {
            return Err(unsupported(
                "source operation with an executable replacement",
            ));
        }
        let mut visited = 0;
        let mut limits = self.ingress;
        limits.max_nodes = limits
            .max_nodes
            .min(usize::try_from(self.meter.0).unwrap_or(usize::MAX));
        let binding = crate::executable_intrinsic_binding_cached(
            self.environment,
            name,
            &mut visited,
            limits,
            &mut self.externs,
        );
        self.meter.charge(visited)?;
        let mut proved = binding.map_err(Self::ingress_error)?.is_some();
        use crate::source_intrinsics::string_bootstrap::{self, Operation};
        if !proved && name == &Operation::ByteSize.source_name() {
            // The imported definition projects a ByteArray. Its native ABI
            // requires the same closure and extern check as execution.
            let mut visited = 0;
            limits.max_nodes = limits
                .max_nodes
                .min(usize::try_from(self.meter.0).unwrap_or(usize::MAX));
            let result = string_bootstrap::contract_matches(
                self.environment,
                Operation::ByteSize,
                &mut Default::default(),
                &mut self.externs,
                &mut visited,
                limits,
            );
            self.meter.charge(visited)?;
            proved = result.map_err(Self::ingress_error)?;
        }
        if !proved {
            if !Self::floating(name) {
                return Err(unsupported("unproved source operation contract"));
            }
            if !self.float_model_checked {
                let mut visited = 0;
                limits.max_nodes = limits
                    .max_nodes
                    .min(usize::try_from(self.meter.0).unwrap_or(usize::MAX));
                let matches = crate::source_intrinsics::float::matches(
                    self.environment,
                    &mut self.externs,
                    &mut self.replacements,
                    &mut visited,
                    limits,
                );
                self.meter.charge(visited)?;
                if !matches.map_err(Self::ingress_error)? {
                    return Err(unsupported("unproved source operation contract"));
                }
                self.float_model_checked = true;
            }
        }
        self.natives.insert(name.clone());
        Ok(())
    }

    /// Resolve only syntactically unchanged source slots and their plain let
    /// aliases. A matching dependency mask is not a proof that ConstantFold
    /// leaves a value dynamic: x - x could become zero before ReduceArity.
    fn original_parameter(
        &mut self,
        argument: &fln_core::expr::Expr,
        locals: &[SourceUseBinding],
    ) -> Result<usize> {
        use fln_core::expr::ExprNode;
        let argument = source_without_metadata(argument, self.meter)?;
        let ExprNode::BVar { idx } = argument.node() else {
            return Err(unsupported("specializable source arithmetic"));
        };
        let offset = (*idx as usize).checked_add(1).ok_or(CompileError::Limit)?;
        let index = locals
            .len()
            .checked_sub(offset)
            .ok_or_else(|| unsupported("open source arithmetic"))?;
        locals[index]
            .origin
            .ok_or_else(|| unsupported("specializable source arithmetic"))
    }

    /// Folding-sensitive binary operators need two distinct runtime inputs.
    /// A literal, computed local or repeated original slot cannot claim this
    /// proof, even when its source syntax contains multiple BVars.
    fn dynamic_parameters(
        &mut self,
        arguments: &[&fln_core::expr::Expr; 2],
        locals: &[SourceUseBinding],
    ) -> Result<()> {
        let left = self.original_parameter(arguments[0], locals)?;
        let right = self.original_parameter(arguments[1], locals)?;
        if left == right {
            return Err(unsupported("specializable source arithmetic"));
        }
        Ok(())
    }

    fn floating(name: &Name) -> bool {
        let family = name.parent();
        family == Name::from_components(["Float"]) || family == Name::from_components(["Float32"])
    }

    fn floating_math_arity(name: &Name) -> Option<usize> {
        use fln_core::name::LeafView;
        let family = name.parent();
        if !family.parent().is_anonymous() {
            return None;
        }
        let (LeafView::Str(family), LeafView::Str(method)) = (family.leaf_view(), name.leaf_view())
        else {
            return None;
        };
        crate::source_intrinsics::float::scalar_math_signature(family, method)
            .map(|(parameters, _)| parameters.len())
    }

    fn unary_primitive(name: &Name) -> bool {
        if Self::floating_math_arity(name) == Some(1) {
            return true;
        }
        [
            "Nat.pred",
            "Nat.log2",
            "String.length",
            "String.Internal.length",
            "String.utf8ByteSize",
            "String.Internal.isEmpty",
            "Float.neg",
            "Float.toBits",
            "Float.toUInt32",
            "Float.toUInt64",
            "Float.toFloat32",
            "Float32.neg",
            "Float32.toBits",
            "Float32.toUInt32",
            "Float32.toUInt64",
            "Float32.toFloat",
        ]
        .iter()
        .any(|label| name == &Name::from_components(label.split('.')))
    }

    fn primitive(name: &Name) -> bool {
        if Self::floating_math_arity(name) == Some(2) {
            return true;
        }
        [
            "Nat.add",
            "Nat.sub",
            "Nat.mul",
            "Nat.div",
            "Nat.mod",
            "Nat.gcd",
            "Nat.pow",
            "Nat.land",
            "Nat.lor",
            "Nat.xor",
            "Nat.shiftLeft",
            "Nat.shiftRight",
            "Nat.beq",
            "Nat.ble",
            "String.append",
            "String.decEq",
            "String.Internal.isPrefixOf",
            "Float.add",
            "Float.sub",
            "Float.mul",
            "Float.div",
            "Float.beq",
            "Float32.add",
            "Float32.sub",
            "Float32.mul",
            "Float32.div",
            "Float32.beq",
        ]
        .iter()
        .any(|label| name == &Name::from_components(label.split('.')))
    }

    fn nonerasing_primitive(name: &Name) -> bool {
        name == &Name::from_components(["Nat", "add"])
            || name == &Name::from_components(["String", "append"])
            // The pin has no Float folders. IEEE x - x and x * 0 must retain
            // their operands, including NaNs, infinities and signed zeros.
            || Self::floating(name)
    }

    fn dictionary_name(name: &Name) -> bool {
        [
            "OfNat.ofNat",
            "instOfNatNat",
            "HAdd.hAdd",
            "Add.add",
            "instHAdd",
            "instAddNat",
            "HSub.hSub",
            "Sub.sub",
            "instHSub",
            "instSubNat",
            "HMul.hMul",
            "Mul.mul",
            "instHMul",
            "instMulNat",
            "HPow.hPow",
            "Pow.pow",
            "NatPow.pow",
            "instHPow",
            "instPowNat",
            "instNatPowNat",
            "HDiv.hDiv",
            "Div.div",
            "instHDiv",
            "instDivNat",
            "Nat.instDiv",
            "HMod.hMod",
            "Mod.mod",
            "instHMod",
            "instModNat",
            "Nat.instMod",
            "HAnd.hAnd",
            "AndOp.and",
            "instHAndOfAndOp",
            "Nat.instAndOp",
            "HOr.hOr",
            "OrOp.or",
            "instHOrOfOrOp",
            "Nat.instOrOp",
            "HXor.hXor",
            "XorOp.xor",
            "instHXorOfXorOp",
            "Nat.instXorOp",
            "HShiftLeft.hShiftLeft",
            "ShiftLeft.shiftLeft",
            "instHShiftLeftOfShiftLeft",
            "Nat.instShiftLeft",
            "HShiftRight.hShiftRight",
            "ShiftRight.shiftRight",
            "instHShiftRightOfShiftRight",
            "Nat.instShiftRight",
            "HAppend.hAppend",
            "Append.append",
            "instHAppendOfAppend",
            "instAppendString",
            "instAddFloat",
            "instSubFloat",
            "instMulFloat",
            "instDivFloat",
            "instAddFloat32",
            "instSubFloat32",
            "instMulFloat32",
            "instDivFloat32",
        ]
        .iter()
        .any(|label| name == &Name::from_components(label.split('.')))
    }

    /// Resolve only the closed dictionary spine, with symbolic runtime operands.
    /// Actual checked bodies select the field; names alone authorize nothing.
    /// Universes occur only in its erased type arguments and are not rewritten
    /// into a source or runtime product. Externs/replacements on any unfolded
    /// dictionary refuse, even when its logical body looks like the usual one.
    fn dictionary(
        &mut self,
        mut expression: fln_core::expr::Expr,
        depth: usize,
    ) -> Result<fln_core::expr::Expr> {
        use fln_core::expr::{Expr, ExprNode};
        use fln_env::constants::{ConstantInfo, DefinitionSafety};
        if depth >= 128 {
            return Err(CompileError::Limit);
        }
        loop {
            self.meter.charge(1)?;
            let mut head = source_without_metadata(&expression, self.meter)?.clone();
            let mut arguments = Vec::new();
            while let ExprNode::App { f, a } = head.node() {
                self.meter.charge(1)?;
                arguments
                    .try_reserve(1)
                    .map_err(|_| CompileError::Allocation)?;
                arguments.push(a.clone());
                head = source_without_metadata(f, self.meter)?.clone();
            }
            arguments.reverse();
            let next = match head.node() {
                ExprNode::Lit { .. } if arguments.is_empty() => return Ok(head),
                ExprNode::Const { name, .. } if Self::primitive(name) => return Ok(expression),
                ExprNode::Const { name, .. }
                    if matches!(self.environment.find(name), Some(ConstantInfo::Ctor(_))) =>
                {
                    self.metadata()?;
                    if self.externs.as_ref().unwrap().get(name).is_some()
                        || self.replacements.as_ref().unwrap().get(name).is_some()
                    {
                        return Err(unsupported("source operator dictionary replacement"));
                    }
                    return Ok(expression);
                }
                ExprNode::Const { name, levels } if Self::dictionary_name(name) => {
                    self.metadata()?;
                    if self.externs.as_ref().unwrap().get(name).is_some()
                        || self.replacements.as_ref().unwrap().get(name).is_some()
                    {
                        return Err(unsupported("source operator dictionary replacement"));
                    }
                    let Some(ConstantInfo::Defn(definition)) = self.environment.find(name) else {
                        return Err(unsupported("source operator dictionary definition"));
                    };
                    if definition.safety != DefinitionSafety::Safe
                        || definition.base.level_params.len() != levels.len()
                    {
                        return Err(unsupported("source operator dictionary definition"));
                    }
                    self.meter.charge_expression(&definition.value)?;
                    definition.value.clone()
                }
                ExprNode::Lam { body, .. } if !arguments.is_empty() => {
                    self.meter.charge_expression(body)?;
                    let argument = arguments.remove(0);
                    body.subst_loose(0, &[argument])
                        .map_err(|_| CompileError::Limit)?
                }
                ExprNode::LetE { value, body, .. } => {
                    self.meter.charge_expression(body)?;
                    self.meter.charge_expression(value)?;
                    body.subst_loose(0, std::slice::from_ref(value))
                        .map_err(|_| CompileError::Limit)?
                }
                ExprNode::Proj {
                    struct_name,
                    idx,
                    expr,
                } => {
                    let constructor = self.dictionary(expr.clone(), depth + 1)?;
                    let mut head = source_without_metadata(&constructor, self.meter)?;
                    let mut fields = Vec::new();
                    while let ExprNode::App { f, a } = head.node() {
                        self.meter.charge(1)?;
                        fields
                            .try_reserve(1)
                            .map_err(|_| CompileError::Allocation)?;
                        fields.push(a);
                        head = source_without_metadata(f, self.meter)?;
                    }
                    let ExprNode::Const { name, .. } = head.node() else {
                        return Err(unsupported("source operator dictionary constructor"));
                    };
                    let Some(ConstantInfo::Ctor(info)) = self.environment.find(name) else {
                        return Err(unsupported("source operator dictionary constructor"));
                    };
                    if &info.induct != struct_name
                        || *idx >= u64::from(info.num_fields)
                        || fields.len() as u64
                            != u64::from(info.num_params) + u64::from(info.num_fields)
                    {
                        return Err(unsupported("source operator dictionary projection"));
                    }
                    fields[fields.len() - 1 - (u64::from(info.num_params) + idx) as usize].clone()
                }
                _ => return Err(unsupported("source operator dictionary")),
            };
            expression = arguments.into_iter().fold(next, Expr::app);
        }
    }

    // Numerals can be elaborated as dictionary applications. Compare the
    // actual projected values: different syntax may still fold to equal arms.
    fn literal_arm(&mut self, arm: &fln_core::expr::Expr) -> Result<fln_core::expr::Expr> {
        use fln_core::expr::ExprNode;
        let arm = source_without_metadata(arm, self.meter)?;
        if !arm.has_loose_bvars()
            && let Some((head, _)) = source_spine::<3>(arm, self.meter)?
            && matches!(head.node(), ExprNode::Const { name, .. }
                if name == &Name::from_components(["OfNat", "ofNat"]))
        {
            return self.dictionary(arm.clone(), 0);
        }
        Ok(arm.clone())
    }

    fn unary_argument<'e>(
        &mut self,
        expression: &'e fln_core::expr::Expr,
        locals: &[SourceUseBinding],
    ) -> Result<Option<&'e fln_core::expr::Expr>> {
        use fln_core::expr::ExprNode;
        let Some((head, [argument])) = source_spine::<1>(expression, self.meter)? else {
            return Ok(None);
        };
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(None);
        };
        if !levels.is_empty() || !Self::unary_primitive(name) {
            return Ok(None);
        }
        // The pin has no floating-point literal folders. The other admitted
        // unary rows require an unchanged dynamic slot to survive folding.
        if !Self::floating(name) {
            self.original_parameter(argument, locals)?;
        }
        self.native(name)?;
        Ok(Some(argument))
    }

    fn binary_arguments<'e>(
        &mut self,
        expression: &'e fln_core::expr::Expr,
        locals: &[SourceUseBinding],
    ) -> Result<Option<[&'e fln_core::expr::Expr; 2]>> {
        use fln_core::expr::{Expr, ExprNode, FVarId};
        // In the imported environment String.decEq returns a decision, not
        // a Bool. Only its checked projection on the same two slots has the
        // dependency mask of the native equality primitive.
        let binary = source_spine::<2>(expression, self.meter)?;
        if let Some((head, [proposition, decision])) = binary
            && matches!(head.node(), ExprNode::Const { name, levels }
                if name == &Name::from_components(["Decidable", "decide"]) && levels.is_empty())
            && let Some((equality, [ty, left, right])) = source_spine::<3>(proposition, self.meter)?
            && matches!(equality.node(), ExprNode::Const { name, levels }
                if name == &Name::from_components(["Eq"]) && levels.len() == 1)
            && matches!(ty.node(), ExprNode::Const { name, levels }
                if name == &Name::from_components(["String"]) && levels.is_empty())
            && let Some((dictionary, arguments)) = source_spine::<2>(decision, self.meter)?
            && matches!(dictionary.node(), ExprNode::Const { name, levels }
                if name == &Name::from_components(["String", "decEq"]) && levels.is_empty())
        {
            self.dynamic_parameters(&arguments, locals)?;
            if arguments != [left, right] {
                return Err(unsupported("mismatched String equality operands"));
            }
            let mut limits = self.ingress;
            limits.max_nodes = limits
                .max_nodes
                .min(usize::try_from(self.meter.0).unwrap_or(usize::MAX));
            let mut visited = 0;
            let matched = crate::runtime::Preparation::string_decision_contract(
                self.environment,
                limits,
                &mut visited,
            );
            self.meter.charge(visited)?;
            if !matched.map_err(Self::ingress_error)? {
                return Err(unsupported("unproved String equality decision"));
            }
            return Ok(Some(arguments));
        }
        if let Some((head, arguments)) = binary
            && let ExprNode::Const { name, levels } = head.node()
            && levels.is_empty()
            && Self::primitive(name)
        {
            if !Self::nonerasing_primitive(name) {
                self.dynamic_parameters(&arguments, locals)?;
            }
            self.native(name)?;
            return Ok(Some(arguments));
        }
        let Some((head, [a, b, result, dictionary, left, right])) =
            source_spine::<6>(expression, self.meter)?
        else {
            return Ok(None);
        };
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(None);
        };
        let primitive = [
            ("HAdd.hAdd", "Nat.add"),
            ("HSub.hSub", "Nat.sub"),
            ("HMul.hMul", "Nat.mul"),
            ("HPow.hPow", "Nat.pow"),
            ("HDiv.hDiv", "Nat.div"),
            ("HMod.hMod", "Nat.mod"),
            ("HAnd.hAnd", "Nat.land"),
            ("HOr.hOr", "Nat.lor"),
            ("HXor.hXor", "Nat.xor"),
            ("HShiftLeft.hShiftLeft", "Nat.shiftLeft"),
            ("HShiftRight.hShiftRight", "Nat.shiftRight"),
            ("HAppend.hAppend", "String.append"),
        ]
        .into_iter()
        .find_map(|(operator, implementation)| {
            (name == &Name::from_components(operator.split('.')))
                .then(|| Name::from_components(implementation.split('.')))
        });
        let Some(mut primitive) = primitive else {
            return Ok(None);
        };
        let normalized = [
            normalized_source_type(a, self.environment, self.ingress, self.meter)?,
            normalized_source_type(b, self.environment, self.ingress, self.meter)?,
            normalized_source_type(result, self.environment, self.ingress, self.meter)?,
        ];
        let mut carrier = if primitive == Name::from_components(["String", "append"]) {
            Name::from_components(["String"])
        } else {
            Name::from_components(["Nat"])
        };
        if let ExprNode::Const { name, levels } = normalized[0].node()
            && levels.is_empty()
            && (name == &Name::from_components(["Float"])
                || name == &Name::from_components(["Float32"]))
        {
            let operation = ["add", "sub", "mul", "div"]
                .into_iter()
                .find(|operation| primitive == Name::from_components(["Nat", *operation]));
            let Some(operation) = operation else {
                return Err(unsupported("source floating-point operator"));
            };
            carrier = name.clone();
            primitive = Name::str(carrier.clone(), operation);
        }
        if levels.len() != 3
            || normalized.iter().any(|ty| {
                !matches!(ty.node(), ExprNode::Const { name, levels }
                    if name == &carrier && levels.is_empty())
            })
            || dictionary.has_loose_bvars()
            || dictionary.has_fvar()
        {
            return Err(unsupported("source operator dictionary arguments"));
        }
        let x = Expr::fvar(FVarId(Name::from_components(["_fln_ir_source_left"])));
        let y = Expr::fvar(FVarId(Name::from_components(["_fln_ir_source_right"])));
        let application = [a, b, result, dictionary]
            .into_iter()
            .cloned()
            .chain([x.clone(), y.clone()])
            .fold(head.clone(), Expr::app);
        let resolved = self.dictionary(application, 0)?;
        let Some((head, [actual_left, actual_right])) = source_spine::<2>(&resolved, self.meter)?
        else {
            return Err(unsupported("source operator dictionary result"));
        };
        if !matches!(head.node(), ExprNode::Const { name, levels }
            if name == &primitive && levels.is_empty())
            || actual_left != &x
            || actual_right != &y
        {
            return Err(unsupported("source operator dictionary result"));
        }
        if !Self::nonerasing_primitive(&primitive) {
            self.dynamic_parameters(&[left, right], locals)?;
        }
        self.native(&primitive)?;
        Ok(Some([left, right]))
    }

    /// A checked case that selects a constructor field necessarily retains its
    /// dynamic major. Follow that dependency through an unknown callback too,
    /// while leaving constant-arm and known-constructor specialization outside
    /// this profile. Motives are erased; actual minor captures remain relevant.
    fn projection_case(
        &mut self,
        head: &fln_core::expr::Expr,
        arguments: &[&fln_core::expr::Expr],
        locals: &mut Vec<SourceUseBinding>,
        depth: usize,
    ) -> Result<Option<SourceUse>> {
        use fln_core::expr::ExprNode;
        use fln_env::constants::ConstantInfo;

        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(None);
        };
        let Some(ConstantInfo::Rec(recursor)) = self.environment.find(name) else {
            return Ok(None);
        };
        let [family] = recursor.all.as_slice() else {
            return Ok(None);
        };
        if recursor.is_unsafe
            || recursor.num_params != 0
            || recursor.num_indices != 0
            || recursor.num_motives != 1
            || levels.len() != recursor.base.level_params.len()
            || arguments.len() != recursor.num_minors as usize + 2
        {
            return Ok(None);
        }
        let Some(layout) = source_data_layout(family, self.environment, self.meter)? else {
            return Ok(None);
        };
        if layout.constructors().len() != recursor.num_minors as usize
            || recursor.rules.len() != recursor.num_minors as usize
        {
            return Ok(None);
        }
        // The spine is reversed: major, last minor, ..., first minor, motive.
        // A parameter-headed application cannot expose a known constructor to
        // the pin's simplifier. A let alias or an explicit constructor can.
        let major = arguments[0];
        let mut major_head = source_without_metadata(major, self.meter)?;
        while let ExprNode::App { f, .. } = major_head.node() {
            self.meter.charge(1)?;
            major_head = source_without_metadata(f, self.meter)?;
        }
        let ExprNode::BVar { idx } = major_head.node() else {
            return Ok(None);
        };
        let index = locals
            .len()
            .checked_sub(*idx as usize + 1)
            .ok_or_else(|| unsupported("open source case"))?;
        if !locals[index].parameter {
            return Ok(None);
        }
        let mut projects_field = false;
        for (index, (constructor, fields)) in layout.constructors().enumerate() {
            self.meter.charge(1)?;
            let rule = &recursor.rules[index];
            if &rule.ctor != constructor || rule.nfields as usize != fields.len() {
                return Ok(None);
            }
            let mut body = arguments[recursor.num_minors as usize - index];
            let mut binders = 0;
            loop {
                body = source_without_metadata(body, self.meter)?;
                let ExprNode::Lam { body: next, .. } = body.node() else {
                    break;
                };
                self.meter.charge(1)?;
                binders += 1;
                body = next;
            }
            if binders < fields.len() {
                return Ok(None);
            }
            if let ExprNode::BVar { idx } = body.node() {
                if (*idx as usize) < binders {
                    // Constructor fields precede the induction hypotheses in
                    // the checked minor telescope. An IH is not a projection.
                    let field = binders - *idx as usize - 1;
                    if field >= fields.len() {
                        return Ok(None);
                    }
                    projects_field = true;
                }
            } else if body.has_loose_bvars() {
                return Ok(None);
            }
        }
        if !projects_field {
            return Ok(None);
        }
        self.metadata()?;
        if self.externs.as_ref().unwrap().get(name).is_some()
            || self.replacements.as_ref().unwrap().get(name).is_some()
        {
            return Err(unsupported("source case replacement"));
        }
        let mut used = self.value(major, locals, depth + 1)?;
        for minor in &arguments[1..arguments.len() - 1] {
            let capture = self.value(minor, locals, depth + 1)?;
            self.merge(&mut used, &capture)?;
        }
        Ok(Some(used))
    }

    fn value(
        &mut self,
        expression: &fln_core::expr::Expr,
        locals: &mut Vec<SourceUseBinding>,
        depth: usize,
    ) -> Result<SourceUse> {
        use fln_core::expr::ExprNode;
        if depth >= 128 {
            return Err(CompileError::Limit);
        }
        self.meter.charge(1)?;
        if !expression.has_loose_bvars() {
            self.meter.charge_expression(expression)?;
            return self.empty(false);
        }
        let expression = source_without_metadata(expression, self.meter)?;
        match expression.node() {
            ExprNode::BVar { idx } => {
                let index = locals
                    .len()
                    .checked_sub(*idx as usize + 1)
                    .ok_or_else(|| unsupported("open source export"))?;
                let mut used = self.empty(true)?;
                self.merge(&mut used, &locals[index].value)?;
                // Reading a let-bound value does not run its initializer again.
                used.discardable = true;
                Ok(used)
            }
            ExprNode::App { .. } => {
                if let Some(argument) = self.unary_argument(expression, locals)? {
                    return self.value(argument, locals, depth + 1);
                }
                if let Some(arguments) = self.binary_arguments(expression, locals)? {
                    // Only a direct return of a validated binary operation on
                    // original slots has exactly the callee's ownership needs.
                    // An owned use dominates a borrowed use of the same slot.
                    if depth == 0
                        && locals.len() == self.arity
                        && self.natives.len() == 1
                        && let Some(operation) = self
                            .natives
                            .first()
                            .and_then(recursive_signatures::primitive)
                        && arguments
                            .iter()
                            .all(|a| matches!(a.node(), ExprNode::BVar { .. }))
                    {
                        use fln_vm::extern_row::ArgumentOwnership;
                        let policies =
                            native_argument_policies(operation, arguments.len(), self.meter)?;
                        let mut owned = self.empty(false)?.parameters;
                        for (argument, policy) in arguments.into_iter().zip(policies) {
                            let index = self.original_parameter(argument, locals)?;
                            match policy {
                                ArgumentOwnership::Borrowed | ArgumentOwnership::Scalar => {}
                                ArgumentOwnership::Owned => owned[index] = true,
                                ArgumentOwnership::Unique => {
                                    return Err(unsupported("source unique ownership"));
                                }
                            }
                        }
                        self.direct_ownership = Some(owned);
                    }
                    let mut used = self.empty(true)?;
                    let mut discardable = true;
                    for argument in arguments {
                        let argument = self.value(argument, locals, depth + 1)?;
                        discardable &=
                            argument.discardable || !argument.parameters.iter().any(|used| *used);
                        self.merge(&mut used, &argument)?;
                    }
                    // Closed subexpressions carry no parameter dependencies;
                    // their effects cannot change which source slots are used.
                    used.discardable = discardable;
                    return Ok(used);
                }
                if let Some([condition, no, yes]) =
                    source_boolean_case(expression, self.environment, self.ingress, self.meter)?
                {
                    let no = self.literal_arm(no)?;
                    let yes = self.literal_arm(yes)?;
                    let literal = |part: &fln_core::expr::Expr| match part.node() {
                        ExprNode::Lit { .. } => true,
                        ExprNode::Const { name, levels } => {
                            levels.is_empty()
                                && (name == &Name::from_components(["Bool", "true"])
                                    || name == &Name::from_components(["Bool", "false"]))
                        }
                        _ => false,
                    };
                    // Distinct closed literal arms cannot fold into one while
                    // the scrutinee is dynamic. Other arms may be specialized
                    // to the same result; their source ABI stays unproved.
                    if no == yes || !literal(&no) || !literal(&yes) {
                        return Err(unsupported("specializable source Boolean arms"));
                    }
                    let used = self.value(condition, locals, depth + 1)?;
                    if !used.parameters.iter().any(|used| *used) {
                        return Err(unsupported("specializable source Boolean discriminator"));
                    }
                    return Ok(used);
                }
                let mut head = expression;
                let mut arguments = Vec::new();
                while let ExprNode::App { f, a } = head.node() {
                    self.meter.charge(1)?;
                    arguments
                        .try_reserve(1)
                        .map_err(|_| CompileError::Allocation)?;
                    arguments.push(a);
                    head = source_without_metadata(f, self.meter)?;
                }
                if let Some(used) = self.projection_case(head, &arguments, locals, depth)? {
                    return Ok(used);
                }
                if let ExprNode::Const { name, levels } = head.node()
                    && let Some(fln_env::constants::ConstantInfo::Ctor(constructor)) =
                        self.environment.find(name)
                {
                    let fields = constructor.num_fields as usize;
                    if arguments.len().checked_sub(fields) != Some(constructor.num_params as usize)
                        || levels.len() != constructor.base.level_params.len()
                    {
                        return Err(unsupported("source constructor arguments"));
                    }
                    let layout = if constructor.num_params == 0 && levels.is_empty() {
                        source_data_layout(&constructor.induct, self.environment, self.meter)?
                    } else {
                        // The spine is reversed. Reconstruct the fully applied
                        // family from the erased prefix and check the same
                        // representation as the exported signature. Only the
                        // payload can keep a runtime argument live.
                        use fln_core::expr::Expr;
                        self.meter.charge(levels.len())?;
                        let mut ty = Expr::const_(constructor.induct.clone(), levels.clone());
                        for parameter in arguments[fields..].iter().rev() {
                            self.meter.charge(1)?;
                            ty = Expr::app(ty, (*parameter).clone());
                        }
                        CompilerData::from_applied_sum(
                            &ty,
                            |name| self.environment.find(name),
                            |work| self.meter.charge(work),
                        )?
                    };
                    let Some(layout) = layout else {
                        return Err(unsupported("specializable source call"));
                    };
                    if layout
                        .constructors()
                        .nth(constructor.cidx as usize)
                        .is_none_or(|(constructor, _)| constructor != name)
                    {
                        return Err(unsupported("source constructor arguments"));
                    }
                    arguments.truncate(fields);
                    self.metadata()?;
                    if self.externs.as_ref().unwrap().get(name).is_some() {
                        return Err(unsupported("source constructor replacement"));
                    }
                    if let Some(target) = self.replacements.as_ref().unwrap().get(name) {
                        // Generated cache constructors retain every original
                        // field after the computed prefix. A different target
                        // could discard one, changing the public telescope.
                        self.meter.charge(1)?;
                        let Some(constructors) = &mut self.constructors else {
                            return Err(unsupported("source constructor replacement"));
                        };
                        constructors
                            .try_reserve(1)
                            .map_err(|_| CompileError::Allocation)?;
                        constructors.push((
                            constructor.cidx as usize,
                            name.clone(),
                            target.clone(),
                        ));
                    }
                    // Every supported field is relevant. Allocation and
                    // single-field wrapper erasure both preserve the field's
                    // dependencies; neither can change the reduced telescope.
                    let mut used = self.empty(true)?;
                    let mut discardable = true;
                    for argument in arguments {
                        let argument = self.value(argument, locals, depth + 1)?;
                        discardable &=
                            argument.discardable || !argument.parameters.iter().any(|used| *used);
                        self.merge(&mut used, &argument)?;
                    }
                    used.discardable = discardable;
                    return Ok(used);
                }
                let ExprNode::BVar { idx } = head.node() else {
                    return Err(unsupported("specializable source call"));
                };
                let index = locals
                    .len()
                    .checked_sub(*idx as usize + 1)
                    .ok_or_else(|| unsupported("open source call"))?;
                if !locals[index].parameter {
                    return Err(unsupported("local source call"));
                }
                let mut used = self.value(head, locals, depth + 1)?;
                for argument in arguments {
                    let argument = self.value(argument, locals, depth + 1)?;
                    self.merge(&mut used, &argument)?;
                }
                used.discardable = false;
                Ok(used)
            }
            ExprNode::LetE { value, body, .. } => {
                self.push_let(value, locals, depth)?;
                let result = self.value(body, locals, depth + 1);
                locals.pop();
                result
            }
            ExprNode::Lam { body, .. } => {
                let value = self.empty(true)?;
                locals
                    .try_reserve(1)
                    .map_err(|_| CompileError::Allocation)?;
                locals.push(SourceUseBinding {
                    parameter: false,
                    origin: None,
                    value,
                });
                let result = self.value(body, locals, depth + 1);
                locals.pop();
                result.map(|mut used| {
                    used.discardable = true;
                    used
                })
            }
            _ => Err(unsupported("source reduction expression")),
        }
    }

    fn push_let(
        &mut self,
        value: &fln_core::expr::Expr,
        locals: &mut Vec<SourceUseBinding>,
        depth: usize,
    ) -> Result<()> {
        use fln_core::expr::ExprNode;
        // Only a literal reference to a source parameter or another proven
        // alias survives unchanged through ConstantFold. Do not infer an
        // origin merely from a matching dependency bitset: x - x, for example,
        // could become a constant before ReduceArity runs.
        let alias = source_without_metadata(value, self.meter)?;
        let origin = if let ExprNode::BVar { idx } = alias.node() {
            (*idx as usize)
                .checked_add(1)
                .and_then(|offset| locals.len().checked_sub(offset))
                .and_then(|index| locals.get(index))
                .and_then(|binding| binding.origin)
        } else {
            None
        };
        let value = self.value(value, locals, depth + 1)?;
        if !value.discardable && value.parameters.iter().any(|used| *used) {
            return Err(unsupported("parameter-dependent source initializer"));
        }
        locals
            .try_reserve(1)
            .map_err(|_| CompileError::Allocation)?;
        locals.push(SourceUseBinding {
            parameter: false,
            origin,
            value,
        });
        Ok(())
    }

    fn parameters(&mut self, value: &fln_core::expr::Expr) -> Result<Vec<bool>> {
        use fln_core::expr::ExprNode;
        let mut body = value;
        let mut count = 0;
        let mut locals = Vec::new();
        while count < self.arity {
            self.meter.charge(1)?;
            match body.node() {
                ExprNode::Lam { body: next, .. } => {
                    let mut value = self.empty(true)?;
                    value.parameters[count] = true;
                    locals
                        .try_reserve(1)
                        .map_err(|_| CompileError::Allocation)?;
                    locals.push(SourceUseBinding {
                        parameter: true,
                        origin: Some(count),
                        value,
                    });
                    count += 1;
                    body = next;
                }
                ExprNode::LetE {
                    value, body: next, ..
                } => {
                    self.push_let(value, &mut locals, 0)?;
                    body = next;
                }
                ExprNode::MData { expr, .. } => body = expr,
                _ => return Err(unsupported("source export lambda telescope")),
            }
        }
        Ok(self.value(body, &mut locals, 0)?.parameters)
    }
}

fn source_parameter_uses(
    value: &fln_core::expr::Expr,
    params: &mut [IrParam],
    environment: &crate::Environment,
    ingress: fln_comp::ingress::IngressLimits,
    meter: &mut Budget,
    constructors: &mut Vec<(usize, Name, Name)>,
) -> Result<(Vec<bool>, bool)> {
    let arity = params.len();
    match simple_source_parameter_uses(value, arity, environment, ingress, meter) {
        Err(CompileError::Unsupported {
            what:
                "specializable source call"
                | "parameter-dependent source initializer"
                | "specializable Boolean source case",
        }) => {
            let mut checks = SourceUses {
                environment,
                arity,
                ingress,
                meter,
                constructors: Some(constructors),
                direct_ownership: None,
                externs: None,
                replacements: None,
                natives: std::collections::BTreeSet::new(),
                float_model_checked: false,
            };
            let used = checks.parameters(value)?;
            if let Some(owned) = checks.direct_ownership {
                for (param, owned) in params.iter_mut().zip(owned) {
                    param.borrow = !owned && matches!(param.ty, IrType::Object | IrType::TObject);
                }
                Ok((used, true))
            } else {
                Ok((used, false))
            }
        }
        result => result.map(|used| (used, false)),
    }
}

/// Executable layouts and persisted compiler metadata must use the same
/// checked projection. The opaque interface owns the supported shape and the
/// pin's carrier rules; this backend only reserves its canonical runtime tags.
fn source_data_layout(
    name: &Name,
    environment: &crate::Environment,
    meter: &mut Budget,
) -> Result<Option<CompilerData>> {
    use fln_env::constants::ConstantInfo;

    meter.charge(1)?;
    let Some(ConstantInfo::Induct(inductive)) = environment.find(name) else {
        return Ok(None);
    };
    CompilerData::from_inductive(
        inductive,
        |name| environment.find(name),
        |work| meter.charge(work),
    )
}

fn reserve_source_layout(
    layout: &CompilerData,
    fields: &mut Vec<SourceConstructor>,
    meter: &mut Budget,
) -> Result<()> {
    meter.charge(layout.constructors().len())?;
    fields
        .try_reserve(layout.constructors().len().saturating_sub(fields.len()))
        .map_err(|_| CompileError::Allocation)?;
    for (index, (_, constructor_fields)) in layout.constructors().enumerate() {
        meter.charge(constructor_fields.len())?;
        if let Some(previous) = fields.get(index) {
            if layout.unboxed_field().is_some() {
                if !matches!(previous, SourceConstructor::Unboxed(_)) {
                    return Err(unsupported("conflicting source constructor layouts"));
                }
                continue;
            }
            let SourceConstructor::Standard(previous) = previous else {
                return Err(unsupported("conflicting source constructor layouts"));
            };
            // The private compiler distinguishes the complete runtime shape.
            // Two public types may share a shape, but not assign different
            // layouts to the same canonical source ordinal. Nat and String
            // both occupy object slots; Bool changes a slot's representation.
            if previous.len() != constructor_fields.len()
                || previous
                    .iter()
                    .zip(constructor_fields)
                    .any(|(left, right)| (*left == IrType::UInt8) != (*right == IrType::UInt8))
            {
                return Err(unsupported("conflicting source constructor layouts"));
            }
        } else if let Some(field) = layout.unboxed_field() {
            fields.push(SourceConstructor::Unboxed(field.clone()));
        } else {
            let mut copy = Vec::new();
            copy.try_reserve_exact(constructor_fields.len())
                .map_err(|_| CompileError::Allocation)?;
            copy.extend_from_slice(constructor_fields);
            fields.push(SourceConstructor::Standard(copy));
        }
    }
    Ok(())
}

fn source_data_default(
    ty: &fln_core::expr::Expr,
    environment: &crate::Environment,
    meter: &mut Budget,
) -> Result<Option<ReducedArgument>> {
    use fln_core::expr::ExprNode;
    let ExprNode::Const { name, levels } = source_without_metadata(ty, meter)?.node() else {
        return Ok(None);
    };
    if !levels.is_empty() {
        return Ok(None);
    }
    let Some(layout) = source_data_layout(name, environment, meter)? else {
        return Ok(None);
    };
    let (first_name, first_fields) = layout
        .constructors()
        .next()
        .ok_or_else(|| invariant("empty source data"))?;
    if first_fields.is_empty() {
        return Ok(Some(ReducedArgument::Literal(
            IrLit::Num(IrNat::Small(0)),
            layout.carrier().clone(),
        )));
    }
    // A nullary first constructor above is a valid inhabitant even for a
    // recursive family. A recursive field cannot otherwise be replaced with a
    // Nat/String dummy merely because it has the same object carrier; some
    // recursive families have no finite inhabitant at all.
    if layout.is_recursive() {
        return Err(unsupported("unused recursive source parameter"));
    }
    if let Some(field) = layout.unboxed_field() {
        let literal = match field {
            IrType::TObject | IrType::UInt8 => IrLit::Num(IrNat::Small(0)),
            IrType::Object => IrLit::Str(String::new()),
            _ => return Err(invariant("unboxed source field carrier")),
        };
        return Ok(Some(ReducedArgument::Literal(literal, field.clone())));
    }
    let mut fields = Vec::new();
    fields
        .try_reserve_exact(first_fields.len())
        .map_err(|_| CompileError::Allocation)?;
    for ty in first_fields {
        meter.charge(1)?;
        let literal = match ty {
            IrType::TObject | IrType::UInt8 => IrLit::Num(IrNat::Small(0)),
            IrType::Object => IrLit::Str(String::new()),
            _ => return Err(invariant("source data field carrier")),
        };
        fields.push((literal, ty.clone()));
    }
    let scalar_bytes = fields.iter().filter(|(_, ty)| *ty == IrType::UInt8).count();
    Ok(Some(ReducedArgument::Constructor(
        IrCtorInfo {
            name: first_name.clone(),
            cidx: 0,
            size: (fields.len() - scalar_bytes) as u64,
            usize: 0,
            ssize: scalar_bytes as u64,
        },
        fields,
    )))
}

fn check_source_float(
    name: &Name,
    environment: &crate::Environment,
    ingress: fln_comp::ingress::IngressLimits,
    meter: &mut Budget,
) -> Result<()> {
    use fln_core::expr::ExprNode;
    use fln_core::level::Level;
    use fln_env::constants::ConstantInfo;

    meter.charge(1)?;
    // This is exactly the bounded seed's scalar type declaration. A record
    // named Float cannot acquire a native ABI through its spelling alone.
    if matches!(environment.find(name), Some(ConstantInfo::Axiom(value))
        if !value.is_unsafe && value.base.level_params.is_empty()
            && matches!(value.base.type_.node(), ExprNode::Sort { level }
                if level == &Level::one()))
    {
        return Ok(());
    }
    let mut visited = 0;
    let mut limits = ingress;
    limits.max_nodes = limits
        .max_nodes
        .min(usize::try_from(meter.0).unwrap_or(usize::MAX));
    let matches = crate::source_intrinsics::float::matches(
        environment,
        &mut None,
        &mut None,
        &mut visited,
        limits,
    );
    meter.charge(visited)?;
    match matches {
        Ok(true) => Ok(()),
        Err(error) if error.is_resource_exhaustion() => Err(CompileError::Limit),
        _ => Err(unsupported("source floating-point model")),
    }
}

// ToImpureType instantiates a trivial structure's constructor before choosing
// the field carrier. The generic layout alone says TObject for a parameter,
// even when a particular application returns an unboxed enum. Project the
// field in the checked private entry so FIR sees the normal concrete ABI and
// keeps its own internal constructor tags. Never change the logical owner.
fn source_result_projection(
    ty: &fln_core::expr::Expr,
    environment: &crate::Environment,
    meter: &mut Budget,
) -> Result<Option<(Name, fln_core::expr::Expr)>> {
    use fln_core::expr::ExprNode;
    use fln_env::constants::ConstantInfo;

    let mut args = Vec::new();
    let mut head = ty;
    while let ExprNode::App { f, a } = head.node() {
        meter.charge(1)?;
        args.try_reserve(1).map_err(|_| CompileError::Allocation)?;
        args.push(a);
        head = f;
    }
    let ExprNode::Const { name, levels } = head.node() else {
        return Ok(None);
    };
    if args.is_empty() {
        return Ok(None);
    }
    let Some(ConstantInfo::Induct(family)) = environment.find(name) else {
        return Ok(None);
    };
    let [constructor] = family.ctors.as_slice() else {
        return Ok(None);
    };
    let Some(ConstantInfo::Ctor(ctor)) = environment.find(constructor) else {
        return Ok(None);
    };
    if family.num_params as usize != args.len()
        || family.base.level_params.len() != levels.len()
        || ctor.num_fields != 1
    {
        return Ok(None);
    }
    let mut telescope = &ctor.base.type_;
    for _ in &args {
        meter.charge(1)?;
        let ExprNode::ForallE { body, .. } = telescope.node() else {
            return Ok(None);
        };
        telescope = body;
    }
    let ExprNode::ForallE { binder_type, .. } = telescope.node() else {
        return Ok(None);
    };
    // Arguments were collected right to left, in de Bruijn order.
    let ExprNode::BVar { idx } = binder_type.node() else {
        return Ok(None);
    };
    let Some(&field) = args.get(*idx as usize) else {
        return Ok(None);
    };
    if !matches!(field.node(), ExprNode::Const { levels, .. } if levels.is_empty()) {
        return Ok(None);
    }
    let layout = CompilerData::from_inductive_metadata(
        family,
        |name| environment.find(name),
        |work| meter.charge(work),
    )?;
    if layout
        .as_ref()
        .and_then(CompilerData::unboxed_field)
        .is_none()
    {
        return Ok(None);
    }
    Ok(Some((name.clone(), field.clone())))
}

// Walk source types before erasure. In particular, a proof/type argument must
// not disappear and silently change the exported source calling convention.
fn source_carrier(
    ty: &fln_core::expr::Expr,
    environment: &crate::Environment,
    ingress: fln_comp::ingress::IngressLimits,
    constructor_fields: &mut Vec<SourceConstructor>,
    meter: &mut Budget,
) -> Result<IrType> {
    use fln_core::expr::ExprNode;
    let nat = Name::from_components(["Nat"]);
    let string = Name::from_components(["String"]);
    let boolean = Name::from_components(["Bool"]);
    let mut pending = vec![ty];
    let mut result = None;
    while let Some(ty) = pending.pop() {
        meter.charge(1)?;
        let carrier = match ty.node() {
            ExprNode::Const { name, levels } if levels.is_empty() && name == &nat => {
                IrType::TObject
            }
            ExprNode::Const { name, levels } if levels.is_empty() && name == &string => {
                IrType::Object
            }
            ExprNode::Const { name, levels } if levels.is_empty() && name == &boolean => {
                IrType::UInt8
            }
            ExprNode::Const { name, levels }
                if levels.is_empty()
                    && (name == &Name::from_components(["Float"])
                        || name == &Name::from_components(["Float32"])) =>
            {
                check_source_float(name, environment, ingress, meter)?;
                if name == &Name::from_components(["Float32"]) {
                    IrType::Float32
                } else {
                    IrType::Float
                }
            }
            ExprNode::Const { name, levels } if levels.is_empty() => {
                let layout = source_data_layout(name, environment, meter)?
                    .ok_or_else(|| unsupported("source export carrier"))?;
                reserve_source_layout(&layout, constructor_fields, meter)?;
                layout.carrier().clone()
            }
            // Normalizing Unit unfolds its abbreviation to PUnit.{1}. A
            // bare universe-polymorphic constant has no fixed runtime ABI.
            // At Type, require the checked Sort singleton and its *empty*
            // constructor before reserving the immediate tag for the caller.
            ExprNode::Const { name, levels }
                if levels.as_slice() == [fln_core::level::Level::one()] =>
            {
                let Some(fln_env::constants::ConstantInfo::Induct(family)) = environment.find(name)
                else {
                    return Err(unsupported("source export carrier"));
                };
                if family.base.level_params.len() != 1 || family.num_params != 0 {
                    return Err(unsupported("source export carrier"));
                }
                let layout = CompilerData::from_inductive_metadata(
                    family,
                    |n| environment.find(n),
                    |work| meter.charge(work),
                )?
                .filter(|layout| {
                    layout.carrier() == &IrType::Tagged
                        && layout.constructors().len() == 1
                        && matches!(layout.constructors().next(), Some((_, [])))
                })
                .ok_or_else(|| unsupported("source export carrier"))?;
                reserve_source_layout(&layout, constructor_fields, meter)?;
                IrType::Tagged
            }
            ExprNode::App { .. } => {
                let layout = CompilerData::from_applied_sum(
                    ty,
                    |name| environment.find(name),
                    |work| meter.charge(work),
                )?
                .ok_or_else(|| unsupported("source export carrier"))?;
                reserve_source_layout(&layout, constructor_fields, meter)?;
                layout.carrier().clone()
            }
            ExprNode::ForallE {
                binder_type, body, ..
            } => {
                pending
                    .try_reserve(2)
                    .map_err(|_| CompileError::Allocation)?;
                pending.push(body);
                pending.push(binder_type);
                IrType::Object
            }
            ExprNode::MData { expr, .. } => {
                pending.push(expr);
                continue;
            }
            _ => return Err(unsupported("source export carrier")),
        };
        result.get_or_insert(carrier);
    }
    result.ok_or_else(|| invariant("source carrier"))
}

// Leading lets may bind captured values. Only index zero in the lambda
// body denotes the argument. A value returning a function without an
// explicit lambda gives no evidence that its argument can be dropped.
fn unused_unary_argument(value: &fln_core::expr::Expr, meter: &mut Budget) -> Result<bool> {
    use fln_core::expr::ExprNode;
    let mut value = source_without_metadata(value, meter)?;
    while let ExprNode::LetE { body, .. } = value.node() {
        meter.charge(1)?;
        value = source_without_metadata(body, meter)?;
    }
    let ExprNode::Lam { body, .. } = value.node() else {
        return Ok(false);
    };
    if body.loose_bvar_range() <= 1 {
        return Ok(!body.has_loose_bvars());
    }
    meter.charge_expression(body)?;
    Ok(!body.has_loose_bvar(0))
}

/// A complete lambda telescope followed by a bare bound variable needs no
/// closure application. Do not look through lets, calls, or other operations
/// that may evaluate even when they do not contribute to the result.
fn returned_argument(
    mut value: &fln_core::expr::Expr,
    arity: usize,
    meter: &mut Budget,
) -> Result<Option<usize>> {
    use fln_core::expr::ExprNode;
    for _ in 0..arity {
        meter.charge(1)?;
        let ExprNode::Lam { body, .. } = source_without_metadata(value, meter)?.node() else {
            return Ok(None);
        };
        value = body;
    }
    match source_without_metadata(value, meter)?.node() {
        ExprNode::BVar { idx } => Ok(arity
            .checked_sub(1)
            .and_then(|last| last.checked_sub(*idx as usize))),
        _ => Ok(None),
    }
}

fn source_signature(
    definition: &fln_env::constants::DefinitionVal,
    normalized_type: &fln_core::expr::Expr,
    erasures: &[bool],
    recursive_parameters: Option<&recursive_signatures::Parameters>,
    runtime: &crate::runtime_imports::RuntimeEnvironment,
    execution: crate::EngineExecutionLimits,
    meter: &mut Budget,
) -> Result<SourceExport> {
    use fln_core::expr::ExprNode;
    let environment = &runtime.environment;
    let ingress = execution.ingress;
    let mut constructors = Vec::new();
    let mut params = Vec::new();
    let mut function_parameters = Vec::new();
    let mut parameter_types = Vec::new();
    let mut constructor_fields = Vec::new();
    let mut ty = normalized_type;
    let result = loop {
        meter.charge(1)?;
        match ty.node() {
            ExprNode::ForallE {
                binder_type, body, ..
            } => {
                let erased = erasures
                    .get(params.len())
                    .copied()
                    .ok_or_else(|| invariant("source erasure telescope"))?;
                let carrier = if erased {
                    IrType::Erased
                } else {
                    source_carrier(
                        binder_type,
                        environment,
                        ingress,
                        &mut constructor_fields,
                        meter,
                    )?
                };
                let borrow = if let Some(owned) =
                    recursive_parameters.and_then(|parameters| parameters.owned.as_ref())
                {
                    let owned = *owned
                        .get(params.len())
                        .ok_or_else(|| invariant("recursive source ownership arity"))?;
                    !owned && matches!(carrier, IrType::Object | IrType::TObject)
                } else {
                    false
                };
                let mut parameter = binder_type;
                while let ExprNode::MData { expr, .. } = parameter.node() {
                    meter.charge(1)?;
                    parameter = expr;
                }
                function_parameters
                    .try_reserve(1)
                    .map_err(|_| CompileError::Allocation)?;
                function_parameters.push(matches!(parameter.node(), ExprNode::ForallE { .. }));
                parameter_types
                    .try_reserve(1)
                    .map_err(|_| CompileError::Allocation)?;
                parameter_types.push(binder_type);
                params
                    .try_reserve(1)
                    .map_err(|_| CompileError::Allocation)?;
                params.push(IrParam {
                    x: params.len() as u64 + 1,
                    borrow,
                    ty: carrier,
                });
                ty = body;
            }
            ExprNode::MData { expr, .. } => ty = expr,
            _ => {
                break source_carrier(ty, environment, ingress, &mut constructor_fields, meter)?;
            }
        }
    };
    if params.len() != erasures.len() {
        return Err(invariant("source erasure arity"));
    }
    // ReduceArity keeps a function even when it drops the entire telescope.
    // Use a syntactic proof for unary lambdas so a used argument doesn't
    // impose the multi-parameter analysis on arbitrary unary matches.
    // The adapter needs a concrete argument to call the original entry. It
    // cannot synthesize a callback for a higher-order domain.
    let unused_unary = matches!(function_parameters.as_slice(), [false])
        && unused_unary_argument(&definition.value, meter)?;
    let mut inferred_borrowing =
        recursive_parameters.is_some_and(|parameters| parameters.owned.is_some());
    let mut projection = None;
    let reduced = if params.len() > 1 || unused_unary {
        let mut used = if unused_unary {
            vec![false]
        } else if let Some(parameters) = recursive_parameters {
            let used = &parameters.used;
            if used.len() != params.len() {
                return Err(invariant("recursive source use arity"));
            }
            meter.charge(used.len())?;
            let mut copy = Vec::new();
            copy.try_reserve_exact(used.len())
                .map_err(|_| CompileError::Allocation)?;
            copy.extend_from_slice(used);
            copy
        } else {
            match source_parameter_uses(
                &definition.value,
                &mut params,
                environment,
                ingress,
                meter,
                &mut constructors,
            ) {
                Err(
                    error @ CompileError::Unsupported {
                        what: "specializable source call",
                    },
                ) if constructors.is_empty()
                    && constructor_fields.is_empty()
                    && !erasures.contains(&true)
                    && !function_parameters.contains(&true) =>
                {
                    let Some(index) = computed::projected_parameter(
                        &definition.value,
                        params.len(),
                        runtime,
                        execution,
                        meter,
                    )?
                    else {
                        return Err(error);
                    };
                    let mut used = vec![false; params.len()];
                    used[index] = true;
                    projection = Some(index);
                    for param in &mut params {
                        param.borrow = matches!(param.ty, IrType::TObject | IrType::Object);
                    }
                    inferred_borrowing = true;
                    used
                }
                result => {
                    let (used, inferred) = result?;
                    inferred_borrowing = inferred;
                    used
                }
            }
        };
        for (used, erased) in used.iter_mut().zip(erasures) {
            *used &= !erased;
        }
        let count = used.iter().filter(|used| **used).count();
        // Lean v4.36.0 ReduceArity: when all parameters are unused (`count == 0`),
        // emit `_redArg (x_1 : void)` instead of promoting the function to a constant.
        if projection.is_none() && count < params.len() {
            let mut args = Vec::new();
            args.try_reserve_exact(params.len())
                .map_err(|_| CompileError::Allocation)?;
            let mut next = 1;
            for (index, param) in params.iter().enumerate() {
                if used[index] {
                    args.push(ReducedArgument::Parameter(next));
                    next += 1;
                } else if param.ty == IrType::Erased {
                    args.push(ReducedArgument::Erased);
                } else if function_parameters[index] {
                    return Err(unsupported("unused higher-order source parameter"));
                } else if matches!(param.ty, IrType::Float | IrType::Float32) {
                    args.push(ReducedArgument::Literal(
                        IrLit::Num(IrNat::Small(0)),
                        param.ty.clone(),
                    ));
                } else if let Some(default) =
                    source_data_default(parameter_types[index], environment, meter)?
                {
                    args.push(default);
                } else if param.ty == IrType::TObject {
                    args.push(ReducedArgument::Literal(
                        IrLit::Num(IrNat::Small(0)),
                        IrType::TObject,
                    ));
                } else if matches!(param.ty, IrType::UInt8 | IrType::Tagged) {
                    args.push(ReducedArgument::Literal(
                        IrLit::Num(IrNat::Small(0)),
                        param.ty.clone(),
                    ));
                } else {
                    args.push(ReducedArgument::Literal(
                        IrLit::Str(String::new()),
                        IrType::Object,
                    ));
                }
            }
            Some(args)
        } else {
            None
        }
    } else {
        None
    };
    // Keep all of the usual erasure, layout and ReduceArity checks above.
    // Returning a bare parameter never inspects its constructor fields, even
    // when the validated carrier admits both scalar and heap constructors.
    // Object projections borrow and retain. A telescope of small enums
    // instead passes unboxed bytes and needs no reference-count operations.
    if projection.is_none()
        && recursive_parameters.is_none()
        && !params.is_empty()
        && params.len() <= fln_rt::abi::CLOSURE_MAX_ARGS
        && !function_parameters.contains(&true)
        && (params
            .iter()
            .all(|p| matches!(p.ty, IrType::Object | IrType::TObject))
            || params.iter().all(|p| p.ty == IrType::UInt8))
        && let Some(index) = returned_argument(&definition.value, params.len(), meter)?
        && params[index].ty == result
    {
        projection = Some(index);
        inferred_borrowing = true;
        for param in &mut params {
            param.borrow = param.ty != IrType::UInt8;
        }
    }
    let result_layout = if !constructor_fields.is_empty()
        && projection.is_none()
        && reduced.is_none()
        && recursive_parameters.is_none()
        && constructors.is_empty()
        && !function_parameters.contains(&true)
        && params.len() <= fln_rt::abi::CLOSURE_MAX_ARGS
        && params
            .iter()
            .all(|p| matches!(p.ty, IrType::Object | IrType::TObject))
        && matches!(result, IrType::Object | IrType::TObject)
        && let ExprNode::Const { name, levels } = ty.node()
        && levels.is_empty()
        && name != &Name::from_components(["Nat"])
        && name != &Name::from_components(["String"])
    {
        source_data_layout(name, environment, meter)?
            .filter(|data| data.unboxed_field().is_none() && data.carrier() == &result)
    } else {
        None
    };
    Ok(SourceExport {
        constructors,
        projection,
        result_layout,
        word_family: None,
        signature: SourceSignature {
            name: definition.base.name.clone(),
            params,
            result,
            reduced,
            inferred_borrowing,
            constructor_fields,
        },
    })
}

/// ExplicitBoxing.requiresBoxedVersion at the pin: scalar values, borrowed
/// parameters and void slots need an owned object bridge, as do over-wide
/// closures. Extern exports always box non-nullary entries instead. Float and
/// Float32 require owned object boxes; UInt8 uses Tagged, which is already boxed.
fn requires_source_boxed(params: &[IrParam], result: &IrType, inferred: bool) -> bool {
    (!params.is_empty()
        && (!inferred
            || source_scalar_box(result).is_some()
            || params.iter().any(|param| {
                param.borrow || source_scalar_box(&param.ty).is_some() || param.ty == IrType::Void
            })))
        || params.len() > fln_rt::abi::CLOSURE_MAX_ARGS
}

fn export_source(
    signature: SourceSignature,
    value_entry: &Name,
    meter: &mut Budget,
) -> Result<Vec<IrDecl>> {
    meter.charge(signature.params.len().saturating_mul(2).saturating_add(8))?;
    let closure = signature.params.len() as u64 + 1;
    let mut next = closure.checked_add(1).ok_or(CompileError::Limit)?;
    let mut stmts = vec![
        IrStmt::VDecl {
            x: closure,
            ty: IrType::TObject,
            expr: IrExpr::Fap {
                function: value_entry.clone(),
                args: vec![],
            },
        },
        // The value producer is nullary: its constant-cache result is borrowed.
        IrStmt::Inc {
            x: closure,
            n: 1,
            checked: true,
            persistent: false,
        },
    ];
    let returned = if signature.params.is_empty() {
        closure
    } else {
        // Closure application takes boxed operands, while the source-facing
        // scalar entry takes UInt8, Float or Float32. Keep that boundary explicit
        // in both directions; the internal FIR program remains entirely boxed.
        let mut args = Vec::new();
        for p in &signature.params {
            if p.borrow {
                // The source ABI lends this object, while closure application
                // consumes every operand. Donate one retained owner without
                // releasing the caller's borrowed reference.
                meter.charge(1)?;
                stmts.try_reserve(1).map_err(|_| CompileError::Allocation)?;
                stmts.push(IrStmt::Inc {
                    x: p.x,
                    n: 1,
                    checked: true,
                    persistent: false,
                });
            }
            args.push(if p.ty == IrType::Erased {
                IrArg::Erased
            } else if let Some(boxed) = source_scalar_box(&p.ty) {
                let x = next;
                next = next.checked_add(1).ok_or(CompileError::Limit)?;
                stmts.push(IrStmt::VDecl {
                    x,
                    ty: boxed,
                    expr: IrExpr::Box {
                        ty: p.ty.clone(),
                        x: p.x,
                    },
                });
                IrArg::Var(x)
            } else {
                IrArg::Var(p.x)
            });
        }
        let result = next;
        next = next.checked_add(1).ok_or(CompileError::Limit)?;
        stmts.push(IrStmt::VDecl {
            x: result,
            ty: if matches!(signature.result, IrType::UInt8 | IrType::UInt64) {
                IrType::TObject
            } else {
                source_scalar_box(&signature.result).unwrap_or_else(|| signature.result.clone())
            },
            expr: IrExpr::Ap { x: closure, args },
        });
        result
    };
    let returned = if let Some(boxed) = source_scalar_box(&signature.result) {
        meter.charge(1)?;
        stmts.push(IrStmt::VDecl {
            x: next,
            ty: signature.result.clone(),
            // A computed word getter returns a logical record internally.
            // Its physical scalar must be read through the checked adapter.
            expr: match signature.result {
                IrType::UInt64 => IrExpr::Fap {
                    function: computed::pack_name(&Name::str(value_entry.clone(), "_fln_data")),
                    args: vec![IrArg::Var(returned)],
                },
                _ => IrExpr::Unbox { x: returned },
            },
        });
        if boxed == IrType::Object {
            meter.charge(1)?;
            // Application returns one owned box. A nullary value producer's
            // borrowed cache result acquired that owner above. Neither owner
            // survives after its scalar payload has been returned to the ABI.
            stmts.push(IrStmt::Dec {
                x: returned,
                n: 1,
                checked: true,
                persistent: false,
            });
        }
        next
    } else {
        returned
    };
    let public = IrDecl::Function {
        name: signature.name.clone(),
        params: signature.params.clone(),
        result: signature.result.clone(),
        body: IrBody {
            stmts,
            terminal: Box::new(IrTerminal::Ret(IrArg::Var(returned))),
        },
        sorry_dep: None,
    };
    let mut declarations = Vec::new();
    declarations
        .try_reserve_exact(4)
        .map_err(|_| CompileError::Allocation)?;
    if requires_source_boxed(
        &signature.params,
        &signature.result,
        signature.inferred_borrowing,
    ) {
        declarations.push(boxed_wrapper(&public, meter)?);
    }
    declarations.push(public);
    if let Some(reduced) = signature.reduced {
        meter.charge(reduced.len().saturating_mul(3).saturating_add(4))?;
        let mut params = Vec::new();
        params
            .try_reserve_exact(reduced.len())
            .map_err(|_| CompileError::Allocation)?;
        for (original, arg) in signature.params.iter().zip(&reduced) {
            if let ReducedArgument::Parameter(x) = arg {
                params.push(IrParam {
                    x: *x,
                    ..original.clone()
                });
            }
        }
        if params.is_empty() {
            // Lean v4.36.0 ReduceArity: an entirely unused telescope receives a
            // dummy void parameter so `_redArg` stays a function rather than a constant.
            params.push(IrParam {
                x: 1,
                borrow: false,
                ty: IrType::Void,
            });
        }
        let mut next = params.len() as u64 + 1;
        let mut stmts = Vec::new();
        let mut args = Vec::new();
        stmts
            .try_reserve_exact(reduced.len() + 1)
            .map_err(|_| CompileError::Allocation)?;
        args.try_reserve_exact(reduced.len())
            .map_err(|_| CompileError::Allocation)?;
        for arg in reduced {
            args.push(match arg {
                ReducedArgument::Parameter(x) => IrArg::Var(x),
                ReducedArgument::Erased => IrArg::Erased,
                ReducedArgument::Literal(literal, ty) => {
                    let x = next;
                    next = next.checked_add(1).ok_or(CompileError::Limit)?;
                    stmts.push(IrStmt::VDecl {
                        x,
                        ty,
                        expr: IrExpr::Lit(literal),
                    });
                    IrArg::Var(x)
                }
                ReducedArgument::Constructor(info, fields) => {
                    meter.charge(fields.len().saturating_mul(3).saturating_add(1))?;
                    stmts
                        .try_reserve(fields.len().saturating_mul(2).saturating_add(1))
                        .map_err(|_| CompileError::Allocation)?;
                    let mut fields_args = Vec::new();
                    fields_args
                        .try_reserve_exact(fields.len())
                        .map_err(|_| CompileError::Allocation)?;
                    let mut scalar_args = Vec::new();
                    scalar_args
                        .try_reserve_exact(fields.len())
                        .map_err(|_| CompileError::Allocation)?;
                    for (literal, ty) in fields {
                        let x = next;
                        next = next.checked_add(1).ok_or(CompileError::Limit)?;
                        if ty == IrType::UInt8 {
                            scalar_args.push(x);
                        } else {
                            fields_args.push(IrArg::Var(x));
                        }
                        stmts.push(IrStmt::VDecl {
                            x,
                            ty,
                            expr: IrExpr::Lit(literal),
                        });
                    }
                    let x = next;
                    next = next.checked_add(1).ok_or(CompileError::Limit)?;
                    let object_count = info.size;
                    stmts.push(IrStmt::VDecl {
                        x,
                        ty: IrType::Object,
                        expr: IrExpr::Ctor {
                            info,
                            args: fields_args,
                        },
                    });
                    for (offset, y) in scalar_args.into_iter().enumerate() {
                        stmts.push(IrStmt::SSet {
                            x,
                            i: object_count,
                            offset: offset as u64,
                            y,
                            ty: IrType::UInt8,
                        });
                    }
                    IrArg::Var(x)
                }
            });
        }
        stmts.push(IrStmt::VDecl {
            x: next,
            ty: signature.result.clone(),
            expr: IrExpr::Fap {
                function: signature.name.clone(),
                args,
            },
        });
        let adapter = IrDecl::Function {
            name: Name::str(signature.name, "_redArg"),
            params,
            result: signature.result,
            body: IrBody {
                stmts,
                terminal: Box::new(IrTerminal::Ret(IrArg::Var(next))),
            },
            sorry_dep: None,
        };
        let IrDecl::Function { params, result, .. } = &adapter else {
            return Err(invariant("reduced source function"));
        };
        if requires_source_boxed(params, result, signature.inferred_borrowing) {
            declarations.push(boxed_wrapper(&adapter, meter)?);
        }
        declarations.push(adapter);
    }
    Ok(declarations)
}

/// A compiled, council-admitted definition. The base engine is unchanged;
/// callers receive its checked successor only when the whole compilation works.
#[derive(Debug)]
pub struct DefinitionCompilation {
    pub admission: crate::SourceDeclarationAdmission,
    pub runtime_type: fln_core::expr::Expr,
    pub entry: Name,
    pub module: IrModule,
}

#[derive(Debug)]
pub enum DefinitionCompileError {
    Engine(crate::EngineExecutionError),
    Ir(CompileError),
}
impl std::fmt::Display for DefinitionCompileError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Engine(error) => error.fmt(f),
            Self::Ir(error) => error.fmt(f),
        }
    }
}

impl std::error::Error for DefinitionCompileError {}

/// Admit and compile without executing the definition. This shares the exact
/// admission, erasure, catalog and FIR preparation path used by Golem execution.
/// The explicit entry names a nullary boxed value producer, including when that
/// value is itself a function. It does not replace a source declaration's ABI.
pub fn compile_definition(
    engine: &crate::Engine,
    declaration: crate::Declaration,
    entry: &Name,
    options: &fln_core::options::KVMap,
    engine_limits: crate::EngineExecutionLimits,
    limits: CompileLimits,
) -> std::result::Result<fln_core::outcome::Outcome<DefinitionCompilation>, DefinitionCompileError>
{
    compile_definition_impl(
        engine,
        declaration,
        Some(entry),
        options,
        engine_limits,
        limits,
    )
}

/// Export a checked definition under its source name and source argument count.
/// Runtime types are closed arrows over Nat/String/Bool/Float/Float32 and checked
/// closed data (including higher-order arguments), using the pin's object/scalar
/// parameters. Both floating widths own heap boxes at every boxed boundary.
/// Transparent type aliases may expose those same carriers and telescopes;
/// opaque types and unsupported normalized representations remain refused.
/// Data has 1..=244 constructors with Nat/String/Bool or direct self fields and
/// no parameters or indices. Nonrecursive single-field wrappers erase to their
/// primitive field when all runtime constructors share that singleton shape.
/// Nested and mutual recursion and conflicting public shapes at one ordinal
/// remain unsupported. Source type/proof slots are
/// classified in their original telescope and retained as erased parameters.
/// A runtime carrier depending on a source type parameter remains unsupported.
/// Source arrows require an explicit lambda telescope. Multiple arguments allow
/// opaque calls through source parameters and checked Nat.add/String.append
/// and floating-point arithmetic, including ordinary notation and
/// dependency-preserving let bindings. Floating operations keep repeated and
/// computed operands because the pin has no folders for them. Other
/// specializable calls, ambiguous Boolean reductions and
/// unused higher-order arguments refuse instead of guessing a `_redArg` ABI.
/// The source signature is projected from the same declaration submitted
/// unchanged to both checkers; success requires their admission and complete
/// IR validation. This does not establish faithful bytes or general source ABI.
pub fn compile_source_definition(
    engine: &crate::Engine,
    declaration: crate::Declaration,
    options: &fln_core::options::KVMap,
    engine_limits: crate::EngineExecutionLimits,
    limits: CompileLimits,
) -> std::result::Result<fln_core::outcome::Outcome<DefinitionCompilation>, DefinitionCompileError>
{
    compile_definition_impl(engine, declaration, None, options, engine_limits, limits)
}

fn checked_recursive_companion(
    aliases: &SourceAliases<'_>,
    logical: &Name,
    engine_limits: crate::EngineExecutionLimits,
    meter: &mut Budget,
) -> std::result::Result<
    Option<(fln_env::constants::DefinitionVal, crate::Environment)>,
    DefinitionCompileError,
> {
    meter.charge(1).map_err(DefinitionCompileError::Ir)?;
    let mut ingress = engine_limits.ingress;
    ingress.max_nodes = ingress
        .max_nodes
        .min(usize::try_from(meter.0).unwrap_or(usize::MAX));
    let runtime = aliases
        .runtime_environment(aliases.engine, ingress)
        .map_err(|error| {
            DefinitionCompileError::Engine(crate::EngineExecutionError::Ingress(error))
        })?;
    let (companion, work) = crate::runtime::Preparation::source_recursive_companion(
        &runtime,
        logical,
        ingress,
        Some(engine_limits.kernel),
    )
    .map_err(|error| DefinitionCompileError::Engine(crate::EngineExecutionError::Ingress(error)))?;
    meter.charge(work).map_err(DefinitionCompileError::Ir)?;
    if companion
        .as_ref()
        .is_some_and(|definition| definition.all.len() != 1)
    {
        return Err(DefinitionCompileError::Ir(unsupported(
            "mutual recursive source exports",
        )));
    }
    // ReduceArity's operation checks need the same complete, checked bodies
    // that selected this companion. Public imported headers can deliberately
    // hide those models. Reuse the already bounded overlay; never publish it
    // into the logical source environment or weaken native model validation.
    Ok(companion.map(|definition| (definition, runtime.environment)))
}

/// A module may omit only the exact checked companion of a logical declaration
/// it also owns and exports. The caller checks ownership; the runtime checks the
/// admitted relationship, full group, type, universes and initializer posture.
pub(crate) fn is_checked_recursive_companion(
    engine: &crate::Engine,
    companion: &Name,
    engine_limits: crate::EngineExecutionLimits,
    limits: CompileLimits,
) -> std::result::Result<bool, DefinitionCompileError> {
    if !matches!(
        companion.leaf_view(),
        fln_core::name::LeafView::Str("_unsafe_rec")
    ) {
        return Ok(false);
    }
    let mut meter = Budget(limits.max_work);
    let aliases = SourceAliases::new(engine);
    Ok(
        checked_recursive_companion(&aliases, &companion.parent(), engine_limits, &mut meter)?
            .is_some_and(|(definition, _)| &definition.base.name == companion),
    )
}

/// Compile a safe reference to the logical interface, so normal preparation
/// selects its checked executable companion. Never re-admit a Partial body as
/// Safe or export a partial opaque's arbitrary inhabitant. Source slots retain
/// their telescope order; the companion analysis supplies any reduced entry.
/// The ordinary source exporter owns boxing and the result ABI.
fn recursive_source_wrapper(
    definition: &mut fln_env::constants::DefinitionVal,
    normalized_type: &fln_core::expr::Expr,
    environment: &crate::Environment,
    ingress: fln_comp::ingress::IngressLimits,
    meter: &mut Budget,
) -> Result<usize> {
    use fln_core::expr::{Expr, ExprNode};
    const SIGNATURE: &str =
        "recursive source exports require closed primitive or fieldless-enum signatures";
    let scalar = |expression: &Expr, meter: &mut Budget| -> Result<()> {
        let expression = source_without_metadata(expression, meter)?;
        if !matches!(expression.node(), ExprNode::Const { levels, .. } if levels.is_empty()) {
            return Err(unsupported(SIGNATURE));
        }
        // Use the shared checked layout, but retain the recursive exporter's
        // narrower fieldless boundary. Ordinary exports also support payloads;
        // the recursive dependency analysis does not yet support those fields.
        let mut constructor_fields = Vec::new();
        source_carrier(
            expression,
            environment,
            ingress,
            &mut constructor_fields,
            meter,
        )?;
        meter.charge(constructor_fields.len())?;
        if constructor_fields
            .iter()
            .any(|layout| !layout.fields().is_empty())
        {
            return Err(unsupported(SIGNATURE));
        }
        Ok(())
    };
    if !definition.base.level_params.is_empty() {
        return Err(unsupported(SIGNATURE));
    }
    let mut telescope = Vec::new();
    let mut ty = normalized_type;
    loop {
        meter.charge(1)?;
        ty = source_without_metadata(ty, meter)?;
        let ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = ty.node()
        else {
            break;
        };
        scalar(binder_type, meter)?;
        telescope
            .try_reserve(1)
            .map_err(|_| CompileError::Allocation)?;
        telescope.push((binder_name.clone(), binder_type.clone(), *binder_info));
        ty = body;
    }
    if telescope.is_empty() {
        return Err(unsupported(SIGNATURE));
    }
    scalar(ty, meter)?;
    let arity = telescope.len();
    definition.value = eta_expand(&definition.base.name, telescope, meter)?;
    Ok(arity)
}

fn eta_expand(
    name: &Name,
    telescope: Vec<(Name, fln_core::expr::Expr, fln_core::expr::BinderInfo)>,
    meter: &mut Budget,
) -> Result<fln_core::expr::Expr> {
    use fln_core::expr::Expr;
    let arity = telescope.len();
    meter.charge(arity.saturating_mul(3).saturating_add(1))?;
    let mut value = Expr::const_(name.clone(), Vec::new());
    for index in (0..arity).rev() {
        let index = u32::try_from(index).map_err(|_| CompileError::Limit)?;
        value = Expr::app(value, Expr::bvar(index).map_err(|_| CompileError::Limit)?);
    }
    for (name, type_, info) in telescope.into_iter().rev() {
        value = Expr::lam(name, type_, value, info);
    }
    Ok(value)
}

/// The type slot of a polymorphic observer is erased, but a value of that
/// type crosses the extern boundary boxed. Match the original telescope,
/// including the de Bruijn index, before assigning that carrier. In
/// particular, a dependent application is not a bare type parameter.
pub(crate) fn is_polymorphic_nat_observer(ty: &fln_core::expr::Expr) -> bool {
    use fln_core::expr::ExprNode;
    let ExprNode::ForallE {
        binder_type, body, ..
    } = ty.node()
    else {
        return false;
    };
    if !matches!(binder_type.node(), ExprNode::Sort { level } if !level.is_always_zero()) {
        return false;
    }
    let ExprNode::ForallE {
        binder_type, body, ..
    } = body.node()
    else {
        return false;
    };
    let parameter = match binder_type.node() {
        ExprNode::MData { expr, .. } => expr,
        _ => binder_type,
    };
    matches!(parameter.node(), ExprNode::BVar { idx: 0 })
        && matches!(body.node(), ExprNode::Const { name, levels }
            if levels.is_empty() && name == &Name::from_components(["Nat"]))
}

/// Export an admitted extern's header without inspecting or compiling its
/// logical body. The pin schedules externs before executable replacements and
/// emits their original telescope, including erased slots and explicit borrow
/// annotations. Arbitrary foreign symbols remain interface data; this does not
/// grant the native evaluator permission to call them.
pub(crate) fn compile_checked_source_extern(
    engine: &crate::Engine,
    name: &Name,
    options: &fln_core::options::KVMap,
    engine_limits: crate::EngineExecutionLimits,
    limits: CompileLimits,
) -> std::result::Result<(IrModule, usize), DefinitionCompileError> {
    use fln_core::expr::ExprNode;
    use fln_elab::externs::{
        ExternEntry, ExternError, ExternReadError, ExternTable, tagged_return,
    };

    let environment = engine.environment();
    let mut meter = Budget(limits.max_work);
    meter.charge(1).map_err(DefinitionCompileError::Ir)?;
    let constant = environment
        .find(name)
        .ok_or_else(|| DefinitionCompileError::Ir(unsupported("unadmitted source extern")))?;
    let externs =
        ExternTable::read_metered(environment, |work| meter.charge(work)).map_err(|error| {
            DefinitionCompileError::Ir(match error {
                ExternReadError::Budget(error) => error,
                ExternReadError::Registry(ExternError::Limit) => CompileError::Limit,
                _ => unsupported("invalid source extern metadata"),
            })
        })?;
    let external_entries = externs.get(name).ok_or_else(|| {
        DefinitionCompileError::Ir(unsupported("source export without an extern binding"))
    })?;
    for journal in [
        fln_elab::noncomputable::journal_name(),
        tagged_return::journal_name(),
    ] {
        if let Some(state) = environment.extension(&journal) {
            meter
                .charge(state.len())
                .map_err(DefinitionCompileError::Ir)?;
            for entry in state.entries() {
                meter
                    .charge(entry.payload.len().saturating_add(1))
                    .map_err(DefinitionCompileError::Ir)?;
            }
        }
    }
    let noncomputable = fln_elab::noncomputable::read(environment).map_err(|error| {
        DefinitionCompileError::Ir(match error {
            fln_elab::noncomputable::NoncomputableError::Limit => CompileError::Limit,
            _ => unsupported("invalid source noncomputable metadata"),
        })
    })?;
    if noncomputable.contains(name) {
        return Err(DefinitionCompileError::Ir(unsupported(
            "noncomputable source extern",
        )));
    }
    let compilation_tags = tagged_return::read_compilations(environment).map_err(|error| {
        DefinitionCompileError::Ir(match error {
            tagged_return::Error::Limit => CompileError::Limit,
            _ => unsupported("invalid source tagged-return metadata"),
        })
    })?;
    // Persistent tags may be added after the pin has compiled a declaration.
    // Use the source driver's chronological snapshot, never the final tag set.
    let tagged = *compilation_tags.get(name).ok_or_else(|| {
        DefinitionCompileError::Ir(unsupported(
            "source extern without compilation-time metadata",
        ))
    })?;
    let original_type = &constant.constant_val().type_;
    let observer = is_polymorphic_nat_observer(original_type);
    let normalized_type = normalized_source_type(
        original_type,
        environment,
        engine_limits.ingress,
        &mut meter,
    )
    .map_err(DefinitionCompileError::Ir)?;
    let mut ingress = engine_limits.ingress;
    ingress.max_nodes = ingress
        .max_nodes
        .min(usize::try_from(meter.0).unwrap_or(usize::MAX));
    let (borrowing, work) = crate::runtime::Preparation::new(environment, ingress)
        .with_kernel_budget(engine_limits.kernel)
        .source_parameter_borrowing(original_type)
        .map_err(|error| {
            DefinitionCompileError::Engine(crate::EngineExecutionError::Ingress(error))
        })?;
    meter.charge(work).map_err(DefinitionCompileError::Ir)?;
    ingress.max_nodes = ingress
        .max_nodes
        .min(usize::try_from(meter.0).unwrap_or(usize::MAX));
    let (erasures, work) = crate::runtime::Preparation::new(environment, ingress)
        .with_kernel_budget(engine_limits.kernel)
        .source_parameter_erasures(&normalized_type)
        .map_err(|error| {
            DefinitionCompileError::Engine(crate::EngineExecutionError::Ingress(error))
        })?;
    meter.charge(work).map_err(DefinitionCompileError::Ir)?;
    ingress.max_nodes = ingress
        .max_nodes
        .min(usize::try_from(meter.0).unwrap_or(usize::MAX));
    let signature_runtime = engine.runtime_environment(ingress).map_err(|error| {
        DefinitionCompileError::Engine(crate::EngineExecutionError::Ingress(error))
    })?;
    let ignore_borrow = options.get_bool(
        &Name::from_components(["compiler", "ignoreBorrowAnnotation"]),
        false,
    );
    let compiled = (|| -> Result<IrModule> {
        let mut params = Vec::new();
        let mut constructor_fields = Vec::new();
        let mut cursor = &normalized_type;
        let mut result = loop {
            meter.charge(1)?;
            match cursor.node() {
                ExprNode::ForallE {
                    binder_type, body, ..
                } => {
                    let index = params.len();
                    let erased = *erasures
                        .get(index)
                        .ok_or_else(|| invariant("extern erasure telescope"))?;
                    let borrow = *borrowing
                        .get(index)
                        .ok_or_else(|| invariant("extern borrowing telescope"))?
                        && !ignore_borrow;
                    let ty = if erased {
                        IrType::Erased
                    } else if observer && index == 1 && erasures.first() == Some(&true) {
                        IrType::TObject
                    } else {
                        source_carrier(
                            binder_type,
                            &signature_runtime.environment,
                            ingress,
                            &mut constructor_fields,
                            &mut meter,
                        )?
                    };
                    params
                        .try_reserve(1)
                        .map_err(|_| CompileError::Allocation)?;
                    params.push(IrParam {
                        x: index as u64 + 1,
                        borrow,
                        ty,
                    });
                    cursor = body;
                }
                ExprNode::MData { expr, .. } => cursor = expr,
                _ => {
                    break source_carrier(
                        cursor,
                        &signature_runtime.environment,
                        ingress,
                        &mut constructor_fields,
                        &mut meter,
                    )?;
                }
            }
        };
        if params.len() != erasures.len() || params.len() != borrowing.len() {
            return Err(invariant("extern source telescope arity"));
        }
        if tagged {
            if source_scalar_box(&result).is_some() {
                return Err(unsupported("tagged-return extern with a scalar result"));
            }
            result = IrType::Tagged;
        }
        meter.charge(external_entries.len())?;
        let mut entries = Vec::new();
        entries
            .try_reserve_exact(external_entries.len())
            .map_err(|_| CompileError::Allocation)?;
        for entry in external_entries {
            entries.push(match entry {
                ExternEntry::Adhoc { backend } => IrExternEntry::Adhoc {
                    backend: backend.clone(),
                },
                ExternEntry::Inline { backend, pattern } => IrExternEntry::Inline {
                    backend: backend.clone(),
                    pattern: pattern.clone(),
                },
                ExternEntry::Standard { backend, symbol } => IrExternEntry::Standard {
                    backend: backend.clone(),
                    function: symbol.clone(),
                },
                ExternEntry::Opaque => IrExternEntry::Opaque,
            });
        }
        let declaration = IrDecl::Extern {
            name: name.clone(),
            params,
            result,
            entries,
        };
        let mut declarations = Vec::new();
        declarations
            .try_reserve_exact(2)
            .map_err(|_| CompileError::Allocation)?;
        // Unlike ordinary definitions, every non-nullary extern gets an owned
        // boxed adapter, even when the entire unboxed telescope is object-valued.
        // Its body is never analyzed for reduced arity or inferred borrowing.
        if !borrowing.is_empty() {
            declarations.push(boxed_wrapper(&declaration, &mut meter)?);
        }
        declarations.push(declaration);
        declarations.sort_by(|a, b| a.name().quick_cmp(b.name()));
        let module = IrModule {
            decls: declarations,
            ..IrModule::default()
        };
        validate_module(&module, &meter)?;
        Ok(module)
    })()
    .map_err(DefinitionCompileError::Ir)?;
    let work = usize::try_from(limits.max_work - meter.0)
        .map_err(|_| DefinitionCompileError::Ir(CompileError::Limit))?;
    Ok((compiled, work))
}

/// Private aliases in one module all start from this immutable predecessor.
/// Share its checked runtime view and journal validity. A newly visible name
/// can change the set of statuses, so a table computed here must never supply
/// a successor's lookups.
pub(crate) struct SourceAliases<'a> {
    engine: &'a crate::Engine,
    reducibility_valid: std::cell::OnceCell<bool>,
    runtime: std::cell::OnceCell<(crate::runtime_imports::RuntimeEnvironment, usize, usize)>,
}

impl<'a> SourceAliases<'a> {
    pub(crate) fn new(engine: &'a crate::Engine) -> Self {
        Self {
            engine,
            reducibility_valid: std::cell::OnceCell::new(),
            runtime: std::cell::OnceCell::new(),
        }
    }

    /// Only the exact predecessor has the same private imports, journals,
    /// executable opaques and initializers. The overlay charges nodes and
    /// bytes monotonically. Its final counts prove a new allowance suffices,
    /// but only the original traversal can report the first overrun.
    pub(super) fn runtime_environment(
        &self,
        engine: &crate::Engine,
        limits: fln_comp::ingress::IngressLimits,
    ) -> std::result::Result<
        crate::runtime_imports::RuntimeEnvironment,
        fln_comp::ingress::IngressError,
    > {
        if !std::ptr::eq(self.engine, engine) || !engine.has_checked_runtime_imports() {
            return engine.runtime_environment(limits);
        }
        if let Some((runtime, nodes, bytes)) = self.runtime.get() {
            if *nodes <= limits.max_nodes && *bytes <= limits.max_literal_bytes {
                return Ok(runtime.clone());
            }
            return engine.runtime_environment(limits);
        }
        let overlay = engine.runtime_environment_with_usage(limits)?;
        Ok(self.runtime.get_or_init(|| overlay).0.clone())
    }

    /// Called only after admitting one fresh definition. Admission preserves
    /// every predecessor declaration, so each valid journal row stays valid
    /// under the same imported validation context. A missing declaration in
    /// the predecessor could be the alias itself. In that case the normal
    /// successor read must still decide the outcome and report any error.
    pub(super) fn validates_reducibility(
        &self,
        predecessor: &crate::Engine,
        successor: &crate::Environment,
    ) -> bool {
        let base = self.engine.environment();
        std::ptr::eq(self.engine, predecessor)
            && base.has_same_extensions(successor)
            && base.has_same_metadata_validation(successor)
            && *self
                .reducibility_valid
                .get_or_init(|| fln_elab::reducibility::ReducibilityTable::validate(base).is_ok())
    }

    fn prepare_alias(
        &self,
        alias: &fln_env::constants::DefinitionVal,
        options: &fln_core::options::KVMap,
        limits: crate::EngineExecutionLimits,
    ) -> std::result::Result<
        fln_core::outcome::Outcome<crate::PreparedDefinition>,
        crate::EngineExecutionError,
    > {
        use fln_core::outcome::Outcome;

        // Replay runs the same K1 and mandatory independent check on the
        // exact input that a rooted source receipt would return. This alias
        // and its successor are private, so no transition roots are needed.
        let successor = match self.engine.admitted().replay_declaration(
            crate::Declaration::Defn(alias.clone()),
            options,
            limits.admission(),
        )? {
            Outcome::Complete(admitted) => self.engine.with_admitted(admitted),
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        // No helpers or status updates. A missing journal target can be
        // this fresh alias, so the successor still decides a cache miss.
        if !self.validates_reducibility(self.engine, successor.environment()) {
            successor.local_function_reducibilities()?;
        }
        self.engine
            .prepare_checked_definition(
                &successor,
                alias,
                crate::CheckedEntry::Alias(self),
                options,
                limits,
            )
            .map(Outcome::Complete)
    }
}

/// Compile an exact safe or unsafe definition, or a safe opaque body, from a
/// module's privately retained checked environment. The temporary admission is
/// confined to a fresh private definition alias: neither that alias nor a
/// successor environment is a module product, and an opaque source declaration
/// stays logically opaque. Unsafe definitions retain their original safety
/// through both checkers and the shared executable preparation.
///
/// The source signature still belongs to the original declaration. In
/// particular, naming an existing definition cannot replace its exported ABI
/// with the nullary value entry used internally by the compiler.
pub(crate) fn compile_checked_source_definition(
    aliases: &SourceAliases<'_>,
    name: &Name,
    layouts: &computed::SourceLayouts,
    required: &mut Vec<IrDecl>,
    options: &fln_core::options::KVMap,
    engine_limits: crate::EngineExecutionLimits,
    limits: CompileLimits,
) -> std::result::Result<fln_core::outcome::Outcome<IrModule>, DefinitionCompileError> {
    use fln_core::outcome::Outcome;
    use fln_env::constants::{ConstantInfo, DefinitionSafety, DefinitionVal, ReducibilityHints};
    use std::borrow::Cow;

    let engine = aliases.engine;
    let mut meter = Budget(limits.max_work);
    meter.charge(1).map_err(DefinitionCompileError::Ir)?;
    let mut definition = match engine.environment().find(name) {
        Some(ConstantInfo::Defn(definition)) => Cow::Borrowed(definition),
        Some(ConstantInfo::Opaque(opaque)) => {
            if opaque.is_unsafe {
                return Err(DefinitionCompileError::Ir(unsupported(
                    "unsafe or partial source export",
                )));
            }
            meter
                .charge(
                    opaque
                        .base
                        .level_params
                        .len()
                        .saturating_add(opaque.all.len()),
                )
                .map_err(DefinitionCompileError::Ir)?;
            // The implementation was checked in the retained private world.
            // Recheck its body under a fresh alias only for compilation; never
            // replace the opaque constant or publish this transparent view.
            Cow::Owned(DefinitionVal {
                base: opaque.base.clone(),
                value: opaque.value.clone(),
                hints: ReducibilityHints::Opaque,
                safety: DefinitionSafety::Safe,
                all: opaque.all.clone(),
            })
        }
        _ => {
            return Err(DefinitionCompileError::Ir(unsupported(
                "non-definition source export",
            )));
        }
    };
    // An unsafe definition is its own already checked executable body. Keep
    // its safety on the private alias so ordinary admission and preparation
    // use the unsafe successor; never turn it into a safe logical definition.
    // Partial bodies still require their validated logical owner's ABI.
    if definition.safety == DefinitionSafety::Partial {
        return Err(DefinitionCompileError::Ir(unsupported(
            "standalone partial source export",
        )));
    }
    // Executable replacement and extern journals may change the body without
    // changing its logical definition. Never export that logical body as if it
    // were the separately selected executable implementation.
    for journal in [
        fln_elab::noncomputable::journal_name(),
        fln_elab::implemented_by::journal_name(),
        fln_elab::externs::journal_name(),
    ] {
        if let Some(state) = engine.environment().extension(&journal) {
            for entry in state.entries() {
                meter
                    .charge(entry.payload.len().saturating_add(1))
                    .map_err(DefinitionCompileError::Ir)?;
            }
        }
    }
    let noncomputable = fln_elab::noncomputable::read(engine.environment()).map_err(|error| {
        DefinitionCompileError::Ir(match error {
            fln_elab::noncomputable::NoncomputableError::Limit => CompileError::Limit,
            _ => unsupported("invalid source noncomputable metadata"),
        })
    })?;
    if noncomputable.contains(name) {
        return Err(DefinitionCompileError::Ir(unsupported(
            "noncomputable source export",
        )));
    }
    let replacements =
        fln_elab::implemented_by::ImplementedByTable::read_metered(engine.environment(), |work| {
            meter.charge(work)
        })
        .map_err(|error| {
            use fln_elab::implemented_by::{ImplementedByError, ImplementedByReadError};
            DefinitionCompileError::Ir(match error {
                ImplementedByReadError::Budget(error) => error,
                ImplementedByReadError::Registry(ImplementedByError::Limit) => CompileError::Limit,
                _ => unsupported("invalid source executable replacement metadata"),
            })
        })?;
    let externs = fln_elab::externs::ExternTable::read_metered(engine.environment(), |work| {
        meter.charge(work)
    })
    .map_err(|error| {
        use fln_elab::externs::{ExternError, ExternReadError};
        DefinitionCompileError::Ir(match error {
            ExternReadError::Budget(error) => error,
            ExternReadError::Registry(ExternError::Limit) => CompileError::Limit,
            _ => unsupported("invalid source extern metadata"),
        })
    })?;
    if replacements.get(name).is_some() || externs.get(name).is_some() {
        return Err(DefinitionCompileError::Ir(unsupported(
            "source export with an executable replacement or extern",
        )));
    }
    let mut normalized_type = normalized_source_type(
        &definition.base.type_,
        engine.environment(),
        engine_limits.ingress,
        &mut meter,
    )
    .map_err(DefinitionCompileError::Ir)?;
    let mut recursive_parameters = None;
    let mut recursive = false;
    if let Some((companion, executable_environment)) =
        checked_recursive_companion(aliases, name, engine_limits, &mut meter)?
    {
        if noncomputable.contains(&companion.base.name) {
            return Err(DefinitionCompileError::Ir(unsupported(
                "noncomputable recursive source companion",
            )));
        }
        if replacements.get(&companion.base.name).is_some()
            || externs.get(&companion.base.name).is_some()
        {
            return Err(DefinitionCompileError::Ir(unsupported(
                "recursive source companion with an executable replacement or extern",
            )));
        }
        let arity = recursive_source_wrapper(
            definition.to_mut(),
            &normalized_type,
            &executable_environment,
            engine_limits.ingress,
            &mut meter,
        )
        .map_err(DefinitionCompileError::Ir)?;
        recursive = true;
        // With several slots, the wrapper's syntactic uses are not the companion's:
        // unchanged self-call arguments are ignored by the pin's ReduceArity.
        if arity > 1 {
            recursive_parameters = Some(
                recursive_signatures::parameters(
                    name,
                    &companion,
                    arity,
                    &executable_environment,
                    engine_limits.ingress,
                    &mut meter,
                )
                .map_err(DefinitionCompileError::Ir)?,
            );
        }
    } else if matches!(normalized_type.node(), fln_core::expr::ExprNode::App { .. }) {
        // The logical owner survived shouldGenerateCode. When the sole field
        // erases only after instantiation, the pin still exports its name and
        // nullary signature. No FIR value or scalar adapter exists in this case.
        if definition.safety == DefinitionSafety::Safe {
            let mut ingress = engine_limits.ingress;
            ingress.max_nodes = ingress
                .max_nodes
                .min(usize::try_from(meter.0).unwrap_or(usize::MAX));
            let (erased, work) = crate::runtime::Preparation::new(engine.environment(), ingress)
                .with_kernel_budget(engine_limits.kernel)
                .erased_constructor_entry(&normalized_type, &definition.value)
                .map_err(|error| {
                    DefinitionCompileError::Engine(crate::EngineExecutionError::Ingress(error))
                })?;
            meter.charge(work).map_err(DefinitionCompileError::Ir)?;
            if erased {
                let module = IrModule {
                    decls: vec![IrDecl::Function {
                        name: name.clone(),
                        params: Vec::new(),
                        result: IrType::Erased,
                        body: IrBody {
                            stmts: Vec::new(),
                            terminal: Box::new(IrTerminal::Ret(IrArg::Erased)),
                        },
                        sorry_dep: None,
                    }],
                    ..IrModule::default()
                };
                validate_module(&module, &meter).map_err(DefinitionCompileError::Ir)?;
                return Ok(Outcome::Complete(module));
            }
        }
        if let Some((family, field)) =
            source_result_projection(&normalized_type, engine.environment(), &mut meter)
                .map_err(DefinitionCompileError::Ir)?
        {
            let entry = definition.to_mut();
            entry.value = fln_core::expr::Expr::proj(family, 0, entry.value.clone());
            entry.base.type_ = field.clone();
            normalized_type = field;
        }
    }
    let mut ingress = engine_limits.ingress;
    ingress.max_nodes = ingress
        .max_nodes
        .min(usize::try_from(meter.0).unwrap_or(usize::MAX));
    let (erasures, work) = crate::runtime::Preparation::new(engine.environment(), ingress)
        .with_kernel_budget(engine_limits.kernel)
        .source_parameter_erasures(&normalized_type)
        .map_err(|error| {
            DefinitionCompileError::Engine(crate::EngineExecutionError::Ingress(error))
        })?;
    meter.charge(work).map_err(DefinitionCompileError::Ir)?;
    // Imported public headers may hide the bodies that establish scalar and
    // operator contracts. Inspect only the existing checked runtime overlay;
    // source type normalization and erasure above stay in the logical world.
    let signature_runtime = aliases
        .runtime_environment(engine, ingress)
        .map_err(|error| {
            DefinitionCompileError::Engine(crate::EngineExecutionError::Ingress(error))
        })?;
    if !recursive
        && definition.safety == DefinitionSafety::Safe
        && matches!(
            erasures.as_slice(),
            [false, false] | [false, false, false, false]
        )
        && let Some(module) = field_forwarding::record_call(
            &definition,
            erasures.len(),
            engine.environment(),
            &signature_runtime,
            engine_limits,
            &mut meter,
        )
        .map_err(DefinitionCompileError::Ir)?
    {
        return Ok(Outcome::Complete(module));
    }
    if !recursive
        && definition.safety == DefinitionSafety::Safe
        && (erasures.contains(&true) || erasures.len() <= 1)
    {
        if erasures == [false]
            && let Some(module) = layouts
                .record_projection(&definition, &normalized_type, &mut meter)
                .map_err(DefinitionCompileError::Ir)?
        {
            return Ok(Outcome::Complete(module));
        }
        ingress.max_nodes = ingress
            .max_nodes
            .min(usize::try_from(meter.0).unwrap_or(usize::MAX));
        let mut preparation =
            crate::runtime::Preparation::new(&signature_runtime.environment, ingress)
                .with_kernel_budget(engine_limits.kernel)
                .with_runtime_initializers(&signature_runtime.runtime_initializers);
        if let Some(module) = field_forwarding::compile(
            &definition,
            &normalized_type,
            &erasures,
            required,
            &signature_runtime.environment,
            &mut preparation,
            &mut meter,
        )
        .map_err(DefinitionCompileError::Ir)?
        {
            return Ok(Outcome::Complete(module));
        }
    }
    let (logical_ctor_idx, ctor_idx_work) =
        crate::runtime::Preparation::checked_logical_ctor_idx_for_impl(name, || {
            crate::runtime::Preparation::new(&signature_runtime.environment, ingress)
                .with_runtime_initializers(&signature_runtime.runtime_initializers)
        })
        .map_err(|error| {
            DefinitionCompileError::Engine(crate::EngineExecutionError::Ingress(error))
        })?;
    meter
        .charge(ctor_idx_work)
        .map_err(DefinitionCompileError::Ir)?;
    if let Some(logical) = &logical_ctor_idx
        && let Some(module) = uniform_sums::index(
            name,
            &logical.base.name.parent(),
            &erasures,
            &signature_runtime.environment,
            &mut meter,
        )
        .map_err(DefinitionCompileError::Ir)?
    {
        return Ok(Outcome::Complete(module));
    }
    let mut signature = source_signature(
        &definition,
        &normalized_type,
        &erasures,
        recursive_parameters.as_ref(),
        &signature_runtime,
        crate::EngineExecutionLimits {
            ingress,
            ..engine_limits
        },
        &mut meter,
    )
    .map_err(DefinitionCompileError::Ir)?;
    let mut alias = definition.into_owned();
    if let Some(logical) = logical_ctor_idx {
        // The checked ctorIdx replacement observes the same physical tags
        // as casesOn. Require the defining module's complete layout witness.
        let family = logical.base.name.parent();
        if layouts.word_families.contains(&family) {
            signature.word_family = Some(family);
        }
        alias.value = logical.value;
        alias.safety = logical.safety;
        alias.hints = logical.hints;
    }
    compile_alias(
        aliases,
        alias,
        signature,
        options,
        engine_limits,
        limits,
        meter,
    )
}

fn compile_alias(
    aliases: &SourceAliases<'_>,
    mut alias: fln_env::constants::DefinitionVal,
    signature: SourceExport,
    options: &fln_core::options::KVMap,
    engine_limits: crate::EngineExecutionLimits,
    limits: CompileLimits,
    mut meter: Budget,
) -> std::result::Result<fln_core::outcome::Outcome<IrModule>, DefinitionCompileError> {
    use fln_core::outcome::Outcome;
    let engine = aliases.engine;
    let alias_root = Name::str(signature.signature.name.clone(), "_fln_compile");
    let mut ordinal = 0_u64;
    loop {
        meter.charge(1).map_err(DefinitionCompileError::Ir)?;
        alias.base.name = Name::num(alias_root.clone(), ordinal);
        if !engine.environment().contains(&alias.base.name) {
            break;
        }
        ordinal = ordinal
            .checked_add(1)
            .ok_or(DefinitionCompileError::Ir(CompileError::Limit))?;
    }
    alias.all = vec![alias.base.name.clone()];
    let prepared = aliases
        .prepare_alias(&alias, options, engine_limits)
        .map_err(DefinitionCompileError::Engine)?;
    let prepared = match prepared {
        Outcome::Complete(prepared) => prepared,
        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
    };
    let module = compile_source_module(&prepared, signature, limits, &mut meter)
        .map_err(DefinitionCompileError::Ir)?;
    validate_module(&module, &meter).map_err(DefinitionCompileError::Ir)?;
    Ok(Outcome::Complete(module))
}

fn compile_definition_impl(
    engine: &crate::Engine,
    declaration: crate::Declaration,
    entry: Option<&Name>,
    options: &fln_core::options::KVMap,
    engine_limits: crate::EngineExecutionLimits,
    limits: CompileLimits,
) -> std::result::Result<fln_core::outcome::Outcome<DefinitionCompilation>, DefinitionCompileError>
{
    let mut meter = Budget(limits.max_work);
    meter.charge(1).map_err(DefinitionCompileError::Ir)?;
    let signature = match (&declaration, entry) {
        (crate::Declaration::Defn(definition), None) => {
            let normalized_type = normalized_source_type(
                &definition.base.type_,
                engine.environment(),
                engine_limits.ingress,
                &mut meter,
            )
            .map_err(DefinitionCompileError::Ir)?;
            let mut ingress = engine_limits.ingress;
            ingress.max_nodes = ingress
                .max_nodes
                .min(usize::try_from(meter.0).unwrap_or(usize::MAX));
            let (erasures, work) = crate::runtime::Preparation::new(engine.environment(), ingress)
                .with_kernel_budget(engine_limits.kernel)
                .source_parameter_erasures(&normalized_type)
                .map_err(|error| {
                    DefinitionCompileError::Engine(crate::EngineExecutionError::Ingress(error))
                })?;
            meter.charge(work).map_err(DefinitionCompileError::Ir)?;
            // Contract checks need the same private implementations that
            // executable preparation uses, without exposing them to admission
            // or to the logical source type normalization above.
            let signature_runtime = engine.runtime_environment(ingress).map_err(|error| {
                DefinitionCompileError::Engine(crate::EngineExecutionError::Ingress(error))
            })?;
            Some(
                source_signature(
                    definition,
                    &normalized_type,
                    &erasures,
                    None,
                    &signature_runtime,
                    crate::EngineExecutionLimits {
                        ingress,
                        ..engine_limits
                    },
                    &mut meter,
                )
                .map_err(DefinitionCompileError::Ir)?,
            )
        }
        _ => None,
    };
    let prepared = engine
        .prepare_definition_entry_with_helpers(
            declaration,
            &[],
            options,
            engine_limits,
            if signature.is_some() {
                crate::source_evaluation::Entry::SourceValue
            } else {
                crate::source_evaluation::Entry::Value
            },
        )
        .map_err(DefinitionCompileError::Engine)?;
    use fln_core::outcome::Outcome;
    match prepared {
        Outcome::Inconclusive(reason) => Ok(Outcome::Inconclusive(reason)),
        Outcome::InternalFault(fault) => Ok(Outcome::InternalFault(fault)),
        Outcome::Complete((admission, prepared)) => {
            let exported = signature.as_ref().map(|s| s.signature.name.clone());
            let entry = entry.cloned().or(exported).ok_or_else(|| {
                DefinitionCompileError::Ir(invariant("admitted source definition"))
            })?;
            let module = if let Some(signature) = signature {
                compile_source_module(&prepared, signature, limits, &mut meter)
            } else {
                compile_module(&prepared.fir, &entry, limits, None, &mut meter)
            }
            .map_err(DefinitionCompileError::Ir)?;
            validate_module(&module, &meter).map_err(DefinitionCompileError::Ir)?;
            Ok(Outcome::Complete(DefinitionCompilation {
                admission,
                runtime_type: prepared.runtime_type,
                entry,
                module,
            }))
        }
    }
}

#[cfg(test)]
mod recursion_tests;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn arithmetic_sharing_requires_matched_borrows_and_live_owners() {
        let inc = |x| IrStmt::Inc {
            x,
            n: 1,
            checked: true,
            persistent: false,
        };
        let dec = |x| IrStmt::Dec {
            x,
            n: 1,
            checked: true,
            persistent: false,
        };
        let add = |x, a, b| IrStmt::VDecl {
            x,
            ty: IrType::TObject,
            expr: IrExpr::Fap {
                function: Name::from_components(["Nat", "add"]),
                args: vec![IrArg::Var(a), IrArg::Var(b)],
            },
        };
        // Two equal calls have separate owners in the input stream.
        let body = IrBody {
            stmts: vec![
                inc(1),
                inc(1),
                add(2, 1, 1),
                dec(1),
                dec(1),
                inc(1),
                inc(1),
                add(3, 1, 1),
                dec(1),
                dec(1),
                inc(2),
                inc(3),
                add(4, 2, 3),
                dec(2),
                dec(3),
                dec(2),
                dec(3),
            ],
            terminal: Box::new(IrTerminal::Ret(IrArg::Var(4))),
        };
        let shared = direct_nat_body(1, &body).unwrap();
        assert_eq!(shared.stmts, [add(2, 1, 1), add(3, 2, 2), dec(2)]);
        assert_eq!(*shared.terminal, IrTerminal::Ret(IrArg::Var(3)));
        for (index, bad) in [
            (0, inc(2)),
            (3, dec(2)),
            (12, add(4, 2, 2)),
            (15, dec(3)),
            (16, dec(4)),
            (16, dec(1)),
        ] {
            let mut changed = body.clone();
            changed.stmts[index] = bad;
            assert!(direct_nat_body(1, &changed).is_none(), "step {index}");
        }
        let mut missing = body.clone();
        missing.stmts.pop();
        assert!(direct_nat_body(1, &missing).is_none());
        let mut expired = body;
        expired.stmts[10..=15].rotate_right(1);
        assert!(direct_nat_body(1, &expired).is_none());
    }

    #[test]
    fn literal_export_stops_at_the_immediate_nat_boundary() {
        let name = Name::from_components(["amount"]);
        let entry = Name::str(name.clone(), "_fln_value");
        let source = SourceSignature {
            name,
            params: vec![],
            result: IrType::TObject,
            reduced: None,
            inferred_borrowing: false,
            constructor_fields: vec![],
        };
        let max = (usize::MAX >> 1) as u64;
        for (n, immediate) in [(0, true), (max, true), (max + 1, false)] {
            let mut decls = [IrDecl::Function {
                name: entry.clone(),
                params: vec![],
                result: IrType::TObject,
                body: IrBody {
                    stmts: vec![IrStmt::VDecl {
                        x: 1,
                        ty: IrType::TObject,
                        expr: IrExpr::Lit(IrLit::Num(IrNat::Small(n))),
                    }],
                    terminal: Box::new(IrTerminal::Ret(IrArg::Var(1))),
                },
                sorry_dep: None,
            }];
            let original = decls.clone();
            assert_eq!(
                export_tagged_literal(&mut decls, &entry, &source),
                immediate
            );
            if immediate {
                assert_eq!(decls[0].name(), &source.name);
            } else {
                assert_eq!(decls, original);
            }
        }
    }

    #[test]
    fn compiler_expands_shared_control_flow_and_refuses_cycles() {
        use fir::{Binding, Block, BlockId, FunctionId, Operation, Terminator, ValueId, ValueType};
        let block = BlockId::new;
        let value = ValueId::new;
        let mut program = fir::Program::new(
            FunctionId::new(0),
            vec![],
            vec![],
            vec![],
            vec![
                fir::Function {
                    id: FunctionId::new(0),
                    parameters: vec![],
                    parameter_ownership: vec![],
                    result: ValueType::String,
                    result_ownership: flbc::CallableResultOwnership::Owned,
                    blocks: vec![Block {
                        id: block(0),
                        bindings: vec![
                            Binding {
                                id: value(0),
                                ty: ValueType::Nat,
                                operation: Operation::Nat(0),
                            },
                            Binding {
                                id: value(1),
                                ty: ValueType::String,
                                operation: Operation::Call {
                                    function: FunctionId::new(1),
                                    args: vec![value(0)],
                                },
                            },
                        ],
                        terminator: Terminator::Return { value: value(1) },
                    }],
                },
                fir::Function {
                    id: FunctionId::new(1),
                    // Keep the shared-tail condition dynamic in this function;
                    // a literal in the entry would be folded before either arm.
                    parameters: vec![ValueType::Nat],
                    parameter_ownership: vec![flbc::ArgumentOwnership::Borrowed],
                    result: ValueType::String,
                    result_ownership: flbc::CallableResultOwnership::Owned,
                    blocks: vec![
                        Block {
                            id: block(0),
                            bindings: vec![Binding {
                                id: value(1),
                                ty: ValueType::String,
                                operation: Operation::String("owned across both arms".into()),
                            }],
                            terminator: Terminator::BranchZero {
                                condition: value(0),
                                zero: block(1),
                                nonzero: block(2),
                            },
                        },
                        Block {
                            id: block(1),
                            bindings: vec![],
                            terminator: Terminator::Jump { target: block(3) },
                        },
                        Block {
                            id: block(2),
                            bindings: vec![],
                            terminator: Terminator::Jump { target: block(3) },
                        },
                        Block {
                            id: block(3),
                            bindings: vec![],
                            terminator: Terminator::Return { value: value(1) },
                        },
                    ],
                },
            ],
        );
        let entry = Name::from_components(["sharedBranch"]);
        let checked = fir::validate(program.clone(), Default::default()).unwrap();
        compile(&checked, &entry, CompileLimits::default()).unwrap();
        assert!(matches!(
            compile(
                &checked,
                &entry,
                CompileLimits {
                    max_work: 8,
                    ..CompileLimits::default()
                }
            ),
            Err(CompileError::Limit)
        ));

        // The same public FIR boundary admits a well-formed nonterminating
        // loop. This backend refuses it instead of recursively expanding it
        // forever or returning a partly compiled artifact.
        program.functions[0].blocks = vec![
            Block {
                id: block(0),
                bindings: vec![],
                terminator: Terminator::Jump { target: block(1) },
            },
            Block {
                id: block(1),
                bindings: vec![],
                terminator: Terminator::Jump { target: block(1) },
            },
        ];
        program.functions.truncate(1);
        let cyclic = fir::validate(program, Default::default()).unwrap();
        assert!(matches!(
            compile(&cyclic, &entry, CompileLimits::default()),
            Err(CompileError::Unsupported {
                what: "cyclic control-flow graph"
            })
        ));
    }

    #[test]
    fn compiler_refuses_forged_native_intrinsic_contracts() {
        use fir::ValueType::{Bool, Nat, String as Text, UInt32, UInt64};
        use flbc::ArgumentOwnership::{Borrowed, Owned, Scalar};
        use flbc::ResultOwnership;
        for (row, arguments, argument_ownership, result, result_ownership) in [
            (
                "extern:Nat.add",
                vec![Nat, Nat],
                vec![Borrowed; 2],
                Nat,
                ResultOwnership::Owned,
            ),
            (
                "extern:System.Platform.getNumBits",
                vec![fir::ValueType::Constructor],
                vec![Borrowed],
                Nat,
                ResultOwnership::Owned,
            ),
            (
                "extern:Nat.decEq",
                vec![Nat, Nat],
                vec![Borrowed; 2],
                Bool,
                ResultOwnership::Scalar,
            ),
            (
                "extern:Nat.decLe",
                vec![Nat, Nat],
                vec![Borrowed; 2],
                Bool,
                ResultOwnership::Scalar,
            ),
            (
                "extern:Nat.decLt",
                vec![Nat, Nat],
                vec![Borrowed; 2],
                Bool,
                ResultOwnership::Scalar,
            ),
            (
                "extern:String.append",
                vec![Text, Text],
                vec![Owned, Borrowed],
                Text,
                ResultOwnership::Owned,
            ),
            (
                "extern:String.Internal.append",
                vec![Text, Text],
                vec![Owned, Borrowed],
                Text,
                ResultOwnership::Owned,
            ),
            (
                "extern:String.length",
                vec![Text],
                vec![Borrowed],
                Nat,
                ResultOwnership::Owned,
            ),
            (
                "extern:String.Internal.length",
                vec![Text],
                vec![Borrowed],
                Nat,
                ResultOwnership::Owned,
            ),
            (
                "extern:String.utf8ByteSize",
                vec![Text],
                vec![Borrowed],
                Nat,
                ResultOwnership::Owned,
            ),
            (
                "extern:String.decEq",
                vec![Text, Text],
                vec![Borrowed; 2],
                Bool,
                ResultOwnership::Scalar,
            ),
            (
                "extern:String.Internal.isEmpty",
                vec![Text],
                vec![Borrowed],
                Bool,
                ResultOwnership::Owned,
            ),
            (
                "extern:String.Internal.isPrefixOf",
                vec![Text, Text],
                vec![Borrowed; 2],
                Bool,
                ResultOwnership::Owned,
            ),
            (
                "extern:String.hash",
                vec![Text],
                vec![Borrowed],
                UInt64,
                ResultOwnership::Scalar,
            ),
            (
                "extern:UInt32.ofNat",
                vec![Nat],
                vec![Borrowed],
                UInt32,
                ResultOwnership::Scalar,
            ),
            (
                "extern:UInt64.ofNat",
                vec![Nat],
                vec![Borrowed],
                UInt64,
                ResultOwnership::Scalar,
            ),
            (
                "extern:UInt32.toNat",
                vec![UInt32],
                vec![Scalar],
                Nat,
                ResultOwnership::Owned,
            ),
            (
                "extern:UInt64.toNat",
                vec![UInt64],
                vec![Scalar],
                Nat,
                ResultOwnership::Owned,
            ),
            (
                "extern:UInt32.add",
                vec![UInt32; 2],
                vec![Scalar; 2],
                UInt32,
                ResultOwnership::Scalar,
            ),
            (
                "extern:UInt64.add",
                vec![UInt64; 2],
                vec![Scalar; 2],
                UInt64,
                ResultOwnership::Scalar,
            ),
            (
                "extern:mixHash",
                vec![UInt64; 2],
                vec![Scalar; 2],
                UInt64,
                ResultOwnership::Scalar,
            ),
        ] {
            let valid = fir::IntrinsicDecl {
                id: fir::IntrinsicId::new(0),
                row: row.into(),
                arguments,
                argument_ownership,
                result,
                result_ownership,
                effect: fir::EffectClass::Pure,
            };
            validate_native(&valid, &mut Budget(1_000)).unwrap();
            for changed in 0..5 {
                let mut forged = valid.clone();
                match changed {
                    0 => {
                        forged.arguments[0] = if valid.arguments[0] == Text {
                            Nat
                        } else {
                            Text
                        }
                    }
                    1 => forged.result = if valid.result == Bool { Nat } else { Bool },
                    2 => {
                        forged.argument_ownership[0] = if valid.argument_ownership[0] == Borrowed {
                            Owned
                        } else {
                            Borrowed
                        }
                    }
                    3 => forged.effect = fir::EffectClass::Io,
                    4 => forged.result_ownership = ResultOwnership::Borrowed,
                    _ => unreachable!(),
                }
                assert!(
                    matches!(
                        validate_native(&forged, &mut Budget(1_000)),
                        Err(CompileError::Unsupported { .. })
                    ),
                    "{row}: mutation {changed}"
                );
            }
        }
        for row in ["extern:String.Internal.toArray", "extern:UInt64.ofNatLT"] {
            assert!(matches!(
                native_signature(row),
                Err(CompileError::Unsupported {
                    what: "native intrinsic signature"
                })
            ));
        }
    }

    #[test]
    fn compiler_checks_float_native_contracts_and_owned_callable_results() {
        use fir::ValueType::{Bool, Float, Float32, UInt32, UInt64};
        use flbc::ArgumentOwnership::{Borrowed, Scalar};
        for (family, float, word) in [("Float", Float, UInt64), ("Float32", Float32, UInt32)] {
            let mut contracts = vec![
                (format!("{family}.add"), vec![float; 2], float),
                (format!("{family}.sub"), vec![float; 2], float),
                (format!("{family}.mul"), vec![float; 2], float),
                (format!("{family}.div"), vec![float; 2], float),
                (format!("{family}.neg"), vec![float], float),
                (format!("{family}.abs"), vec![float], float),
                (format!("{family}.sqrt"), vec![float], float),
                (format!("{family}.exp"), vec![float], float),
                (format!("{family}.sin"), vec![float], float),
                (format!("{family}.atan2"), vec![float; 2], float),
                (format!("{family}.pow"), vec![float; 2], float),
                (format!("{family}.isFinite"), vec![float], Bool),
                (format!("{family}.isInf"), vec![float], Bool),
                (format!("{family}.isNaN"), vec![float], Bool),
                (format!("{family}.beq"), vec![float; 2], Bool),
                (format!("{family}.decLe"), vec![float; 2], Bool),
                (format!("{family}.decLt"), vec![float; 2], Bool),
                (format!("{family}.ofBits"), vec![word], float),
                (format!("{family}.toBits"), vec![float], word),
                (format!("{family}.toUInt32"), vec![float], UInt32),
                (format!("{family}.toUInt64"), vec![float], UInt64),
                (format!("UInt32.to{family}"), vec![UInt32], float),
                (format!("UInt64.to{family}"), vec![UInt64], float),
            ];
            contracts.push(if float == Float {
                ("Float.toFloat32".into(), vec![Float], Float32)
            } else {
                ("Float32.toFloat".into(), vec![Float32], Float)
            });
            for (row, arguments, result) in contracts {
                let valid = fir::IntrinsicDecl {
                    id: fir::IntrinsicId::new(0),
                    row: format!("extern:{row}"),
                    argument_ownership: vec![Scalar; arguments.len()],
                    arguments,
                    result,
                    result_ownership: flbc::ResultOwnership::Scalar,
                    effect: fir::EffectClass::Pure,
                };
                validate_native(&valid, &mut Budget(1_000)).unwrap();
                for changed in 0..5 {
                    let mut forged = valid.clone();
                    match changed {
                        0 => {
                            forged.arguments[0] = if valid.arguments[0] == Float {
                                Float32
                            } else {
                                Float
                            }
                        }
                        1 => {
                            forged.result = if valid.result == Float {
                                Float32
                            } else {
                                Float
                            }
                        }
                        2 => forged.argument_ownership[0] = Borrowed,
                        3 => forged.result_ownership = flbc::ResultOwnership::Owned,
                        4 => forged.effect = fir::EffectClass::Io,
                        _ => unreachable!(),
                    }
                    assert!(
                        matches!(
                            validate_native(&forged, &mut Budget(1_000)),
                            Err(CompileError::Unsupported { .. })
                        ),
                        "{row}: mutation {changed}"
                    );
                }
            }
            signature(
                &[float],
                &[Borrowed],
                float,
                flbc::CallableResultOwnership::Owned,
                false,
                &mut Budget(1_000),
            )
            .unwrap();
            assert!(
                signature(
                    &[float],
                    &[Scalar],
                    float,
                    flbc::CallableResultOwnership::Owned,
                    false,
                    &mut Budget(1_000),
                )
                .is_err(),
                "native value operands do not make boxed parameters scalar"
            );
            assert!(
                signature(
                    &[float],
                    &[Borrowed],
                    float,
                    flbc::CallableResultOwnership::Scalar,
                    false,
                    &mut Budget(1_000),
                )
                .is_err(),
                "even Float32 callable results own their heap boxes"
            );
        }
        // These cross the scalar-only math boundary with an Int operand or
        // a compound result.
        for row in ["extern:Float.scaleB", "extern:Float32.frExp"] {
            assert!(matches!(
                native_signature(row),
                Err(CompileError::Unsupported {
                    what: "native intrinsic signature"
                })
            ));
        }
    }

    #[test]
    fn export_validation_charges_the_census_again_after_a_success() {
        // An empty module costs one structural step before the first census row.
        let module = IrModule::default();
        validate_module(&module, &Budget(1_000)).unwrap();
        assert!(matches!(
            validate_module(&module, &Budget(1)),
            Err(CompileError::Validation(
                fln_olean::ir_types::IrTypeValidationError::Structural(
                    fln_olean::ir_validate::IrValidationError {
                        declaration: Some(_),
                        kind: fln_olean::ir_validate::IrValidationErrorKind::Limit {
                            resource: "work"
                        },
                    }
                )
            ))
        ));
        validate_module(&module, &Budget(1_000)).unwrap();
    }

    #[test]
    fn export_validation_refuses_zero_variables_and_accepts_the_one_based_control() {
        let mut module = IrModule {
            decls: vec![IrDecl::Function {
                name: Name::str(Name::anonymous(), "exported"),
                params: vec![IrParam {
                    x: 0,
                    borrow: false,
                    ty: IrType::TObject,
                }],
                result: IrType::TObject,
                body: IrBody {
                    stmts: vec![],
                    terminal: Box::new(IrTerminal::Ret(IrArg::Var(0))),
                },
                sorry_dep: None,
            }],
            ..IrModule::default()
        };
        let failure = validate_module(&module, &Budget(1_000)).unwrap_err();
        assert!(matches!(
            failure,
            CompileError::Validation(fln_olean::ir_types::IrTypeValidationError::Structural(
                fln_olean::ir_validate::IrValidationError {
                    kind: fln_olean::ir_validate::IrValidationErrorKind::ZeroVariableIndex,
                    ..
                }
            ))
        ));
        let IrDecl::Function { params, body, .. } = &mut module.decls[0] else {
            unreachable!()
        };
        params[0].x = 1;
        *body.terminal = IrTerminal::Ret(IrArg::Var(1));
        validate_module(&module, &Budget(1_000)).unwrap();
    }
}
