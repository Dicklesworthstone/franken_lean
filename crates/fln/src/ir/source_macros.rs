//! Native IR for receipt-bound, scalar quoted source macros.
//!
//! The source grammar constructs and independently checks the logical Macro
//! owner. This compiler translates that same bounded template, after the
//! artifact writer has rebound it to the exact checked private declaration.
//! It grants no admission, registration, visibility or execution authority.
//! General source carriers and arbitrary MacroM programs are unchanged.
//!
//! Values use the extracted Syntax/MacroM layouts. Captures pass through
//! untouched; quoted literals receive the invocation's reference information
//! and introduced identifiers receive its quotation context and macro scope.
//! Every path returns the original state. Explicit reference counting also
//! makes the emitted companion executable by the pinned Reference interpreter.

use crate::EngineExecutionError;
use crate::source_check::grammar::{
    MacroDeclarationLimits, SourceMacroDefinition, SourceMacroGuard, source_macro_program,
    source_macro_whole_sequence,
};
use fln_core::name::{LeafView, Name};
use fln_olean::ir::{
    IrAlt, IrArg, IrBody, IrCtorInfo, IrDecl, IrExpr, IrIndex, IrLit, IrModule, IrNat, IrParam,
    IrStmt, IrTerminal, IrType,
};
use fln_olean::ir_types::validate_ir_types;
use fln_olean::ir_validate::IrValidationLimits;
use fln_parse::extensions::NotationRule;
use fln_rt::syntax_abi_generated as layout;
use fln_syntax::tree::{Preresolved, RawIdentifier, Syntax};
use std::collections::BTreeMap;

const MAX_DEPTH: usize = 64;
const INPUT: IrIndex = 1;
const CONTEXT: IrIndex = 2;
const STATE: IrIndex = 3;

#[derive(Debug, Clone, Copy)]
pub(crate) struct Limits {
    pub max_nodes: usize,
    pub max_depth: usize,
    pub max_bytes: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            max_nodes: 1_000_000,
            max_depth: MAX_DEPTH,
            max_bytes: 64 * 1024 * 1024,
        }
    }
}

#[derive(Debug)]
pub(crate) struct CompiledMacroIr {
    pub module: IrModule,
    pub work: usize,
    pub bytes: usize,
}

type Result<T> = std::result::Result<T, EngineExecutionError>;

fn unsupported(feature: &'static str) -> EngineExecutionError {
    EngineExecutionError::NotImplemented { feature }
}

fn limit(resource: &'static str, limit: usize) -> EngineExecutionError {
    EngineExecutionError::SourceScopeLimit { resource, limit }
}

fn name(spelling: &str) -> Name {
    Name::from_components(spelling.split('.'))
}

/// Compile the exact scalar quotation algebra admitted by the source producer.
/// The caller must validate its checked owner and public-meta provenance before
/// including this code in a module artifact. Compilation executes no macro.
pub(crate) fn compile(
    definition: &SourceMacroDefinition,
    limits: Limits,
) -> Result<CompiledMacroIr> {
    let mut meter = Meter::new(limits);
    meter.work()?;
    let (guards, usage) = source_macro_program(
        definition,
        MacroDeclarationLimits {
            max_nodes: meter.limits.max_nodes.saturating_sub(meter.nodes),
            max_depth: meter.limits.max_depth,
            max_bytes: meter.limits.max_bytes,
        },
    )?;
    meter.charge(usage.work)?;
    meter.bytes(usage.bytes)?;
    let cases: Vec<_> = definition
        .rule
        .cases()
        .zip(guards.iter().map(Vec::as_slice))
        .collect();

    let mut builder = Builder::new(&mut meter);
    let key = builder.name(&definition.key)?;
    // Quotation.HeadCheck checks ordinary syntax kinds alone. Only null-kind
    // patterns check arity; getArg deliberately returns missing for a short
    // node of the right kind, matching the pin's generated macro function.
    let matched = builder.native("Lean.Syntax.isOfKind", &[INPUT, key])?;
    let prefix = std::mem::take(&mut builder.statements);
    let prefix_state = builder.branch_state();
    let success = builder.program(&cases, 1)?;

    // The alternative sees only the common prefix, never a successful branch's
    // temporary values or literal caches. Indices remain unique across both.
    builder.restore(&prefix_state);
    let unsupported_result = builder.native("Lean.Macro.throwUnsupported._redArg", &[STATE])?;
    let failure = builder.finish(unsupported_result)?;
    let externs = std::mem::take(&mut builder.externs);
    drop(builder);

    let module = IrModule {
        decls: vec![IrDecl::Function {
            name: definition.declaration.clone(),
            params: vec![
                IrParam {
                    x: INPUT,
                    borrow: false,
                    ty: IrType::TObject,
                },
                IrParam {
                    x: CONTEXT,
                    borrow: false,
                    ty: IrType::Object,
                },
                IrParam {
                    x: STATE,
                    borrow: false,
                    ty: IrType::Object,
                },
            ],
            result: IrType::Object,
            body: IrBody {
                stmts: prefix,
                terminal: Box::new(boolean_case(matched, failure, success)),
            },
            sorry_dep: None,
        }],
        ..IrModule::default()
    };
    let remaining = meter.limits.max_nodes.saturating_sub(meter.nodes);
    // Structural indexing charges each supplied helper signature as well as
    // the emitted function. The work allowance below still bounds the whole
    // structural and representation check, including clause join points.
    let validation_declarations = module
        .decls
        .len()
        .checked_add(externs.len())
        .ok_or_else(|| limit("source macro IR validation", meter.limits.max_nodes))?;
    let validation = validate_ir_types(
        std::slice::from_ref(&module),
        &externs,
        IrValidationLimits {
            max_declarations: validation_declarations,
            max_work: u64::try_from(remaining).unwrap_or(u64::MAX),
            max_depth: meter.limits.max_depth,
            one_based_variables: true,
        },
    )
    .map_err(|error| {
        if error.is_resource() {
            limit("source macro IR validation", meter.limits.max_nodes)
        } else {
            EngineExecutionError::ImportedMacro {
                message: format!("generated source macro IR failed validation: {error}"),
                disposition: ("internal-fault", false, 4),
            }
        }
    })?;
    meter.charge(
        usize::try_from(validation.work)
            .map_err(|_| limit("source macro IR validation", meter.limits.max_nodes))?,
    )?;
    Ok(CompiledMacroIr {
        module,
        work: meter.nodes,
        bytes: meter.bytes,
    })
}

struct Meter {
    limits: Limits,
    nodes: usize,
    bytes: usize,
}

impl Meter {
    fn new(mut limits: Limits) -> Self {
        limits.max_depth = limits.max_depth.min(MAX_DEPTH);
        Self {
            limits,
            nodes: 0,
            bytes: 0,
        }
    }

    fn work(&mut self) -> Result<()> {
        self.charge(1)
    }

    fn charge(&mut self, amount: usize) -> Result<()> {
        self.nodes = self
            .nodes
            .checked_add(amount)
            .filter(|nodes| *nodes <= self.limits.max_nodes)
            .ok_or_else(|| limit("source macro IR work", self.limits.max_nodes))?;
        Ok(())
    }

    fn bytes(&mut self, amount: usize) -> Result<()> {
        self.bytes = self
            .bytes
            .checked_add(amount)
            .filter(|bytes| *bytes <= self.limits.max_bytes)
            .ok_or_else(|| limit("source macro IR literal bytes", self.limits.max_bytes))?;
        Ok(())
    }

    fn depth(&self, depth: usize) -> Result<()> {
        if depth >= self.limits.max_depth {
            Err(limit("source macro IR depth", self.limits.max_depth))
        } else {
            Ok(())
        }
    }
}

struct Builder<'a> {
    meter: &'a mut Meter,
    statements: Vec<IrStmt>,
    optional_joins: Vec<OptionalJoin>,
    next: IrIndex,
    owned: Vec<IrIndex>,
    names: BTreeMap<Name, IrIndex>,
    strings: BTreeMap<String, IrIndex>,
    externs: BTreeMap<Name, usize>,
}

// A quotation may forward several optional splices. Share the rest of
// the clause through one join per splice instead of duplicating its tree.
struct OptionalJoin {
    prefix: Vec<IrStmt>,
    singleton: IrIndex,
    present: IrIndex,
    empty: IrIndex,
    parameter: IrIndex,
    join: IrIndex,
}

#[derive(Clone)]
struct BranchState {
    owned: Vec<IrIndex>,
    names: BTreeMap<Name, IrIndex>,
    strings: BTreeMap<String, IrIndex>,
}

fn boolean_case(condition: IrIndex, failure: IrBody, success: IrBody) -> IrTerminal {
    IrTerminal::Case {
        type_name: name("Bool"),
        x: condition,
        x_type: IrType::UInt8,
        alts: vec![
            IrAlt::Ctor {
                info: IrCtorInfo {
                    name: name("Bool.false"),
                    cidx: 0,
                    size: 0,
                    usize: 0,
                    ssize: 0,
                },
                body: failure,
            },
            IrAlt::Default { body: success },
        ],
    }
}

impl<'a> Builder<'a> {
    fn new(meter: &'a mut Meter) -> Self {
        Self {
            meter,
            statements: Vec::new(),
            optional_joins: Vec::new(),
            next: 4,
            owned: vec![INPUT, CONTEXT, STATE],
            names: BTreeMap::new(),
            strings: BTreeMap::new(),
            externs: BTreeMap::new(),
        }
    }

    fn branch_state(&self) -> BranchState {
        BranchState {
            owned: self.owned.clone(),
            names: self.names.clone(),
            strings: self.strings.clone(),
        }
    }

    fn restore(&mut self, state: &BranchState) {
        self.owned.clone_from(&state.owned);
        self.names.clone_from(&state.names);
        self.strings.clone_from(&state.strings);
    }

    fn fresh(&mut self) -> Result<IrIndex> {
        let value = self.next;
        self.next = self
            .next
            .checked_add(1)
            .ok_or_else(|| limit("source macro IR indices", self.meter.limits.max_nodes))?;
        Ok(value)
    }

    /// A failed guard jumps to one shared continuation. Duplicating the whole
    /// remaining program for each argument would make several guarded clauses
    /// grow exponentially and could retain values from the wrong branch.
    fn program(
        &mut self,
        cases: &[(&NotationRule, &[SourceMacroGuard])],
        depth: usize,
    ) -> Result<IrBody> {
        self.meter.depth(depth)?;
        self.meter.work()?;
        let Some(((rule, guards), remaining)) = cases.split_first() else {
            let result = self.native("Lean.Macro.throwUnsupported._redArg", &[STATE])?;
            return self.finish(result);
        };
        if guards.is_empty() {
            return self.clause(rule);
        }
        let common = self.branch_state();
        let continuation = self.program(remaining, depth + 1)?;
        self.restore(&common);
        let join = self.fresh()?;
        self.emit(IrStmt::JDecl {
            j: join,
            params: Vec::new(),
            value: continuation,
        })?;
        let mut conditions = Vec::new();
        for guard in *guards {
            let argument = self.capture(guard.path())?;
            let matched = match guard {
                SourceMacroGuard::Kind { kind, .. }
                | SourceMacroGuard::CaptureKind { kind, .. } => {
                    let kind = self.name(kind)?;
                    self.native("Lean.Syntax.isOfKind", &[argument, kind])?
                }
                SourceMacroGuard::Null { arity, .. } => {
                    let arity = u64::try_from(*arity)
                        .map_err(|_| unsupported("an unrepresentable source macro null arity"))?;
                    let arity = self.number(arity, IrType::TObject)?;
                    self.native("Lean.Syntax.matchesNull", &[argument, arity])?
                }
                SourceMacroGuard::Ident { value, .. } => {
                    let value = self.name(value)?;
                    self.native("Lean.Syntax.matchesIdent", &[argument, value])?
                }
                SourceMacroGuard::Literal { kind, value, .. } => {
                    let kind = self.name(kind)?;
                    let value = self.string(value)?;
                    self.native("Lean.Syntax.matchesLit", &[argument, kind, value])?
                }
            };
            conditions.push(matched);
        }
        let prefix = std::mem::take(&mut self.statements);
        let guarded = self.branch_state();
        let mut success = self.clause(rule)?;
        self.restore(&guarded);
        // A continuation owns precisely the shared prefix. Release this
        // clause's guard temporaries before transferring control to it.
        while self.owned.len() > common.owned.len() {
            let value = self.owned.pop().expect("a checked guard temporary");
            self.emit(IrStmt::Dec {
                x: value,
                n: 1,
                checked: true,
                persistent: false,
            })?;
        }
        let failure = IrBody {
            stmts: std::mem::take(&mut self.statements),
            terminal: Box::new(IrTerminal::Jmp {
                j: join,
                args: Vec::new(),
            }),
        };
        for condition in conditions.into_iter().rev() {
            self.meter.charge(failure.stmts.len().saturating_add(1))?;
            success = IrBody {
                stmts: Vec::new(),
                terminal: Box::new(boolean_case(condition, failure.clone(), success)),
            };
        }
        success.stmts = prefix;
        Ok(success)
    }

    fn clause(&mut self, rule: &NotationRule) -> Result<IrBody> {
        if rule.throws_unsupported {
            let result = self.native("Lean.Macro.throwUnsupported._redArg", &[STATE])?;
            return self.finish(result);
        }
        let source = std::str::from_utf8(rule.source.as_deref().expect("validated clause source"))
            .map_err(|_| unsupported("source macro IR quotation source that is not UTF-8"))?;
        let reference = self.project(CONTEXT, 5, IrType::TObject)?;
        let canonical = self.number(0, IrType::UInt8)?;
        let info = self.native("Lean.SourceInfo.fromRef", &[reference, canonical])?;
        let quotation = self.project(
            CONTEXT,
            layout::MACRO_CONTEXT_QUOTATION_FIELD as u64,
            IrType::TObject,
        )?;
        let scope = self.project(
            CONTEXT,
            layout::MACRO_CONTEXT_SCOPE_FIELD as u64,
            IrType::TObject,
        )?;
        let mut values = BTreeMap::new();
        for (path, variable) in &rule.variables {
            let value = self.capture(path)?;
            values.insert(variable, value);
        }
        let quote = |builder: &mut Self, rhs: &Syntax| {
            let value =
                builder.syntax(rhs, source, &values, reference, info, quotation, scope, 0)?;
            let result =
                builder.constructor(layout::RESULT_OK, "EStateM.Result.ok", &[value, STATE])?;
            builder.finish(result)
        };
        let Some(branch) =
            fln_parse::extensions::quotation_missing_case(&rule.rhs).map_err(unsupported)?
        else {
            return quote(self, &rule.rhs);
        };
        // The test and both arms share the clause's captures. Each arm
        // releases that prefix independently and owns only its own locals.
        let argument = values
            .get(branch.variable)
            .ok_or_else(|| unsupported("an unbound missing-syntax test"))?;
        let test = self.native("Lean.Syntax.isMissing", &[*argument])?;
        let prefix = std::mem::take(&mut self.statements);
        let common = self.branch_state();
        let present = quote(self, branch.present)?;
        self.restore(&common);
        let missing = quote(self, branch.missing)?;
        Ok(IrBody {
            stmts: prefix,
            terminal: Box::new(boolean_case(test, present, missing)),
        })
    }

    fn capture(&mut self, path: &[usize]) -> Result<IrIndex> {
        let mut value = INPUT;
        for index in path {
            let index = u64::try_from(*index)
                .map_err(|_| unsupported("an unrepresentable source macro capture index"))?;
            let index = self.number(index, IrType::TObject)?;
            value = self.native("Lean.Syntax.getArg", &[value, index])?;
        }
        Ok(value)
    }

    fn emit(&mut self, statement: IrStmt) -> Result<()> {
        self.meter.work()?;
        self.statements
            .try_reserve(1)
            .map_err(|_| EngineExecutionError::AllocationFailure {
                resource: "source macro IR statements",
                requested: self.statements.len().saturating_add(1),
            })?;
        self.statements.push(statement);
        Ok(())
    }

    fn retain(&mut self, value: IrIndex) -> Result<()> {
        self.emit(IrStmt::Inc {
            x: value,
            n: 1,
            checked: true,
            persistent: false,
        })
    }

    fn bind(&mut self, ty: IrType, expr: IrExpr) -> Result<IrIndex> {
        let value = self.fresh()?;
        if matches!(ty, IrType::Object | IrType::TObject) {
            self.owned
                .try_reserve(1)
                .map_err(|_| EngineExecutionError::AllocationFailure {
                    resource: "source macro IR owned values",
                    requested: self.owned.len().saturating_add(1),
                })?;
            self.owned.push(value);
        }
        self.emit(IrStmt::VDecl { x: value, ty, expr })?;
        Ok(value)
    }

    fn number(&mut self, value: u64, ty: IrType) -> Result<IrIndex> {
        self.bind(ty, IrExpr::Lit(IrLit::Num(IrNat::Small(value))))
    }

    fn string(&mut self, text: &str) -> Result<IrIndex> {
        self.meter.work()?;
        if let Some(value) = self.strings.get(text) {
            return Ok(*value);
        }
        self.meter.bytes(text.len())?;
        let mut owned = String::new();
        owned.try_reserve_exact(text.len()).map_err(|_| {
            EngineExecutionError::AllocationFailure {
                resource: "source macro IR string",
                requested: text.len(),
            }
        })?;
        owned.push_str(text);
        let value = self.bind(IrType::Object, IrExpr::Lit(IrLit::Str(owned.clone())))?;
        self.strings.insert(owned, value);
        Ok(value)
    }

    fn native(&mut self, spelling: &str, arguments: &[IrIndex]) -> Result<IrIndex> {
        self.meter.charge(arguments.len().saturating_add(1))?;
        let function = name(spelling);
        let row = fln_vm::macro_native::row_for_name(&function)
            .ok_or_else(|| unsupported("an unreviewed source macro IR native helper"))?;
        if row.parameters.len() != arguments.len() {
            return Err(unsupported(
                "a source macro IR native helper with incorrect arity",
            ));
        }
        for ((value, borrowed), parameter) in arguments.iter().zip(row.borrowed).zip(row.parameters)
        {
            if !borrowed && matches!(*parameter, "obj" | "tobj") {
                self.retain(*value)?;
            }
        }
        let ty = match row.result_type {
            "obj" => IrType::Object,
            "tobj" => IrType::TObject,
            "u8" => IrType::UInt8,
            _ => {
                return Err(unsupported(
                    "a source macro IR native helper result representation",
                ));
            }
        };
        self.externs.insert(function.clone(), arguments.len());
        self.bind(
            ty,
            IrExpr::Fap {
                function,
                args: arguments.iter().copied().map(IrArg::Var).collect(),
            },
        )
    }

    fn project(&mut self, object: IrIndex, index: u64, ty: IrType) -> Result<IrIndex> {
        let value = self.bind(
            ty,
            IrExpr::Proj {
                i: index,
                x: object,
            },
        )?;
        self.retain(value)?;
        Ok(value)
    }

    fn constructor(
        &mut self,
        shape: layout::CtorLayout,
        spelling: &str,
        arguments: &[IrIndex],
    ) -> Result<IrIndex> {
        self.meter.charge(arguments.len().saturating_add(1))?;
        if shape.scalar_bytes != 0 || shape.object_fields != arguments.len() {
            return Err(unsupported(
                "a source macro IR constructor outside the extracted object layout",
            ));
        }
        for value in arguments {
            self.retain(*value)?;
        }
        self.bind(
            IrType::Object,
            IrExpr::Ctor {
                info: IrCtorInfo {
                    name: name(spelling),
                    cidx: u64::from(shape.tag),
                    size: shape.object_fields as u64,
                    usize: 0,
                    ssize: 0,
                },
                args: arguments.iter().copied().map(IrArg::Var).collect(),
            },
        )
    }

    fn name(&mut self, target: &Name) -> Result<IrIndex> {
        self.meter.work()?;
        if let Some(value) = self.names.get(target) {
            return Ok(*value);
        }
        let mut current = target.clone();
        let mut components = Vec::new();
        while !current.is_anonymous() {
            self.meter.work()?;
            self.meter.depth(components.len())?;
            if current.component_overflowed() {
                return Err(unsupported("an unrepresentable source macro IR name"));
            }
            components.push(current.clone());
            current = current.parent();
        }
        let mut value = self.number(0, IrType::TObject)?;
        for component in components.iter().rev() {
            value = match component.leaf_view() {
                LeafView::Str(text) => {
                    let text = self.string(text)?;
                    self.native("Lean.Name.str._override", &[value, text])?
                }
                LeafView::Num(number) => {
                    let number = self.number(number, IrType::TObject)?;
                    self.native("Lean.Name.num._override", &[value, number])?
                }
                LeafView::Anonymous => unreachable!("nonanonymous name components"),
            };
        }
        self.names.insert(target.clone(), value);
        Ok(value)
    }

    fn array(&mut self, values: &[IrIndex]) -> Result<IrIndex> {
        self.meter.charge(values.len().saturating_add(1))?;
        let capacity = self.number(
            u64::try_from(values.len())
                .map_err(|_| limit("source macro IR array length", self.meter.limits.max_nodes))?,
            IrType::TObject,
        )?;
        let empty = name("Array.emptyWithCapacity");
        self.externs.insert(empty.clone(), 2);
        let mut array = self.bind(
            IrType::Object,
            IrExpr::Fap {
                function: empty,
                args: vec![IrArg::Erased, IrArg::Var(capacity)],
            },
        )?;
        for value in values {
            array = self.push(array, *value)?;
        }
        Ok(array)
    }

    fn optional_children(&mut self, captured: IrIndex, present: IrIndex) -> Result<IrIndex> {
        self.meter.depth(self.optional_joins.len() + 1)?;
        // Charge the join, parameter, case, both alternatives and jumps.
        self.meter.charge(9)?;
        let one = self.number(1, IrType::TObject)?;
        let singleton = self.native("Lean.Syntax.matchesNull", &[captured, one])?;
        let empty = self.array(&[])?;
        let parameter = self.fresh()?;
        let join = self.fresh()?;
        self.optional_joins.push(OptionalJoin {
            prefix: std::mem::take(&mut self.statements),
            singleton,
            present,
            empty,
            parameter,
            join,
        });
        self.owned.push(parameter);
        Ok(parameter)
    }

    fn push(&mut self, array: IrIndex, value: IrIndex) -> Result<IrIndex> {
        let push = name("Array.push");
        self.externs.insert(push.clone(), 3);
        // Both values remain owned by this builder. Retain them before the
        // consuming call, including arrays borrowed from an input capture.
        self.retain(array)?;
        self.retain(value)?;
        self.bind(
            IrType::Object,
            IrExpr::Fap {
                function: push,
                args: vec![IrArg::Erased, IrArg::Var(array), IrArg::Var(value)],
            },
        )
    }

    fn raw_identifier(&mut self, raw: &RawIdentifier, source: &str) -> Result<IrIndex> {
        let backing = raw.owned_backing().unwrap_or(source);
        let span = raw.span();
        if backing.get(span.start().0..span.end().0).is_none() {
            return Err(unsupported(
                "a source macro IR identifier without valid definition-source backing",
            ));
        }
        let backing = self.string(backing)?;
        let start = self.number(
            u64::try_from(span.start().0)
                .map_err(|_| unsupported("an unrepresentable source macro identifier offset"))?,
            IrType::TObject,
        )?;
        let end = self.number(
            u64::try_from(span.end().0)
                .map_err(|_| unsupported("an unrepresentable source macro identifier offset"))?,
            IrType::TObject,
        )?;
        self.constructor(
            layout::SUBSTRING_RAW,
            "Substring.Raw.mk",
            &[backing, start, end],
        )
    }

    fn preresolved(&mut self, values: &[Preresolved]) -> Result<IrIndex> {
        self.meter.charge(values.len().saturating_add(1))?;
        let mut list = self.number(layout::LIST_NIL_TAG as u64, IrType::TObject)?;
        for entry in values.iter().rev() {
            let value = match entry {
                Preresolved::Namespace { ns } => {
                    let ns = self.name(ns)?;
                    self.constructor(
                        layout::PRERESOLVED_NAMESPACE,
                        "Lean.Syntax.Preresolved.namespace",
                        &[ns],
                    )?
                }
                Preresolved::Decl {
                    name: declaration,
                    fields,
                } => {
                    self.meter.charge(fields.len())?;
                    let declaration = self.name(declaration)?;
                    let mut suffix = self.number(layout::LIST_NIL_TAG as u64, IrType::TObject)?;
                    for field in fields.iter().rev() {
                        let field = self.string(field)?;
                        suffix =
                            self.constructor(layout::LIST_CONS, "List.cons", &[field, suffix])?;
                    }
                    self.constructor(
                        layout::PRERESOLVED_DECL,
                        "Lean.Syntax.Preresolved.decl",
                        &[declaration, suffix],
                    )?
                }
            };
            list = self.constructor(layout::LIST_CONS, "List.cons", &[value, list])?;
        }
        Ok(list)
    }

    #[allow(clippy::too_many_arguments)]
    fn syntax(
        &mut self,
        tree: &Syntax,
        source: &str,
        captures: &BTreeMap<&Name, IrIndex>,
        reference: IrIndex,
        info: IrIndex,
        quotation: IrIndex,
        scope: IrIndex,
        depth: usize,
    ) -> Result<IrIndex> {
        self.meter.work()?;
        self.meter.depth(depth)?;
        match tree {
            Syntax::Missing => Err(unsupported(
                "missing syntax in an exported source quotation",
            )),
            Syntax::Ident { val, .. } if captures.contains_key(val) => Ok(captures[val]),
            Syntax::Ident {
                raw_val,
                val,
                preresolved,
                ..
            } => {
                let raw = self.raw_identifier(raw_val, source)?;
                let value = self.name(val)?;
                let value = self.native("Lean.addMacroScope", &[quotation, value, scope])?;
                let preresolved = self.preresolved(preresolved)?;
                self.constructor(
                    layout::SYNTAX_IDENT,
                    "Lean.Syntax.ident",
                    &[info, raw, value, preresolved],
                )
            }
            Syntax::Atom { val, .. } => {
                let text = self.string(val)?;
                self.constructor(layout::SYNTAX_ATOM, "Lean.Syntax.atom", &[info, text])
            }
            Syntax::Node { kind, args, .. } => {
                if let Some(variable) =
                    fln_parse::extensions::quotation_raw_input(tree).map_err(unsupported)?
                {
                    return captures
                        .get(variable)
                        .copied()
                        .ok_or_else(|| unsupported("an unbound raw syntax capture"));
                }
                if let Some((token, variable)) =
                    fln_parse::extensions::token_antiquotation(tree).map_err(unsupported)?
                {
                    let captured = captures
                        .get(variable)
                        .copied()
                        .ok_or_else(|| unsupported("an unbound token reference"))?;
                    let yes = self.number(1, IrType::UInt8)?;
                    let canonical = self.native("Lean.SourceInfo.fromRef", &[captured, yes])?;
                    let value = self.string(token)?;
                    return self.constructor(
                        layout::SYNTAX_ATOM,
                        "Lean.Syntax.atom",
                        &[canonical, value],
                    );
                }
                if let Some((variable, body)) =
                    fln_parse::extensions::quotation_reference(tree).map_err(unsupported)?
                {
                    let target = captures
                        .get(variable)
                        .copied()
                        .ok_or_else(|| unsupported("an unbound quotation reference"))?;
                    let selected = self.native("Lean.replaceRef", &[target, reference])?;
                    let canonical = self.number(0, IrType::UInt8)?;
                    let scoped = self.native("Lean.SourceInfo.fromRef", &[selected, canonical])?;
                    return self.syntax(
                        body,
                        source,
                        captures,
                        selected,
                        scoped,
                        quotation,
                        scope,
                        depth + 1,
                    );
                }
                if let Some(sequence) = source_macro_whole_sequence(tree)? {
                    let variable = sequence.capture.variable.ok_or_else(|| {
                        unsupported("an exported quotation splice without a bound sequence")
                    })?;
                    let captured = captures.get(variable).copied().ok_or_else(|| {
                        unsupported("an exported quotation splice without its capture")
                    })?;
                    // Array wrappers erase under the pinned helper contracts.
                    // getOptional? contributes no children for any carrier
                    // other than a singleton null, including a missing slot.
                    let mut children = self.native("Lean.Syntax.getArgs", &[captured])?;
                    if sequence.is_optional() {
                        children = self.optional_children(captured, children)?;
                    }
                    for child in sequence.tail {
                        let child = self.syntax(
                            child,
                            source,
                            captures,
                            reference,
                            info,
                            quotation,
                            scope,
                            depth + 1,
                        )?;
                        children = self.push(children, child)?;
                    }
                    let kind = self.name(kind)?;
                    return self.constructor(
                        layout::SYNTAX_NODE,
                        "Lean.Syntax.node",
                        &[info, kind, children],
                    );
                }
                if matches!(kind.leaf_view(), LeafView::Str(leaf) if leaf.contains("antiquot")) {
                    return Err(unsupported(
                        "source macro IR repetition, splice or escaped antiquotation",
                    ));
                }
                self.meter.charge(args.len())?;
                let mut children = Vec::new();
                children.try_reserve_exact(args.len()).map_err(|_| {
                    EngineExecutionError::AllocationFailure {
                        resource: "source macro IR syntax children",
                        requested: args.len(),
                    }
                })?;
                for arg in args {
                    children.push(self.syntax(
                        arg,
                        source,
                        captures,
                        reference,
                        info,
                        quotation,
                        scope,
                        depth + 1,
                    )?);
                }
                let children = self.array(&children)?;
                let kind = self.name(kind)?;
                self.constructor(
                    layout::SYNTAX_NODE,
                    "Lean.Syntax.node",
                    &[info, kind, children],
                )
            }
        }
    }

    fn finish(&mut self, result: IrIndex) -> Result<IrBody> {
        self.retain(result)?;
        while let Some(value) = self.owned.pop() {
            self.emit(IrStmt::Dec {
                x: value,
                n: 1,
                checked: true,
                persistent: false,
            })?;
        }
        let mut body = IrBody {
            stmts: std::mem::take(&mut self.statements),
            terminal: Box::new(IrTerminal::Ret(IrArg::Var(result))),
        };
        while let Some(mut branch) = self.optional_joins.pop() {
            branch.prefix.push(IrStmt::JDecl {
                j: branch.join,
                params: vec![IrParam {
                    x: branch.parameter,
                    borrow: false,
                    ty: IrType::Object,
                }],
                value: body,
            });
            // The clause still owns both arrays. Transfer one additional
            // reference to the continuation on exactly the selected arm.
            let select = |x| IrBody {
                stmts: vec![IrStmt::Inc {
                    x,
                    n: 1,
                    checked: true,
                    persistent: false,
                }],
                terminal: Box::new(IrTerminal::Jmp {
                    j: branch.join,
                    args: vec![IrArg::Var(x)],
                }),
            };
            body = IrBody {
                stmts: branch.prefix,
                terminal: Box::new(boolean_case(
                    branch.singleton,
                    select(branch.empty),
                    select(branch.present),
                )),
            };
        }
        Ok(body)
    }
}

#[cfg(test)]
mod tests;
