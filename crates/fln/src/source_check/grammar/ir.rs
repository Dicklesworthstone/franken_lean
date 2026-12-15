//! Native IR for the checked source parser-description data algebra.
//!
//! Generated parser and category declarations are immutable nullary data producers. Compile
//! their exact receipt-bound descriptions, including imported data aliases,
//! instead of routing their computed Name fields through the general source
//! compiler. Aliases are inlined under a shared work/depth budget, so every
//! emitted function is a complete closed program: it has no callees, initializers,
//! captures, scalar parameters, or boxed adapters.
//!
//! This is an encoding step, not an admission or phase authority. Own declarations
//! must pass the independent logical/public-body validator. Imported descriptions
//! must come from checked moduleParser journals or a live physical parser
//! receipt. The caller checks compile-time phase, public-import visibility and
//! every static executable dependency before inlining these data values.

use crate::{EngineExecutionError, Environment};
use fln_core::name::{LeafView, Name};
use fln_olean::ir::{
    IrArg, IrBody, IrCtorInfo, IrDecl, IrExpr, IrIndex, IrLit, IrModule, IrNat, IrStmt, IrTerminal,
    IrType,
};
use fln_olean::ir_types::validate_ir_types;
use fln_olean::ir_validate::IrValidationLimits;
use fln_olean::source_extensions::parsers::{
    PARSER_DESCR_CONSTRUCTOR_FIELDS, PARSER_NAME_CONSTRUCTOR_FIELDS,
};
use fln_parse::extensions::{Descr, NativeSyntaxModule, SyntaxDecl};
use fln_rt::convert::inject_name;
use std::collections::{BTreeMap, BTreeSet};

const MAX_DEPTH: usize = 64;

/// One shared allowance covers all emitted functions and expanded alias uses.
#[derive(Debug, Clone, Copy)]
pub(in crate::source_check) struct Limits {
    pub max_nodes: usize,
    pub max_depth: usize,
    pub max_bytes: usize,
}

impl Default for Limits {
    fn default() -> Self {
        let parser = super::declarations::Limits::default();
        Self {
            max_nodes: parser.max_nodes,
            max_depth: parser.max_depth.min(MAX_DEPTH),
            max_bytes: parser.max_bytes,
        }
    }
}

/// Actual construction and validation work, with encoded literal/name bytes.
#[derive(Debug)]
pub(in crate::source_check) struct CompiledParserIr {
    pub declarations: Vec<IrDecl>,
    pub work: usize,
    pub bytes: usize,
}

fn unsupported(feature: &'static str) -> EngineExecutionError {
    EngineExecutionError::NotImplemented { feature }
}

fn limit(resource: &'static str, limit: usize) -> EngineExecutionError {
    EngineExecutionError::SourceScopeLimit { resource, limit }
}

fn name(spelling: &str) -> Name {
    Name::from_components(spelling.split('.'))
}

/// Compile only the exact generated, independently checked module declarations.
///
/// The imported map is data from admitted native module-parser journals or a
/// checked physical alias receipt, not an association with same-named axioms.
/// The caller must already have checked its compile-time origin, static helper
/// overrides and the public import closure. No logical
/// body or imported implementation is copied into the public environment.
pub(in crate::source_check) fn compile_module_parser_ir(
    private: &Environment,
    public: Option<&Environment>,
    own: &NativeSyntaxModule,
    imported_descriptions: &BTreeMap<Name, SyntaxDecl>,
    limits: Limits,
) -> Result<CompiledParserIr, EngineExecutionError> {
    super::export::validate_module_parsers(private, public, own)?;
    compile_descriptions(own, imported_descriptions, limits)
}

fn compile_descriptions(
    own: &NativeSyntaxModule,
    imported: &BTreeMap<Name, SyntaxDecl>,
    limits: Limits,
) -> Result<CompiledParserIr, EngineExecutionError> {
    let mut meter = Meter::new(limits);
    let mut descriptions = BTreeMap::new();
    for (key, declaration) in imported {
        meter.work()?;
        if key != &declaration.decl || key.is_anonymous() {
            return Err(unsupported(
                "an imported parser description without its exact declaration identity",
            ));
        }
        descriptions.insert(key, declaration);
    }
    for declaration in &own.declarations {
        meter.work()?;
        if declaration.decl.is_anonymous()
            || descriptions
                .insert(&declaration.decl, declaration.as_ref())
                .is_some()
        {
            return Err(unsupported(
                "duplicate or unnamed source parser IR declarations",
            ));
        }
    }

    let declaration_count = own
        .declarations
        .len()
        .checked_add(own.categories.len())
        .ok_or_else(|| limit("source parser IR declarations", limits.max_nodes))?;
    let mut declarations = Vec::new();
    declarations
        .try_reserve_exact(declaration_count)
        .map_err(|_| EngineExecutionError::AllocationFailure {
            resource: "source parser IR declarations",
            requested: declaration_count,
        })?;
    for declaration in &own.declarations {
        meter.work()?;
        let mut builder = Builder {
            descriptions: &descriptions,
            active_aliases: BTreeSet::from([declaration.decl.clone()]),
            meter: &mut meter,
            statements: Vec::new(),
            next: 1,
        };
        let result = builder.description(&declaration.descr, 0)?;
        declarations.push(IrDecl::Function {
            name: declaration.decl.clone(),
            params: Vec::new(),
            result: IrType::Object,
            body: IrBody {
                stmts: builder.statements,
                terminal: Box::new(IrTerminal::Ret(IrArg::Var(result.index))),
            },
            sorry_dep: None,
        });
    }
    for category in own.categories.keys() {
        let owner = super::categories::owner(category);
        if descriptions.contains_key(&owner) {
            return Err(unsupported(
                "a source category owner also names a parser producer",
            ));
        }
        declarations.push(category_marker(category, owner, &mut meter)?);
    }
    declarations.sort_by(|left, right| left.name().quick_cmp(right.name()));
    let module = IrModule {
        decls: declarations,
        ..IrModule::default()
    };
    // No external signatures are invented. A stray call, missing helper, invalid
    // binding, or constructor representation makes this whole batch fail.
    let validation_work = limits.max_nodes.saturating_sub(meter.nodes);
    let validation = validate_ir_types(
        std::slice::from_ref(&module),
        &BTreeMap::new(),
        IrValidationLimits {
            max_declarations: module.decls.len(),
            max_work: u64::try_from(validation_work).unwrap_or(u64::MAX),
            max_depth: 1,
            one_based_variables: true,
        },
    )
    .map_err(|error| {
        if error.is_resource() {
            limit("source parser IR validation", limits.max_nodes)
        } else {
            EngineExecutionError::ImportedMacro {
                message: format!("generated parser IR failed validation: {error}"),
                disposition: ("internal-fault", false, 4),
            }
        }
    })?;
    let validation_work = usize::try_from(validation.work)
        .map_err(|_| limit("source parser IR validation", limits.max_nodes))?;
    let work = meter
        .nodes
        .checked_add(validation_work)
        .filter(|work| *work <= limits.max_nodes)
        .ok_or_else(|| limit("source parser IR nodes", limits.max_nodes))?;
    Ok(CompiledParserIr {
        declarations: module.decls,
        work,
        bytes: meter.bytes,
    })
}

fn category_marker(
    category: &Name,
    owner: Name,
    meter: &mut Meter,
) -> Result<IrDecl, EngineExecutionError> {
    meter.work()?;
    if !matches!(category.leaf_view(), LeafView::Str(_)) {
        return Err(unsupported(
            "a source category IR producer without a string name",
        ));
    }
    let mut current = owner.clone();
    let mut depth = 0;
    while !current.is_anonymous() {
        meter.work()?;
        meter.depth(depth)?;
        if current.component_overflowed() {
            return Err(unsupported("an unrepresentable source category IR name"));
        }
        match current.leaf_view() {
            LeafView::Str(component) => meter.bytes(component.len())?,
            LeafView::Num(_) => meter.bytes(std::mem::size_of::<u64>())?,
            LeafView::Anonymous => unreachable!("only nonanonymous components are visited"),
        }
        current = current.parent();
        depth += 1;
    }
    meter.work()?;
    Ok(marker_ir(owner, name("Lean.Parser.Category.mk")))
}

/// Only for a validated, empty monomorphic type and its unique constructor.
pub(in crate::source_check) fn marker_ir(owner: Name, constructor: Name) -> IrDecl {
    // Preserve the constructor identity in IR even though its runtime
    // representation is scalar zero. The pin's CompilerData result is Tagged.
    IrDecl::Function {
        name: owner,
        params: Vec::new(),
        result: IrType::Tagged,
        body: IrBody {
            stmts: vec![IrStmt::VDecl {
                x: 1,
                ty: IrType::Tagged,
                expr: IrExpr::Ctor {
                    info: IrCtorInfo {
                        name: constructor,
                        cidx: 0,
                        size: 0,
                        usize: 0,
                        ssize: 0,
                    },
                    args: Vec::new(),
                },
            }],
            terminal: Box::new(IrTerminal::Ret(IrArg::Var(1))),
        },
        sorry_dep: None,
    }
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

    fn work(&mut self) -> Result<(), EngineExecutionError> {
        self.nodes = self
            .nodes
            .checked_add(1)
            .filter(|nodes| *nodes <= self.limits.max_nodes)
            .ok_or_else(|| limit("source parser IR nodes", self.limits.max_nodes))?;
        Ok(())
    }

    fn bytes(&mut self, amount: usize) -> Result<(), EngineExecutionError> {
        self.bytes = self
            .bytes
            .checked_add(amount)
            .filter(|bytes| *bytes <= self.limits.max_bytes)
            .ok_or_else(|| limit("source parser IR bytes", self.limits.max_bytes))?;
        Ok(())
    }

    fn depth(&self, depth: usize) -> Result<(), EngineExecutionError> {
        if depth >= self.limits.max_depth {
            return Err(limit("source parser IR depth", self.limits.max_depth));
        }
        Ok(())
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Name,
    Nat,
    String,
    Bool,
    Description,
}

#[derive(Clone, Copy)]
struct Value {
    index: IrIndex,
    kind: Kind,
}

struct Builder<'a, 'm> {
    descriptions: &'a BTreeMap<&'a Name, &'a SyntaxDecl>,
    active_aliases: BTreeSet<Name>,
    meter: &'m mut Meter,
    statements: Vec<IrStmt>,
    next: IrIndex,
}

impl Builder<'_, '_> {
    fn emit(&mut self, statement: IrStmt) -> Result<(), EngineExecutionError> {
        self.meter.work()?;
        self.statements
            .try_reserve(1)
            .map_err(|_| EngineExecutionError::AllocationFailure {
                resource: "source parser IR statements",
                requested: self.statements.len().saturating_add(1),
            })?;
        self.statements.push(statement);
        Ok(())
    }

    fn bind(&mut self, ty: IrType, expr: IrExpr) -> Result<IrIndex, EngineExecutionError> {
        let x = self.next;
        self.next = self
            .next
            .checked_add(1)
            .ok_or_else(|| limit("source parser IR indices", self.meter.limits.max_nodes))?;
        self.emit(IrStmt::VDecl { x, ty, expr })?;
        Ok(x)
    }

    fn number(&mut self, value: u64, ty: IrType) -> Result<IrIndex, EngineExecutionError> {
        self.bind(ty, IrExpr::Lit(IrLit::Num(IrNat::Small(value))))
    }

    fn natural(&mut self, value: u64) -> Result<Value, EngineExecutionError> {
        Ok(Value {
            index: self.number(value, IrType::TObject)?,
            kind: Kind::Nat,
        })
    }

    fn string(&mut self, value: &str) -> Result<Value, EngineExecutionError> {
        self.meter.bytes(value.len())?;
        Ok(Value {
            index: self.bind(IrType::Object, IrExpr::Lit(IrLit::Str(value.to_owned())))?,
            kind: Kind::String,
        })
    }

    fn boolean(&mut self, value: bool) -> Result<Value, EngineExecutionError> {
        Ok(Value {
            index: self.number(u64::from(value), IrType::UInt8)?,
            kind: Kind::Bool,
        })
    }

    fn quoted_name(&mut self, value: &Name) -> Result<Value, EngineExecutionError> {
        // Bound the structural parent chain before asking the established
        // converter membrane to allocate a fresh Name graph. Dotted string
        // components and numeric components are never reparsed from display.
        let mut components = Vec::new();
        let mut current = value.clone();
        while !current.is_anonymous() {
            self.meter.work()?;
            self.meter.depth(components.len())?;
            if current.component_overflowed() {
                return Err(unsupported(
                    "a source parser IR name with an unrepresentable numeric component",
                ));
            }
            if let LeafView::Str(text) = current.leaf_view() {
                self.meter.bytes(text.len())?;
            }
            components
                .try_reserve(1)
                .map_err(|_| EngineExecutionError::AllocationFailure {
                    resource: "source parser IR name components",
                    requested: components.len().saturating_add(1),
                })?;
            components.push(current.clone());
            current = current.parent();
        }

        // Read the real native representation, including the computed hash.
        // The converter owns that ABI and hash algorithm; this compiler neither
        // duplicates them nor silently exports children-only Name objects.
        let mut object = inject_name(value);
        let mut layouts = Vec::new();
        layouts.try_reserve_exact(components.len()).map_err(|_| {
            EngineExecutionError::AllocationFailure {
                resource: "source parser IR name layouts",
                requested: components.len(),
            }
        })?;
        for component in &components {
            let spelling = match component.leaf_view() {
                LeafView::Str(_) => "Lean.Name.str",
                LeafView::Num(_) => "Lean.Name.num",
                LeafView::Anonymous => {
                    return Err(unsupported("an inconsistent source parser IR Name chain"));
                }
            };
            let Some((tag, (_, fields))) = PARSER_NAME_CONSTRUCTOR_FIELDS
                .iter()
                .enumerate()
                .find(|(_, (constructor, _))| *constructor == spelling)
            else {
                return Err(unsupported(
                    "a Name constructor absent from the extracted contract",
                ));
            };
            let words = fields.len();
            let scalar_offset =
                words
                    .checked_mul(std::mem::size_of::<usize>())
                    .ok_or_else(|| {
                        limit("source parser IR Name layout", self.meter.limits.max_bytes)
                    })?;
            let scalar_bytes = std::mem::size_of::<u64>();
            let expected_bytes = std::mem::size_of::<fln_rt::obj::Header>()
                .checked_add(scalar_offset)
                .and_then(|bytes| bytes.checked_add(scalar_bytes))
                .ok_or_else(|| {
                    limit("source parser IR Name layout", self.meter.limits.max_bytes)
                })?;
            if object.is_scalar()
                || object.obj_tag() as usize != tag
                || usize::from(object.header().other) != words
                || object.byte_size() != expected_bytes
            {
                return Err(unsupported(
                    "a source parser IR Name outside the native converter ABI",
                ));
            }
            let Some(hash) = object.try_ctor_scalar_u64(scalar_offset) else {
                return Err(unsupported(
                    "a source parser IR Name without its computed hash",
                ));
            };
            if hash != component.hash() {
                return Err(unsupported(
                    "a source parser IR Name with an inconsistent computed hash",
                ));
            }
            self.meter.bytes(expected_bytes)?;
            layouts.push((spelling, tag, words, scalar_bytes, hash));
            object = object
                .try_ctor_child(0)
                .ok_or_else(|| unsupported("a source parser IR Name without its parent"))?;
        }
        if !object.is_scalar() || object.unbox() != 0 {
            return Err(unsupported(
                "a source parser IR Name without its anonymous root",
            ));
        }

        let mut result = self.number(0, IrType::Tagged)?;
        for (component, (spelling, tag, words, scalar_bytes, hash)) in
            components.into_iter().zip(layouts).rev()
        {
            let field = match component.leaf_view() {
                LeafView::Str(text) => self.string(text)?,
                LeafView::Num(value) => self.natural(value)?,
                LeafView::Anonymous => {
                    return Err(unsupported("an inconsistent source parser IR Name chain"));
                }
            };
            let cached = self.number(hash, IrType::UInt64)?;
            result = self.bind(
                IrType::Object,
                IrExpr::Ctor {
                    info: IrCtorInfo {
                        // Prelude's computed-field implementation constructors.
                        name: Name::str(name(spelling), "_impl"),
                        cidx: tag as u64,
                        size: words as u64,
                        usize: 0,
                        ssize: scalar_bytes as u64,
                    },
                    args: vec![IrArg::Var(result), IrArg::Var(field.index)],
                },
            )?;
            self.emit(IrStmt::SSet {
                x: result,
                i: words as u64,
                offset: 0,
                y: cached,
                ty: IrType::UInt64,
            })?;
        }
        Ok(Value {
            index: result,
            kind: Kind::Name,
        })
    }

    fn constructor<const N: usize>(
        &mut self,
        variant: &str,
        fields: [Value; N],
    ) -> Result<Value, EngineExecutionError> {
        let Some((tag, (spelling, schema))) = PARSER_DESCR_CONSTRUCTOR_FIELDS
            .iter()
            .enumerate()
            .find(|(_, (spelling, _))| spelling.rsplit('.').next() == Some(variant))
        else {
            return Err(unsupported(
                "a source parser IR constructor absent from the extracted contract",
            ));
        };
        if schema.len() != N {
            return Err(unsupported(
                "a source parser IR constructor arity differs from the extracted contract",
            ));
        }

        // LCNF groups object fields before scalar fields, preserving source order
        // within each group. Bool is the sole scalar in the extracted algebra.
        let mut objects = Vec::new();
        let mut scalars = Vec::new();
        for (field, expected) in fields.into_iter().zip(*schema) {
            self.meter.work()?;
            let kind = match *expected {
                "Lean.Name" | "Lean.SyntaxNodeKind" => Kind::Name,
                "Nat" => Kind::Nat,
                "String" => Kind::String,
                "Bool" => Kind::Bool,
                "Lean.ParserDescr" => Kind::Description,
                _ => return Err(unsupported("an uncompiled source parser IR field carrier")),
            };
            if field.kind != kind {
                return Err(unsupported(
                    "a source parser IR field differs from its extracted type",
                ));
            }
            if kind == Kind::Bool {
                scalars.push(field.index);
            } else {
                objects.push(IrArg::Var(field.index));
            }
        }
        let object_count = objects.len() as u64;
        let result = self.bind(
            IrType::Object,
            IrExpr::Ctor {
                info: IrCtorInfo {
                    name: name(spelling),
                    cidx: tag as u64,
                    size: object_count,
                    usize: 0,
                    ssize: scalars.len() as u64,
                },
                args: objects,
            },
        )?;
        for (offset, y) in scalars.into_iter().enumerate() {
            self.emit(IrStmt::SSet {
                x: result,
                i: object_count,
                offset: offset as u64,
                y,
                ty: IrType::UInt8,
            })?;
        }
        Ok(Value {
            index: result,
            kind: Kind::Description,
        })
    }

    fn description(&mut self, value: &Descr, depth: usize) -> Result<Value, EngineExecutionError> {
        self.meter.work()?;
        self.meter.depth(depth)?;
        match value {
            Descr::Const(parser) => {
                let parser = self.quoted_name(parser)?;
                self.constructor("const", [parser])
            }
            Descr::Unary(parser, body) => {
                let parser = self.quoted_name(parser)?;
                let body = self.description(body, depth + 1)?;
                self.constructor("unary", [parser, body])
            }
            Descr::Binary(parser, left, right) => {
                let parser = self.quoted_name(parser)?;
                let left = self.description(left, depth + 1)?;
                let right = self.description(right, depth + 1)?;
                self.constructor("binary", [parser, left, right])
            }
            Descr::Node { kind, prec, body } => {
                let kind = self.quoted_name(kind)?;
                let prec = self.natural(u64::from(*prec))?;
                let body = self.description(body, depth + 1)?;
                self.constructor("node", [kind, prec, body])
            }
            Descr::TrailingNode {
                kind,
                prec,
                lhs_prec,
                body,
            } => {
                let kind = self.quoted_name(kind)?;
                let prec = self.natural(u64::from(*prec))?;
                let lhs_prec = self.natural(u64::from(*lhs_prec))?;
                let body = self.description(body, depth + 1)?;
                self.constructor("trailingNode", [kind, prec, lhs_prec, body])
            }
            Descr::Symbol(value) => {
                let value = self.string(value)?;
                self.constructor("symbol", [value])
            }
            Descr::NonReservedSymbol(value, include_ident) => {
                let value = self.string(value)?;
                let include_ident = self.boolean(*include_ident)?;
                self.constructor("nonReservedSymbol", [value, include_ident])
            }
            Descr::Cat(category, prec) => {
                let category = self.quoted_name(category)?;
                let prec = self.natural(u64::from(*prec))?;
                self.constructor("cat", [category, prec])
            }
            Descr::Parser(target) => {
                let declaration = self.descriptions.get(target).copied().ok_or_else(|| {
                    unsupported("a source parser IR alias without a checked module description")
                })?;
                if !self.active_aliases.insert(target.clone()) {
                    return Err(unsupported("cyclic source parser IR description aliases"));
                }
                let result = self.description(&declaration.descr, depth + 1);
                self.active_aliases.remove(target);
                result
            }
            Descr::NodeWithAntiquot(antiquot, kind, body) => {
                let antiquot = self.string(antiquot)?;
                let kind = self.quoted_name(kind)?;
                let body = self.description(body, depth + 1)?;
                self.constructor("nodeWithAntiquot", [antiquot, kind, body])
            }
            Descr::SepBy {
                item,
                separator,
                parser,
                trailing,
                at_least_one,
            } => {
                let item = self.description(item, depth + 1)?;
                let separator = self.string(separator)?;
                let parser = self.description(parser, depth + 1)?;
                let trailing = self.boolean(*trailing)?;
                self.constructor(
                    if *at_least_one { "sepBy1" } else { "sepBy" },
                    [item, separator, parser, trailing],
                )
            }
            Descr::UnicodeSymbol(value, ascii, preserve) => {
                let value = self.string(value)?;
                let ascii = self.string(ascii)?;
                let preserve = self.boolean(*preserve)?;
                self.constructor("unicodeSymbol", [value, ascii, preserve])
            }
        }
    }
}

#[cfg(test)]
mod tests;
