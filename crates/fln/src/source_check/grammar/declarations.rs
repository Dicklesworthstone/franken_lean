//! Checked-source parser declarations are ordinary, untrusted logical candidates.
//!
//! The pin's Lean/Elab/Syntax.lean emits a meta def for both syntax and syntax
//! abbreviations. FileGrammar has already chosen its name and complete
//! node/trailingNode/nodeWithAntiquot description. This module only constructs
//! that declaration; admission, phase visibility and parser registration belong
//! to the caller and may occur only after the candidate passes the council.
//!
//! Constructor schemas come from the extracted pin contract. The existing
//! parser-data validator checks their actual admitted definitions before any
//! description is translated. No executable parser or macro code runs here.

use crate::{EngineExecutionError, Environment};
use fln_core::expr::{Expr, ExprNode, Literal, NatLit};
use fln_core::level::Level;
use fln_core::name::{LeafView, Name};
use fln_env::constants::{
    ConstantInfo, ConstantVal, DefinitionSafety, DefinitionVal, ReducibilityHints,
};
use fln_kernel::Declaration;
use fln_olean::source_extensions::parsers::{
    PARSER_DESCR_CONSTRUCTORS, PARSER_DESCR_TYPE, PARSER_NAME_LITERAL_FORMS,
    PARSER_NAT_LITERAL_INSTANCE, PARSER_NAT_LITERAL_PROJECTION, TRAILING_PARSER_DESCR_TYPE,
};
use fln_parse::extensions::{Descr, SyntaxDecl};
use std::collections::BTreeSet;

// FileGrammar bounds its supported description nesting at the same depth.
// A caller-selected allowance must not turn recursive construction into an
// unbounded host-stack computation.
const MAX_DEPTH: usize = 64;

#[derive(Debug, Clone, Copy)]
pub(super) struct Limits {
    pub max_nodes: usize,
    pub max_depth: usize,
    pub max_bytes: usize,
}

impl Default for Limits {
    fn default() -> Self {
        let imported = crate::imported_parsers::ParserRegistryLimits::default();
        Self {
            max_nodes: imported.max_description_nodes,
            max_depth: imported.max_depth.min(MAX_DEPTH),
            max_bytes: imported.max_bytes,
        }
    }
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

/// Construct one candidate from its exact source grammar declaration.
///
/// Both ordinary syntax and syntax abbreviations remain regular definitions:
/// "syntax abbrev" is a parser abbreviation, not a Lean abbrev declaration.
/// The environment is never changed, and a successful result grants no parser
/// activation, runtime visibility or admission authority.
pub(super) fn generate(
    declaration: &SyntaxDecl,
    environment: &Environment,
    limits: Limits,
) -> Result<Declaration, EngineExecutionError> {
    generate_with_phase(declaration, environment, limits, None)
}

/// Module parser aliases may have an opaque public logical signature. Its
/// native description is usable only when the source driver has retained the
/// checked public-meta registration for that exact name. A signature alone
/// never authorizes this path.
pub(super) fn generate_with_meta(
    declaration: &SyntaxDecl,
    environment: &Environment,
    limits: Limits,
    meta_names: &BTreeSet<Name>,
) -> Result<Declaration, EngineExecutionError> {
    generate_with_phase(declaration, environment, limits, Some(meta_names))
}

fn generate_with_phase(
    declaration: &SyntaxDecl,
    environment: &Environment,
    limits: Limits,
    meta_names: Option<&BTreeSet<Name>>,
) -> Result<Declaration, EngineExecutionError> {
    if environment.find(&declaration.decl).is_some() {
        return Err(EngineExecutionError::ScopeTransition {
            message: format!(
                "parser declaration '{}' has already been declared",
                declaration.decl.to_display_string()
            ),
        });
    }
    definition(declaration, environment, limits, meta_names).map(Declaration::Defn)
}

/// Rebind native grammar data to its exact, already admitted private owner.
/// The caller separately checks phase/visibility provenance for every parser
/// dependency; reconstruction is not a replacement for that authority.
pub(super) fn validate_admitted(
    declaration: &SyntaxDecl,
    environment: &Environment,
    limits: Limits,
    meta_names: &BTreeSet<Name>,
) -> Result<(), EngineExecutionError> {
    let expected = definition(declaration, environment, limits, Some(meta_names))?;
    if !matches!(environment.find(&declaration.decl), Some(ConstantInfo::Defn(actual))
        if *actual == expected)
    {
        return Err(unsupported(
            "a module parser registration without its exact checked private definition",
        ));
    }
    Ok(())
}

fn definition(
    declaration: &SyntaxDecl,
    environment: &Environment,
    limits: Limits,
    meta_names: Option<&BTreeSet<Name>>,
) -> Result<DefinitionVal, EngineExecutionError> {
    let mut builder = Builder::new(environment, limits, meta_names);
    builder.work()?;
    if declaration.decl.is_anonymous() {
        return Err(unsupported("a source parser declaration without a name"));
    }
    let valid_root = match (
        &declaration.category,
        declaration.leading,
        &declaration.descr,
    ) {
        (Some(category), true, Descr::Node { kind, .. })
        | (Some(category), false, Descr::TrailingNode { kind, .. }) => {
            !category.is_anonymous() && kind == &declaration.decl
        }
        (None, true, Descr::NodeWithAntiquot(_, kind, _)) => {
            declaration.scope.is_none() && kind == &declaration.decl
        }
        (None, true, choice) => declaration.scope.is_none() && choice.is_parser_choice(false),
        _ => false,
    };
    if !valid_root && super::categories::quotation_category(declaration).is_none() {
        return Err(unsupported(
            "a source parser description inconsistent with its declared kind or category",
        ));
    }

    crate::imported_parsers::check_parser_description_prerequisites(environment)?;
    let value = builder.description(&declaration.descr, 0)?;
    let hints = ReducibilityHints::Regular(builder.max_height.saturating_add(1));
    let type_ = builder.constant(if declaration.leading {
        PARSER_DESCR_TYPE
    } else {
        TRAILING_PARSER_DESCR_TYPE
    })?;
    Ok(DefinitionVal {
        base: ConstantVal {
            name: declaration.decl.clone(),
            level_params: Vec::new(),
            type_,
        },
        value,
        hints,
        safety: DefinitionSafety::Safe,
        all: vec![declaration.decl.clone()],
    })
}

struct Builder<'a> {
    environment: &'a Environment,
    literals: crate::imported_parsers::ParserLiterals<'a>,
    limits: Limits,
    nodes: usize,
    bytes: usize,
    max_height: u32,
    meta_names: Option<&'a BTreeSet<Name>>,
}

impl<'a> Builder<'a> {
    fn new(
        environment: &'a Environment,
        mut limits: Limits,
        meta_names: Option<&'a BTreeSet<Name>>,
    ) -> Self {
        limits.max_depth = limits.max_depth.min(MAX_DEPTH);
        Self {
            environment,
            literals: crate::imported_parsers::ParserLiterals::new(environment),
            limits,
            nodes: 0,
            bytes: 0,
            max_height: 0,
            meta_names,
        }
    }

    fn work(&mut self) -> Result<(), EngineExecutionError> {
        self.nodes = self
            .nodes
            .checked_add(1)
            .filter(|nodes| *nodes <= self.limits.max_nodes)
            .ok_or_else(|| limit("source parser declaration nodes", self.limits.max_nodes))?;
        Ok(())
    }

    fn bytes(&mut self, amount: usize) -> Result<(), EngineExecutionError> {
        self.bytes = self
            .bytes
            .checked_add(amount)
            .filter(|bytes| *bytes <= self.limits.max_bytes)
            .ok_or_else(|| limit("source parser declaration bytes", self.limits.max_bytes))?;
        Ok(())
    }

    fn depth(&self, depth: usize) -> Result<(), EngineExecutionError> {
        if depth >= self.limits.max_depth {
            return Err(limit(
                "source parser declaration depth",
                self.limits.max_depth,
            ));
        }
        Ok(())
    }

    fn constant(&mut self, spelling: &str) -> Result<Expr, EngineExecutionError> {
        self.constant_at(spelling, Vec::new())
    }

    fn constant_at(
        &mut self,
        spelling: &str,
        levels: Vec<Level>,
    ) -> Result<Expr, EngineExecutionError> {
        self.work()?;
        self.bytes(spelling.len())?;
        let symbol = name(spelling);
        if let Some(ConstantInfo::Defn(definition)) = self.environment.find(&symbol) {
            self.max_height = self.max_height.max(definition.hints.height());
        }
        Ok(Expr::const_(symbol, levels))
    }

    fn has_helper(&self, spelling: &str) -> bool {
        matches!(self.environment.find(&name(spelling)), Some(ConstantInfo::Defn(def))
            if def.safety == DefinitionSafety::Safe)
    }

    fn app<const N: usize>(
        &mut self,
        spelling: &str,
        arguments: [Expr; N],
    ) -> Result<Expr, EngineExecutionError> {
        let mut value = self.constant(spelling)?;
        for argument in arguments {
            self.work()?;
            value = Expr::app(value, argument);
        }
        Ok(value)
    }

    fn constructor<const N: usize>(
        &mut self,
        variant: &str,
        arguments: [Expr; N],
    ) -> Result<Expr, EngineExecutionError> {
        let Some(&(spelling, arity)) = PARSER_DESCR_CONSTRUCTORS
            .iter()
            .find(|(spelling, _)| spelling.rsplit('.').next() == Some(variant))
        else {
            return Err(unsupported(
                "a source parser constructor absent from the extracted contract",
            ));
        };
        if arity != N {
            return Err(unsupported(
                "a source parser constructor arity differs from the extracted contract",
            ));
        }
        self.app(spelling, arguments)
    }

    fn string(&mut self, value: &str) -> Result<Expr, EngineExecutionError> {
        self.work()?;
        self.bytes(value.len())?;
        Ok(Expr::lit(Literal::Str(value.to_owned())))
    }

    fn natural(&mut self, value: u64) -> Result<Expr, EngineExecutionError> {
        self.work()?;
        let raw = Expr::lit(Literal::Nat(NatLit::from_u64(value)));
        // Lean.ToExpr uses mkNatLit, including inside Name.num. A minimal
        // bootstrap environment can have Nat without the OfNat class yet.
        if !self.has_helper(PARSER_NAT_LITERAL_PROJECTION)
            || !self.has_helper(PARSER_NAT_LITERAL_INSTANCE)
        {
            return Ok(raw);
        }
        let instance = self.app(PARSER_NAT_LITERAL_INSTANCE, [raw.clone()])?;
        let mut result = self.constant_at(PARSER_NAT_LITERAL_PROJECTION, vec![Level::zero()])?;
        for arg in [self.constant("Nat")?, raw, instance] {
            self.work()?;
            result = Expr::app(result, arg);
        }
        self.literals.natural(&result, value)?;
        Ok(result)
    }

    fn boolean(&mut self, value: bool) -> Result<Expr, EngineExecutionError> {
        self.constant(if value { "Bool.true" } else { "Bool.false" })
    }

    fn quoted_name(&mut self, value: &Name) -> Result<Expr, EngineExecutionError> {
        // Walk structural components, never a display spelling: quoted dotted
        // components and numeric components are distinct observable names.
        let mut components = Vec::new();
        let mut current = value.clone();
        while !current.is_anonymous() {
            self.work()?;
            self.depth(components.len())?;
            if current.component_overflowed() {
                return Err(unsupported(
                    "a source parser name with an unrepresentable numeric component",
                ));
            }
            components
                .try_reserve(1)
                .map_err(|_| EngineExecutionError::AllocationFailure {
                    resource: "source parser name components",
                    requested: components.len().saturating_add(1),
                })?;
            components.push(current.clone());
            current = current.parent();
        }
        // Lean.Name.toExprAux uses a single mkStrN only for an entirely
        // textual name. A numeric component forces the whole constructor
        // chain, including the prefix. Use the extracted set of arities.
        if !components.is_empty()
            && components
                .iter()
                .all(|part| matches!(part.leaf_view(), LeafView::Str(_)))
            && let Some(&(helper, _)) = PARSER_NAME_LITERAL_FORMS.iter().find(|(symbol, arity)| {
                *arity == components.len()
                    && symbol
                        .strip_prefix("Lean.Name.mkStr")
                        .is_some_and(|suffix| !suffix.is_empty())
            })
            && self.has_helper(helper)
        {
            let mut result = self.constant(helper)?;
            for component in components.iter().rev() {
                let LeafView::Str(text) = component.leaf_view() else {
                    unreachable!("all components are textual")
                };
                self.work()?;
                result = Expr::app(result, self.string(text)?);
            }
            self.literals.name(&result, value)?;
            return Ok(result);
        }
        let mut result = self.constant("Lean.Name.anonymous")?;
        for component in components.into_iter().rev() {
            result = match component.leaf_view() {
                LeafView::Str(value) => {
                    let field = self.string(value)?;
                    self.app("Lean.Name.str", [result, field])?
                }
                LeafView::Num(value) => {
                    let field = self.natural(value)?;
                    self.app("Lean.Name.num", [result, field])?
                }
                LeafView::Anonymous => unreachable!("only nonanonymous components were retained"),
            };
        }
        Ok(result)
    }

    fn parser_reference(&mut self, target: &Name) -> Result<Expr, EngineExecutionError> {
        self.work()?;
        let (base, height) = match self.environment.find(target) {
            Some(ConstantInfo::Defn(definition)) if definition.safety == DefinitionSafety::Safe => {
                (&definition.base, definition.hints.height())
            }
            Some(ConstantInfo::Axiom(signature))
                if !signature.is_unsafe
                    && self.meta_names.is_some_and(|names| names.contains(target)) =>
            {
                (&signature.base, 0)
            }
            _ => {
                return Err(unsupported(
                    "a source parser reference without a checked definition or public-meta signature",
                ));
            }
        };
        if !base.level_params.is_empty() {
            return Err(unsupported(
                "a source parser reference without a safe monomorphic description",
            ));
        }
        let mut type_ = base.type_.clone();
        while let ExprNode::MData { expr, .. } = type_.node() {
            self.work()?;
            type_ = expr.clone();
        }
        if !matches!(type_.node(), ExprNode::Const { name: type_name, levels }
            if *type_name == name(PARSER_DESCR_TYPE) && levels.is_empty())
        {
            // The pin emits ParserDescr.parser only for executable Parser
            // constants. FileGrammar currently cannot activate those bodies;
            // do not disguise them as data references or interpret them.
            return Err(unsupported(
                "a source parser reference outside the supported ParserDescr data interface",
            ));
        }
        self.max_height = self.max_height.max(height);
        self.work()?;
        Ok(Expr::const_(target.clone(), Vec::new()))
    }

    fn description(&mut self, value: &Descr, depth: usize) -> Result<Expr, EngineExecutionError> {
        self.work()?;
        self.depth(depth)?;
        let nested = depth.saturating_add(1);
        match value {
            Descr::Const(symbol) => {
                let symbol = self.quoted_name(symbol)?;
                self.constructor("const", [symbol])
            }
            Descr::Unary(symbol, operand) => {
                let symbol = self.quoted_name(symbol)?;
                let operand = self.description(operand, nested)?;
                self.constructor("unary", [symbol, operand])
            }
            Descr::Binary(symbol, left, right) => {
                let symbol = self.quoted_name(symbol)?;
                let left = self.description(left, nested)?;
                let right = self.description(right, nested)?;
                self.constructor("binary", [symbol, left, right])
            }
            Descr::Node { kind, prec, body } => {
                let kind = self.quoted_name(kind)?;
                let prec = self.natural(u64::from(*prec))?;
                let body = self.description(body, nested)?;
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
                let body = self.description(body, nested)?;
                self.constructor("trailingNode", [kind, prec, lhs_prec, body])
            }
            Descr::Symbol(symbol) => {
                let symbol = self.string(symbol)?;
                self.constructor("symbol", [symbol])
            }
            Descr::NonReservedSymbol(symbol, include_ident) => {
                let symbol = self.string(symbol)?;
                let include_ident = self.boolean(*include_ident)?;
                self.constructor("nonReservedSymbol", [symbol, include_ident])
            }
            Descr::Cat(category, prec) => {
                let category = self.quoted_name(category)?;
                let prec = self.natural(u64::from(*prec))?;
                self.constructor("cat", [category, prec])
            }
            Descr::Parser(target) => self.parser_reference(target),
            Descr::NodeWithAntiquot(antiquot, kind, body) => {
                let antiquot = self.string(antiquot)?;
                let kind = self.quoted_name(kind)?;
                let body = self.description(body, nested)?;
                self.constructor("nodeWithAntiquot", [antiquot, kind, body])
            }
            Descr::SepBy {
                item,
                separator,
                parser,
                trailing,
                at_least_one,
            } => {
                let item = self.description(item, nested)?;
                let separator = self.string(separator)?;
                let parser = self.description(parser, nested)?;
                let trailing = self.boolean(*trailing)?;
                self.constructor(
                    if *at_least_one { "sepBy1" } else { "sepBy" },
                    [item, separator, parser, trailing],
                )
            }
            Descr::UnicodeSymbol(symbol, ascii, preserve) => {
                let symbol = self.string(symbol)?;
                let ascii = self.string(ascii)?;
                let preserve = self.boolean(*preserve)?;
                self.constructor("unicodeSymbol", [symbol, ascii, preserve])
            }
        }
    }
}
