//! Exact native Mirror rows used by imported MacroM functions.
//!
//! These are Lean definitions, not extern declarations. Their runtime
//! telescopes are mechanically extracted from the pinned compiler alongside
//! the Syntax ABI contract. Keeping a distinct `mirror:` identity avoids
//! fabricating rows in the generated extern census.

use crate::interpreter::{CancellationProbe, ExecutionLimits, ExecutionUsage, VmRefusal};
use fln_comp::flbc::{ArgumentOwnership, ResultOwnership};
use fln_core::name::Name;
use fln_core::outcome::Outcome;
use fln_rt::obj::Obj;
use fln_rt::syntax_abi_generated as generated;

/// Invocation-local authority to expand one root using the active macro table.
/// The opaque MethodsRef never grants this capability. The arguments and result
/// use the extracted MacroM ABI; the host must validate them before use.
pub trait MacroExpansion {
    fn expand_macro(
        &self,
        syntax: &Obj,
        context: &Obj,
        state: &Obj,
        limits: ExecutionLimits,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> MacroExpansionResult;
}

/// A callback's EStateM result and the completed VM work it performed.
/// Resource stops and internal faults remain outside the Lean exception value.
pub struct MacroExpansionResult {
    pub outcome: Outcome<Result<Obj, VmRefusal>>,
    pub usage: ExecutionUsage,
}

/// Independent capabilities borrowed for one VM invocation, never cached.
#[derive(Clone, Copy, Default)]
pub struct MacroMethods<'a> {
    pub lookup: Option<&'a dyn MacroLookup>,
    pub expansion: Option<&'a dyn MacroExpansion>,
}

/// Read-only host lookups explicitly supplied for one macro invocation.
///
/// The VM never reconstructs this authority from an opaque MethodsRef value.
/// Callers bind it to their native environment and current source namespace.
pub trait MacroLookup {
    fn current_namespace(&self) -> &Name;
    fn has_decl(&self, declaration: &Name) -> bool;

    /// Namespace candidates in the pin's lookup order, including repetitions.
    /// A provider that cannot answer must refuse, never return an empty answer.
    fn resolve_namespace(&self, _name: &Name) -> Result<Vec<Name>, MacroLookupError> {
        Err(MacroLookupError::Unavailable)
    }

    /// Global candidates with their projection suffixes, in lookup order.
    /// Resolving a reserved name does not execute its declaration action.
    fn resolve_global_name(&self, _name: &Name) -> Result<ResolvedGlobals, MacroLookupError> {
        Err(MacroLookupError::Unavailable)
    }
}

/// Ordered overload candidates and their projection suffixes.
pub type ResolvedGlobals = Vec<(Name, Vec<String>)>;

/// A name query's host-side stop, kept distinct from a successful empty result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MacroLookupError {
    Unavailable,
    Invalid(&'static str),
    /// A dependency exhausted its resources without numerical usage details.
    Exhausted(&'static str),
    Limit {
        resource: &'static str,
        limit: u64,
        observed: u64,
    },
}

impl std::fmt::Display for MacroLookupError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Unavailable => f.write_str("macro lookup capability is unavailable"),
            Self::Invalid(detail) => write!(f, "invalid macro lookup: {detail}"),
            Self::Exhausted(resource) => {
                write!(f, "native macro lookup exhausted {resource}")
            }
            Self::Limit {
                resource,
                limit,
                observed,
            } => {
                write!(
                    f,
                    "macro lookup {resource} limit {limit}, observed {observed}"
                )
            }
        }
    }
}

impl std::error::Error for MacroLookupError {}

#[derive(Clone, Copy, Debug)]
pub struct MirrorRow {
    pub id: &'static str,
    pub name: &'static str,
    pub borrowed: &'static [bool],
    pub parameters: &'static [&'static str],
    pub result_type: &'static str,
}

impl MirrorRow {
    pub fn argument_ownership(&self) -> Vec<ArgumentOwnership> {
        self.borrowed
            .iter()
            .zip(self.parameters)
            .map(|(borrowed, parameter)| {
                if matches!(*parameter, "u8" | "u32") {
                    ArgumentOwnership::Scalar
                } else if *borrowed {
                    ArgumentOwnership::Borrowed
                } else {
                    ArgumentOwnership::Owned
                }
            })
            .collect()
    }

    pub fn result_ownership(&self) -> ResultOwnership {
        // Every non-scalar result is a fresh owned handle, including Syntax
        // missing and small Nat. RawObject records that erased representation.
        if matches!(self.result_type, "u8" | "u32" | "u64") {
            ResultOwnership::Scalar
        } else {
            ResultOwnership::RawObject
        }
    }
}

pub const ROWS: &[MirrorRow] = &[
    MirrorRow {
        id: "mirror:Lean.Level.succ._override",
        name: "Lean.Level.succ._override",
        borrowed: generated::LEVEL_SUCC_BORROWED,
        parameters: generated::LEVEL_SUCC_PARAMETERS,
        result_type: generated::LEVEL_SUCC_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Level.max._override",
        name: "Lean.Level.max._override",
        borrowed: generated::LEVEL_MAX_BORROWED,
        parameters: generated::LEVEL_MAX_PARAMETERS,
        result_type: generated::LEVEL_MAX_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Level.imax._override",
        name: "Lean.Level.imax._override",
        borrowed: generated::LEVEL_IMAX_BORROWED,
        parameters: generated::LEVEL_IMAX_PARAMETERS,
        result_type: generated::LEVEL_IMAX_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Level.param._override",
        name: "Lean.Level.param._override",
        borrowed: generated::LEVEL_PARAM_BORROWED,
        parameters: generated::LEVEL_PARAM_PARAMETERS,
        result_type: generated::LEVEL_PARAM_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Level.mvar._override",
        name: "Lean.Level.mvar._override",
        borrowed: generated::LEVEL_MVAR_BORROWED,
        parameters: generated::LEVEL_MVAR_PARAMETERS,
        result_type: generated::LEVEL_MVAR_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Expr.bvar._override",
        name: "Lean.Expr.bvar._override",
        borrowed: generated::EXPR_BVAR_BORROWED,
        parameters: generated::EXPR_BVAR_PARAMETERS,
        result_type: generated::EXPR_BVAR_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Expr.fvar._override",
        name: "Lean.Expr.fvar._override",
        borrowed: generated::EXPR_FVAR_BORROWED,
        parameters: generated::EXPR_FVAR_PARAMETERS,
        result_type: generated::EXPR_FVAR_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Expr.mvar._override",
        name: "Lean.Expr.mvar._override",
        borrowed: generated::EXPR_MVAR_BORROWED,
        parameters: generated::EXPR_MVAR_PARAMETERS,
        result_type: generated::EXPR_MVAR_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Expr.sort._override",
        name: "Lean.Expr.sort._override",
        borrowed: generated::EXPR_SORT_BORROWED,
        parameters: generated::EXPR_SORT_PARAMETERS,
        result_type: generated::EXPR_SORT_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Expr.const._override",
        name: "Lean.Expr.const._override",
        borrowed: generated::EXPR_CONST_BORROWED,
        parameters: generated::EXPR_CONST_PARAMETERS,
        result_type: generated::EXPR_CONST_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Expr.app._override",
        name: "Lean.Expr.app._override",
        borrowed: generated::EXPR_APP_BORROWED,
        parameters: generated::EXPR_APP_PARAMETERS,
        result_type: generated::EXPR_APP_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Expr.lam._override",
        name: "Lean.Expr.lam._override",
        borrowed: generated::EXPR_LAM_BORROWED,
        parameters: generated::EXPR_LAM_PARAMETERS,
        result_type: generated::EXPR_LAM_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Expr.forallE._override",
        name: "Lean.Expr.forallE._override",
        borrowed: generated::EXPR_FORALL_BORROWED,
        parameters: generated::EXPR_FORALL_PARAMETERS,
        result_type: generated::EXPR_FORALL_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Expr.letE._override",
        name: "Lean.Expr.letE._override",
        borrowed: generated::EXPR_LET_BORROWED,
        parameters: generated::EXPR_LET_PARAMETERS,
        result_type: generated::EXPR_LET_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Expr.lit._override",
        name: "Lean.Expr.lit._override",
        borrowed: generated::EXPR_LIT_BORROWED,
        parameters: generated::EXPR_LIT_PARAMETERS,
        result_type: generated::EXPR_LIT_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Expr.mdata._override",
        name: "Lean.Expr.mdata._override",
        borrowed: generated::EXPR_MDATA_BORROWED,
        parameters: generated::EXPR_MDATA_PARAMETERS,
        result_type: generated::EXPR_MDATA_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Expr.proj._override",
        name: "Lean.Expr.proj._override",
        borrowed: generated::EXPR_PROJ_BORROWED,
        parameters: generated::EXPR_PROJ_PARAMETERS,
        result_type: generated::EXPR_PROJ_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Name.str._override",
        name: "Lean.Name.str._override",
        borrowed: generated::NAME_STR_BORROWED,
        parameters: generated::NAME_STR_PARAMETERS,
        result_type: generated::NAME_STR_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Name.hash._override",
        name: "Lean.Name.hash._override",
        borrowed: generated::NAME_HASH_BORROWED,
        parameters: generated::NAME_HASH_PARAMETERS,
        result_type: generated::NAME_HASH_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Name.hash._override._boxed",
        name: "Lean.Name.hash._override._boxed",
        borrowed: generated::NAME_HASH_BOXED_BORROWED,
        parameters: generated::NAME_HASH_BOXED_PARAMETERS,
        result_type: generated::NAME_HASH_BOXED_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Name.num._override",
        name: "Lean.Name.num._override",
        borrowed: generated::NAME_NUM_BORROWED,
        parameters: generated::NAME_NUM_PARAMETERS,
        result_type: generated::NAME_NUM_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Name.mkStr1",
        name: "Lean.Name.mkStr1",
        borrowed: generated::NAME_MK_STR1_BORROWED,
        parameters: generated::NAME_MK_STR1_PARAMETERS,
        result_type: generated::NAME_MK_STR1_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Name.hasMacroScopes",
        name: "Lean.Name.hasMacroScopes",
        borrowed: generated::NAME_HAS_MACRO_SCOPES_BORROWED,
        parameters: generated::NAME_HAS_MACRO_SCOPES_PARAMETERS,
        result_type: generated::NAME_HAS_MACRO_SCOPES_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Name.eraseMacroScopes",
        name: "Lean.Name.eraseMacroScopes",
        borrowed: generated::NAME_ERASE_MACRO_SCOPES_BORROWED,
        parameters: generated::NAME_ERASE_MACRO_SCOPES_PARAMETERS,
        result_type: generated::NAME_ERASE_MACRO_SCOPES_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.addMacroScope",
        name: "Lean.addMacroScope",
        borrowed: generated::ADD_MACRO_SCOPE_BORROWED,
        parameters: generated::ADD_MACRO_SCOPE_PARAMETERS,
        result_type: generated::ADD_MACRO_SCOPE_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Macro.addMacroScope",
        name: "Lean.Macro.addMacroScope",
        borrowed: generated::MACRO_ADD_MACRO_SCOPE_BORROWED,
        parameters: generated::MACRO_ADD_MACRO_SCOPE_PARAMETERS,
        result_type: generated::MACRO_ADD_MACRO_SCOPE_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.getArg",
        name: "Lean.Syntax.getArg",
        borrowed: generated::SYNTAX_GET_ARG_BORROWED,
        parameters: generated::SYNTAX_GET_ARG_PARAMETERS,
        result_type: generated::SYNTAX_GET_ARG_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.getNumArgs",
        name: "Lean.Syntax.getNumArgs",
        borrowed: generated::SYNTAX_GET_NUM_ARGS_BORROWED,
        parameters: generated::SYNTAX_GET_NUM_ARGS_PARAMETERS,
        result_type: generated::SYNTAX_GET_NUM_ARGS_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.isNodeOf",
        name: "Lean.Syntax.isNodeOf",
        borrowed: generated::SYNTAX_IS_NODE_OF_BORROWED,
        parameters: generated::SYNTAX_IS_NODE_OF_PARAMETERS,
        result_type: generated::SYNTAX_IS_NODE_OF_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.matchesNull",
        name: "Lean.Syntax.matchesNull",
        borrowed: generated::SYNTAX_MATCHES_NULL_BORROWED,
        parameters: generated::SYNTAX_MATCHES_NULL_PARAMETERS,
        result_type: generated::SYNTAX_MATCHES_NULL_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.matchesIdent",
        name: "Lean.Syntax.matchesIdent",
        borrowed: generated::SYNTAX_MATCHES_IDENT_BORROWED,
        parameters: generated::SYNTAX_MATCHES_IDENT_PARAMETERS,
        result_type: generated::SYNTAX_MATCHES_IDENT_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.matchesLit",
        name: "Lean.Syntax.matchesLit",
        borrowed: generated::SYNTAX_MATCHES_LIT_BORROWED,
        parameters: generated::SYNTAX_MATCHES_LIT_PARAMETERS,
        result_type: generated::SYNTAX_MATCHES_LIT_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.getOptional?",
        name: "Lean.Syntax.getOptional?",
        borrowed: generated::SYNTAX_GET_OPTIONAL_BORROWED,
        parameters: generated::SYNTAX_GET_OPTIONAL_PARAMETERS,
        result_type: generated::SYNTAX_GET_OPTIONAL_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.mkLit",
        name: "Lean.Syntax.mkLit",
        borrowed: generated::SYNTAX_MK_LIT_BORROWED,
        parameters: generated::SYNTAX_MK_LIT_PARAMETERS,
        result_type: generated::SYNTAX_MK_LIT_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.mkStrLit",
        name: "Lean.Syntax.mkStrLit",
        borrowed: generated::SYNTAX_MK_STR_LIT_BORROWED,
        parameters: generated::SYNTAX_MK_STR_LIT_PARAMETERS,
        result_type: generated::SYNTAX_MK_STR_LIT_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.isLit?",
        name: "Lean.Syntax.isLit?",
        borrowed: generated::SYNTAX_IS_LIT_BORROWED,
        parameters: generated::SYNTAX_IS_LIT_PARAMETERS,
        result_type: generated::SYNTAX_IS_LIT_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.isStrLit?",
        name: "Lean.Syntax.isStrLit?",
        borrowed: generated::SYNTAX_IS_STR_LIT_BORROWED,
        parameters: generated::SYNTAX_IS_STR_LIT_PARAMETERS,
        result_type: generated::SYNTAX_IS_STR_LIT_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.TSyntax.getString",
        name: "Lean.TSyntax.getString",
        borrowed: generated::TSYNTAX_GET_STRING_BORROWED,
        parameters: generated::TSYNTAX_GET_STRING_PARAMETERS,
        result_type: generated::TSYNTAX_GET_STRING_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.mkCharLit",
        name: "Lean.Syntax.mkCharLit",
        borrowed: generated::SYNTAX_MK_CHAR_LIT_BORROWED,
        parameters: generated::SYNTAX_MK_CHAR_LIT_PARAMETERS,
        result_type: generated::SYNTAX_MK_CHAR_LIT_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.isCharLit?",
        name: "Lean.Syntax.isCharLit?",
        borrowed: generated::SYNTAX_IS_CHAR_LIT_BORROWED,
        parameters: generated::SYNTAX_IS_CHAR_LIT_PARAMETERS,
        result_type: generated::SYNTAX_IS_CHAR_LIT_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.TSyntax.getChar",
        name: "Lean.TSyntax.getChar",
        borrowed: generated::TSYNTAX_GET_CHAR_BORROWED,
        parameters: generated::TSYNTAX_GET_CHAR_PARAMETERS,
        result_type: generated::TSYNTAX_GET_CHAR_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.mkNumLit",
        name: "Lean.Syntax.mkNumLit",
        borrowed: generated::SYNTAX_MK_NUM_LIT_BORROWED,
        parameters: generated::SYNTAX_MK_NUM_LIT_PARAMETERS,
        result_type: generated::SYNTAX_MK_NUM_LIT_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.mkNatLit",
        name: "Lean.Syntax.mkNatLit",
        borrowed: generated::SYNTAX_MK_NAT_LIT_BORROWED,
        parameters: generated::SYNTAX_MK_NAT_LIT_PARAMETERS,
        result_type: generated::SYNTAX_MK_NAT_LIT_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.isNatLit?",
        name: "Lean.Syntax.isNatLit?",
        borrowed: generated::SYNTAX_IS_NAT_LIT_BORROWED,
        parameters: generated::SYNTAX_IS_NAT_LIT_PARAMETERS,
        result_type: generated::SYNTAX_IS_NAT_LIT_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.TSyntax.getNat",
        name: "Lean.TSyntax.getNat",
        borrowed: generated::TSYNTAX_GET_NAT_BORROWED,
        parameters: generated::TSYNTAX_GET_NAT_PARAMETERS,
        result_type: generated::TSYNTAX_GET_NAT_RESULT,
    },
    MirrorRow {
        id: "mirror:Nat.reprFast",
        name: "Nat.reprFast",
        borrowed: generated::NAT_REPR_FAST_BORROWED,
        parameters: generated::NAT_REPR_FAST_PARAMETERS,
        result_type: generated::NAT_REPR_FAST_RESULT,
    },
    // The pin rewrites String.toList to this Lean definition via csimp.
    // Its runtime interface comes from that forwarding call, not an extern.
    MirrorRow {
        id: "mirror:String.toListImpl",
        name: "String.toListImpl",
        borrowed: generated::STRING_TO_LIST_IMPL_BORROWED,
        parameters: generated::STRING_TO_LIST_IMPL_PARAMETERS,
        result_type: generated::STRING_TO_LIST_IMPL_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.isOfKind",
        name: "Lean.Syntax.isOfKind",
        borrowed: generated::SYNTAX_IS_OF_KIND_BORROWED,
        parameters: generated::SYNTAX_IS_OF_KIND_PARAMETERS,
        result_type: generated::SYNTAX_IS_OF_KIND_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.getKind",
        name: "Lean.Syntax.getKind",
        borrowed: generated::SYNTAX_GET_KIND_BORROWED,
        parameters: generated::SYNTAX_GET_KIND_PARAMETERS,
        result_type: generated::SYNTAX_GET_KIND_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.setKind",
        name: "Lean.Syntax.setKind",
        borrowed: generated::SYNTAX_SET_KIND_BORROWED,
        parameters: generated::SYNTAX_SET_KIND_PARAMETERS,
        result_type: generated::SYNTAX_SET_KIND_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.getArgs",
        name: "Lean.Syntax.getArgs",
        borrowed: generated::SYNTAX_GET_ARGS_BORROWED,
        parameters: generated::SYNTAX_GET_ARGS_PARAMETERS,
        result_type: generated::SYNTAX_GET_ARGS_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.getSepArgs",
        name: "Lean.Syntax.getSepArgs",
        borrowed: generated::SYNTAX_GET_SEP_ARGS_BORROWED,
        parameters: generated::SYNTAX_GET_SEP_ARGS_PARAMETERS,
        result_type: generated::SYNTAX_GET_SEP_ARGS_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.mkSepArray",
        name: "Lean.mkSepArray",
        borrowed: generated::MK_SEP_ARRAY_BORROWED,
        parameters: generated::MK_SEP_ARRAY_PARAMETERS,
        result_type: generated::MK_SEP_ARRAY_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.mkSep",
        name: "Lean.Syntax.mkSep",
        borrowed: generated::SYNTAX_MK_SEP_BORROWED,
        parameters: generated::SYNTAX_MK_SEP_PARAMETERS,
        result_type: generated::SYNTAX_MK_SEP_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.SepArray.getElems._redArg",
        name: "Lean.Syntax.SepArray.getElems._redArg",
        borrowed: generated::SEP_ARRAY_GET_ELEMS_BORROWED,
        parameters: generated::SEP_ARRAY_GET_ELEMS_PARAMETERS,
        result_type: generated::SEP_ARRAY_GET_ELEMS_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.TSepArray.getElems._redArg",
        name: "Lean.Syntax.TSepArray.getElems._redArg",
        borrowed: generated::TSEP_ARRAY_GET_ELEMS_BORROWED,
        parameters: generated::TSEP_ARRAY_GET_ELEMS_PARAMETERS,
        result_type: generated::TSEP_ARRAY_GET_ELEMS_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.SepArray.ofElems",
        name: "Lean.Syntax.SepArray.ofElems",
        borrowed: generated::SEP_ARRAY_OF_ELEMS_BORROWED,
        parameters: generated::SEP_ARRAY_OF_ELEMS_PARAMETERS,
        result_type: generated::SEP_ARRAY_OF_ELEMS_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.TSepArray.push._redArg",
        name: "Lean.Syntax.TSepArray.push._redArg",
        borrowed: generated::TSEP_ARRAY_PUSH_BORROWED,
        parameters: generated::TSEP_ARRAY_PUSH_PARAMETERS,
        result_type: generated::TSEP_ARRAY_PUSH_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.setArgs",
        name: "Lean.Syntax.setArgs",
        borrowed: generated::SYNTAX_SET_ARGS_BORROWED,
        parameters: generated::SYNTAX_SET_ARGS_PARAMETERS,
        result_type: generated::SYNTAX_SET_ARGS_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.setArg",
        name: "Lean.Syntax.setArg",
        borrowed: generated::SYNTAX_SET_ARG_BORROWED,
        parameters: generated::SYNTAX_SET_ARG_PARAMETERS,
        result_type: generated::SYNTAX_SET_ARG_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.isAtom",
        name: "Lean.Syntax.isAtom",
        borrowed: generated::SYNTAX_IS_ATOM_BORROWED,
        parameters: generated::SYNTAX_IS_ATOM_PARAMETERS,
        result_type: generated::SYNTAX_IS_ATOM_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.getAtomVal",
        name: "Lean.Syntax.getAtomVal",
        borrowed: generated::SYNTAX_GET_ATOM_VAL_BORROWED,
        parameters: generated::SYNTAX_GET_ATOM_VAL_PARAMETERS,
        result_type: generated::SYNTAX_GET_ATOM_VAL_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.setAtomVal",
        name: "Lean.Syntax.setAtomVal",
        borrowed: generated::SYNTAX_SET_ATOM_VAL_BORROWED,
        parameters: generated::SYNTAX_SET_ATOM_VAL_PARAMETERS,
        result_type: generated::SYNTAX_SET_ATOM_VAL_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.getHeadInfo",
        name: "Lean.Syntax.getHeadInfo",
        borrowed: generated::SYNTAX_GET_HEAD_INFO_BORROWED,
        parameters: generated::SYNTAX_GET_HEAD_INFO_PARAMETERS,
        result_type: generated::SYNTAX_GET_HEAD_INFO_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.getInfo?",
        name: "Lean.Syntax.getInfo?",
        borrowed: generated::SYNTAX_GET_INFO_BORROWED,
        parameters: generated::SYNTAX_GET_INFO_PARAMETERS,
        result_type: generated::SYNTAX_GET_INFO_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.getHeadInfo?",
        name: "Lean.Syntax.getHeadInfo?",
        borrowed: generated::SYNTAX_GET_HEAD_INFO_OPTIONAL_BORROWED,
        parameters: generated::SYNTAX_GET_HEAD_INFO_OPTIONAL_PARAMETERS,
        result_type: generated::SYNTAX_GET_HEAD_INFO_OPTIONAL_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.getRange?",
        name: "Lean.Syntax.getRange?",
        borrowed: generated::SYNTAX_GET_RANGE_BORROWED,
        parameters: generated::SYNTAX_GET_RANGE_PARAMETERS,
        result_type: generated::SYNTAX_GET_RANGE_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.hasMissing",
        name: "Lean.Syntax.hasMissing",
        borrowed: generated::SYNTAX_HAS_MISSING_BORROWED,
        parameters: generated::SYNTAX_HAS_MISSING_PARAMETERS,
        result_type: generated::SYNTAX_HAS_MISSING_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.reprint",
        name: "Lean.Syntax.reprint",
        borrowed: generated::SYNTAX_REPRINT_BORROWED,
        parameters: generated::SYNTAX_REPRINT_PARAMETERS,
        result_type: generated::SYNTAX_REPRINT_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.SourceInfo.getPos?",
        name: "Lean.SourceInfo.getPos?",
        borrowed: generated::SOURCE_INFO_GET_POS_BORROWED,
        parameters: generated::SOURCE_INFO_GET_POS_PARAMETERS,
        result_type: generated::SOURCE_INFO_GET_POS_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.SourceInfo.getTailPos?",
        name: "Lean.SourceInfo.getTailPos?",
        borrowed: generated::SOURCE_INFO_GET_TAIL_POS_BORROWED,
        parameters: generated::SOURCE_INFO_GET_TAIL_POS_PARAMETERS,
        result_type: generated::SOURCE_INFO_GET_TAIL_POS_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.getPos?",
        name: "Lean.Syntax.getPos?",
        borrowed: generated::SYNTAX_GET_POS_BORROWED,
        parameters: generated::SYNTAX_GET_POS_PARAMETERS,
        result_type: generated::SYNTAX_GET_POS_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.getTailPos?",
        name: "Lean.Syntax.getTailPos?",
        borrowed: generated::SYNTAX_GET_TAIL_POS_BORROWED,
        parameters: generated::SYNTAX_GET_TAIL_POS_PARAMETERS,
        result_type: generated::SYNTAX_GET_TAIL_POS_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.SourceInfo.fromRef",
        name: "Lean.SourceInfo.fromRef",
        borrowed: generated::SOURCE_INFO_FROM_REF_BORROWED,
        parameters: generated::SOURCE_INFO_FROM_REF_PARAMETERS,
        result_type: generated::SOURCE_INFO_FROM_REF_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.mkAtom",
        name: "Lean.mkAtom",
        borrowed: generated::MK_ATOM_BORROWED,
        parameters: generated::MK_ATOM_PARAMETERS,
        result_type: generated::MK_ATOM_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.mkAtomFrom",
        name: "Lean.mkAtomFrom",
        borrowed: generated::MK_ATOM_FROM_BORROWED,
        parameters: generated::MK_ATOM_FROM_PARAMETERS,
        result_type: generated::MK_ATOM_FROM_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.mkIdent",
        name: "Lean.mkIdent",
        borrowed: generated::MK_IDENT_BORROWED,
        parameters: generated::MK_IDENT_PARAMETERS,
        result_type: generated::MK_IDENT_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.mkIdentFrom",
        name: "Lean.mkIdentFrom",
        borrowed: generated::MK_IDENT_FROM_BORROWED,
        parameters: generated::MK_IDENT_FROM_PARAMETERS,
        result_type: generated::MK_IDENT_FROM_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.mkCIdent",
        name: "Lean.mkCIdent",
        borrowed: generated::MK_CIDENT_BORROWED,
        parameters: generated::MK_CIDENT_PARAMETERS,
        result_type: generated::MK_CIDENT_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.mkCIdentFrom",
        name: "Lean.mkCIdentFrom",
        borrowed: generated::MK_CIDENT_FROM_BORROWED,
        parameters: generated::MK_CIDENT_FROM_PARAMETERS,
        result_type: generated::MK_CIDENT_FROM_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.replaceRef",
        name: "Lean.replaceRef",
        borrowed: generated::REPLACE_REF_BORROWED,
        parameters: generated::REPLACE_REF_PARAMETERS,
        result_type: generated::REPLACE_REF_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Macro.throwError._redArg",
        name: "Lean.Macro.throwError._redArg",
        borrowed: generated::MACRO_THROW_ERROR_BORROWED,
        parameters: generated::MACRO_THROW_ERROR_PARAMETERS,
        result_type: generated::MACRO_THROW_ERROR_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Macro.throwErrorAt._redArg",
        name: "Lean.Macro.throwErrorAt._redArg",
        borrowed: generated::MACRO_THROW_ERROR_AT_BORROWED,
        parameters: generated::MACRO_THROW_ERROR_AT_PARAMETERS,
        result_type: generated::MACRO_THROW_ERROR_AT_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Macro.throwUnsupported._redArg",
        name: "Lean.Macro.throwUnsupported._redArg",
        borrowed: generated::MACRO_THROW_UNSUPPORTED_BORROWED,
        parameters: generated::MACRO_THROW_UNSUPPORTED_PARAMETERS,
        result_type: generated::MACRO_THROW_UNSUPPORTED_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.setInfo",
        name: "Lean.Syntax.setInfo",
        borrowed: generated::SYNTAX_SET_INFO_BORROWED,
        parameters: generated::SYNTAX_SET_INFO_PARAMETERS,
        result_type: generated::SYNTAX_SET_INFO_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.isMissing",
        name: "Lean.Syntax.isMissing",
        borrowed: generated::SYNTAX_IS_MISSING_BORROWED,
        parameters: generated::SYNTAX_IS_MISSING_PARAMETERS,
        result_type: generated::SYNTAX_IS_MISSING_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.isIdent",
        name: "Lean.Syntax.isIdent",
        borrowed: generated::SYNTAX_IS_IDENT_BORROWED,
        parameters: generated::SYNTAX_IS_IDENT_PARAMETERS,
        result_type: generated::SYNTAX_IS_IDENT_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Syntax.getId",
        name: "Lean.Syntax.getId",
        borrowed: generated::SYNTAX_GET_ID_BORROWED,
        parameters: generated::SYNTAX_GET_ID_PARAMETERS,
        result_type: generated::SYNTAX_GET_ID_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Macro.getCurrNamespace",
        name: "Lean.Macro.getCurrNamespace",
        borrowed: generated::MACRO_GET_CURR_NAMESPACE_BORROWED,
        parameters: generated::MACRO_GET_CURR_NAMESPACE_PARAMETERS,
        result_type: generated::MACRO_GET_CURR_NAMESPACE_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Macro.hasDecl",
        name: "Lean.Macro.hasDecl",
        borrowed: generated::MACRO_HAS_DECL_BORROWED,
        parameters: generated::MACRO_HAS_DECL_PARAMETERS,
        result_type: generated::MACRO_HAS_DECL_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Macro.resolveNamespace",
        name: "Lean.Macro.resolveNamespace",
        borrowed: generated::MACRO_RESOLVE_NAMESPACE_BORROWED,
        parameters: generated::MACRO_RESOLVE_NAMESPACE_PARAMETERS,
        result_type: generated::MACRO_RESOLVE_NAMESPACE_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Macro.resolveGlobalName",
        name: "Lean.Macro.resolveGlobalName",
        borrowed: generated::MACRO_RESOLVE_GLOBAL_NAME_BORROWED,
        parameters: generated::MACRO_RESOLVE_GLOBAL_NAME_PARAMETERS,
        result_type: generated::MACRO_RESOLVE_GLOBAL_NAME_RESULT,
    },
    MirrorRow {
        id: "mirror:Lean.Macro.expandMacro?",
        name: "Lean.Macro.expandMacro?",
        borrowed: fln_rt::macro_expansion_abi_generated::MACRO_EXPAND_MACRO_BORROWED,
        parameters: fln_rt::macro_expansion_abi_generated::MACRO_EXPAND_MACRO_PARAMETERS,
        result_type: fln_rt::macro_expansion_abi_generated::MACRO_EXPAND_MACRO_RESULT,
    },
];

pub fn row_for_name(name: &Name) -> Option<&'static MirrorRow> {
    ROWS.iter()
        .find(|row| Name::from_components(row.name.split('.')) == *name)
}

pub fn row_for_id(id: &str) -> Option<&'static MirrorRow> {
    ROWS.iter().find(|row| row.id == id)
}

/// Included in inline-cache context identity alongside the extern contract.
pub const CONTRACT: &str = concat!(
    include_str!("../../fln-rt/src/syntax_abi_generated.rs"),
    include_str!("../../fln-rt/src/macro_expansion_abi_generated.rs"),
);
