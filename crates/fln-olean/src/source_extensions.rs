//! Data-only decoding of pinned class, instance, default-instance, simp, export-alias
//! protected-declaration, auxiliary-recursor, structure, extern, implemented_by, inlining
//! and initialization journals.
//!
//! Field offsets and enum tags are extracted from the Reference declarations.
//! This grants no proof authority: declarations must pass the ordinary council
//! before a source consumer activates their metadata. Scoped instances remain
//! explicitly scoped. Other extension schemas are not interpreted here.
use crate::region::OpaqueExtensionBlock;
use crate::source_extension_format as format;
use fln_core::expr::{Expr, ExprNode, Literal};
use fln_core::name::Name;
use fln_rt::convert::{Conversion, ConvertError, MAX_WALK_BYTES, MAX_WALK_NODES};
use fln_rt::native_heap::NativeHeap;
use fln_rt::obj::Obj;
use fln_rt::region::{RegionFault, audit, materialize};
use std::collections::BTreeSet;

pub use format::{
    ALIAS_EXTENSION, APP_UNEXPANDER_EXTENSION, AUX_RECURSOR_EXTENSION, BACKWARD_DEFEQ_EXTENSION,
    CLASS_EXTENSION, COE_DECL_EXTENSION, COE_EXTENSION, COMPUTED_FIELD_EXTENSION, CONGR_EXTENSION,
    CSIMP_EXTENSION, DEFAULT_EXTENSION, DEFEQ_EXTENSION, DEPRECATED_EXTENSION,
    DEPRECATED_SYNTAX_EXTENSION, ELAB_AS_ELIM_EXTENSION, EXT_EXTENSION, EXTERN_EXTENSION,
    GRIND_DONT_CARE, GRIND_EXTENSION, GRIND_GROUND_PATTERN_ANNOTATION, IMPLEMENTED_BY_EXTENSION,
    INLINE_EXTENSION, INSTANCE_EXTENSION, MATCH_PATTERN_EXTENSION, NEVER_EXTRACT_EXTENSION,
    NO_CONFUSION_EXTENSION, NONCOMPUTABLE_EXTENSION, PP_ANONYMOUS_CONSTRUCTOR_EXTENSION,
    PP_NODOT_EXTENSION, PROJECTION_EXTENSION, PROTECTED_EXTENSION, REDUCIBILITY_EXTENSION,
    REDUCIBILITY_EXTRA_EXTENSION, SIMP_EXTENSION, STRUCTURE_EXTENSION, SYMM_EXTENSION,
    UNBOX_EXTENSION,
};
mod custom_eliminators;
mod deprecations;
mod equations;
mod matchers;
pub use custom_eliminators::{CUSTOM_ELIMINATOR_EXTENSION, CustomEliminatorEntry};
pub use deprecations::{DeprecationEntry, SyntaxDeprecationEntry};
pub use equations::EQUATION_OPTIONS_EXTENSION;
pub use matchers::{MATCHER_INFO_EXTENSION, MatcherAltParamInfo, MatcherInfoEntry};
mod exported_axioms;
pub use exported_axioms::{ExportedAxiomsEntry, exported_axioms_extension_name};
mod externs;
pub use externs::{ExternAttribute, ExternEntry};
mod grind;
pub use grind::GrindPatternEntry;
pub mod macros;
mod original_const_kinds;
pub mod parser_attributes;
pub mod parsers;
pub use original_const_kinds::{
    OriginalConstKind, OriginalConstKindEntry, original_const_kind_extension_name,
};
pub use parser_attributes::{
    ATTRIBUTE_EXTENSION, ParserAttributeEntry, decode as decode_parser_attribute_entries,
    extension_name as parser_attribute_extension_name,
};
mod simp;
pub use simp::{SimpEntry, SimpKind, SimpTheorem};

pub const NORM_CAST_UP_EXTENSION: &str = "Lean.Meta.NormCast.normCastExt.up";
pub const NORM_CAST_DOWN_EXTENSION: &str = "Lean.Meta.NormCast.normCastExt.down";
pub const NORM_CAST_SQUASH_EXTENSION: &str = "Lean.Meta.NormCast.normCastExt.squash";
pub const PUSH_CAST_EXTENSION: &str = "Lean.Meta.NormCast.pushCastExt";
pub const BITVEC_TO_NAT_EXTENSION: &str = "Lean.Elab.Tactic.Omega.bitvec_to_nat";
pub const BOOL_TO_PROP_EXTENSION: &str = "Lean.bool_to_prop";

/// The pin's module-private simp-extension identity. The registration initializer
/// in `stage0/stdlib/Lean/Meta/MethodSpecs.c` passes its `closed__4` name to
/// `registerSimpAttr`: the private module prefix, a numeric zero, then
/// `Lean.methodSpecsSimpExtension`. A dotted string would turn that zero into
/// a string component and name a different extension.
pub fn method_specs_simp_extension_name() -> Name {
    Name::num(
        Name::from_components(["_private", "Lean", "Meta", "MethodSpecs"]),
        0,
    )
    .append_core(&Name::from_components(["Lean", "methodSpecsSimpExtension"]))
}
mod no_confusion;
pub use no_confusion::{NoConfusionEntry, NoConfusionInfo};
mod projections;
pub use projections::ProjectionEntry;
mod structures;
pub use structures::{StructureEntry, StructureField, StructureParent};

/// The private extension name contains a numeric component. Parsing its display
/// spelling as a dot-separated string would produce a different Lean Name.
pub fn structure_extension_name() -> Name {
    let module = Name::from_components(format::STRUCTURE_EXTENSION_MODULE.split('.'));
    let prefix = Name::from_components([format::STRUCTURE_PRIVATE_HEADER]).append_core(&module);
    Name::num(prefix, format::STRUCTURE_EXTENSION_PRIVATE_INDEX).append_core(
        &Name::from_components(format::STRUCTURE_EXTENSION_DECLARATION.split('.')),
    )
}

/// Pin-extracted private sparse-cases tag identity, including its numeric component.
pub fn sparse_cases_on_extension_name() -> Name {
    let module = Name::from_components(format::SPARSE_CASES_ON_EXTENSION_MODULE.split('.'));
    let prefix = Name::from_components([format::STRUCTURE_PRIVATE_HEADER]).append_core(&module);
    Name::num(prefix, format::SPARSE_CASES_ON_EXTENSION_PRIVATE_INDEX).append_core(
        &Name::from_components(format::SPARSE_CASES_ON_EXTENSION_DECLARATION.split('.')),
    )
}

/// Pin-extracted private identity; the numeric component is a Lean `Name.num`.
pub fn namespace_extension_name() -> Name {
    let module = Name::from_components(format::NAMESPACE_EXTENSION_MODULE.split('.'));
    let prefix = Name::from_components([format::STRUCTURE_PRIVATE_HEADER]).append_core(&module);
    Name::num(prefix, format::NAMESPACE_EXTENSION_PRIVATE_INDEX).append_core(
        &Name::from_components(format::NAMESPACE_EXTENSION_DECLARATION.split('.')),
    )
}

/// Pin-extracted private identity; the numeric component is a Lean `Name.num`.
pub fn tagged_return_extension_name() -> Name {
    let module = Name::from_components(format::TAGGED_RETURN_EXTENSION_MODULE.split('.'));
    let prefix = Name::from_components([format::STRUCTURE_PRIVATE_HEADER]).append_core(&module);
    Name::num(prefix, format::TAGGED_RETURN_EXTENSION_PRIVATE_INDEX).append_core(
        &Name::from_components(format::TAGGED_RETURN_EXTENSION_DECLARATION.split('.')),
    )
}

/// The pin's declaration-level `meta` annotations, including its numeric
/// private-name component. These tags carry phase metadata, not executable code.
pub fn meta_extension_name() -> Name {
    let module = Name::from_components(format::META_EXTENSION_MODULE.split('.'));
    let prefix = Name::from_components([format::STRUCTURE_PRIVATE_HEADER]).append_core(&module);
    Name::num(prefix, format::META_EXTENSION_PRIVATE_INDEX).append_core(&Name::from_components(
        format::META_EXTENSION_DECLARATION.split('.'),
    ))
}

/// The compiled meta closure recorded only in the pin's private companion.
pub fn decl_meta_extension_name() -> Name {
    let module = Name::from_components(format::DECL_META_EXTENSION_MODULE.split('.'));
    let prefix = Name::from_components([format::STRUCTURE_PRIVATE_HEADER]).append_core(&module);
    Name::num(prefix, format::DECL_META_EXTENSION_PRIVATE_INDEX).append_core(
        &Name::from_components(format::DECL_META_EXTENSION_DECLARATION.split('.')),
    )
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClassEntry {
    pub name: Name,
    pub out_params: Vec<u32>,
    pub out_level_params: Vec<u32>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InstanceEntry {
    pub declaration: Name,
    pub value: Expr,
    pub priority: u32,
    /// Absolute positions in the declaration telescope, not just instance binders.
    pub synth_order: Vec<u32>,
    /// `Some` is inactive until that namespace is explicitly activated.
    pub scope: Option<Name>,
    /// The pin's discrimination-tree path for the instance's type, computed when
    /// the instance was registered (`mkInstanceKey`, vendored
    /// `src/Lean/Meta/Instances.lean`) and stored with it. The pin never stores
    /// an empty path. FrankenLean's own artifacts may, and an empty path leaves
    /// the instance out of the index, so it is never filtered.
    pub keys: Vec<DiscrTreeKey>,
}

/// One edge of a pin `DiscrTree` path (`DiscrTree.Key`, vendored
/// `src/Lean/Meta/DiscrTree/Types.lean`), in constructor order. Arities and
/// projection indices are the pin's `Nat`s, bounded here to `u32`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DiscrTreeKey {
    Star,
    Other,
    Lit(Literal),
    /// The free variable's `FVarId`, whose only field is this `Name`.
    FVar(Name, u32),
    Const(Name, u32),
    Arrow,
    /// Structure name, field index, argument count.
    Proj(Name, u32, u32),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DefaultEntry {
    pub class: Name,
    pub declaration: Name,
    pub priority: u32,
}

/// A chronological `symmExt` registration. Stored paths are selection metadata,
/// not proof authority; imported targets may belong to checked dependencies.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SymmEntry {
    pub declaration: Name,
    pub keys: Vec<DiscrTreeKey>,
    /// Scoped registrations remain dormant until their namespace is activated.
    pub scope: Option<Name>,
}

/// A chronological `extExtension` registration (`Lean.Meta.Ext.ExtTheorem`).
/// Stored paths and priorities are selection metadata, not proof authority;
/// imported targets may belong to checked dependencies.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExtEntry {
    pub declaration: Name,
    pub priority: u32,
    pub keys: Vec<DiscrTreeKey>,
    /// Scoped registrations remain dormant until their namespace is activated.
    pub scope: Option<Name>,
}

/// A chronological `congrExtension` registration (`Lean.Meta.SimpCongrTheorem`).
/// Selection metadata only, never proof authority; consumers must verify the
/// theorem and target function against the checked environment.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CongrEntry {
    pub theorem_name: Name,
    pub fun_name: Name,
    pub hypotheses_pos: Vec<u32>,
    pub priority: u32,
    /// Scoped registrations remain dormant until their namespace is activated.
    pub scope: Option<Name>,
}

/// An `export` alias: `alias` names `declaration`. The pin's `export A (x)` in
/// namespace `B` records `B.x ~> A.x` as `addAlias env a e`, the pair `(a, e)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AliasEntry {
    pub alias: Name,
    pub declaration: Name,
}

/// An `@[app_unexpander key] declaration` registration (the pin's
/// `appUnexpanderAttribute`): applications of `key` print through `declaration`, compiled
/// code this door does not run. `scope` names the namespace of a `scoped` registration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AppUnexpanderEntry {
    pub key: Name,
    pub declaration: Name,
    pub scope: Option<Name>,
}

/// The pin's `CoeFnType`, used only by coercion delaboration.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CoeFnKind {
    Coe,
    CoeFun,
    CoeSort,
}

/// A global `coeExt` registration. The source attribute and `registerCoercion`
/// both add global rows; each row can refer to an imported declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CoeEntry {
    pub declaration: Name,
    pub num_args: u32,
    pub coercee: u32,
    pub kind: CoeFnKind,
}

/// The pin's `implementedByAttr`: an explicit executable replacement. Both
/// names still need checked ownership/type validation before source activation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImplementedByEntry {
    pub declaration: Name,
    pub implementation: Name,
}

/// The pin's `Lean.Compiler.CSimp.ext` entry (`SimpleScopedEnvExtension Entry State`).
/// Both endpoints and the equality theorem still require checked validation before use.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CSimpEntry {
    pub scope: Option<Name>,
    pub from_decl_name: Name,
    pub to_decl_name: Name,
    pub thm_name: Name,
}

/// The pin's `ReducibilityStatus` (vendored `src/Lean/ReducibilityAttrs.lean`):
/// which transparency modes may unfold a definition. `ImplicitReducible`
/// unfolds at `instances` transparency and above; instances carry it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ReducibilityStatus {
    Reducible,
    Semireducible,
    Irreducible,
    ImplicitReducible,
    InstanceReducible,
}

/// One `reducibilityCore` entry: a module's own declaration and its status.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReducibilityEntry {
    pub declaration: Name,
    pub status: ReducibilityStatus,
}

/// A `reducibilityExtra` update, whose scope wrapper and order are significant.
/// Global entries override the status in the declaration's owning module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReducibilityExtraEntry {
    pub scope: Option<Name>,
    pub declaration: Name,
    pub status: ReducibilityStatus,
}

/// The pin's `InlineAttributeKind` (vendored `src/Lean/Compiler/InlineAttrs.lean`), in
/// constructor order. Only `MacroInline` changes what a program computes: the pin's compiler
/// inlines such a definition before any argument is evaluated (`macroInline`, vendored
/// `src/Lean/Compiler/LCNF/ToDecl.lean`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum InlineKind {
    Inline,
    NoInline,
    MacroInline,
    InlineIfReduce,
    AlwaysInline,
}

/// One `Lean.Compiler.inlineAttrs` entry: a module's own declaration and its kind. The pin's
/// enumeration attribute keeps one kind per declaration and exports it once.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InlineEntry {
    pub declaration: Name,
    pub kind: InlineKind,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SourceExtensions {
    /// Actual namespace registrations, including empty and re-export-only ones.
    /// These are independent of alias names and grant no declaration authority.
    pub namespaces: Vec<Name>,
    /// Declaration-level meta annotations. Decoding grants no phase authority.
    pub meta: Vec<Name>,
    /// Private compiled meta closure, separate from source-level annotations.
    pub decl_meta: Vec<Name>,
    /// Original checked declaration kinds, distinct from their exported Axiom interfaces.
    /// Decoding this compiler metadata supplies neither a body nor admission authority.
    pub original_const_kinds: Vec<OriginalConstKindEntry>,
    /// The axioms behind each exported declaration, whose proof may be left out.
    pub exported_axioms: Vec<ExportedAxiomsEntry>,
    pub classes: Vec<ClassEntry>,
    pub instances: Vec<InstanceEntry>,
    pub defaults: Vec<DefaultEntry>,
    pub simps: Vec<SimpEntry>,
    /// Named method-specification rules, kept separate from the default set.
    /// Decoding records metadata; it does not activate or admit these rules.
    pub method_specs_simps: Vec<SimpEntry>,
    /// `norm_cast` upward/elim rules (`Lean.Meta.NormCast.normCastExt.up`).
    pub norm_cast_up_simps: Vec<SimpEntry>,
    /// `norm_cast` downward rules (`Lean.Meta.NormCast.normCastExt.down`).
    pub norm_cast_down_simps: Vec<SimpEntry>,
    /// `norm_cast` squash rules (`Lean.Meta.NormCast.normCastExt.squash`).
    pub norm_cast_squash_simps: Vec<SimpEntry>,
    /// `push_cast` simp attribute rules (`Lean.Meta.NormCast.pushCastExt`).
    pub push_cast_simps: Vec<SimpEntry>,
    /// `bitvec_to_nat` simp attribute rules (`Lean.Elab.Tactic.Omega.bitvec_to_nat`).
    pub bitvec_to_nat_simps: Vec<SimpEntry>,
    /// `bool_to_prop` simp attribute rules (`Lean.bool_to_prop`).
    pub bool_to_prop_simps: Vec<SimpEntry>,
    pub aliases: Vec<AliasEntry>,
    /// `protected` declarations (the pin's `protectedExt`): each entry names one
    /// declaration its own module tagged. A name tagged twice is refused.
    pub protected: Vec<Name>,
    /// Generated auxiliary recursors (the pin's `auxRecExt`), recorded only by
    /// their owning module. A suffix alone never supplies this metadata.
    pub aux_recursors: Vec<Name>,
    /// Expected-type elaboration tags, distinct from auxiliary-recursion classification.
    pub elab_as_elim: Vec<Name>,
    /// Constructor-specific and sparse cases-on helpers, using the pin's private tag identity.
    pub sparse_cases_on: Vec<Name>,
    /// Noncomputable tags, interpreted only after checking their owning module.
    pub noncomputable: Vec<Name>,
    /// Nonrecursive inductive types carrying the pin's persistent `[unbox]` tag.
    pub unbox: Vec<Name>,
    /// Owning-module tags preventing closed-call extraction and CSE.
    pub never_extract: Vec<Name>,
    /// Owning-module coercion expansion tags, separate from coercion printer metadata.
    pub coe_decls: Vec<Name>,
    /// Owning-module extern result ABI tags, checked again during compilation.
    pub tagged_returns: Vec<Name>,
    /// Owning-module computed-field tags, awaiting checked definition validation.
    pub computed_fields: Vec<Name>,
    /// Definitions marked for pattern expansion, still awaiting checked ownership
    /// and visible-body validation before a source consumer can unfold them.
    pub match_patterns: Vec<Name>,
    /// Global/scoped symmetry registrations, including repeated rows, in source order.
    pub symms: Vec<SymmEntry>,
    /// Global/scoped extensionality registrations, including repeated rows, in source order.
    pub exts: Vec<ExtEntry>,
    /// Global/scoped `simp` congruence registrations, including repeated rows, in source order.
    pub congrs: Vec<CongrEntry>,
    /// Global/scoped custom `cases`/`induction` eliminator registrations, in source order.
    pub custom_eliminators: Vec<CustomEliminatorEntry>,
    /// One slot per physical grind journal row, in module order. Unsupported
    /// variants, inferred patterns, scopes and constraints remain `None` so
    /// callers can retain exact module windows without activating those effects.
    pub grind_patterns: Vec<Option<GrindPatternEntry>>,
    /// Number of deferred grind rows. Their extension also stays uninterpreted.
    pub grind_deferred: usize,
    /// The pin's defeq attribute tags, not evidence that an equation is true.
    /// Source activation must bind names to their checked owning module; each
    /// use still requires conversion and ordinary proof checking.
    pub defeq: Vec<Name>,
    /// Legacy-only tags remain distinct: default dsimp must not activate them.
    pub backward_defeq: Vec<Name>,
    /// Structure fields and extends-clause metadata, still awaiting checked
    /// constructor/projection validation by the source importer.
    pub structures: Vec<StructureEntry>,
    /// Untrusted generated projection descriptors; constructor/body validation
    /// remains the source consumer's responsibility.
    pub projections: Vec<ProjectionEntry>,
    /// Untrusted compiler annotations. Decoding never grants generator membership.
    pub no_confusion: Vec<NoConfusionEntry>,
    /// Reducibility statuses (the pin's `reducibilityCore`), in journal order.
    pub reducibility: Vec<ReducibilityEntry>,
    /// Chronological extra updates, kept separate from the per-module core map.
    pub reducibility_extra: Vec<ReducibilityExtraEntry>,
    /// Explicit extern bindings. Consumers must validate their declarations and
    /// selected backend/symbol before granting executable authority.
    pub externs: Vec<ExternAttribute>,
    /// Executable replacements, separate from the declarations' logical bodies.
    pub implemented_by: Vec<ImplementedByEntry>,
    /// Compiler simplification theorems (`Lean.Compiler.CSimp.ext`), in journal order.
    pub csimps: Vec<CSimpEntry>,
    /// Inlining attributes (the pin's `inlineAttrs`), in journal order. A name appears once.
    pub inline: Vec<InlineEntry>,
    /// Ordered initialization journals. A named initializer replaces a stored
    /// body at runtime; an anonymous parameter denotes a standalone IO action.
    pub initializers: crate::initializers::InitJournals,
    /// Plain `@[pp_using_anonymous_constructor]` tags; tagged structures print as `⟨…⟩`.
    pub pp_anonymous_constructor: Vec<Name>,
    /// Functions tagged `@[pp_nodot]`, never printed with field notation.
    pub pp_nodot: Vec<Name>,
    /// `@[app_unexpander]` registrations, in journal order.
    pub app_unexpanders: Vec<AppUnexpanderEntry>,
    /// Chronological coercion printing metadata, retaining repeated updates.
    pub coercions: Vec<CoeEntry>,
    /// `@[deprecated]` registrations (the pin's `deprecatedAttr`), in journal order.
    pub deprecations: Vec<DeprecationEntry>,
    /// Ordered syntax linter entries, including repeated kinds.
    pub syntax_deprecations: Vec<SyntaxDeprecationEntry>,
    /// Sparse, per-declaration options for lazy equation theorem generation.
    pub equation_options: Vec<(Name, fln_core::options::EquationOptions)>,
    /// Matcher structure metadata (`Lean.Meta.Match.Extension.extension`), in journal order.
    pub matcher_infos: Vec<MatcherInfoEntry>,
    /// Nonempty foreign extensions whose semantics this decoder does not serve.
    pub uninterpreted: Vec<Name>,
}

#[derive(Debug, Clone, Copy)]
pub struct DecodeLimits {
    pub max_bytes: usize,
    pub max_objects: u64,
    /// Cumulative journal rows, extern/grind list cells, and structure array cells.
    pub max_entries: usize,
    pub max_indices: usize,
    /// Cumulative instance/simp `DiscrTree` keys and grind symbols across the batch.
    pub max_keys: usize,
    /// Cumulative conversion node visits and copied string/numeral bytes across
    /// every batch. Each row is projected in its own conversion scope, one
    /// membrane crossing, which `fln_rt::convert` caps at its own ceiling.
    pub max_walk_nodes: usize,
    pub max_walk_bytes: usize,
}
impl Default for DecodeLimits {
    fn default() -> Self {
        Self {
            max_bytes: 64 * 1024 * 1024,
            max_objects: 1_000_000,
            max_entries: 65_536,
            max_indices: 65_536,
            max_keys: 1 << 20,
            // One shared scope's ceilings, the whole allowance before rows
            // were scoped separately.
            max_walk_nodes: MAX_WALK_NODES,
            max_walk_bytes: MAX_WALK_BYTES,
        }
    }
}

#[derive(Debug)]
pub enum DecodeError {
    Limit { resource: &'static str },
    Shape { detail: &'static str },
    Region(RegionFault),
    Conversion(ConvertError),
}
impl std::fmt::Display for DecodeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "source extension decode: {self:?}")
    }
}
impl std::error::Error for DecodeError {}
impl DecodeError {
    pub fn is_resource(&self) -> bool {
        matches!(
            self,
            Self::Limit { .. }
                | Self::Conversion(ConvertError::NodeBudgetExhausted { .. })
                | Self::Conversion(ConvertError::ByteBudgetExhausted { .. })
                | Self::Conversion(ConvertError::NativeOverflow { .. })
        )
    }
}
fn shape(detail: &'static str) -> DecodeError {
    DecodeError::Shape { detail }
}
fn limit(resource: &'static str) -> DecodeError {
    DecodeError::Limit { resource }
}
fn constructor(obj: &Obj, tag: u8, pointers: usize) -> Result<(), DecodeError> {
    if obj.is_scalar()
        || obj.obj_tag() != usize::from(tag)
        || usize::from(obj.header().other) != pointers
    {
        return Err(shape("unexpected constructor or object-field count"));
    }
    Ok(())
}
fn field(obj: &Obj, index: usize) -> Result<Obj, DecodeError> {
    obj.try_ctor_child(index)
        .ok_or_else(|| shape("missing constructor field"))
}
fn natural(obj: &Obj) -> Result<u32, DecodeError> {
    if obj.is_scalar() {
        return u32::try_from(obj.unbox()).map_err(|_| limit("natural number exceeds u32"));
    }
    let Some((_, sign, limbs)) = obj.try_mpz_view() else {
        return Err(shape("expected a Nat payload"));
    };
    if sign < 0 {
        return Err(shape("negative Nat payload"));
    }
    match limbs {
        [] => Ok(0),
        [value] => u32::try_from(*value).map_err(|_| limit("natural number exceeds u32")),
        _ => Err(limit("natural number exceeds u32")),
    }
}
fn array_length(obj: &Obj) -> Result<usize, DecodeError> {
    obj.try_array_view()
        .map(|(size, _)| size)
        .ok_or_else(|| shape("expected an Array"))
}

/// What remains of a decoder's batch-spanning conversion allowance.
#[derive(Clone, Copy)]
struct WalkLeft {
    nodes: usize,
    bytes: usize,
}
impl WalkLeft {
    fn new(limits: DecodeLimits) -> Self {
        Self {
            nodes: limits.max_walk_nodes,
            bytes: limits.max_walk_bytes,
        }
    }

    fn scope(self) -> Conversion {
        Conversion::with_budgets(self.nodes, self.bytes)
    }

    /// Charge a row's finished scope and open the next row's within what is left.
    fn next_scope(&mut self, finished: &mut Conversion) {
        // A refusing scope may count one visit or copy past its budget; the
        // refusal poisons the decoder, so saturating here loses nothing.
        self.nodes = self.nodes.saturating_sub(finished.nodes());
        self.bytes = self.bytes.saturating_sub(finished.bytes());
        *finished = self.scope();
    }

    fn record(self, limits: &mut DecodeLimits) {
        limits.max_walk_nodes = self.nodes;
        limits.max_walk_bytes = self.bytes;
    }
}

struct Reader {
    conversion: Conversion,
    walk: WalkLeft,
    indices_left: usize,
    keys_left: usize,
}
impl Reader {
    fn new(limits: DecodeLimits) -> Self {
        let walk = WalkLeft::new(limits);
        Self {
            conversion: walk.scope(),
            walk,
            indices_left: limits.max_indices,
            keys_left: limits.max_keys,
        }
    }

    /// Charge the previous row's conversion and open this row's.
    fn next_row(&mut self) {
        self.walk.next_scope(&mut self.conversion);
    }

    fn name(&mut self, obj: &Obj) -> Result<Name, DecodeError> {
        let name = self
            .conversion
            .project_name(obj)
            .map_err(DecodeError::Conversion)?;
        if name.is_anonymous() {
            return Err(shape("anonymous class, instance or scope name"));
        }
        Ok(name)
    }
    fn indices(&mut self, obj: &Obj) -> Result<Vec<u32>, DecodeError> {
        let size = array_length(obj)?;
        self.indices_left = self
            .indices_left
            .checked_sub(size)
            .ok_or_else(|| limit("index cells"))?;
        let mut seen = BTreeSet::new();
        let mut out = Vec::with_capacity(size);
        for index in 0..size {
            let value = natural(&obj.array_child(index))?;
            if !seen.insert(value) {
                return Err(shape("duplicate parameter or synthesis-order index"));
            }
            out.push(value);
        }
        Ok(out)
    }
    /// Instance and simp keys. A field-less key is a boxed scalar carrying its
    /// constructor index; every other key is a constructor object with that tag.
    fn keys(&mut self, obj: &Obj) -> Result<Vec<DiscrTreeKey>, DecodeError> {
        let size = array_length(obj)?;
        self.keys_left = self
            .keys_left
            .checked_sub(size)
            .ok_or_else(|| limit("discrimination keys"))?;
        let mut out = Vec::with_capacity(size);
        for index in 0..size {
            out.push(self.key(&obj.array_child(index))?);
        }
        Ok(out)
    }
    fn key(&mut self, obj: &Obj) -> Result<DiscrTreeKey, DecodeError> {
        if obj.is_scalar() {
            return match u8::try_from(obj.unbox()) {
                Ok(format::KEY_STAR) => Ok(DiscrTreeKey::Star),
                Ok(format::KEY_OTHER) => Ok(DiscrTreeKey::Other),
                Ok(format::KEY_ARROW) => Ok(DiscrTreeKey::Arrow),
                _ => Err(shape("unknown field-less DiscrTree key")),
            };
        }
        let tag = u8::try_from(obj.obj_tag()).map_err(|_| shape("unknown DiscrTree key"))?;
        match tag {
            format::KEY_LIT => {
                constructor(obj, tag, format::KEY_LIT_POINTERS)?;
                let literal = self
                    .conversion
                    .project_literal(&field(obj, 0)?)
                    .map_err(DecodeError::Conversion)?;
                Ok(DiscrTreeKey::Lit(literal))
            }
            format::KEY_FVAR => {
                constructor(obj, tag, format::KEY_FVAR_POINTERS)?;
                Ok(DiscrTreeKey::FVar(
                    self.name(&field(obj, 0)?)?,
                    natural(&field(obj, 1)?)?,
                ))
            }
            format::KEY_CONST => {
                constructor(obj, tag, format::KEY_CONST_POINTERS)?;
                Ok(DiscrTreeKey::Const(
                    self.name(&field(obj, 0)?)?,
                    natural(&field(obj, 1)?)?,
                ))
            }
            format::KEY_PROJ => {
                constructor(obj, tag, format::KEY_PROJ_POINTERS)?;
                Ok(DiscrTreeKey::Proj(
                    self.name(&field(obj, 0)?)?,
                    natural(&field(obj, 1)?)?,
                    natural(&field(obj, 2)?)?,
                ))
            }
            _ => Err(shape("unknown DiscrTree key")),
        }
    }
    fn class(&mut self, obj: &Obj) -> Result<ClassEntry, DecodeError> {
        constructor(obj, 0, format::CLASS_POINTERS)?;
        Ok(ClassEntry {
            name: self.name(&field(obj, format::CLASS_NAME)?)?,
            out_params: self.indices(&field(obj, format::CLASS_OUT_PARAMS)?)?,
            out_level_params: self.indices(&field(obj, format::CLASS_OUT_LEVEL_PARAMS)?)?,
        })
    }
    fn instance(&mut self, obj: &Obj) -> Result<InstanceEntry, DecodeError> {
        if obj.is_scalar() {
            return Err(shape("instance entry lacks its scope wrapper"));
        }
        let (scope, entry) = match obj.obj_tag() as u8 {
            format::SCOPE_GLOBAL => {
                constructor(obj, format::SCOPE_GLOBAL, 1)?;
                (None, field(obj, 0)?)
            }
            format::SCOPE_SCOPED => {
                constructor(obj, format::SCOPE_SCOPED, 2)?;
                (Some(self.name(&field(obj, 0)?)?), field(obj, 1)?)
            }
            _ => return Err(shape("unknown instance scope tag")),
        };
        constructor(&entry, 0, format::INSTANCE_POINTERS)?;
        let attribute = entry
            .try_ctor_scalar_u64(format::INSTANCE_POINTERS * 8 + format::INSTANCE_ATTR_KIND_SCALAR)
            .ok_or_else(|| shape("missing instance attribute kind"))? as u8;
        let expected = if scope.is_some() {
            format::ATTRIBUTE_SCOPED
        } else {
            format::ATTRIBUTE_GLOBAL
        };
        if attribute != expected {
            return Err(shape(
                "persistent instance scope and attribute kind disagree",
            ));
        }
        let global = field(&entry, format::INSTANCE_GLOBAL_NAME_OPTION)?;
        constructor(&global, 1, 1)?;
        let declaration = self.name(&field(&global, 0)?)?;
        let mut heap = NativeHeap::new();
        let value = self
            .conversion
            .project_expr(&mut heap, &field(&entry, format::INSTANCE_VAL)?)
            .map_err(DecodeError::Conversion)?;
        let value = heap
            .get(value)
            .map_err(|_| shape("projected instance expression is missing"))?
            .clone();
        if !matches!(value.node(), ExprNode::Const { name, .. } if name == &declaration)
            || value.has_level_mvar()
        {
            return Err(shape("global instance value does not name its declaration"));
        }
        Ok(InstanceEntry {
            declaration,
            value,
            priority: natural(&field(&entry, format::INSTANCE_PRIORITY)?)?,
            synth_order: self.indices(&field(&entry, format::INSTANCE_SYNTH_ORDER)?)?,
            scope,
            keys: self.keys(&field(&entry, format::INSTANCE_KEYS)?)?,
        })
    }
    fn symm(&mut self, obj: &Obj) -> Result<SymmEntry, DecodeError> {
        if obj.is_scalar() {
            return Err(shape("symmetry entry lacks its scope wrapper"));
        }
        let (scope, entry) = match obj.obj_tag() as u8 {
            format::SCOPE_GLOBAL => {
                constructor(obj, format::SCOPE_GLOBAL, 1)?;
                (None, field(obj, 0)?)
            }
            format::SCOPE_SCOPED => {
                constructor(obj, format::SCOPE_SCOPED, 2)?;
                (Some(self.name(&field(obj, 0)?)?), field(obj, 1)?)
            }
            _ => return Err(shape("unknown symmetry scope tag")),
        };
        constructor(&entry, 0, format::PROD_POINTERS)?;
        Ok(SymmEntry {
            declaration: self.name(&field(&entry, format::PROD_FST)?)?,
            keys: self.keys(&field(&entry, format::PROD_SND)?)?,
            scope,
        })
    }
    fn ext(&mut self, obj: &Obj) -> Result<ExtEntry, DecodeError> {
        if obj.is_scalar() {
            return Err(shape("extensionality entry lacks its scope wrapper"));
        }
        let (scope, entry) = match obj.obj_tag() as u8 {
            format::SCOPE_GLOBAL => {
                constructor(obj, format::SCOPE_GLOBAL, 1)?;
                (None, field(obj, 0)?)
            }
            format::SCOPE_SCOPED => {
                constructor(obj, format::SCOPE_SCOPED, 2)?;
                (Some(self.name(&field(obj, 0)?)?), field(obj, 1)?)
            }
            _ => return Err(shape("unknown extensionality scope tag")),
        };
        constructor(&entry, 0, format::EXT_POINTERS)?;
        Ok(ExtEntry {
            declaration: self.name(&field(&entry, format::EXT_DECL_NAME)?)?,
            priority: natural(&field(&entry, format::EXT_PRIORITY)?)?,
            keys: self.keys(&field(&entry, format::EXT_KEYS)?)?,
            scope,
        })
    }
    fn congr(&mut self, obj: &Obj) -> Result<CongrEntry, DecodeError> {
        if obj.is_scalar() {
            return Err(shape("congruence entry lacks its scope wrapper"));
        }
        let (scope, entry) = match obj.obj_tag() as u8 {
            format::SCOPE_GLOBAL => {
                constructor(obj, format::SCOPE_GLOBAL, 1)?;
                (None, field(obj, 0)?)
            }
            format::SCOPE_SCOPED => {
                constructor(obj, format::SCOPE_SCOPED, 2)?;
                (Some(self.name(&field(obj, 0)?)?), field(obj, 1)?)
            }
            _ => return Err(shape("unknown congruence scope tag")),
        };
        constructor(&entry, 0, format::CONGR_POINTERS)?;
        Ok(CongrEntry {
            theorem_name: self.name(&field(&entry, format::CONGR_THEOREM_NAME)?)?,
            fun_name: self.name(&field(&entry, format::CONGR_FUN_NAME)?)?,
            hypotheses_pos: self.indices(&field(&entry, format::CONGR_HYPOTHESES_POS)?)?,
            priority: natural(&field(&entry, format::CONGR_PRIORITY)?)?,
            scope,
        })
    }
    /// `Name × InlineAttributeKind`, the same Prod as a reducibility entry.
    fn inline(&mut self, obj: &Obj) -> Result<InlineEntry, DecodeError> {
        constructor(obj, 0, format::PROD_POINTERS)?;
        let kind = field(obj, format::PROD_SND)?;
        if !kind.is_scalar() {
            return Err(shape("inline attribute kind is not an enumeration value"));
        }
        let kind = match kind.unbox() {
            format::INLINE_INLINE => InlineKind::Inline,
            format::INLINE_NOINLINE => InlineKind::NoInline,
            format::INLINE_MACRO_INLINE => InlineKind::MacroInline,
            format::INLINE_INLINE_IF_REDUCE => InlineKind::InlineIfReduce,
            format::INLINE_ALWAYS_INLINE => InlineKind::AlwaysInline,
            _ => return Err(shape("unknown inline attribute kind")),
        };
        Ok(InlineEntry {
            declaration: self.name(&field(obj, format::PROD_FST)?)?,
            kind,
        })
    }
    fn reducibility(&mut self, obj: &Obj) -> Result<ReducibilityEntry, DecodeError> {
        constructor(obj, 0, format::PROD_POINTERS)?;
        let status = field(obj, format::PROD_SND)?;
        if !status.is_scalar() {
            return Err(shape("reducibility status is not an enumeration value"));
        }
        let status = match status.unbox() {
            format::REDUCIBILITY_REDUCIBLE => ReducibilityStatus::Reducible,
            format::REDUCIBILITY_SEMIREDUCIBLE => ReducibilityStatus::Semireducible,
            format::REDUCIBILITY_IRREDUCIBLE => ReducibilityStatus::Irreducible,
            format::REDUCIBILITY_IMPLICIT_REDUCIBLE => ReducibilityStatus::ImplicitReducible,
            format::REDUCIBILITY_INSTANCE_REDUCIBLE => ReducibilityStatus::InstanceReducible,
            _ => return Err(shape("unknown reducibility status")),
        };
        Ok(ReducibilityEntry {
            declaration: self.name(&field(obj, format::PROD_FST)?)?,
            status,
        })
    }
    fn reducibility_extra(&mut self, obj: &Obj) -> Result<ReducibilityExtraEntry, DecodeError> {
        if obj.is_scalar() {
            return Err(shape("reducibility extra entry lacks its scope wrapper"));
        }
        let (scope, entry) = match obj.obj_tag() as u8 {
            format::SCOPE_GLOBAL => {
                constructor(obj, format::SCOPE_GLOBAL, 1)?;
                (None, field(obj, 0)?)
            }
            format::SCOPE_SCOPED => {
                constructor(obj, format::SCOPE_SCOPED, 2)?;
                (Some(self.name(&field(obj, 0)?)?), field(obj, 1)?)
            }
            _ => return Err(shape("unknown reducibility extra scope tag")),
        };
        let row = self.reducibility(&entry)?;
        Ok(ReducibilityExtraEntry {
            scope,
            declaration: row.declaration,
            status: row.status,
        })
    }
    /// A scope-wrapped `KeyedDeclsAttribute.OLeanEntry` (the same `ScopedEnvExtension.Entry`
    /// wrapper as an instance's).
    fn app_unexpander(&mut self, obj: &Obj) -> Result<AppUnexpanderEntry, DecodeError> {
        if obj.is_scalar() {
            return Err(shape("unexpander entry lacks its scope wrapper"));
        }
        let (scope, entry) = match obj.obj_tag() as u8 {
            format::SCOPE_GLOBAL => {
                constructor(obj, format::SCOPE_GLOBAL, 1)?;
                (None, field(obj, 0)?)
            }
            format::SCOPE_SCOPED => {
                constructor(obj, format::SCOPE_SCOPED, 2)?;
                (Some(self.name(&field(obj, 0)?)?), field(obj, 1)?)
            }
            _ => return Err(shape("unknown unexpander scope tag")),
        };
        constructor(&entry, 0, format::KEYED_ENTRY_POINTERS)?;
        let key = self.name(&field(&entry, format::KEYED_ENTRY_KEY)?)?;
        let declaration = self.name(&field(&entry, format::KEYED_ENTRY_DECL_NAME)?)?;
        if key.is_anonymous() || declaration.is_anonymous() {
            return Err(shape("anonymous unexpander key or declaration"));
        }
        Ok(AppUnexpanderEntry {
            key,
            declaration,
            scope,
        })
    }
    fn alias(&mut self, obj: &Obj) -> Result<AliasEntry, DecodeError> {
        constructor(obj, 0, format::PROD_POINTERS)?;
        Ok(AliasEntry {
            alias: self.name(&field(obj, format::PROD_FST)?)?,
            declaration: self.name(&field(obj, format::PROD_SND)?)?,
        })
    }

    fn csimp(&mut self, obj: &Obj) -> Result<CSimpEntry, DecodeError> {
        if obj.is_scalar() {
            return Err(shape("csimp entry lacks its scope wrapper"));
        }
        let (scope, entry) = match obj.obj_tag() as u8 {
            format::SCOPE_GLOBAL => {
                constructor(obj, format::SCOPE_GLOBAL, 1)?;
                (None, field(obj, 0)?)
            }
            format::SCOPE_SCOPED => {
                constructor(obj, format::SCOPE_SCOPED, 2)?;
                (Some(self.name(&field(obj, 0)?)?), field(obj, 1)?)
            }
            _ => return Err(shape("unknown csimp scope tag")),
        };
        constructor(&entry, 0, format::CSIMP_POINTERS)?;
        let from_decl_name = self.name(&field(&entry, format::CSIMP_FROM_DECL_NAME)?)?;
        let to_decl_name = self.name(&field(&entry, format::CSIMP_TO_DECL_NAME)?)?;
        let thm_name = self.name(&field(&entry, format::CSIMP_THM_NAME)?)?;
        if from_decl_name.is_anonymous() || to_decl_name.is_anonymous() || thm_name.is_anonymous() {
            return Err(shape("anonymous csimp declaration or theorem"));
        }
        Ok(CSimpEntry {
            scope,
            from_decl_name,
            to_decl_name,
            thm_name,
        })
    }

    fn coercion(&mut self, obj: &Obj) -> Result<CoeEntry, DecodeError> {
        constructor(obj, format::SCOPE_GLOBAL, 1)?;
        let entry = field(obj, 0)?;
        constructor(&entry, 0, format::PROD_POINTERS)?;
        let declaration = self.name(&field(&entry, format::PROD_FST)?)?;
        let info = field(&entry, format::PROD_SND)?;
        constructor(&info, 0, format::COE_FN_POINTERS)?;
        let num_args = natural(&field(&info, format::COE_FN_NUM_ARGS)?)?;
        let coercee = natural(&field(&info, format::COE_FN_COERCEE)?)?;
        if coercee >= num_args {
            return Err(shape("coercion argument index is outside its application"));
        }
        let kind = info
            .try_ctor_scalar_u64(format::COE_FN_POINTERS * 8 + format::COE_FN_TYPE_SCALAR)
            .ok_or_else(|| shape("missing coercion function type"))? as u8;
        let kind = match kind {
            format::COE_FN_COE => CoeFnKind::Coe,
            format::COE_FN_COE_FUN => CoeFnKind::CoeFun,
            format::COE_FN_COE_SORT => CoeFnKind::CoeSort,
            _ => return Err(shape("unknown coercion function type")),
        };
        Ok(CoeEntry {
            declaration,
            num_args,
            coercee,
            kind,
        })
    }
    fn default_instance(&mut self, obj: &Obj) -> Result<DefaultEntry, DecodeError> {
        constructor(obj, 0, format::DEFAULT_POINTERS)?;
        Ok(DefaultEntry {
            class: self.name(&field(obj, format::DEFAULT_CLASS_NAME)?)?,
            declaration: self.name(&field(obj, format::DEFAULT_INSTANCE_NAME)?)?,
            priority: natural(&field(obj, format::DEFAULT_PRIORITY)?)?,
        })
    }
}

/// Decode a complete batch, keeping journal order. Cumulative bounds are
/// checked before materialization; a malformed selected entry exposes no prefix.
/// Unknown nonempty extension names are reported, never guessed to be understood.
pub fn decode(
    blocks: &[OpaqueExtensionBlock],
    limits: DecodeLimits,
) -> Result<SourceExtensions, DecodeError> {
    Decoder::new(limits).decode(blocks)
}

/// Incremental batches share all explicit allowances, including the conversion
/// walk allowance each row's scope is charged to. A refused batch poisons this
/// decoder; no later batch can
/// continue from a partially projected journal. Resource exhaustion remains a
/// resource outcome even if a caller attempts to reuse the poisoned decoder.
pub struct Decoder {
    remaining: DecodeLimits,
    reader: Reader,
    refusal: Option<Refusal>,
}

#[derive(Clone, Copy)]
enum Refusal {
    Resource,
    Malformed,
}

impl Decoder {
    pub fn new(limits: DecodeLimits) -> Self {
        Self {
            remaining: limits,
            reader: Reader::new(limits),
            refusal: None,
        }
    }

    pub fn remaining_limits(&self) -> DecodeLimits {
        self.remaining
    }

    pub fn decode(
        &mut self,
        blocks: &[OpaqueExtensionBlock],
    ) -> Result<SourceExtensions, DecodeError> {
        if let Some(refusal) = self.refusal {
            return Err(match refusal {
                Refusal::Resource => limit("source-extension decoder after resource exhaustion"),
                Refusal::Malformed => shape("source-extension decoder reused after refusal"),
            });
        }
        match decode_batch(blocks, self.remaining, &mut self.reader) {
            Ok((decoded, remaining)) => {
                self.remaining = remaining;
                Ok(decoded)
            }
            Err(error) => {
                self.refusal = Some(if error.is_resource() {
                    Refusal::Resource
                } else {
                    Refusal::Malformed
                });
                Err(error)
            }
        }
    }
}

fn decode_batch(
    blocks: &[OpaqueExtensionBlock],
    limits: DecodeLimits,
    reader: &mut Reader,
) -> Result<(SourceExtensions, DecodeLimits), DecodeError> {
    let name = |s: &str| Name::from_components(s.split('.'));
    let selected = [
        name(format::CLASS_EXTENSION),
        name(format::INSTANCE_EXTENSION),
        name(format::DEFAULT_EXTENSION),
        name(format::SIMP_EXTENSION),
        name(format::ALIAS_EXTENSION),
        name(format::PROTECTED_EXTENSION),
        name(format::REDUCIBILITY_EXTENSION),
        name(format::EXTERN_EXTENSION),
        name(format::IMPLEMENTED_BY_EXTENSION),
        name(format::AUX_RECURSOR_EXTENSION),
        name(crate::initializers::REGULAR_INIT_EXTENSION),
        name(crate::initializers::BUILTIN_INIT_EXTENSION),
        structure_extension_name(),
        name(format::NONCOMPUTABLE_EXTENSION),
        name(format::DEFEQ_EXTENSION),
        name(format::BACKWARD_DEFEQ_EXTENSION),
        name(format::PP_ANONYMOUS_CONSTRUCTOR_EXTENSION),
        name(format::PP_NODOT_EXTENSION),
        name(format::APP_UNEXPANDER_EXTENSION),
        name(format::INLINE_EXTENSION),
        namespace_extension_name(),
        name(format::DEPRECATED_EXTENSION),
        name(format::REDUCIBILITY_EXTRA_EXTENSION),
        name(format::UNBOX_EXTENSION),
        name(format::MATCH_PATTERN_EXTENSION),
        name(format::SYMM_EXTENSION),
        name(format::ELAB_AS_ELIM_EXTENSION),
        sparse_cases_on_extension_name(),
        name(format::COE_EXTENSION),
        name(format::GRIND_EXTENSION),
        name(format::NEVER_EXTRACT_EXTENSION),
        name(format::COMPUTED_FIELD_EXTENSION),
        name(format::PROJECTION_EXTENSION),
        method_specs_simp_extension_name(),
        name(format::COE_DECL_EXTENSION),
        meta_extension_name(),
        decl_meta_extension_name(),
        tagged_return_extension_name(),
        original_const_kind_extension_name(),
        name(EQUATION_OPTIONS_EXTENSION),
        name(MATCHER_INFO_EXTENSION),
        name(CUSTOM_ELIMINATOR_EXTENSION),
        name(NO_CONFUSION_EXTENSION),
        name(format::EXT_EXTENSION),
        name(format::CONGR_EXTENSION),
        name(NORM_CAST_UP_EXTENSION),
        name(NORM_CAST_DOWN_EXTENSION),
        name(NORM_CAST_SQUASH_EXTENSION),
        name(PUSH_CAST_EXTENSION),
        name(format::DEPRECATED_SYNTAX_EXTENSION),
        name(format::CSIMP_EXTENSION),
        name(BITVEC_TO_NAT_EXTENSION),
        name(BOOL_TO_PROP_EXTENSION),
        exported_axioms_extension_name(),
    ];
    let mut seen = BTreeSet::new();
    let mut bytes_left = limits.max_bytes;
    let mut entries_left = limits.max_entries;
    let mut objects_left = limits.max_objects;
    let mut out = SourceExtensions::default();
    let mut protected = BTreeSet::new();
    let mut aux_recursors = BTreeSet::new();
    let mut elab_as_elim = BTreeSet::new();
    let mut sparse_cases_on = BTreeSet::new();
    let mut noncomputable = BTreeSet::new();
    let mut unbox = BTreeSet::new();
    let mut never_extract = BTreeSet::new();
    let mut coe_decls = BTreeSet::new();
    let mut tagged_returns = BTreeSet::new();
    let mut computed_fields = BTreeSet::new();
    let mut match_patterns = BTreeSet::new();
    let mut defeq = BTreeSet::new();
    let mut backward_defeq = BTreeSet::new();
    let mut pp_anonymous_constructor = BTreeSet::new();
    let mut pp_nodot = BTreeSet::new();
    let mut structures = BTreeSet::new();
    let mut previous_projection: Option<Name> = None;
    let mut previous_no_confusion: Option<Name> = None;
    let mut inline = BTreeSet::new();
    let mut equation_declarations = BTreeSet::new();
    let mut matcher_declarations = BTreeSet::new();
    let mut deprecated = BTreeSet::new();
    let mut meta = BTreeSet::new();
    let mut decl_meta = BTreeSet::new();
    let mut previous_original_const_kind: Option<Name> = None;
    let mut previous_exported_axioms: Option<Name> = None;
    for block in blocks {
        if !seen.insert(block.name.clone()) {
            return Err(shape("duplicate extension block"));
        }
        let Some(kind) = selected.iter().position(|name| name == &block.name) else {
            if !block.entries.is_empty() {
                out.uninterpreted.push(block.name.clone());
            }
            continue;
        };
        entries_left = entries_left
            .checked_sub(block.entries.len())
            .ok_or_else(|| limit("entries"))?;
        let mut grind_deferred = false;
        for payload in &block.entries {
            reader.next_row();
            bytes_left = bytes_left
                .checked_sub(payload.len())
                .ok_or_else(|| limit("payload bytes"))?;
            let report = audit(payload, 0).map_err(DecodeError::Region)?;
            objects_left = objects_left
                .checked_sub(report.objects)
                .ok_or_else(|| limit("objects"))?;
            let obj = materialize(payload, 0).map_err(DecodeError::Region)?;
            match kind {
                0 => out.classes.push(reader.class(&obj)?),
                1 => out.instances.push(reader.instance(&obj)?),
                2 => out.defaults.push(reader.default_instance(&obj)?),
                3 => out.simps.push(reader.simp(&obj)?),
                4 => out.aliases.push(reader.alias(&obj)?),
                5 => {
                    // The pin tags a declaration only in the module that declares
                    // it (`TagDeclarationExtension.tag`), so a repeat is malformed.
                    let declaration = reader.name(&obj)?;
                    if !protected.insert(declaration.clone()) {
                        return Err(shape("protected declaration tagged twice"));
                    }
                    out.protected.push(declaration);
                }
                6 => out.reducibility.push(reader.reducibility(&obj)?),
                7 => out
                    .externs
                    .push(reader.extern_attribute(&obj, &mut entries_left)?),
                8 => {
                    // ParametricAttribute Name exports Name × Name, the same
                    // extracted Prod shape as aliases, in declaration/target order.
                    let pair = reader.alias(&obj)?;
                    out.implemented_by.push(ImplementedByEntry {
                        declaration: pair.alias,
                        implementation: pair.declaration,
                    });
                }
                9 => {
                    let declaration = reader.name(&obj)?;
                    if !aux_recursors.insert(declaration.clone()) {
                        return Err(shape("auxiliary recursor tagged twice"));
                    }
                    out.aux_recursors.push(declaration);
                }
                10 => out
                    .initializers
                    .regular
                    .push(crate::initializers::project_entry(
                        &mut reader.conversion,
                        &obj,
                    )?),
                11 => out
                    .initializers
                    .builtin
                    .push(crate::initializers::project_entry(
                        &mut reader.conversion,
                        &obj,
                    )?),
                12 => {
                    let row = reader.structure(&obj, &mut entries_left)?;
                    if !structures.insert(row.name.clone()) {
                        return Err(shape("structure metadata registered twice"));
                    }
                    out.structures.push(row);
                }
                13 => {
                    let declaration = reader.name(&obj)?;
                    if declaration.is_anonymous() || !noncomputable.insert(declaration.clone()) {
                        return Err(shape("anonymous or repeated noncomputable declaration"));
                    }
                    out.noncomputable.push(declaration);
                }
                14 | 15 => {
                    let declaration = reader.name(&obj)?;
                    let (seen, names) = if kind == 14 {
                        (&mut defeq, &mut out.defeq)
                    } else {
                        (&mut backward_defeq, &mut out.backward_defeq)
                    };
                    if declaration.is_anonymous() || !seen.insert(declaration.clone()) {
                        return Err(shape("anonymous or repeated definitional-equality tag"));
                    }
                    names.push(declaration);
                }
                16 | 17 => {
                    let declaration = reader.name(&obj)?;
                    let (seen, names) = if kind == 16 {
                        (
                            &mut pp_anonymous_constructor,
                            &mut out.pp_anonymous_constructor,
                        )
                    } else {
                        (&mut pp_nodot, &mut out.pp_nodot)
                    };
                    if declaration.is_anonymous() || !seen.insert(declaration.clone()) {
                        return Err(shape("anonymous or repeated delaborator tag"));
                    }
                    names.push(declaration);
                }
                18 => out.app_unexpanders.push(reader.app_unexpander(&obj)?),
                19 => {
                    // An enumeration attribute's NameMap exports each declaration once.
                    let row = reader.inline(&obj)?;
                    if !inline.insert(row.declaration.clone()) {
                        return Err(shape("inline attribute recorded twice"));
                    }
                    out.inline.push(row);
                }
                20 => {
                    // Unlike declaration names, Name.anonymous is a valid
                    // namespace: the pin registers the root namespace too.
                    let namespace = reader
                        .conversion
                        .project_name(&obj)
                        .map_err(DecodeError::Conversion)?;
                    // Several modules may register the same namespace. Keep
                    // module windows intact; activation performs set lookup.
                    out.namespaces.push(namespace);
                }
                21 => {
                    // `ParametricAttribute.setParam` refuses a second parameter for a
                    // declaration, so a repeat is malformed.
                    let entry = reader.deprecation(&obj)?;
                    if !deprecated.insert(entry.declaration.clone()) {
                        return Err(shape("declaration deprecated twice"));
                    }
                    out.deprecations.push(entry);
                }
                22 => out
                    .reducibility_extra
                    .push(reader.reducibility_extra(&obj)?),
                23 => {
                    let declaration = reader.name(&obj)?;
                    if declaration.is_anonymous() || !unbox.insert(declaration.clone()) {
                        return Err(shape("anonymous or repeated unbox declaration"));
                    }
                    out.unbox.push(declaration);
                }
                24 => {
                    let declaration = reader.name(&obj)?;
                    if declaration.is_anonymous() || !match_patterns.insert(declaration.clone()) {
                        return Err(shape("anonymous or repeated match-pattern declaration"));
                    }
                    out.match_patterns.push(declaration);
                }
                25 => out.symms.push(reader.symm(&obj)?),
                26 | 27 => {
                    let declaration = reader.name(&obj)?;
                    let (seen, names) = if kind == 26 {
                        (&mut elab_as_elim, &mut out.elab_as_elim)
                    } else {
                        (&mut sparse_cases_on, &mut out.sparse_cases_on)
                    };
                    if declaration.is_anonymous() || !seen.insert(declaration.clone()) {
                        return Err(shape("anonymous or repeated eliminator tag"));
                    }
                    names.push(declaration);
                }
                28 => out.coercions.push(reader.coercion(&obj)?),
                29 => {
                    let row = reader.grind(&obj, &mut entries_left)?;
                    if row.is_none() {
                        out.grind_deferred += 1;
                        grind_deferred = true;
                    }
                    out.grind_patterns.push(row);
                }
                30 => {
                    let declaration = reader.name(&obj)?;
                    if declaration.is_anonymous() || !never_extract.insert(declaration.clone()) {
                        return Err(shape("anonymous or repeated never-extract declaration"));
                    }
                    out.never_extract.push(declaration);
                }
                31 => {
                    let declaration = reader.name(&obj)?;
                    if declaration.is_anonymous() || !computed_fields.insert(declaration.clone()) {
                        return Err(shape("anonymous or repeated computed-field declaration"));
                    }
                    out.computed_fields.push(declaration);
                }
                32 => {
                    let row = reader.projection(&obj)?;
                    if previous_projection.as_ref().is_some_and(|previous| {
                        previous.quick_cmp(&row.declaration) != std::cmp::Ordering::Less
                    }) {
                        return Err(shape("projection map is not strictly sorted"));
                    }
                    previous_projection = Some(row.declaration.clone());
                    out.projections.push(row);
                }
                33 => out.method_specs_simps.push(reader.simp(&obj)?),
                34 => {
                    let declaration = reader.name(&obj)?;
                    if declaration.is_anonymous() || !coe_decls.insert(declaration.clone()) {
                        return Err(shape(
                            "anonymous or repeated coercion expansion declaration",
                        ));
                    }
                    out.coe_decls.push(declaration);
                }
                35 | 36 => {
                    let declaration = reader.name(&obj)?;
                    let (seen, names) = if kind == 35 {
                        (&mut meta, &mut out.meta)
                    } else {
                        (&mut decl_meta, &mut out.decl_meta)
                    };
                    if declaration.is_anonymous() || !seen.insert(declaration.clone()) {
                        return Err(shape("anonymous or repeated meta declaration"));
                    }
                    names.push(declaration);
                }
                37 => {
                    let declaration = reader.name(&obj)?;
                    if declaration.is_anonymous() || !tagged_returns.insert(declaration.clone()) {
                        return Err(shape("anonymous or repeated tagged-return declaration"));
                    }
                    out.tagged_returns.push(declaration);
                }
                38 => {
                    let row = reader.original_const_kind(&obj)?;
                    if previous_original_const_kind
                        .as_ref()
                        .is_some_and(|previous| {
                            previous.quick_cmp(&row.declaration) != std::cmp::Ordering::Less
                        })
                    {
                        return Err(shape("original constant-kind map is not strictly sorted"));
                    }
                    previous_original_const_kind = Some(row.declaration.clone());
                    out.original_const_kinds.push(row);
                }
                39 => {
                    let row = reader.equation_options(&obj)?;
                    if !equation_declarations.insert(row.0.clone()) {
                        return Err(shape("duplicate equation option declaration"));
                    }
                    out.equation_options.push(row);
                }
                40 => {
                    let row = reader.matcher_info(&obj)?;
                    if !matcher_declarations.insert(row.matcher.clone()) {
                        return Err(shape("duplicate matcher info declaration"));
                    }
                    out.matcher_infos.push(row);
                }
                41 => out.custom_eliminators.push(reader.custom_eliminator(&obj)?),
                42 => {
                    let row = reader.no_confusion(&obj)?;
                    if previous_no_confusion.as_ref().is_some_and(|previous| {
                        previous.quick_cmp(&row.declaration) != std::cmp::Ordering::Less
                    }) {
                        return Err(shape("no-confusion map is not strictly sorted"));
                    }
                    previous_no_confusion = Some(row.declaration.clone());
                    out.no_confusion.push(row);
                }
                43 => out.exts.push(reader.ext(&obj)?),
                44 => out.congrs.push(reader.congr(&obj)?),
                45 => out.norm_cast_up_simps.push(reader.simp(&obj)?),
                46 => out.norm_cast_down_simps.push(reader.simp(&obj)?),
                47 => out.norm_cast_squash_simps.push(reader.simp(&obj)?),
                48 => out.push_cast_simps.push(reader.simp(&obj)?),
                49 => out
                    .syntax_deprecations
                    .push(reader.syntax_deprecation(&obj)?),
                50 => out.csimps.push(reader.csimp(&obj)?),
                51 => out.bitvec_to_nat_simps.push(reader.simp(&obj)?),
                52 => out.bool_to_prop_simps.push(reader.simp(&obj)?),
                53 => {
                    let row = reader.exported_axioms(&obj, &mut entries_left)?;
                    if previous_exported_axioms.as_ref().is_some_and(|previous| {
                        previous.quick_cmp(&row.declaration) != std::cmp::Ordering::Less
                    }) {
                        return Err(shape("exported axioms are not strictly sorted"));
                    }
                    previous_exported_axioms = Some(row.declaration.clone());
                    out.exported_axioms.push(row);
                }
                _ => unreachable!("unknown selected extension family"),
            }
        }
        if grind_deferred {
            out.uninterpreted.push(block.name.clone());
        }
    }
    reader.next_row();
    Ok((
        out,
        DecodeLimits {
            max_bytes: bytes_left,
            max_objects: objects_left,
            max_entries: entries_left,
            max_indices: reader.indices_left,
            max_keys: reader.keys_left,
            max_walk_nodes: reader.walk.nodes,
            max_walk_bytes: reader.walk.bytes,
        },
    ))
}
