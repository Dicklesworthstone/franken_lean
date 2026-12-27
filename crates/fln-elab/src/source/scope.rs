//! Explicit command scope for native source elaboration. It carries no admission
//! authority and never installs aliases or unchecked constants in the environment.
use super::*;
pub mod computability;
pub mod congr;
pub mod constructor_elims;
pub mod eliminators;
pub mod executable;
pub mod ext;
pub mod grind;
mod open;
pub mod options;
mod reserved;
pub use reserved::is_reserved as is_reserved_name;
pub(in crate::source) use reserved::{INDUCTION_PRINCIPLES, structurally_recursive};
pub mod simp;
pub mod symm;
pub mod variables;
pub(super) mod visibility;
use crate::aliases::AliasTable;
use crate::protected_names::ProtectedNames;
use fln_core::name::LeafView;
use fln_syntax::source::{BytePos, SourceText};
use fln_syntax::view::SourceView;
use std::collections::{BTreeMap, BTreeSet};
pub use visibility::command_scope;

/// The source file and the original byte offset of the command being elaborated.
/// Syntax positions belong to the normalized view; the offset remains in the raw
/// file so partitioned commands and standalone commands use the same boundary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceSite {
    pub view: std::sync::Arc<SourceView>,
    pub offset: BytePos,
}

impl SourceSite {
    pub fn new(text: SourceText) -> Self {
        Self {
            view: std::sync::Arc::new(SourceView::of(&text)),
            offset: BytePos(0),
        }
    }

    pub fn at_offset(&self, offset: BytePos) -> Self {
        Self {
            view: self.view.clone(),
            offset,
        }
    }

    pub(super) fn syntax_offset(&self, local: BytePos) -> Option<BytePos> {
        let start = self.view.from_original(self.offset).or_else(|| {
            // A command slice may begin at the CR of a leading CRLF. Point
            // mapping rejects that removed byte, but this is a slice boundary:
            // it belongs at the normalized LF that the following byte retains.
            let next = self.offset.0.checked_add(1)?;
            self.view.from_original(BytePos(next))
        })?;
        let offset = start.0.checked_add(local.0)?;
        (offset <= self.view.normalized().len_bytes()).then_some(BytePos(offset))
    }
}

/// The module declaring a public name this file imports only for itself.
#[derive(Clone)]
pub struct PrivateImports(pub std::sync::Arc<PrivateImport>);

/// The module a privately imported public name comes from.
pub type PrivateImport = dyn Fn(&Name) -> Option<Name> + Send + Sync;

impl std::fmt::Debug for PrivateImports {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("PrivateImports")
    }
}

#[derive(Debug, Clone, Default)]
pub struct SourceScope {
    pub namespace: Name,
    /// A `module` file's declarations are private by default. This is the
    /// actual source module identity, not a namespace opened by the user.
    /// Private names follow the pin's `mkPrivateNameCore` encoding.
    pub private_module: Option<Name>,
    /// The source module's own name (the pin's `moduleNameOfFileName`), in a legacy file as in a
    /// `module` one. A legacy file's declarations stay public by default, but an explicit
    /// `private` one is named under this identity, as `mkPrivateName` names it.
    pub source_module: Option<Name>,
    /// Modules whose private declarations are accessible through this modern
    /// module's checked `import all` closure, in import resolution order.
    /// Legacy imports may load private implementations without granting access.
    pub import_all_modules: Vec<Name>,
    /// Which import brings in a declaration that importers of this `module` file will not see.
    /// Only the note on an unknown identifier reads it, so scope equality excludes it.
    pub private_imports: Option<PrivateImports>,
    /// While a public declaration is elaborated in the exported world: the complete world. A name
    /// only it has is an error, never a new implicit variable. It gives no other access.
    pub private_names: Option<Environment>,
    /// Location used by source terms such as `panic!` that embed their own position.
    /// This is not an exported environment effect or admission authority.
    /// Scope equality excludes this presentation-only metadata.
    pub source_site: Option<SourceSite>,
    /// The enclosing public section's default, or the effective visibility of
    /// a single declaration after [`Self::for_declaration`]. Module identity is
    /// retained independently so private aliases still resolve locally.
    pub public_declarations: bool,
    /// `@[expose] section`'s inherited definition-body default. A declaration's
    /// own `expose`/`no_expose` attributes override this on its effective clone.
    pub expose_definitions: bool,
    /// The pin's inherited `noncomputable section`: declaration code-generation
    /// failures may mark the checked declaration noncomputable. Queries still
    /// require executable code, and successful definitions are not blanket-tagged.
    pub noncomputable_section: bool,
    /// `meta section`'s inherited default or, after [`Self::for_declaration`], whether one
    /// declaration is `meta`: compiled for use while other files elaborate, never at run time.
    /// It changes nothing about elaboration or checking. In a `module` file, the caller that
    /// publishes the checked declaration records it and restricts what may refer to what.
    pub meta_declarations: bool,
    pub opened: Vec<Name>,
    /// Exact identifiers hidden by a particular simple open, keyed by its
    /// position in `opened`. A separate open can still expose the same name.
    pub open_exclusions: BTreeMap<usize, BTreeSet<Name>>,
    /// `open X (a b)`'s `OpenDecl.explicit a X.a`, each with `opened.len()` when it was added,
    /// so resolution reads simple and explicit open declarations in one order, as the pin's
    /// single `openDecls` list.
    pub explicit_opens: Vec<(usize, Name, Name)>,
    pub universes: Vec<Name>,
    pub variables: variables::SectionVariables,
    pub instance_scopes: crate::instances::scoped::ActiveScopes,
    /// Symmetry lemmas activated by namespaces or selected by local attributes.
    /// Their journal offsets belong to the current public or private world.
    pub symm_scopes: crate::symm::ActiveScopes,
    /// Extensionality theorems activated by namespaces or selected by local attributes.
    /// Their journal offsets belong to the current public or private world.
    pub ext_scopes: crate::ext::ActiveScopes,
    /// Custom `cases`/`induction` eliminators activated by namespaces or local attributes.
    /// Their journal offsets belong to the current public or private world.
    pub custom_eliminator_scopes: crate::custom_eliminators::ActiveScopes,
    /// `attribute [local simp] x`'s rules, in order: `simp`'s default set until this scope ends.
    /// They are never registered, as the pin keeps local attributes out of the `.olean`.
    pub local_simp: Vec<simp::SimpEntry>,
    /// Declarations erased from the default `simp` set within the current nested
    /// lexical scope (e.g. `attribute [-simp] x in ...` or inside `section`/`namespace`).
    /// Automatically restored when the enclosing scope frame ends.
    pub local_simp_erased: BTreeSet<Name>,
    /// Validated `@[congr]` theorems active in this scope for `simp` congruence.
    pub congr_theorems: Vec<congr::CongrEntry>,
    /// Named-set registration, namespace activation and erasure are lexical.
    pub named_simp: simp::named::ActiveScopes,
    /// Local reducibility attributes affect elaboration until this scope ends.
    /// Their temporary tables never enter admission or module export journals.
    pub local_reducibility: crate::reducibility::LocalReducibility,
    /// Set only by an engine in `frontier` mode: a compiled declaration may then apply
    /// a recursor the pin's code generator refuses (`codegen.rs`, bead
    /// `franken_lean-z8j.1.6.6`). Not a lexical scope; every command inherits it.
    pub frontier_recursors: bool,
    /// The embedding engine's untrusted arithmetic accelerator. This capability
    /// is inherited by lexical scopes but is never exported as module metadata.
    pub arithmetic: Option<crate::arithmetic::ArithmeticProvider>,
    /// The embedding engine's untrusted `bv_decide` SAT/LRAT accelerator
    /// (`fln-verdict`, wired at Rank 19 in `fln`). Never exported as metadata.
    pub bv_decide: Option<crate::solver_ports::BvDecideProvider>,
    /// The embedding engine's untrusted `norm_num` numeric normalizer
    /// (`fln-anvil::norm_num`, wired at Rank 19 in `fln`). Never exported.
    pub norm_num: Option<crate::solver_ports::NormNumProvider>,
    /// The embedding engine's Roaring+Leapfrog `CompiledDTree` candidate index
    /// (`fln-anvil::roaring_leapfrog`, wired at Rank 19 in `fln`). Never exported.
    pub rewrite_index: Option<crate::solver_ports::RewriteIndexProvider>,
    /// The embedding engine's Slotted+Colored E-Graph congruence hook for `grind`
    /// (`fln-anvil::egraph::SlottedColoredEGraph`, wired at Rank 19 in `fln`).
    pub grind_hook: Option<crate::solver_ports::GrindHookProvider>,
    /// The embedding engine's Roaring+Leapfrog `CompiledDTree` subsumption index
    /// for Subsumption-Tabled SLG `synthInstance` (`fln-anvil::roaring_leapfrog`,
    /// wired at Rank 19 in `fln`; bead `fln-rc1218-bridge-program-gtxv.55`).
    pub subsumption_index: Option<crate::solver_ports::SubsumptionIndexProvider>,
    /// True strictly in `Mode::Faithful`, locking Synod to upstream variant-only
    /// tabling (zero subsumption or universe-semiring collapse).
    pub synod_faithful: bool,
    /// Checked imported implementation material for compiler dependency analysis.
    /// The provider receives the current transaction on each query; its result
    /// never replaces the logical environment used by elaboration or admission.
    /// This is inherited plumbing, not a lexical or exported module effect.
    pub computability: Option<computability::ComputabilityProvider>,
    /// The embedding engine's native evaluator for `native_decide` (`crate::native`): set by
    /// the engine for the command it is about to elaborate, so it evaluates in that command's
    /// world. Like [`Self::arithmetic`], never exported as module metadata.
    pub native: Option<crate::native::NativeProvider>,
    /// Per-command imported MacroM execution. It produces untrusted Syntax for
    /// the native tactic/term driver, never declarations or admission receipts.
    /// Like the native evaluator, it is not exported or a lexical scope effect.
    pub tactic_macros: Option<crate::tactic_macros::TacticMacroProvider>,
    /// Per-command side-channel collecting `simp`/`simp_all` argument usage for
    /// `linter.unusedSimpArgs`. Presentation-only; excluded from scope equality.
    pub simp_arg_lint: Option<simp::lint::SimpArgLintSink>,
    /// Observer-only Palimpsest trace sink (`fln-core::trace_port`, plan §15).
    /// Excluded from scope equality and carries zero semantic/admission authority.
    pub trace_sink: Option<fln_core::trace_port::TraceSinkHandle>,
    /// Options `set_option` set and [`options::admit`] honors, until the end of the enclosing
    /// section or namespace. Every elaboration in this scope starts with them.
    pub options: KVMap,
}

impl PartialEq for SourceScope {
    fn eq(&self, other: &Self) -> bool {
        self.eq_but_for_computability(other) && self.computability == other.computability
    }
}

impl SourceScope {
    /// Equality, except that each scope can have its own provider of computability. Providers are
    /// only the same if they are one object, and each environment has one.
    pub fn eq_but_for_computability(&self, other: &Self) -> bool {
        // Destructure every field so adding a semantic scope effect requires an
        // explicit equality decision. A location alone must not change admission
        // dispatch through the existing `scope == SourceScope::default()` checks.
        let Self {
            namespace,
            private_module,
            source_module,
            import_all_modules,
            private_imports: _,
            private_names: _,
            source_site: _,
            public_declarations,
            expose_definitions,
            noncomputable_section,
            meta_declarations,
            opened,
            open_exclusions,
            explicit_opens,
            universes,
            variables,
            instance_scopes,
            symm_scopes,
            ext_scopes,
            custom_eliminator_scopes,
            local_simp,
            local_simp_erased,
            congr_theorems,
            named_simp,
            local_reducibility,
            frontier_recursors,
            arithmetic,
            bv_decide: _,
            norm_num: _,
            rewrite_index: _,
            grind_hook: _,
            subsumption_index: _,
            synod_faithful: _,
            computability: _,
            // The evaluator `native_decide` reaches is per-command plumbing the lean door
            // supplies, never a scope effect: two scopes differing only by it are equal.
            native: _,
            tactic_macros: _,
            simp_arg_lint: _,
            trace_sink: _,
            options,
        } = self;
        namespace == &other.namespace
            && private_module == &other.private_module
            && source_module == &other.source_module
            && import_all_modules == &other.import_all_modules
            && public_declarations == &other.public_declarations
            && expose_definitions == &other.expose_definitions
            && noncomputable_section == &other.noncomputable_section
            && meta_declarations == &other.meta_declarations
            && opened == &other.opened
            && open_exclusions == &other.open_exclusions
            && explicit_opens == &other.explicit_opens
            && universes == &other.universes
            && variables.same_scope(&other.variables)
            && instance_scopes == &other.instance_scopes
            && symm_scopes == &other.symm_scopes
            && ext_scopes == &other.ext_scopes
            && custom_eliminator_scopes == &other.custom_eliminator_scopes
            && local_simp == &other.local_simp
            && local_simp_erased == &other.local_simp_erased
            && congr_theorems == &other.congr_theorems
            && named_simp == &other.named_simp
            && local_reducibility == &other.local_reducibility
            && frontier_recursors == &other.frontier_recursors
            && arithmetic == &other.arithmetic
            && options == &other.options
    }
}

impl Eq for SourceScope {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ScopeError {
    InvalidName,
    Ambiguous(Name, Vec<Name>),
    UnknownVariable(Name),
    UnmatchedOmitSelector(usize),
    OmittedVariable(Name),
    VariableSelectionLimit,
    RedundantVariableBinderUpdate,
    VariableBinderUpdateWithDefault,
    InstanceBinderUpdateWithoutType(Name),
    /// `protected` on an atomic name in the root namespace (the pin's `mkDeclName`).
    ProtectedOutsideNamespace,
    PrivateShadowsPublic(Name),
    PublicShadowsPrivate(Name),
    /// The name is taken (`checkNotAlreadyDeclared`); `private` when both are private.
    AlreadyDeclared {
        name: Name,
        private: bool,
    },
    InaccessiblePrivate(Name),
    /// One of the pin's reserved-name predicates claims the name ([`reserved`]).
    ReservedName(Name),
    /// The pin declares this auxiliary with its definition (`reserved::is_declared_auxiliary`).
    AuxiliaryDeclared(Name),
    /// A definition's equation name is already declared (`ensureEqnReservedNamesAvailable`).
    ReservedNameTaken {
        declaration: Name,
        taken: Name,
    },
    /// A section variable used by a declaration whose binder elaborates differently in the
    /// declaration's scope than at its `variable` command (the pin elaborates it again there).
    ReinterpretedVariable(Name),
}
impl std::fmt::Display for ScopeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::InvalidName => write!(f, "invalid scoped declaration name"),
            Self::UnmatchedOmitSelector(index) => write!(
                f,
                "omit selector {index} did not match any variables in the current scope"
            ),
            Self::UnknownVariable(name) => write!(
                f,
                "section variable `{}` has not been declared in the current scope",
                name.to_display_string()
            ),
            Self::OmittedVariable(name) => write!(
                f,
                "cannot omit referenced section variable `{}`",
                name.to_display_string()
            ),
            Self::VariableSelectionLimit => write!(f, "section variable selection limit exceeded"),
            Self::RedundantVariableBinderUpdate => {
                write!(f, "redundant binder annotation update")
            }
            Self::VariableBinderUpdateWithDefault => write!(
                f,
                "cannot update binder annotation of variables with default values/tactics"
            ),
            Self::InstanceBinderUpdateWithoutType(name) => write!(
                f,
                "cannot update binder annotation of variable `{}` to instance implicit:\nvariable was originally declared without an explicit type",
                name.to_display_string()
            ),
            Self::ProtectedOutsideNamespace => {
                write!(f, "protected declarations must be in a namespace")
            }
            Self::PrivateShadowsPublic(name) => write!(
                f,
                "a non-private declaration `{}` has already been declared",
                name.to_display_string()
            ),
            Self::PublicShadowsPrivate(name) => write!(
                f,
                "a private declaration `{}` has already been declared",
                name.to_display_string()
            ),
            Self::AlreadyDeclared { name, private } => write!(
                f,
                "{}`{}` has already been declared",
                if *private { "private declaration " } else { "" },
                name.to_display_string()
            ),
            Self::InaccessiblePrivate(name) => write!(
                f,
                "private declaration `{}` is not accessible in the current context",
                name.to_display_string()
            ),
            Self::ReservedName(name) => {
                write!(f, "`{}` is a reserved name", name.to_display_string())
            }
            Self::AuxiliaryDeclared(name) => {
                write!(
                    f,
                    "`{}` has already been declared",
                    name.to_display_string()
                )
            }
            Self::ReservedNameTaken { declaration, taken } => write!(
                f,
                "failed to declare `{}` because `{}` has already been declared",
                declaration.to_display_string(),
                taken.to_display_string()
            ),
            Self::ReinterpretedVariable(name) => write!(
                f,
                "section variable `{}` elaborates differently here than at its `variable` command",
                name.to_display_string()
            ),
            Self::Ambiguous(name, candidates) => {
                write!(f, "ambiguous name `{}`: ", name.to_display_string())?;
                for (i, candidate) in candidates.iter().enumerate() {
                    if i != 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{}", candidate.to_display_string())?;
                }
                Ok(())
            }
        }
    }
}
impl std::error::Error for ScopeError {}
fn error(error: ScopeError) -> NatDefinitionElabError {
    failure(SourceInferenceError::NameScope(error))
}

/// Return structural string components, never splitting an escaped dot. Source
/// names cannot contain numeric/internal components. Work is explicitly bounded.
pub fn components(name: &Name) -> Result<Vec<String>, ScopeError> {
    let mut current = name.clone();
    let mut parts = Vec::new();
    while !current.is_anonymous() {
        if parts.len() >= 256 {
            return Err(ScopeError::InvalidName);
        }
        let LeafView::Str(part) = current.leaf_view() else {
            return Err(ScopeError::InvalidName);
        };
        if part.is_empty() {
            return Err(ScopeError::InvalidName);
        }
        parts.push(part.to_owned());
        current = current.parent();
    }
    parts.reverse();
    Ok(parts)
}

/// Whether `name` is written `_root_.…`. Such a name denotes a global: the
/// pin matches a regular local only by the name as given (`matchLocalDecl?`,
/// vendored `ResolveName.lean:466`), so `_root_.x` never reaches a local `x`.
pub(super) fn is_root_qualified(name: &Name) -> bool {
    if name.is_anonymous() {
        return false;
    }
    let mut first = name.clone();
    while !first.parent().is_anonymous() {
        first = first.parent();
    }
    first == Name::from_components(["_root_"])
}

/// Remove a leading `_root_` component from `name`, returning `None` if `name`
/// is not `_root_`-qualified or has no components after `_root_`.
pub(super) fn strip_root_prefix(name: &Name) -> Option<Name> {
    if !is_root_qualified(name) {
        return None;
    }
    let parts = components(name).ok()?;
    let rest = parts.get(1..)?;
    (!rest.is_empty()).then(|| Name::from_components(rest.iter().map(String::as_str)))
}

/// `eraseDups` (first occurrence kept), then one answer, none, or every candidate in
/// the order the pin's elaborator tries them: `resolveGlobalName`'s list reversed.
fn settle(name: &Name, found: Vec<Name>) -> Result<Option<Name>, ScopeError> {
    let mut unique: Vec<Name> = Vec::new();
    for candidate in found {
        if !unique.contains(&candidate) {
            unique.push(candidate);
        }
    }
    match unique.len() {
        0 => Ok(None),
        1 => Ok(unique.pop()),
        _ => {
            unique.reverse();
            Err(ScopeError::Ambiguous(name.clone(), unique))
        }
    }
}

impl SourceScope {
    pub fn declaration_name(&self, name: &Name) -> Result<Name, ScopeError> {
        self.user_declaration_name(name)
            .map(|name| self.visible_name(&name))
    }

    /// The pin recognizes private names by their leading `_private` component.
    pub fn is_private_name(name: &Name) -> bool {
        let mut root = name.clone();
        while !root.parent().is_anonymous() {
            root = root.parent();
        }
        root == Name::from_components(["_private"])
    }

    /// Recover the defining module from the pin's `_private.<module>.0` prefix.
    /// A malformed private spelling receives no module access capability.
    pub fn private_module_of(name: &Name) -> Option<Name> {
        let private = Name::from_components(["_private"]);
        let mut prefix = name.clone();
        let mut defining_module = None;
        while !prefix.is_anonymous() {
            if matches!(prefix.leaf_view(), LeafView::Num(0))
                && let Some(module) = strip_name_prefix(&prefix.parent(), &private)
            {
                defining_module = Some(module);
            }
            prefix = prefix.parent();
        }
        defining_module
    }

    /// Apply effective visibility to an already qualified generated name. Only a `module`
    /// file's identity names declarations here: a legacy file's explicit `private` declaration
    /// carries its file's identity in `private_module` ([`Self::for_declaration`]), while its
    /// other commands, which may leave `public_declarations` unset, keep their plain names.
    pub(super) fn visible_name(&self, name: &Name) -> Name {
        match &self.private_module {
            Some(module) if !self.public_declarations => {
                Name::num(Name::from_components(["_private"]).append_core(module), 0)
                    .append_core(name)
            }
            _ => name.clone(),
        }
    }

    /// The module a `private` declaration here is named under: the `module` file's, or else a
    /// legacy file's own ([`Self::source_module`]). Resolution and user names read through it,
    /// so a legacy file's private declarations resolve and print as written.
    pub(super) fn private_identity(&self) -> Option<&Name> {
        self.private_module.as_ref().or(self.source_module.as_ref())
    }

    pub(super) fn private_name(&self, name: &Name) -> Name {
        self.private_identity().map_or_else(
            || name.clone(),
            |module| {
                Name::num(Name::from_components(["_private"]).append_core(module), 0)
                    .append_core(name)
            },
        )
    }

    /// Recover an accessible private declaration's user-facing namespace.
    /// Unrelated modules' private names are never aliases in this scope.
    pub fn user_name(&self, name: &Name) -> Name {
        let Some(module) = Self::private_module_of(name) else {
            return name.clone();
        };
        if self.private_identity() != Some(&module)
            && !(self.private_module.is_some() && self.import_all_modules.contains(&module))
        {
            return name.clone();
        }
        Self::private_to_user_name(name)
    }

    /// The pin's `privateToUserName`: the name as its author wrote it, whichever module owns it.
    /// For messages only; it does not make the declaration accessible.
    pub(super) fn private_to_user_name(name: &Name) -> Name {
        let Some(module) = Self::private_module_of(name) else {
            return name.clone();
        };
        let prefix = Name::num(Name::from_components(["_private"]).append_core(&module), 0);
        let mut cursor = name.clone();
        let mut suffix = Vec::new();
        while cursor != prefix {
            if cursor.is_anonymous() {
                return name.clone();
            }
            suffix.push(cursor.clone());
            cursor = cursor.parent();
        }
        suffix
            .iter()
            .rev()
            .fold(Name::anonymous(), |prefix, part| match part.leaf_view() {
                LeafView::Str(component) => Name::str(prefix, component),
                LeafView::Num(component) => Name::num(prefix, component),
                LeafView::Anonymous => prefix,
            })
    }

    pub(super) fn user_declaration_name(&self, name: &Name) -> Result<Name, ScopeError> {
        // A literal name in a command quotation carries a fresh macro scope.
        // Validate only its source-name portion, qualify that portion in the
        // invocation namespace, and retain the complete hygiene identity.
        // Arbitrary numeric/internal names still fail the source-name check.
        let mut scoped =
            fln_syntax::hygiene::extract_macro_scopes(name).map_err(|_| ScopeError::InvalidName)?;
        let parts = components(&scoped.name)?;
        if parts.is_empty() {
            return Err(ScopeError::InvalidName);
        }
        scoped.name = if parts[0] == "_root_" {
            if parts.len() == 1 {
                return Err(ScopeError::InvalidName);
            }
            Name::from_components(parts[1..].iter().map(String::as_str))
        } else {
            self.namespace.append_core(&scoped.name)
        };
        Ok(scoped.review())
    }

    /// [`Self::resolve_with_aliases`] with no aliases and nothing protected.
    pub fn resolve(
        &self,
        name: &Name,
        exists: impl FnMut(&Name) -> bool,
    ) -> Result<Option<Name>, ScopeError> {
        self.resolve_with_aliases(
            name,
            exists,
            &AliasTable::default(),
            &ProtectedNames::default(),
        )
    }

    /// The pin's `resolveGlobalName` (vendored `src/Lean/ResolveName.lean:194-217`), in
    /// its three tiers:
    ///
    /// 1. `resolveUsingNamespace`: the current namespace and its parents, innermost
    ///    first, but never the root. At the first one where `resolveQualifiedName`
    ///    finds anything, everything it finds there is the answer.
    /// 2. `resolveExact`: a non-atomic name that names a declaration exactly is that
    ///    declaration, before any opened namespace (`_root_.x` names `x` exactly).
    /// 3. Otherwise every candidate is pooled: the root declaration of that name, each
    ///    opened namespace's `resolveQualifiedName` (`resolveOpenDecls`) and the root
    ///    aliases (`getAliases`). A root declaration is one candidate among them, never
    ///    a winner over an opened namespace's: under `open P`, `foo` names both
    ///    `_root_.foo` and `P.foo`, and only the elaborator's overload resolution by
    ///    type (`elabAppAux`) may choose.
    ///
    /// `resolveQualifiedName env ns id` is `ns ++ id`, unless an atomic `id` would reach
    /// a protected declaration that way, followed by the aliases named `ns ++ id`, with
    /// protected targets dropped when `id` is atomic (`skipProtected := id.isAtomic`).
    /// So under `open Nat` the atomic `add` does not reach the protected `Nat.add`,
    /// while `Nat.add`, or any other non-atomic name, still does. The root
    /// declaration is matched with no protection test, as the pin's
    /// `containsDeclOrReserved env id` is.
    ///
    /// Two or more candidates are [`ScopeError::Ambiguous`], listed in the order the
    /// pin's elaborator tries and reports them: the reverse of `resolveGlobalName`'s
    /// list after `eraseDups`, so the root declaration first, then the opened
    /// namespaces, most recently opened first.
    ///
    /// An explicit open (`open X (y)`, `OpenDecl.explicit y X.y`) answers `y` with `X.y`, and
    /// `y.z` with `X.y.z` when that exists, without the protection test.
    ///
    /// A renaming adds the same explicit entry under its destination name.
    /// A hiding clause excludes the complete identifier from that simple open
    /// only. Field notation handles the projection fallback (`loop p (s::projs)`).
    pub fn resolve_with_aliases(
        &self,
        name: &Name,
        exists: impl FnMut(&Name) -> bool,
        aliases: &AliasTable,
        protected: &ProtectedNames,
    ) -> Result<Option<Name>, ScopeError> {
        // A seed constant the pin does not have, under a name that resolves to nothing
        // there, is no candidate in any tier: naming it is the pin's "Unknown
        // identifier" (`crate::seed::protected::source_unreachable`).
        let mut declared = exists;
        let mut exists = |candidate: &Name| {
            !crate::seed::protected::source_unreachable(candidate) && declared(candidate)
        };
        // Internally generated field/method names may already carry this
        // module's private prefix. Do not prefix them a second time.
        if self.user_name(name) != *name {
            return Ok(exists(name).then(|| name.clone()));
        }
        let resolve = |candidate: &Name, exists: &mut dyn FnMut(&Name) -> bool| {
            if exists(candidate) {
                return Some(candidate.clone());
            }
            let private = self.private_name(candidate);
            if private != *candidate && exists(&private) {
                return Some(private);
            }
            if self.private_module.is_some() {
                for module in &self.import_all_modules {
                    let private =
                        Name::num(Name::from_components(["_private"]).append_core(module), 0)
                            .append_core(candidate);
                    if exists(&private) {
                        return Some(private);
                    }
                }
            }
            None
        };
        let parts = components(name)?;
        if parts.first().is_some_and(|p| p == "_root_") {
            let absolute = Name::from_components(parts[1..].iter().map(String::as_str));
            return Ok(resolve(&absolute, &mut exists));
        }
        let atomic = parts.len() == 1;
        let qualified =
            |namespace: &Name, found: &mut Vec<Name>, exists: &mut dyn FnMut(&Name) -> bool| {
                let candidate = namespace.append_core(name);
                if let Some(target) = resolve(&candidate, exists)
                    && !(atomic && protected.contains(&target))
                {
                    found.push(target);
                }
                for target in aliases.targets(&candidate) {
                    if !(atomic && protected.contains(target))
                        && (!Self::is_private_name(target) || exists(target))
                    {
                        found.push(target.clone());
                    }
                }
            };
        // 1. `resolveUsingNamespace env id ns`: never the root.
        let mut namespace = self.namespace.clone();
        while !namespace.is_anonymous() {
            let mut found = Vec::new();
            qualified(&namespace, &mut found, &mut exists);
            if !found.is_empty() {
                return settle(name, found);
            }
            namespace = namespace.parent();
        }
        // 2. `resolveExact env id`: only a non-atomic name.
        if !atomic && let Some(target) = resolve(name, &mut exists) {
            return Ok(Some(target));
        }
        // 3. The root declaration, then `resolveOpenDecls` over the open declarations,
        // most recent first, each prepending what it finds, then the root aliases.
        let mut found = Vec::new();
        if let Some(target) = resolve(name, &mut exists) {
            found.push(target);
        }
        // The open declarations in the order they were made: each explicit open recorded with
        // the number of simple opens before it.
        let mut decls: Vec<Result<&Name, (&Name, &Name)>> = Vec::new();
        for position in 0..=self.opened.len() {
            for (at, opened_id, resolved) in &self.explicit_opens {
                if *at == position {
                    decls.push(Err((opened_id, resolved)));
                }
            }
            if let Some(opened) = self.opened.get(position)
                && !self
                    .open_exclusions
                    .get(&position)
                    .is_some_and(|names| names.contains(name))
            {
                decls.push(Ok(opened));
            }
        }
        for decl in decls.into_iter().rev() {
            let mut here = Vec::new();
            match decl {
                Ok(opened) => qualified(opened, &mut here, &mut exists),
                // `resolveOpenDecls`'s `OpenDecl.explicit openedId resolvedId`.
                Err((opened_id, resolved)) => {
                    if opened_id == name && (!Self::is_private_name(resolved) || exists(resolved)) {
                        here.push(resolved.clone());
                    } else if let Some(rest) = strip_name_prefix(name, opened_id) {
                        let candidate = resolved.append_core(&rest);
                        if exists(&candidate) {
                            here.push(candidate);
                        }
                    }
                }
            }
            here.append(&mut found);
            found = here;
        }
        let mut pooled: Vec<Name> = aliases
            .targets(name)
            .iter()
            .filter(|target| !Self::is_private_name(target) || exists(target))
            .filter(|target| !(atomic && protected.contains(target)))
            .cloned()
            .collect();
        pooled.append(&mut found);
        settle(name, pooled)
    }
}

/// `name` with the strict prefix `prefix` removed (`Name.replacePrefix`'s test `isPrefixOf`).
fn strip_name_prefix(name: &Name, prefix: &Name) -> Option<Name> {
    let parts = components(name).ok()?;
    let head = components(prefix).ok()?;
    if head.is_empty() || parts.len() <= head.len() || parts[..head.len()] != head[..] {
        return None;
    }
    Some(Name::from_components(
        parts[head.len()..].iter().map(String::as_str),
    ))
}

impl Context {
    pub(in crate::source) fn private_member_accessible(&self, name: &Name) -> bool {
        if !SourceScope::is_private_name(name) {
            return true;
        }
        if self.source_scope.exports_declaration() && !self.private_auxiliary_declarations {
            return false;
        }
        let Some(module) = SourceScope::private_module_of(name) else {
            return false;
        };
        self.source_scope.private_identity() == Some(&module)
            || (self.source_scope.private_module.is_some()
                && self.source_scope.import_all_modules.contains(&module))
    }

    /// Source notation may discover a private member through checked structure
    /// metadata or an inductive's constructor array. Neither grants source access.
    pub(in crate::source) fn require_private_member_access(
        &mut self,
        name: &Name,
    ) -> Result<(), NatDefinitionElabError> {
        let mut cursor = name.clone();
        while !cursor.is_anonymous() {
            self.tick()?;
            cursor = cursor.parent();
        }
        for _ in 0..self.source_scope.import_all_modules.len() {
            self.tick()?;
        }
        if self.private_member_accessible(name) {
            Ok(())
        } else {
            Err(error(ScopeError::InaccessiblePrivate(name.clone())))
        }
    }

    /// Some specialized pattern/tactic paths still consume only identifier names.
    /// They may consume the native parser's already anchored exact spelling, but
    /// must not discard other declaration metadata.
    pub(super) fn check_preresolved_syntax(
        &mut self,
        syntax: &Syntax,
    ) -> Result<(), NatDefinitionElabError> {
        self.check_preresolved_syntax_from(syntax, false)
    }

    /// Deferred macros can generate a pattern after the whole-source metadata
    /// check. Preserve the specialized pattern consumer's exact-name boundary.
    pub(super) fn check_preresolved_pattern_syntax(
        &mut self,
        syntax: &Syntax,
    ) -> Result<(), NatDefinitionElabError> {
        self.check_preresolved_syntax_from(syntax, true)
    }

    fn check_preresolved_syntax_from(
        &mut self,
        syntax: &Syntax,
        specialized: bool,
    ) -> Result<(), NatDefinitionElabError> {
        use fln_syntax::tree::Preresolved;
        use std::sync::LazyLock;

        // Only the parser names are invariant. The same syntax can be visited
        // as an ordinary term or under a specialized pattern or tactic.
        struct BoundaryKinds {
            tactic: Name,
            exact: Name,
            apply: Name,
            term_match: Name,
            match_discr: Name,
            match_alt: Name,
            decl_val_eqns: Name,
        }
        static KINDS: LazyLock<BoundaryKinds> = LazyLock::new(|| BoundaryKinds {
            tactic: parser_kind(&["Tactic"]),
            exact: parser_kind(&["Tactic", "exact"]),
            apply: parser_kind(&["Tactic", "apply"]),
            term_match: parser_kind(&["Term", "match"]),
            match_discr: parser_kind(&["Term", "matchDiscr"]),
            match_alt: parser_kind(&["Term", "matchAlt"]),
            decl_val_eqns: parser_kind(&["Command", "declValEqns"]),
        });
        let kinds = &*KINDS;
        let mut pending = vec![(syntax, specialized)];
        while let Some((syntax, specialized)) = pending.pop() {
            self.tick()?;
            match syntax {
                Syntax::Node { kind, args, .. } => {
                    // `exact` and `apply` send their complete operands to the ordinary term
                    // elaborator, which preserves declaration metadata and
                    // local-name priority. Neither extracts identifier spelling
                    // without resolution.
                    if (kind == &kinds.exact || kind == &kinds.apply) && args.len() == 2 {
                        pending.push((&args[0], true));
                        pending.push((&args[1], false));
                        continue;
                    }
                    // Match discriminants and alternative bodies reach the
                    // ordinary term elaborator with their complete identifier
                    // metadata. Only the discriminant's optional name and the
                    // alternative's patterns use the specialized name paths.
                    // Reset this boundary even inside a generated match or
                    // equation block; nested tactic syntax establishes its own
                    // restrictions when visited below.
                    let term_child = if kind == &kinds.match_discr && args.len() == 2 {
                        Some(1)
                    } else if kind == &kinds.match_alt && args.len() == 4 {
                        Some(3)
                    } else {
                        None
                    };
                    if let Some(term_child) = term_child {
                        pending.extend(
                            args.iter()
                                .enumerate()
                                .map(|(index, arg)| (arg, index != term_child)),
                        );
                        continue;
                    }
                    let specialized = specialized
                        || kind.parent() == kinds.tactic
                        || kind == &kinds.term_match
                        || kind == &kinds.match_alt
                        || kind == &kinds.decl_val_eqns;
                    pending.extend(args.iter().map(|arg| (arg, specialized)));
                }
                Syntax::Ident {
                    val, preresolved, ..
                } => {
                    let mut declaration = None;
                    let mut multiple = false;
                    for entry in preresolved {
                        self.tick()?;
                        if let Preresolved::Decl { name, fields } = entry {
                            multiple |= declaration.is_some();
                            declaration = Some((name, fields));
                        }
                    }
                    let Some((name, fields)) = declaration else {
                        continue;
                    };
                    let anchored = !multiple
                        && fields.is_empty()
                        && val.erase_macro_scopes()
                            == Name::from_components(["_root_"]).append_core(name);
                    if !anchored && specialized {
                        return Err(failure(SourceInferenceError::PreresolvedReference {
                            name: val.clone(),
                            feature: "pre-resolved identifiers in pattern or tactic syntax",
                        }));
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    pub(super) fn scoped(
        env: &Environment,
        kernel: Budget,
        scope: &SourceScope,
    ) -> Result<Self, NatDefinitionElabError> {
        // A module's public header cannot see private definitions or hidden
        // bodies. Their local statuses have no meaning in that projected world;
        // the private body receives the complete scope at its own entry.
        let environment = if scope.exports_declaration() {
            scope.local_reducibility.visible_in(env).environment(env)
        } else {
            scope.local_reducibility.environment(env)
        }
        .map_err(|error| {
            failure(SourceInferenceError::Unification(Box::new(
                UnificationError::Reducibility(error),
            )))
        })?;
        let mut context = Self::new(&environment, kernel);
        *context.source_scope = scope.clone();
        // The evaluator is the entry point's to enable (`Context::native`): a route that does
        // not carry the axioms on to admission must not run `native_decide`.
        context.source_scope.native = None;
        context.auto_bound_private_names = context.source_scope.private_names.take();
        context.txn.options = scope.options.clone();
        context.txn.budget.max_heartbeats =
            crate::txn::ElabBudget::command_heartbeats(&scope.options);
        context.txn.lctx = scope.variables.locals().clone();
        scope.variables.restore_inference(&mut context.txn);
        context.next = scope.variables.next();
        Ok(context)
    }

    pub(super) fn resolve_source_name(
        &mut self,
        name: &Name,
    ) -> Result<Option<Name>, NatDefinitionElabError> {
        self.resolve_source_candidates(name)?
            .map_err(|candidates| error(ScopeError::Ambiguous(name.clone(), candidates)))
    }

    /// Captured section identities resolve to the declaration's current FVar,
    /// independently of its written name. A later binder can shadow that name
    /// without changing the quotation's meaning (TermElabM.lean:2160).
    pub(super) fn captured_section_local(
        &mut self,
        syntax: &Syntax,
    ) -> Result<Option<(Name, LocalDecl, Vec<String>)>, NatDefinitionElabError> {
        let Syntax::Ident { preresolved, .. } = syntax else {
            return Ok(None);
        };
        for entry in preresolved {
            self.tick()?;
            let fln_syntax::tree::Preresolved::Decl { name, fields } = entry else {
                continue;
            };
            let Some(id) = self.source_scope.variables.captured_id(name) else {
                continue;
            };
            // Theorem proofs may restrict section locals to those permitted
            // by their statement. Captures cannot reintroduce a removed local.
            let local = self
                .txn
                .lctx
                .find(id)
                .cloned()
                .ok_or_else(|| failure(SourceInferenceError::UnknownConstant(name.clone())))?;
            return Ok(Some((name.clone(), local, fields.clone())));
        }
        Ok(None)
    }

    /// The pin's `Term.resolveName` (Term/TermElabM.lean:2143–2165): local
    /// spelling wins, then explicit `.decl` metadata replaces global lookup.
    /// Namespace metadata is ignored. The boolean marks an exact global target
    /// so a later lookup cannot capture it with a same-named use-site local.
    pub(super) fn resolve_identifier_name(
        &mut self,
        syntax: &Syntax,
    ) -> Result<(Option<Name>, bool), NatDefinitionElabError> {
        use fln_syntax::tree::Preresolved;
        let Syntax::Ident {
            val, preresolved, ..
        } = syntax
        else {
            return Err(failure(SourceInferenceError::Scope));
        };
        let mut declarations = Vec::new();
        for entry in preresolved {
            self.tick()?;
            if let Preresolved::Decl { name, fields } = entry {
                declarations.push((name, fields));
            }
        }
        if declarations.is_empty() {
            return self
                .resolve_source_candidates(val)?
                .map(|name| (name, false))
                .map_err(|candidates| error(ScopeError::Ambiguous(val.clone(), candidates)));
        }
        // An absolute spelling names no local, so its captured targets decide.
        // It may anchor a private declaration, whose `_private.<module>.0`
        // prefix is not a name that source lookup accepts.
        if !is_root_qualified(val)
            && let Ok(Some(name)) = &self.resolve_source_candidates(val)?
            && ((!val.has_macro_scopes() && self.txn.lctx.find_by_user_name(name).is_some())
                || self.defining.as_ref() == Some(name)
                || self
                    .recursion
                    .as_ref()
                    .is_some_and(|state| &state.name == name)
                || self
                    .well_founded
                    .as_ref()
                    .is_some_and(|state| state.target(name).is_some())
                || self
                    .partial
                    .as_ref()
                    .and_then(|state| state.group.as_ref())
                    .is_some_and(|group| group.names.contains(name)))
        {
            return Ok((Some(name.clone()), false));
        }
        if let Some((identity, _, _)) = self.captured_section_local(syntax)? {
            return Ok((Some(identity), true));
        }
        let unsupported = |feature| {
            failure(SourceInferenceError::PreresolvedReference {
                name: val.clone(),
                feature,
            })
        };
        // An expired section identity fails independently of whether another
        // captured global also needs field elaboration. It cannot become a
        // different use-site variable or fall back to that global.
        for (target, _) in &declarations {
            if variables::SectionVariables::is_capture_identity(target) {
                // Lookup has already failed on the exact identity. Report the
                // inaccessible source spelling at the use of the notation.
                let shown = format!("{}✝", target.erase_macro_scopes().to_display_string());
                let name = Name::from_components([shown.as_str()]);
                return Err(self.with_syntax_offset(
                    failure(SourceInferenceError::UnknownMemberConstant(name)),
                    syntax,
                ));
            }
        }
        // Validate the complete captured set before trying any interpretation.
        // An unsupported entry cannot silently disappear and make another one
        // appear to be the unique successful overload.
        for (target, fields) in &declarations {
            if !fields.is_empty() {
                return Err(unsupported("pre-resolved field projections"));
            }
            if !self.txn.env.contains(target)
                && super::equation_theorems::target(&self.txn.env, target).is_none()
                && super::tactics::fun_ind_target(&self.txn.env, target).is_none()
            {
                return Err(unsupported("an available exact declaration target"));
            }
        }
        // Term.resolveName's mkConsts prepends each .decl to the resolutions.
        // Keep that order, including repeated candidates, for the same overload
        // trials and ambiguity diagnostics as the pin.
        let mut candidates: Vec<Name> = declarations
            .into_iter()
            .rev()
            .map(|(target, _)| target.clone())
            .collect();
        if candidates.len() == 1 {
            Ok((candidates.pop(), true))
        } else {
            Err(error(ScopeError::Ambiguous(val.clone(), candidates)))
        }
    }

    /// `resolveGlobalName written` is `constant` alone, with no field of it.
    pub(super) fn resolves_globally_to(
        &mut self,
        written: &Name,
        constant: &Name,
    ) -> Result<bool, NatDefinitionElabError> {
        // The complete search width of one resolution (`resolve_source_candidates_with_locals`).
        for _ in 0..self
            .source_scope
            .opened
            .len()
            .saturating_add(
                components(&self.source_scope.namespace)
                    .map_err(error)?
                    .len(),
            )
            .saturating_add(1)
            .saturating_mul(self.source_scope.import_all_modules.len().saturating_add(1))
        {
            self.tick()?;
        }
        let aliases = self
            .alias_cache
            .read(&self.txn.env)
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        let protected = self
            .protected_cache
            .read(&self.txn.env)
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        let resolved = self.source_scope.resolve_with_aliases(
            written,
            |declaration| self.txn.env.contains(declaration),
            &aliases,
            &protected,
        );
        Ok(matches!(resolved, Ok(Some(found)) if found == *constant))
    }

    /// `unresolveNameGlobalAvoidingLocals?` (vendored `src/Lean/ResolveName.lean:642-694`): the
    /// shortest suffix of an `export` alias of `name`, then of `_root_.name`, that resolves to
    /// exactly `name` and names no local of `lctx`.
    pub(super) fn unresolve_avoiding_locals(
        &mut self,
        name: &Name,
        lctx: &LocalContext,
    ) -> Result<Option<Name>, NatDefinitionElabError> {
        if name.has_macro_scopes() {
            return Ok(None);
        }
        let aliases = self
            .alias_cache
            .read(&self.txn.env)
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        let user_name = self.source_scope.user_name(name);
        let namespace = user_name.parent();
        let mut initials = Vec::new();
        for (alias, targets) in aliases.entries() {
            if targets.contains(name) {
                // Only an alias in a parent namespace of the declaration's.
                let prefix = alias.parent();
                let mut cursor = namespace.clone();
                loop {
                    if cursor == prefix {
                        initials.push(alias.clone());
                        break;
                    }
                    if cursor.is_anonymous() {
                        break;
                    }
                    cursor = cursor.parent();
                }
            }
        }
        initials.push(Name::from_components(["_root_"]).append_core(&user_name));
        for initial in initials {
            let mut suffixes = Vec::new();
            let mut cursor = initial.clone();
            while !cursor.is_anonymous() {
                suffixes.push(cursor.clone());
                cursor = cursor.parent();
            }
            let mut candidate = Name::anonymous();
            for suffix in &suffixes {
                self.tick()?;
                let leaf = match suffix.leaf_view() {
                    LeafView::Str(text) => Name::str(Name::anonymous(), text),
                    LeafView::Num(value) => Name::num(Name::anonymous(), value),
                    LeafView::Anonymous => break,
                };
                candidate = leaf.append_core(&candidate);
                if !self.names_local(&candidate, lctx)?
                    && self.resolves_globally_to(&candidate, name)?
                {
                    return Ok(Some(candidate));
                }
            }
        }
        Ok(None)
    }

    /// `resolveLocalName` finds `candidate`: a local, a field of one, or the declaration
    /// being elaborated (its auxiliary local).
    fn names_local(
        &mut self,
        candidate: &Name,
        lctx: &LocalContext,
    ) -> Result<bool, NatDefinitionElabError> {
        let mut prefix = candidate.clone();
        loop {
            if lctx.find_by_user_name(&prefix).is_some() {
                return Ok(true);
            }
            if prefix.parent().is_anonymous() {
                break;
            }
            prefix = prefix.parent();
        }
        let mut namespace = self.source_scope.namespace.clone();
        loop {
            self.tick()?;
            let full = namespace.append_core(candidate);
            if self.defining.as_ref() == Some(&full)
                || self.recursion.as_ref().is_some_and(|r| r.name == full)
            {
                return Ok(true);
            }
            if namespace.is_anonymous() {
                return Ok(false);
            }
            namespace = namespace.parent();
        }
    }

    /// Probe a single global candidate before falling back to full term elaboration.
    /// Ordinary overload ambiguity remains the term elaborator's to decide.
    pub(super) fn resolve_unambiguous_identifier_name(
        &mut self,
        syntax: &Syntax,
    ) -> Result<(Option<Name>, bool), NatDefinitionElabError> {
        match self.resolve_identifier_name(syntax) {
            Err(NatDefinitionElabError::Inference(SourceInferenceError::NameScope(
                ScopeError::Ambiguous(..),
            ))) => Ok((None, false)),
            result => result,
        }
    }

    /// [`Self::resolve_source_name`], with the candidates of an ambiguous name handed
    /// back, in the order the pin's elaborator tries them, for overload resolution by
    /// type (`overload.rs`) rather than refused here.
    pub(super) fn resolve_source_candidates(
        &mut self,
        name: &Name,
    ) -> Result<Result<Option<Name>, Vec<Name>>, NatDefinitionElabError> {
        self.resolve_source_candidates_with_locals(name, true)
    }

    /// Macro-time binder disambiguation uses `resolveGlobalName`, independently
    /// of local variables and the declaration's temporary recursive binding.
    pub(super) fn resolve_global_source_candidates(
        &mut self,
        name: &Name,
    ) -> Result<Result<Option<Name>, Vec<Name>>, NatDefinitionElabError> {
        self.resolve_source_candidates_with_locals(name, false)
    }

    fn resolve_source_candidates_with_locals(
        &mut self,
        name: &Name,
        include_locals: bool,
    ) -> Result<Result<Option<Name>, Vec<Name>>, NatDefinitionElabError> {
        // A name a notation's template supplies carries the expansion's macro scopes
        // (`Name.addMacroScope`). The pin's `resolveName` matches locals by the scoped name,
        // which no binder of the use site has (the template's own binders were matched exactly
        // before resolution), and `resolveGlobalName` reads it with the scopes erased: so a
        // template's `f` means the global `f` even where the use site binds a local `f`.
        let hygienic = name.has_macro_scopes();
        let scoped_name = name;
        let erased;
        let name = if hygienic {
            erased = name.erase_macro_scopes();
            &erased
        } else {
            name
        };
        // The scope is externally supplied through the embeddable API as well.
        // Charge its complete search width before scanning even an empty env.
        for _ in 0..self
            .source_scope
            .opened
            .len()
            .saturating_add(
                components(&self.source_scope.namespace)
                    .map_err(error)?
                    .len(),
            )
            .saturating_add(1)
            .saturating_mul(self.source_scope.import_all_modules.len().saturating_add(1))
        {
            self.tick()?;
        }
        let aliases = self
            .alias_cache
            .read(&self.txn.env)
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        // A journal that cannot be read is a refusal, never an empty set: that
        // would silently widen resolution to names the pin holds back.
        let protected = self
            .protected_cache
            .read(&self.txn.env)
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        // A protected declaration's own recursive reference by its atomic name
        // is held back too: the pin names that local `<namespace>.<short>`.
        let user_name = self.source_scope.user_name(name);
        let atomic = components(&user_name).map_err(error)?.len() == 1 && user_name == *name;
        let held_back_recursion =
            |candidate: &Name| atomic && self.protected_declarations.contains(candidate);
        // The declaration being defined is a local of its own body at the pin (the
        // auxiliary declaration `elabMutualDef` adds), before its recursion context
        // exists here: `namespace A` / `def foo : Nat := foo` names `A.foo`, never a
        // root `foo`, and `open P` never makes `foo` mean `P.foo` there.
        let local = |candidate: &Name| {
            include_locals
                && ((!hygienic
                    && self.txn.lctx.find_by_user_name(candidate).is_some()
                    && !held_back_recursion(candidate))
                    || self
                        .recursion
                        .as_ref()
                        .is_some_and(|r| &r.name == candidate && !held_back_recursion(candidate))
                    || self.well_founded.as_ref().is_some_and(|r| {
                        r.target(candidate).is_some() && !held_back_recursion(candidate)
                    })
                    || (self.defining.as_ref() == Some(candidate)
                        && !held_back_recursion(candidate))
                    || self
                        .partial
                        .as_ref()
                        .and_then(|state| state.group.as_ref())
                        .is_some_and(|group| group.names.contains(candidate)))
        };
        // Locals first: the pin's `resolveLocalName` runs before `resolveGlobalName`
        // (vendored `src/Lean/Elab/Term.lean`, `resolveName`), so a local, or the
        // declaration's own recursive reference, named at the current namespace or a
        // parent is never one candidate among globals. `_root_.x` names no local.
        if !is_root_qualified(name) {
            let mut namespace = self.source_scope.namespace.clone();
            loop {
                // Match generated recursive names before erasing scopes for
                // global lookup. Unscoped caller locals remain excluded above.
                let candidate = namespace.append_core(scoped_name);
                if local(&candidate) {
                    return Ok(Ok(Some(candidate)));
                }
                let private = self.source_scope.private_name(&candidate);
                if private != candidate && local(&private) {
                    return Ok(Ok(Some(private)));
                }
                if namespace.is_anonymous() {
                    break;
                }
                namespace = namespace.parent();
            }
        }
        match self.source_scope.resolve_with_aliases(
            name,
            // The pin's `containsDeclOrReserved`: an equation-like name of a definition
            // resolves before it is generated (`equation_theorems`).
            |candidate| {
                local(candidate)
                    || (self.txn.env.contains(candidate)
                        || super::equation_theorems::target(&self.txn.env, candidate).is_some()
                        || super::tactics::fun_ind_target(&self.txn.env, candidate).is_some())
                        && self.private_member_accessible(candidate)
            },
            &aliases,
            &protected,
        ) {
            Ok(found) => Ok(Ok(found.filter(|name| self.private_member_accessible(name)))),
            Err(ScopeError::Ambiguous(_, candidates)) => {
                let mut candidates: Vec<_> = candidates
                    .into_iter()
                    .filter(|name| self.private_member_accessible(name))
                    .collect();
                match candidates.len() {
                    0 => Ok(Ok(None)),
                    1 => Ok(Ok(candidates.pop())),
                    _ => Ok(Err(candidates)),
                }
            }
            Err(other) => Err(error(other)),
        }
    }

    /// The pin's `mkDeclName` for a `protected` declaration (vendored
    /// `src/Lean/Elab/DeclModifiers.lean`): an atomic short name in the root
    /// namespace is refused. `_root_.p.s` declares `s` in namespace `p`.
    pub(super) fn check_protected_declaration_name(
        &self,
        name: &Name,
    ) -> Result<(), NatDefinitionElabError> {
        let scoped = fln_syntax::hygiene::extract_macro_scopes(name)
            .map_err(|_| error(ScopeError::InvalidName))?;
        let parts = components(&scoped.name).map_err(error)?;
        let (root_namespace, atomic) = if parts.first().is_some_and(|p| p == "_root_") {
            (parts.len() <= 2, true)
        } else {
            (self.source_scope.namespace.is_anonymous(), parts.len() == 1)
        };
        if root_namespace && atomic {
            return Err(error(ScopeError::ProtectedOutsideNamespace));
        }
        Ok(())
    }

    pub(super) fn enter_declaration(
        &mut self,
        name: &Name,
    ) -> Result<Name, NatDefinitionElabError> {
        self.tick()?;
        let user_name = self
            .source_scope
            .user_declaration_name(name)
            .map_err(error)?;
        let name = self.source_scope.declaration_name(name).map_err(error)?;
        self.check_qualified_declaration_name(&name, &user_name)?;
        // Hygiene is attached to the declaration name, not its lexical namespace.
        self.source_scope.namespace = user_name.erase_macro_scopes().parent();
        Ok(name)
    }

    /// Generated members already have a qualified name. Reuse the declaration
    /// policy without parsing their scoped parent as a fresh source identifier:
    /// a constructor suffix may follow the parent's numeric macro-scope tags.
    pub(super) fn check_qualified_declaration_name(
        &mut self,
        name: &Name,
        user_name: &Name,
    ) -> Result<(), NatDefinitionElabError> {
        if self.txn.env.contains(name) {
            return Err(error(ScopeError::AlreadyDeclared {
                name: user_name.clone(),
                private: name != user_name,
            }));
        }
        if self.source_scope.private_module.is_some()
            && !self.source_scope.public_declarations
            && self.txn.env.contains(user_name)
        {
            return Err(error(ScopeError::PrivateShadowsPublic(user_name.clone())));
        }
        self.source_scope
            .check_public_name(user_name, &self.txn.env)?;
        let private = self.source_scope.private_name(user_name);
        if reserved::is_declared_auxiliary(&self.txn.env, name)
            || reserved::is_declared_auxiliary(&self.txn.env, user_name)
        {
            return Err(error(ScopeError::AuxiliaryDeclared(name.clone())));
        }
        if reserved::is_reserved(&self.txn.env, user_name)
            || reserved::is_reserved(&self.txn.env, &private)
        {
            return Err(error(ScopeError::ReservedName(name.clone())));
        }
        Ok(())
    }

    /// `ensureEqnReservedNamesAvailable`, which the pin runs for every definition, theorem,
    /// abbreviation, instance and `opaque` (Lean/Elab/PreDefinition/Main.lean:306,
    /// Structural/Eqns.lean:159), not for an axiom or an inductive type.
    pub(super) fn ensure_equation_names_available(
        &mut self,
        declaration: &Name,
    ) -> Result<(), NatDefinitionElabError> {
        self.tick()?;
        match reserved::taken_equation_name(&self.txn.env, declaration) {
            Some(taken) => Err(error(ScopeError::ReservedNameTaken {
                declaration: declaration.clone(),
                taken,
            })),
            None => Ok(()),
        }
    }

    /// `ensureFunIndReservedNamesAvailable` (Lean/Elab/PreDefinition/Main.lean:152), which the pin
    /// runs for every `group` of functions that call one another, in its order, before it asks
    /// whether they terminate. It has declared their `let rec` and `where` functions by then.
    pub(super) fn ensure_induction_names_available(
        &mut self,
        group: &[Name],
    ) -> Result<(), NatDefinitionElabError> {
        let [of_each, of_all] = INDUCTION_PRINCIPLES;
        let names = group.iter().map(|function| (function, of_each));
        for (function, suffix) in names.chain(group.first().map(|first| (first, of_all))) {
            self.tick()?;
            let taken = Name::str(function.clone(), suffix);
            if self.txn.env.contains(&taken) || self.local_function_lifting.declares(&taken) {
                return Err(error(ScopeError::ReservedNameTaken {
                    declaration: function.clone(),
                    taken,
                }));
            }
        }
        Ok(())
    }

    /// [`Self::ensure_induction_names_available`] for the definition whose body this is.
    pub(super) fn ensure_own_induction_names_available(
        &mut self,
    ) -> Result<(), NatDefinitionElabError> {
        let own = self.diagnostic_declaration.clone();
        self.ensure_induction_names_available(own.as_slice())
    }
}

/// Resolve a generated definition's source name using ordinary declaration policy.
/// This checks reserved auxiliaries and equation names but does not admit a declaration.
pub fn generated_definition_name(
    name: &Name,
    env: &Environment,
    kernel: Budget,
    scope: &SourceScope,
) -> Result<Name, NatDefinitionElabError> {
    let mut context = Context::scoped(env, kernel, scope)?;
    let name = context.enter_declaration(name)?;
    context.ensure_equation_names_available(&name)?;
    Ok(name)
}

/// Candidates only. The caller must use the same kernel/council publication as
/// an unscoped declaration; scope resolution cannot mint a checked declaration.
/// This raw candidate API omits source effects; source publication should use
/// [`elaborate_definition_with_effects`] instead.
pub fn elaborate_definition(
    syntax: &Syntax,
    env: &Environment,
    kernel: Budget,
    scope: &SourceScope,
) -> Result<Declaration, NatDefinitionElabError> {
    super::definition_scoped(syntax, env, kernel, scope)
}

/// Elaborate the candidate and its explicit source effects in one transaction.
/// The caller must check the declaration before installing any returned effect.
pub fn elaborate_definition_with_effects(
    syntax: &Syntax,
    env: &Environment,
    kernel: Budget,
    scope: &SourceScope,
) -> Result<super::ElaboratedDeclaration, NatDefinitionElabError> {
    super::definition_scoped_with_effects(syntax, env, kernel, scope)
}

/// Apply the same opaque-local checks used for equation types to a closed
/// expression, without publishing any change to the declaration or its scope.
/// A dependent let may remain when its body type cannot be reconstructed.
pub fn let_to_have(
    env: &Environment,
    kernel: Budget,
    value: &Expr,
    level_params: &[Name],
) -> Result<Expr, NatDefinitionElabError> {
    Context::new(env, kernel).let_to_have(value, level_params)
}

/// An `#eval` candidate (a generated definition) with names resolved in `scope`. As for
/// [`elaborate_definition`], only a candidate: the caller admits it like any other.
pub fn elaborate_evaluation(
    syntax: &Syntax,
    generated_name: Name,
    env: &Environment,
    kernel: Budget,
    scope: &SourceScope,
) -> Result<Declaration, NatDefinitionElabError> {
    super::evaluation::raw(syntax, generated_name, env, kernel, Some(scope))
}

/// A `#check` candidate with names resolved in `scope`, closed over the section variables its
/// term uses, and their positions in [`variables::SectionVariables::declared`], outermost first. The
/// candidate's value and type begin with one binder per position; a printer opens them again
/// to show the term as the pin does, with those variables free.
pub fn elaborate_check(
    syntax: &Syntax,
    generated_name: Name,
    env: &Environment,
    kernel: Budget,
    scope: &SourceScope,
) -> Result<(Declaration, Vec<usize>), NatDefinitionElabError> {
    super::query_scoped(syntax, generated_name, env, kernel, false, scope)
}

/// Independent checks at one source site. Only the decoded environment
/// indexes survive between checks. Each query starts with fresh locals,
/// metavariables, diagnostics and the full per-query budget.
pub struct CheckQueries<'a> {
    environment: &'a Environment,
    scope: &'a SourceScope,
    kernel: Budget,
    registry: crate::instances::RegistryCache,
    protected: crate::protected_names::ProtectedCache,
}

impl<'a> CheckQueries<'a> {
    pub fn new(environment: &'a Environment, scope: &'a SourceScope, kernel: Budget) -> Self {
        Self {
            environment,
            scope,
            kernel,
            registry: Default::default(),
            protected: Default::default(),
        }
    }

    /// Return a candidate with the same obligations as
    /// [`crate::elaborate_check_in_scope_with_budget`]. No candidate is cached.
    pub fn elaborate(
        &mut self,
        syntax: &Syntax,
        generated_name: Name,
    ) -> Result<(Declaration, Vec<usize>), NatDefinitionElabError> {
        let mut context = Context::scoped(self.environment, self.kernel, self.scope)
            .map_err(|error| crate::with_pin_unknown_name_wording(error, self.environment))?;
        context.registry_cache = self.registry.clone();
        context.txn.registry_cache = self.registry.clone();
        context.protected_cache = std::mem::take(&mut self.protected);
        let result = super::query_in(syntax, generated_name, &mut context, false);
        self.protected = context.protected_cache;
        result
            .map(|query| (query.declaration, query.section_variables))
            .map_err(|error| crate::with_pin_unknown_name_wording(error, self.environment))
    }
}

/// Elaborate an anonymous example as a definition candidate of any sort.
///
/// The pin's `mkDefViewOfExample` reuses ordinary definition elaboration, and
/// `elabMutualDef` discards its entire successor environment. This function
/// supplies only the candidate: callers must dual-check it in a scratch
/// successor, never publish it. The original example syntax remains intact.
pub fn elaborate_example(
    syntax: &Syntax,
    name: Name,
    env: &Environment,
    kernel: Budget,
    scope: &SourceScope,
) -> Result<Declaration, NatDefinitionElabError> {
    let mut context = Context::scoped(env, kernel, scope)?;
    example_in_context(syntax, name, &mut context)
}

/// [`elaborate_example`] with ordered auxiliary effects. Every theorem or native
/// axiom must be admitted into the scratch successor before its example owner.
pub fn elaborate_example_with_auxiliaries(
    syntax: &Syntax,
    name: Name,
    env: &Environment,
    kernel: Budget,
    scope: &SourceScope,
) -> Result<(Declaration, Vec<Declaration>), NatDefinitionElabError> {
    let mut context = Context::scoped(env, kernel, scope)?;
    context.native = scope.native.clone();
    context.allow_auxiliary_declarations = true;
    context.allow_inline_matchers = true;
    context.inline_matcher_as_auxiliary = true;
    let declaration = example_in_context(syntax, name, &mut context)?;
    Ok((
        declaration,
        std::mem::take(&mut context.auxiliary_declarations),
    ))
}

pub(super) fn example_in_context(
    syntax: &Syntax,
    name: Name,
    context: &mut Context,
) -> Result<Declaration, NatDefinitionElabError> {
    use fln_syntax::source::{BytePos, ByteSpan, SourceInfo};

    if !name.parent().is_anonymous() || !matches!(name.leaf_view(), LeafView::Num(_)) {
        return Err(NatDefinitionElabError::InvalidGeneratedCheckName);
    }
    // `mkDefViewOfExample` names the example `_example`, in any namespace, and auxiliaries
    // after it (vendored Lean/Elab/DefView.lean).
    context.aux_names = Some(super::tactics::AuxNames::new(
        Name::from_components(["_example"]),
        false,
    ));
    let declaration = expect_node(
        syntax,
        &parser_kind(&["Command", "declaration"]),
        2,
        "example declaration",
    )?;
    let modifiers = expect_node(
        &declaration[0],
        &parser_kind(&["Command", "declModifiers"]),
        7,
        "example modifiers",
    )?;
    // Attribute execution is a separate effect. Refuse unsupported modifiers
    // instead of silently losing an attribute failure when the scratch closes.
    super::doc_comment_slot(&modifiers[0])?;
    for (index, modifier) in modifiers.iter().enumerate().skip(1) {
        // `noncomputable` and `meta` say how an example is compiled, not what it means.
        if index == super::NONCOMPUTABLE_SLOT {
            super::compute_modifier_slot(modifier)?;
            continue;
        }
        expect_empty_null(modifier, "unmodified example")?;
    }
    let example = expect_node(
        &declaration[1],
        &parser_kind(&["Command", "example"]),
        3,
        "example",
    )?;
    expect_atom(&example[0], "example", "example keyword")?;
    let empty = || Syntax::node(Name::from_components(["null"]), Vec::new());
    let id = Syntax::node(
        parser_kind(&["Command", "declId"]),
        vec![
            Syntax::Ident {
                info: SourceInfo::None,
                raw_val: ByteSpan::empty_at(BytePos(0)).into(),
                val: name.clone(),
                preresolved: Vec::new(),
            },
            empty(),
        ],
    );
    let definition = Syntax::node(
        parser_kind(&["Command", "definition"]),
        vec![
            Syntax::Atom {
                info: SourceInfo::None,
                val: "def".into(),
            },
            id,
            example[1].clone(),
            example[2].clone(),
            empty(),
        ],
    );
    let candidate = Syntax::node(
        parser_kind(&["Command", "declaration"]),
        vec![declaration[0].clone(), definition],
    );
    super::definition_in_context_named(&candidate, context, Some(name), None)
}

/// Recognize the canonical command shape; elaboration still validates its body.
pub fn is_example(syntax: &Syntax) -> bool {
    matches!(syntax, Syntax::Node { kind, args, .. }
        if kind == &parser_kind(&["Command", "declaration"])
            && args.get(1).and_then(Syntax::kind)
                == Some(&parser_kind(&["Command", "example"])))
}

pub fn elaborate_record(
    syntax: &Syntax,
    env: &Environment,
    kernel: Budget,
    budget: crate::records::RecordBudget,
    scope: &SourceScope,
) -> Result<SourceRecord, NatDefinitionElabError> {
    record::elaborate_record_scoped(syntax, env, kernel, budget, scope)
}

pub fn elaborate_inductive(
    syntax: &Syntax,
    env: &Environment,
    kernel: Budget,
    budget: crate::records::RecordBudget,
    scope: &SourceScope,
) -> Result<Declaration, NatDefinitionElabError> {
    inductive::elaborate_inductive_scoped(syntax, env, kernel, budget, scope)
}

/// Preserve every quotation predecessor used by a data declaration's header
/// and constructor types. None of the returned candidates is published here.
pub fn elaborate_inductive_with_effects(
    syntax: &Syntax,
    env: &Environment,
    kernel: Budget,
    budget: crate::records::RecordBudget,
    scope: &SourceScope,
) -> Result<SourceInductive, NatDefinitionElabError> {
    inductive::elaborate_inductive_with_effects_scoped(syntax, env, kernel, budget, scope)
}

/// Elaborate a mutual family group into one candidate, with no provisional
/// global declarations. The caller must admit the whole result atomically.
pub fn elaborate_mutual_inductives(
    syntax: &[Syntax],
    env: &Environment,
    kernel: Budget,
    budget: crate::records::RecordBudget,
    scope: &SourceScope,
) -> Result<Declaration, NatDefinitionElabError> {
    inductive::elaborate_mutual(syntax, env, kernel, budget, scope)
}

pub fn elaborate_mutual_inductives_with_effects(
    syntax: &[Syntax],
    env: &Environment,
    kernel: Budget,
    budget: crate::records::RecordBudget,
    scope: &SourceScope,
) -> Result<SourceInductive, NatDefinitionElabError> {
    inductive::elaborate_mutual_with_effects(syntax, env, kernel, budget, scope)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn n(s: &str) -> Name {
        Name::from_components(s.split('.'))
    }

    #[test]
    fn independent_checks_survive_a_failed_query_without_sharing_inference() {
        let env = Environment::new();
        let scope = SourceScope::default();
        let mut checks = CheckQueries::new(&env, &scope, Budget::DEFAULT);
        for (index, input) in [
            "#check Type",
            "#check Missing",
            "#check Prop",
            "#check Type",
        ]
        .into_iter()
        .enumerate()
        {
            let parsed = fln_parse::parse_source_command(input.as_bytes()).unwrap();
            let name = Name::num(Name::anonymous(), index as u64);
            let expected = crate::elaborate_check_in_scope_with_budget(
                parsed.syntax(),
                name.clone(),
                &env,
                Budget::DEFAULT,
                &scope,
            );
            let observed = checks.elaborate(parsed.syntax(), name);
            assert_eq!(observed.is_ok(), index != 1, "{input}: {observed:?}");
            assert_eq!(observed, expected, "{input}");
        }
    }

    #[test]
    fn preresolved_exact_operand_requires_the_structural_kind_and_arity() {
        use fln_syntax::source::{ByteSpan, SourceInfo};
        use fln_syntax::tree::Preresolved;

        let check = |kind, args| {
            let mut context = Context::new(&Environment::new(), Budget::DEFAULT);
            let result = context.check_preresolved_pattern_syntax(&Syntax::node(kind, args));
            (result, context.txn.budget.heartbeats_consumed)
        };
        let exact = n("Lean.Parser.Tactic.exact");
        let lookalike = Name::from_components(["Lean.Parser", "Tactic", "exact"]);
        assert_eq!(exact.to_display_string(), lookalike.to_display_string());
        let keyword = Syntax::atom(SourceInfo::None, "exact");
        let operand = Syntax::Ident {
            info: SourceInfo::None,
            raw_val: ByteSpan::default().into(),
            val: n("shadow"),
            preresolved: vec![Preresolved::Decl {
                name: n("target"),
                fields: vec![],
            }],
        };
        assert_eq!(
            check(exact.clone(), vec![keyword.clone(), operand.clone()]),
            (Ok(()), 4)
        );
        // The stack visits the operand and its metadata before the keyword.
        for (kind, args) in [
            (lookalike, vec![keyword, operand.clone()]),
            (exact, vec![operand]),
        ] {
            let refusal = SourceInferenceError::PreresolvedReference {
                name: n("shadow"),
                feature: "pre-resolved identifiers in pattern or tactic syntax",
            };
            assert_eq!(check(kind, args), (Err(failure(refusal)), 3));
        }
    }

    #[test]
    fn source_locations_do_not_change_semantic_scope_equality() {
        let mut scope = SourceScope {
            source_site: Some(SourceSite::new(
                SourceText::from_utf8(b"\n#check Nat").unwrap(),
            )),
            ..SourceScope::default()
        };
        assert_eq!(scope, SourceScope::default());
        scope.source_site = Some(
            SourceSite::new(SourceText::from_utf8(b"\n\n#check Bool").unwrap())
                .at_offset(BytePos(2)),
        );
        assert_eq!(scope, SourceScope::default());
        scope.namespace = n("Different");
        assert_ne!(scope, SourceScope::default());
    }

    #[test]
    fn source_sites_map_normalized_syntax_after_original_crlf_boundaries() {
        let prefix = "-- π\r\n";
        let command = "#eval Id.run do\r\n  assert! false\r\n  return 42\r\n";
        let source = format!("{prefix}{command}");
        let site = SourceSite::new(SourceText::from_utf8(source.as_bytes()).unwrap())
            .at_offset(BytePos(prefix.len()));
        let local = BytePos(command.replace("\r\n", "\n").find("assert!").unwrap());
        let offset = site.syntax_offset(local).unwrap();
        let position = site.view.normalized().position_of(offset).unwrap();
        assert_eq!((position.line, position.scalar_column), (2, 2));
        assert_eq!(
            site.view.to_original(offset).0,
            source.find("assert!").unwrap()
        );
        assert_eq!(site.view.reconstruct_original(), source.as_bytes());

        let blank = SourceSite::new(SourceText::from_utf8(b"\r\n#check Nat").unwrap());
        let position = blank
            .view
            .normalized()
            .position_of(blank.syntax_offset(BytePos(1)).unwrap())
            .unwrap();
        assert_eq!((position.line, position.scalar_column), (1, 0));
    }

    /// The pin's `resolveGlobalName` consults `getAliases` beside declarations
    /// at each namespace and in each opened namespace; `_root_.x` is exact.
    #[test]
    fn export_aliases_resolve_beside_declarations_at_each_namespace() {
        let scope = SourceScope {
            namespace: n("Outer"),
            private_module: None,
            source_module: None,
            import_all_modules: Vec::new(),
            private_imports: None,
            private_names: None,
            source_site: None,
            public_declarations: false,
            expose_definitions: false,
            noncomputable_section: false,
            meta_declarations: false,
            opened: vec![n("O")],
            open_exclusions: BTreeMap::new(),
            explicit_opens: Vec::new(),
            universes: vec![],
            variables: variables::SectionVariables::default(),
            instance_scopes: crate::instances::scoped::ActiveScopes::default(),
            symm_scopes: crate::symm::ActiveScopes::default(),
            ext_scopes: crate::ext::ActiveScopes::default(),
            custom_eliminator_scopes: crate::custom_eliminators::ActiveScopes::default(),
            local_simp: Vec::new(),
            local_simp_erased: BTreeSet::new(),
            congr_theorems: Vec::new(),
            named_simp: simp::named::ActiveScopes::default(),
            local_reducibility: crate::reducibility::LocalReducibility::default(),
            frontier_recursors: false,
            arithmetic: None,
            bv_decide: None,
            norm_num: None,
            rewrite_index: None,
            grind_hook: None,
            subsumption_index: None,
            synod_faithful: false,
            computability: None,
            native: None,
            tactic_macros: None,
            simp_arg_lint: None,
            options: KVMap::new(),
            trace_sink: None,
        };
        let env = [
            "Decidable.decide",
            "Outer.mine",
            "Bool.not",
            "Other.not",
            "X.one",
            "Y.one",
        ]
        .into_iter()
        .fold(fln_env::environment::Environment::new(), |env, name| {
            env.add_decl(fln_env::constants::ConstantInfo::Axiom(
                fln_env::constants::AxiomVal {
                    base: fln_env::constants::ConstantVal {
                        name: n(name),
                        level_params: Vec::new(),
                        type_: fln_core::expr::Expr::sort(fln_core::level::Level::one()),
                    },
                    is_unsafe: false,
                },
            ))
            .unwrap()
        });
        let env = [
            ("decide", "Decidable.decide"),
            ("Outer.mine", "Bool.not"),
            ("O.neg", "Other.not"),
            ("two", "X.one"),
            ("two", "Y.one"),
        ]
        .into_iter()
        .fold(env, |env, (alias, target)| {
            crate::aliases::register(&env, &n(alias), &n(target)).unwrap()
        });
        let aliases = AliasTable::read(&env).unwrap();
        let resolve = |name: &str| {
            scope.resolve_with_aliases(
                &n(name),
                |x| env.contains(x),
                &aliases,
                &ProtectedNames::default(),
            )
        };
        // A root alias, as `export Decidable (decide)` in the root namespace.
        assert_eq!(resolve("decide").unwrap(), Some(n("Decidable.decide")));
        // At one namespace a declaration and an alias there are both candidates
        // (`resolveQualifiedName` returns `resolvedId :: aliases`), listed alias
        // first as the pin reports them. Pinned `lean` v4.32.0, 2026-10-06:
        // `namespace Outer` / `def neg : Nat := 2` / `export Other (neg)` /
        // `def x : Nat := neg` is "Ambiguous term neg", interpretations
        // `Other.neg`, `Outer.neg`.
        assert_eq!(
            resolve("mine"),
            Err(ScopeError::Ambiguous(
                n("mine"),
                vec![n("Bool.not"), n("Outer.mine")]
            ))
        );
        // An alias in an opened namespace is a candidate like a declaration.
        assert_eq!(resolve("neg").unwrap(), Some(n("Other.not")));
        // Two targets for one alias are a refusal, never a choice.
        assert!(matches!(resolve("two"), Err(ScopeError::Ambiguous(_, xs)) if xs.len() == 2));
        // `_root_.decide` names `decide` exactly: no declaration, so nothing.
        assert_eq!(resolve("_root_.decide").unwrap(), None);
        // The alias-free form is unchanged.
        assert_eq!(
            scope.resolve(&n("decide"), |x| env.contains(x)).unwrap(),
            None
        );
    }

    /// The pin's `resolveGlobalName` tiers (vendored `src/Lean/ResolveName.lean:194-217`,
    /// bead `fln-wh2j`): the current namespace and its parents first, never the root;
    /// then a non-atomic name exactly; then the root declaration pooled with every opened
    /// namespace's, listed root first and then most recently opened first, as the pin
    /// lists "Possible interpretations" (pinned `lean` v4.32.0, 2026-10-06: `open P`,
    /// `open Q` gives `_root_.foo`, `Q.foo`, `P.foo`).
    #[test]
    fn a_root_declaration_is_one_candidate_among_the_opened_ones() {
        let env = ["foo", "P.foo", "Q.foo", "A.foo", "Q.P.foo", "R.only"]
            .into_iter()
            .fold(fln_env::environment::Environment::new(), |env, name| {
                env.add_decl(fln_env::constants::ConstantInfo::Axiom(
                    fln_env::constants::AxiomVal {
                        base: fln_env::constants::ConstantVal {
                            name: n(name),
                            level_params: Vec::new(),
                            type_: fln_core::expr::Expr::sort(fln_core::level::Level::one()),
                        },
                        is_unsafe: false,
                    },
                ))
                .unwrap()
            });
        let scope = |namespace: &str, opened: &[&str]| SourceScope {
            namespace: if namespace.is_empty() {
                Name::anonymous()
            } else {
                n(namespace)
            },
            opened: opened.iter().map(|name| n(name)).collect(),
            open_exclusions: BTreeMap::new(),
            ..SourceScope::default()
        };
        let resolve =
            |scope: &SourceScope, name: &str| scope.resolve(&n(name), |x| env.contains(x));
        // The root declaration and an opened one: both, root first.
        assert_eq!(
            resolve(&scope("", &["P"]), "foo"),
            Err(ScopeError::Ambiguous(n("foo"), vec![n("foo"), n("P.foo")]))
        );
        // Two opened namespaces: the most recently opened is listed first.
        assert_eq!(
            resolve(&scope("", &["P", "Q"]), "foo"),
            Err(ScopeError::Ambiguous(
                n("foo"),
                vec![n("foo"), n("Q.foo"), n("P.foo")]
            ))
        );
        // A name only an opened namespace provides, and one only the root provides.
        assert_eq!(resolve(&scope("", &["R"]), "only"), Ok(Some(n("R.only"))));
        assert_eq!(resolve(&scope("", &["R"]), "foo"), Ok(Some(n("foo"))));
        // The current namespace is found before the root and the opened namespaces.
        assert_eq!(resolve(&scope("A", &["P"]), "foo"), Ok(Some(n("A.foo"))));
        // A non-atomic name naming a declaration exactly is that declaration, before
        // an opened namespace's `Q.P.foo` (`resolveExact`).
        assert_eq!(resolve(&scope("", &["Q"]), "P.foo"), Ok(Some(n("P.foo"))));
        // `_root_.foo` names `foo` exactly.
        assert_eq!(
            resolve(&scope("", &["P"]), "_root_.foo"),
            Ok(Some(n("foo")))
        );
    }

    /// The pin's `resolveQualifiedName`: an atomic `id` never reaches a protected
    /// `ns ++ id` through the current namespace, its parents or an opened
    /// namespace, and `getAliases ... (skipProtected := id.isAtomic)` drops a
    /// protected alias target. Non-atomic names and the root's exact match are
    /// unaffected (vendored `src/Lean/ResolveName.lean`).
    #[test]
    fn protected_declarations_are_held_back_from_atomic_names_only() {
        let env = [
            "Nat.add",
            "Nat.pred",
            "Lean.SourceInfo.none",
            "Outer.Nat.sub",
            "top",
        ]
        .into_iter()
        .fold(fln_env::environment::Environment::new(), |env, name| {
            env.add_decl(fln_env::constants::ConstantInfo::Axiom(
                fln_env::constants::AxiomVal {
                    base: fln_env::constants::ConstantVal {
                        name: n(name),
                        level_params: Vec::new(),
                        type_: fln_core::expr::Expr::sort(fln_core::level::Level::one()),
                    },
                    is_unsafe: false,
                },
            ))
            .unwrap()
        });
        let env = [("plus", "Nat.add"), ("Q.plus", "Nat.add")]
            .into_iter()
            .fold(env, |env, (alias, target)| {
                crate::aliases::register(&env, &n(alias), &n(target)).unwrap()
            });
        let env = crate::protected_names::register_module(
            &env,
            &[
                n("Nat.add"),
                n("Lean.SourceInfo.none"),
                n("Outer.Nat.sub"),
                n("top"),
            ],
        )
        .unwrap();
        let aliases = AliasTable::read(&env).unwrap();
        let protected = ProtectedNames::read(&env).unwrap();
        let scope = |namespace: &str, opened: &[&str]| SourceScope {
            private_module: None,
            source_module: None,
            import_all_modules: Vec::new(),
            private_imports: None,
            private_names: None,
            source_site: None,
            public_declarations: false,
            expose_definitions: false,
            noncomputable_section: false,
            meta_declarations: false,
            namespace: n(namespace),
            opened: opened.iter().map(|o| n(o)).collect(),
            open_exclusions: BTreeMap::new(),
            explicit_opens: Vec::new(),
            universes: vec![],
            variables: variables::SectionVariables::default(),
            instance_scopes: crate::instances::scoped::ActiveScopes::default(),
            symm_scopes: crate::symm::ActiveScopes::default(),
            ext_scopes: crate::ext::ActiveScopes::default(),
            custom_eliminator_scopes: crate::custom_eliminators::ActiveScopes::default(),
            local_simp: Vec::new(),
            local_simp_erased: BTreeSet::new(),
            congr_theorems: Vec::new(),
            named_simp: simp::named::ActiveScopes::default(),
            local_reducibility: crate::reducibility::LocalReducibility::default(),
            frontier_recursors: false,
            arithmetic: None,
            bv_decide: None,
            norm_num: None,
            rewrite_index: None,
            grind_hook: None,
            subsumption_index: None,
            synod_faithful: false,
            computability: None,
            native: None,
            tactic_macros: None,
            simp_arg_lint: None,
            options: KVMap::new(),
            trace_sink: None,
        };
        let resolve = |scope: &SourceScope, name: &str, protected: &ProtectedNames| {
            scope.resolve_with_aliases(&n(name), |x| env.contains(x), &aliases, protected)
        };
        let none = ProtectedNames::default();
        // `open Nat`: `add` is held back, `pred` is not, `Nat.add` is exact.
        let open_nat = scope("", &["Nat"]);
        assert_eq!(resolve(&open_nat, "add", &protected).unwrap(), None);
        assert_eq!(
            resolve(&open_nat, "add", &none).unwrap(),
            Some(n("Nat.add"))
        );
        assert_eq!(
            resolve(&open_nat, "pred", &protected).unwrap(),
            Some(n("Nat.pred"))
        );
        assert_eq!(
            resolve(&open_nat, "Nat.add", &protected).unwrap(),
            Some(n("Nat.add"))
        );
        // Inside `namespace Nat` the same: the pin applies the test at each namespace.
        let in_nat = scope("Nat", &[]);
        assert_eq!(resolve(&in_nat, "add", &protected).unwrap(), None);
        assert_eq!(resolve(&in_nat, "add", &none).unwrap(), Some(n("Nat.add")));
        // A held-back name at an inner namespace does not stop the walk outward:
        // `Outer.Nat.sub` is protected, and `Nat.sub` (non-atomic) is unaffected.
        let in_outer_nat = scope("Outer.Nat", &[]);
        assert_eq!(resolve(&in_outer_nat, "sub", &protected).unwrap(), None);
        assert_eq!(
            resolve(&scope("Outer", &[]), "Nat.sub", &protected).unwrap(),
            Some(n("Outer.Nat.sub"))
        );
        // A non-atomic suffix reaches a protected declaration through `open`.
        let open_lean = scope("", &["Lean"]);
        assert_eq!(
            resolve(&open_lean, "SourceInfo.none", &protected).unwrap(),
            Some(n("Lean.SourceInfo.none"))
        );
        assert_eq!(
            resolve(&scope("", &["Lean.SourceInfo"]), "none", &protected).unwrap(),
            None
        );
        // An alias to a protected declaration is dropped for an atomic name only.
        assert_eq!(resolve(&open_nat, "plus", &protected).unwrap(), None);
        assert_eq!(
            resolve(&open_nat, "plus", &none).unwrap(),
            Some(n("Nat.add"))
        );
        assert_eq!(
            resolve(&open_nat, "Q.plus", &protected).unwrap(),
            Some(n("Nat.add"))
        );
        // The root's exact match has no protection test.
        assert_eq!(
            resolve(&open_nat, "top", &protected).unwrap(),
            Some(n("top"))
        );
    }

    #[test]
    fn namespace_prefixes_root_escapes_and_ambiguous_opens_have_distinct_rules() {
        let scope = SourceScope {
            private_module: None,
            source_module: None,
            import_all_modules: Vec::new(),
            private_imports: None,
            private_names: None,
            source_site: None,
            public_declarations: false,
            expose_definitions: false,
            noncomputable_section: false,
            meta_declarations: false,
            namespace: n("Outer.Inner"),
            opened: vec![n("A"), n("B"), n("A")],
            open_exclusions: BTreeMap::new(),
            explicit_opens: Vec::new(),
            universes: vec![],
            variables: variables::SectionVariables::default(),
            instance_scopes: crate::instances::scoped::ActiveScopes::default(),
            symm_scopes: crate::symm::ActiveScopes::default(),
            ext_scopes: crate::ext::ActiveScopes::default(),
            custom_eliminator_scopes: crate::custom_eliminators::ActiveScopes::default(),
            local_simp: Vec::new(),
            local_simp_erased: BTreeSet::new(),
            congr_theorems: Vec::new(),
            named_simp: simp::named::ActiveScopes::default(),
            local_reducibility: crate::reducibility::LocalReducibility::default(),
            frontier_recursors: false,
            arithmetic: None,
            bv_decide: None,
            norm_num: None,
            rewrite_index: None,
            grind_hook: None,
            subsumption_index: None,
            synod_faithful: false,
            computability: None,
            native: None,
            tactic_macros: None,
            simp_arg_lint: None,
            options: KVMap::new(),
            trace_sink: None,
        };
        let names = [n("Outer.x"), n("A.x"), n("B.x"), n("A.y"), n("B.y"), n("x")];
        let resolve = |name: &str| scope.resolve(&n(name), |x| names.contains(x));
        assert_eq!(resolve("x").unwrap(), Some(n("Outer.x")));
        assert_eq!(resolve("_root_.x").unwrap(), Some(n("x")));
        assert!(matches!(resolve("y"), Err(ScopeError::Ambiguous(_, xs)) if xs.len() == 2));
        assert_eq!(
            scope.declaration_name(&n("Nested.f")).unwrap(),
            n("Outer.Inner.Nested.f")
        );
        assert_eq!(scope.declaration_name(&n("_root_.f")).unwrap(), n("f"));
        assert_eq!(
            components(&Name::from_components(["A.B"])).unwrap(),
            vec!["A.B"]
        );
    }
}
