//! Typed persistent source metadata, encoded by the ordinary metered writer.
//!
//! This is data construction, not admission. Consumers must still recheck the
//! declarations before activating these registrations. All supporting names,
//! arrays and records share the module's object and byte budgets.
use super::*;
use crate::source_extension_format as layout;
use crate::source_extensions::macros::MacroEntry;
use crate::source_extensions::parsers::{LeadingIdentBehavior, ParserEntry, ParserEntryKind};
use crate::source_extensions::{
    AliasEntry, ClassEntry, CoeEntry, CongrEntry, CustomEliminatorEntry, DefaultEntry,
    DeprecationEntry, DiscrTreeKey, ExportedAxiomsEntry, ExtEntry, ExternAttribute, ExternEntry,
    GrindPatternEntry, ImplementedByEntry, InlineEntry, InstanceEntry, OriginalConstKindEntry,
    ParserAttributeEntry, ProjectionEntry, ReducibilityEntry, ReducibilityExtraEntry, SimpEntry,
    SimpKind, SimpTheorem, StructureEntry, StructureField, StructureParent, SymmEntry,
    SyntaxDeprecationEntry,
};
use std::collections::HashSet;

mod aliases;
mod coercions;
mod compiler;
mod congr;
mod custom_eliminators;
mod defaults;
mod deprecations;
mod equations;
mod executable;
mod exported_axioms;
mod ext;
mod grammar;
mod grind;
mod inlining;
mod instances;
mod macros;
mod namespaces;
mod no_confusion;
mod original_const_kinds;
mod projections;
mod reducibility;
mod simp;
mod structures;
mod symm;

pub use compiler::{CompilerData, CompilerSignature, PureCompilerSignature};

#[derive(Debug, Clone, Default)]
pub struct SourceMetadata {
    /// Explicit module-owned namespace registrations, independent of aliases.
    pub namespaces: Vec<Name>,
    /// Chronological global/scoped parser registrations. This writes data only:
    /// referenced parser declarations still require checked ownership and code.
    pub parsers: Vec<ParserEntry>,
    /// Explicit chronological parser attribute builder registrations. A category
    /// row alone does not imply one. These records install no native handlers.
    pub parser_attributes: Vec<ParserAttributeEntry>,
    /// Chronological global/scoped macro registrations. These name separately
    /// checked executable declarations; the journal itself grants no authority.
    pub macros: Vec<MacroEntry>,
    /// Owned declaration-level `meta` annotations, sorted by Name.quickLt.
    /// These do not grant code authority or supply an implementation.
    pub meta: Vec<Name>,
    /// Compiled meta closure. The caller includes this journal only in the
    /// private companion, matching the pin's MetaAttr export policy.
    pub decl_meta: Vec<Name>,
    /// Exact original kinds for owned declarations whose exported interfaces
    /// changed kind. Callers retain the same map in all logical companions.
    pub original_const_kinds: Vec<OriginalConstKindEntry>,
    /// The axioms behind every declaration that importers see. Callers retain the same rows in
    /// all logical companions.
    pub exported_axioms: Vec<ExportedAxiomsEntry>,
    pub classes: Vec<ClassEntry>,
    /// Chronological global/scoped entries, retaining repeated priority updates.
    pub instances: Vec<InstanceEntry>,
    /// Chronological module-owned defaults, preserving repeated registrations
    /// and rows for candidates whose declarations belong to imported modules.
    pub defaults: Vec<DefaultEntry>,
    /// Chronological default simp registrations, retaining proof orientation,
    /// scopes, priorities and the pin's discrimination-tree paths.
    pub simp: Vec<SimpEntry>,
    /// Chronological named method-specification rules. Their separate extension
    /// preserves scope, phase and ordering without adding them to default simp.
    pub method_specs_simp: Vec<SimpEntry>,
    /// Chronological module-owned `export` aliases, including imported targets.
    pub aliases: Vec<AliasEntry>,
    /// The module's own `protected` declarations: the pin's `protectedExt`
    /// entries, one `Name` each. They are written sorted by `Name.quickLt`, the
    /// order the pin's `isTagged` binary-searches, so the pinned Reference
    /// reading this module answers `isProtected` correctly.
    pub protected: Vec<Name>,
    /// This module's own internally generated auxiliary recursors, written as
    /// the pin's `auxRecExt` tag array in `Name.quickLt` order.
    pub aux_recursors: Vec<Name>,
    /// Owned expected-type elaboration tags, written in the pin's Name.quickLt order.
    pub elab_as_elim: Vec<Name>,
    /// Owned constructor-specific/sparse cases-on tags, kept separate from aux_recursors.
    pub sparse_cases_on: Vec<Name>,
    /// Module-owned `Lean.noncomputableExt` tags, sorted by `Name.quickLt`.
    pub noncomputable: Vec<Name>,
    /// Owned nonrecursive inductive `[unbox]` tags in the pin's `Name.quickLt` order.
    pub unbox: Vec<Name>,
    /// Owned closed-call extraction/CSE inhibition tags, sorted by Name.quickLt.
    pub never_extract: Vec<Name>,
    /// Owned `[coe_decl]` elaboration tags, sorted by the pin's Name.quickLt.
    /// These are independent of the coercion printer's scoped CoeFnInfo rows.
    pub coe_decls: Vec<Name>,
    /// Owned extern result ABI tags, sorted by the pin's Name.quickLt.
    pub tagged_returns: Vec<Name>,
    /// Owned logical computed-field definitions, sorted by the pin's Name.quickLt.
    pub computed_fields: Vec<Name>,
    /// Owned exposed definitions carrying `[match_pattern]`, sorted by `Name.quickLt`.
    /// These tags only select bodies for ordinary checked pattern elaboration.
    pub match_patterns: Vec<Name>,
    /// Local disjoint matchers, in declaration order.
    pub matcher_infos: Vec<crate::source_extensions::MatcherInfoEntry>,
    /// Chronological global/scoped symmetry registrations with their original paths.
    /// Targets may be dependency declarations and repeated entries remain ordered.
    pub symms: Vec<SymmEntry>,
    /// Chronological global/scoped extensionality registrations with their priorities and paths.
    /// Targets may be dependency declarations and repeated entries remain ordered.
    pub exts: Vec<ExtEntry>,
    /// Chronological global/scoped `simp` congruence registrations with their target functions,
    /// hypothesis positions, and priorities.
    pub congrs: Vec<CongrEntry>,
    /// Chronological global/scoped custom `cases`/`induction` eliminator registrations.
    pub custom_eliminators: Vec<CustomEliminatorEntry>,
    /// Chronological global user patterns in the pin's normalized wire form.
    /// Each row is one simultaneous group; repeated rows are not deduplicated.
    pub grind_patterns: Vec<GrindPatternEntry>,
    /// Chronological coercion printing metadata, including updates to imported declarations.
    /// Repeated registrations stay ordered so the final row supplies the active metadata.
    pub coercions: Vec<CoeEntry>,
    /// Owned plain `pp_using_anonymous_constructor` tags, sorted by `Name.quickLt`.
    pub pp_anonymous_constructor: Vec<Name>,
    /// Owned `pp_nodot` tags, sorted by `Name.quickLt`.
    pub pp_nodot: Vec<Name>,
    /// Owned definitional-equality tags. The pin's defeq attribute also records
    /// backward_defeq; emit both sorted tag arrays, never just the subset.
    /// These flags are metadata, not a certificate of equality.
    pub defeq: Vec<Name>,
    /// Additional owned backward-definitional tags, including generated
    /// equation lemmas that are not strict `defeq` theorems. The exported
    /// backward array is the union with `defeq`; overlap between arrays is valid.
    pub backward_defeq: Vec<Name>,
    /// This module's final status for each owned declaration. The writer sorts
    /// these by Name.quickLt for the pin's per-module binary search.
    pub reducibility: Vec<ReducibilityEntry>,
    /// Chronological overrides in the pin's scoped extra map. Repeated updates
    /// remain ordered and are never folded into the owned core map.
    pub reducibility_extra: Vec<ReducibilityExtraEntry>,
    /// Final inlining kind for each module-owned declaration, written as the
    /// pin's `inlineAttrs` enum map in `Name.quickLt` order.
    pub inline: Vec<InlineEntry>,
    /// Final executable replacement for each owned declaration, sorted by
    /// `Name.quickLt` for the pin's parametric-attribute lookup.
    pub implemented_by: Vec<ImplementedByEntry>,
    /// Final extern attribute per owned declaration. Preserve backend order,
    /// entry kinds and an explicitly empty list; these convey no ABI authority.
    pub externs: Vec<ExternAttribute>,
    /// Module-owned deprecation parameters, sorted by the pin's Name.quickLt.
    pub deprecations: Vec<DeprecationEntry>,
    /// Syntax deprecations are replayed in registration order.
    pub syntax_deprecations: Vec<SyntaxDeprecationEntry>,
    /// Sparse, per-declaration options for lazy equation theorem generation.
    pub equation_options: Vec<(Name, fln_core::options::EquationOptions)>,
    /// Module-owned structure interfaces, including physical parent subobjects.
    /// The writer preserves field/parent order and sorts only the pin's indexes.
    pub structures: Vec<StructureEntry>,
    /// Owned, checked projection descriptions, sorted by Name.quickLt on disk.
    /// The from_class bit records the generated receiver, not later class tags.
    pub projections: Vec<ProjectionEntry>,
    /// Compiler descriptors for the module's generated no-confusion definitions.
    pub no_confusion: Vec<crate::source_extensions::NoConfusionEntry>,
    /// Exact compiled calling conventions, with opaque IR headers for downstream
    /// compilation. Empty on declaration-only builds. These are serialized data,
    /// not evidence of admission, termination, or an executable implementation.
    pub compiler_signatures: Vec<CompilerSignature>,
    /// Full executable meta definitions embedded in the logical declMapExt.
    /// Each must match a supplied compiler signature. The caller owns checked
    /// source provenance, phase selection, and the complete executable closure.
    pub meta_ir: Vec<crate::ir::IrDecl>,
    /// Compiler caches for supported owned inductives, including recursive
    /// and uniformly parameterized families. These describe constructor
    /// layouts and are useful even on declaration-only builds.
    pub compiler_data: Vec<CompilerData>,
}

/// Encode source journals and the namespaces implied by local declarations.
/// Empty journals with no qualified local declarations retain the original
/// basic-module bytes. Explicit empty namespaces need a source namespace journal
/// and are not inferred here; imported declarations are not re-exported.
pub fn encode_module_with_source_metadata(
    input: ModuleWriteInput<'_>,
    metadata: &SourceMetadata,
    header: OleanWriteHeader<'_>,
    budget: WriteBudget,
) -> WResult<EncodedModule> {
    encode_module_metadata(input, Some(metadata), header, budget)
}

impl Encoder {
    fn source_indices(&mut self, values: &[u32]) -> WResult<Obj> {
        // Check the array's storage before allocating the temporary field list.
        self.source_array_bound(values.len())?;
        let mut seen = HashSet::new();
        let mut fields = Vec::new();
        for &value in values {
            if !seen.insert(value) {
                return Err(WriteError::Contract {
                    what: "duplicate source metadata index",
                });
            }
            fields.push(self.nat_u64(u64::from(value))?);
        }
        self.array(fields)
    }

    fn source_array_bound(&self, count: usize) -> WResult<()> {
        let bytes = u64::try_from(count)
            .ok()
            .and_then(|count| count.checked_mul(8))
            .and_then(|bytes| bytes.checked_add(24))
            .and_then(|bytes| bytes.checked_add(self.bytes))
            .ok_or(WriteError::Contract {
                what: "source metadata array size overflows",
            })?;
        if bytes > self.budget.max_bytes {
            return Err(WriteError::Budget {
                resource: WriteResource::Bytes,
                limit: self.budget.max_bytes,
                attempted: bytes,
            });
        }
        Ok(())
    }

    /// Determine emptiness from the actual blocks. A second list of journal
    /// fields can silently discard metadata in modules without namespaces.
    pub(super) fn source_entries(
        &mut self,
        constants: &[ConstantInfo],
        metadata: &SourceMetadata,
    ) -> WResult<Option<Obj>> {
        let mut blocks = self.source_blocks(metadata)?;
        if let Some(block) = namespaces::source_block(self, constants, metadata)? {
            blocks.push(block);
        }
        if blocks.is_empty() {
            return Ok(None);
        }
        self.array(blocks).map(Some)
    }

    fn source_blocks(&mut self, metadata: &SourceMetadata) -> WResult<Vec<Obj>> {
        let mut blocks = Vec::new();
        if !metadata.parsers.is_empty() {
            blocks.push(self.parser_block(&metadata.parsers)?);
        }
        if !metadata.parser_attributes.is_empty() {
            blocks.push(self.parser_attribute_block(&metadata.parser_attributes)?);
        }
        if !metadata.macros.is_empty() {
            blocks.push(self.macro_block(&metadata.macros)?);
        }
        if !metadata.meta.is_empty() {
            blocks.push(self.tagged_names_block_named(
                &crate::source_extensions::meta_extension_name(),
                &metadata.meta,
                "anonymous or duplicate meta declaration",
            )?);
        }
        if !metadata.decl_meta.is_empty() {
            blocks.push(self.tagged_names_block_named(
                &crate::source_extensions::decl_meta_extension_name(),
                &metadata.decl_meta,
                "anonymous or duplicate compiled meta declaration",
            )?);
        }
        if !metadata.original_const_kinds.is_empty() {
            blocks.push(self.original_const_kinds_block(&metadata.original_const_kinds)?);
        }
        if !metadata.exported_axioms.is_empty() {
            blocks.push(self.exported_axioms_block(&metadata.exported_axioms)?);
        }
        if !metadata.classes.is_empty() {
            blocks.push(self.class_block(&metadata.classes)?);
        }
        if !metadata.instances.is_empty() {
            blocks.push(self.instance_block(&metadata.instances)?);
        }
        if !metadata.defaults.is_empty() {
            blocks.push(self.default_block(&metadata.defaults)?);
        }
        if !metadata.simp.is_empty() {
            blocks.push(self.simp_block(
                &Name::from_components(layout::SIMP_EXTENSION.split('.')),
                &metadata.simp,
            )?);
        }
        if !metadata.method_specs_simp.is_empty() {
            blocks.push(self.simp_block(
                &crate::source_extensions::method_specs_simp_extension_name(),
                &metadata.method_specs_simp,
            )?);
        }
        if !metadata.symms.is_empty() {
            blocks.push(self.symm_block(&metadata.symms)?);
        }
        if !metadata.exts.is_empty() {
            blocks.push(self.ext_block(&metadata.exts)?);
        }
        if !metadata.congrs.is_empty() {
            blocks.push(self.congr_block(&metadata.congrs)?);
        }
        if !metadata.custom_eliminators.is_empty() {
            blocks.push(self.custom_eliminators_block(&metadata.custom_eliminators)?);
        }
        if !metadata.grind_patterns.is_empty() {
            blocks.push(self.grind_block(&metadata.grind_patterns)?);
        }
        if !metadata.coercions.is_empty() {
            blocks.push(self.coercion_block(&metadata.coercions)?);
        }
        if !metadata.aliases.is_empty() {
            blocks.push(self.alias_block(&metadata.aliases)?);
        }
        if !metadata.equation_options.is_empty() {
            blocks.push(self.equation_options_block(&metadata.equation_options)?);
        }
        if !metadata.deprecations.is_empty() {
            blocks.push(self.deprecation_block(&metadata.deprecations)?);
        }
        if !metadata.syntax_deprecations.is_empty() {
            blocks.push(self.syntax_deprecation_block(&metadata.syntax_deprecations)?);
        }
        if !metadata.structures.is_empty() {
            blocks.push(self.structure_block(&metadata.structures)?);
        }
        if !metadata.projections.is_empty() {
            blocks.push(self.projection_block(&metadata.projections)?);
        }
        if !metadata.no_confusion.is_empty() {
            blocks.push(self.no_confusion_block(&metadata.no_confusion)?);
        }
        if !metadata.compiler_signatures.is_empty() || !metadata.meta_ir.is_empty() {
            blocks.extend(self.compiler_blocks(&metadata.compiler_signatures, &metadata.meta_ir)?);
        }
        if !metadata.compiler_data.is_empty() {
            blocks.extend(self.compiler_data_blocks(&metadata.compiler_data)?);
        }
        if !metadata.protected.is_empty() {
            blocks.push(self.tagged_names_block(
                layout::PROTECTED_EXTENSION,
                &metadata.protected,
                "anonymous or duplicate protected declaration",
            )?);
        }
        if !metadata.aux_recursors.is_empty() {
            blocks.push(self.tagged_names_block(
                layout::AUX_RECURSOR_EXTENSION,
                &metadata.aux_recursors,
                "anonymous or duplicate auxiliary recursor",
            )?);
        }
        if !metadata.elab_as_elim.is_empty() {
            blocks.push(self.tagged_names_block(
                layout::ELAB_AS_ELIM_EXTENSION,
                &metadata.elab_as_elim,
                "anonymous or duplicate elab_as_elim declaration",
            )?);
        }
        if !metadata.sparse_cases_on.is_empty() {
            blocks.push(self.tagged_names_block_named(
                &crate::source_extensions::sparse_cases_on_extension_name(),
                &metadata.sparse_cases_on,
                "anonymous or duplicate sparse cases-on declaration",
            )?);
        }
        if !metadata.reducibility.is_empty() {
            blocks.push(self.reducibility_block(&metadata.reducibility)?);
        }
        if !metadata.reducibility_extra.is_empty() {
            blocks.push(self.reducibility_extra_block(&metadata.reducibility_extra)?);
        }
        if !metadata.inline.is_empty() {
            blocks.push(self.inline_block(&metadata.inline)?);
        }
        if !metadata.implemented_by.is_empty() {
            blocks.push(self.implemented_by_block(&metadata.implemented_by)?);
        }
        if !metadata.externs.is_empty() {
            blocks.push(self.extern_block(&metadata.externs)?);
        }
        if !metadata.noncomputable.is_empty() {
            blocks.push(self.tagged_names_block(
                layout::NONCOMPUTABLE_EXTENSION,
                &metadata.noncomputable,
                "anonymous or duplicate noncomputable declaration",
            )?);
        }
        if !metadata.unbox.is_empty() {
            blocks.push(self.tagged_names_block(
                layout::UNBOX_EXTENSION,
                &metadata.unbox,
                "anonymous or duplicate unbox declaration",
            )?);
        }
        if !metadata.never_extract.is_empty() {
            blocks.push(self.tagged_names_block(
                layout::NEVER_EXTRACT_EXTENSION,
                &metadata.never_extract,
                "anonymous or duplicate never-extract declaration",
            )?);
        }
        if !metadata.coe_decls.is_empty() {
            blocks.push(self.tagged_names_block(
                layout::COE_DECL_EXTENSION,
                &metadata.coe_decls,
                "anonymous or duplicate coercion expansion declaration",
            )?);
        }
        if !metadata.tagged_returns.is_empty() {
            blocks.push(self.tagged_names_block_named(
                &crate::source_extensions::tagged_return_extension_name(),
                &metadata.tagged_returns,
                "anonymous or duplicate tagged-return declaration",
            )?);
        }
        if !metadata.computed_fields.is_empty() {
            blocks.push(self.tagged_names_block(
                layout::COMPUTED_FIELD_EXTENSION,
                &metadata.computed_fields,
                "anonymous or duplicate computed-field declaration",
            )?);
        }
        if !metadata.matcher_infos.is_empty() {
            blocks.push(self.matcher_block(&metadata.matcher_infos)?);
        }
        if !metadata.match_patterns.is_empty() {
            blocks.push(self.tagged_names_block(
                layout::MATCH_PATTERN_EXTENSION,
                &metadata.match_patterns,
                "anonymous or duplicate match-pattern declaration",
            )?);
        }
        if !metadata.pp_anonymous_constructor.is_empty() {
            blocks.push(self.tagged_names_block(
                layout::PP_ANONYMOUS_CONSTRUCTOR_EXTENSION,
                &metadata.pp_anonymous_constructor,
                "anonymous or duplicate pp_using_anonymous_constructor declaration",
            )?);
        }
        if !metadata.pp_nodot.is_empty() {
            blocks.push(self.tagged_names_block(
                layout::PP_NODOT_EXTENSION,
                &metadata.pp_nodot,
                "anonymous or duplicate pp_nodot declaration",
            )?);
        }
        if !metadata.defeq.is_empty() {
            blocks.push(self.tagged_names_block(
                layout::DEFEQ_EXTENSION,
                &metadata.defeq,
                "anonymous or duplicate definitional-equality declaration",
            )?);
        }
        if !metadata.defeq.is_empty() || !metadata.backward_defeq.is_empty() {
            let count = metadata
                .defeq
                .len()
                .checked_add(metadata.backward_defeq.len())
                .ok_or(WriteError::Contract {
                    what: "backward-definitional tag count overflow",
                })?;
            self.source_array_bound(count)?;
            let mut backward = metadata.defeq.clone();
            let mut union: HashSet<_> = metadata.defeq.iter().collect();
            let mut supplied = HashSet::new();
            for name in &metadata.backward_defeq {
                if name.is_anonymous() || !supplied.insert(name) {
                    return Err(WriteError::Contract {
                        what: "anonymous or duplicate backward-definitional declaration",
                    });
                }
                if union.insert(name) {
                    backward.push(name.clone());
                }
            }
            blocks.push(self.tagged_names_block(
                layout::BACKWARD_DEFEQ_EXTENSION,
                &backward,
                "anonymous or duplicate backward-definitional declaration",
            )?);
        }
        Ok(blocks)
    }

    fn matcher_block(
        &mut self,
        rows: &[crate::source_extensions::MatcherInfoEntry],
    ) -> WResult<Obj> {
        use crate::source_extensions::MATCHER_INFO_EXTENSION;

        self.source_array_bound(rows.len())?;
        let mut names = HashSet::new();
        let mut entries = Vec::with_capacity(rows.len());
        // Overlaps wraps a HashMap. Its empty representation is shared by
        // all disjoint matches, but is still a real map the reader can query.
        let zeros = |count| (0..count).map(|_| Obj::mk_nat(0)).collect::<Vec<_>>();
        let buckets = self.array(zeros(layout::MATCHER_EMPTY_BUCKETS))?;
        let overlaps = self.ctor(0, vec![Obj::mk_nat(0), buckets], &[])?;
        for row in rows {
            self.source_array_bound(row.discr_h_names.len())?;
            self.source_array_bound(row.alt_infos.len())?;
            if row.matcher.is_anonymous()
                || !names.insert(&row.matcher)
                || row.num_discrs == 0
                || row.discr_h_names.len() != row.num_discrs as usize
                || row.discr_h_names.iter().any(Option::is_some)
                || row.alt_infos.is_empty()
            {
                return Err(WriteError::Contract {
                    what: "invalid, duplicate or unsupported matcher information",
                });
            }
            let mut alternatives = Vec::with_capacity(row.alt_infos.len());
            for alt in &row.alt_infos {
                if alt.num_overlaps != 0 || alt.has_unit_thunk != (alt.num_fields == 0) {
                    return Err(WriteError::Contract {
                        what: "overlapping or malformed matcher alternative",
                    });
                }
                let mut fields = zeros(layout::MATCHER_ALT_POINTERS);
                fields[layout::MATCHER_ALT_NUM_FIELDS] = self.nat_u64(alt.num_fields.into())?;
                fields[layout::MATCHER_ALT_NUM_OVERLAPS] = self.nat_u64(alt.num_overlaps.into())?;
                let mut scalar = [0; layout::MATCHER_ALT_SCALAR_BYTES];
                scalar[layout::MATCHER_ALT_HAS_UNIT_THUNK_SCALAR] = alt.has_unit_thunk.into();
                alternatives.push(self.ctor(0, fields, &scalar)?);
            }
            let mut info = zeros(layout::MATCHER_INFO_POINTERS);
            info[layout::MATCHER_INFO_NUM_PARAMS] = self.nat_u64(row.num_params.into())?;
            info[layout::MATCHER_INFO_NUM_DISCRS] = self.nat_u64(row.num_discrs.into())?;
            info[layout::MATCHER_INFO_ALT_INFOS] = self.array(alternatives)?;
            info[layout::MATCHER_INFO_U_ELIM_POS_OPTION] = if let Some(pos) = row.u_elim_pos {
                let mut fields = zeros(layout::OPTION_SOME_POINTERS);
                fields[layout::OPTION_SOME_VAL] = self.nat_u64(pos.into())?;
                self.ctor(layout::OPTION_SOME, fields, &[])?
            } else {
                Obj::mk_nat(layout::OPTION_NONE)
            };
            // DiscrInfo is an unboxed Option Name.
            let discriminants = row
                .discr_h_names
                .iter()
                .map(|_| Obj::mk_nat(layout::OPTION_NONE))
                .collect();
            info[layout::MATCHER_INFO_DISCR_INFOS] = self.array(discriminants)?;
            info[layout::MATCHER_INFO_OVERLAPS] = overlaps.clone_ref();
            let mut fields = zeros(layout::MATCHER_ENTRY_POINTERS);
            fields[layout::MATCHER_ENTRY_NAME] = self.name(&row.matcher)?;
            fields[layout::MATCHER_ENTRY_INFO] = self.ctor(0, info, &[])?;
            entries.push(self.ctor(0, fields, &[])?);
        }
        let entries = self.array(entries)?;
        let name = self.name(&Name::from_components(MATCHER_INFO_EXTENSION.split('.')))?;
        self.ctor(0, vec![name, entries], &[])
    }

    fn class_block(&mut self, classes: &[ClassEntry]) -> WResult<Obj> {
        self.source_array_bound(classes.len())?;
        let mut names = HashSet::new();
        let mut entries = Vec::new();
        for class in classes {
            if class.name.is_anonymous() || !names.insert(class.name.clone()) {
                return Err(WriteError::Contract {
                    what: "anonymous or duplicate exported class",
                });
            }
            let name = self.name(&class.name)?;
            let out_params = self.source_indices(&class.out_params)?;
            let out_levels = self.source_indices(&class.out_level_params)?;
            let mut fields: Vec<_> = (0..layout::CLASS_POINTERS)
                .map(|_| Obj::mk_nat(0))
                .collect();
            fields[layout::CLASS_NAME] = name;
            fields[layout::CLASS_OUT_PARAMS] = out_params;
            fields[layout::CLASS_OUT_LEVEL_PARAMS] = out_levels;
            entries.push(self.ctor(0, fields, &[])?);
        }
        let entries = self.array(entries)?;
        let name = self.name(&Name::from_components(layout::CLASS_EXTENSION.split('.')))?;
        self.ctor(0, vec![name, entries], &[])
    }

    /// `TagDeclarationExtension` entries: each a `Name`, in `Name.quickLt`
    /// order, as `mkTagDeclarationExtension`'s `toArrayFn` writes them.
    fn tagged_names_block(
        &mut self,
        extension: &str,
        tagged: &[Name],
        invalid: &'static str,
    ) -> WResult<Obj> {
        self.tagged_names_block_named(
            &Name::from_components(extension.split('.')),
            tagged,
            invalid,
        )
    }

    fn tagged_names_block_named(
        &mut self,
        extension: &Name,
        tagged: &[Name],
        invalid: &'static str,
    ) -> WResult<Obj> {
        self.source_array_bound(tagged.len())?;
        let mut sorted: Vec<&Name> = tagged.iter().collect();
        sorted.sort_by(|left, right| left.quick_cmp(right));
        if sorted.iter().any(|name| name.is_anonymous())
            || sorted
                .windows(2)
                .any(|pair| pair[0].quick_cmp(pair[1]) == std::cmp::Ordering::Equal)
        {
            return Err(WriteError::Contract { what: invalid });
        }
        let mut entries = Vec::with_capacity(sorted.len());
        for name in sorted {
            entries.push(self.name(name)?);
        }
        let entries = self.array(entries)?;
        let name = self.name(extension)?;
        self.ctor(0, vec![name, entries], &[])
    }
}

#[cfg(test)]
mod defeq_tests;
#[cfg(test)]
mod eliminator_tags;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_extensions::{self, DecodeLimits};
    pub(super) fn header() -> OleanWriteHeader<'static> {
        OleanWriteHeader {
            version: crate::format::OLEAN_ACCEPTED_VERSIONS[0],
            flags: 1,
            lean_version: crate::format::PIN_TAG.strip_prefix('v').unwrap(),
            githash: crate::format::PIN_COMMIT,
            base_addr: 2 * crate::format::REGION_ALIGN as u64,
        }
    }
    pub(super) fn input() -> ModuleWriteInput<'static> {
        ModuleWriteInput {
            is_module: false,
            imports: &[],
            constants: &[],
            extra_const_names: &[],
        }
    }
    fn metadata() -> SourceMetadata {
        SourceMetadata {
            classes: vec![ClassEntry {
                name: Name::from_components(["Library", "Class"]),
                out_params: vec![1, 3],
                out_level_params: vec![2],
            }],
            protected: Vec::new(),
            ..SourceMetadata::default()
        }
    }
    #[test]
    fn disjoint_matchers_roundtrip_and_refuse_lossy_rows() {
        use source_extensions::{MatcherAltParamInfo, MatcherInfoEntry};
        let mut metadata = SourceMetadata {
            matcher_infos: vec![MatcherInfoEntry {
                matcher: Name::from_components(["test", "match_1"]),
                num_params: 1,
                num_discrs: 2,
                alt_infos: [0, 2]
                    .map(|num_fields| MatcherAltParamInfo {
                        num_fields,
                        num_overlaps: 0,
                        has_unit_thunk: num_fields == 0,
                    })
                    .into(),
                u_elim_pos: Some(0),
                discr_h_names: vec![None, None],
            }],
            ..SourceMetadata::default()
        };
        let encode = |data: &SourceMetadata| {
            encode_module_with_source_metadata(input(), data, header(), WriteBudget::default())
        };
        let bytes = encode(&metadata).unwrap().bytes;
        let blocks = crate::region::OleanView::parse(&bytes)
            .unwrap()
            .extension_payloads(Default::default(), 1024 * 1024)
            .unwrap();
        let decoded = source_extensions::decode(&blocks, DecodeLimits::default()).unwrap();
        assert_eq!(decoded.matcher_infos, metadata.matcher_infos);
        metadata.matcher_infos[0].alt_infos[1].num_overlaps = 1;
        assert!(matches!(
            encode(&metadata),
            Err(WriteError::Contract { .. })
        ));
        metadata.matcher_infos[0].alt_infos[1].num_overlaps = 0;
        metadata.matcher_infos[0].discr_h_names[0] = Some(Name::from_components(["h"]));
        assert!(matches!(
            encode(&metadata),
            Err(WriteError::Contract { .. })
        ));
    }
    #[test]
    fn computed_field_tags_roundtrip_and_refuse_duplicate_or_anonymous_names() {
        let names: Vec<_> = ["Cache.total", "Other.hash", "Cache.second"]
            .into_iter()
            .map(|name| Name::from_components(name.split('.')))
            .collect();
        let encoded = encode_module_with_source_metadata(
            input(),
            &SourceMetadata {
                computed_fields: names.clone(),
                ..SourceMetadata::default()
            },
            header(),
            WriteBudget::default(),
        )
        .unwrap();
        let mut blocks = crate::region::OleanView::parse(&encoded.bytes)
            .unwrap()
            .extension_payloads(crate::region::WalkBudget::default(), 1024 * 1024)
            .unwrap();
        assert_eq!(blocks.len(), 1, "tag-only metadata must survive encoding");
        assert_eq!(
            blocks[0].name,
            Name::from_components(layout::COMPUTED_FIELD_EXTENSION.split('.'))
        );
        let decoded = source_extensions::decode(&blocks, DecodeLimits::default()).unwrap();
        let mut sorted = names.clone();
        sorted.sort_by(Name::quick_cmp);
        assert_eq!(decoded.computed_fields, sorted);
        assert!(decoded.uninterpreted.is_empty());
        for invalid in [
            vec![Name::anonymous()],
            vec![names[0].clone(), names[0].clone()],
        ] {
            assert!(matches!(
                encode_module_with_source_metadata(
                    input(),
                    &SourceMetadata {
                        computed_fields: invalid,
                        ..SourceMetadata::default()
                    },
                    header(),
                    WriteBudget::default(),
                ),
                Err(WriteError::Contract { .. })
            ));
        }
        let duplicate = blocks[0].entries[0].clone();
        blocks[0].entries.push(duplicate);
        assert!(source_extensions::decode(&blocks, DecodeLimits::default()).is_err());
    }
    /// Protected names round-trip, alone and beside classes, in `Name.quickLt`
    /// order whatever order they were supplied in; a repeat or an anonymous name
    /// is refused, never written.
    #[test]
    fn protected_names_roundtrip_in_quick_lt_order() {
        let names: Vec<Name> = ["Foo.bar", "Foo.baz", "A.B.c", "Nat.add", "Foo.qux"]
            .iter()
            .map(|text| Name::from_components(text.split('.')))
            .collect();
        let mut sorted = names.clone();
        sorted.sort_by(|left, right| left.quick_cmp(right));
        assert_ne!(sorted, names, "the fixture order is not already the pin's");
        for classes in [Vec::new(), metadata().classes] {
            let metadata = SourceMetadata {
                classes: classes.clone(),
                protected: names.clone(),
                ..SourceMetadata::default()
            };
            let encoded = encode_module_with_source_metadata(
                input(),
                &metadata,
                header(),
                WriteBudget::default(),
            )
            .unwrap();
            let view = crate::region::OleanView::parse(&encoded.bytes).unwrap();
            let blocks = view
                .extension_payloads(crate::region::WalkBudget::default(), 1024 * 1024)
                .unwrap();
            let decoded = source_extensions::decode(&blocks, DecodeLimits::default()).unwrap();
            assert_eq!(decoded.protected, sorted);
            assert_eq!(decoded.classes, classes);
            assert!(decoded.uninterpreted.is_empty());
        }
        let mut repeated = names.clone();
        repeated.push(names[2].clone());
        for bad in [repeated, vec![Name::anonymous()]] {
            let metadata = SourceMetadata {
                classes: Vec::new(),
                protected: bad,
                ..SourceMetadata::default()
            };
            assert!(matches!(
                encode_module_with_source_metadata(
                    input(),
                    &metadata,
                    header(),
                    WriteBudget::default()
                ),
                Err(WriteError::Contract { .. })
            ));
        }
    }
    #[test]
    fn empty_metadata_preserves_the_original_module_bytes() {
        let original = encode_module(input(), header(), WriteBudget::default()).unwrap();
        let typed = encode_module_with_source_metadata(
            input(),
            &SourceMetadata::default(),
            header(),
            WriteBudget::default(),
        )
        .unwrap();
        assert_eq!(original.bytes, typed.bytes);
        assert_eq!(
            original.report.runtime_objects,
            typed.report.runtime_objects
        );
    }
    #[test]
    fn noncomputable_tags_roundtrip_without_namespace_or_other_metadata() {
        let names = vec![
            Name::from_components(["simple"]),
            Name::from_components(["A", "f"]),
            Name::from_components(["A.f"]),
            Name::str(
                Name::num(Name::from_components(["_private", "Lib"]), 0),
                "value",
            ),
        ];
        let metadata = SourceMetadata {
            noncomputable: names.clone(),
            ..SourceMetadata::default()
        };
        let encoded = encode_module_with_source_metadata(
            input(),
            &metadata,
            header(),
            WriteBudget::default(),
        )
        .unwrap();
        let blocks = crate::region::OleanView::parse(&encoded.bytes)
            .unwrap()
            .extension_payloads(crate::region::WalkBudget::default(), 1024 * 1024)
            .unwrap();
        assert_eq!(blocks.len(), 1, "no namespace was inferred from tag names");
        assert_eq!(
            blocks[0].name,
            Name::from_components(layout::NONCOMPUTABLE_EXTENSION.split('.'))
        );
        let mut sorted = names;
        sorted.sort_by(Name::quick_cmp);
        let decoded = source_extensions::decode(&blocks, DecodeLimits::default()).unwrap();
        assert_eq!(decoded.noncomputable, sorted);
        assert!(decoded.uninterpreted.is_empty());
        assert!(decoded.aux_recursors.is_empty() && decoded.protected.is_empty());
        let mut repeated = blocks.clone();
        let duplicate = repeated[0].entries[0].clone();
        repeated[0].entries.push(duplicate);
        assert!(source_extensions::decode(&repeated, DecodeLimits::default()).is_err());
    }

    #[test]
    fn unbox_only_metadata_roundtrips_without_namespace_or_other_extensions() {
        let names = vec![
            Name::from_components(["Box"]),
            Name::from_components(["A", "Tagged"]),
        ];
        let metadata = SourceMetadata {
            unbox: names.clone(),
            ..SourceMetadata::default()
        };
        let encoded = encode_module_with_source_metadata(
            input(),
            &metadata,
            header(),
            WriteBudget::default(),
        )
        .unwrap();
        let blocks = crate::region::OleanView::parse(&encoded.bytes)
            .unwrap()
            .extension_payloads(crate::region::WalkBudget::default(), 1024 * 1024)
            .unwrap();
        assert_eq!(blocks.len(), 1, "unbox-only metadata must not be dropped");
        assert_eq!(
            blocks[0].name,
            Name::from_components(layout::UNBOX_EXTENSION.split('.'))
        );
        let mut sorted = names;
        sorted.sort_by(Name::quick_cmp);
        let decoded = source_extensions::decode(&blocks, DecodeLimits::default()).unwrap();
        assert_eq!(decoded.unbox, sorted);
        assert!(decoded.uninterpreted.is_empty());
        let mut repeated = blocks.clone();
        let duplicate = repeated[0].entries[0].clone();
        repeated[0].entries.push(duplicate);
        assert!(source_extensions::decode(&repeated, DecodeLimits::default()).is_err());
        for unbox in [
            vec![Name::anonymous()],
            vec![metadata.unbox[0].clone(), metadata.unbox[0].clone()],
        ] {
            assert!(matches!(
                encode_module_with_source_metadata(
                    input(),
                    &SourceMetadata {
                        unbox,
                        ..SourceMetadata::default()
                    },
                    header(),
                    WriteBudget::default(),
                ),
                Err(WriteError::Contract { .. })
            ));
        }
    }

    #[test]
    fn anonymous_constructor_only_metadata_roundtrips_without_namespace() {
        let names = vec![
            Name::from_components(["f"]),
            Name::from_components(["N", "S"]),
        ];
        let metadata = SourceMetadata {
            pp_anonymous_constructor: names.clone(),
            ..SourceMetadata::default()
        };
        let encoded = encode_module_with_source_metadata(
            input(),
            &metadata,
            header(),
            WriteBudget::default(),
        )
        .unwrap();
        let blocks = crate::region::OleanView::parse(&encoded.bytes)
            .unwrap()
            .extension_payloads(crate::region::WalkBudget::default(), 1024 * 1024)
            .unwrap();
        assert_eq!(blocks.len(), 1, "plain tag-only metadata must be retained");
        assert_eq!(
            blocks[0].name,
            Name::from_components(layout::PP_ANONYMOUS_CONSTRUCTOR_EXTENSION.split('.'))
        );
        let mut sorted = names;
        sorted.sort_by(Name::quick_cmp);
        let decoded = source_extensions::decode(&blocks, DecodeLimits::default()).unwrap();
        assert_eq!(decoded.pp_anonymous_constructor, sorted);
        assert!(decoded.uninterpreted.is_empty());
        assert!(decoded.pp_nodot.is_empty() && decoded.app_unexpanders.is_empty());
        for tags in [
            vec![Name::anonymous()],
            vec![sorted[0].clone(), sorted[0].clone()],
        ] {
            assert!(matches!(
                encode_module_with_source_metadata(
                    input(),
                    &SourceMetadata {
                        pp_anonymous_constructor: tags,
                        ..SourceMetadata::default()
                    },
                    header(),
                    WriteBudget::default(),
                ),
                Err(WriteError::Contract { .. })
            ));
        }
    }

    #[test]
    fn match_pattern_tags_roundtrip_under_exact_shared_budgets() {
        let metadata = SourceMetadata {
            match_patterns: vec![
                Name::from_components(["Palette", "red"]),
                Name::from_components(["alias"]),
            ],
            ..SourceMetadata::default()
        };
        let encoded = encode_module_with_source_metadata(
            input(),
            &metadata,
            header(),
            WriteBudget::default(),
        )
        .unwrap();
        let exact = WriteBudget {
            max_bytes: encoded.report.file_bytes,
            max_objects: encoded.report.runtime_objects,
        };
        assert_eq!(
            encode_module_with_source_metadata(input(), &metadata, header(), exact)
                .unwrap()
                .bytes,
            encoded.bytes,
        );
        for budget in [
            WriteBudget {
                max_bytes: exact.max_bytes - 1,
                ..exact
            },
            WriteBudget {
                max_objects: exact.max_objects - 1,
                ..exact
            },
        ] {
            assert!(matches!(
                encode_module_with_source_metadata(input(), &metadata, header(), budget),
                Err(WriteError::Budget { .. }),
            ));
        }
        let blocks = crate::region::OleanView::parse(&encoded.bytes)
            .unwrap()
            .extension_payloads(crate::region::WalkBudget::default(), 1024 * 1024)
            .unwrap();
        assert_eq!(blocks.len(), 1, "match-pattern-only metadata must survive");
        assert_eq!(
            blocks[0].name,
            Name::from_components(layout::MATCH_PATTERN_EXTENSION.split('.'))
        );
        let mut sorted = metadata.match_patterns.clone();
        sorted.sort_by(Name::quick_cmp);
        let decoded = source_extensions::decode(&blocks, DecodeLimits::default()).unwrap();
        assert_eq!(decoded.match_patterns, sorted);
        assert!(decoded.uninterpreted.is_empty());
        for limits in [
            DecodeLimits {
                max_entries: 1,
                ..DecodeLimits::default()
            },
            DecodeLimits {
                max_bytes: 0,
                ..DecodeLimits::default()
            },
            DecodeLimits {
                max_objects: 0,
                ..DecodeLimits::default()
            },
        ] {
            assert!(
                source_extensions::decode(&blocks, limits)
                    .unwrap_err()
                    .is_resource()
            );
        }
        let mut repeated = blocks.clone();
        let duplicate = repeated[0].entries[0].clone();
        repeated[0].entries.push(duplicate);
        assert!(
            !source_extensions::decode(&repeated, DecodeLimits::default())
                .unwrap_err()
                .is_resource()
        );
        for match_patterns in [
            vec![Name::anonymous()],
            vec![
                metadata.match_patterns[0].clone(),
                metadata.match_patterns[0].clone(),
            ],
        ] {
            assert!(matches!(
                encode_module_with_source_metadata(
                    input(),
                    &SourceMetadata {
                        match_patterns,
                        ..SourceMetadata::default()
                    },
                    header(),
                    WriteBudget::default(),
                ),
                Err(WriteError::Contract { .. }),
            ));
        }
    }

    #[test]
    fn noncomputable_metadata_spends_shared_writer_and_decoder_budgets() {
        let metadata = SourceMetadata {
            noncomputable: vec![Name::from_components(["x"])],
            ..SourceMetadata::default()
        };
        let encoded = encode_module_with_source_metadata(
            input(),
            &metadata,
            header(),
            WriteBudget::default(),
        )
        .unwrap();
        let exact = WriteBudget {
            max_bytes: encoded.report.file_bytes,
            max_objects: encoded.report.runtime_objects,
        };
        assert_eq!(
            encode_module_with_source_metadata(input(), &metadata, header(), exact)
                .unwrap()
                .bytes,
            encoded.bytes
        );
        for budget in [
            WriteBudget {
                max_bytes: exact.max_bytes - 1,
                ..exact
            },
            WriteBudget {
                max_objects: exact.max_objects - 1,
                ..exact
            },
        ] {
            assert!(matches!(
                encode_module_with_source_metadata(input(), &metadata, header(), budget),
                Err(WriteError::Budget { .. })
            ));
        }
        let blocks = crate::region::OleanView::parse(&encoded.bytes)
            .unwrap()
            .extension_payloads(crate::region::WalkBudget::default(), 1024 * 1024)
            .unwrap();
        for limits in [
            DecodeLimits {
                max_entries: 0,
                ..DecodeLimits::default()
            },
            DecodeLimits {
                max_bytes: 0,
                ..DecodeLimits::default()
            },
            DecodeLimits {
                max_objects: 0,
                ..DecodeLimits::default()
            },
        ] {
            assert!(source_extensions::decode(&blocks, limits).is_err());
        }
        assert_eq!(
            source_extensions::decode(&blocks, DecodeLimits::default())
                .unwrap()
                .noncomputable,
            metadata.noncomputable
        );
    }

    #[test]
    fn noncomputable_writer_refuses_anonymous_and_repeated_tags() {
        let name = Name::from_components(["x"]);
        for names in [vec![Name::anonymous()], vec![name.clone(), name]] {
            assert!(matches!(
                encode_module_with_source_metadata(
                    input(),
                    &SourceMetadata {
                        noncomputable: names,
                        ..SourceMetadata::default()
                    },
                    header(),
                    WriteBudget::default()
                ),
                Err(WriteError::Contract { .. })
            ));
        }
    }
    #[test]
    fn class_records_roundtrip_under_exact_shared_writer_limits() {
        let metadata = metadata();
        let encoded = encode_module_with_source_metadata(
            input(),
            &metadata,
            header(),
            WriteBudget::default(),
        )
        .unwrap();
        let view = crate::region::OleanView::parse(&encoded.bytes).unwrap();
        let blocks = view
            .extension_payloads(crate::region::WalkBudget::default(), 1024 * 1024)
            .unwrap();
        let decoded = source_extensions::decode(&blocks, DecodeLimits::default()).unwrap();
        assert_eq!(decoded.classes, metadata.classes);
        assert!(decoded.instances.is_empty() && decoded.uninterpreted.is_empty());
        let exact = WriteBudget {
            max_bytes: encoded.report.file_bytes,
            max_objects: encoded.report.runtime_objects,
        };
        assert_eq!(
            encode_module_with_source_metadata(input(), &metadata, header(), exact)
                .unwrap()
                .bytes,
            encoded.bytes
        );
        for budget in [
            WriteBudget {
                max_bytes: exact.max_bytes - 1,
                ..exact
            },
            WriteBudget {
                max_objects: exact.max_objects - 1,
                ..exact
            },
        ] {
            assert!(matches!(
                encode_module_with_source_metadata(input(), &metadata, header(), budget),
                Err(WriteError::Budget { .. })
            ));
        }
    }
    #[test]
    fn ambiguous_class_names_and_repeated_indices_are_refused() {
        let good = metadata();
        let mut duplicate = good.clone();
        duplicate.classes.push(duplicate.classes[0].clone());
        let mut bad_index = good.clone();
        bad_index.classes[0].out_params.push(1);
        let mut anonymous = good;
        anonymous.classes[0].name = Name::anonymous();
        for bad in [duplicate, bad_index, anonymous] {
            assert!(matches!(
                encode_module_with_source_metadata(input(), &bad, header(), WriteBudget::default()),
                Err(WriteError::Contract { .. })
            ));
        }
    }
}
