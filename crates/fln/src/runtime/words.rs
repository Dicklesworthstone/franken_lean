//! A library word is one machine word while a program runs.
//!
//! The library defines `UInt64` as a structure around `BitVec 64`, which is a
//! structure around `Fin (2 ^ 64)`, and defines every operation through natural
//! numbers. The pinned compiler keeps only the number and runs the operation that
//! the `extern` attribute names. So does this module, for a family and for
//! operations that [`source_intrinsics::words`] finds to be the pinned ones.
//!
//! The constructor, the projection and the recursor of such a family convert
//! between the number and `BitVec 64`. An operation that is not verified, or has no
//! native row here, keeps its logical body, which reaches those conversions and so
//! means the same.

use super::*;
use crate::source_intrinsics::words;
use fln_comp::fir::EffectClass;
use fln_core::name::LeafView;

/// The families that have a native carrier.
const FAMILIES: [(&str, ValueType); 1] = [("UInt64", ValueType::UInt64)];

#[derive(Default)]
pub(super) struct Store {
    families: [Option<bool>; FAMILIES.len()],
    layouts: [Option<Layout>; FAMILIES.len()],
    verified: words::Verified,
    refused: HashSet<Name>,
    bindings: BTreeMap<Name, (IntrinsicBinding, Expr)>,
    next: u64,
}

/// The structures around the number, from the outside in.
#[derive(Clone)]
struct Layout {
    bits: records::Shape,
    finite: records::Shape,
}

fn c(label: &str) -> Expr {
    Expr::const_(name(label), Vec::new())
}

fn b(index: u32) -> Result<Expr, IngressError> {
    Expr::bvar(index).map_err(|_| unsupported("word adapter binder scope"))
}

fn apply(head: Expr, arguments: impl IntoIterator<Item = Expr>) -> Expr {
    arguments.into_iter().fold(head, Expr::app)
}

fn function(domains: &[Expr], result: Expr) -> Expr {
    domains.iter().rev().fold(result, |body, domain| {
        Expr::forall_e(Name::anonymous(), domain.clone(), body, BinderInfo::Default)
    })
}

/// The index of a family by its name alone, before anything is checked.
fn family_index(family: &Name) -> Option<usize> {
    let LeafView::Str(label) = family.leaf_view() else {
        return None;
    };
    let index = FAMILIES.iter().position(|(known, _)| *known == label)?;
    family.parent().is_anonymous().then_some(index)
}

/// The runtime arguments and the result of a native operation on `word`.
fn signature(word: ValueType, method: &str) -> Option<(Vec<ValueType>, ValueType)> {
    Some(match method {
        "add" | "sub" | "mul" | "div" | "mod" | "land" | "lor" | "xor" | "shiftLeft"
        | "shiftRight" => (vec![word, word], word),
        "complement" | "neg" | "log2" => (vec![word], word),
        "decEq" | "decLt" | "decLe" => (vec![word, word], ValueType::Bool),
        "ofNat" => (vec![ValueType::Nat], word),
        "toNat" => (vec![word], ValueType::Nat),
        _ => return None,
    })
}

impl Preparation<'_> {
    pub(crate) fn word_intrinsic_binding(&self, requested: &Name) -> Option<IntrinsicBinding> {
        self.words
            .bindings
            .get(requested)
            .map(|(binding, _)| binding.clone())
    }

    pub(super) fn word_intrinsic_type(&self, requested: &Name) -> Option<Expr> {
        self.words
            .bindings
            .get(requested)
            .map(|(_, type_)| type_.clone())
    }

    fn word_name(&mut self) -> Result<Name, IngressError> {
        self.tick()?;
        let id = self.words.next;
        self.words.next = id
            .checked_add(1)
            .ok_or_else(|| unsupported("word adapter identity"))?;
        let private = Name::num(name("_fln_runtime_word_scope"), id);
        if self.environment.contains(&private) {
            return Err(unsupported("word adapter name collision"));
        }
        Ok(private)
    }

    fn word_matches(&mut self, requested: &Name) -> Result<bool, IngressError> {
        words::matches(
            self.environment,
            requested,
            &mut self.words.verified,
            self.runtime_initializers,
            &mut self.externs,
            &mut self.visited,
            self.limits,
        )
    }

    fn word_family(&mut self, index: usize) -> Result<bool, IngressError> {
        self.tick()?;
        if let Some(checked) = self.words.families[index] {
            return Ok(checked);
        }
        let family = name(FAMILIES[index].0);
        // The source seed's opaque words are native without any of this.
        let mut checked = matches!(
            self.environment.find(&family),
            Some(ConstantInfo::Induct(_))
        );
        for member in ["ofBitVec", "toBitVec"] {
            checked = checked && self.word_matches(&Name::str(family.clone(), member))?;
        }
        self.words.families[index] = Some(checked);
        Ok(checked)
    }

    /// Keep every word as the structure that the library defines. Exported source IR needs it so:
    /// it packs and unpacks the words of a constructor itself (`ir::computed`).
    pub(crate) fn keep_word_structures(&mut self) {
        self.words.families = [Some(false); FAMILIES.len()];
    }

    /// Whether the library's `value` words are kept as bare numbers here.
    pub(super) fn word_is_native(&mut self, value: ValueType) -> Result<bool, IngressError> {
        match FAMILIES.iter().position(|(_, known)| *known == value) {
            Some(index) => self.word_family(index),
            None => Ok(false),
        }
    }

    /// The function that makes a native word of a number, or nothing when the
    /// library's `value` words are structures here.
    pub(super) fn word_from_number(
        &mut self,
        value: ValueType,
    ) -> Result<Option<Expr>, IngressError> {
        match FAMILIES.iter().position(|(_, known)| *known == value) {
            Some(index) if self.word_family(index)? => self.word_bind(index, "ofNat").map(Some),
            _ => Ok(None),
        }
    }

    /// Whether this module gives `requested` its own meaning, so that naming it as a
    /// function value runs nothing.
    pub(super) fn word_function(&mut self, requested: &Name) -> Result<bool, IngressError> {
        let LeafView::Str(method) = requested.leaf_view() else {
            return Ok(false);
        };
        let Some(index) = family_index(&requested.parent()) else {
            return Ok(false);
        };
        if !self.word_family(index)? {
            return Ok(false);
        }
        let method = method.to_owned();
        Ok(matches!(method.as_str(), "ofBitVec" | "toBitVec")
            || self.word_operation(index, requested, &method)?.is_some())
    }

    /// A native word has no fields to load: every structural path has to use the
    /// conversions of this module.
    pub(super) fn word_record_forbidden(&mut self, family: &Name) -> Result<bool, IngressError> {
        match family_index(family) {
            Some(index) => self.word_family(index),
            None => Ok(false),
        }
    }

    pub(super) fn word_value_type(&mut self, source: &Expr) -> Result<(), IngressError> {
        let ExprNode::Const { name, levels } = source.node() else {
            return Ok(());
        };
        let Some(index) = family_index(name) else {
            return Ok(());
        };
        if !levels.is_empty()
            || self.value_types.native.contains_key(source)
            || !self.word_family(index)?
        {
            return Ok(());
        }
        self.value_types
            .native
            .try_reserve(1)
            .map_err(|_| IngressError::AllocationFailure {
                resource: IngressResource::ProgramTables,
                requested: self.value_types.native.len().saturating_add(1),
            })?;
        let value = FAMILIES[index].1;
        self.value_types
            .native
            .insert(source.clone(), (value, result_ownership(value)));
        Ok(())
    }

    /// The private name of a native row whose meaning the caller has checked.
    fn word_bind(&mut self, index: usize, method: &str) -> Result<Expr, IngressError> {
        let (label, word) = FAMILIES[index];
        let operation = Name::str(name(label), method);
        let private = Name::str(Name::str(name("_fln_runtime_word"), label), method);
        if self.words.bindings.contains_key(&private) {
            return Ok(Expr::const_(private, Vec::new()));
        }
        self.tick()?;
        if self.environment.contains(&private) {
            return Err(unsupported("word primitive name collision"));
        }
        let (arguments, result) =
            signature(word, method).ok_or_else(|| unsupported("word operation signature"))?;
        let mut domains = Vec::new();
        for value in arguments.iter().chain(std::iter::once(&result)) {
            domains.push(match value {
                ValueType::Nat => c("Nat"),
                ValueType::Bool => c("Bool"),
                _ => c(label),
            });
        }
        self.word_value_type(&c(label))?;
        let mut binding = generated_runtime_intrinsic_binding(&operation, arguments, result, None)
            .filter(|binding| {
                binding.row == format!("extern:{label}.{method}")
                    && binding.effect == EffectClass::Pure
            })
            .ok_or_else(|| unsupported("word operation generated ABI row"))?;
        binding.name = private.clone();
        let type_ = function(
            &domains[..domains.len() - 1],
            domains[domains.len() - 1].clone(),
        );
        self.words
            .bindings
            .insert(private.clone(), (binding, type_));
        Ok(Expr::const_(private, Vec::new()))
    }

    /// The native row for a library operation, or nothing when the operation is not
    /// the pinned one.
    fn word_operation(
        &mut self,
        index: usize,
        requested: &Name,
        method: &str,
    ) -> Result<Option<Expr>, IngressError> {
        if signature(FAMILIES[index].1, method).is_none() || self.words.refused.contains(requested)
        {
            return Ok(None);
        }
        if !self.word_matches(requested)? {
            self.words.refused.insert(requested.clone());
            return Ok(None);
        }
        self.word_bind(index, method).map(Some)
    }

    fn word_layout(&mut self, index: usize) -> Result<Layout, IngressError> {
        if let Some(layout) = &self.words.layouts[index] {
            return Ok(layout.clone());
        }
        let constructor = Name::str(name(FAMILIES[index].0), "ofBitVec");
        let bits = match self
            .environment
            .find(&constructor)
            .map(|info| info.constant_val())
        {
            Some(value) => match value.type_.node() {
                ExprNode::ForallE { binder_type, .. } => binder_type.clone(),
                _ => return Err(unsupported("word constructor type")),
            },
            None => return Err(unsupported("word constructor")),
        };
        let bits = self.io_checked_shape(bits)?;
        let finite = match bits.constructors.as_slice() {
            [only] if only.tag == 0 && only.fields.len() == 1 => {
                self.io_checked_shape(only.fields[0].clone())?
            }
            _ => return Err(unsupported("word bit vector layout")),
        };
        if !matches!(finite.constructors.as_slice(), [only]
            if only.tag == 0 && only.fields == [c("Nat"), proofs::erased_type()])
        {
            return Err(unsupported("word bounded number layout"));
        }
        let layout = Layout { bits, finite };
        self.words.layouts[index] = Some(layout.clone());
        Ok(layout)
    }

    /// `word.toBitVec`. The value occurs once.
    fn word_to_bits(&mut self, index: usize, word: Expr) -> Result<Expr, IngressError> {
        let layout = self.word_layout(index)?;
        let number = Expr::app(self.word_bind(index, "toNat")?, word);
        let constructor =
            |shape: &records::Shape| Expr::const_(shape.constructors[0].name.clone(), Vec::new());
        Ok(Expr::app(
            constructor(&layout.bits),
            apply(
                constructor(&layout.finite),
                [number, proofs::erased_value()],
            ),
        ))
    }

    /// The word of a bit vector, whose number is in range already. The value occurs
    /// once.
    fn word_from_bits(&mut self, index: usize, bits: Expr) -> Result<Expr, IngressError> {
        let layout = self.word_layout(index)?;
        let field = |shape: &records::Shape, value| {
            Expr::proj(shape.projection(&shape.constructors[0]), 0, value)
        };
        let number = field(&layout.finite, field(&layout.bits, bits));
        Ok(Expr::app(self.word_bind(index, "ofNat")?, number))
    }

    /// `value`, a function of the last binder, as a function with a known type.
    fn word_adapter(
        &mut self,
        domain: Expr,
        value: Expr,
        result: Expr,
    ) -> Result<Expr, IngressError> {
        let type_ = function(std::slice::from_ref(&domain), result);
        let value = Expr::lam(self.word_name()?, domain, value, BinderInfo::Default);
        Ok(Expr::let_e(self.word_name()?, type_, value, b(0)?, false))
    }

    fn word_projection(&mut self, index: usize) -> Result<Expr, IngressError> {
        let bits = self.word_layout(index)?.bits.source;
        let value = self.word_to_bits(index, b(0)?)?;
        self.word_adapter(c(FAMILIES[index].0), value, bits)
    }

    /// The projection of a native word as a function to apply once to the receiver.
    pub(super) fn word_projection_factory(
        &mut self,
        structure: &Name,
        field: u64,
    ) -> Result<Option<Expr>, IngressError> {
        let Some(index) = family_index(structure) else {
            return Ok(None);
        };
        if !self.word_family(index)? {
            return Ok(None);
        }
        if field != 0 {
            return Err(unsupported("word projection field index"));
        }
        self.word_projection(index).map(Some)
    }

    pub(super) fn word_call(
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
        let LeafView::Str(method) = requested.leaf_view() else {
            return Ok(None);
        };
        let Some(index) = family_index(&requested.parent()) else {
            return Ok(None);
        };
        // The decisions have a constructor around their Boolean:
        // `native_natural_decision_target` builds it.
        if words::is_decision(requested) || !self.word_family(index)? {
            return Ok(None);
        }
        let method = method.to_owned();
        if method == "rec" {
            return self.word_recursor(index, levels, arguments);
        }
        if !levels.is_empty() {
            return Ok(None);
        }
        if let Some(replacement) = self.implemented_by_call(head, arguments)? {
            return Ok(Some(replacement));
        }
        match (method.as_str(), arguments) {
            ("ofBitVec", [bits]) => self.word_from_bits(index, bits.clone()).map(Some),
            ("ofBitVec", []) => {
                let bits = self.word_layout(index)?.bits.source;
                let value = self.word_from_bits(index, b(0)?)?;
                self.word_adapter(bits, value, c(FAMILIES[index].0))
                    .map(Some)
            }
            ("toBitVec", [word]) => self.word_to_bits(index, word.clone()).map(Some),
            ("toBitVec", []) => self.word_projection(index).map(Some),
            // The bound is a proof.
            ("ofNatLT", [number, _]) if self.word_matches(requested)? => Ok(Some(Expr::app(
                self.word_bind(index, "ofNat")?,
                number.clone(),
            ))),
            _ => Ok(self
                .word_operation(index, requested, &method)?
                .map(|operation| apply(operation, arguments.iter().cloned()))),
        }
    }

    fn word_recursor(
        &mut self,
        index: usize,
        levels: &[Level],
        arguments: &[Expr],
    ) -> Result<Option<Expr>, IngressError> {
        let ([_], [motive, minor, major, rest @ ..]) = (levels, arguments) else {
            return Ok(None);
        };
        let family = c(FAMILIES[index].0);
        self.word_value_type(&family)?;
        let motive = self.erase_type_argument(motive, &[])?;
        let motive = self
            .indexed_motive(&motive, &[], &family)?
            .ok_or_else(|| unsupported("dependent word recursor result"))?;
        let result = self
            .value_type(&motive)?
            .ok_or_else(|| unsupported("word recursor result representation"))?;
        let bits = self.word_layout(index)?.bits.source;
        let body = Expr::app(b(1)?, self.word_to_bits(index, b(0)?)?);
        let body = self.typed_callable_result(body, motive.clone(), result)?;
        // The minor premise is evaluated before the word, as it is written.
        let body = Expr::let_e(self.word_name()?, family, self.lift(major, 1)?, body, false);
        let body = Expr::let_e(
            self.word_name()?,
            function(&[bits], motive),
            minor.clone(),
            body,
            false,
        );
        Ok(Some(apply(body, rest.iter().cloned())))
    }

    /// The function that answers a comparison of native words with a `Decidable`.
    pub(super) fn word_decision_target(
        &mut self,
        requested: &Name,
    ) -> Result<Option<Name>, IngressError> {
        let LeafView::Str(method) = requested.leaf_view() else {
            return Ok(None);
        };
        let Some(index) = family_index(&requested.parent()) else {
            return Ok(None);
        };
        if !words::is_decision(requested)
            || !self.word_family(index)?
            || self.csimp_target(requested)?.is_some()
        {
            return Ok(None);
        }
        let label = FAMILIES[index].0;
        let target = Name::str(Name::str(name(DECISION), label), method);
        if self.specialized_definition(&target).is_some() {
            self.tick()?;
            return Ok(Some(target));
        }
        let method = method.to_owned();
        let Some(comparison) = self.word_operation(index, requested, &method)? else {
            return Ok(None);
        };
        let decision = Expr::app(c("Decidable"), c("True"));
        if self.value_type(&decision)? != Some(ValueType::Constructor) {
            return Err(unsupported("word decision constructor representation"));
        }
        self.remember_decision_adapter(
            &target,
            c(label),
            decision,
            apply(comparison, [b(1)?, b(0)?]),
        )?;
        Ok(Some(target))
    }
}

/// The namespace of the functions `word_decision_target` defines.
pub(super) const DECISION: &str = "_fln_runtime_word_decision";

#[cfg(test)]
mod tests;
