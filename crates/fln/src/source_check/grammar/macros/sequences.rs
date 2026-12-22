//! Whole repetition captures retain their typed family through export.
//!
//! `Quotation.getHeadInfo` binds an array suffix through `Syntax.getArgs`
//! without checking its null kind, separator spelling, or element kinds. Its
//! type still matters when quotation inserts the array: changing the family,
//! separator or syntax kinds may select a nontrivial coercion. This compiler
//! supports identity forwarding with a fixed quotation suffix and leaves those
//! conversions explicit refusals. Optional captures instead use
//! `getOptional?`, which selects just a singleton null node.

use super::*;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum SequenceFamily {
    Optional,
    Many,
    Separated(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct SequenceType {
    pub family: SequenceFamily,
    pub kind: Name,
}

pub(crate) struct SequenceCapture<'a> {
    pub variable: Option<&'a Name>,
    pub type_: SequenceType,
}

pub(crate) struct SequenceQuotation<'a> {
    pub capture: SequenceCapture<'a>,
    pub tail: &'a [Syntax],
}

impl SequenceQuotation<'_> {
    pub(crate) fn is_optional(&self) -> bool {
        self.capture.type_.family == SequenceFamily::Optional
    }
}

fn empty(syntax: &Syntax) -> bool {
    matches!(syntax, Syntax::Node { kind, args, .. }
        if *kind == name("null") && args.is_empty())
}

pub(super) fn is_quotation_slot(syntax: &Syntax) -> bool {
    matches!(syntax, Syntax::Node { kind, args, .. }
        if *kind == name("null")
            && matches!(args.first(), Some(Syntax::Node { kind, .. })
                if kind.leaf_view() == LeafView::Str("antiquot_suffix_splice")))
}

/// Pattern captures consume the entire carrier. A fixed pattern suffix would
/// require the pin's separate slice matching algebra, so it is not admitted by
/// the quotation-side extension below.
pub(crate) fn whole(syntax: &Syntax) -> Result<Option<SequenceCapture<'_>>, EngineExecutionError> {
    let Syntax::Node { kind, args, .. } = syntax else {
        return Ok(None);
    };
    if *kind != name("null") || args.len() != 1 {
        return Ok(None);
    }
    suffix(&args[0])
}

/// The pin appends the raw captured array and then pushes every fixed quoted
/// child. In particular, a separated array's trailing punctuation is preserved
/// and the fixed suffix is present even when the capture is empty. This does
/// not map elements, join arrays, or normalize separators.
pub(crate) fn quotation(
    syntax: &Syntax,
) -> Result<Option<SequenceQuotation<'_>>, EngineExecutionError> {
    let Syntax::Node { kind, args, .. } = syntax else {
        return Ok(None);
    };
    if *kind != name("null") {
        return Ok(None);
    }
    let Some((first, tail)) = args.split_first() else {
        return Ok(None);
    };
    let Some(capture) = suffix(first)? else {
        return Ok(None);
    };
    let sequence = SequenceQuotation { capture, tail };
    if sequence.is_optional() && !tail.is_empty() {
        return Err(unsupported("an optional splice mixed with fixed syntax"));
    }
    Ok(Some(sequence))
}

fn suffix(syntax: &Syntax) -> Result<Option<SequenceCapture<'_>>, EngineExecutionError> {
    let Syntax::Node { kind, args, .. } = syntax else {
        return Ok(None);
    };
    if kind.leaf_view() != LeafView::Str("antiquot_suffix_splice") {
        return Ok(None);
    }
    let [capture, Syntax::Atom { val: suffix, .. }] = args.as_slice() else {
        return Err(unsupported(
            "an exported macro with a malformed sequence splice",
        ));
    };
    let family = if kind.parent() == name("optional") && suffix == "?" {
        SequenceFamily::Optional
    } else if kind.parent() == name("many") && suffix == "*" {
        SequenceFamily::Many
    } else if kind.parent() == name("sepBy") {
        SequenceFamily::Separated(
            suffix
                .strip_suffix('*')
                .ok_or_else(|| unsupported("an exported macro with an invalid sequence separator"))?
                .to_owned(),
        )
    } else {
        return Err(unsupported(
            "an exported macro with an invalid sequence suffix",
        ));
    };
    let Syntax::Node { kind, args, .. } = capture else {
        return Err(unsupported(
            "an exported sequence splice without one capture kind",
        ));
    };
    if kind.leaf_view() != LeafView::Str("antiquot") {
        return Err(unsupported(
            "an exported sequence splice without one capture kind",
        ));
    }
    let [
        Syntax::Atom { val: dollar, .. },
        escapes,
        binding,
        annotation,
    ] = args.as_slice()
    else {
        return Err(unsupported(
            "an exported sequence splice with a malformed capture",
        ));
    };
    if dollar != "$" || !empty(escapes) {
        return Err(unsupported(
            "an exported sequence splice with escaped captures",
        ));
    }
    if !empty(annotation)
        && !matches!(annotation, Syntax::Node { kind, args, .. }
            if *kind == name("antiquotName")
                && matches!(args.as_slice(), [Syntax::Atom { val: colon, .. }, Syntax::Atom { .. }] if colon == ":"))
    {
        return Err(unsupported(
            "an exported sequence splice with an invalid annotation",
        ));
    }
    let variable = match binding {
        Syntax::Ident { val, .. } if *val != name("_") => Some(val),
        Syntax::Ident { .. } => None,
        Syntax::Atom { val, .. } if val == "_" => None,
        // In `$(x)?` the parentheses distinguish the suffix from an
        // identifier ending in '?'. Never evaluate a nested expression.
        Syntax::Node { kind, args, .. }
            if *kind == name("antiquotNestedExpr") && family == SequenceFamily::Optional =>
        {
            let [
                Syntax::Atom { val: open, .. },
                Syntax::Ident { val, .. },
                Syntax::Atom { val: close, .. },
            ] = args.as_slice()
            else {
                return Err(unsupported(
                    "an optional splice without a single identifier",
                ));
            };
            if open != "(" || close != ")" || *val == name("_") {
                return Err(unsupported("an invalid optional splice binding"));
            }
            Some(val)
        }
        _ => {
            return Err(unsupported(
                "an exported sequence splice with an expression capture",
            ));
        }
    };
    let mut kind = kind.parent();
    if kind.leaf_view() == LeafView::Str("pseudo") {
        kind = kind.parent();
    }
    if kind.is_anonymous() {
        return Err(unsupported(
            "an exported sequence splice without an element syntax kind",
        ));
    }
    Ok(Some(SequenceCapture {
        variable,
        type_: SequenceType { family, kind },
    }))
}
