//! One final `Lean.Compiler.inlineAttrs` choice per declaration. Keep the
//! execution-sensitive macro journal separate from ordinary compiler hints.
use super::*;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    MacroInline,
    AlwaysInline,
    Inline,
    NoInline,
    InlineIfReduce,
}

impl Kind {
    pub const ALL: [Self; 5] = [
        Self::MacroInline,
        Self::AlwaysInline,
        Self::Inline,
        Self::NoInline,
        Self::InlineIfReduce,
    ];

    pub fn attribute(self) -> &'static str {
        match self {
            Self::MacroInline => "macro_inline",
            Self::AlwaysInline => "always_inline",
            Self::Inline => "inline",
            Self::NoInline => "noinline",
            Self::InlineIfReduce => "inline_if_reduce",
        }
    }

    pub fn journal_name(self) -> Name {
        let key = match self {
            Self::MacroInline => "sourceMacroInline",
            Self::AlwaysInline => "sourceAlwaysInline",
            Self::Inline => "sourceInline",
            Self::NoInline => "sourceNoInline",
            Self::InlineIfReduce => "sourceInlineIfReduce",
        };
        Name::from_components(["FrankenLean", key, "v1"])
    }

    pub(super) fn magic(self) -> &'static [u8] {
        match self {
            Self::MacroInline => b"FLNMACROINL\x01",
            Self::AlwaysInline => b"FLNALWAYSINL\x01",
            Self::Inline => b"FLNINLINE\x01",
            Self::NoInline => b"FLNNOINLINE\x01",
            Self::InlineIfReduce => b"FLNINLREDUCE\x01",
        }
    }

    pub(super) fn descriptor(self) -> ExtensionDescriptor {
        ExtensionDescriptor {
            name: self.journal_name(),
            merge: MergeSemantics::AppendOrdered,
            checkpoint: CheckpointSemantics::FullJournal,
            provenance: PayloadProvenance::Understood,
        }
    }

    /// The pin checks every choice against a definition or opaque. Macro
    /// expansion additionally requires a single exposed definition. Source
    /// elaboration checks recursion even for a subsequently overridden tag.
    pub(super) fn check(self, env: &Environment, name: &Name) -> Result<(), MacroInlineError> {
        if self == Self::MacroInline {
            if let Some(ok) = env.is_non_mutual_defn(name) {
                return if ok {
                    Ok(())
                } else {
                    Err(MacroInlineError::NotADefinition(name.clone()))
                };
            }
        } else if let Some(ok) = env.is_defn_or_opaque(name) {
            return if ok {
                Ok(())
            } else {
                Err(MacroInlineError::NotADefinition(name.clone()))
            };
        }
        match env.find(name) {
            None => Err(MacroInlineError::UnknownDeclaration(name.clone())),
            Some(ConstantInfo::Defn(d)) if self != Self::MacroInline || d.all.len() == 1 => Ok(()),
            Some(ConstantInfo::Opaque(_)) if self != Self::MacroInline => Ok(()),
            Some(_) => Err(MacroInlineError::NotADefinition(name.clone())),
        }
    }
}
