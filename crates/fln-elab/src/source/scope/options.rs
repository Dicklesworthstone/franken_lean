//! `set_option`'s one table (bead `fln-set-option-t69b`). An option is admitted only where this
//! engine then behaves as the pin does with it set: the option is honored, or it is left at the
//! pin's default, or it switches off something this engine never does. Every other option or
//! value is refused by name, never ignored. Each row cites the pin's declaration in the vendored
//! sources (`vendor/lean4-src/src`), and a test reads those declarations to keep the types and
//! defaults here from drifting.
use fln_core::name::Name;
use fln_core::options::DataValue;

/// What admitting an option does here.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Effect {
    /// Recorded in the scope's options, where its reader finds it.
    Honored,
    /// Nothing here changes, which is what the pin's own change amounts to for this engine.
    NoChange,
}

/// Why `set_option` was refused.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OptionRefusal {
    /// No row: the option may exist at the pin, but this engine cannot say what it would do.
    Unknown { name: Name },
    /// The value is not of the option's type (the pin refuses this too).
    WrongType {
        name: Name,
        value: DataValue,
        expected: &'static str,
    },
    /// The value would make the pin behave differently, and this engine does not.
    Unsupported {
        name: Name,
        value: DataValue,
        reason: &'static str,
    },
}

impl std::fmt::Display for OptionRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Unknown { name } => write!(
                f,
                "set_option `{}`: no option row, so it is refused rather than ignored",
                name.to_display_string()
            ),
            Self::WrongType {
                name,
                value,
                expected,
            } => {
                // Lean.Elab.validateOptionValue (Lean/Elab/SetOption.lean).
                let found = match value {
                    DataValue::OfString(_) => "String",
                    DataValue::OfBool(_) => "Bool",
                    DataValue::OfNat(_) => "Nat",
                    DataValue::OfName(_) => "Name",
                    DataValue::OfInt(_) => "Int",
                    DataValue::OfSyntax(_) => "Syntax",
                };
                write!(
                    f,
                    "set_option value type mismatch: The value\n  {}\nhas type\n  {found}\n\
                     but the option `{}` expects a value of type\n  {expected}",
                    show(value),
                    name.to_display_string()
                )
            }
            Self::Unsupported {
                name,
                value,
                reason,
            } => write!(
                f,
                "set_option `{}` {}: {reason}",
                name.to_display_string(),
                show(value)
            ),
        }
    }
}

fn show(value: &DataValue) -> String {
    match value {
        DataValue::OfBool(value) => value.to_string(),
        DataValue::OfNat(value) => value.to_string(),
        DataValue::OfString(value) => fln_syntax::literal::quote_string(value),
        other => format!("{other:?}"),
    }
}

/// An option's type and the pin's `defValue`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PinDefault {
    Bool(bool),
    Nat(u64),
}

/// How a row decides a value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Policy {
    /// Read by this engine from the scope's options: every value of the type is admitted.
    Honored,
    /// Read by this engine, but only at or above `floor`, or `0` when `zero` is set: a ceiling
    /// below the floor would stop the pin where this engine does not stop.
    HonoredAtLeast { floor: u64, zero: bool },
    /// Read by this engine, at its default or `false` only: switching it on would make the pin
    /// print output this engine does not produce.
    HonoredOff,
    /// Controls output this engine never produces (a linter or a warning). Switching it off,
    /// or leaving it at the default, changes nothing here; switching on what is off by
    /// default would make the pin print what this engine does not.
    Silent,
    /// No value changes anything this engine does; the row says why.
    Inert(&'static str),
    /// A limit this engine does not reach at the pin's default: raising it changes nothing,
    /// lowering it would stop the pin where this engine does not stop.
    AtLeastDefault,
    /// Changes what the pin prints or does in a way this engine does not implement: only the
    /// default is admitted.
    DefaultOnly,
}

/// One option: its name, its type and default, where the pin declares it, and the policy.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Row {
    pub name: &'static str,
    pub default: PinDefault,
    /// `path:line` of its `register_builtin_option`, under `vendor/lean4-src/src`.
    pub declared_at: &'static str,
    pub policy: Policy,
}

const fn row(
    name: &'static str,
    default: PinDefault,
    declared_at: &'static str,
    policy: Policy,
) -> Row {
    Row {
        name,
        default,
        declared_at,
        policy,
    }
}

use PinDefault::{Bool, Nat};
use Policy::*;

/// The table, in one place. `maxRecDepth`'s default is `defaultMaxRecDepth`, 512
/// (`Init/Prelude.lean`).
pub const ROWS: &[Row] = &[
    // Read by automatic and explicitly requested constructor auxiliaries.
    row(
        "genCtorIdx",
        Bool(true),
        "Lean/Meta/Constructions/CtorIdx.lean:21",
        Honored,
    ),
    row(
        "genInjectivity",
        Bool(true),
        "Lean/Meta/Injective.lean:180",
        Honored,
    ),
    row(
        "genSizeOf",
        Bool(true),
        "Lean/Meta/SizeOf.lean:482",
        Honored,
    ),
    row(
        "genSizeOfSpec",
        Bool(true),
        "Lean/Meta/SizeOf.lean:487",
        Honored,
    ),
    // Read by source inductive headers. This disables only the elaborator's
    // Sort-polymorphism heuristic; constructor and recursor admission still
    // run through both checkers, and structures keep their stricter rule.
    row(
        "bootstrap.inductiveCheckResultingUniverse",
        Bool(true),
        "Lean/Elab/MutualInductive.lean:57",
        Honored,
    ),
    row(
        "backward.isDefEq.implicitBump",
        Bool(true),
        "Lean/Meta/ExprDefEq.lean:79",
        Honored,
    ),
    row(
        "backward.isDefEq.respectTransparency",
        Bool(true),
        "Lean/Meta/ExprDefEq.lean:47",
        Honored,
    ),
    row(
        "backward.isDefEq.respectTransparency.types",
        Bool(true),
        "Lean/Meta/ExprDefEq.lean:57",
        Honored,
    ),
    row(
        "backward.isDefEq.respectTransparency.instanceSearchTypes",
        Bool(true),
        "Lean/Meta/ExprDefEq.lean:120",
        Honored,
    ),
    row(
        "backward.match.rowMajor",
        Bool(true),
        "Lean/Meta/Match/Match.lean:74",
        Honored,
    ),
    row(
        "backward.inferInstanceAs.wrap",
        Bool(true),
        "Lean/Meta/WrapInstance.lean:70",
        Honored,
    ),
    row(
        "backward.split",
        Bool(true),
        "Lean/Meta/Tactic/SplitIf.lean:131",
        Honored,
    ),
    row(
        "backward.proofsInPublic",
        Bool(false),
        "Lean/Elab/SyntheticMVars.lean:458",
        Honored,
    ),
    row(
        "bootstrap.genMatcherCode",
        Bool(true),
        "Lean/Meta/Match/Match.lean:1076",
        Honored,
    ),
    // Read by every declaration, term and section instance-binder validator.
    row(
        "checkBinderAnnotations",
        Bool(true),
        "Lean/Elab/Binders.lean:193",
        Honored,
    ),
    // Read by source reducibility attributes; bypasses the pin's status validation.
    row(
        "allowUnsafeReducibility",
        Bool(false),
        "Lean/ReducibilityAttrs.lean:128",
        Honored,
    ),
    // Read by the default conditional pre-simprocs in tactics/rewrite/simplify.rs.
    row(
        "simprocs",
        Bool(true),
        "Lean/Meta/Tactic/Simp/Simproc.lean:320",
        Honored,
    ),
    // Simp may re-synthesize occurrence-assigned theorem dictionaries.
    row(
        "tactic.skipAssignedInstances",
        Bool(true),
        "Lean/Meta/Tactic/Util.lean:176",
        Honored,
    ),
    // Read by `cases` and `induction` custom-eliminator selection (`tactics/eliminate.rs`).
    row(
        "tactic.customEliminators",
        Bool(true),
        "Lean/Elab/Tactic/Induction.lean:23",
        Honored,
    ),
    // Read by `fun_induction` and `fun_cases` (`tactics/fun_ind.rs`).
    row(
        "tactic.fun_induction.unfolding",
        Bool(true),
        "Lean/Elab/Tactic/Induction.lean:1019",
        Honored,
    ),
    // Read by the elaborator's monad-lift coercion (`coercions/monad.rs`).
    row("autoLift", Bool(true), "Lean/Meta/Coe.lean:72", Honored),
    // `#eval` presentation options (`Lean/Elab/BuiltinEvalCommand.lean`).
    row(
        "eval.pp",
        Bool(true),
        "Lean/Elab/BuiltinEvalCommand.lean:23",
        Honored,
    ),
    row(
        "eval.type",
        Bool(false),
        "Lean/Elab/BuiltinEvalCommand.lean:29",
        Honored,
    ),
    // `#eval` may derive a checked Repr instance in its private evaluation world.
    row(
        "eval.derive.repr",
        Bool(true),
        "Lean/Elab/BuiltinEvalCommand.lean:34",
        Honored,
    ),
    // Read at command entry when isolating the presented evaluation's streams.
    row(
        "stderrAsMessages",
        Bool(true),
        "Lean/CoreM.lean:748",
        Honored,
    ),
    // Read by Golem at command entry for `#eval`. Elaboration does not count the pin's
    // heartbeats, so a ceiling below the default is refused rather than half honored.
    row(
        "maxHeartbeats",
        Nat(200_000),
        "Lean/CoreM.lean:30",
        HonoredAtLeast {
            floor: 200_000,
            zero: true,
        },
    ),
    row(
        "synthInstance.maxHeartbeats",
        Nat(20_000),
        "Lean/Meta/SynthInstance.lean:20",
        AtLeastDefault,
    ),
    // Both instance search strategies count every consumed dictionary,
    // including repeated table answers (SynthInstance.addAnswer/resume).
    row(
        "synthInstance.maxSize",
        Nat(128),
        "Lean/Meta/SynthInstance.lean:30",
        Honored,
    ),
    // Read by `Context::unify_pending` (`source.rs`) and `synthesize_instance_input`
    // (`instances/parameters.rs`).
    row(
        "maxSynthPendingDepth",
        Nat(1),
        "Lean/Meta/Basic.lean:630",
        Honored,
    ),
    row(
        "maxRecDepth",
        Nat(512),
        "Lean/Util/RecDepth.lean:15",
        AtLeastDefault,
    ),
    // Read by declaration term and universe headers (`auto_bound_name` in
    // source.rs and `auto_bound_level_name` in source/level_syntax.rs).
    row(
        "autoImplicit",
        Bool(true),
        "Lean/Elab/AutoBound.lean:17",
        Honored,
    ),
    row(
        "relaxedAutoImplicit",
        Bool(true),
        "Lean/Elab/AutoBound.lean:22",
        Honored,
    ),
    // Read by the names `native_decide` gives its axioms: a lone theorem's body is elaborated
    // in a forked name generator when it holds (`elabAsync`, Lean/Elab/MutualDef.lean:1237-1243),
    // which the command line sets when unset (Lean/Elab/Frontend.lean:265-266).
    row("Elab.async", Bool(false), "Lean/CoreM.lean:35", Honored),
    row(
        "diagnostics.threshold",
        Nat(20),
        "Lean/CoreM.lean:25",
        Inert("it filters `diagnostics` output, which is refused unless off"),
    ),
    // Read at `#guard_msgs` capture sites; controls diff vs raw output on mismatch.
    row(
        "guard_msgs.diff",
        Bool(true),
        "Lean/Elab/GuardMsgs.lean:27",
        Honored,
    ),
    // `linter.all` is the default of every linter option left unset (`getLinterAll`), so the
    // unused-variables linter reads it; switching it on would switch on linters this engine
    // does not have.
    row(
        "linter.all",
        Bool(false),
        "Lean/Linter/Init.lean:101",
        HonoredOff,
    ),
    row(
        "linter.unusedVariables",
        Bool(true),
        "Lean/Linter/UnusedVariables.lean:84",
        Honored,
    ),
    row(
        "linter.unusedSimpArgs",
        Bool(true),
        "Lean/Elab/Tactic/Simp.lean:679",
        Honored,
    ),
    row(
        "linter.missingDocs",
        Bool(false),
        "Lean/Linter/MissingDocs.lean:20",
        Honored,
    ),
    row(
        "linter.deprecated",
        Bool(true),
        "Lean/Linter/Deprecated.lean:25",
        Honored,
    ),
    // Read by the source executor's `@[deprecated]` warnings (`fln::linters`).
    row(
        "linter.deprecated.deprecatedTarget",
        Bool(true),
        "Lean/Linter/Deprecated.lean:30",
        Honored,
    ),
    row(
        "linter.defProp",
        Bool(true),
        "Lean/Linter/DefProp.lean:26",
        Honored,
    ),
    row(
        "linter.constructorNameAsVariable",
        Bool(true),
        "Lean/Linter/ConstructorAsVariable.lean:25",
        Silent,
    ),
    // The remaining builtin linters the pin's tests/elab files set (2026-10-12): each only
    // warns, so `false` or the default changes nothing here.
    row(
        "linter.loopingSimpArgs",
        Bool(false),
        "Lean/Meta/Tactic/Simp/LoopProtection.lean:17",
        Silent,
    ),
    row(
        "linter.deprecated.options",
        Bool(true),
        "Lean/Elab/SetOption.lean:15",
        Silent,
    ),
    row(
        "linter.unusedSectionVars",
        Bool(true),
        "Lean/Elab/MutualDef.lean:497",
        Silent,
    ),
    row(
        "linter.omit",
        Bool(false),
        "Lean/Linter/Omit.lean:17",
        Silent,
    ),
    row(
        "linter.redundantVisibility",
        Bool(false),
        "Lean/Elab/DeclModifiers.lean:17",
        Silent,
    ),
    row(
        "linter.tacticCheckInstances",
        Bool(false),
        "Lean/Linter/TacticTypeCheck.lean:24",
        Silent,
    ),
    row(
        "linter.indexVariables",
        Bool(false),
        "Lean/Linter/List.lean:31",
        Silent,
    ),
    row(
        "linter.deprecated.arg",
        Bool(true),
        "Lean/Elab/DeprecatedArg.lean:19",
        Silent,
    ),
    row(
        "linter.tactic.docsOnAlt",
        Bool(true),
        "Lean/Linter/DocsOnAlt.lean:21",
        Silent,
    ),
    row(
        "linter.suspiciousUnexpanderPatterns",
        Bool(true),
        "Lean/Linter/Builtin.lean:16",
        Silent,
    ),
    row(
        "linter.unusedVariables.funArgs",
        Bool(true),
        "Lean/Linter/UnusedVariables.lean:89",
        Honored,
    ),
    row(
        "linter.unusedVariables.patternVars",
        Bool(true),
        "Lean/Linter/UnusedVariables.lean:94",
        Honored,
    ),
    row(
        "linter.deprecated.syntax",
        Bool(true),
        "Lean/Elab/DeprecatedSyntax.lean:17",
        Honored,
    ),
    row(
        "linter.tactic.unusedName",
        Bool(true),
        "Lean/Elab/Tactic/Lets.lean:25",
        Silent,
    ),
    row(
        "linter.extra.unusedDecidableInType",
        Bool(false),
        "Lean/Linter/Extra/UnusedDecidableInType.lean:120",
        Silent,
    ),
    row(
        "linter.deprecatedCoercions",
        Bool(true),
        "Lean/Linter/Coe.lean:23",
        Silent,
    ),
    row(
        "linter.listVariables",
        Bool(false),
        "Lean/Linter/List.lean:40",
        Silent,
    ),
    // Read by the source executor's `linter.checkUnivs` (`fln::linters`).
    row(
        "linter.checkUnivs",
        Bool(true),
        "Lean/Linter/CheckUnivs.lean:29",
        Honored,
    ),
    // Read by the source executor: a declaration that uses `sorry` warns while it is true.
    row("warn.sorry", Bool(true), "Lean/AddDecl.lean:71", Honored),
    // Read by the source executor: a class-typed `def` without a reducibility attribute warns
    // while it is true.
    row(
        "warn.classDefReducibility",
        Bool(true),
        "Lean/Elab/MutualDef.lean:1180",
        Honored,
    ),
    row(
        "mvcgen.warning",
        Bool(true),
        "Lean/Elab/Tactic/Do/VCGen/Basic.lean:23",
        Silent,
    ),
    row(
        "grind.warning",
        Bool(false),
        "Lean/Meta/Tactic/Grind/Types.lean:84",
        Silent,
    ),
    row(
        "structureDiamondWarning",
        Bool(false),
        "Lean/Elab/Structure.lean:21",
        Silent,
    ),
    row("diagnostics", Bool(false), "Lean/CoreM.lean:18", Silent),
    row(
        "backward.do.legacy",
        Bool(false),
        "Lean/Elab/Do/Switch.lean:17",
        DefaultOnly,
    ),
    row(
        "doc.verso",
        Bool(false),
        "Lean/DocString/Extension.lean:116",
        DefaultOnly,
    ),
    row(
        "hygiene",
        Bool(true),
        "Lean/Elab/Quotation/Util.lean:16",
        DefaultOnly,
    ),
    // The pretty-printer options below are read by the term printer (`fln`, `pretty.rs` and
    // `pretty/options.rs`, the pin's `getPP*` readers with their `pp.all` defaults). Where the
    // printer meets a construct whose printing under them it does not reproduce, it refuses the
    // term rather than print it another way.
    row(
        "format.width",
        Nat(120),
        "Lean/Data/Format.lean:25",
        Honored,
    ),
    row(
        "pp.oneline",
        Bool(false),
        "Lean/PrettyPrinter/Formatter.lean:597",
        Honored,
    ),
    row(
        "pp.all",
        Bool(false),
        "Lean/PrettyPrinter/Delaborator/Options.lean:19",
        Honored,
    ),
    row(
        "pp.notation",
        Bool(true),
        "Lean/PrettyPrinter/Delaborator/Options.lean:24",
        Honored,
    ),
    row(
        "pp.unicode",
        Bool(true),
        "Lean/PrettyPrinter/Delaborator/Options.lean:32",
        Honored,
    ),
    row(
        "pp.unicode.fun",
        Bool(false),
        "Lean/PrettyPrinter/Delaborator/Options.lean:36",
        Honored,
    ),
    row(
        "pp.match",
        Bool(true),
        "Lean/PrettyPrinter/Delaborator/Options.lean:40",
        Honored,
    ),
    row(
        "pp.motives.pi",
        Bool(true),
        "Lean/PrettyPrinter/Delaborator/Options.lean:207",
        Honored,
    ),
    row(
        "pp.motives.nonConst",
        Bool(false),
        "Lean/PrettyPrinter/Delaborator/Options.lean:211",
        Honored,
    ),
    row(
        "pp.motives.all",
        Bool(false),
        "Lean/PrettyPrinter/Delaborator/Options.lean:215",
        Honored,
    ),
    row(
        "pp.coercions",
        Bool(true),
        "Lean/PrettyPrinter/Delaborator/Options.lean:48",
        Honored,
    ),
    row(
        "pp.coercions.types",
        Bool(false),
        "Lean/PrettyPrinter/Delaborator/Options.lean:52",
        Honored,
    ),
    row(
        "pp.universes",
        Bool(false),
        "Lean/PrettyPrinter/Delaborator/Options.lean:56",
        Honored,
    ),
    row(
        "pp.fullNames",
        Bool(false),
        "Lean/PrettyPrinter/Delaborator/Options.lean:60",
        Honored,
    ),
    row(
        "pp.privateNames",
        Bool(false),
        "Lean/PrettyPrinter/Delaborator/Options.lean:64",
        Honored,
    ),
    row(
        "pp.funBinderTypes",
        Bool(false),
        "Lean/PrettyPrinter/Delaborator/Options.lean:68",
        Honored,
    ),
    row(
        "pp.piBinderTypes",
        Bool(true),
        "Lean/PrettyPrinter/Delaborator/Options.lean:72",
        Honored,
    ),
    row(
        "pp.piBinderNames",
        Bool(false),
        "Lean/PrettyPrinter/Delaborator/Options.lean:76",
        Honored,
    ),
    row(
        "pp.piBinderNames.hygienic",
        Bool(false),
        "Lean/PrettyPrinter/Delaborator/Options.lean:81",
        Honored,
    ),
    row(
        "pp.foralls",
        Bool(true),
        "Lean/PrettyPrinter/Delaborator/Options.lean:85",
        Honored,
    ),
    row(
        "pp.letVarTypes",
        Bool(false),
        "Lean/PrettyPrinter/Delaborator/Options.lean:89",
        Honored,
    ),
    row(
        "pp.natLit",
        Bool(false),
        "Lean/PrettyPrinter/Delaborator/Options.lean:93",
        Honored,
    ),
    row(
        "pp.numericTypes",
        Bool(false),
        "Lean/PrettyPrinter/Delaborator/Options.lean:97",
        Honored,
    ),
    row(
        "pp.beta",
        Bool(false),
        "Lean/PrettyPrinter/Delaborator/Options.lean:138",
        Honored,
    ),
    row(
        "pp.structureInstances",
        Bool(true),
        "Lean/PrettyPrinter/Delaborator/Options.lean:142",
        Honored,
    ),
    row(
        "pp.structureInstances.flatten",
        Bool(true),
        "Lean/PrettyPrinter/Delaborator/Options.lean:147",
        Honored,
    ),
    row(
        "pp.structureInstances.defaults",
        Bool(false),
        "Lean/PrettyPrinter/Delaborator/Options.lean:151",
        Honored,
    ),
    row(
        "pp.fieldNotation",
        Bool(true),
        "Lean/PrettyPrinter/Delaborator/Options.lean:155",
        Honored,
    ),
    row(
        "pp.fieldNotation.generalized",
        Bool(true),
        "Lean/PrettyPrinter/Delaborator/Options.lean:159",
        Honored,
    ),
    row(
        "pp.structureInstanceTypes",
        Bool(false),
        "Lean/PrettyPrinter/Delaborator/Options.lean:167",
        Honored,
    ),
    row(
        "pp.safeShadowing",
        Bool(true),
        "Lean/PrettyPrinter/Delaborator/Options.lean:171",
        Honored,
    ),
    row(
        "pp.tagAppFns",
        Bool(false),
        "Lean/PrettyPrinter/Delaborator/Options.lean:175",
        Honored,
    ),
    row(
        "pp.instances",
        Bool(true),
        "Lean/PrettyPrinter/Delaborator/Options.lean:191",
        Honored,
    ),
    row(
        "pp.instanceTypes",
        Bool(false),
        "Lean/PrettyPrinter/Delaborator/Options.lean:195",
        Honored,
    ),
    row(
        "pp.analyze",
        Bool(false),
        "Lean/PrettyPrinter/Delaborator/TopDownAnalyze.lean:32",
        DefaultOnly,
    ),
    row("pp.raw", Bool(false), "Lean/Util/PPExt.lean:15", Honored),
    row(
        "pp.raw.maxDepth",
        Nat(32),
        "Lean/Util/PPExt.lean:23",
        Inert(
            "it bounds syntax trees (`formatRawTerm`), not the checked expressions \
             and signatures this printer receives",
        ),
    ),
    row(
        "pp.mvars.anonymous",
        Bool(true),
        "Lean/PrettyPrinter/Delaborator/Options.lean:119",
        Honored,
    ),
    row(
        "pp.mvars.levels",
        Bool(true),
        "Lean/PrettyPrinter/Delaborator/Options.lean:114",
        Honored,
    ),
    row(
        "pp.mvars",
        Bool(true),
        "Lean/PrettyPrinter/Delaborator/Options.lean:109",
        Honored,
    ),
    row(
        "pp.explicit",
        Bool(false),
        "Lean/PrettyPrinter/Delaborator/Options.lean:163",
        Honored,
    ),
    row(
        "pp.proofs",
        Bool(false),
        "Lean/PrettyPrinter/Delaborator/Options.lean:179",
        Honored,
    ),
    row(
        "trace.Meta.Tactic.simp.discharge",
        Bool(false),
        "Lean/Meta/Tactic/Simp.lean:28",
        Honored,
    ),
    row(
        "trace.Meta.Tactic.simp.rewrite",
        Bool(false),
        "Lean/Meta/Tactic/Simp.lean:29",
        Honored,
    ),
    row(
        "trace.split.failure",
        Bool(false),
        "Lean/Meta/Tactic/Split.lean:387",
        Honored,
    ),
];

/// The row for `name`, if this engine has one.
pub fn row_for(name: &Name) -> Option<&'static Row> {
    let spelled = name.to_display_string();
    ROWS.iter().find(|row| row.name == spelled)
}

/// Decide `set_option name value`.
pub fn admit(name: &Name, value: &DataValue) -> Result<Effect, OptionRefusal> {
    let row = row_for(name).ok_or_else(|| OptionRefusal::Unknown { name: name.clone() })?;
    let unsupported = |reason| OptionRefusal::Unsupported {
        name: name.clone(),
        value: value.clone(),
        reason,
    };
    let at_default = match (row.default, value) {
        (Bool(default), DataValue::OfBool(value)) => default == *value,
        (Nat(default), DataValue::OfNat(value)) => default == *value,
        (Bool(_), _) => {
            return Err(OptionRefusal::WrongType {
                name: name.clone(),
                value: value.clone(),
                expected: "Bool",
            });
        }
        (Nat(_), _) => {
            return Err(OptionRefusal::WrongType {
                name: name.clone(),
                value: value.clone(),
                expected: "Nat",
            });
        }
    };
    match row.policy {
        Honored => Ok(Effect::Honored),
        HonoredAtLeast { floor, zero } => match value {
            DataValue::OfNat(value) if *value >= floor || (zero && *value == 0) => {
                Ok(Effect::Honored)
            }
            _ => Err(unsupported(
                "a ceiling below the pin's default would stop the pin where this engine does not",
            )),
        },
        Inert(_) => Ok(Effect::NoChange),
        HonoredOff if at_default || *value == DataValue::OfBool(false) => Ok(Effect::Honored),
        HonoredOff => Err(unsupported(
            "it would make the pin print output this engine does not produce",
        )),
        Silent if at_default || *value == DataValue::OfBool(false) => Ok(Effect::NoChange),
        Silent => Err(unsupported(
            "it would make the pin print output this engine does not produce",
        )),
        AtLeastDefault => match (row.default, value) {
            (Nat(default), DataValue::OfNat(value)) if *value >= default => Ok(Effect::NoChange),
            _ => Err(unsupported(
                "a limit below the pin's default would stop the pin where this engine does not",
            )),
        },
        DefaultOnly if at_default => Ok(Effect::NoChange),
        DefaultOnly => Err(unsupported(
            "only the pin's default is admitted: this engine does not implement the change",
        )),
    }
}

impl crate::source::Context {
    /// The pinned term and tactic `set_option` nodes have the same six fields
    /// (`Parser/Command.lean`). Values are syntax data, never elaborated terms:
    /// resolving an identifier or synthesizing OfNat here would change them.
    pub(in crate::source) fn enter_source_options<'a>(
        &mut self,
        args: &'a [fln_syntax::tree::Syntax],
    ) -> Result<
        (&'a fln_syntax::tree::Syntax, fln_core::options::KVMap),
        crate::NatDefinitionElabError,
    > {
        use crate::source::{SourceInferenceError, failure};
        use crate::{NatDefinitionElabError, expect_atom, expect_empty_null};
        use fln_core::expr::Literal;
        use fln_syntax::tree::Syntax;

        let malformed = || NatDefinitionElabError::UnexpectedSyntax {
            expected: "set_option name value in body",
        };
        let [
            keyword,
            Syntax::Ident { val: name, .. },
            trailing,
            value,
            separator,
            body,
        ] = args
        else {
            return Err(malformed());
        };
        expect_atom(keyword, "set_option", "scoped option keyword")?;
        expect_empty_null(trailing, "complete option name")?;
        expect_atom(separator, "in", "scoped option separator")?;
        let value = match value {
            Syntax::Atom { val, .. } if val == "true" || val == "false" => {
                DataValue::OfBool(val == "true")
            }
            Syntax::Node { kind, args, .. } if kind == &Name::from_components(["num"]) => {
                let [Syntax::Atom { val, .. }] = args.as_slice() else {
                    return Err(malformed());
                };
                let Literal::Nat(value) = crate::decode_natural(val)? else {
                    unreachable!("natural decoder");
                };
                DataValue::OfNat(value.to_u64().ok_or_else(malformed)?)
            }
            Syntax::Node { kind, args, .. } if kind == &Name::from_components(["str"]) => {
                let [Syntax::Atom { val, .. }] = args.as_slice() else {
                    return Err(malformed());
                };
                let Literal::Str(value) = crate::decode_string(val)? else {
                    unreachable!("string decoder");
                };
                DataValue::OfString(value)
            }
            _ => return Err(malformed()),
        };
        let effect =
            admit(name, &value).map_err(|error| failure(SourceInferenceError::Option(error)))?;
        let saved = self.txn.options.clone();
        if effect == Effect::Honored {
            self.txn.options.insert(name.clone(), value);
        }
        Ok((body, saved))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::NatDefinitionElabError;
    use crate::source::{Context, SourceInferenceError, parser_kind};
    use fln_core::expr::Expr;
    use fln_core::level::Level;
    use fln_env::environment::Environment;
    use fln_kernel::verdict::Budget;
    use fln_syntax::tree::Syntax;

    fn n(s: &str) -> Name {
        Name::from_components(s.split('.'))
    }

    #[test]
    fn failed_option_scopes_restore_the_map_without_refunding_exhausted_work() {
        for (body, kind, exhausted) in [
            (
                "set_option autoLift false in set_option autoLift true in missing",
                "set_option",
                false,
            ),
            (
                "by first | set_option autoLift false in repeat skip | skip",
                "byTactic",
                true,
            ),
        ] {
            let source = format!("theorem t : Prop := {body}");
            let parsed = fln_parse::parse_definition(source.as_bytes()).unwrap();
            let mut pending = vec![parsed.syntax()];
            let syntax = loop {
                let syntax = pending.pop().expect("scoped term");
                if syntax.kind() == Some(&parser_kind(&["Term", kind])) {
                    break syntax;
                }
                if let Syntax::Node { args, .. } = syntax {
                    pending.extend(args.iter().rev());
                }
            };
            let mut context =
                Context::new(&Environment::new(), Budget::for_stack_bytes(128 * 1024));
            context
                .txn
                .options
                .insert(n("autoLift"), DataValue::OfBool(true));
            context
                .txn
                .options
                .insert(n("maxHeartbeats"), DataValue::OfNat(400_000));
            context.txn.budget.max_heartbeats = 400;
            let options = context.txn.options.clone();
            let result = context.term(syntax, Some(Expr::sort(Level::zero())));
            assert_eq!(context.txn.options, options, "{body}");
            if exhausted {
                assert!(
                    matches!(
                        result,
                        Err(NatDefinitionElabError::Inference(
                            SourceInferenceError::ResourceLimit
                        ))
                    ),
                    "{body}: {:?}",
                    result.as_ref().err()
                );
                assert!(context.txn.budget.heartbeats_consumed > 400);
            } else {
                assert!(
                    matches!(
                        result,
                        Err(NatDefinitionElabError::Inference(
                            SourceInferenceError::UnknownConstant(_)
                                | SourceInferenceError::UnknownConstantAt { .. }
                        ))
                    ),
                    "{body}: {:?}",
                    result.as_ref().err()
                );
                assert!(context.txn.budget.heartbeats_consumed > 0);
            }
        }
    }

    #[test]
    fn each_policy_admits_and_refuses_as_stated() {
        let admitted = |name: &str, value: DataValue| admit(&n(name), &value);
        assert_eq!(
            admitted("autoLift", DataValue::OfBool(false)),
            Ok(Effect::Honored)
        );
        assert_eq!(
            admitted("maxHeartbeats", DataValue::OfNat(400_000)),
            Ok(Effect::Honored)
        );
        assert_eq!(
            admitted("maxHeartbeats", DataValue::OfNat(0)),
            Ok(Effect::Honored)
        );
        assert!(matches!(
            admitted("maxHeartbeats", DataValue::OfNat(1_000)),
            Err(OptionRefusal::Unsupported { .. })
        ));
        // The unused-variables linter reads its options, and `linter.all` while it is off.
        for (name, value) in [
            ("linter.unusedVariables", false),
            ("linter.unusedVariables", true),
            ("linter.unusedVariables.funArgs", false),
            ("linter.missingDocs", false),
            ("linter.missingDocs", true),
            ("linter.all", false),
        ] {
            assert_eq!(
                admitted(name, DataValue::OfBool(value)),
                Ok(Effect::Honored),
                "{name} {value}"
            );
        }
        assert!(matches!(
            admitted("linter.all", DataValue::OfBool(true)),
            Err(OptionRefusal::Unsupported { .. })
        ));
        // Unimplemented linters may only stay silent; honored linters above have consumers.
        for (name, value, admits) in [
            ("linter.omit", false, true),
            ("linter.omit", true, false),
            ("linter.unusedSectionVars", false, true),
            ("linter.unusedSectionVars", true, true),
        ] {
            assert_eq!(
                admitted(name, DataValue::OfBool(value)).is_ok(),
                admits,
                "{name} {value}"
            );
        }
        assert!(matches!(
            admitted("diagnostics", DataValue::OfBool(true)),
            Err(OptionRefusal::Unsupported { .. })
        ));
        // `pp.analyze` is left at its default: only `false` is admitted.
        assert_eq!(
            admitted("pp.analyze", DataValue::OfBool(false)),
            Ok(Effect::NoChange)
        );
        assert!(matches!(
            admitted("pp.analyze", DataValue::OfBool(true)),
            Err(OptionRefusal::Unsupported { .. })
        ));
        // The printer reads `pp.all` and the options it implies, either value.
        for value in [false, true] {
            assert_eq!(
                admitted("pp.all", DataValue::OfBool(value)),
                Ok(Effect::Honored)
            );
        }
        // `pp.raw.maxDepth` affects Syntax, not Expr.
        assert_eq!(
            admitted("pp.raw.maxDepth", DataValue::OfNat(1000)),
            Ok(Effect::NoChange)
        );
        assert_eq!(
            admitted("pp.raw", DataValue::OfBool(true)),
            Ok(Effect::Honored)
        );
        assert_eq!(
            admitted("pp.mvars", DataValue::OfBool(false)),
            Ok(Effect::Honored)
        );
        assert_eq!(
            admitted("maxRecDepth", DataValue::OfNat(10_000)),
            Ok(Effect::NoChange)
        );
        assert!(matches!(
            admitted("maxRecDepth", DataValue::OfNat(100)),
            Err(OptionRefusal::Unsupported { .. })
        ));
        assert_eq!(
            admitted("autoImplicit", DataValue::OfBool(false)),
            Ok(Effect::Honored)
        );
        assert!(matches!(
            admitted("trace.Meta.synthInstance", DataValue::OfBool(true)),
            Err(OptionRefusal::Unknown { .. })
        ));
        assert!(matches!(
            admitted("trace.Meta.Tactic.simp", DataValue::OfBool(true)),
            Err(OptionRefusal::Unknown { .. })
        ));
        for trace_opt in [
            "trace.Meta.Tactic.simp.rewrite",
            "trace.Meta.Tactic.simp.discharge",
        ] {
            for value in [false, true] {
                assert_eq!(
                    admitted(trace_opt, DataValue::OfBool(value)),
                    Ok(Effect::Honored),
                    "{trace_opt} {value}"
                );
            }
        }
        for name in ["maxHeartbeats", "format.width"] {
            assert!(matches!(
                admitted(name, DataValue::OfBool(true)),
                Err(OptionRefusal::WrongType {
                    expected: "Nat",
                    ..
                })
            ));
        }
        for name in [
            "autoLift",
            "pp.oneline",
            "pp.unicode",
            "pp.unicode.fun",
            "pp.piBinderTypes",
        ] {
            assert!(matches!(
                admitted(name, DataValue::OfNat(1)),
                Err(OptionRefusal::WrongType {
                    expected: "Bool",
                    ..
                })
            ));
        }
        assert!(matches!(
            admitted("autoLift", DataValue::OfString("true".into())),
            Err(OptionRefusal::WrongType { .. })
        ));
    }

    /// Each row is bound to the pin's own declaration: the cited line in the vendored sources
    /// opens `register_builtin_option <name> : <type> := {`, and its `defValue` is the row's.
    /// A row whose declaration moves, or whose default the pin changes, fails here.
    #[test]
    fn every_row_is_the_pins_declaration() {
        let sources = fln_core::checked_workspace_root!().join("vendor/lean4-src/src");
        for row in ROWS {
            let (path, line) = row.declared_at.rsplit_once(':').expect("path:line");
            let line: usize = line.parse().expect("a line number");
            let text = std::fs::read_to_string(sources.join(path))
                .unwrap_or_else(|error| panic!("{}: {error}", row.declared_at));
            let declaration: Vec<_> = text.lines().skip(line - 1).take(12).collect();
            let (expected_type, expected_value) = match row.default {
                Bool(value) => ("Bool", value.to_string()),
                Nat(value) => ("Nat", value.to_string()),
            };
            if let Some(trace_class) = row.name.strip_prefix("trace.") {
                let first = declaration.first().map(|first| first.trim()).unwrap_or("");
                assert!(
                    first.starts_with(&format!(
                        "builtin_initialize registerTraceClass `{trace_class}"
                    )) || first.starts_with(&format!("registerTraceClass `{trace_class}")),
                    "{}: unexpected trace class declaration `{first}`",
                    row.declared_at
                );
                assert_eq!(
                    (expected_type, expected_value.as_str()),
                    ("Bool", "false"),
                    "{}: trace class defaults must be Bool(false)",
                    row.declared_at
                );
                continue;
            }
            // The pinned declaration at Options.lean:171 has two spaces
            // before its colon. Keep checking the exact source spelling.
            let gap = if row.name == "pp.safeShadowing" {
                "  "
            } else {
                " "
            };
            assert_eq!(
                declaration
                    .first()
                    .map(|first| first.trim_end().trim_start_matches("public ")),
                Some(
                    format!(
                        "register_builtin_option {}{gap}: {expected_type} := {{",
                        row.name
                    )
                    .as_str()
                ),
                "{}",
                row.declared_at
            );
            let value = declaration
                .iter()
                .find_map(|line| line.trim().strip_prefix("defValue"))
                .and_then(|rest| rest.trim().strip_prefix(":="))
                .map(|value| {
                    value
                        .split("--")
                        .next()
                        .unwrap_or(value)
                        .trim()
                        .trim_end_matches(',')
                        .to_owned()
                })
                .unwrap_or_else(|| panic!("{}: no defValue", row.declared_at));
            // Resolve named defaults where the pin defines them.
            let definition = match value.as_str() {
                "defaultMaxRecDepth" => Some("Init/Prelude.lean"),
                "defWidth" => Some("Init/Data/Format/Basic.lean"),
                _ => None,
            };
            let value = if let Some(path) = definition {
                let source = std::fs::read_to_string(sources.join(path)).unwrap();
                source
                    .split_once(&format!("def {value}"))
                    .and_then(|(_, rest)| rest.split_once(":="))
                    .and_then(|(_, rest)| rest.split_whitespace().next())
                    .unwrap_or_else(|| panic!("{path}: missing definition of {value}"))
                    .to_owned()
            } else {
                value
            };
            assert_eq!(value, expected_value, "{}", row.declared_at);
        }
    }

    #[test]
    fn names_are_unique_and_honored_rows_are_the_ones_this_engine_reads() {
        let mut names: Vec<_> = ROWS.iter().map(|row| row.name).collect();
        names.sort_unstable();
        let before = names.len();
        names.dedup();
        assert_eq!(names.len(), before, "a name has two rows");
        let honored: Vec<_> = ROWS
            .iter()
            .filter(|row| matches!(row.policy, Honored | HonoredAtLeast { .. } | HonoredOff))
            .map(|row| row.name)
            .collect();
        // `genCtorIdx`: `finish_constructor_auxiliaries` (`fln`, `source_records/auxiliaries.rs`).
        // `backward.isDefEq.implicitBump`: queue_argument and
        // `backward.isDefEq.respectTransparency.types`: assignment_transparency
        // in constraint/unify/application_congruence.rs, exercised by source_relaxed_auto_implicits.
        // `backward.isDefEq.respectTransparency.instanceSearchTypes` controls
        // instance_assignment_allowed in constraint/unify/pending.rs.
        // `simprocs`: rewrite/simplify.rs; source_simp_config selects and disables
        // conditional pre-steps with the ordinary ite_true theorem erased.
        // `tactic.skipAssignedInstances`: matching/instance_args.rs;
        // source_simp_instance_matching exercises both values.
        // `eval.derive.repr`: evaluation.rs; source_deriving_repr exercises
        // private instance derivation and its explicit opt-out.
        // `stderrAsMessages`: presented `#eval` stream capture (`fln`, lib.rs);
        // `presented_evaluations_do_not_escape_their_command_streams` sets it false.
        // `stderrAsMessages`: the source executor's stderr routing (`fln`, `lib.rs`);
        // runtime/stdout/tests/input/stderr.rs exercises scoped and persistent values.
        // `autoImplicit` and `relaxedAutoImplicit`: `auto_bound_name` (source.rs);
        // the source auto-implicit tests exercise their header eligibility rules.
        // `Elab.async`: the names `native_decide` gives its axioms (source.rs,
        // tactics/decision.rs); `source_native_decide` sets it false.
        // `linter.*`: the missing-docs, unused-variables, unused-simp-args, deprecated-syntax,
        // defProp and checkUnivs warnings (`fln`, `unused_variables.rs` and `linters.rs`);
        // `linter.deprecated.deprecatedTarget`: `linters::deprecated_attribute_warnings` in
        // `fln`, exercised by `deprecated_constants`.
        // `linter.deprecated.syntax`: SourceGrammar::deprecated_uses in `fln`,
        // exercised across module imports and scoped options in source_module_grammar.
        // `unused_variables_lint` and `source_unused_simp_args` set each one.
        // `warn.sorry`: the source executor's "declaration uses `sorry`" warning (`fln`,
        // `execute_source_command_stream`); `sorry_is_admitted_with_the_pins_warnings` sets it false.
        // `warn.classDefReducibility`: the class-typed `def` warning (`fln`, `linters.rs`);
        // `class_def_reducibility` sets it false.
        // `pp.*`: the term printer's `PpOptions::read` (`fln`, `pretty/options.rs`), which
        // `Printer::in_scope` reads from the scope (`pretty.rs`): `pp.all`, `pp.explicit`,
        // `pp.universes`, `pp.notation`, `pp.coercions`, `pp.coercions.types`, `pp.natLit`,
        // `pp.numericTypes`, `pp.fullNames`, `pp.privateNames` and `pp.tagAppFns` in
        // `Printer::application`, `Printer::numeric_literal` and `Printer::constant_head`;
        // `pp.proofs` and `pp.beta` in `Printer::doc`; `pp.funBinderTypes` in
        // `Printer::typed_lambda`; `pp.piBinderTypes`, `pp.piBinderNames`, `pp.piBinderNames.hygienic` and
        // `pp.foralls` in `Printer::pi`; `pp.letVarTypes` in `Printer::let_type`;
        // `pp.structureInstances` and `pp.structureInstanceTypes` in
        // `Printer::structure_instance`, with `.flatten` and `.defaults` in `structure_fields`.
        // `pp.fieldNotation` and `.generalized` in `field_notation_for`; `pp.instances` and
        // `pp.instanceTypes` in `Printer::explicit_application`; `pp.match` in
        // `Printer::builtin_unreproduced`. Applications and matches share `should_show_motive`
        // for `pp.motives.*`. `bound_name_avoiding` reads `pp.safeShadowing`.
        // `Printer::raw_expr` bypasses delaboration under `pp.raw`.
        // `Printer::finish_doc` applies `pp.oneline` at `format.width`. The printer selects
        // syntax tokens under `pp.unicode` and `pp.unicode.fun` before layout.
        // `fln-cli`'s `source_check_pp_options` tests these
        // settings against the pin, and `pretty::options`' unit test reads `pp.all`'s defaults.
        // `open_query_variables` reads `pp.mvars` and `pp.mvars.anonymous`. Sorts
        // and constant universes use `pp.mvars.levels`.
        assert_eq!(
            honored,
            [
                "genCtorIdx",
                "genInjectivity",
                "genSizeOf",
                "genSizeOfSpec",
                "bootstrap.inductiveCheckResultingUniverse",
                "backward.isDefEq.implicitBump",
                "backward.isDefEq.respectTransparency",
                "backward.isDefEq.respectTransparency.types",
                "backward.isDefEq.respectTransparency.instanceSearchTypes",
                "backward.match.rowMajor",
                "backward.inferInstanceAs.wrap",
                "backward.split",
                "backward.proofsInPublic",
                "bootstrap.genMatcherCode",
                "checkBinderAnnotations",
                "allowUnsafeReducibility",
                "simprocs",
                "tactic.skipAssignedInstances",
                "tactic.customEliminators",
                "tactic.fun_induction.unfolding",
                "autoLift",
                "eval.pp",
                "eval.type",
                "eval.derive.repr",
                "stderrAsMessages",
                "maxHeartbeats",
                "synthInstance.maxSize",
                "maxSynthPendingDepth",
                "autoImplicit",
                "relaxedAutoImplicit",
                "Elab.async",
                "guard_msgs.diff",
                "linter.all",
                "linter.unusedVariables",
                "linter.unusedSimpArgs",
                "linter.missingDocs",
                "linter.deprecated",
                "linter.deprecated.deprecatedTarget",
                "linter.defProp",
                "linter.unusedVariables.funArgs",
                "linter.unusedVariables.patternVars",
                "linter.deprecated.syntax",
                "linter.checkUnivs",
                "warn.sorry",
                "warn.classDefReducibility",
                "format.width",
                "pp.oneline",
                "pp.all",
                "pp.notation",
                "pp.unicode",
                "pp.unicode.fun",
                "pp.match",
                "pp.motives.pi",
                "pp.motives.nonConst",
                "pp.motives.all",
                "pp.coercions",
                "pp.coercions.types",
                "pp.universes",
                "pp.fullNames",
                "pp.privateNames",
                "pp.funBinderTypes",
                "pp.piBinderTypes",
                "pp.piBinderNames",
                "pp.piBinderNames.hygienic",
                "pp.foralls",
                "pp.letVarTypes",
                "pp.natLit",
                "pp.numericTypes",
                "pp.beta",
                "pp.structureInstances",
                "pp.structureInstances.flatten",
                "pp.structureInstances.defaults",
                "pp.fieldNotation",
                "pp.fieldNotation.generalized",
                "pp.structureInstanceTypes",
                "pp.safeShadowing",
                "pp.tagAppFns",
                "pp.instances",
                "pp.instanceTypes",
                "pp.raw",
                "pp.mvars.anonymous",
                "pp.mvars.levels",
                "pp.mvars",
                "pp.explicit",
                "pp.proofs",
                "trace.Meta.Tactic.simp.discharge",
                "trace.Meta.Tactic.simp.rewrite",
                "trace.split.failure"
            ]
        );
    }
}
