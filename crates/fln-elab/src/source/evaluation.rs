//! An explicitly requested printer around one fully resolved evaluation term.
//! The retained transaction keeps original obligations and spent work intact;
//! neither this candidate nor its selected dictionary grants admission.
use super::instances::nonmatch;
use super::*;
use fln_core::options::DataValue;
use fln_env::constants::ConstantInfo;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PrintingError {
    /// No printer, in a world that does not declare every class the pin would have searched.
    /// `mkFormat` failed: no `Lean.MessageData.ofFormat`, so no `ToExpr` was tried.
    MissingPrinter,
    /// `mkMessageData` failed, which tries `ToExpr` before `mkFormat`.
    MissingMessageDataPrinter,
    /// Every class the pin searches is declared, and none has an instance for the type.
    NoInstance(Box<NoPrinterInstance>),
    MissingComponent(Name),
    MessageData,
    Proof,
    Type,
    UnsupportedOption(Name),
}

/// What the pin prints when `#eval` finds no printer (`mkFormat` and `mkMessageData`, vendored
/// `Lean/Elab/BuiltinEvalCommand.lean`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NoPrinterInstance {
    pub type_: Expr,
    /// `mkMessageData` reports it, which also tried `ToExpr`.
    pub message_data: bool,
    /// The type is `m α` for a monad `m`, and an `α` could be printed: what is missing is a way
    /// to run it.
    pub monadic: bool,
    pub lean_message: Option<String>,
}

impl NoPrinterInstance {
    /// The message without the type's own line.
    pub fn summary(&self) -> &'static str {
        if self.monadic {
            "Unable to synthesize `MonadEval` instance to adapt"
        } else if self.message_data {
            "Could not synthesize a `ToExpr`, `Repr`, or `ToString` instance for type"
        } else {
            "could not synthesize a `Repr` or `ToString` instance for type"
        }
    }

    /// The whole message, `type_` being the printed type.
    pub fn message(&self, type_: &str) -> String {
        let mut message = format!("{}\n  {}", self.summary(), type_.replace('\n', "\n  "));
        if self.monadic {
            message.push_str("\nto `IO` or `Lean.Elab.Command.CommandElabM`.");
        }
        message
    }
}

impl std::fmt::Display for PrintingError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::MissingPrinter => f.write_str(
                "#eval could not synthesize a Repr or ToString instance for the result type",
            ),
            Self::MissingMessageDataPrinter => f.write_str(
                "#eval could not synthesize a ToExpr, Repr, or ToString instance for the result type",
            ),
            Self::NoInstance(missing) => {
                f.write_str(missing.lean_message.as_deref().unwrap_or(missing.summary()))
            }
            Self::MissingComponent(name) => write!(
                f,
                "#eval printing requires the actual `{}` declaration",
                name.to_display_string(),
            ),
            Self::MessageData => f.write_str(
                "#eval printing requires a supported Lean.MessageData presentation contract",
            ),
            Self::Proof => f.write_str("Cannot evaluate, proofs are not computationally relevant"),
            Self::Type => f.write_str("Cannot evaluate, types are not computationally relevant"),
            Self::UnsupportedOption(name) => write!(
                f,
                "#eval presentation does not implement the selected `{}` option",
                name.to_display_string(),
            ),
        }
    }
}

fn missing_instance(error: &NatDefinitionElabError) -> bool {
    matches!(
        error,
        NatDefinitionElabError::Inference(SourceInferenceError::InstanceSynthesisRequired(_))
    )
}

fn error(reason: PrintingError) -> NatDefinitionElabError {
    failure(SourceInferenceError::EvaluationPrinting(reason))
}

fn name(text: &str) -> Name {
    Name::from_components(text.split('.'))
}

fn decide(context: &mut Context, proposition: Expr) -> Result<Typed, NatDefinitionElabError> {
    let dictionary = context.decision_dictionary(&proposition)?;
    Ok(Typed {
        value: Expr::app(
            Expr::app(context.decide_constant(), proposition),
            dictionary,
        ),
        type_: Expr::const_(name("Bool"), vec![]),
    })
}

/// BuiltinEvalCommand.elabTermForEval refuses proofs, decides propositions after
/// synthesis, and refuses types before choosing a printer. Raw callers must
/// compile the same Bool.
fn eval_term(
    syntax: &Syntax,
    generated_name: &Name,
    context: &mut Context,
) -> Result<Typed, NatDefinitionElabError> {
    let QueryTerm { term, .. } = query_term(syntax, generated_name, context, true)?;
    if let Some(sort) = context.known_type(&term.type_)?
        && matches!(context.whnf(&sort)?.node(), ExprNode::Sort { level } if level.is_zero())
    {
        return Err(error(PrintingError::Proof));
    }
    let type_ = context.whnf(&term.type_)?;
    if let ExprNode::Sort { level } = type_.node() {
        if !level.is_zero() {
            return Err(error(PrintingError::Type));
        }
        let term = decide(context, term.value)?;
        let term = context.finish(term)?;
        context.check_compiled_recursors(&term)?;
        return Ok(term);
    }
    Ok(term)
}

pub(crate) fn raw(
    syntax: &Syntax,
    name: Name,
    environment: &Environment,
    budget: Budget,
    scope: Option<&SourceScope>,
) -> Result<Declaration, NatDefinitionElabError> {
    let mut context = match scope {
        Some(scope) => Context::scoped(environment, budget, scope)?,
        None => Context::new(environment, budget),
    };
    context.txn.allow_unsafe = true;
    let term = eval_term(syntax, &name, &mut context)?;
    Ok(query_declaration(
        name,
        term,
        Vec::new(),
        DefinitionSafety::Unsafe,
    ))
}

/// `#guard e` (`syntax (name := guardCmd) "#guard " term : command`, Init/Guard.lean:127). The pin's
/// `evalGuardCmd` (Lean/Elab/Tactic/Guard.lean) elaborates `e` ensuring type `Bool`, where a
/// decidable proposition `p` becomes `Decidable.decide p` by coercion. It then evaluates the
/// result and fails unless it is `true`; the caller does that with the declaration built here.
fn guard_term(syntax: &Syntax, context: &mut Context) -> Result<Typed, NatDefinitionElabError> {
    let parts = expect_node(
        syntax,
        &parser_kind(&["Command", "guardCmd"]),
        2,
        "Lean.Parser.Command.guardCmd",
    )?;
    expect_atom(&parts[0], "#guard", "guard keyword")?;
    let bool_type = Expr::const_(name("Bool"), vec![]);
    let term = context.term(&parts[1], Some(bool_type.clone()))?;
    let type_ = context.whnf(&term.type_)?;
    let term = if type_ == bool_type {
        term
    } else if matches!(type_.node(), ExprNode::Sort { level } if level.is_zero()) {
        // `decPropToBool` (Init/Coe.lean): the proposition is decided.
        decide(context, term.value)?
    } else {
        return Err(failure(SourceInferenceError::ExpectedType));
    };
    let term = context.finish(term)?;
    context.check_compiled_recursors(&term)?;
    Ok(term)
}

/// One closed, fully resolved but unadmitted `#eval` candidate. Its original
/// context stays private so selecting a printer cannot refund elaboration work
/// or lose obligations. The caller may inspect its type to preserve IO handling,
/// then choose exactly one candidate and submit it to ordinary admission.
pub struct PreparedEvaluation {
    name: Name,
    context: Context,
    term: Typed,
    safety: DefinitionSafety,
}

/// An unadmitted pure `#eval` printer candidate whose checked value is either
/// a `Std.Format` (`Repr`/`ToString`) or a `Lean.Expr` (`Lean.ToExpr` under
/// `Lean.MessageData.ofFormat` with `eval.pp = true`).
pub enum PreparedFormat {
    Format(Declaration),
    Expr(Declaration),
}

/// An unadmitted action whose successful result is silent Unit, a checked
/// `Std.Format`, or a checked `Lean.Expr`. The caller must still admit and
/// execute the declaration.
pub enum PreparedIoEvaluation {
    Unit(Declaration),
    Format(Declaration),
    Expr(Declaration),
}

enum FormattedValue {
    Format(Typed),
    Expr(Typed),
}

impl PreparedEvaluation {
    pub fn new(
        syntax: &Syntax,
        generated_name: Name,
        environment: &Environment,
        budget: Budget,
        scope: &SourceScope,
    ) -> Result<Self, NatDefinitionElabError> {
        let mut context = Context::scoped(environment, budget, scope)?;
        let guard = syntax.kind() == Some(&parser_kind(&["Command", "guardCmd"]));
        let term = if guard {
            guard_term(syntax, &mut context).and_then(|term| {
                context.publish_deprecated_uses()?;
                context.flush_simp_arg_lints();
                Ok(term)
            })
        } else {
            eval_term(syntax, &generated_name, &mut context)
        }
        .map_err(|error| with_pin_unknown_name_wording(error, environment))?;
        Ok(Self {
            name: generated_name,
            context,
            term,
            // BuiltinEvalCommand.addAndCompileExprForEval uses an unsafe
            // temporary definition. #guard's evalExpr remains safe. Every
            // candidate still passes ordinary council admission.
            safety: if guard {
                DefinitionSafety::Safe
            } else {
                DefinitionSafety::Unsafe
            },
        })
    }

    pub fn type_(&self) -> &Expr {
        &self.term.type_
    }

    /// Configured `format.width` option value (default `Std.Format.defWidth = 120`).
    pub fn format_width(&self) -> usize {
        match self.context.txn.options.find(&name("format.width")) {
            Some(DataValue::OfNat(width)) => usize::try_from(*width).unwrap_or(usize::MAX),
            _ => 120,
        }
    }

    /// Whether `eval.type` is enabled in the effective evaluation scope.
    pub fn eval_type(&self) -> bool {
        self.context.txn.options.get_bool(&name("eval.type"), false)
    }

    /// Whether `eval.pp` (`ToExpr` priority when `MessageData` is imported) is enabled.
    pub fn eval_pp(&self) -> bool {
        self.context.txn.options.get_bool(&name("eval.pp"), true)
    }

    /// Whether the imported environment carries `Lean.MessageData.ofFormat`.
    pub fn has_message_data_surface(&self) -> bool {
        self.context
            .txn
            .env
            .contains(&name("Lean.MessageData.ofFormat"))
    }

    /// Elaboration heartbeats consumed so far, including any failed printer searches.
    pub fn heartbeats_consumed(&self) -> u64 {
        self.context.txn.budget.heartbeats_consumed
    }

    /// Retain the original evaluation candidate without adding a printer.
    pub fn into_raw(self) -> Declaration {
        query_declaration(self.name, self.term, Vec::new(), self.safety)
    }

    /// Resolve the presentation instance in the actual imported environment:
    /// when `Lean.MessageData.ofFormat` is present and `eval.pp` is true, try
    /// `Lean.ToExpr.toExpr` first; otherwise (or on fallback) try `Repr` then
    /// `Std.Format.text (ToString.toString value)`. Each application retains
    /// the original expression exactly once and never refunds spent work.
    pub fn format(&mut self) -> Result<PreparedFormat, NatDefinitionElabError> {
        match self.format_value()? {
            FormattedValue::Format(result) => {
                self.context.check_compiled_recursors(&result)?;
                Ok(PreparedFormat::Format(query_declaration(
                    self.name.clone(),
                    result,
                    Vec::new(),
                    self.safety,
                )))
            }
            FormattedValue::Expr(result) => {
                self.context.check_compiled_recursors(&result)?;
                Ok(PreparedFormat::Expr(query_declaration(
                    self.name.clone(),
                    result,
                    Vec::new(),
                    self.safety,
                )))
            }
        }
    }

    /// Whether the pin runs this value as an action: `mkMAct?` (vendored
    /// src/Lean/Elab/BuiltinEvalCommand.lean) asks for `MonadEvalT.monadEval` into `IO`, and
    /// without it the value is an ordinary one to print. `ExceptT String IO Nat` unfolds to an
    /// `IO` action and still has no such instance, so its exception would go unnoticed.
    ///
    /// `None` where that question cannot be asked here: a declaration it needs is absent or was
    /// never registered as the class it is, or an elaborator monad is present, which the pin asks
    /// for first.
    pub fn runs_in_io(&mut self) -> Result<Option<bool>, NatDefinitionElabError> {
        let adapter = name("MonadEvalT.monadEval");
        let io = name("IO");
        let env = &self.context.txn.env;
        if !env.contains(&adapter)
            || !env.contains(&io)
            || ["Lean.CoreM", "Lean.Meta.MetaM", "Lean.Elab.Term.TermElabM"]
                .iter()
                .any(|monad| env.contains(&name(monad)))
        {
            return Ok(None);
        }
        if !self
            .context
            .instance_registry()?
            .is_class(&name("MonadEvalT"))
        {
            return Ok(None);
        }
        let saved = self.context.clone();
        let adapted = (|| {
            let adapter = self.context.constant(&adapter)?;
            let adapter = self
                .context
                .insert_implicits(adapter, ImplicitInsertion::ExplicitArgument)?;
            let result = self.context.match_apply(adapter, self.term.clone())?;
            let value = self.context.hole(Expr::sort(Level::one()))?;
            let expected = Expr::app(self.context.constant(&io)?.value, value);
            self.context.constrain(&result.type_, &expected)?;
            self.context.finish(result)
        })();
        let spent = self.context.txn.budget.heartbeats_consumed;
        self.context = saved;
        self.context.txn.budget.heartbeats_consumed = spent;
        match adapted {
            Ok(_) => Ok(Some(true)),
            Err(error) if nonmatch(&error) || missing_instance(&error) => Ok(Some(false)),
            Err(error) => Err(error),
        }
    }

    /// The pin's diagnosis of a value without a printer: its type is `m α`, `m` is a monad, and
    /// an `α` has a printer (`elabEvalCoreUnsafe`'s handler, same file).
    fn is_unrunnable_action(&mut self) -> Result<bool, NatDefinitionElabError> {
        let class = name("Monad");
        if !self.context.instance_registry()?.is_class(&class) {
            return Ok(false);
        }
        let type_ = self.context.whnf_with_transparency(
            &self.term.type_,
            UnificationTransparency::Abbreviations,
            false,
        )?;
        let ExprNode::App {
            f: monad,
            a: payload,
        } = type_.node()
        else {
            return Ok(false);
        };
        let saved = self.context.clone();
        let original = self.term.clone();
        let printable = (|| {
            let Some(monad_type) = self.context.known_type(monad)? else {
                return Ok(false);
            };
            let class = self.context.constant(&class)?;
            let class = self.context.match_apply(
                class,
                Typed {
                    value: monad.clone(),
                    type_: monad_type,
                },
            )?;
            let dictionary = self.context.instance_hole(class.value.clone())?;
            self.context.finish(Typed {
                value: dictionary,
                type_: class.value,
            })?;
            let id = FVarId(self.context.fresh_name()?);
            self.context.txn.lctx.add_param(
                id.clone(),
                name("x"),
                payload.clone(),
                BinderInfo::Default,
            );
            self.term = Typed {
                value: Expr::fvar(id),
                type_: payload.clone(),
            };
            self.format_value().map(|_| true)
        })();
        let spent = self.context.txn.budget.heartbeats_consumed;
        self.context = saved;
        self.context.txn.budget.heartbeats_consumed = spent;
        self.term = original;
        match printable {
            Ok(printable) => Ok(printable),
            Err(error)
                if nonmatch(&error)
                    || missing_instance(&error)
                    || matches!(
                        error,
                        NatDefinitionElabError::Inference(
                            SourceInferenceError::EvaluationPrinting(_)
                        )
                    ) =>
            {
                Ok(false)
            }
            Err(error) => Err(error),
        }
    }

    /// Map the selected printer over one already resolved IO action, using its
    /// canonical checked monad rather than inferring a Reader functor from an
    /// exposed world-token arrow. This constructs ordinary `Functor.map` code;
    /// no action is executed during selection, and its original expression
    /// occurs exactly once in the resulting declaration.
    pub fn io_presentation(
        &mut self,
        monad: Expr,
        payload: Expr,
    ) -> Result<PreparedIoEvaluation, NatDefinitionElabError> {
        let monad_type = self
            .context
            .known_type(&monad)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let payload_type = self
            .context
            .known_type(&payload)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let action_type = self.context.match_apply(
            Typed {
                value: monad.clone(),
                type_: monad_type.clone(),
            },
            Typed {
                value: payload.clone(),
                type_: payload_type,
            },
        )?;
        self.context
            .constrain_type(&self.term.type_, &action_type.value)?;
        self.context.flush(true)?;

        let unit_name = name("Unit");
        if self.context.txn.env.contains(&unit_name) {
            let unit = self.context.constant(&unit_name)?;
            if self.context.defeq_guarded(&payload, &unit.value)? {
                // The pin's monadic Unit branch does not ask for any printer
                // and ignores options that only affect a printed value.
                return Ok(PreparedIoEvaluation::Unit(query_declaration(
                    self.name.clone(),
                    self.term.clone(),
                    Vec::new(),
                    self.safety,
                )));
            }
        }

        let original = self.term.clone();
        let saved_locals = self.context.txn.lctx.clone();
        let id = FVarId(self.context.fresh_name()?);
        self.context.txn.lctx.add_param(
            id.clone(),
            Name::anonymous(),
            payload.clone(),
            BinderInfo::Default,
        );
        self.term = Typed {
            value: Expr::fvar(id.clone()),
            type_: payload.clone(),
        };
        let printed = self.format_value();
        // A missing payload printer is resolved by the same single fallback
        // as a pure result. Restore the action and local context even on that
        // failure, so retrying cannot map the printer over its own temporary
        // local or execute the action more than once.
        self.context.txn.lctx = saved_locals;
        self.term = original.clone();
        let (printed, is_expr) = match printed? {
            FormattedValue::Format(printed) => (printed, false),
            FormattedValue::Expr(printed) => (printed, true),
        };
        let printer = Typed {
            value: Expr::lam(
                Name::anonymous(),
                payload.clone(),
                printed
                    .value
                    .abstract_fvar(&id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                BinderInfo::Default,
            ),
            type_: Expr::forall_e(
                Name::anonymous(),
                payload,
                printed
                    .type_
                    .abstract_fvar(&id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                BinderInfo::Default,
            ),
        };
        let map_name = name("Functor.map");
        if !self.context.txn.env.contains(&map_name) {
            return Err(error(PrintingError::MissingComponent(map_name)));
        }
        let map = self.context.constant(&map_name)?;
        // Its first implicit argument is fixed explicitly. In particular,
        // normalizing `IO A` to its arrow cannot redirect instance selection.
        let map = self.context.match_apply(
            map,
            Typed {
                value: monad.clone(),
                type_: monad_type,
            },
        )?;
        let map = self
            .context
            .insert_implicits(map, ImplicitInsertion::ExplicitArgument)?;
        let map = self.context.match_apply(map, printer)?;
        let result = self.context.match_apply(map, original)?;
        let result = self.context.finish(result)?;
        let expected_target = if is_expr {
            name("Lean.Expr")
        } else {
            name("Std.Format")
        };
        let expected = Expr::app(monad, Expr::const_(expected_target, Vec::new()));
        self.context.constrain_type(&result.type_, &expected)?;
        self.context.flush(true)?;
        self.context.check_compiled_recursors(&result)?;
        let declaration = query_declaration(self.name.clone(), result, Vec::new(), self.safety);
        Ok(if is_expr {
            PreparedIoEvaluation::Expr(declaration)
        } else {
            PreparedIoEvaluation::Format(declaration)
        })
    }

    /// The pin's `mkFormat` fallback derives only the outer inductive type;
    /// missing printers of its fields are not recursively derived. The caller
    /// must admit every generated helper and dictionary before retrying.
    pub fn automatic_deriving_target(
        &mut self,
        carrier: &Expr,
    ) -> Result<Option<deriving::DerivingTarget>, NatDefinitionElabError> {
        if !self
            .context
            .txn
            .options
            .get_bool(&name("eval.derive.repr"), true)
        {
            return Ok(None);
        }
        // A prelude world may not contain even the Repr class. Derivation
        // cannot manufacture its checked interface or borrow it from Init.
        if !self.context.txn.env.contains(&name("Repr")) {
            return Ok(None);
        }
        let carrier = self.context.whnf(carrier)?;
        let mut head = &carrier;
        while let ExprNode::App { f, .. } = head.node() {
            self.context.tick()?;
            head = f;
        }
        let ExprNode::Const { name, .. } = head.node() else {
            return Ok(None);
        };
        if !matches!(
            self.context.txn.env.find(name),
            Some(ConstantInfo::Induct(_))
        ) {
            return Ok(None);
        }
        let structures = crate::records::imported::ImportedStructures::read(&self.context.txn.env)
            .map_err(|reason| failure(SourceInferenceError::Record(reason)))?;
        Ok(Some(deriving::DerivingTarget {
            name: name.clone(),
            is_record: structures.get(name).is_some(),
        }))
    }

    /// Resume printer selection in the caller's checked successor. Keep the
    /// original term, metavariables, options and spent work, including failed
    /// printer searches. This does not admit the environment or any candidate.
    pub fn use_deriving_environment(
        &mut self,
        environment: &Environment,
    ) -> Result<(), NatDefinitionElabError> {
        self.context.txn.env = self
            .context
            .source_scope
            .local_reducibility
            .environment(environment)
            .map_err(|reason| {
                failure(SourceInferenceError::Unification(Box::new(
                    UnificationError::Reducibility(reason),
                )))
            })?;
        self.context.registry_cache = crate::instances::RegistryCache::default();
        self.context.txn.registry_cache = self.context.registry_cache.clone();
        Ok(())
    }

    fn validate_presentation_options(&self) -> Result<(), NatDefinitionElabError> {
        let width_option = name("format.width");
        if let Some(value) = self.context.txn.options.find(&width_option)
            && !matches!(value, DataValue::OfNat(_))
        {
            return Err(error(PrintingError::UnsupportedOption(width_option)));
        }
        for option_name in ["eval.type", "eval.pp"] {
            let option = name(option_name);
            if let Some(value) = self.context.txn.options.find(&option)
                && !matches!(value, DataValue::OfBool(_))
            {
                return Err(error(PrintingError::UnsupportedOption(option)));
            }
        }
        Ok(())
    }

    fn is_unary_const_fn(
        &mut self,
        fn_name: &Name,
        arg_name: &Name,
        ret_name: &Name,
    ) -> Result<bool, NatDefinitionElabError> {
        let Some(info) = self.context.txn.env.find(fn_name).cloned() else {
            return Ok(false);
        };
        let val = info.constant_val();
        if !val.level_params.is_empty() {
            return Ok(false);
        }
        let fn_type = self.context.whnf(&val.type_)?;
        let ExprNode::ForallE {
            binder_type,
            body,
            binder_info,
            ..
        } = fn_type.node()
        else {
            return Ok(false);
        };
        if *binder_info != BinderInfo::Default || body.has_loose_bvars() {
            return Ok(false);
        }
        let arg_whnf = self.context.whnf(binder_type)?;
        let ret_whnf = self.context.whnf(body)?;
        Ok(matches!(
            arg_whnf.node(),
            ExprNode::Const { name, levels } if name == arg_name && levels.is_empty()
        ) && matches!(
            ret_whnf.node(),
            ExprNode::Const { name, levels } if name == ret_name && levels.is_empty()
        ))
    }

    fn has_valid_message_data_surface(&mut self) -> Result<bool, NatDefinitionElabError> {
        let of_format = name("Lean.MessageData.ofFormat");
        if !self.context.txn.env.contains(&of_format) {
            return Ok(false);
        }
        let format_name = name("Std.Format");
        let message_data_name = name("Lean.MessageData");
        if !self.is_unary_const_fn(&of_format, &format_name, &message_data_name)? {
            return Err(error(PrintingError::MessageData));
        }
        Ok(true)
    }

    fn format_value(&mut self) -> Result<FormattedValue, NatDefinitionElabError> {
        self.validate_presentation_options()?;
        let message_data = self.has_valid_message_data_surface()?;
        if message_data && self.eval_pp() {
            let expr_name = name("Lean.Expr");
            let of_expr = name("Lean.MessageData.ofExpr");
            if self.context.txn.env.contains(&of_expr)
                && !self.is_unary_const_fn(&of_expr, &expr_name, &name("Lean.MessageData"))?
            {
                return Err(error(PrintingError::MessageData));
            }
            if self.context.txn.env.contains(&name("Lean.ToExpr"))
                && self.context.txn.env.contains(&expr_name)
                && let Some(expr_result) = self.try_printer("Lean.ToExpr", "Lean.ToExpr.toExpr")?
            {
                let expr_type = self.context.constant(&expr_name)?;
                self.context
                    .constrain_type(&expr_result.type_, &expr_type.value)?;
                return Ok(FormattedValue::Expr(expr_result));
            }
        }
        let result = if let Some(repr) = self.try_printer("Repr", "repr")? {
            repr
        } else if let Some(string) = self.try_printer("ToString", "ToString.toString")? {
            let text_name = name("Std.Format.text");
            if !self.context.txn.env.contains(&text_name) {
                return Err(error(PrintingError::MissingComponent(text_name)));
            }
            let text = self.context.constant(&text_name)?;
            let result = self.context.match_apply(text, string)?;
            self.context.finish(result)?
        } else {
            let declared = |class: &str| self.context.txn.env.contains(&name(class));
            return Err(error(
                if declared("Repr")
                    && declared("ToString")
                    && (!message_data || declared("Lean.ToExpr"))
                {
                    let monadic = self.is_unrunnable_action()?;
                    PrintingError::NoInstance(Box::new(NoPrinterInstance {
                        type_: self.context.instantiate(&self.term.type_)?,
                        message_data,
                        monadic,
                        lean_message: None,
                    }))
                } else if message_data {
                    PrintingError::MissingMessageDataPrinter
                } else {
                    PrintingError::MissingPrinter
                },
            ));
        };
        let format_name = name("Std.Format");
        if !self.context.txn.env.contains(&format_name) {
            return Err(error(PrintingError::MissingComponent(format_name)));
        }
        let format = self.context.constant(&format_name)?;
        self.context.constrain_type(&result.type_, &format.value)?;
        Ok(FormattedValue::Format(result))
    }

    fn try_printer(
        &mut self,
        class: &str,
        function: &str,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        if !self.context.txn.env.contains(&name(class)) {
            return Ok(None);
        }
        let function = name(function);
        if !self.context.txn.env.contains(&function) {
            return Err(error(PrintingError::MissingComponent(function)));
        }
        let original = self.term.clone();
        let mut carrier = original.type_.clone();
        loop {
            self.context.tick()?;
            let saved = self.context.clone();
            let attempted = (|| {
                let function = self.context.constant(&function)?;
                let function = self
                    .context
                    .insert_implicits(function, ImplicitInsertion::ExplicitArgument)?;
                self.context.constrain_type(&original.type_, &carrier)?;
                let result = self.context.match_apply(
                    function,
                    Typed {
                        value: original.value.clone(),
                        type_: carrier.clone(),
                    },
                )?;
                self.context.finish(result)
            })();
            match attempted {
                Ok(result) => return Ok(Some(result)),
                Err(NatDefinitionElabError::Inference(
                    SourceInferenceError::InstanceSynthesisRequired(_),
                )) => {
                    let spent = self.context.txn.budget.heartbeats_consumed;
                    self.context = saved;
                    self.context.txn.budget.heartbeats_consumed = spent;
                    // `mkDeltaInstProj` also unfolds the carrier when ordinary
                    // instance selection cannot find its printer. The value
                    // remains unchanged and its type conversion is checked.
                    let reduced = self.context.whnf(&carrier)?;
                    if reduced == carrier {
                        return Ok(None);
                    }
                    carrier = reduced;
                }
                Err(error) => return Err(error),
            }
        }
    }
}
