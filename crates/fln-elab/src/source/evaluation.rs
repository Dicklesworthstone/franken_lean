//! An explicitly requested printer around one fully resolved evaluation term.
//! The retained transaction keeps original obligations and spent work intact;
//! neither this candidate nor its selected dictionary grants admission.
use super::*;
use fln_core::options::DataValue;
use fln_env::constants::ConstantInfo;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PrintingError {
    MissingPrinter,
    MissingComponent(Name),
    MessageData,
    Proof,
    Type,
    UnsupportedOption(Name),
}

impl std::fmt::Display for PrintingError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::MissingPrinter => f.write_str(
                "#eval could not synthesize a Repr or ToString instance for the result type",
            ),
            Self::MissingComponent(name) => write!(
                f,
                "#eval printing requires the actual `{}` declaration",
                name.to_display_string(),
            ),
            Self::MessageData => f.write_str(
                "#eval printing through Lean.MessageData and its higher-priority ToExpr instances is not implemented",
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

/// BuiltinEvalCommand.elabTermForEval decides propositions after synthesis,
/// before choosing a printer. Raw callers must compile the same Bool.
fn eval_term(
    syntax: &Syntax,
    generated_name: &Name,
    context: &mut Context,
) -> Result<Typed, NatDefinitionElabError> {
    let QueryTerm { term, .. } = query_term(syntax, generated_name, context, true)?;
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
    if let Some(sort) = context.known_type(&term.type_)?
        && matches!(context.whnf(&sort)?.node(), ExprNode::Sort { level } if level.is_zero())
    {
        return Err(error(PrintingError::Proof));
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

/// An unadmitted action whose successful result is either silent Unit or a
/// checked Format. The caller must still admit and execute the declaration.
pub enum PreparedIoEvaluation {
    Unit(Declaration),
    Format(Declaration),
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

    /// Retain the original evaluation candidate without adding a printer.
    pub fn into_raw(self) -> Declaration {
        query_declaration(self.name, self.term, Vec::new(), self.safety)
    }

    /// Use the pin's Init-level order: `repr value`, then
    /// `Std.Format.text (ToString.toString value)`. Each application retains
    /// the original expression exactly once. A missing printer leaves the
    /// original candidate and spent work available for one admitted deriving
    /// attempt; no user expression has been executed.
    pub fn format(&mut self) -> Result<Declaration, NatDefinitionElabError> {
        let result = self.format_value()?;
        self.context.check_compiled_recursors(&result)?;
        Ok(query_declaration(
            self.name.clone(),
            result,
            Vec::new(),
            self.safety,
        ))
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
        let printed = printed?;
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
        let expected = Expr::app(monad, Expr::const_(name("Std.Format"), Vec::new()));
        self.context.constrain_type(&result.type_, &expected)?;
        self.context.flush(true)?;
        self.context.check_compiled_recursors(&result)?;
        Ok(PreparedIoEvaluation::Format(query_declaration(
            self.name.clone(),
            result,
            Vec::new(),
            self.safety,
        )))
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

    fn format_value(&mut self) -> Result<Typed, NatDefinitionElabError> {
        if self
            .context
            .txn
            .env
            .contains(&name("Lean.MessageData.ofFormat"))
        {
            return Err(error(PrintingError::MessageData));
        }
        for (option, supported) in [
            ("format.width", DataValue::OfNat(120)),
            ("eval.type", DataValue::OfBool(false)),
        ] {
            let option = name(option);
            if self
                .context
                .txn
                .options
                .find(&option)
                .is_some_and(|value| value != &supported)
            {
                return Err(error(PrintingError::UnsupportedOption(option)));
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
            return Err(error(PrintingError::MissingPrinter));
        };
        let format_name = name("Std.Format");
        if !self.context.txn.env.contains(&format_name) {
            return Err(error(PrintingError::MissingComponent(format_name)));
        }
        let format = self.context.constant(&format_name)?;
        self.context.constrain_type(&result.type_, &format.value)?;
        Ok(result)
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
