//! The pin's eliminator elaboration for recursor heads (`elabAsElim`, vendored at
//! `vendor/lean4-src/src/Lean/Elab/App.lean:976-1420`), bead
//! `fln-recursor-motive-elab-as-elim-3jsg`.
//!
//! An application of a recursor whose motive is not supplied does not infer the
//! motive by unification. The pin
//! - postpones the whole application while the expected type is unknown
//!   (`tryPostponeIfNoneOrMVar`), and refuses it if that type never arrives;
//! - elaborates the major premises (the motive's arguments and, transitively,
//!   the parameters their types mention) first, against their binder types;
//! - builds the motive by abstracting the major premises out of the expected type
//!   (`mkMotive`, which `kabstract`s each one) and assigns it;
//! - only then elaborates the remaining explicit arguments, whose expected types
//!   now mention the known motive.
//!
//! Without this, `Chain.rec 0 (fun _ _ ih => ih + 1) c` made the motive a
//! unification problem (`?motive Chain.nil =?= ?α` from the numeral), which was
//! solved out of scope and refused at the declaration's final scope check.
//!
//! What is implemented, mapped to the pin:
//! - `shouldElabAsElim` for recursor constants (`isRec`) and definitions
//!   explicitly tagged by the pin's auxiliary-recursion journal. Native
//!   `casesOn`/`recOn` generation installs those tags only after admission;
//!   imported tags follow the same checked ownership path. User-defined names
//!   receive no eliminator semantics from their suffix. Checked imported
//!   `elab_as_elim` tags additionally select ordinary declarations without
//!   granting auxiliary-recursor reduction or compiler behavior. Source attribute
//!   syntax and the pin's legacy untagged Eq helpers remain separate.
//! - `elabAsElim?`: not under `@` or ellipsis, and not when the motive is
//!   supplied. Named arguments and typed field receivers use the same path;
//!   only a named motive, rather than any named argument, disables it.
//! - `getElabElimExprInfo` (motive position and major positions, including the
//!   transitive closure and the "first-order" rule), `ElabElim.main`,
//!   `finalize` with under-application (expected type specialized) and
//!   over-application (`revertArgs`), and `mkMotive`.
//!
//! One deviation, stated: `kabstract` here replaces subterms that are
//! structurally equal to the major premise after metavariable instantiation.
//! The pin also abstracts subterms that are only definitionally equal to it
//! with the same head symbol and arity.
use super::*;
use application::ApplicationValue;
use fln_env::constants::ConstantInfo;
use std::collections::VecDeque;

/// `ElabElimInfo`: the motive's parameter position and the major positions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct ElimInfo {
    motive_pos: usize,
    majors: Vec<usize>,
}

/// The pin's `Arg.stx`/`Arg.expr` distinction. A field receiver is already
/// elaborated; retaining that expression preserves its metavariables and
/// avoids evaluating or elaborating its source a second time.
#[derive(Clone)]
pub(super) struct EliminatorArguments<'a> {
    positional: VecDeque<ApplicationValue<'a>>,
    named: Vec<(Name, ApplicationValue<'a>)>,
}

impl<'a> EliminatorArguments<'a> {
    pub(super) fn new(
        positional: VecDeque<ApplicationValue<'a>>,
        named: Vec<(Name, ApplicationValue<'a>)>,
    ) -> Self {
        Self { positional, named }
    }

    fn from_syntax(arguments: &'a [Syntax]) -> Self {
        Self {
            positional: arguments.iter().map(ApplicationValue::Syntax).collect(),
            named: Vec::new(),
        }
    }

    fn capture(self) -> CapturedArguments {
        CapturedArguments {
            positional: self
                .positional
                .into_iter()
                .map(CapturedArgument::new)
                .collect(),
            named: self
                .named
                .into_iter()
                .map(|(name, value)| (name, CapturedArgument::new(value)))
                .collect(),
        }
    }
}

#[derive(Clone)]
enum CapturedArgument {
    Syntax(Syntax),
    Elaborated(Typed),
}

impl CapturedArgument {
    fn new(argument: ApplicationValue<'_>) -> Self {
        match argument {
            ApplicationValue::Syntax(syntax) => Self::Syntax(syntax.clone()),
            ApplicationValue::Elaborated(value) => Self::Elaborated(value),
        }
    }

    fn borrowed(&self) -> ApplicationValue<'_> {
        match self {
            Self::Syntax(syntax) => ApplicationValue::Syntax(syntax),
            Self::Elaborated(value) => ApplicationValue::Elaborated(value.clone()),
        }
    }
}

#[derive(Clone)]
struct CapturedArguments {
    positional: Vec<CapturedArgument>,
    named: Vec<(Name, CapturedArgument)>,
}

impl CapturedArguments {
    fn borrowed(&self) -> EliminatorArguments<'_> {
        EliminatorArguments {
            positional: self
                .positional
                .iter()
                .map(CapturedArgument::borrowed)
                .collect(),
            named: self
                .named
                .iter()
                .map(|(name, value)| (name.clone(), value.borrowed()))
                .collect(),
        }
    }
}

enum NextArgument<'a> {
    Supplied {
        value: ApplicationValue<'a>,
        named: bool,
    },
    Implicit,
    Missing,
}

/// An eliminator application waiting for its expected type. `hole` stands for
/// the application where it was written; its type is `expected`.
#[derive(Clone)]
pub(super) struct PostponedEliminator {
    hole: Expr,
    expected: Expr,
    function: Typed,
    arguments: CapturedArguments,
    info: ElimInfo,
    lctx: LocalContext,
    options: KVMap,
}

fn eliminator(reason: &'static str) -> NatDefinitionElabError {
    failure(SourceInferenceError::Eliminator(reason))
}

/// Positions (0-based, outermost binder first) of the loose bound variables of
/// `expr`, which sits under `depth` telescope binders.
fn loose_positions(expr: &Expr, depth: usize, out: &mut Vec<usize>) {
    let mut work = vec![(expr.clone(), 0usize)];
    while let Some((e, offset)) = work.pop() {
        if !e.has_loose_bvars() {
            continue;
        }
        match e.node() {
            ExprNode::BVar { idx } => {
                let idx = *idx as usize;
                if idx >= offset {
                    let k = idx - offset;
                    if k < depth {
                        out.push(depth - 1 - k);
                    }
                }
            }
            ExprNode::App { f, a } => {
                work.push((f.clone(), offset));
                work.push((a.clone(), offset));
            }
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => {
                work.push((binder_type.clone(), offset));
                work.push((body.clone(), offset + 1));
            }
            ExprNode::LetE {
                type_, value, body, ..
            } => {
                work.push((type_.clone(), offset));
                work.push((value.clone(), offset));
                work.push((body.clone(), offset + 1));
            }
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                work.push((expr.clone(), offset));
            }
            _ => {}
        }
    }
}

/// The pin's "first-order" test: every application is headed by a constant.
fn first_order(expr: &Expr) -> bool {
    let mut work = vec![expr.clone()];
    while let Some(e) = work.pop() {
        match e.node() {
            ExprNode::App { .. } => {
                let mut head = e.clone();
                while let ExprNode::App { f, a } = head.node() {
                    work.push(a.clone());
                    head = f.clone();
                }
                if !matches!(head.node(), ExprNode::Const { .. }) {
                    return false;
                }
            }
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => {
                work.push(binder_type.clone());
                work.push(body.clone());
            }
            ExprNode::LetE {
                type_, value, body, ..
            } => {
                work.push(type_.clone());
                work.push(value.clone());
                work.push(body.clone());
            }
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => work.push(expr.clone()),
            _ => {}
        }
    }
    true
}

/// `getElabElimExprInfo` over an eliminator's declared type.
fn elim_info(type_: &Expr) -> Option<ElimInfo> {
    let mut binders = Vec::new();
    let mut result = type_.clone();
    while let ExprNode::ForallE {
        binder_type, body, ..
    } = result.node()
    {
        binders.push(binder_type.clone());
        result = body.clone();
    }
    let depth = binders.len();
    let mut head = result.clone();
    let mut args = Vec::new();
    while let ExprNode::App { f, a } = head.node() {
        args.push(a.clone());
        head = f.clone();
    }
    let ExprNode::BVar { idx } = head.node() else {
        return None;
    };
    let idx = *idx as usize;
    if idx >= depth {
        return None;
    }
    let motive_pos = depth - 1 - idx;
    // The motive's type takes exactly its arguments and returns a sort.
    let mut motive_type = binders.get(motive_pos)?.clone();
    let mut params = 0;
    while let ExprNode::ForallE { body, .. } = motive_type.node() {
        params += 1;
        motive_type = body.clone();
    }
    if params != args.len() || !matches!(motive_type.node(), ExprNode::Sort { .. }) {
        return None;
    }
    let mut set = Vec::new();
    for arg in &args {
        loose_positions(arg, depth, &mut set);
    }
    for (i, binder) in binders.iter().enumerate().rev() {
        if set.contains(&i) {
            let mut more = Vec::new();
            loose_positions(binder, i, &mut more);
            set.extend(more);
        }
    }
    let mut majors = Vec::new();
    for (i, binder) in binders.iter().enumerate() {
        if i == motive_pos {
            continue;
        }
        let mut mentioned = Vec::new();
        loose_positions(binder, i, &mut mentioned);
        if set.contains(&i) || (first_order(binder) && mentioned.iter().any(|p| set.contains(p))) {
            majors.push(i);
        }
    }
    Some(ElimInfo { motive_pos, majors })
}

fn is_hole_syntax(syntax: &Syntax) -> bool {
    syntax.kind() == Some(&parser_kind(&["Term", "hole"]))
}

impl Context {
    pub(super) fn is_auxiliary_recursor(
        &mut self,
        name: &Name,
    ) -> Result<bool, NatDefinitionElabError> {
        self.auxiliary_cache
            .contains(&self.txn.env, name)
            .map_err(|error| failure(SourceInferenceError::AuxiliaryJournal(error)))
    }

    /// `elabAsElim?`: the eliminator information when this application should
    /// be elaborated as an eliminator, and `None` for the ordinary elaborator.
    pub(super) fn eliminator_info(
        &mut self,
        function: &Typed,
        arguments: &[Syntax],
        explicit: bool,
    ) -> Result<Option<ElimInfo>, NatDefinitionElabError> {
        if explicit || application::has_named(arguments) {
            return Ok(None);
        }
        let Some((declared, info)) = self.eliminator_head_info(function)? else {
            return Ok(None);
        };
        self.eliminator_implicit_motive(declared, info, EliminatorArguments::from_syntax(arguments))
    }

    pub(super) fn eliminator_head_info(
        &mut self,
        function: &Typed,
    ) -> Result<Option<(Expr, ElimInfo)>, NatDefinitionElabError> {
        let ExprNode::Const { name, .. } = function.value.node() else {
            return Ok(None);
        };
        let Some(info) = self.txn.env.find(name).cloned() else {
            return Ok(None);
        };
        let declared = match info {
            ConstantInfo::Rec(recursor) => recursor.base.type_,
            ConstantInfo::Defn(definition) if self.is_auxiliary_recursor(name)? => {
                definition.base.type_
            }
            _ => {
                let Some(declared) = self
                    .eliminator_tag_cache
                    .declared_type(&self.txn.env, name)
                    .map_err(|error| match error {
                        crate::eliminator_tags::EliminatorTagError::Limit => {
                            failure(SourceInferenceError::ResourceLimit)
                        }
                        error => failure(SourceInferenceError::EliminatorTags(error)),
                    })?
                else {
                    return Ok(None);
                };
                declared
            }
        };
        let Some(info) = elim_info(&declared) else {
            return Ok(None);
        };
        Ok(Some((declared, info)))
    }

    pub(super) fn eliminator_implicit_motive(
        &mut self,
        declared: Expr,
        info: ElimInfo,
        mut arguments: EliminatorArguments<'_>,
    ) -> Result<Option<ElimInfo>, NatDefinitionElabError> {
        let mut binder = declared;
        for position in 0..=info.motive_pos {
            self.tick()?;
            let ExprNode::ForallE {
                binder_name,
                body,
                binder_info,
                ..
            } = binder.node()
            else {
                return Ok(None);
            };
            let argument =
                self.next_eliminator_argument(&mut arguments, binder_name, *binder_info)?;
            if position == info.motive_pos {
                // A named motive is supplied even when written `_`. A
                // positional `_` leaves the motive for expected-type inference.
                if let NextArgument::Supplied { value, named } = argument
                    && (named
                        || !matches!(value, ApplicationValue::Syntax(syntax)
                            if is_hole_syntax(syntax)))
                {
                    return Ok(None);
                }
                break;
            }
            binder = body.clone();
        }
        Ok(Some(info))
    }

    /// `ElabElim.getNextArg?`: named arguments consume their first matching
    /// binder; otherwise only an explicit binder consumes a positional value.
    fn next_eliminator_argument<'a>(
        &mut self,
        arguments: &mut EliminatorArguments<'a>,
        name: &Name,
        style: BinderInfo,
    ) -> Result<NextArgument<'a>, NatDefinitionElabError> {
        for index in 0..arguments.named.len() {
            self.tick()?;
            if arguments.named[index].0 == *name {
                return Ok(NextArgument::Supplied {
                    value: arguments.named.remove(index).1,
                    named: true,
                });
            }
        }
        Ok(if style == BinderInfo::Default {
            match arguments.positional.pop_front() {
                Some(value) => NextArgument::Supplied {
                    value,
                    named: false,
                },
                None => NextArgument::Missing,
            }
        } else {
            NextArgument::Implicit
        })
    }

    /// `elabAppArgs` for an eliminator: postpone while the expected type is
    /// unknown, otherwise run `ElabElim.main`.
    pub(super) fn eliminator_application(
        &mut self,
        function: Typed,
        arguments: &[Syntax],
        info: ElimInfo,
        expected: Option<Expr>,
    ) -> Result<Typed, NatDefinitionElabError> {
        self.eliminator_application_with_arguments(
            function,
            EliminatorArguments::from_syntax(arguments),
            info,
            expected,
        )
    }

    pub(super) fn eliminator_application_with_arguments(
        &mut self,
        function: Typed,
        arguments: EliminatorArguments<'_>,
        info: ElimInfo,
        expected: Option<Expr>,
    ) -> Result<Typed, NatDefinitionElabError> {
        let expected = match expected {
            Some(expected) => Some(self.instantiate(&expected)?),
            None => None,
        };
        match expected {
            Some(expected) if !expected_unavailable(&expected) => {
                self.elaborate_eliminator(function, arguments, &info, expected)
            }
            expected => {
                // `tryPostponeIfNoneOrMVar`: a placeholder stands for the
                // application until the surroundings determine its type.
                let expected = match expected {
                    Some(expected) => expected,
                    None => {
                        let sort = self.type_expected()?;
                        self.hole(sort)?
                    }
                };
                let hole = self.hole(expected.clone())?;
                let postponed = PostponedEliminator {
                    hole: hole.clone(),
                    expected: expected.clone(),
                    function,
                    arguments: arguments.capture(),
                    info,
                    lctx: self.txn.lctx.clone(),
                    options: self.txn.options.clone(),
                };
                self.postponed_eliminators.push(postponed);
                Ok(Typed {
                    value: hole,
                    type_: expected,
                })
            }
        }
    }

    /// Resume postponed eliminators whose expected type is now known, in their
    /// own local context. On the final pass, one whose type never became
    /// available is the pin's "expected type is not available" refusal.
    pub(super) fn resume_postponed_eliminators(
        &mut self,
        final_pass: bool,
    ) -> Result<(), NatDefinitionElabError> {
        loop {
            self.tick()?;
            let subst_progressed = self.resume_postponed_substs()?;
            if subst_progressed {
                self.flush(false)?;
            }
            let tactic_progressed = self.resume_postponed_tactics_from(0, false)?;
            if tactic_progressed {
                self.resolve_instances(false)?;
                self.flush(false)?;
            }
            let pending = std::mem::take(&mut self.postponed_eliminators);
            if pending.is_empty() {
                if final_pass && self.finish_postponed_substs()? {
                    continue;
                }
                if final_pass && self.resume_postponed_tactics_from(0, true)? {
                    self.resolve_instances(false)?;
                    self.flush(false)?;
                    continue;
                }
                return Ok(());
            }
            let mut waiting = Vec::new();
            let mut progressed = subst_progressed || tactic_progressed;
            for record in pending {
                let expected = self.instantiate(&record.expected)?;
                if expected_unavailable(&expected) {
                    waiting.push(record);
                    continue;
                }
                let saved = std::mem::replace(&mut self.txn.lctx, record.lctx.clone());
                let options = std::mem::replace(&mut self.txn.options, record.options);
                let result = self.elaborate_eliminator(
                    record.function.clone(),
                    record.arguments.borrowed(),
                    &record.info,
                    expected,
                );
                self.txn.lctx = saved;
                self.txn.options = options;
                let term = result?;
                self.constrain(&record.hole, &term.value)?;
                progressed = true;
            }
            // Resuming may postpone nested eliminators; keep both.
            self.postponed_eliminators.extend(waiting);
            if !progressed {
                if final_pass && !self.postponed_eliminators.is_empty() {
                    return Err(eliminator("expected type is not available"));
                }
                return Ok(());
            }
            self.resolve_instances(final_pass)?;
        }
    }

    /// `ElabElim.main` and `finalize`.
    fn elaborate_eliminator(
        &mut self,
        function: Typed,
        mut arguments: EliminatorArguments<'_>,
        info: &ElimInfo,
        expected: Expr,
    ) -> Result<Typed, NatDefinitionElabError> {
        let mut f = function.value;
        let mut f_type = self.instantiate(&function.type_)?;
        let mut motive = None;
        let mut postponed: Vec<(Expr, &Syntax, Expr)> = Vec::new();
        let mut index = 0usize;
        loop {
            self.tick()?;
            if !matches!(f_type.node(), ExprNode::ForallE { .. }) {
                f_type = self.whnf(&f_type)?;
            }
            let ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
                ..
            } = f_type.node()
            else {
                break;
            };
            let (binder_name, binder_type, body, binder_info) = (
                binder_name.clone(),
                binder_type.clone(),
                body.clone(),
                *binder_info,
            );
            let next = self.next_eliminator_argument(&mut arguments, &binder_name, binder_info)?;
            let argument = if index == info.motive_pos {
                // A supplied motive here is the positional syntax `_`.
                // A missing explicit motive is implicit too (`h.rec` for False).
                let value = match next {
                    NextArgument::Supplied { value, .. } => {
                        self.eliminator_argument(value, Some(binder_type))?.value
                    }
                    NextArgument::Implicit | NextArgument::Missing => {
                        self.eliminator_implicit_argument(binder_type, binder_info)?
                    }
                };
                motive = Some(value.clone());
                value
            } else {
                match next {
                    NextArgument::Supplied {
                        value: ApplicationValue::Syntax(syntax),
                        ..
                    } if !info.majors.contains(&index) => {
                        // Syntax minors wait for the motive. An expression
                        // receiver is already elaborated and checked below.
                        let hole = self.hole(binder_type.clone())?;
                        postponed.push((hole.clone(), syntax, binder_type));
                        hole
                    }
                    NextArgument::Supplied { value, .. } => {
                        self.eliminator_argument(value, Some(binder_type))?.value
                    }
                    NextArgument::Implicit => {
                        self.eliminator_implicit_argument(binder_type, binder_info)?
                    }
                    NextArgument::Missing => break,
                }
            };
            f = Expr::app(f, argument.clone());
            f_type = self.substitute(&body, &argument)?;
            index += 1;
        }
        if !arguments.named.is_empty() {
            return Err(eliminator("unused named arguments"));
        }
        let Some(motive) = motive else {
            return Err(eliminator("insufficient number of arguments"));
        };
        let saved = self.txn.lctx.clone();
        let result =
            self.finalize_eliminator(f, f_type, arguments.positional, motive, postponed, expected);
        self.txn.lctx = saved;
        result
    }

    fn eliminator_implicit_argument(
        &mut self,
        type_: Expr,
        style: BinderInfo,
    ) -> Result<Expr, NatDefinitionElabError> {
        if style == BinderInfo::InstImplicit {
            self.instance_hole(type_)
        } else {
            self.hole(type_)
        }
    }

    fn eliminator_argument(
        &mut self,
        argument: ApplicationValue<'_>,
        expected: Option<Expr>,
    ) -> Result<Typed, NatDefinitionElabError> {
        match argument {
            ApplicationValue::Syntax(syntax) => self.term(syntax, expected),
            ApplicationValue::Elaborated(value) => match expected {
                Some(expected) => {
                    let value = self.finish_term(value, Some(&expected))?;
                    self.constrain_type(&value.type_, &expected)?;
                    Ok(value)
                }
                None => Ok(value),
            },
        }
    }

    fn finalize_eliminator(
        &mut self,
        mut f: Expr,
        mut f_type: Expr,
        args: VecDeque<ApplicationValue<'_>>,
        motive: Expr,
        postponed: Vec<(Expr, &Syntax, Expr)>,
        result_type: Expr,
    ) -> Result<Typed, NatDefinitionElabError> {
        // Known dictionaries in the majors first, so the motive abstracts
        // their final form.
        self.resolve_instances(false)?;
        let mut expected = self.instantiate(&result_type)?;
        let mut locals = Vec::new();
        f_type = self.instantiate(&f_type)?;
        while let ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = f_type.node()
        {
            // Under-application: specialize the expected type at a fresh local.
            self.tick()?;
            if !args.is_empty() {
                return Err(eliminator("insufficient number of arguments"));
            }
            let expected_head = self.whnf(&expected)?;
            let ExprNode::ForallE {
                binder_type: expected_domain,
                body: expected_body,
                ..
            } = expected_head.node()
            else {
                return Err(eliminator("insufficient number of arguments"));
            };
            // Under `fullApproxDefEq` at the pin (vendored `Lean/Elab/App.lean:1215`), so with
            // quasi-patterns.
            let saved = std::mem::replace(&mut self.txn.quasi_pattern_approx, true);
            let domain = self.constrain_type(binder_type, expected_domain);
            self.txn.quasi_pattern_approx = saved;
            domain?;
            let id = FVarId(self.fresh_name()?);
            self.txn.lctx.add_param(
                id.clone(),
                binder_name.clone(),
                binder_type.clone(),
                *binder_info,
            );
            let local = Expr::fvar(id.clone());
            expected = self.substitute(expected_body, &local)?;
            f = Expr::app(f, local.clone());
            let next = self.substitute(body, &local)?;
            locals.push((id, binder_name.clone(), binder_type.clone(), *binder_info));
            f_type = next;
        }
        // Over-application: `revertArgs` generalizes each extra argument.
        let mut extra = Vec::new();
        for argument in args {
            extra.push(self.eliminator_argument(argument, None)?);
        }
        let mut generalized = expected.clone();
        for value in extra.iter().rev() {
            let value_expr = self.instantiate(&value.value)?;
            let value_type = self.instantiate(&value.type_)?;
            let body = self.kabstract(&generalized, &value_expr)?;
            // Both revertArgs and mkMotive use the pin's mkFreshBinderName,
            // a hygienic `x` that can appear in a printed motive.
            let name = self.fresh_inaccessible(&Name::from_components(["x"]))?;
            generalized = Expr::forall_e(name, value_type, body, BinderInfo::Default);
        }
        // The target type must be the motive applied to the discriminants.
        let target = self.instantiate(&f_type)?;
        let mut head = target.clone();
        let mut discrs = Vec::new();
        while let ExprNode::App { f: g, a } = head.node() {
            discrs.push(a.clone());
            head = g.clone();
        }
        discrs.reverse();
        if self.instantiate(&head)? != self.instantiate(&motive)? {
            return Err(eliminator(
                "eliminator target type isn't an application of the motive",
            ));
        }
        // `mkMotive`.
        let mut motive_value = generalized;
        for discr in discrs.iter().rev() {
            let discr = self.instantiate(discr)?;
            let body = self.kabstract(&motive_value, &discr)?;
            let discr_type = self
                .known_type(&discr)?
                .ok_or_else(|| eliminator("motive is not type correct"))?;
            let discr_type = self.instantiate(&discr_type)?;
            let name = self.fresh_inaccessible(&Name::from_components(["x"]))?;
            motive_value = Expr::lam(name, discr_type, body, BinderInfo::Default);
        }
        // Motive solving may stop for fuel, cancellation or an internal
        // checker outcome; retain that typed result instead of rejecting it.
        self.constrain(&motive, &motive_value)?;
        // The postponed arguments now see the motive.
        for (hole, syntax, binder_type) in postponed {
            let binder_type = self.instantiate(&binder_type)?;
            let value = self.term(syntax, Some(binder_type))?;
            self.constrain(&hole, &value.value)?;
        }
        for value in extra {
            f = Expr::app(f, value.value);
        }
        let mut value = self.instantiate(&f)?;
        let mut type_ = self.instantiate(&expected)?;
        for (id, name, domain, style) in locals.into_iter().rev() {
            let domain = self.instantiate(&domain)?;
            value = Expr::lam(
                name.clone(),
                domain.clone(),
                value
                    .abstract_fvar(&id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                style,
            );
            type_ = Expr::forall_e(
                name,
                domain,
                type_
                    .abstract_fvar(&id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                style,
            );
        }
        Ok(Typed { value, type_ })
    }

    /// `kabstract`: every subterm structurally equal to `pattern` (after
    /// instantiation) becomes the variable of a new enclosing binder.
    pub(super) fn kabstract(
        &mut self,
        expr: &Expr,
        pattern: &Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        let pattern = self.instantiate(pattern)?;
        if let ExprNode::FVar { id } = pattern.node() {
            let expr = self.instantiate(expr)?;
            if expr.has_loose_bvars() {
                return Err(failure(SourceInferenceError::Scope));
            }
            return expr
                .abstract_fvar(id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope));
        }
        self.kabstract_matching(expr, &pattern, |_, candidate, pattern| {
            Ok(candidate == pattern)
        })
    }

    /// Pin's `Meta.kabstract` (`Lean/Meta/KAbstract.lean:30-67`): abstract every
    /// closed subterm sharing `pattern`'s syntactic `(toHeadIndex, headNumArgs)`
    /// key that is definitionally equal to `pattern` (handling e.g. transparent
    /// `@&` `MData` annotations on numerals in `Nat.decLt 0 y` vs `dite (LT.lt 0 y)`).
    pub(super) fn kabstract_defeq(
        &mut self,
        expr: &Expr,
        pattern: &Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        let pattern = self.instantiate(pattern)?;
        if matches!(pattern.node(), ExprNode::FVar { .. }) {
            return self.kabstract(expr, &pattern);
        }
        let Some(key) = self.rewrite_head_key(&pattern)? else {
            return self.kabstract(expr, &pattern);
        };
        self.kabstract_matching(expr, &pattern, |context, candidate, pattern| {
            if candidate == pattern {
                return Ok(true);
            }
            if context.rewrite_head_key(candidate)?.as_ref() != Some(&key) {
                return Ok(false);
            }
            context.coercion_eq(candidate, pattern)
        })
    }

    /// Outside-in abstraction with the caller's occurrence policy. In
    /// particular, substitution may infer equality arguments while structural
    /// eliminator abstraction keeps its existing exact-match behavior.
    /// Memoizes `(allocation_identity, offset)` and preserves unchanged `Arc`
    /// subexpressions so DAG-shared proof terms (e.g. `by omega` inside a
    /// dependent `match` hypothesis) stay linear instead of unrolling into a tree.
    pub(super) fn kabstract_matching(
        &mut self,
        expr: &Expr,
        pattern: &Expr,
        mut matches: impl FnMut(&mut Self, &Expr, &Expr) -> Result<bool, NatDefinitionElabError>,
    ) -> Result<Expr, NatDefinitionElabError> {
        let expr = self.instantiate(expr)?;
        if expr.has_loose_bvars() {
            return Err(failure(SourceInferenceError::Scope));
        }
        enum Work {
            Visit(Expr, u32),
            App(Expr, u32),
            Binder(Expr, u32, bool, Name, BinderInfo),
            Let(Expr, u32, Name, bool),
            MData(Expr, u32, KVMap),
            Proj(Expr, u32, Name, u64),
        }
        let mut memo: std::collections::HashMap<(usize, u32), Expr> =
            std::collections::HashMap::new();
        let mut work = vec![Work::Visit(expr, 0)];
        let mut values: Vec<Expr> = Vec::new();
        while let Some(item) = work.pop() {
            self.tick()?;
            match item {
                Work::Visit(e, offset) => {
                    let key = (e.allocation_identity(), offset);
                    if let Some(cached) = memo.get(&key) {
                        values.push(cached.clone());
                        continue;
                    }
                    // A subterm under binders that mentions them cannot be the
                    // closed pattern.
                    if !e.has_loose_bvars() && matches(self, &e, pattern)? {
                        let replaced =
                            Expr::bvar(offset).map_err(|_| failure(SourceInferenceError::Scope))?;
                        memo.insert(key, replaced.clone());
                        values.push(replaced);
                        continue;
                    }
                    match e.node() {
                        ExprNode::App { f, a } => {
                            let f = f.clone();
                            let a = a.clone();
                            work.push(Work::App(e, offset));
                            work.push(Work::Visit(a, offset));
                            work.push(Work::Visit(f, offset));
                        }
                        ExprNode::Lam {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        } => {
                            let name = binder_name.clone();
                            let ty = binder_type.clone();
                            let body = body.clone();
                            let info = *binder_info;
                            work.push(Work::Binder(e, offset, true, name, info));
                            work.push(Work::Visit(body, offset + 1));
                            work.push(Work::Visit(ty, offset));
                        }
                        ExprNode::ForallE {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        } => {
                            let name = binder_name.clone();
                            let ty = binder_type.clone();
                            let body = body.clone();
                            let info = *binder_info;
                            work.push(Work::Binder(e, offset, false, name, info));
                            work.push(Work::Visit(body, offset + 1));
                            work.push(Work::Visit(ty, offset));
                        }
                        ExprNode::LetE {
                            decl_name,
                            type_,
                            value,
                            body,
                            non_dep,
                        } => {
                            let name = decl_name.clone();
                            let ty = type_.clone();
                            let val = value.clone();
                            let body = body.clone();
                            let nd = *non_dep;
                            work.push(Work::Let(e, offset, name, nd));
                            work.push(Work::Visit(body, offset + 1));
                            work.push(Work::Visit(val, offset));
                            work.push(Work::Visit(ty, offset));
                        }
                        ExprNode::MData { data, expr } => {
                            let data = data.clone();
                            let inner = expr.clone();
                            work.push(Work::MData(e, offset, data));
                            work.push(Work::Visit(inner, offset));
                        }
                        ExprNode::Proj {
                            struct_name,
                            idx,
                            expr,
                        } => {
                            let name = struct_name.clone();
                            let idx = *idx;
                            let inner = expr.clone();
                            work.push(Work::Proj(e, offset, name, idx));
                            work.push(Work::Visit(inner, offset));
                        }
                        _ => {
                            memo.insert(key, e.clone());
                            values.push(e);
                        }
                    }
                }
                Work::App(orig, offset) => {
                    let a = values
                        .pop()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    let f = values
                        .pop()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    let rebuilt = match orig.node() {
                        ExprNode::App { f: of, a: oa }
                            if f.allocation_identity() == of.allocation_identity()
                                && a.allocation_identity() == oa.allocation_identity() =>
                        {
                            orig.clone()
                        }
                        _ => Expr::app(f, a),
                    };
                    memo.insert((orig.allocation_identity(), offset), rebuilt.clone());
                    values.push(rebuilt);
                }
                Work::Binder(orig, offset, lambda, name, style) => {
                    let body = values
                        .pop()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    let domain = values
                        .pop()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    let rebuilt = match orig.node() {
                        ExprNode::Lam {
                            binder_type: ot,
                            body: ob,
                            ..
                        }
                        | ExprNode::ForallE {
                            binder_type: ot,
                            body: ob,
                            ..
                        } if domain.allocation_identity() == ot.allocation_identity()
                            && body.allocation_identity() == ob.allocation_identity() =>
                        {
                            orig.clone()
                        }
                        _ if lambda => Expr::lam(name, domain, body, style),
                        _ => Expr::forall_e(name, domain, body, style),
                    };
                    memo.insert((orig.allocation_identity(), offset), rebuilt.clone());
                    values.push(rebuilt);
                }
                Work::Let(orig, offset, name, non_dep) => {
                    let body = values
                        .pop()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    let value = values
                        .pop()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    let type_ = values
                        .pop()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    let rebuilt = match orig.node() {
                        ExprNode::LetE {
                            type_: ot,
                            value: ov,
                            body: ob,
                            ..
                        } if type_.allocation_identity() == ot.allocation_identity()
                            && value.allocation_identity() == ov.allocation_identity()
                            && body.allocation_identity() == ob.allocation_identity() =>
                        {
                            orig.clone()
                        }
                        _ => Expr::let_e(name, type_, value, body, non_dep),
                    };
                    memo.insert((orig.allocation_identity(), offset), rebuilt.clone());
                    values.push(rebuilt);
                }
                Work::MData(orig, offset, data) => {
                    let inner = values
                        .pop()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    let rebuilt = match orig.node() {
                        ExprNode::MData { expr: oi, .. }
                            if inner.allocation_identity() == oi.allocation_identity() =>
                        {
                            orig.clone()
                        }
                        _ => Expr::mdata(data, inner),
                    };
                    memo.insert((orig.allocation_identity(), offset), rebuilt.clone());
                    values.push(rebuilt);
                }
                Work::Proj(orig, offset, name, idx) => {
                    let inner = values
                        .pop()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    let rebuilt = match orig.node() {
                        ExprNode::Proj { expr: oi, .. }
                            if inner.allocation_identity() == oi.allocation_identity() =>
                        {
                            orig.clone()
                        }
                        _ => Expr::proj(name, idx, inner),
                    };
                    memo.insert((orig.allocation_identity(), offset), rebuilt.clone());
                    values.push(rebuilt);
                }
            }
        }
        match values.as_slice() {
            [single] => Ok(single.clone()),
            _ => Err(failure(SourceInferenceError::Scope)),
        }
    }
}

/// The pin's `expectedType.getAppFn.isMVar`.
fn expected_unavailable(expected: &Expr) -> bool {
    let mut head = expected;
    while let ExprNode::App { f, .. } = head.node() {
        head = f;
    }
    matches!(head.node(), ExprNode::MVar { .. })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn n(s: &str) -> Name {
        Name::from_components(s.split('.'))
    }

    #[test]
    fn a_recursor_type_yields_the_pin_motive_and_major_positions() {
        // Chain.rec : {motive : Chain → Sort u} → motive nil →
        //   ((head : Nat) → (tail : Chain) → motive tail → motive (cons head tail)) →
        //   (t : Chain) → motive t
        let chain = Expr::const_(n("Chain"), vec![]);
        let nat = Expr::const_(n("Nat"), vec![]);
        let b = |i| Expr::bvar(i).unwrap();
        let motive_type = Expr::forall_e(
            n("t"),
            chain.clone(),
            Expr::sort(Level::zero()),
            BinderInfo::Default,
        );
        let nil_case = Expr::app(b(0), Expr::const_(n("Chain.nil"), vec![]));
        let cons_case = Expr::forall_e(
            n("head"),
            nat,
            Expr::forall_e(
                n("tail"),
                chain.clone(),
                Expr::forall_e(
                    n("ih"),
                    Expr::app(b(3), b(0)),
                    Expr::app(
                        b(4),
                        Expr::app(Expr::app(Expr::const_(n("Chain.cons"), vec![]), b(2)), b(1)),
                    ),
                    BinderInfo::Default,
                ),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        );
        let type_ = Expr::forall_e(
            n("motive"),
            motive_type,
            Expr::forall_e(
                n("nil"),
                nil_case,
                Expr::forall_e(
                    n("cons"),
                    cons_case,
                    Expr::forall_e(n("t"), chain, Expr::app(b(3), b(0)), BinderInfo::Default),
                    BinderInfo::Default,
                ),
                BinderInfo::Default,
            ),
            BinderInfo::Implicit,
        );
        assert_eq!(
            elim_info(&type_),
            Some(ElimInfo {
                motive_pos: 0,
                majors: vec![3]
            })
        );
    }

    #[test]
    fn a_constant_motive_supports_empty_elimination() {
        // False.rec : (motive : Sort u) -> False -> motive. Its motive has
        // arity zero, so expected-type inference abstracts no discriminants.
        let type_ = Expr::forall_e(
            n("motive"),
            Expr::sort(Level::one()),
            Expr::forall_e(
                n("t"),
                Expr::const_(n("False"), vec![]),
                Expr::bvar(1).unwrap(),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        );
        assert_eq!(
            elim_info(&type_),
            Some(ElimInfo {
                motive_pos: 0,
                majors: vec![],
            }),
        );
    }
}
