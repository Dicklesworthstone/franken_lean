//! Explicit measures use the selected checked `WellFoundedRelation` through
//! `invImage` and `WellFounded.fix`. The ordinary Nat relation uses the pin's
//! `WellFounded.Nat.fix` specialization. Recursive calls become a typed
//! continuation and a proof obligation; the source tactics solve every one.
//!
//! Varying parameters use `Meta.ArgsPacker`'s dependent PSigma encoding.
//! Fixed arguments are captured at their actual telescope positions. Missing
//! measures try Nat parameters in the pin's telescope order, with active
//! SizeOf and well-founded instances checked. Missing proofs use native
//! simplification, assumptions and omega. A mutual group whose members all
//! have Nat measures shares one fixpoint (`mutual`); other mutual groups and
//! arbitrary SizeOf/lexicographic measure inference remain separate work.
mod fast;
pub(super) mod mutual;
mod packing;
mod relation;
mod scopes;

use super::*;
use fln_env::constants::ConstantInfo;

#[derive(Clone)]
pub(in crate::source) struct Hint<'a> {
    aliases: Vec<Option<Name>>,
    measure: Option<&'a Syntax>,
    decreasing: Option<&'a Syntax>,
    /// Retain the original local identity, including inaccessible lambda names.
    inferred: Option<usize>,
    guess: Guess,
}

/// The pin's GuessLex (Lean/Elab/PreDefinition/WF/GuessLex.lean) beyond a single measure.
#[derive(Clone, Default)]
enum Guess {
    #[default]
    None,
    /// Inference may search the call matrix. These parameters are measured directly, being
    /// `Nat`s; every other varying one is measured by its `sizeOf`.
    Solve(Vec<usize>),
    /// A solution: the lexicographic tuple of these measures, in order.
    /// Derived measures still reference only the original parameter context.
    Tuple(MeasureSolution),
}

#[derive(Clone)]
struct MeasureSolution {
    measures: Vec<Typed>,
    /// Fixed-parameter analysis already inspected every typed recursive call.
    /// Replay checks it again but need not first elaborate the larger packing.
    varying: Vec<usize>,
}

/// One entry of GuessLex's call matrix: the measure is equal, strictly smaller, or
/// smaller or equal at a recursive call.
#[derive(Clone, Copy, PartialEq, Eq)]
enum CallRelation {
    Eq,
    Lt,
    Le,
}

/// `GuessLexRel.toNatRel` preserves the standard notation dictionaries. Keeping
/// that spelling avoids a needless `Nat.lt_eq`/`Nat.le_eq` transport in simp.
fn inferred_nat_relation(strict: bool) -> Expr {
    let (class, field, instance) = if strict {
        ("LT", "lt", "instLTNat")
    } else {
        ("LE", "le", "instLENat")
    };
    Expr::app(
        Expr::app(
            Expr::const_(Name::from_components([class, field]), vec![Level::zero()]),
            Expr::const_(Name::from_components(["Nat"]), Vec::new()),
        ),
        Expr::const_(Name::from_components([instance]), Vec::new()),
    )
}

impl Hint<'_> {
    pub(in crate::source) fn automatic() -> Self {
        Self {
            aliases: Vec::new(),
            measure: None,
            decreasing: None,
            inferred: None,
            guess: Guess::None,
        }
    }

    pub(super) fn has_explicit_measure(&self) -> bool {
        self.measure.is_some()
    }
}

#[derive(Clone)]
pub(in crate::source) struct State {
    pub name: Name,
    pub reference: Typed,
    marker: FVarId,
    parameters: Vec<LocalDecl>,
    varying: Vec<usize>,
    fixed: Vec<(usize, LocalDecl)>,
    /// These parameters occur in the selected measure's type or dictionary.
    /// Unlike other fixed parameters, allowing one to vary would change the
    /// relation while descending through a single checked fixpoint.
    measure_captures: HashSet<usize>,
    natural_measure: bool,
    continuation: LocalDecl,
    proof_inaccessible: Vec<FVarId>,
    /// The `let` variables around a local function. Closing the function turns them into
    /// parameters, so a decreasing proof receives them and may not assume their values.
    enclosing_lets: HashSet<FVarId>,
    proof_hidden: HashSet<Name>,
    /// `ite_eq_dite` supplies these facts to termination proofs, after the
    /// source body has elaborated at the pin. Our eager call lowering retains
    /// them in the kernel context but hides them from source proof/instance
    /// search until `proving` becomes true.
    conditional_hypotheses: HashSet<Name>,
    branch_scopes: Vec<Name>,
    calls: HashMap<Expr, CachedCall>,
    goals: Vec<Obligation>,
    pub proving: bool,
    /// The recursive group's members, when this is one member of a mutual
    /// well-founded group. `name`, `reference` and `marker` are then this
    /// member's own entry, and calls to every entry share the one fixpoint.
    mutual: Option<mutual::Targets>,
}

impl State {
    pub(in crate::source) fn is_transport(&self, id: &MVarId) -> bool {
        self.goals
            .iter()
            .any(|obligation| &obligation.transport == id)
    }

    pub(in crate::source) fn remove_transports(&self, holes: &mut HashSet<MVarId>) {
        for obligation in &self.goals {
            holes.remove(&obligation.transport);
        }
    }
}

/// The source branch closes before `decreasing_by` runs. Its term therefore
/// contains a closed metavariable applied to explicit captures, while the
/// tactic goal retains the original branch context and user names.
#[derive(Clone)]
struct Obligation {
    goal: tactics::ProofGoal,
    /// Cleanup reads the unnormalized inverse-image relation: distinct
    /// arguments can have definitionally equal measures but different locals.
    raw_target: Expr,
    transport: MVarId,
    captures: Vec<LocalDecl>,
    arguments: Vec<Expr>,
    mutual_callee: Option<usize>,
}

/// Repacking changes the varying parameters, but never the original header
/// boundary or whether this body can fall back to nonrecursive elaboration.
#[derive(Clone, Copy)]
struct BodyOptions<'a> {
    header_parameters: usize,
    allow_nonrecursive: bool,
    /// The source name of a `let rec`: a local of its own body, bound outside its
    /// parameters. A declaration is found under its full name instead.
    local: Option<&'a Name>,
}

enum Attempt {
    Complete(Typed),
    /// Explicit `termination_by` body turned out to contain zero recursive calls
    /// (e.g. a shadowed identifier), so the caller should fall back to ordinary
    /// non-recursive elaboration.
    NotRecursive,
    Repack(Vec<usize>),
    /// Typed calls showed that this inferred parameter is fixed, and that these vary. Continue
    /// with the next candidate without catching failures from the body.
    FixedCandidate(Vec<usize>),
    /// Inference has already selected this measure. A final aggregate proof
    /// failure cannot authorize guessing a later measure.
    SelectedFailure(NatDefinitionElabError),
    /// The inferred measure decreases some calls and increases none, and GuessLex's
    /// `solve` completed it to the lexicographic order of these measures.
    Lexicographic(MeasureSolution),
}

struct RepackedWellFounded {
    varying_parameters: Vec<LocalDecl>,
    fix: Typed,
    current: Typed,
    continuation: LocalDecl,
    value: Expr,
    obligations: Vec<Obligation>,
}

struct RepackCallTarget {
    new_transport: MVarId,
    non_let_capture_count: usize,
}

/// PackMutual keeps the original call only for a unary varying suffix.
fn keeps_fixed_call_arguments(varying: &[usize], arity: usize) -> bool {
    matches!(varying, [last] if *last + 1 == arity)
}

fn peel_packed_elements(old_packed: &Expr, count: usize) -> Option<Vec<Expr>> {
    if count == 0 {
        return None;
    }
    let mut elems = Vec::with_capacity(count);
    let mut cursor = old_packed.clone();
    for _ in 0..count - 1 {
        let (head, args) = operators::spine(&cursor);
        if !matches!(head.node(), ExprNode::Const { name, .. }
            if name == &Name::from_components(["PSigma", "mk"]))
        {
            return None;
        }
        let [_, _, elem, rest]: [Expr; 4] = args.try_into().ok()?;
        elems.push(elem);
        cursor = rest;
    }
    elems.push(cursor);
    Some(elems)
}

fn repack_packed_elements_with_bvars(domain: &Expr, selected: &[Expr]) -> Option<Expr> {
    let (last, prefix) = selected.split_last()?;
    if prefix.is_empty() {
        return Some(last.clone());
    }
    let mut tail_type = domain.clone();
    let mut layers = Vec::with_capacity(prefix.len());
    for elem in prefix {
        let (head, args) = operators::spine(&tail_type);
        let ExprNode::Const { name, levels } = head.node() else {
            return None;
        };
        if name != &Name::from_components(["PSigma"]) || args.len() != 2 || levels.len() != 2 {
            return None;
        }
        let type_ = args[0].clone();
        let family = args[1].clone();
        let ExprNode::Lam { body, .. } = family.node() else {
            return None;
        };
        tail_type = body.subst_loose(0, std::slice::from_ref(elem)).ok()?;
        layers.push((levels.clone(), type_, family, elem.clone()));
    }
    let mut packed = last.clone();
    for (levels, type_, family, elem) in layers.into_iter().rev() {
        let mk = Expr::const_(Name::from_components(["PSigma", "mk"]), levels);
        packed = Expr::app(
            Expr::app(Expr::app(Expr::app(mk, type_), family), elem),
            packed,
        );
    }
    Some(packed)
}

#[allow(clippy::too_many_arguments)]
fn rewrite_well_founded_repack_calls(
    context: &mut Context,
    root: &Expr,
    old_cont: &FVarId,
    new_cont: &FVarId,
    new_domain: &Expr,
    old_varying_len: usize,
    selected_positions: &[usize],
    repack_map: &HashMap<MVarId, RepackCallTarget>,
) -> Result<Option<Expr>, NatDefinitionElabError> {
    #[allow(clippy::too_many_arguments)]
    fn go(
        context: &mut Context,
        expr: &Expr,
        old_cont: &FVarId,
        new_cont: &FVarId,
        new_domain: &Expr,
        old_varying_len: usize,
        selected_positions: &[usize],
        repack_map: &HashMap<MVarId, RepackCallTarget>,
        cache: &mut HashMap<usize, Expr>,
        depth: usize,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        context.tick()?;
        if !expr.has_fvar() {
            return Ok(Some(expr.clone()));
        }
        if depth >= 256 {
            return Ok(None);
        }
        let key = expr.allocation_identity();
        if let Some(cached) = cache.get(&key) {
            return Ok(Some(cached.clone()));
        }
        if let ExprNode::App {
            f,
            a: old_transported,
        } = expr.node()
            && let ExprNode::App {
                f: head,
                a: old_packed,
            } = f.node()
            && matches!(head.node(), ExprNode::FVar { id } if id == old_cont)
        {
            let (transport_head, old_transport_args) = operators::spine(old_transported);
            if let ExprNode::MVar { id: old_transport } = transport_head.node()
                && let Some(target) = repack_map.get(old_transport)
                && old_transport_args.len() == target.non_let_capture_count
                && let Some(peeled) = peel_packed_elements(old_packed, old_varying_len)
            {
                let mut selected = Vec::with_capacity(selected_positions.len());
                for &pos in selected_positions {
                    let Some(elem) = peeled.get(pos) else {
                        return Ok(None);
                    };
                    let Some(rewritten_elem) = go(
                        context,
                        elem,
                        old_cont,
                        new_cont,
                        new_domain,
                        old_varying_len,
                        selected_positions,
                        repack_map,
                        cache,
                        depth + 1,
                    )?
                    else {
                        return Ok(None);
                    };
                    selected.push(rewritten_elem);
                }
                let Some(new_packed) = repack_packed_elements_with_bvars(new_domain, &selected)
                else {
                    return Ok(None);
                };
                let mut new_transported = Expr::mvar(target.new_transport.clone());
                for arg in &old_transport_args {
                    let rewritten_arg = if matches!(arg.node(), ExprNode::FVar { id } if id == old_cont)
                    {
                        Expr::fvar(new_cont.clone())
                    } else {
                        let Some(rewritten) = go(
                            context,
                            arg,
                            old_cont,
                            new_cont,
                            new_domain,
                            old_varying_len,
                            selected_positions,
                            repack_map,
                            cache,
                            depth + 1,
                        )?
                        else {
                            return Ok(None);
                        };
                        rewritten
                    };
                    new_transported = Expr::app(new_transported, rewritten_arg);
                }
                let replacement = Expr::app(
                    Expr::app(Expr::fvar(new_cont.clone()), new_packed),
                    new_transported,
                );
                cache.insert(key, replacement.clone());
                return Ok(Some(replacement));
            }
            return Ok(None);
        }
        let rebuilt = match expr.node() {
            ExprNode::FVar { id } if id == old_cont => return Ok(None),
            ExprNode::App { f, a } => {
                let Some(nf) = go(
                    context,
                    f,
                    old_cont,
                    new_cont,
                    new_domain,
                    old_varying_len,
                    selected_positions,
                    repack_map,
                    cache,
                    depth + 1,
                )?
                else {
                    return Ok(None);
                };
                let Some(na) = go(
                    context,
                    a,
                    old_cont,
                    new_cont,
                    new_domain,
                    old_varying_len,
                    selected_positions,
                    repack_map,
                    cache,
                    depth + 1,
                )?
                else {
                    return Ok(None);
                };
                if nf == *f && na == *a {
                    expr.clone()
                } else {
                    Expr::app(nf, na)
                }
            }
            ExprNode::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let Some(nt) = go(
                    context,
                    binder_type,
                    old_cont,
                    new_cont,
                    new_domain,
                    old_varying_len,
                    selected_positions,
                    repack_map,
                    cache,
                    depth + 1,
                )?
                else {
                    return Ok(None);
                };
                let Some(nb) = go(
                    context,
                    body,
                    old_cont,
                    new_cont,
                    new_domain,
                    old_varying_len,
                    selected_positions,
                    repack_map,
                    cache,
                    depth + 1,
                )?
                else {
                    return Ok(None);
                };
                if nt == *binder_type && nb == *body {
                    expr.clone()
                } else {
                    Expr::lam(binder_name.clone(), nt, nb, *binder_info)
                }
            }
            ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let Some(nt) = go(
                    context,
                    binder_type,
                    old_cont,
                    new_cont,
                    new_domain,
                    old_varying_len,
                    selected_positions,
                    repack_map,
                    cache,
                    depth + 1,
                )?
                else {
                    return Ok(None);
                };
                let Some(nb) = go(
                    context,
                    body,
                    old_cont,
                    new_cont,
                    new_domain,
                    old_varying_len,
                    selected_positions,
                    repack_map,
                    cache,
                    depth + 1,
                )?
                else {
                    return Ok(None);
                };
                if nt == *binder_type && nb == *body {
                    expr.clone()
                } else {
                    Expr::forall_e(binder_name.clone(), nt, nb, *binder_info)
                }
            }
            ExprNode::LetE {
                decl_name,
                type_,
                value,
                body,
                non_dep,
            } => {
                let Some(nt) = go(
                    context,
                    type_,
                    old_cont,
                    new_cont,
                    new_domain,
                    old_varying_len,
                    selected_positions,
                    repack_map,
                    cache,
                    depth + 1,
                )?
                else {
                    return Ok(None);
                };
                let Some(nv) = go(
                    context,
                    value,
                    old_cont,
                    new_cont,
                    new_domain,
                    old_varying_len,
                    selected_positions,
                    repack_map,
                    cache,
                    depth + 1,
                )?
                else {
                    return Ok(None);
                };
                let Some(nb) = go(
                    context,
                    body,
                    old_cont,
                    new_cont,
                    new_domain,
                    old_varying_len,
                    selected_positions,
                    repack_map,
                    cache,
                    depth + 1,
                )?
                else {
                    return Ok(None);
                };
                if nt == *type_ && nv == *value && nb == *body {
                    expr.clone()
                } else {
                    Expr::let_e(decl_name.clone(), nt, nv, nb, *non_dep)
                }
            }
            ExprNode::MData { data, expr: inner } => {
                let Some(ni) = go(
                    context,
                    inner,
                    old_cont,
                    new_cont,
                    new_domain,
                    old_varying_len,
                    selected_positions,
                    repack_map,
                    cache,
                    depth + 1,
                )?
                else {
                    return Ok(None);
                };
                if ni == *inner {
                    expr.clone()
                } else {
                    Expr::mdata(data.clone(), ni)
                }
            }
            ExprNode::Proj {
                struct_name,
                idx,
                expr: inner,
            } => {
                let Some(ni) = go(
                    context,
                    inner,
                    old_cont,
                    new_cont,
                    new_domain,
                    old_varying_len,
                    selected_positions,
                    repack_map,
                    cache,
                    depth + 1,
                )?
                else {
                    return Ok(None);
                };
                if ni == *inner {
                    expr.clone()
                } else {
                    Expr::proj(struct_name.clone(), *idx, ni)
                }
            }
            _ => expr.clone(),
        };
        cache.insert(key, rebuilt.clone());
        Ok(Some(rebuilt))
    }
    let mut cache = HashMap::new();
    go(
        context,
        root,
        old_cont,
        new_cont,
        new_domain,
        old_varying_len,
        selected_positions,
        repack_map,
        &mut cache,
        0,
    )
}

enum MeasureProbe {
    Strict,
    Unusable(NatDefinitionElabError),
    Lexicographic,
}

/// A direct measure already inspected in this exact body's call contexts.
enum InitialMeasure<'a> {
    Prefix {
        index: usize,
        row: &'a [CallRelation],
    },
    /// Its known relations, to be used where the search reaches it. A row shorter than the
    /// calls stopped at one the measure may increase.
    Row {
        index: usize,
        row: &'a [CallRelation],
    },
}

#[derive(Clone, Copy)]
enum CachedRelation {
    Known(CallRelation),
    Unknown,
}

/// The pin's lazy call matrix, scoped to one immutable collection of obligations.
/// Unvisited entries differ from completed `no_idea` results. No proof assignments
/// or local contexts escape this solve, and selected measures are proved again.
struct MatrixMeasure {
    /// The compared value, a `Nat`.
    measure: Typed,
    /// The parameter whose `sizeOf` that is; the relation may then be given the parameter.
    sized: Option<usize>,
    body: Option<Expr>,
    calls: std::collections::BTreeMap<usize, CachedRelation>,
}

#[derive(Clone)]
struct CachedCall {
    scope: FVarId,
    branch_scope: Option<Name>,
    value: Expr,
}

/// A compiler body, still parameterized by its typed recursive reference.
/// It is derived only after the logical fixpoint and all decreasing proofs
/// have succeeded. Section captures and universe parameters are closed with
/// the owning declaration, before its separately checked Partial companion
/// can be published.
#[derive(Clone)]
pub(in crate::source) struct Executable {
    pub name: Name,
    pub factory: Typed,
    pub captures: Vec<LocalDecl>,
    /// The `let` variables a local function reads whose values its typing needs. Closing
    /// the function replaces them by those values; every other one becomes a parameter.
    pub unfolded: Vec<LocalDecl>,
}

impl State {
    pub(in crate::source) fn hides(&self, local: &LocalDecl) -> bool {
        local.id == self.marker
            || self
                .mutual
                .as_ref()
                .is_some_and(|mutual| mutual.marks(&local.id))
            || local.user_name == self.continuation.user_name
            || self.proof_hidden.contains(&local.user_name)
            || !self.proving && self.conditional_hypotheses.contains(&local.user_name)
    }

    /// The private recursive reference a source name denotes: this definition's
    /// own, or, in a mutual group, any member's.
    pub(in crate::source) fn target(&self, name: &Name) -> Option<&Typed> {
        match &self.mutual {
            Some(mutual) => mutual.reference(name),
            None => (&self.name == name).then_some(&self.reference),
        }
    }

    pub(in crate::source) fn is_mutual(&self) -> bool {
        self.mutual.is_some()
    }

    /// Every private recursive marker of this fixpoint.
    fn markers(&self) -> Vec<FVarId> {
        match &self.mutual {
            Some(mutual) => mutual.markers(),
            None => vec![self.marker.clone()],
        }
    }
}

/// Read well-founded hints without elaborating them. The pin ignores a hint
/// when a definition has no surviving recursive reference.
pub(in crate::source) fn hint(syntax: &Syntax) -> Result<Option<Hint<'_>>, NatDefinitionElabError> {
    let parts = expect_node(
        syntax,
        &parser_kind(&["Termination", "suffix"]),
        2,
        "termination suffix",
    )?;
    let decreasing = match expect_null_args(&parts[1], "decreasing clause")? {
        [] => None,
        [clause] => {
            let clause = expect_node(
                clause,
                &parser_kind(&["Termination", "decreasingBy"]),
                2,
                "decreasing proof",
            )?;
            expect_atom(&clause[0], "decreasing_by", "decreasing keyword")?;
            Some(&clause[1])
        }
        _ => return Err(failure(SourceInferenceError::Scope)),
    };
    let clause = match expect_null_args(&parts[0], "termination clause")? {
        [] => {
            return Ok(decreasing.map(|decreasing| Hint {
                aliases: Vec::new(),
                measure: None,
                decreasing: Some(decreasing),
                inferred: None,
                guess: Guess::None,
            }));
        }
        [clause] => clause,
        _ => return Err(failure(SourceInferenceError::Scope)),
    };
    let clause = expect_node(
        clause,
        &parser_kind(&["Termination", "terminationBy"]),
        4,
        "termination clause",
    )?;
    expect_atom(&clause[0], "termination_by", "termination keyword")?;
    if !expect_null_args(&clause[1], "structural termination marker")?.is_empty() {
        return Ok(None);
    }
    let mut aliases = Vec::new();
    match expect_null_args(&clause[2], "termination parameter aliases")? {
        [] => {}
        [binders, arrow] => {
            expect_atom(arrow, "=>", "termination parameter arrow")?;
            let binders = expect_null_args(binders, "termination parameters")?;
            if binders.is_empty() {
                return Err(failure(SourceInferenceError::Scope));
            }
            for binder in binders {
                if let Syntax::Ident { val, .. } = binder
                    && !val.is_anonymous()
                {
                    aliases.push(Some(val.clone()));
                } else {
                    let [hole] = expect_node(
                        binder,
                        &parser_kind(&["Term", "hole"]),
                        1,
                        "termination parameter or underscore",
                    )?
                    else {
                        return Err(failure(SourceInferenceError::Scope));
                    };
                    expect_atom(hole, "_", "termination parameter underscore")?;
                    aliases.push(None);
                }
            }
        }
        _ => return Err(failure(SourceInferenceError::Scope)),
    }
    Ok(Some(Hint {
        aliases,
        measure: Some(&clause[3]),
        decreasing,
        inferred: None,
        guess: Guess::None,
    }))
}

/// [`automatic_decreasing_proof`], built once, for a script that names `decreasing_tactic`
/// itself: the expansion the default `decreasing_by` runs, and the `fail` that ends the pin's
/// `decreasing_with` (vendored `src/Init/WFTactics.lean:68-71`). The default run keeps the
/// reason its search stopped for.
pub(in crate::source) fn decreasing_tactic_expansion() -> &'static Syntax {
    static EXPANSION: std::sync::OnceLock<Syntax> = std::sync::OnceLock::new();
    EXPANSION.get_or_init(|| build_decreasing_proof(true, true, true, true))
}

fn direct_decreasing_proof() -> &'static Syntax {
    static DIRECT: std::sync::OnceLock<Syntax> = std::sync::OnceLock::new();
    DIRECT.get_or_init(|| build_decreasing_proof(false, true, true, false))
}

fn direct_prod_decreasing_proof() -> &'static Syntax {
    static DIRECT_PROD: std::sync::OnceLock<Syntax> = std::sync::OnceLock::new();
    DIRECT_PROD.get_or_init(|| build_decreasing_proof(false, true, false, false))
}

fn direct_scalar_decreasing_proof() -> &'static Syntax {
    static DIRECT_SCALAR: std::sync::OnceLock<Syntax> = std::sync::OnceLock::new();
    DIRECT_SCALAR.get_or_init(|| build_decreasing_proof(false, false, false, false))
}

/// The pin's lexicographic constructor prefix and Nat base-case fragment of
/// decreasing_tactic after the checked continuation has exposed its measure.
/// This is native syntax expansion; no Reference metaprogram is executed.
fn automatic_decreasing_proof() -> Syntax {
    build_decreasing_proof(true, true, true, false)
}

fn build_decreasing_proof(
    include_simp: bool,
    include_prod: bool,
    include_psigma: bool,
    explain: bool,
) -> Syntax {
    fn null(args: Vec<Syntax>) -> Syntax {
        Syntax::node(Name::from_components(["null"]), args)
    }
    fn atom(value: &str) -> Syntax {
        Syntax::atom(fln_syntax::source::SourceInfo::None, value)
    }
    fn sequence(tactics: Vec<Syntax>) -> Syntax {
        let mut rows = Vec::new();
        for tactic in tactics {
            if !rows.is_empty() {
                rows.push(null(Vec::new()));
            }
            rows.push(tactic);
        }
        Syntax::node(
            parser_kind(&["Tactic", "tacticSeq"]),
            vec![Syntax::node(
                parser_kind(&["Tactic", "tacticSeq1Indented"]),
                vec![null(rows)],
            )],
        )
    }
    fn first(tactics: Vec<Syntax>) -> Syntax {
        Syntax::node(
            parser_kind(&["Tactic", "first"]),
            vec![
                atom("first"),
                null(
                    tactics
                        .into_iter()
                        .map(|tactic| {
                            Syntax::node(
                                Name::from_components(["group"]),
                                vec![atom("|"), sequence(vec![tactic])],
                            )
                        })
                        .collect(),
                ),
            ],
        )
    }
    fn lexicographic_constructors(family: &str) -> Syntax {
        // Preserve the pin's right-before-left order. A right constructor
        // commits only when the first coordinate is definitionally equal.
        let alternatives = ["right", "left"]
            .into_iter()
            .map(|constructor| {
                let identifier = Syntax::Ident {
                    info: fln_syntax::source::SourceInfo::None,
                    raw_val: fln_syntax::source::ByteSpan::default().into(),
                    val: Name::from_components(["_root_", family, "Lex", constructor]),
                    preresolved: Vec::new(),
                };
                Syntax::node(
                    parser_kind(&["Tactic", "apply"]),
                    vec![atom("apply"), identifier],
                )
            })
            .collect();
        Syntax::node(
            parser_kind(&["Tactic", "tacticRepeat_"]),
            vec![atom("repeat"), sequence(vec![first(alternatives)])],
        )
    }
    let mut alternatives: Vec<_> = ["done", "assumption", "omega"]
        .into_iter()
        .map(|name| {
            let mut args = vec![atom(name)];
            if name == "omega" {
                args.push(null(Vec::new()));
            }
            Syntax::node(parser_kind(&["Tactic", name]), args)
        })
        .collect();
    if include_simp {
        // `first | decreasing_trivial | subst_vars; decreasing_trivial`. The two rules that
        // need no `simp` stay ahead of the rest, and `omega` reports a failure of them all.
        let trivial = tactics::decreasing_trivial_expansion();
        let substituted = Syntax::node(
            parser_kind(&["Tactic", "substVars"]),
            vec![atom("subst_vars")],
        );
        let block = |body: Syntax| {
            Syntax::node(
                parser_kind(&["Tactic", "paren"]),
                vec![atom("("), body, atom(")")],
            )
        };
        let omega = alternatives.pop().expect("the omega alternative");
        alternatives.push(block(trivial.clone()));
        alternatives.push(block(sequence(vec![substituted, block(trivial.clone())])));
        alternatives.push(omega);
    }
    if explain {
        let message = Syntax::node(
            Name::from_components(["str"]),
            vec![atom(
                "\"failed to prove termination, possible solutions:
  - Use `have`-expressions to prove the remaining goals
  - Use `termination_by` to specify a different well-founded relation
  - Use `decreasing_by` to specify your own tactic for discharging this kind of goal\"",
            )],
        );
        alternatives.push(Syntax::node(
            parser_kind(&["Tactic", "fail"]),
            vec![atom("fail"), null(vec![message])],
        ));
    }
    let mut steps = Vec::with_capacity(4);
    if include_simp {
        let simp = Syntax::node(
            parser_kind(&["Tactic", "simp"]),
            vec![
                atom("simp"),
                null(Vec::new()),
                null(Vec::new()),
                null(Vec::new()),
                null(Vec::new()),
                null(Vec::new()),
            ],
        );
        steps.push(Syntax::node(
            parser_kind(&["Tactic", "tacticTry_"]),
            vec![atom("try"), sequence(vec![simp])],
        ));
    }
    if include_prod {
        steps.push(lexicographic_constructors("Prod"));
    }
    if include_psigma {
        steps.push(lexicographic_constructors("PSigma"));
    }
    steps.push(first(alternatives));
    sequence(steps)
}

impl Context {
    /// Matcher branches may replace the private continuation with a binder
    /// whose domain mentions the constructor. Its private name survives that
    /// telescope, while its FVar identity and type belong to the active branch.
    pub(in crate::source) fn well_founded_continuation(&self) -> Option<LocalDecl> {
        let state = self.well_founded.as_ref().filter(|state| !state.proving)?;
        self.txn
            .lctx
            .find_by_user_name(&state.continuation.user_name)
            .cloned()
    }

    /// Pattern matrices evaluate their inputs in checked, unspellable lets.
    /// Follow those aliases only: matching a genuine `saved := n` must not
    /// identify its branch input with n in a decreasing obligation.
    pub(in crate::source) fn well_founded_match_input(
        &mut self,
        mut input: Typed,
    ) -> Result<Typed, NatDefinitionElabError> {
        let mut visited = HashSet::new();
        while let ExprNode::FVar { id } = input.value.node() {
            self.tick()?;
            if !visited.insert(id.clone()) {
                return Err(failure(SourceInferenceError::Scope));
            }
            let Some(local) = self.txn.lctx.find(id) else {
                break;
            };
            if !local.user_name.parent().is_anonymous()
                || !matches!(
                    local.user_name.leaf_view(),
                    fln_core::name::LeafView::Num(_)
                )
            {
                break;
            }
            let Some(value) = &local.value else {
                break;
            };
            let ExprNode::FVar { id } = value.node() else {
                break;
            };
            let original = self
                .txn
                .lctx
                .find(id)
                .ok_or_else(|| failure(SourceInferenceError::Scope))?;
            input = Typed {
                value: value.clone(),
                type_: original.type_.clone(),
            };
        }
        Ok(input)
    }

    /// Cached calls may still reference the ambient telescope, but the source
    /// branch sees the specialized hypotheses only. Hide old declarations by
    /// private names while retaining their FVar identities for those captures.
    /// Restoring the match's saved local context restores the original names.
    pub(in crate::source) fn hide_well_founded_match_locals(
        &mut self,
        generalized: &[LocalDecl],
    ) -> Result<bool, NatDefinitionElabError> {
        if self.well_founded_continuation().is_none() {
            return Ok(false);
        }
        let candidates: HashSet<_> = generalized.iter().map(|local| local.id.clone()).collect();
        let mut locals = LocalContext::new();
        let mut hidden = Vec::new();
        for mut local in self.txn.lctx.clone().decls().iter().cloned() {
            self.tick()?;
            if candidates.contains(&local.id) {
                local.user_name = self.fresh_name()?;
                hidden.push(local.user_name.clone());
            }
            tactics::eliminate::add_local(&mut locals, &local);
        }
        self.txn.lctx = locals;
        self.well_founded
            .as_mut()
            .expect("active match continuation")
            .proof_hidden
            .extend(hidden);
        Ok(true)
    }

    /// GuessLex's mkProdElem: one coordinate stays a Nat; several become the
    /// right-nested product shared by single and mutual termination inference.
    fn lexicographic_measure(
        &mut self,
        coordinates: &[Typed],
    ) -> Result<Typed, NatDefinitionElabError> {
        let mut coordinates = coordinates.iter().rev().cloned();
        let mut tuple = coordinates
            .next()
            .ok_or_else(|| failure(SourceInferenceError::Scope))?;
        let nat = Expr::const_(Name::from_components(["Nat"]), Vec::new());
        let mut natural = tuple.type_ == nat;
        for coordinate in coordinates {
            self.tick()?;
            natural &= coordinate.type_ == nat;
            if !natural {
                // A coordinate of another type may live in a higher universe.
                let pair = self.well_founded_application(
                    &["Prod", "mk"],
                    [coordinate.type_, tuple.type_, coordinate.value, tuple.value],
                )?;
                tuple = Typed {
                    value: self.instantiate(&pair.value)?,
                    type_: self.instantiate(&pair.type_)?,
                };
                continue;
            }
            let levels = vec![Level::zero(), Level::zero()];
            let types = [coordinate.type_.clone(), tuple.type_.clone()];
            let pair = [
                types[0].clone(),
                types[1].clone(),
                coordinate.value,
                tuple.value,
            ];
            tuple = Typed {
                value: pair.into_iter().fold(
                    Expr::const_(Name::from_components(["Prod", "mk"]), levels.clone()),
                    Expr::app,
                ),
                type_: types.into_iter().fold(
                    Expr::const_(Name::from_components(["Prod"]), levels),
                    Expr::app,
                ),
            };
        }
        Ok(tuple)
    }

    fn well_founded_measure(
        &mut self,
        hint: &Hint<'_>,
        parameters: &[LocalDecl],
        header_parameters: usize,
    ) -> Result<Typed, NatDefinitionElabError> {
        if let Some(index) = hint.inferred {
            let parameter = parameters
                .get(index)
                .ok_or_else(|| failure(SourceInferenceError::Scope))?;
            if matches!(&hint.guess, Guess::Solve(direct) if !direct.contains(&index)) {
                return self
                    .size_measure(parameter)?
                    .ok_or_else(|| error(RecursionError::WellFoundedMeasureRequired));
            }
            return Ok(Typed {
                value: Expr::fvar(parameter.id.clone()),
                type_: parameter.type_.clone(),
            });
        }
        if let Guess::Tuple(order) = &hint.guess {
            return self.lexicographic_measure(&order.measures);
        }
        let syntax = hint
            .measure
            .ok_or_else(|| error(RecursionError::WellFoundedMeasureRequired))?;
        let extra = parameters
            .get(header_parameters..)
            .ok_or_else(|| failure(SourceInferenceError::Scope))?;
        if hint.aliases.len() > extra.len() {
            return Err(error(RecursionError::TerminationBinderCount {
                bound: hint.aliases.len(),
                available: extra.len(),
            }));
        }
        let saved = self.txn.lctx.clone();
        let defining = self.defining.take();
        let mut locals = LocalContext::new();
        for local in saved.decls() {
            self.tick()?;
            let mut local = local.clone();
            if let Some(index) = extra.iter().position(|extra| extra.id == local.id) {
                let Some(alias) = hint.aliases.get(index) else {
                    continue;
                };
                local.user_name = alias.clone().unwrap_or_else(Name::anonymous);
            }
            tactics::eliminate::add_local(&mut locals, &local);
        }
        self.txn.lctx = locals;
        let result = (|| {
            let term = self.term(syntax, None)?;
            self.resolve_instances_with_defaults()?;
            let term = self.finish_open_universes(term)?;
            // An arbitrary measure is checked as source, including unused let
            // initializers and annotations; it is also retained in the final
            // fixpoint application for both admission engines to validate.
            Ok(term)
        })();
        self.txn.lctx = saved;
        self.defining = defining;
        result
    }

    pub(in crate::source) fn well_founded_body(
        &mut self,
        name: &Name,
        parameters: &[LocalDecl],
        syntax: &Syntax,
        expected: Option<Expr>,
        hint: &Hint<'_>,
        header_parameters: usize,
    ) -> Result<Typed, NatDefinitionElabError> {
        match self.well_founded_body_inner(
            name,
            parameters,
            syntax,
            expected,
            hint,
            BodyOptions {
                header_parameters,
                allow_nonrecursive: false,
                local: None,
            },
        )? {
            Some(value) => Ok(value),
            None => Err(error(RecursionError::WellFoundedArgumentRequired)),
        }
    }

    /// [`Self::well_founded_body`] for a `let rec` or `where` function, whose body names
    /// itself by the local `short` name and whose definition will be called `name`.
    pub(in crate::source) fn local_well_founded_body(
        &mut self,
        (name, short): (&Name, &Name),
        parameters: &[LocalDecl],
        syntax: &Syntax,
        expected: Option<Expr>,
        hint: &Hint<'_>,
        header_parameters: usize,
    ) -> Result<Typed, NatDefinitionElabError> {
        match self.well_founded_body_inner(
            name,
            parameters,
            syntax,
            expected,
            hint,
            BodyOptions {
                header_parameters,
                allow_nonrecursive: false,
                local: Some(short),
            },
        )? {
            Some(value) => Ok(value),
            None => Err(error(RecursionError::WellFoundedArgumentRequired)),
        }
    }

    pub(in crate::source) fn well_founded_body_or_nonrecursive(
        &mut self,
        name: &Name,
        parameters: &[LocalDecl],
        syntax: &Syntax,
        expected: Option<Expr>,
        hint: &Hint<'_>,
        header_parameters: usize,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        self.well_founded_body_inner(
            name,
            parameters,
            syntax,
            expected,
            hint,
            BodyOptions {
                header_parameters,
                allow_nonrecursive: true,
                local: None,
            },
        )
    }

    fn well_founded_body_inner(
        &mut self,
        name: &Name,
        parameters: &[LocalDecl],
        syntax: &Syntax,
        expected: Option<Expr>,
        hint: &Hint<'_>,
        options: BodyOptions<'_>,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        if hint.measure.is_some() {
            return match self
                .well_founded_selected_body(name, parameters, syntax, expected, hint, options)?
            {
                Attempt::Complete(value) => Ok(Some(value)),
                Attempt::NotRecursive => Ok(None),
                Attempt::SelectedFailure(problem) => Err(problem),
                Attempt::Repack(_) | Attempt::FixedCandidate(_) | Attempt::Lexicographic(_) => {
                    Err(failure(SourceInferenceError::Scope))
                }
            };
        }
        // Explicit measures select their own dictionary after their actual type is elaborated.
        if !self.native_nat_well_founded_relation()? {
            return Err(error(RecursionError::WellFoundedRelationUnsupported));
        }
        // Only explicit measures can authorize a nonrecursive fallback.
        let options = BodyOptions {
            allow_nonrecursive: false,
            ..options
        };
        // GuessLex walks the varying parameter telescope in order. Fixed positions are
        // discarded after typed call analysis, before any decreasing proof is attempted.
        let mut candidates = Vec::new();
        for (index, parameter) in parameters.iter().enumerate() {
            self.tick()?;
            let type_ = self.reduce_source_head(
                &parameter.type_,
                UnificationTransparency::Abbreviations,
                true,
            )?;
            if matches!(type_.node(), ExprNode::Const { name, levels }
                if name == &Name::from_components(["Nat"]) && levels.is_empty())
                && self.native_nat_size_measure(parameter)?
            {
                candidates.push(index);
            }
        }
        // The body is elaborated once, under some measure, before its calls can be compared:
        // under a varying Nat parameter where there is one. The matrix keeps the pin's order.
        // A supplied script can tell those runs apart, so it is given Nat parameters only.
        let mut attempts = candidates.clone();
        if hint.decreasing.is_none() {
            attempts.extend((0..parameters.len()).filter(|index| !candidates.contains(index)));
        }
        let mut known_varying: Option<Vec<usize>> = None;
        let snapshot = self.clone();
        let mut first_error = None;
        for &index in &attempts {
            self.tick()?;
            if known_varying
                .as_ref()
                .is_some_and(|varying| !varying.contains(&index))
            {
                continue;
            }
            if !candidates.contains(&index) {
                match self.size_measure(&parameters[index]) {
                    Ok(Some(_)) => {}
                    Ok(None) => continue,
                    Err(problem) if tactics::backtrack::recoverable(&problem) => continue,
                    Err(problem) => return Err(problem),
                }
            }
            let selected = Hint {
                aliases: Vec::new(),
                measure: None,
                decreasing: hint.decreasing,
                inferred: Some(index),
                // The pin's later measures are every varying parameter, a non-Nat one by its
                // `sizeOf`, decided by the default proof. Solve only where a supplied script
                // cannot differ.
                guess: match hint.decreasing {
                    None => Guess::Solve(candidates.clone()),
                    Some(_) => Guess::None,
                },
            };
            let result = self.well_founded_selected_body(
                name,
                parameters,
                syntax,
                expected.clone(),
                &selected,
                options,
            );
            let problem = match result {
                Ok(Attempt::Complete(value)) => return Ok(Some(value)),
                Ok(Attempt::NotRecursive) => return Ok(None),
                Ok(Attempt::SelectedFailure(problem)) => return Err(problem),
                Ok(Attempt::Lexicographic(order)) => {
                    let spent = self.txn.budget.heartbeats_consumed;
                    let model_cache = self.txn.nat_sub_model_cache.clone();
                    *self = snapshot;
                    self.txn.budget.heartbeats_consumed = spent;
                    self.txn.nat_sub_model_cache = model_cache;
                    // Check the selected expression or tuple as an explicit measure.
                    let selected = Hint {
                        aliases: Vec::new(),
                        measure: None,
                        decreasing: None,
                        inferred: None,
                        guess: Guess::Tuple(order),
                    };
                    return match self.well_founded_selected_body(
                        name, parameters, syntax, expected, &selected, options,
                    )? {
                        Attempt::Complete(value) => Ok(Some(value)),
                        Attempt::NotRecursive => Ok(None),
                        Attempt::SelectedFailure(problem) => Err(problem),
                        Attempt::Repack(_)
                        | Attempt::FixedCandidate(_)
                        | Attempt::Lexicographic(_) => Err(failure(SourceInferenceError::Scope)),
                    };
                }
                Ok(Attempt::Repack(_)) => {
                    return Err(failure(SourceInferenceError::Scope));
                }
                Ok(Attempt::FixedCandidate(varying)) => {
                    known_varying = Some(varying);
                    None
                }
                Err(problem) => Some(problem),
            };
            let spent = self.txn.budget.heartbeats_consumed;
            let model_cache = self.txn.nat_sub_model_cache.clone();
            *self = snapshot.clone();
            self.txn.budget.heartbeats_consumed = spent;
            self.txn.nat_sub_model_cache = model_cache;
            let Some(problem) = problem else {
                continue;
            };
            if !tactics::backtrack::recoverable(&problem) {
                return Err(problem);
            }
            first_error.get_or_insert(problem);
        }
        Err(first_error.unwrap_or_else(|| {
            error(if candidates.is_empty() {
                RecursionError::WellFoundedMeasureRequired
            } else {
                RecursionError::WellFoundedMeasureSearchFailed
            })
        }))
    }

    /// Ordinary scoped instance search honors local dictionaries and user
    /// instances. These probes retain consumed work but publish no assignments.
    fn native_nat_well_founded_relation(&mut self) -> Result<bool, NatDefinitionElabError> {
        let mut trial = self.clone();
        let result = (|| {
            let nat = Expr::const_(Name::from_components(["Nat"]), Vec::new());
            let target = Expr::app(
                Expr::const_(
                    Name::from_components(["WellFoundedRelation"]),
                    vec![Level::one()],
                ),
                nat.clone(),
            );
            let Some(dictionary) = trial.coercion_instance(target)? else {
                return Ok(false);
            };
            let mut actual = Expr::proj(
                Name::from_components(["WellFoundedRelation"]),
                0,
                dictionary,
            );
            let mut expected = Expr::const_(Name::from_components(["Nat", "lt"]), Vec::new());
            for _ in 0..2 {
                trial.tick()?;
                let id = FVarId(trial.fresh_name()?);
                trial.txn.lctx.add_param(
                    id.clone(),
                    Name::anonymous(),
                    nat.clone(),
                    BinderInfo::Default,
                );
                let argument = Expr::fvar(id);
                actual = Expr::app(actual, argument.clone());
                expected = Expr::app(expected, argument);
            }
            let actual =
                trial.reduce_source_head(&actual, UnificationTransparency::Default, true)?;
            let expected =
                trial.reduce_source_head(&expected, UnificationTransparency::Default, true)?;
            trial.well_founded_default_conversion(&actual, &expected)
        })();
        self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        self.txn.nat_sub_model_cache = trial.txn.nat_sub_model_cache;
        result
    }

    fn native_nat_size_measure(
        &mut self,
        parameter: &LocalDecl,
    ) -> Result<bool, NatDefinitionElabError> {
        let mut trial = self.clone();
        let result = (|| {
            let target = Expr::app(
                Expr::const_(Name::from_components(["SizeOf"]), vec![Level::one()]),
                Expr::const_(Name::from_components(["Nat"]), Vec::new()),
            );
            let Some(dictionary) = trial.coercion_instance(target)? else {
                return Ok(false);
            };
            let parameter = Expr::fvar(parameter.id.clone());
            let size = Expr::app(
                Expr::proj(Name::from_components(["SizeOf"]), 0, dictionary),
                parameter.clone(),
            );
            let size = trial.reduce_source_head(&size, UnificationTransparency::Default, true)?;
            trial.well_founded_default_conversion(&size, &parameter)
        })();
        self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        self.txn.nat_sub_model_cache = trial.txn.nat_sub_model_cache;
        result
    }

    fn well_founded_selected_body(
        &mut self,
        name: &Name,
        parameters: &[LocalDecl],
        syntax: &Syntax,
        expected: Option<Expr>,
        hint: &Hint<'_>,
        options: BodyOptions<'_>,
    ) -> Result<Attempt, NatDefinitionElabError> {
        let measure = self.well_founded_measure(hint, parameters, options.header_parameters)?;
        let measure = self.select_well_founded_relation(measure, parameters)?;
        let snapshot = self.clone();
        let initial = match &hint.guess {
            Guess::Tuple(solution) => solution.varying.clone(),
            _ => (0..parameters.len()).collect(),
        };
        let mut varying: Vec<_> = initial
            .into_iter()
            .filter(|index| !measure.relation.captures.contains(index))
            .collect();
        loop {
            let result = self.well_founded_attempt(
                name,
                parameters,
                &varying,
                (syntax, expected.clone()),
                (hint, &measure),
                options,
            )?;
            match result {
                result @ (Attempt::Complete(_)
                | Attempt::NotRecursive
                | Attempt::FixedCandidate(_)
                | Attempt::SelectedFailure(_)
                | Attempt::Lexicographic(_)) => return Ok(result),
                Attempt::Repack(next) => {
                    // A typed call analysis can only remove fixed positions.
                    // Retry from the complete checkpoint without refunding
                    // the work spent discovering this smaller telescope.
                    if next.len() >= varying.len()
                        || next.iter().any(|index| !varying.contains(index))
                    {
                        return Err(failure(SourceInferenceError::Scope));
                    }
                    let spent = self.txn.budget.heartbeats_consumed;
                    let model_cache = self.txn.nat_sub_model_cache.clone();
                    *self = snapshot.clone();
                    self.txn.budget.heartbeats_consumed = spent;
                    self.txn.nat_sub_model_cache = model_cache;
                    varying = next;
                }
            }
        }
    }

    fn well_founded_attempt(
        &mut self,
        name: &Name,
        parameters: &[LocalDecl],
        varying: &[usize],
        (syntax, expected): (&Syntax, Option<Expr>),
        (hint, measure): (&Hint<'_>, &relation::Measure),
        options: BodyOptions<'_>,
    ) -> Result<Attempt, NatDefinitionElabError> {
        let expected = expected.ok_or_else(|| error(RecursionError::ResultTypeRequired))?;
        // The body hole lives in the original parameter context. Only its
        // abstracted form can be substituted at the fixpoint's varying
        // arguments or used for recursive calls, as in structural recursion.
        let reference = self.reference_result(&expected);
        if varying.is_empty() {
            return Err(error(RecursionError::WellFoundedArgumentRequired));
        }
        let mut varying_indices: Vec<usize> = varying.to_vec();
        let mut varying_parameters: Vec<_> = varying_indices
            .iter()
            .map(|index| parameters[*index].clone())
            .collect();
        if self.well_founded.is_some() {
            return Err(error(RecursionError::WellFoundedArgumentRequired));
        }
        let saved = self.txn.lctx.clone();
        let domain = self.well_founded_domain(&varying_parameters)?;
        let motive = self.well_founded_motive(&varying_parameters, &domain, &reference)?;
        let measure_fn =
            self.uncurry_well_founded_value(&varying_parameters, measure.value.clone())?;
        let current_arguments: Vec<_> = varying_parameters
            .iter()
            .map(|parameter| Expr::fvar(parameter.id.clone()))
            .collect();
        let mut current = self.pack_well_founded_arguments(&domain, &current_arguments)?;
        let mut fix = self.well_founded_fix(domain, motive, measure_fn.value, &measure.relation)?;
        let fix_type = self.whnf(&fix.type_)?;
        let ExprNode::ForallE {
            binder_type: functional_type,
            ..
        } = fix_type.node()
        else {
            return Err(failure(SourceInferenceError::ExpectedFunction));
        };
        let functional_type = self.whnf(functional_type)?;
        let ExprNode::ForallE { body, .. } = functional_type.node() else {
            return Err(failure(SourceInferenceError::ExpectedFunction));
        };
        let at_major = self.substitute(body, &current.value)?;
        let at_major = self.whnf(&at_major)?;
        let ExprNode::ForallE {
            binder_type: continuation_type,
            ..
        } = at_major.node()
        else {
            return Err(failure(SourceInferenceError::ExpectedFunction));
        };
        let continuation_name = self.fresh_name()?;
        let continuation_id = FVarId(continuation_name.clone());
        self.txn.lctx.add_param(
            continuation_id.clone(),
            continuation_name,
            continuation_type.clone(),
            BinderInfo::Default,
        );
        let mut continuation = self
            .txn
            .lctx
            .find(&continuation_id)
            .expect("inserted well-founded continuation")
            .clone();
        let mut reference_type = reference.clone();
        for local in parameters.iter().rev() {
            self.tick()?;
            reference_type = Expr::forall_e(
                self.declared_binder_name(local),
                self.instantiate(&local.type_)?,
                reference_type
                    .abstract_fvar(&local.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                local.binder_info,
            );
        }
        let marker = FVarId(self.fresh_name()?);
        if let Some(short) = options.local {
            // A local function's own name is in scope before its parameters, so a
            // parameter of the same name hides it.
            let mut lctx = LocalContext::new();
            for local in self.txn.lctx.decls() {
                if parameters.first().is_some_and(|first| first.id == local.id) {
                    lctx.add_param(
                        marker.clone(),
                        short.clone(),
                        reference_type.clone(),
                        BinderInfo::Default,
                    );
                }
                tactics::eliminate::add_local(&mut lctx, local);
            }
            if !lctx.contains(&marker) {
                return Err(failure(SourceInferenceError::Scope));
            }
            self.txn.lctx = lctx;
        } else {
            self.txn.lctx.add_param(
                marker.clone(),
                Name::anonymous(),
                reference_type.clone(),
                BinderInfo::Default,
            );
        }
        self.well_founded = Some(State {
            name: name.clone(),
            reference: Typed {
                value: Expr::fvar(marker.clone()),
                type_: reference_type,
            },
            marker: marker.clone(),
            parameters: parameters.to_vec(),
            varying: varying.to_vec(),
            fixed: parameters
                .iter()
                .enumerate()
                .filter(|(index, _)| !varying.contains(index))
                .map(|(index, parameter)| (index, parameter.clone()))
                .collect(),
            measure_captures: measure.relation.captures.clone(),
            natural_measure: measure.relation.natural,
            continuation: continuation.clone(),
            proof_inaccessible: parameters[options.header_parameters..]
                .iter()
                .map(|parameter| parameter.id.clone())
                .collect(),
            enclosing_lets: if options.local.is_some() {
                saved
                    .decls()
                    .iter()
                    .filter(|local| local.value.is_some())
                    .map(|local| local.id.clone())
                    .collect()
            } else {
                HashSet::new()
            },
            proof_hidden: HashSet::new(),
            conditional_hypotheses: HashSet::new(),
            branch_scopes: Vec::new(),
            calls: HashMap::new(),
            goals: Vec::new(),
            proving: false,
            mutual: None,
        });
        let result = (|| {
            let mut unfolded = Vec::new();
            let term = self.term(syntax, Some(expected.clone()))?;
            self.resolve_instances_with_defaults()?;
            self.resume_postponed_eliminators(true)?;
            self.flush(true)?;
            self.complete_local_functions()?;
            let mut value = self.instantiate(&term.value)?;
            if self.elimination_reads(&value)?.contains(&marker) {
                return Err(error(RecursionError::PartialApplication));
            }
            let live = self.txn.mvars.collect_mvars(&value);
            let mut obligations: Vec<_> = self
                .well_founded
                .as_ref()
                .expect("active well-founded definition")
                .goals
                .iter()
                .filter(|obligation| live.contains(&obligation.transport))
                .cloned()
                .collect();
            if obligations.is_empty() && options.allow_nonrecursive {
                return Ok(Attempt::NotRecursive);
            }
            let actual_varying = self.well_founded_varying_parameters(parameters, &obligations)?;
            if actual_varying.is_empty() {
                return Err(error(RecursionError::WellFoundedArgumentRequired));
            }
            if actual_varying != varying_indices {
                if let Some(repacked) = self.try_repack_well_founded_in_place(
                    parameters,
                    &varying_indices,
                    &actual_varying,
                    &saved,
                    &reference,
                    measure,
                    &continuation,
                    &marker,
                    &value,
                    &obligations,
                )? {
                    varying_indices = actual_varying;
                    varying_parameters = repacked.varying_parameters;
                    fix = repacked.fix;
                    current = repacked.current;
                    continuation = repacked.continuation;
                    value = repacked.value;
                    obligations = repacked.obligations;
                } else {
                    return Ok(Attempt::Repack(actual_varying));
                }
            }
            let varying = varying_indices.as_slice();
            if let Some(index) = hint.inferred {
                if !varying.contains(&index) {
                    return Ok(Attempt::FixedCandidate(varying.to_vec()));
                }
                if hint.decreasing.is_some() {
                    // A supplied script can behave differently during single
                    // call inference and its final aggregate run. Do not skip
                    // an earlier unsupported SizeOf candidate which the pin
                    // might select before this Nat measure.
                    for &prior in varying.iter().filter(|prior| **prior < index) {
                        self.tick()?;
                        let type_ = self.reduce_source_head(
                            &parameters[prior].type_,
                            UnificationTransparency::Abbreviations,
                            true,
                        )?;
                        if !matches!(type_.node(), ExprNode::Const { name, levels }
                            if name == &Name::from_components(["Nat"]) && levels.is_empty())
                        {
                            return Ok(Attempt::SelectedFailure(error(
                                RecursionError::WellFoundedMeasureOrderUnsupported,
                            )));
                        }
                    }
                }
            }
            if !obligations.is_empty() {
                unfolded = self.close_decreasing_goals(
                    &saved,
                    parameters,
                    (&value, &term.type_),
                    &measure.value.value,
                    &mut obligations,
                )?;
                self.well_founded
                    .as_mut()
                    .expect("active well-founded proof")
                    .proving = true;
                let goals = self.prepare_decreasing_goals(&obligations)?;
                let automatic;
                let proof = match hint.decreasing {
                    Some(proof) => proof,
                    None => {
                        automatic = automatic_decreasing_proof();
                        &automatic
                    }
                };
                let prepared = self.lower_pattern_matrices(proof)?;
                // Whether the body's measure is the pin's first: it is not when an earlier
                // varying parameter has a `sizeOf`, and it is only a trial when it is one.
                let (direct, leading) = match (&hint.guess, hint.inferred) {
                    (Guess::Solve(direct), Some(first)) => (
                        direct.contains(&first),
                        varying
                            .iter()
                            .all(|index| *index >= first || direct.contains(index)),
                    ),
                    _ => (true, true),
                };
                if let Some(first) = hint.inferred
                    && !(direct && self.single_direct_measure(parameters, varying, &obligations)?)
                {
                    let (probe, row) =
                        self.check_inferred_measure(&prepared, &goals, hint.decreasing.is_none())?;
                    let (initial, problem) = match probe {
                        MeasureProbe::Strict if direct && leading => (None, None),
                        // All default-tactic candidates share this body's call matrix. Its
                        // stable order tries every simple measure before complex ones.
                        // Supplied tactics retain their order-sensitive refusal behavior.
                        MeasureProbe::Unusable(problem)
                            if !matches!(hint.guess, Guess::Solve(_)) =>
                        {
                            return Err(problem);
                        }
                        MeasureProbe::Lexicographic if !matches!(hint.guess, Guess::Solve(_)) => {
                            return Ok(Attempt::SelectedFailure(error(
                                RecursionError::WellFoundedMeasureOrderUnsupported,
                            )));
                        }
                        MeasureProbe::Lexicographic if direct && leading => (
                            Some(InitialMeasure::Prefix {
                                index: first,
                                row: &row,
                            }),
                            Some(error(RecursionError::WellFoundedMeasureSearchFailed)),
                        ),
                        MeasureProbe::Lexicographic | MeasureProbe::Strict => (
                            Some(InitialMeasure::Row {
                                index: first,
                                row: &row,
                            }),
                            Some(error(RecursionError::WellFoundedMeasureSearchFailed)),
                        ),
                        MeasureProbe::Unusable(problem) => (
                            Some(InitialMeasure::Row {
                                index: first,
                                row: &row,
                            }),
                            Some(problem),
                        ),
                    };
                    if let (Some(initial), Some(problem), Guess::Solve(direct_measures)) =
                        (initial, problem, &hint.guess)
                    {
                        let solved = self.solve_lexicographic(
                            &prepared,
                            (&goals, &obligations),
                            (parameters, direct_measures),
                            varying,
                            initial,
                        )?;
                        match solved {
                            // The search chose the measure this body already has.
                            Some(order)
                                if direct
                                    && matches!(order.as_slice(), [only]
                                        if only.value == Expr::fvar(parameters[first].id.clone())) =>
                                {}
                            Some(order) => {
                                return Ok(Attempt::Lexicographic(MeasureSolution {
                                    measures: order,
                                    varying: varying.to_vec(),
                                }));
                            }
                            None => return Ok(Attempt::SelectedFailure(problem)),
                        }
                    }
                }
                if let Err(problem) =
                    self.prove_decreasing_goals(&prepared, goals, hint.decreasing.is_some())
                {
                    return Ok(Attempt::SelectedFailure(problem));
                }
                self.assign_decreasing_transports(obligations)?;
            }
            let mut value = self.instantiate(&value)?;
            self.require_resolved_terms(std::slice::from_ref(&value))?;
            let executable_type = self.instantiate(&term.type_)?;
            let executable_value = value.clone();
            let continuation_type = self.instantiate(&continuation.type_)?;
            value = Expr::lam(
                continuation.user_name.clone(),
                continuation_type.clone(),
                value
                    .abstract_fvar(&continuation.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                BinderInfo::Default,
            );
            let type_ = Expr::forall_e(
                continuation.user_name.clone(),
                continuation_type,
                executable_type
                    .abstract_fvar(&continuation.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                BinderInfo::Default,
            );
            let functional =
                self.uncurry_well_founded_value(&varying_parameters, Typed { value, type_ })?;
            let fixed = self.match_apply(fix, functional)?;
            let result = self.match_apply(fixed, current)?;
            // Preserve the logical lowering's fresh-name allocation order.
            // The compiler factory is a separate effect of that completed body.
            let executable = self.well_founded_executable_factory(
                name,
                parameters,
                &varying_parameters,
                &continuation,
                Typed {
                    value: executable_value,
                    type_: executable_type,
                },
            )?;
            self.well_founded_executable = Some(Executable {
                unfolded,
                ..executable
            });
            Ok(Attempt::Complete(result))
        })();
        self.well_founded = None;
        self.txn.lctx = saved;
        // An unannotated lambda can leave its domain hole in the branch
        // context. Any pending inference pass may refuse that capture. Report
        // the still-unknown omitted result after restoring the outer scope;
        // resolved types and internal/resource failures keep their own error.
        if matches!(&result,
            Err(NatDefinitionElabError::Inference(SourceInferenceError::Unification(error)))
                if matches!(error.as_ref(), UnificationError::Deferred(
                    UnificationDeferred::EscapingLocal(_))))
            && self
                .omitted_results
                .iter()
                .any(|omitted| omitted.body == expected)
        {
            let result_type = self.instantiate(&expected)?;
            self.require_resolved_terms(std::slice::from_ref(&result_type))?;
        }
        if matches!(&result, Ok(Attempt::Complete(_))) {
            self.well_founded_definition = true;
        }
        result
    }

    /// Repack a completed well-founded body from the initial full-parameter
    /// `varying` tuple down to `actual_varying` in place, rewriting every
    /// lowered `continuation packed (?transport captures...)` call without
    /// re-elaborating the entire source body. Falls back cleanly (`Ok(None)`)
    /// to `Attempt::Repack` whenever `old_continuation` appears outside direct
    /// lowered calls (e.g., nested recursive calls or generalized match motives).
    #[allow(clippy::too_many_arguments)]
    fn try_repack_well_founded_in_place(
        &mut self,
        parameters: &[LocalDecl],
        old_varying: &[usize],
        actual_varying: &[usize],
        saved: &LocalContext,
        reference: &Expr,
        measure: &relation::Measure,
        old_continuation: &LocalDecl,
        marker: &FVarId,
        value: &Expr,
        obligations: &[Obligation],
    ) -> Result<Option<RepackedWellFounded>, NatDefinitionElabError> {
        if obligations.is_empty()
            || self.deferred_local_functions.len() > self.local_function_lifting.first_deferred
            || obligations
                .iter()
                .any(|ob| ob.mutual_callee.is_some() || ob.arguments.len() != parameters.len())
        {
            return Ok(None);
        }
        let mut selected_positions = Vec::with_capacity(actual_varying.len());
        for &idx in actual_varying {
            let Some(pos) = old_varying.iter().position(|&old_idx| old_idx == idx) else {
                return Ok(None);
            };
            selected_positions.push(pos);
        }
        // Rewriting transports preserves the number of proof goals. If the
        // new cache key restores previously erased arguments, a shared call
        // may split. Only the original source still contains both calls.
        let keep_fixed = keeps_fixed_call_arguments(actual_varying, parameters.len());
        if keep_fixed && old_varying.len() != parameters.len() {
            return Ok(None);
        }
        // Bail out if `old_continuation` is referenced by any recursive call's
        // arguments (nested recursion), decreasing target, or capture type/value.
        for ob in obligations {
            if self
                .elimination_reads(&ob.goal.target)?
                .contains(&old_continuation.id)
            {
                return Ok(None);
            }
            for &idx in actual_varying {
                if self
                    .elimination_reads(&ob.arguments[idx])?
                    .contains(&old_continuation.id)
                {
                    return Ok(None);
                }
            }
            for cap in &ob.captures {
                if cap.id == old_continuation.id {
                    continue;
                }
                if self
                    .elimination_reads(&cap.type_)?
                    .contains(&old_continuation.id)
                {
                    return Ok(None);
                }
                if let Some(val) = &cap.value
                    && self.elimination_reads(val)?.contains(&old_continuation.id)
                {
                    return Ok(None);
                }
            }
        }
        let lctx_before = self.txn.lctx.clone();
        let reference_type = self
            .well_founded
            .as_ref()
            .ok_or_else(|| failure(SourceInferenceError::Scope))?
            .reference
            .type_
            .clone();
        let attempt =
            (|| -> Result<Option<(RepackedWellFounded, LocalContext)>, NatDefinitionElabError> {
                self.txn.lctx = saved.clone();
                let new_varying_parameters: Vec<LocalDecl> = actual_varying
                    .iter()
                    .map(|index| parameters[*index].clone())
                    .collect();
                let new_domain = self.well_founded_domain(&new_varying_parameters)?;
                let new_motive =
                    self.well_founded_motive(&new_varying_parameters, &new_domain, reference)?;
                let new_measure_fn = self
                    .uncurry_well_founded_value(&new_varying_parameters, measure.value.clone())?;
                let current_arguments: Vec<Expr> = new_varying_parameters
                    .iter()
                    .map(|parameter| Expr::fvar(parameter.id.clone()))
                    .collect();
                let new_current =
                    self.pack_well_founded_arguments(&new_domain, &current_arguments)?;
                let new_fix = self.well_founded_fix(
                    new_domain.clone(),
                    new_motive,
                    new_measure_fn.value,
                    &measure.relation,
                )?;
                let fix_type = self.whnf(&new_fix.type_)?;
                let ExprNode::ForallE {
                    binder_type: functional_type,
                    ..
                } = fix_type.node()
                else {
                    return Ok(None);
                };
                let functional_type = self.whnf(functional_type)?;
                let ExprNode::ForallE { body, .. } = functional_type.node() else {
                    return Ok(None);
                };
                let at_major = self.substitute(body, &new_current.value)?;
                let at_major = self.whnf(&at_major)?;
                let ExprNode::ForallE {
                    binder_type: new_continuation_type,
                    ..
                } = at_major.node()
                else {
                    return Ok(None);
                };
                let new_cont_name = self.fresh_name()?;
                let new_cont_id = FVarId(new_cont_name.clone());
                self.txn.lctx.add_param(
                    new_cont_id.clone(),
                    new_cont_name,
                    new_continuation_type.clone(),
                    BinderInfo::Default,
                );
                let new_continuation = self
                    .txn
                    .lctx
                    .find(&new_cont_id)
                    .expect("inserted repacked well-founded continuation")
                    .clone();
                self.txn.lctx.add_param(
                    marker.clone(),
                    Name::anonymous(),
                    reference_type,
                    BinderInfo::Default,
                );
                let new_lctx = self.txn.lctx.clone();
                let new_cont_whnf = self.whnf(&new_continuation.type_)?;
                let ExprNode::ForallE {
                    body: cont_body, ..
                } = new_cont_whnf.node()
                else {
                    return Ok(None);
                };
                let mut repack_map: HashMap<MVarId, RepackCallTarget> =
                    HashMap::with_capacity(obligations.len());
                let mut new_obligations = Vec::with_capacity(obligations.len());
                let mut projected_calls = HashSet::new();
                for ob in obligations {
                    self.tick()?;
                    let mut new_proof_lctx = LocalContext::new();
                    for decl in ob.goal.lctx.decls() {
                        if decl.id == old_continuation.id {
                            tactics::eliminate::add_local(&mut new_proof_lctx, &new_continuation);
                        } else {
                            tactics::eliminate::add_local(&mut new_proof_lctx, decl);
                        }
                    }
                    self.txn.lctx = new_proof_lctx.clone();
                    let mut next_args = Vec::with_capacity(actual_varying.len());
                    for &idx in actual_varying {
                        self.tick()?;
                        next_args.push(self.instantiate(&ob.arguments[idx])?);
                    }
                    // Dropping fixed arguments can also merge calls. Let the
                    // ordinary cache decide scope visibility and sharing on
                    // replay rather than guessing from a proof target alone.
                    if !keep_fixed
                        && obligations.len() > 1
                        && !projected_calls.insert(next_args.clone())
                    {
                        return Ok(None);
                    }
                    let new_next = self
                        .pack_well_founded_arguments(&new_domain, &next_args)?
                        .value;
                    let at_next = self.substitute(cont_body, &new_next)?;
                    let at_next = self.whnf(&at_next)?;
                    let ExprNode::ForallE {
                        binder_type: new_raw_target,
                        ..
                    } = at_next.node()
                    else {
                        return Ok(None);
                    };
                    let new_raw_target = self.instantiate(new_raw_target)?;
                    let new_target = self.decreasing_target(&new_raw_target)?;
                    let new_captures: Vec<LocalDecl> = ob
                        .captures
                        .iter()
                        .map(|cap| {
                            if cap.id == old_continuation.id {
                                new_continuation.clone()
                            } else {
                                cap.clone()
                            }
                        })
                        .collect();
                    let new_closed_type =
                        self.close_decreasing_capture(new_target.clone(), &new_captures, false)?;
                    let new_goal_name = self.fresh_name()?;
                    let new_goal_id = MVarId(new_goal_name.clone());
                    self.txn.mvars.declare(
                        new_goal_id.clone(),
                        new_goal_name,
                        new_target.clone(),
                        new_proof_lctx.clone(),
                        MetavarKind::SyntheticOpaque,
                        0,
                        None,
                    );
                    let new_transport_name = self.fresh_name()?;
                    let new_transport = MVarId(new_transport_name.clone());
                    self.txn.mvars.declare(
                        new_transport.clone(),
                        new_transport_name,
                        new_closed_type,
                        LocalContext::new(),
                        MetavarKind::SyntheticOpaque,
                        0,
                        None,
                    );
                    let non_let_capture_count = new_captures
                        .iter()
                        .filter(|cap| cap.value.is_none())
                        .count();
                    repack_map.insert(
                        ob.transport.clone(),
                        RepackCallTarget {
                            new_transport: new_transport.clone(),
                            non_let_capture_count,
                        },
                    );
                    new_obligations.push(Obligation {
                        goal: tactics::ProofGoal {
                            id: new_goal_id,
                            target: new_target,
                            lctx: new_proof_lctx,
                            introduced: Vec::new(),
                            no_implicit_lambda: false,
                        },
                        raw_target: new_raw_target,
                        transport: new_transport,
                        captures: new_captures,
                        arguments: ob.arguments.clone(),
                        mutual_callee: None,
                    });
                }
                let Some(new_value) = rewrite_well_founded_repack_calls(
                    self,
                    value,
                    &old_continuation.id,
                    &new_cont_id,
                    &new_domain,
                    old_varying.len(),
                    &selected_positions,
                    &repack_map,
                )?
                else {
                    return Ok(None);
                };
                // Calls were collected in each decreasing goal's local context.
                // A branch binder may already be abstracted in the enclosing
                // body. Splicing its original free variable back in would let it
                // escape. Re-elaborate from the saved telescope in that case.
                if self.elimination_reads(&new_value)?.iter().any(|id| {
                    id == marker || id == &old_continuation.id || new_lctx.find(id).is_none()
                }) {
                    return Ok(None);
                }
                let remaining_mvars = self.txn.mvars.collect_mvars(&new_value);
                if obligations
                    .iter()
                    .any(|ob| remaining_mvars.contains(&ob.transport))
                {
                    return Ok(None);
                }
                Ok(Some((
                    RepackedWellFounded {
                        varying_parameters: new_varying_parameters,
                        fix: new_fix,
                        current: new_current,
                        continuation: new_continuation,
                        value: new_value,
                        obligations: new_obligations,
                    },
                    new_lctx,
                )))
            })();
        match attempt {
            Ok(Some((repacked, new_lctx))) => {
                self.txn.lctx = new_lctx;
                if let Some(state) = self.well_founded.as_mut() {
                    state.varying = actual_varying.to_vec();
                    state.fixed = parameters
                        .iter()
                        .enumerate()
                        .filter(|(index, _)| !actual_varying.contains(index))
                        .map(|(index, parameter)| (index, parameter.clone()))
                        .collect();
                    state.continuation = repacked.continuation.clone();
                    state.goals = repacked.obligations.clone();
                }
                Ok(Some(repacked))
            }
            Ok(None) => {
                self.txn.lctx = lctx_before;
                Ok(None)
            }
            Err(err) => {
                self.txn.lctx = lctx_before;
                Err(err)
            }
        }
    }

    /// Compile the recursion's body rather than its logical accessibility
    /// fixpoint, as `addAndCompilePartialRec` does at the pin. The already
    /// elaborated body uses `rec packed proof`; replace that typed continuation
    /// with a direct recursive call which ignores only its proof argument.
    /// Existing packing preserves dependent and interspersed fixed arguments.
    /// No executable equation for `WellFounded.fix` is needed or fabricated.
    fn well_founded_executable_factory(
        &mut self,
        name: &Name,
        parameters: &[LocalDecl],
        varying: &[LocalDecl],
        continuation: &LocalDecl,
        body: Typed,
    ) -> Result<Executable, NatDefinitionElabError> {
        let state = self
            .well_founded
            .as_ref()
            .ok_or_else(|| failure(SourceInferenceError::Scope))?;
        let reference = state.reference.clone();
        let marker = state.marker.clone();
        let mut recursive = reference.clone();
        for parameter in parameters {
            let type_ = self.instantiate(&parameter.type_)?;
            recursive = self.match_apply(
                recursive,
                Typed {
                    value: Expr::fvar(parameter.id.clone()),
                    type_,
                },
            )?;
        }
        let unary = self.uncurry_well_founded_value(varying, recursive)?;
        let saved = self.txn.lctx.clone();
        let callback = (|| {
            let type_ = self.whnf(&continuation.type_)?;
            let ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } = type_.node()
            else {
                return Err(failure(SourceInferenceError::ExpectedFunction));
            };
            let id = FVarId(self.fresh_name()?);
            self.txn.lctx.add_param(
                id.clone(),
                binder_name.clone(),
                binder_type.clone(),
                *binder_info,
            );
            let packed = Expr::fvar(id.clone());
            let at_packed = self.substitute(body, &packed)?;
            let at_packed = self.whnf(&at_packed)?;
            let ExprNode::ForallE {
                binder_name: proof_name,
                binder_type: proof_type,
                binder_info: proof_info,
                ..
            } = at_packed.node()
            else {
                return Err(failure(SourceInferenceError::ExpectedFunction));
            };
            let call = self.match_apply(
                unary,
                Typed {
                    value: packed,
                    type_: binder_type.clone(),
                },
            )?;
            let call_template = if !call.value.has_loose_bvars() {
                Some(
                    call.value
                        .abstract_fvar(&id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?,
                )
            } else {
                None
            };
            let value = Expr::lam(
                proof_name.clone(),
                proof_type.clone(),
                call.value,
                *proof_info,
            );
            let type_ = Expr::forall_e(
                proof_name.clone(),
                proof_type.clone(),
                call.type_,
                *proof_info,
            );
            Ok((
                Typed {
                    value: Expr::lam(
                        binder_name.clone(),
                        binder_type.clone(),
                        value
                            .abstract_fvar(&id, 0)
                            .map_err(|_| failure(SourceInferenceError::Scope))?,
                        *binder_info,
                    ),
                    type_: Expr::forall_e(
                        binder_name.clone(),
                        binder_type.clone(),
                        type_
                            .abstract_fvar(&id, 0)
                            .map_err(|_| failure(SourceInferenceError::Scope))?,
                        *binder_info,
                    ),
                },
                call_template,
            ))
        })();
        self.txn.lctx = saved;
        let (callback, call_template) = callback?;
        self.constrain_type(&callback.type_, &continuation.type_)?;
        let mut factory = Typed {
            value: self.replace_well_founded_continuation(
                &body.value,
                &continuation.id,
                call_template.as_ref(),
                &callback.value,
            )?,
            type_: self.replace_well_founded_continuation(
                &body.type_,
                &continuation.id,
                call_template.as_ref(),
                &callback.value,
            )?,
        };
        // These are exactly the header and source-written lambda parameters;
        // a function-valued result is never eta-expanded for compilation.
        for parameter in parameters.iter().rev() {
            self.tick()?;
            let domain = self.instantiate(&parameter.type_)?;
            factory.value = Expr::lam(
                parameter.user_name.clone(),
                domain.clone(),
                factory
                    .value
                    .abstract_fvar(&parameter.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                parameter.binder_info,
            );
            factory.type_ = Expr::forall_e(
                parameter.user_name.clone(),
                domain,
                factory
                    .type_
                    .abstract_fvar(&parameter.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                parameter.binder_info,
            );
        }
        let domain = self.instantiate(&reference.type_)?;
        factory = Typed {
            value: Expr::lam(
                Name::anonymous(),
                domain.clone(),
                factory
                    .value
                    .abstract_fvar(&marker, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                BinderInfo::Default,
            ),
            type_: Expr::forall_e(
                Name::anonymous(),
                domain,
                factory
                    .type_
                    .abstract_fvar(&marker, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                BinderInfo::Default,
            ),
        };
        Ok(Executable {
            name: name.clone(),
            factory,
            captures: Vec::new(),
            unfolded: Vec::new(),
        })
    }

    /// Replace the well-founded continuation `rec` with the executable recursive call,
    /// beta-reducing `rec packed proof` directly to `unary packed` so dead termination
    /// proofs (including `decreasing_by sorry`) never enter `<f>._unsafe_rec`.
    fn replace_well_founded_continuation(
        &mut self,
        root: &Expr,
        continuation_id: &FVarId,
        call_template: Option<&Expr>,
        callback: &Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        enum Step {
            Visit(Expr),
            FinishCall,
            FinishApp,
            FinishLam(Name, BinderInfo),
            FinishForall(Name, BinderInfo),
            FinishLet(Name, bool),
            FinishMData(KVMap),
            FinishProj(Name, u64),
        }
        let mut work = vec![Step::Visit(root.clone())];
        let mut values: Vec<Expr> = Vec::new();
        while let Some(step) = work.pop() {
            self.tick()?;
            match step {
                Step::Visit(expr) => {
                    if !expr.has_fvar() {
                        values.push(expr);
                        continue;
                    }
                    if call_template.is_some()
                        && let ExprNode::App { f, .. } = expr.node()
                        && let ExprNode::App { f: head, a: packed } = f.node()
                        && matches!(head.node(), ExprNode::FVar { id } if id == continuation_id)
                    {
                        work.push(Step::FinishCall);
                        work.push(Step::Visit(packed.clone()));
                        continue;
                    }
                    match expr.node() {
                        ExprNode::FVar { id } if id == continuation_id => {
                            values.push(callback.clone());
                        }
                        ExprNode::App { f, a } => {
                            work.push(Step::FinishApp);
                            work.push(Step::Visit(a.clone()));
                            work.push(Step::Visit(f.clone()));
                        }
                        ExprNode::Lam {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        } => {
                            work.push(Step::FinishLam(binder_name.clone(), *binder_info));
                            work.push(Step::Visit(body.clone()));
                            work.push(Step::Visit(binder_type.clone()));
                        }
                        ExprNode::ForallE {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        } => {
                            work.push(Step::FinishForall(binder_name.clone(), *binder_info));
                            work.push(Step::Visit(body.clone()));
                            work.push(Step::Visit(binder_type.clone()));
                        }
                        ExprNode::LetE {
                            decl_name,
                            type_,
                            value,
                            body,
                            non_dep,
                        } => {
                            work.push(Step::FinishLet(decl_name.clone(), *non_dep));
                            work.push(Step::Visit(body.clone()));
                            work.push(Step::Visit(value.clone()));
                            work.push(Step::Visit(type_.clone()));
                        }
                        ExprNode::MData { data, expr: inner } => {
                            work.push(Step::FinishMData(data.clone()));
                            work.push(Step::Visit(inner.clone()));
                        }
                        ExprNode::Proj {
                            struct_name,
                            idx,
                            expr: inner,
                        } => {
                            work.push(Step::FinishProj(struct_name.clone(), *idx));
                            work.push(Step::Visit(inner.clone()));
                        }
                        _ => values.push(expr),
                    }
                }
                Step::FinishCall => {
                    let packed = values
                        .pop()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    let template =
                        call_template.ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    let replaced = template
                        .subst_loose(0, std::slice::from_ref(&packed))
                        .map_err(|_| failure(SourceInferenceError::Scope))?;
                    values.push(replaced);
                }
                Step::FinishApp => {
                    let a = values
                        .pop()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    let f = values
                        .pop()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    values.push(Expr::app(f, a));
                }
                Step::FinishLam(name, info) => {
                    let body = values
                        .pop()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    let ty = values
                        .pop()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    values.push(Expr::lam(name, ty, body, info));
                }
                Step::FinishForall(name, info) => {
                    let body = values
                        .pop()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    let ty = values
                        .pop()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    values.push(Expr::forall_e(name, ty, body, info));
                }
                Step::FinishLet(name, non_dep) => {
                    let body = values
                        .pop()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    let val = values
                        .pop()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    let ty = values
                        .pop()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    values.push(Expr::let_e(name, ty, val, body, non_dep));
                }
                Step::FinishMData(data) => {
                    let inner = values
                        .pop()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    values.push(Expr::mdata(data, inner));
                }
                Step::FinishProj(struct_name, idx) => {
                    let inner = values
                        .pop()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    values.push(Expr::proj(struct_name, idx, inner));
                }
            }
        }
        values
            .pop()
            .ok_or_else(|| failure(SourceInferenceError::Scope))
    }

    /// Close an executable candidate over the owner's exact public telescope.
    /// A recursive reference becomes only this candidate's own `_unsafe_rec`
    /// name; the safe logical definition never mentions a Partial constant.
    pub(in crate::source) fn close_well_founded_executable(
        &mut self,
        definition: &DefinitionVal,
    ) -> Result<Option<DefinitionVal>, NatDefinitionElabError> {
        let Some(executable) = self.well_founded_executable.clone() else {
            return Ok(None);
        };
        self.close_executable(executable, definition).map(Some)
    }

    /// The `_unsafe_rec` companion of `definition`, from its own compiler body.
    pub(in crate::source) fn close_executable(
        &mut self,
        executable: Executable,
        definition: &DefinitionVal,
    ) -> Result<DefinitionVal, NatDefinitionElabError> {
        if executable.name != definition.base.name {
            return Err(failure(SourceInferenceError::Scope));
        }
        let name = Name::str(definition.base.name.clone(), "_unsafe_rec");
        if self.txn.env.contains(&name) {
            return Err(NatDefinitionElabError::UnexpectedSyntax {
                expected: "a fresh well-founded executable companion name",
            });
        }
        let factory = self.finish(executable.factory)?;
        let ExprNode::Lam { body, .. } = factory.value.node() else {
            return Err(failure(SourceInferenceError::Scope));
        };
        let mut reference = Expr::const_(
            name.clone(),
            definition
                .base
                .level_params
                .iter()
                .cloned()
                .map(Level::param)
                .collect(),
        );
        for capture in &executable.captures {
            self.tick()?;
            reference = Expr::app(reference, Expr::fvar(capture.id.clone()));
        }
        let mut value = self.substitute(body, &reference)?;
        for capture in executable.captures.iter().rev() {
            self.tick()?;
            value = Expr::lam(
                capture.user_name.clone(),
                self.instantiate(&capture.type_)?,
                value
                    .abstract_fvar(&capture.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                capture.binder_info,
            );
        }
        if value.has_fvar() || value.has_loose_bvars() || value.has_expr_mvar() {
            return Err(failure(SourceInferenceError::Scope));
        }
        Ok(DefinitionVal {
            base: ConstantVal {
                name: name.clone(),
                ..definition.base.clone()
            },
            value,
            hints: ReducibilityHints::Opaque,
            safety: fln_env::constants::DefinitionSafety::Partial,
            all: vec![name],
        })
    }

    /// Try the default lexicographic/arithmetic tactic without running `simp`
    /// first. When omega is unavailable (e.g. `Init.WFComputable` without
    /// `Init.Omega`) or the goal needs `simp` (e.g. `SizeOf` lemmas), roll back
    /// cleanly while retaining spent work and immutable environment caches so
    /// the caller falls through to the full `automatic_decreasing_proof`.
    pub(in crate::source) fn try_direct_decreasing_proof(
        &mut self,
        goal: &tactics::ProofGoal,
    ) -> Result<bool, NatDefinitionElabError> {
        let snapshot = self.clone();
        let target = self.instantiate(&goal.target)?;
        let (head, _) = operators::spine(&target);
        let syntax = match head.node() {
            ExprNode::Const { name, .. }
                if name == &Name::from_components(["Nat", "lt"])
                    || name == &Name::from_components(["Nat", "le"])
                    || name == &Name::from_components(["LT", "lt"])
                    || name == &Name::from_components(["LE", "le"])
                    || name == &Name::from_components(["GT", "gt"])
                    || name == &Name::from_components(["GE", "ge"]) =>
            {
                direct_scalar_decreasing_proof()
            }
            ExprNode::Const { name, .. } if name == &Name::from_components(["Prod", "Lex"]) => {
                direct_prod_decreasing_proof()
            }
            _ => direct_decreasing_proof(),
        };
        let closed_goal = self.txn.mvars.len() > 1
            && !target.has_expr_mvar()
            && !target.has_level_mvar()
            && goal.lctx.decls().iter().all(|local| {
                !local.type_.has_expr_mvar()
                    && !local.type_.has_level_mvar()
                    && local
                        .value
                        .as_ref()
                        .is_none_or(|v| !v.has_expr_mvar() && !v.has_level_mvar())
            });
        let result = (|| -> Result<Option<Expr>, NatDefinitionElabError> {
            let mut active_goal = goal.clone();
            active_goal.target = target;
            if closed_goal {
                let next_unify_local = self.txn.mvars.unify_locals();
                self.txn.mvars = MetavarStore::default();
                self.txn.mvars.advance_unify_locals(next_unify_local);
                self.txn.universes = UniverseStore::default();
                self.equations.clear();
                self.stalled_flush = None;
                self.instance_goals.clear();
                self.pending_synth_holes.clear();
                self.instance_origins.clear();
                self.bound_metavars.clear();
                self.postponed_eliminators.clear();
                self.postponed_fields.clear();
                self.postponed_coercions.clear();
                self.postponed_substs.clear();
                self.postponed_application_errors.clear();
                self.txn.mvars.declare(
                    active_goal.id.clone(),
                    active_goal.id.0.clone(),
                    active_goal.target.clone(),
                    active_goal.lctx.clone(),
                    MetavarKind::SyntheticOpaque,
                    0,
                    None,
                );
            }
            let state = self.start_decreasing_proof(syntax, vec![active_goal])?;
            self.run_decreasing_proof(syntax, state)?;
            if closed_goal {
                let proof = self.instantiate(&Expr::mvar(goal.id.clone()))?;
                if proof.has_expr_mvar() || proof.has_level_mvar() {
                    return Ok(None);
                }
                Ok(Some(proof))
            } else {
                Ok(Some(Expr::mvar(goal.id.clone())))
            }
        })();
        if !closed_goal && matches!(result, Ok(Some(_))) {
            self.txn.lctx = snapshot.txn.lctx;
            return Ok(true);
        }
        let spent = self.txn.budget.heartbeats_consumed;
        let next_unify_local = self.txn.mvars.unify_locals();
        let model_cache = self.txn.nat_sub_model_cache.clone();
        let registry_cache = self.registry_cache.clone();
        let alias_cache = self.alias_cache.clone();
        let protected_cache = self.protected_cache.clone();
        let auxiliary_cache = self.auxiliary_cache.clone();
        let deprecation_cache = self.deprecation_cache.clone();
        let simp_key_cache = self.simp_key_cache.clone();
        *self = snapshot;
        self.txn.budget.heartbeats_consumed = spent;
        self.txn.mvars.advance_unify_locals(next_unify_local);
        self.txn.nat_sub_model_cache = model_cache;
        self.registry_cache = registry_cache;
        self.txn.registry_cache = self.registry_cache.clone();
        self.alias_cache = alias_cache;
        self.protected_cache = protected_cache;
        self.auxiliary_cache = auxiliary_cache;
        self.deprecation_cache = deprecation_cache;
        self.simp_key_cache = simp_key_cache;
        match result {
            Ok(Some(proof)) => {
                // `closed_goal` branch: assign the kernel-validated closed proof
                // back into the parent transaction's metavar store.
                self.txn
                    .mvars
                    .assign(
                        goal.id.clone(),
                        proof,
                        AssignmentJustification::Tactic {
                            tactic_name: Name::from_components(["decreasing_tactic"]),
                        },
                    )
                    .map_err(|_| failure(SourceInferenceError::Scope))?;
                Ok(true)
            }
            Ok(None) => Ok(false),
            Err(problem)
                if tactics::backtrack::recoverable(&problem)
                    || matches!(
                        problem,
                        NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                            tactics::TacticError::ArithmeticUnsupported
                        ))
                    ) =>
            {
                Ok(false)
            }
            Err(problem) => Err(problem),
        }
    }

    /// Run the selected decreasing proof: a supplied script once, on every
    /// obligation in order; the default tactic once per obligation.
    fn prove_decreasing_goals_inner(
        &mut self,
        prepared: &Syntax,
        goals: Vec<tactics::ProofGoal>,
        supplied: bool,
    ) -> Result<(), NatDefinitionElabError> {
        if supplied {
            // The user's final script sees all obligations in the
            // original order, after inference has selected a measure.
            let state = self.start_decreasing_proof(prepared, goals)?;
            self.run_decreasing_proof(prepared, state)?;
        } else {
            for goal in goals {
                self.tick()?;
                if self
                    .well_founded
                    .as_ref()
                    .is_some_and(|state| state.mutual.is_none())
                    && self.try_fast_decreasing_sub(&goal)?
                {
                    continue;
                }
                if self.try_direct_decreasing_proof(&goal)? {
                    continue;
                }
                let state = self.start_decreasing_proof(prepared, vec![goal])?;
                self.run_decreasing_proof(prepared, state)?;
            }
        }
        Ok(())
    }

    fn prove_decreasing_goals(
        &mut self,
        prepared: &Syntax,
        goals: Vec<tactics::ProofGoal>,
        supplied: bool,
    ) -> Result<(), NatDefinitionElabError> {
        // Final cleanup has already inspected the raw InvImage.
        // Only now expose measure operands and local let values.
        let goals = self.normalize_decreasing_goals(goals)?;
        if !goals.is_empty()
            && !self.private_auxiliary_declarations
            && self.private_decl_world.is_some()
            && self.allow_auxiliary_declarations
            && (self.aux_names.is_some() || self.diagnostic_declaration.is_some())
        {
            // Termination proofs are `Prop`-valued: inside an `@[expose] public`
            // recursive definition in a `module` file, Lean 4 exits exporting mode
            // so privately imported tactics/lemmas (such as `import Init.Omega`)
            // can prove decreasing obligations, and abstracts each proof behind a
            // private auxiliary theorem with a public `Axiom` interface.
            let private_state = self.enter_private_proof_tactic(None)?;
            let mut priv_goals = Vec::with_capacity(goals.len());
            for goal in &goals {
                self.tick()?;
                let name = self.fresh_name()?;
                let id = MVarId(name.clone());
                self.txn.mvars.declare(
                    id.clone(),
                    name,
                    goal.target.clone(),
                    goal.lctx.clone(),
                    MetavarKind::SyntheticOpaque,
                    0,
                    None,
                );
                priv_goals.push(tactics::ProofGoal {
                    id,
                    target: goal.target.clone(),
                    lctx: goal.lctx.clone(),
                    introduced: Vec::new(),
                    no_implicit_lambda: goal.no_implicit_lambda,
                });
            }
            let solve_result =
                (|| -> Result<Vec<(LocalContext, Typed)>, NatDefinitionElabError> {
                    self.prove_decreasing_goals_inner(prepared, priv_goals.clone(), supplied)?;
                    let mut proofs = Vec::with_capacity(goals.len());
                    for (orig_goal, priv_goal) in goals.iter().zip(&priv_goals) {
                        self.tick()?;
                        let value = self.instantiate(&Expr::mvar(priv_goal.id.clone()))?;
                        let type_ = self.instantiate(&orig_goal.target)?;
                        proofs.push((orig_goal.lctx.clone(), Typed { value, type_ }));
                    }
                    Ok(proofs)
                })();
            let proofs = match solve_result {
                Ok(proofs) => proofs,
                Err(problem) => {
                    self.abort_private_decl(private_state);
                    return Err(problem);
                }
            };
            let wrapped = self.finish_private_proof_batch(private_state, proofs)?;
            for (orig_goal, term) in goals.into_iter().zip(wrapped) {
                self.txn
                    .mvars
                    .assign(
                        orig_goal.id,
                        term.value,
                        AssignmentJustification::Tactic {
                            tactic_name: Name::from_components(["decreasing_tactic"]),
                        },
                    )
                    .map_err(|_| failure(SourceInferenceError::Scope))?;
            }
            return Ok(());
        }
        self.prove_decreasing_goals_inner(prepared, goals, supplied)
    }

    /// Each proved goal, closed over its call's captures, solves the call's
    /// transported proof hole.
    fn assign_decreasing_transports(
        &mut self,
        obligations: Vec<Obligation>,
    ) -> Result<(), NatDefinitionElabError> {
        for obligation in obligations {
            self.tick()?;
            let proof = self.instantiate(&Expr::mvar(obligation.goal.id))?;
            self.require_resolved_terms(std::slice::from_ref(&proof))?;
            let closed = self.close_decreasing_capture(proof, &obligation.captures, true)?;
            self.txn
                .mvars
                .assign(
                    obligation.transport,
                    closed,
                    AssignmentJustification::UserGiven,
                )
                .map_err(|_| failure(SourceInferenceError::Scope))?;
        }
        Ok(())
    }

    /// GuessLex's singleton shortcut counts every SizeOf and complex measure.
    /// Prove that precondition only for one varying Nat, with positive Nat
    /// comparisons whose left sides are fixed and right sides are parameters.
    /// Other contexts conservatively require per-call inference. Inspect the
    /// original call contexts: cleanup may discard a fixed-parameter comparison
    /// that still contributes a complex measure to the pin's candidate set.
    fn single_direct_measure(
        &mut self,
        parameters: &[LocalDecl],
        varying: &[usize],
        obligations: &[Obligation],
    ) -> Result<bool, NatDefinitionElabError> {
        if varying.len() != 1 {
            return Ok(false);
        }
        let original: HashSet<_> = parameters
            .iter()
            .map(|parameter| parameter.id.clone())
            .collect();
        let varying = &parameters[varying[0]].id;
        let saved = self.txn.lctx.clone();
        let result = (|| {
            for obligation in obligations {
                let goal = &obligation.goal;
                self.txn.lctx = goal.lctx.clone();
                for local in goal.lctx.decls() {
                    self.tick()?;
                    let Some(sort) = self.known_type(&local.type_)? else {
                        return Ok(false);
                    };
                    let sort = self.whnf(&sort)?;
                    if !matches!(sort.node(), ExprNode::Sort { level } if level == &Level::zero()) {
                        continue;
                    }
                    let type_ = self.instantiate(&local.type_)?;
                    let (head, arguments) = operators::spine(&type_);
                    let ExprNode::Const { name, .. } = head.node() else {
                        return Ok(false);
                    };
                    let (left, right) = if (name == &Name::from_components(["Nat", "lt"])
                        || name == &Name::from_components(["Nat", "le"]))
                        && arguments.len() == 2
                    {
                        (&arguments[0], &arguments[1])
                    } else if (name == &Name::from_components(["LT", "lt"])
                        || name == &Name::from_components(["LE", "le"]))
                        && arguments.len() == 4
                    {
                        let domain = self.reduce_source_head(
                            &arguments[0],
                            UnificationTransparency::Abbreviations,
                            true,
                        )?;
                        if !matches!(domain.node(), ExprNode::Const { name, levels }
                            if name == &Name::from_components(["Nat"]) && levels.is_empty())
                        {
                            return Ok(false);
                        }
                        (&arguments[2], &arguments[3])
                    } else {
                        return Ok(false);
                    };
                    let ExprNode::FVar { id } = right.node() else {
                        return Ok(false);
                    };
                    let reads = self.elimination_reads(left)?;
                    if !original.contains(id)
                        || reads.contains(varying)
                        || !reads.is_subset(&original)
                    {
                        return Ok(false);
                    }
                }
            }
            Ok(true)
        })();
        self.txn.lctx = saved;
        result
    }

    /// GuessLex's `evalRecCall` at one call: the comparison `target` (`a < b` before
    /// cleanup) holds by conversion (`=`), or by the supplied/default proof strictly (`<`)
    /// or weakly (`≤`). The inner error, the strict probe's, means the measure may increase.
    fn classify_call(
        &mut self,
        proof: &Syntax,
        goal: &tactics::ProofGoal,
        target: &Expr,
        default: bool,
    ) -> Result<Result<CallRelation, NatDefinitionElabError>, NatDefinitionElabError> {
        let mutual = self
            .well_founded
            .as_ref()
            .is_some_and(|state| state.mutual.is_some());
        self.classify_call_with_weak(proof, goal, target, default, mutual)
    }

    fn classify_call_with_weak(
        &mut self,
        proof: &Syntax,
        goal: &tactics::ProofGoal,
        target: &Expr,
        default: bool,
        mutual: bool,
    ) -> Result<Result<CallRelation, NatDefinitionElabError>, NatDefinitionElabError> {
        let mut trial = self.clone();
        trial.txn.lctx = goal.lctx.clone();
        // BasicMeasure.beta has already removed the argument pack before
        // the pin creates this comparison. Keep user let identities until
        // cleanup, but remove our equivalent beta/iota/projection redexes.
        let target = trial.reduce_decreasing_comparison(target, false);
        self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        self.txn.nat_sub_model_cache = trial.txn.nat_sub_model_cache.clone();
        let target = target?;
        let (head, arguments) = operators::spine(&target);
        let operands = match head.node() {
            ExprNode::Const { name, .. }
                if name == &Name::from_components(["Nat", "lt"]) && arguments.len() == 2 =>
            {
                &arguments[..]
            }
            ExprNode::Const { name, .. }
                if name == &Name::from_components(["LT", "lt"])
                    && arguments.len() == 4
                    && arguments[0] == Expr::const_(Name::from_components(["Nat"]), Vec::new())
                    && arguments[1]
                        == Expr::const_(Name::from_components(["instLTNat"]), Vec::new()) =>
            {
                &arguments[2..]
            }
            _ => return Err(failure(SourceInferenceError::Scope)),
        };
        let equal = trial.well_founded_default_conversion(&operands[0], &operands[1]);
        self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        // Repeated call comparisons deliberately roll back term assignments,
        // but the completed immutable model check is still valid and paid for.
        self.txn.nat_sub_model_cache = trial.txn.nat_sub_model_cache;
        if equal? {
            return Ok(Ok(CallRelation::Eq));
        }
        let problem = match self.probe_inferred_goal(proof, goal, target, default) {
            Ok(()) => return Ok(Ok(CallRelation::Lt)),
            Err(problem) if !tactics::backtrack::recoverable(&problem) => return Err(problem),
            Err(problem) => problem,
        };
        // Mutual inference keeps its existing proof spelling and cost. Its
        // candidate search is separate from the single-function matrix here.
        let weak_relation = if mutual {
            Expr::const_(Name::from_components(["Nat", "le"]), Vec::new())
        } else {
            inferred_nat_relation(false)
        };
        let le = Expr::app(
            Expr::app(weak_relation, operands[0].clone()),
            operands[1].clone(),
        );
        match self.probe_inferred_goal(proof, goal, le, default) {
            Ok(()) => Ok(Ok(CallRelation::Le)),
            Err(stopped) if !tactics::backtrack::recoverable(&stopped) => Err(stopped),
            Err(_) => Ok(Err(problem)),
        }
    }

    /// The pin tries equality, then the supplied/default proof for < and <=.
    /// A candidate with some strict and some weak calls is an earlier viable
    /// lexicographic prefix. Do not silently skip it for a later Nat measure.
    /// The relations are per call, in call order.
    fn check_inferred_measure(
        &mut self,
        proof: &Syntax,
        goals: &[tactics::ProofGoal],
        default: bool,
    ) -> Result<(MeasureProbe, Vec<CallRelation>), NatDefinitionElabError> {
        let mut row = Vec::new();
        for goal in goals {
            self.tick()?;
            match self.classify_call(proof, goal, &goal.target, default)? {
                Ok(relation) => row.push(relation),
                Err(problem) => return Ok((MeasureProbe::Unusable(problem), row)),
            }
        }
        let strict = row
            .iter()
            .filter(|relation| **relation == CallRelation::Lt)
            .count();
        let probe = if strict == row.len() {
            MeasureProbe::Strict
        } else if strict > 0 {
            MeasureProbe::Lexicographic
        } else {
            MeasureProbe::Unusable(error(RecursionError::WellFoundedMeasureSearchFailed))
        };
        Ok((probe, row))
    }

    /// GuessLex's `solve`: finish a selected direct prefix, or finish searching the
    /// direct and complex measures in one collected body. Keep telescope order before
    /// the derived measures' call/context order. Each coordinate decreases some remaining
    /// call and increases none; its cached entry uses that call's actual argument pack.
    fn solve_lexicographic(
        &mut self,
        proof: &Syntax,
        (goals, obligations): (&[tactics::ProofGoal], &[Obligation]),
        (parameters, direct_measures): (&[LocalDecl], &[usize]),
        varying: &[usize],
        initial: InitialMeasure<'_>,
    ) -> Result<Option<Vec<Typed>>, NatDefinitionElabError> {
        let (first, row, selected) = match initial {
            InitialMeasure::Prefix { index, row } => (index, row, true),
            InitialMeasure::Row { index, row } => (index, row, false),
        };
        if goals.len() != obligations.len()
            || row.len() > goals.len()
            || (selected && row.len() != goals.len())
        {
            return Err(failure(SourceInferenceError::Scope));
        }
        let mut packed = Vec::new();
        for obligation in obligations {
            self.tick()?;
            let raw_target = self.instantiate(&obligation.raw_target)?;
            let (_, _, next, current) = self.decreasing_relation_parts(&raw_target)?;
            packed.push((next, current));
        }
        let varying_parameters: Vec<_> = varying
            .iter()
            .map(|index| parameters[*index].clone())
            .collect();
        let direct = |index: usize| Typed {
            value: Expr::fvar(parameters[index].id.clone()),
            type_: parameters[index].type_.clone(),
        };
        let mut order = if selected {
            vec![direct(first)]
        } else {
            Vec::new()
        };
        let mut remaining: Vec<usize> = (0..goals.len())
            .filter(|&call| !selected || row[call] != CallRelation::Lt)
            .collect();
        // A direct candidate unusable on all calls can become usable after a complex
        // prefix removes the calls where it grows, so retain it for later coordinates.
        let mut unused: Vec<MatrixMeasure> = Vec::new();
        for index in varying
            .iter()
            .copied()
            .filter(|&index| !selected || index != first)
        {
            self.tick()?;
            let sized = (!direct_measures.contains(&index)).then_some(index);
            let measure = match sized {
                None => direct(index),
                Some(_) => match self.size_measure(&parameters[index])? {
                    Some(size) => size,
                    // A `sizeOf` that computes to a literal compares nothing.
                    None => continue,
                },
            };
            let mut calls = std::collections::BTreeMap::new();
            if !selected && index == first {
                for (call, &relation) in row.iter().enumerate() {
                    self.tick()?;
                    calls.insert(call, CachedRelation::Known(relation));
                }
                // A complete row can be unusable because it never decreases
                // strictly. Only a partial row stopped at a `no_idea` entry.
                if row.len() < goals.len() {
                    calls.insert(row.len(), CachedRelation::Unknown);
                }
            }
            unused.push(MatrixMeasure {
                measure,
                sized,
                body: None,
                calls,
            });
        }
        unused.extend(
            self.complex_nat_measures(obligations, parameters, varying)?
                .into_iter()
                .map(|measure| MatrixMeasure {
                    measure,
                    sized: None,
                    body: None,
                    calls: std::collections::BTreeMap::new(),
                }),
        );
        while !remaining.is_empty() {
            let mut chosen = None;
            'measures: for (slot, candidate) in unused.iter_mut().enumerate() {
                self.tick()?;
                let mut decreased = Vec::new();
                for &call in &remaining {
                    self.tick()?;
                    let classification = if let Some(&classification) = candidate.calls.get(&call) {
                        classification
                    } else {
                        if candidate.body.is_none() {
                            let measure = self.uncurry_well_founded_value(
                                &varying_parameters,
                                candidate.measure.clone(),
                            )?;
                            let measure = self.whnf(&measure.value)?;
                            let ExprNode::Lam { body, .. } = measure.node() else {
                                return Err(failure(SourceInferenceError::ExpectedFunction));
                            };
                            candidate.body = Some(body.clone());
                        }
                        let body = candidate.body.as_ref().expect("prepared measure body");
                        let (next, current) = &packed[call];
                        let target = Expr::app(
                            Expr::app(inferred_nat_relation(true), self.substitute(body, next)?),
                            self.substitute(body, current)?,
                        );
                        let classification =
                            match self.classify_call(proof, &goals[call], &target, true)? {
                                Ok(relation) => CachedRelation::Known(relation),
                                Err(_) => CachedRelation::Unknown,
                            };
                        candidate.calls.insert(call, classification);
                        classification
                    };
                    match classification {
                        CachedRelation::Known(CallRelation::Lt) => decreased.push(call),
                        CachedRelation::Known(CallRelation::Eq | CallRelation::Le) => {}
                        CachedRelation::Unknown => continue 'measures,
                    }
                }
                if !decreased.is_empty() {
                    chosen = Some((slot, decreased));
                    break;
                }
            }
            let Some((slot, decreased)) = chosen else {
                return Ok(None);
            };
            let chosen = unused.remove(slot);
            order.push(match chosen.sized {
                Some(index)
                    if self.may_omit_size_of(&parameters[index], &varying_parameters)? =>
                {
                    direct(index)
                }
                _ => chosen.measure,
            });
            remaining.retain(|call| !decreased.contains(call));
        }
        Ok(Some(order))
    }

    /// GuessLex's `simpleMeasures` at one parameter: `sizeOf x`, or `None` when the selected
    /// instance computes a literal (a proposition's or a type's does).
    pub(super) fn size_measure(
        &mut self,
        parameter: &LocalDecl,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        let target = self
            .well_founded_application(&["SizeOf"], [parameter.type_.clone()])?
            .value;
        let dictionary = self
            .coercion_instance(target)?
            .ok_or_else(|| failure(SourceInferenceError::InstanceSynthesisRequired(None)))?;
        let size = self
            .well_founded_application(
                &["SizeOf", "sizeOf"],
                [
                    parameter.type_.clone(),
                    dictionary,
                    Expr::fvar(parameter.id.clone()),
                ],
            )?
            .value;
        let size = self.instantiate(&size)?;
        self.require_resolved_terms(std::slice::from_ref(&size))?;
        // The pin tests whnfD, not syntactic occurrence of the parameter.
        let reduced = self.reduce_source_head(&size, UnificationTransparency::Default, true)?;
        Ok(
            (!matches!(reduced.node(), ExprNode::Lit { .. })).then(|| Typed {
                value: size,
                type_: Expr::const_(Name::from_components(["Nat"]), Vec::new()),
            }),
        )
    }

    /// GuessLex's `mayOmitSizeOf`: the relation may be given the parameter itself when its
    /// type does not depend on the varying ones and its own relation is that of `sizeOf`.
    fn may_omit_size_of(
        &mut self,
        parameter: &LocalDecl,
        varying: &[LocalDecl],
    ) -> Result<bool, NatDefinitionElabError> {
        let reads = self.elimination_reads(&parameter.type_)?;
        if varying.iter().any(|local| reads.contains(&local.id)) {
            return Ok(false);
        }
        let mut trial = self.clone();
        let result = (|| {
            let type_ = parameter.type_.clone();
            let mut dictionaries = Vec::new();
            for class in ["WellFoundedRelation", "SizeOf"] {
                let target = trial
                    .well_founded_application(&[class], [type_.clone()])?
                    .value;
                let Some(dictionary) = trial.coercion_instance(target)? else {
                    return Ok(false);
                };
                dictionaries.push(dictionary);
            }
            let size = dictionaries.pop().expect("SizeOf dictionary");
            let actual = dictionaries.pop().expect("WellFoundedRelation dictionary");
            let expected = trial
                .well_founded_application(&["sizeOfWFRel"], [type_, size])?
                .value;
            trial.well_founded_default_conversion(&actual, &expected)
        })();
        self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        self.txn.nat_sub_model_cache = trial.txn.nat_sub_model_cache;
        match result {
            Err(problem) if tactics::backtrack::recoverable(&problem) => Ok(false),
            result => result,
        }
    }

    /// The pin's `complexMeasures`: a Nat comparison in a recursive call's original
    /// context contributes `larger - smaller`, or only `larger` when the smaller side
    /// is fixed. A candidate may read only the definition's parameters, never a branch
    /// proof, let or refined pattern variable. Negation swaps the comparison's sides.
    fn complex_nat_measures(
        &mut self,
        obligations: &[Obligation],
        parameters: &[LocalDecl],
        varying: &[usize],
    ) -> Result<Vec<Typed>, NatDefinitionElabError> {
        let mut original: HashSet<_> = parameters.iter().map(|local| local.id.clone()).collect();
        // A section variable or captured local is a fixed parameter of the closed function.
        let markers = self
            .well_founded
            .as_ref()
            .map(State::markers)
            .unwrap_or_default();
        for obligation in obligations {
            for local in obligation.goal.lctx.decls() {
                self.tick()?;
                if parameters.first().is_some_and(|first| first.id == local.id) {
                    break;
                }
                if local.value.is_none() && !markers.contains(&local.id) {
                    original.insert(local.id.clone());
                }
            }
        }
        let varying_ids: HashSet<_> = varying
            .iter()
            .map(|index| parameters[*index].id.clone())
            .collect();
        let varying_parameters: Vec<_> = varying
            .iter()
            .map(|index| parameters[*index].clone())
            .collect();
        let saved = self.txn.lctx.clone();
        let result = (|| {
            let nat = Expr::const_(Name::from_components(["Nat"]), Vec::new());
            let domain = self.well_founded_domain(&varying_parameters)?;
            let original_arguments: Vec<_> = varying_parameters
                .iter()
                .map(|local| Expr::fvar(local.id.clone()))
                .collect();
            let original_pack = self
                .pack_well_founded_arguments(&domain, &original_arguments)?
                .value;
            let mut measures: Vec<Typed> = Vec::new();
            for obligation in obligations {
                self.tick()?;
                self.txn.lctx = obligation.goal.lctx.clone();
                if parameters
                    .iter()
                    .any(|parameter| self.txn.lctx.find(&parameter.id).is_none())
                {
                    continue;
                }
                let raw_target = self.instantiate(&obligation.raw_target)?;
                let (_, _, _, current) = self.decreasing_relation_parts(&raw_target)?;
                // A matcher can retain a name while refining its actual caller argument.
                // Require the original pack too, matching the pin's all-isFVar condition.
                if self.reduce_decreasing_operand(&current, false)?
                    != self.reduce_decreasing_operand(&original_pack, false)?
                {
                    continue;
                }
                for local in obligation.goal.lctx.decls() {
                    self.tick()?;
                    let mut type_ = self.instantiate(&local.type_)?;
                    let mut reversed = false;
                    let comparison = loop {
                        self.tick()?;
                        let (head, arguments) = operators::spine(&type_);
                        let ExprNode::Const { name, .. } = head.node() else {
                            break None;
                        };
                        if name == &Name::from_components(["Not"]) && arguments.len() == 1 {
                            reversed = !reversed;
                            type_ = arguments[0].clone();
                            continue;
                        }
                        if arguments.len() != 4 {
                            break None;
                        }
                        let direction = if name == &Name::from_components(["LT", "lt"])
                            || name == &Name::from_components(["LE", "le"])
                        {
                            false
                        } else if name == &Name::from_components(["GT", "gt"])
                            || name == &Name::from_components(["GE", "ge"])
                        {
                            true
                        } else {
                            break None;
                        };
                        let domain = self.reduce_source_head(
                            &arguments[0],
                            UnificationTransparency::Abbreviations,
                            true,
                        )?;
                        if domain != nat {
                            break None;
                        }
                        let pair = if direction ^ reversed {
                            (arguments[3].clone(), arguments[2].clone())
                        } else {
                            (arguments[2].clone(), arguments[3].clone())
                        };
                        break Some(pair);
                    };
                    let Some((smaller, larger)) = comparison else {
                        continue;
                    };
                    let smaller_reads = self.elimination_reads(&smaller)?;
                    if !smaller_reads.is_subset(&original)
                        || !self.elimination_reads(&larger)?.is_subset(&original)
                        || smaller.has_expr_mvar()
                        || larger.has_expr_mvar()
                        || smaller.has_level_mvar()
                        || larger.has_level_mvar()
                    {
                        continue;
                    }
                    let body = if smaller_reads.is_disjoint(&varying_ids) {
                        larger
                    } else {
                        // `Lean.mkNatSub` retains the standard notation spine. Omega
                        // reifies that spine; a primitive `Nat.sub` is an opaque atom
                        // at the pin and must not be made arithmetic by this search.
                        let dictionary = Expr::app(
                            Expr::app(
                                Expr::const_(
                                    Name::from_components(["instHSub"]),
                                    vec![Level::zero()],
                                ),
                                nat.clone(),
                            ),
                            Expr::const_(Name::from_components(["instSubNat"]), Vec::new()),
                        );
                        let mut difference = Expr::const_(
                            Name::from_components(["HSub", "hSub"]),
                            vec![Level::zero(); 3],
                        );
                        for argument in [
                            nat.clone(),
                            nat.clone(),
                            nat.clone(),
                            dictionary,
                            larger,
                            smaller,
                        ] {
                            self.tick()?;
                            difference = Expr::app(difference, argument);
                        }
                        difference
                    };
                    if matches!(body.node(), ExprNode::FVar { .. }) {
                        continue;
                    }
                    // Comparison is a private probe: duplicate elimination must not leave
                    // semantic assignments behind, and it never refunds spent work.
                    let mut duplicate = false;
                    for prior in &measures {
                        self.tick()?;
                        let mut trial = self.clone();
                        let equal = trial.well_founded_default_conversion(&prior.value, &body);
                        self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
                        self.txn.nat_sub_model_cache = trial.txn.nat_sub_model_cache;
                        if equal? {
                            duplicate = true;
                            break;
                        }
                    }
                    if !duplicate {
                        measures.push(Typed {
                            value: body,
                            type_: nat.clone(),
                        });
                    }
                }
            }
            Ok(measures)
        })();
        self.txn.lctx = saved;
        result
    }

    /// Whether GuessLex's `complexMeasures` could add a measure: some call's context has a
    /// comparison `e₁ < e₂` (or `≤`, `>`, `≥`, negated) whose `e₂ - e₁`, or `e₂` for an
    /// `e₁` free of varying parameters, is not a bare parameter. An over-approximation:
    /// the pin also requires a Nat comparison over the parameters only.
    fn complex_measure_possible(
        &mut self,
        goals: &[tactics::ProofGoal],
        parameters: &[LocalDecl],
        varying: &[usize],
    ) -> Result<bool, NatDefinitionElabError> {
        let varying: HashSet<_> = varying
            .iter()
            .map(|index| parameters[*index].id.clone())
            .collect();
        for goal in goals {
            for local in goal.lctx.decls() {
                self.tick()?;
                let mut type_ = self.instantiate(&local.type_)?;
                loop {
                    let (head, arguments) = operators::spine(&type_);
                    let ExprNode::Const { name, .. } = head.node() else {
                        break;
                    };
                    if name == &Name::from_components(["Not"]) && arguments.len() == 1 {
                        type_ = arguments[0].clone();
                        continue;
                    }
                    let (smaller, larger) = if arguments.len() != 4 {
                        break;
                    } else if name == &Name::from_components(["LT", "lt"])
                        || name == &Name::from_components(["LE", "le"])
                    {
                        (&arguments[2], &arguments[3])
                    } else if name == &Name::from_components(["GT", "gt"])
                        || name == &Name::from_components(["GE", "ge"])
                    {
                        (&arguments[3], &arguments[2])
                    } else {
                        break;
                    };
                    let (smaller, larger) = (smaller.clone(), larger.clone());
                    let constant = !self
                        .elimination_reads(&smaller)?
                        .iter()
                        .any(|id| varying.contains(id));
                    if !constant || !matches!(larger.node(), ExprNode::FVar { .. }) {
                        return Ok(true);
                    }
                    break;
                }
            }
        }
        Ok(false)
    }

    /// GuessLex cleans a direct Nat comparison, not the later packed InvImage.
    /// Fresh goals prevent a <= probe from retyping the existing < metavariable.
    /// Every probe restores all semantic state while retaining spent work.
    fn probe_inferred_goal(
        &mut self,
        proof: &Syntax,
        goal: &tactics::ProofGoal,
        target: Expr,
        default: bool,
    ) -> Result<(), NatDefinitionElabError> {
        let snapshot = self.clone();
        let mut entered_private = false;
        let result = (|| {
            let locals = self.clean_decreasing_context(&goal.lctx, &target)?;
            self.txn.lctx = locals.clone();
            let target = self.reduce_decreasing_comparison(&target, true)?;
            entered_private = self.enter_private_probe_world()?;
            // A closed GuessLex comparison cannot read any metavariable from
            // the enclosing mutual capture. Isolate it from those dead stores
            // so speculative tactic trials do not clone hundreds of unrelated
            // metavariables on every simp rule attempt.
            let closed_probe = !target.has_expr_mvar()
                && !target.has_level_mvar()
                && locals.decls().iter().all(|local| {
                    !local.type_.has_expr_mvar()
                        && !local.type_.has_level_mvar()
                        && local
                            .value
                            .as_ref()
                            .is_none_or(|v| !v.has_expr_mvar() && !v.has_level_mvar())
                });
            if closed_probe {
                let next_unify_local = self.txn.mvars.unify_locals();
                self.txn.mvars = MetavarStore::default();
                self.txn.mvars.advance_unify_locals(next_unify_local);
                self.txn.universes = UniverseStore::default();
                self.equations.clear();
                self.stalled_flush = None;
                self.instance_goals.clear();
                self.pending_synth_holes.clear();
                self.instance_origins.clear();
                self.bound_metavars.clear();
                self.postponed_eliminators.clear();
                self.postponed_fields.clear();
                self.postponed_coercions.clear();
                self.postponed_substs.clear();
                self.postponed_application_errors.clear();
            }
            let name = self.fresh_name()?;
            let id = MVarId(name.clone());
            self.txn.mvars.declare(
                id.clone(),
                name,
                target.clone(),
                locals.clone(),
                MetavarKind::SyntheticOpaque,
                0,
                None,
            );
            let fresh = tactics::ProofGoal {
                id,
                target,
                lctx: locals,
                introduced: Vec::new(),
                no_implicit_lambda: false,
            };
            if default
                && (self.try_fast_decreasing_sub(&fresh)?
                    || self.try_direct_decreasing_proof(&fresh)?)
            {
                return Ok(());
            }
            let state = self.start_decreasing_proof(proof, vec![fresh])?;
            self.run_decreasing_proof(proof, state).map(|_| ())
        })();
        let spent = self.txn.budget.heartbeats_consumed;
        let model_cache = self.txn.nat_sub_model_cache.clone();
        let registry_cache = self.registry_cache.clone();
        let alias_cache = self.alias_cache.clone();
        let protected_cache = self.protected_cache.clone();
        let auxiliary_cache = self.auxiliary_cache.clone();
        let deprecation_cache = self.deprecation_cache.clone();
        let simp_key_cache = self.simp_key_cache.clone();
        *self = snapshot;
        self.txn.budget.heartbeats_consumed = spent;
        if !entered_private {
            self.txn.nat_sub_model_cache = model_cache;
            self.registry_cache = registry_cache;
            self.alias_cache = alias_cache;
            self.protected_cache = protected_cache;
            self.auxiliary_cache = auxiliary_cache;
            self.deprecation_cache = deprecation_cache;
            self.simp_key_cache = simp_key_cache;
        }
        result
    }

    /// Expose the checked argument-pack redexes without unfolding ordinary
    /// arithmetic definitions. Inference retains local let identities until
    /// cleanup; the subsequent clean_wf stage can unfold their head values.
    fn reduce_decreasing_comparison(
        &mut self,
        target: &Expr,
        zeta_delta: bool,
    ) -> Result<Expr, NatDefinitionElabError> {
        let (head, arguments) = operators::spine(target);
        let Some((current, prefix)) = arguments.split_last() else {
            return Err(failure(SourceInferenceError::Scope));
        };
        let Some((smaller, relation_arguments)) = prefix.split_last() else {
            return Err(failure(SourceInferenceError::Scope));
        };
        let mut relation = head;
        for argument in relation_arguments {
            self.tick()?;
            relation = Expr::app(relation, argument.clone());
        }
        if zeta_delta {
            relation = self.clean_decreasing_relation(&relation)?;
        }
        let smaller = self.reduce_decreasing_operand(smaller, zeta_delta)?;
        let current = self.reduce_decreasing_operand(current, zeta_delta)?;
        Ok(Expr::app(Expr::app(relation, smaller), current))
    }

    fn reduce_decreasing_operand(
        &mut self,
        operand: &Expr,
        clean: bool,
    ) -> Result<Expr, NatDefinitionElabError> {
        let mut value = self.reduce_source_head(operand, UnificationTransparency::None, clean)?;
        // The pin's simp-based clean_wf reduces ordinary structure projections
        // only when their receiver exposes a constructor. This comes after
        // cleanup: inference's beta reduction must retain source dependencies.
        if clean {
            while let Some(field) = self.clean_decreasing_projection(&value)? {
                value = self.reduce_source_head(&field, UnificationTransparency::None, true)?;
            }
        }
        Ok(value)
    }

    /// A generated, reducible non-class field on an actual constructor. Keep
    /// stuck projections in their original spelling, so e.g. Prod.fst p remains
    /// the same arithmetic atom in the goal and an existing hypothesis.
    fn clean_decreasing_projection(
        &mut self,
        value: &Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        self.tick()?;
        let (head, arguments) = operators::spine(value);
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(None);
        };
        let Some(ConstantInfo::Defn(definition)) = self.txn.env.find(name).cloned() else {
            return Ok(None);
        };
        if definition.safety != DefinitionSafety::Safe
            || definition.base.level_params.len() != levels.len()
        {
            return Ok(None);
        }
        let reducible = crate::reducibility::table(&self.txn.env)
            .map_err(|problem| {
                failure(SourceInferenceError::Unification(Box::new(
                    UnificationError::Reducibility(problem),
                )))
            })?
            .get(name)
            .map_or(definition.hints == ReducibilityHints::Abbrev, |status| {
                status == crate::reducibility::Reducibility::Reducible
            });
        if !reducible {
            return Ok(None);
        }
        let mut body = &definition.value;
        let mut binders = 0usize;
        let mut receiver = BinderInfo::Default;
        while let ExprNode::Lam {
            body: next,
            binder_info,
            ..
        } = body.node()
        {
            self.tick()?;
            binders = binders
                .checked_add(1)
                .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?;
            receiver = *binder_info;
            body = next;
        }
        let ExprNode::Proj {
            struct_name,
            idx,
            expr,
        } = body.node()
        else {
            return Ok(None);
        };
        if receiver != BinderInfo::Default || !matches!(expr.node(), ExprNode::BVar { idx: 0 }) {
            return Ok(None);
        }
        let env = self.txn.env.clone();
        let Some(ConstantInfo::Induct(family)) = env.find(struct_name) else {
            return Ok(None);
        };
        let Ok(parameters) = usize::try_from(family.num_params) else {
            return Ok(None);
        };
        if family.is_unsafe
            || family.num_indices != 0
            || family.ctors.len() != 1
            || parameters.checked_add(1) != Some(binders)
            || arguments.len() < binders
            || definition.base.level_params != family.base.level_params
        {
            return Ok(None);
        }
        let Some(ConstantInfo::Ctor(constructor)) = env.find(&family.ctors[0]) else {
            return Ok(None);
        };
        if constructor.is_unsafe
            || &constructor.induct != struct_name
            || constructor.num_params != family.num_params
            || constructor.base.level_params != family.base.level_params
            || *idx >= u64::from(constructor.num_fields)
        {
            return Ok(None);
        }
        let mut field_type = &constructor.base.type_;
        for _ in 0..u64::from(family.num_params) + *idx {
            self.tick()?;
            let ExprNode::ForallE { body, .. } = field_type.node() else {
                return Ok(None);
            };
            field_type = body;
        }
        let ExprNode::ForallE { binder_name, .. } = field_type.node() else {
            return Ok(None);
        };
        if definition.base.name != struct_name.append_core(binder_name) {
            return Ok(None);
        }
        let receiver =
            self.reduce_source_head(&arguments[parameters], UnificationTransparency::None, true)?;
        let (constructor, mut fields) = operators::spine(&receiver);
        fields.reverse();
        let Some(mut field) =
            crate::records::constructor_field(&env, struct_name, *idx, &constructor, &fields)
        else {
            return Ok(None);
        };
        for argument in arguments.into_iter().skip(binders) {
            self.tick()?;
            field = Expr::app(field, argument);
        }
        Ok(Some(field))
    }

    /// Final goals retain the context selected from raw InvImage dependencies.
    /// Normalization changes only the displayed comparison; assignment checks
    /// and final admission still validate the original obligation and captures.
    fn normalize_decreasing_goals(
        &mut self,
        mut goals: Vec<tactics::ProofGoal>,
    ) -> Result<Vec<tactics::ProofGoal>, NatDefinitionElabError> {
        let saved = self.txn.lctx.clone();
        let result = (|| {
            for goal in &mut goals {
                self.tick()?;
                self.txn.lctx = goal.lctx.clone();
                goal.target = self.reduce_decreasing_comparison(&goal.target, true)?;
            }
            Ok(goals)
        })();
        self.txn.lctx = saved;
        result
    }

    /// GuessLex compares instances and tries reflexivity at default transparency.
    /// A conversion failure is a negative answer; internal/resource stops are not.
    fn well_founded_default_conversion(
        &mut self,
        left: &Expr,
        right: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        self.flush(false)?;
        let mut budget = UnificationBudget::new(self.kernel);
        budget.transparency = UnificationTransparency::Default;
        match self.txn.unify(left, right, budget) {
            Ok(report) => {
                assert!(report.awakened.is_empty(), "private source queue");
                Ok(true)
            }
            Err(UnificationError::Deferred(reason))
                if !matches!(
                    reason,
                    crate::constraint::unify::UnificationDeferred::InvalidLocalContext
                        | crate::constraint::unify::UnificationDeferred::UnknownMetavariable(_)
                ) =>
            {
                Ok(false)
            }
            Err(UnificationError::AssignmentCheck { outcome, .. })
                if matches!(*outcome, Outcome::Complete(Verdict::Rejected { .. })) =>
            {
                Ok(false)
            }
            Err(problem) => Err(failure(SourceInferenceError::Unification(Box::new(
                problem,
            )))),
        }
    }

    fn fixed_argument_conversion(
        &mut self,
        left: &Expr,
        right: &Expr,
        proof_irrelevance: bool,
    ) -> Result<bool, NatDefinitionElabError> {
        let mut budget = UnificationBudget::new(self.kernel);
        budget.proof_irrelevance = proof_irrelevance;
        match self.txn.unify(left, right, budget) {
            Ok(report) => {
                assert!(report.awakened.is_empty(), "private source queue");
                Ok(true)
            }
            Err(UnificationError::Deferred(_)) => Ok(false),
            Err(UnificationError::AssignmentCheck { outcome, .. })
                if matches!(
                    *outcome,
                    Outcome::Complete(fln_kernel::verdict::Verdict::Rejected { .. })
                ) =>
            {
                Ok(false)
            }
            Err(problem) => Err(failure(SourceInferenceError::Unification(Box::new(
                problem,
            )))),
        }
    }

    /// The pin retains unitlike eta even under `withoutProofIrrelevance`.
    /// The admitted family must have exactly one nullary constructor, and the
    /// actual parameterized types must still compare at reducible transparency.
    fn fixed_unitlike_argument(
        &mut self,
        argument: &Expr,
        parameter: &LocalDecl,
    ) -> Result<bool, NatDefinitionElabError> {
        let domain = self.reduce_source_head(
            &parameter.type_,
            UnificationTransparency::Abbreviations,
            true,
        )?;
        let (head, arguments) = operators::spine(&domain);
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(false);
        };
        self.tick()?;
        let Some(ConstantInfo::Induct(family)) = self.txn.env.find(name) else {
            return Ok(false);
        };
        if family.is_unsafe
            || family.is_rec
            || family.is_reflexive
            || family.num_indices != 0
            || family.num_nested != 0
            || family.all.len() != 1
            || family.all.first() != Some(name)
            || family.ctors.len() != 1
            || levels.len() != family.base.level_params.len()
            || u32::try_from(arguments.len()).ok() != Some(family.num_params)
        {
            return Ok(false);
        }
        let Some(ConstantInfo::Ctor(constructor)) = self.txn.env.find(&family.ctors[0]) else {
            return Ok(false);
        };
        if constructor.is_unsafe
            || constructor.cidx != 0
            || &constructor.induct != name
            || constructor.num_params != family.num_params
            || constructor.num_fields != 0
            || constructor.base.level_params != family.base.level_params
        {
            return Ok(false);
        }
        let type_ = self
            .known_type(argument)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        if self.fixed_argument_conversion(&domain, &type_, false)? {
            return Ok(true);
        }
        if self.fixed_argument_conversion(&domain, &type_, true)? {
            return Err(error(RecursionError::FixedArgumentConversionUnsupported));
        }
        Ok(false)
    }

    fn fixed_well_founded_argument(
        &mut self,
        argument: &Expr,
        parameter: &LocalDecl,
    ) -> Result<bool, NatDefinitionElabError> {
        self.flush(false)?;
        let argument =
            self.reduce_source_head(argument, UnificationTransparency::Abbreviations, true)?;
        let original = Expr::fvar(parameter.id.clone());
        if self.fixed_recursive_argument(&argument, parameter)?
            || self.fixed_argument_conversion(&original, &argument, false)?
            || self.fixed_unitlike_argument(&argument, parameter)?
        {
            return Ok(true);
        }
        // The pin has additional proof-field and implicit-proof-argument
        // rules even with direct proof irrelevance disabled. Until those
        // rungs are available, do not mistake a missing conversion for a
        // varying argument and expose extra locals to decreasing_by.
        if self.fixed_argument_conversion(&original, &argument, true)? {
            return Err(error(RecursionError::FixedArgumentConversionUnsupported));
        }
        Ok(false)
    }

    /// Single-function `FixedParams`: inspect the typed recursive arguments,
    /// then propagate variation through parameter-type dependencies. Analysis
    /// precedes decreasing tactics, so packing cannot change their local scope.
    fn well_founded_varying_parameters(
        &mut self,
        parameters: &[LocalDecl],
        obligations: &[Obligation],
    ) -> Result<Vec<usize>, NatDefinitionElabError> {
        let saved = self.txn.lctx.clone();
        let result = (|| {
            let mut varying = vec![false; parameters.len()];
            for obligation in obligations {
                self.txn.lctx = obligation.goal.lctx.clone();
                for (index, parameter) in parameters.iter().enumerate() {
                    self.tick()?;
                    if varying[index] {
                        continue;
                    }
                    varying[index] = !self
                        .fixed_well_founded_argument(&obligation.arguments[index], parameter)?;
                }
            }
            self.txn.lctx = saved.clone();
            let mut changed = true;
            while changed {
                changed = false;
                for (index, parameter) in parameters.iter().enumerate() {
                    self.tick()?;
                    if varying[index] {
                        continue;
                    }
                    let dependencies = self.elimination_reads(&parameter.type_)?;
                    if parameters.iter().enumerate().any(|(earlier, parameter)| {
                        varying[earlier] && dependencies.contains(&parameter.id)
                    }) {
                        varying[index] = true;
                        changed = true;
                    }
                }
            }
            Ok(varying
                .into_iter()
                .enumerate()
                .filter_map(|(index, changes)| changes.then_some(index))
                .collect())
        })();
        self.txn.lctx = saved;
        result
    }

    fn add_decreasing_dependencies(
        &mut self,
        locals: &LocalContext,
        used: &mut HashSet<FVarId>,
        roots: impl IntoIterator<Item = FVarId>,
    ) -> Result<(), NatDefinitionElabError> {
        let mut pending: Vec<_> = roots.into_iter().collect();
        while let Some(id) = pending.pop() {
            self.tick()?;
            if !used.insert(id.clone()) {
                continue;
            }
            let local = locals
                .find(&id)
                .ok_or_else(|| failure(SourceInferenceError::Scope))?;
            pending.extend(self.elimination_reads(&local.type_)?);
            if let Some(value) = &local.value {
                pending.extend(self.elimination_reads(value)?);
            }
        }
        Ok(())
    }

    /// `MVarId.cleanup` runs before `clean_wf`: preserve the raw relation's
    /// dependencies, then the propositions and let values depending on them.
    /// In particular, unrelated hypotheses are not proof-script parameters.
    fn clean_decreasing_context(
        &mut self,
        locals: &LocalContext,
        raw_target: &Expr,
    ) -> Result<LocalContext, NatDefinitionElabError> {
        let saved = self.txn.lctx.clone();
        self.txn.lctx = locals.clone();
        let result = (|| {
            let mut used = HashSet::new();
            let roots = self.elimination_reads(raw_target)?;
            self.add_decreasing_dependencies(locals, &mut used, roots)?;
            loop {
                let before = used.len();
                for local in locals.decls() {
                    self.tick()?;
                    if used.contains(&local.id) {
                        continue;
                    }
                    let mut retain = if let Some(value) = &local.value {
                        !self.elimination_reads(value)?.is_disjoint(&used)
                    } else {
                        false
                    };
                    if !retain && !self.elimination_reads(&local.type_)?.is_disjoint(&used) {
                        let type_type = self
                            .known_type(&local.type_)?
                            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
                        retain = matches!(
                            self.whnf(&type_type)?.node(),
                            // Reconstructed forall sorts retain raw imax
                            // levels. A quantified proof can still be Prop
                            // without its level being the literal Zero node.
                            ExprNode::Sort { level } if level.is_always_zero()
                        );
                    }
                    if retain {
                        self.add_decreasing_dependencies(
                            locals,
                            &mut used,
                            std::iter::once(local.id.clone()),
                        )?;
                    }
                }
                if used.len() == before {
                    break;
                }
            }
            let mut cleaned = LocalContext::new();
            for local in locals.decls() {
                self.tick()?;
                if used.contains(&local.id) {
                    tactics::eliminate::add_local(&mut cleaned, local);
                }
            }
            Ok(cleaned)
        })();
        self.txn.lctx = saved;
        result
    }

    /// Give the decreasing goals the context of the closed function. The pin proves
    /// termination after `MutualClosure` has abstracted the function over the section
    /// variables, and a local one over the locals, that its type and body read. A proof
    /// sees no others: a hypothesis the body never uses is out of reach of `omega` and of
    /// `decreasing_by`. A surrounding `let` keeps its value there only when the body is
    /// ill-typed without it (`mkClosureForAux`); those variables are returned.
    fn close_decreasing_goals(
        &mut self,
        outer: &LocalContext,
        parameters: &[LocalDecl],
        (value, type_): (&Expr, &Expr),
        measure: &Expr,
        obligations: &mut [Obligation],
    ) -> Result<Vec<LocalDecl>, NatDefinitionElabError> {
        let own: HashSet<_> = parameters.iter().map(|local| local.id.clone()).collect();
        let mut reads = self.reads_outside_transports(value, obligations)?;
        reads.extend(self.elimination_reads(type_)?);
        for local in parameters {
            reads.extend(self.elimination_reads(&local.type_)?);
        }
        let mut unfolded = Vec::new();
        // The variables that become parameters, each tested beside those already decided.
        let mut opaque = HashSet::new();
        for local in outer.decls().iter().rev() {
            self.tick()?;
            if own.contains(&local.id) || !reads.contains(&local.id) {
                continue;
            }
            reads.extend(self.elimination_reads(&local.type_)?);
            if let Some(initializer) = &local.value {
                opaque.insert(local.id.clone());
                if self.needs_let_values(&opaque, value, type_, obligations)? {
                    opaque.remove(&local.id);
                    reads.extend(self.elimination_reads(initializer)?);
                    unfolded.push(local.clone());
                }
            }
        }
        let hidden = |id: &FVarId| outer.contains(id) && !own.contains(id) && !reads.contains(id);
        for id in self.elimination_reads(measure)? {
            if hidden(&id)
                && let Some(local) = outer.find(&id)
            {
                return Err(failure(SourceInferenceError::UnknownConstantAt {
                    name: local.user_name.clone(),
                    offset: None,
                    note: None,
                }));
            }
        }
        for obligation in obligations {
            let mut visible = LocalContext::new();
            for local in obligation.goal.lctx.decls() {
                self.tick()?;
                if hidden(&local.id) {
                    continue;
                }
                let mut local = local.clone();
                if outer.contains(&local.id)
                    && !own.contains(&local.id)
                    && !unfolded.iter().any(|unfolded| unfolded.id == local.id)
                {
                    local.value = None;
                }
                tactics::eliminate::add_local(&mut visible, &local);
            }
            obligation.goal.lctx = visible;
        }
        Ok(unfolded)
    }

    /// The locals `root` reads, not counting what its decreasing proofs are offered: each
    /// one is still a hole applied to every local in its scope.
    fn reads_outside_transports(
        &mut self,
        root: &Expr,
        obligations: &[Obligation],
    ) -> Result<HashSet<FVarId>, NatDefinitionElabError> {
        let transports: HashSet<_> = obligations
            .iter()
            .map(|obligation| &obligation.transport)
            .collect();
        let mut found = HashSet::new();
        let mut visited = HashSet::new();
        let mut pending = vec![root];
        while let Some(expr) = pending.pop() {
            if !expr.has_fvar() || !visited.insert(expr.allocation_identity()) {
                continue;
            }
            self.tick()?;
            match expr.node() {
                ExprNode::FVar { id } => {
                    found.insert(id.clone());
                }
                ExprNode::App { f, a } => {
                    let mut head = f;
                    while let ExprNode::App { f, .. } = head.node() {
                        head = f;
                    }
                    if !matches!(head.node(), ExprNode::MVar { id } if transports.contains(id)) {
                        pending.extend([f, a]);
                    }
                }
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => pending.extend([binder_type, body]),
                ExprNode::LetE {
                    type_, value, body, ..
                } => pending.extend([type_, value, body]),
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => pending.push(expr),
                _ => {}
            }
        }
        Ok(found)
    }

    /// Whether `value : type_` is ill-typed once the `let` variables `opaque` lose their values.
    /// The pending decreasing proofs stand as axioms in this trial, which is discarded.
    fn needs_let_values(
        &mut self,
        opaque: &HashSet<FVarId>,
        value: &Expr,
        type_: &Expr,
        obligations: &[Obligation],
    ) -> Result<bool, NatDefinitionElabError> {
        let sorry_ax = Name::from_components(["sorryAx"]);
        if !self.txn.env.contains(&sorry_ax) {
            return Ok(false);
        }
        let mut trial = self.clone();
        for obligation in obligations {
            let assumed = Expr::app(
                Expr::app(
                    Expr::const_(sorry_ax.clone(), vec![Level::zero()]),
                    obligation.goal.target.clone(),
                ),
                Expr::const_(Name::from_components(["Bool", "false"]), Vec::new()),
            );
            let assumed = trial.close_decreasing_capture(assumed, &obligation.captures, true)?;
            trial
                .txn
                .mvars
                .assign(
                    obligation.transport.clone(),
                    assumed,
                    AssignmentJustification::UserGiven,
                )
                .map_err(|_| failure(SourceInferenceError::Scope))?;
        }
        let mut locals = LocalContext::new();
        for local in trial.txn.lctx.clone().decls() {
            let mut local = local.clone();
            if opaque.contains(&local.id) {
                local.value = None;
            }
            tactics::eliminate::add_local(&mut locals, &local);
        }
        trial.txn.lctx = locals;
        let checked = trial.substitution_motive_is_type_correct(value, type_);
        self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        Ok(!checked?)
    }

    /// Clean the surviving proof contexts before running the user's single
    /// script. Cache misses remain distinct call sites: the pin's raw targets
    /// also include `_recAppPos`, so equal bare relations do not justify merging
    /// them after a call has escaped its original local scope.
    fn prepare_decreasing_goals(
        &mut self,
        obligations: &[Obligation],
    ) -> Result<Vec<tactics::ProofGoal>, NatDefinitionElabError> {
        // A nested call's proof, in an argument of another call, is that call's own goal at the
        // pin (`mkDecreasingProof`'s metavariable), so proving the nested call first fills it in
        // the other goal. Here the call holds its obligation's transport applied to its captures,
        // which is assigned only once every goal is proved; the goal stands in for it. A capture
        // with a `let` value stays transported: the goal's proof could mention that local, which
        // the other goal's context need not have.
        let links: Vec<(Expr, Expr)> = obligations
            .iter()
            .filter(|obligation| {
                obligation
                    .captures
                    .iter()
                    .all(|local| local.value.is_none())
            })
            .map(|obligation| {
                let transported = obligation.captures.iter().fold(
                    Expr::mvar(obligation.transport.clone()),
                    |function, local| Expr::app(function, Expr::fvar(local.id.clone())),
                );
                (transported, Expr::mvar(obligation.goal.id.clone()))
            })
            .collect();
        let mut goals = Vec::new();
        for obligation in obligations {
            self.tick()?;
            let raw_target = self.instantiate(&obligation.raw_target)?;
            let mut goal = obligation.goal.clone();
            goal.target = self.instantiate(&goal.target)?;
            goal.target = self.link_nested_decreasing_proofs(&goal.target, &links)?;
            goal.lctx = self.clean_decreasing_context(&goal.lctx, &raw_target)?;
            goals.push(goal);
        }
        Ok(goals)
    }

    /// `target` with every exact copy of a transported proof in `links` replaced by its goal.
    fn link_nested_decreasing_proofs(
        &mut self,
        target: &Expr,
        links: &[(Expr, Expr)],
    ) -> Result<Expr, NatDefinitionElabError> {
        if links.is_empty() || !target.has_expr_mvar() {
            return Ok(target.clone());
        }
        let mut done: HashMap<usize, Expr> = HashMap::new();
        let mut work = vec![(target, false)];
        while let Some((term, exit)) = work.pop() {
            self.tick()?;
            let key = term.allocation_identity();
            if done.contains_key(&key) {
                continue;
            }
            if !term.has_expr_mvar() {
                done.insert(key, term.clone());
                continue;
            }
            if let Some((_, goal)) = links.iter().find(|(transported, _)| transported == term) {
                done.insert(key, goal.clone());
                continue;
            }
            let children: Vec<&Expr> = match term.node() {
                ExprNode::App { f, a } => vec![f, a],
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => vec![binder_type, body],
                ExprNode::LetE {
                    type_, value, body, ..
                } => vec![type_, value, body],
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => vec![expr],
                _ => Vec::new(),
            };
            if !exit {
                work.push((term, true));
                work.extend(children.into_iter().rev().map(|child| (child, false)));
                continue;
            }
            let child = |term: &Expr| done[&term.allocation_identity()].clone();
            let rebuilt = match term.node() {
                ExprNode::App { f, a } => Expr::app(child(f), child(a)),
                ExprNode::Lam {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } => Expr::lam(
                    binder_name.clone(),
                    child(binder_type),
                    child(body),
                    *binder_info,
                ),
                ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } => Expr::forall_e(
                    binder_name.clone(),
                    child(binder_type),
                    child(body),
                    *binder_info,
                ),
                ExprNode::LetE {
                    decl_name,
                    type_,
                    value,
                    body,
                    non_dep,
                } => Expr::let_e(
                    decl_name.clone(),
                    child(type_),
                    child(value),
                    child(body),
                    *non_dep,
                ),
                ExprNode::MData { data, expr } => Expr::mdata(data.clone(), child(expr)),
                ExprNode::Proj {
                    struct_name,
                    idx,
                    expr,
                } => Expr::proj(struct_name.clone(), *idx, child(expr)),
                _ => term.clone(),
            };
            done.insert(key, rebuilt);
        }
        Ok(done
            .remove(&target.allocation_identity())
            .expect("the rebuild finishes at the target"))
    }

    /// `clean_wf` exposes the measure at the actual branch input. Read it
    /// from the checked fixpoint continuation, so a match refines the current
    /// argument without rewriting unrelated captured source variables.
    fn decreasing_target(&mut self, raw_target: &Expr) -> Result<Expr, NatDefinitionElabError> {
        let (relation, measure, next, current) = self.decreasing_relation_parts(raw_target)?;
        let measure = self.whnf(&measure)?;
        let ExprNode::Lam { body, .. } = measure.node() else {
            return Err(failure(SourceInferenceError::ExpectedFunction));
        };
        let smaller = self.substitute(body, &next)?;
        let current = self.substitute(body, &current)?;
        Ok(Expr::app(Expr::app(relation, smaller), current))
    }

    /// Let values remain let values in both telescopes. Making an arbitrary
    /// parameter out of a source let would invalidate proofs that used its
    /// definitional equality. Parameters alone become explicit applications.
    fn close_decreasing_capture(
        &mut self,
        mut body: Expr,
        captures: &[LocalDecl],
        value: bool,
    ) -> Result<Expr, NatDefinitionElabError> {
        for local in captures.iter().rev() {
            self.tick()?;
            body = body
                .abstract_fvar(&local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            let type_ = self.instantiate(&local.type_)?;
            body = if let Some(initializer) = &local.value {
                Expr::let_e(
                    local.user_name.clone(),
                    type_,
                    self.instantiate(initializer)?,
                    body,
                    false,
                )
            } else if value {
                Expr::lam(local.user_name.clone(), type_, body, local.binder_info)
            } else {
                Expr::forall_e(local.user_name.clone(), type_, body, local.binder_info)
            };
        }
        Ok(body)
    }

    /// Lower only saturated applications. A bare self reference must remain
    /// visible to the final escape check, including in unused source values.
    pub(in crate::source) fn lower_well_founded_call(
        &mut self,
        value: &Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        if self.well_founded.is_none() || !value.has_fvar() {
            return Ok(value.clone());
        }
        let mut head = value;
        let mut arguments = Vec::new();
        while let ExprNode::App { f, a } = head.node() {
            self.tick()?;
            arguments.push(a.clone());
            head = f;
        }
        let ExprNode::FVar { id: head } = head.node() else {
            return Ok(value.clone());
        };
        let state = self.well_founded.as_ref().expect("active recursive call");
        // A mutual group's call names one member's entry: its arity, its own
        // varying suffix and its packed domain, injected into the shared PSum.
        let (marker, arity, mutual_callee) = match &state.mutual {
            Some(mutual) => match mutual.find(head) {
                Some(target) => (head.clone(), mutual.arity(target), Some(target)),
                None => return Ok(value.clone()),
            },
            None if head == &state.marker => (head.clone(), state.parameters.len(), None),
            None => return Ok(value.clone()),
        };
        if arguments.len() < arity {
            return Ok(value.clone());
        }
        let state = self.well_founded.as_ref().expect("active recursive call");
        if state.proving {
            return Err(error(RecursionError::RecursionInDecreasingProof));
        }
        // Do not copy the growing obligation list on each source application.
        // Only an actual saturated self call needs these small snapshots.
        let fixed = state.fixed.clone();
        let measure_captures = state.measure_captures.clone();
        let varying = match (&state.mutual, mutual_callee) {
            (Some(mutual), Some(target)) => mutual.varying(target),
            _ => state.varying.clone(),
        };
        let mutual = state.mutual.clone();
        let markers = state.markers();
        let proof_inaccessible = state.proof_inaccessible.clone();
        let enclosing_lets = state.enclosing_lets.clone();
        arguments.reverse();
        for (index, parameter) in &fixed {
            self.tick()?;
            if !self.fixed_well_founded_argument(&arguments[*index], parameter)? {
                if measure_captures.contains(index) {
                    return Err(error(
                        RecursionError::WellFoundedMeasureDependsOnVaryingParameter,
                    ));
                }
                return Err(error(RecursionError::ChangedParameter));
            }
        }
        // PackMutual preserves the original expression only for a unary
        // varying suffix after fixed parameters. All other encodings remove
        // fixed arguments before the complete-call cache sees the expression.
        // Validate those arguments above before a cache hit can discard them.
        let call = if keeps_fixed_call_arguments(&varying, arity) {
            self.instantiate(value)?
        } else {
            let mut call = Expr::fvar(marker.clone());
            for index in varying.iter().copied().chain(arity..arguments.len()) {
                self.tick()?;
                call = Expr::app(call, self.instantiate(&arguments[index])?);
            }
            call
        };
        // Reuse remains directional: the cached original scope's last local
        // must still be present. Sibling/expired contexts keep distinct goals.
        if let Some(cached) = self
            .well_founded
            .as_ref()
            .expect("active recursive call")
            .calls
            .get(&call)
            .cloned()
            && self.txn.lctx.find(&cached.scope).is_some()
            && self.well_founded_cached_scope(cached.branch_scope.as_ref())?
        {
            return Ok(cached.value);
        }
        let continuation = self
            .well_founded_continuation()
            .ok_or_else(|| failure(SourceInferenceError::Scope))?;
        let continuation_type = self.whnf(&continuation.type_)?;
        let ExprNode::ForallE {
            binder_type: domain,
            body,
            ..
        } = continuation_type.node()
        else {
            return Err(failure(SourceInferenceError::ExpectedFunction));
        };
        let mut next_arguments = Vec::new();
        for index in varying {
            self.tick()?;
            next_arguments.push(self.instantiate(&arguments[index])?);
        }
        let next = match (&mutual, mutual_callee) {
            (Some(mutual), Some(target)) => {
                let packed = self
                    .pack_well_founded_arguments(&mutual.domain(target), &next_arguments)?
                    .value;
                self.inject_mutual_argument(domain, target, mutual.len(), packed)?
            }
            _ => {
                self.pack_well_founded_arguments(domain, &next_arguments)?
                    .value
            }
        };
        let at_next = self.substitute(body, &next)?;
        let at_next = self.whnf(&at_next)?;
        let ExprNode::ForallE {
            binder_type: raw_target,
            ..
        } = at_next.node()
        else {
            return Err(failure(SourceInferenceError::ExpectedFunction));
        };
        let raw_target = self.instantiate(raw_target)?;
        let target = self.decreasing_target(&raw_target)?;
        // The pin cleans InvImage and its measure before presenting goals to
        // decreasing_by. The final continuation application still carries the
        // original fixpoint domain, so the kernel checks that conversion.
        let name = self.fresh_name()?;
        let id = MVarId(name.clone());
        self.txn.mvars.declare(
            id.clone(),
            name,
            target.clone(),
            self.txn.lctx.clone(),
            MetavarKind::SyntheticOpaque,
            0,
            None,
        );
        // The pin introduces arguments after the declaration colon as
        // inaccessible names in its decreasing goals. Termination aliases
        // name the measure's telescope only, not this later proof context.
        let mut proof_lctx = LocalContext::new();
        let locals = self.txn.lctx.decls().to_vec();
        let mut hidden = Vec::new();
        for local in &locals {
            self.tick()?;
            if self.is_matrix_hypothesis(local)
                && !local.user_name.is_anonymous()
                && !self
                    .well_founded
                    .as_ref()
                    .expect("active well-founded call")
                    .conditional_hypotheses
                    .contains(&local.user_name)
            {
                hidden.push(local.user_name.clone());
            }
            let mut local = local.clone();
            if proof_inaccessible.contains(&local.id)
                && !local.user_name.is_anonymous()
                && !local.user_name.has_macro_scopes()
            {
                local.user_name = self.fresh_inaccessible(&local.user_name)?;
            }
            tactics::eliminate::add_local(&mut proof_lctx, &local);
        }
        let goal = tactics::ProofGoal {
            id: id.clone(),
            target,
            lctx: proof_lctx,
            introduced: Vec::new(),
            no_implicit_lambda: false,
        };
        // Retain full captures even when proof-context cleanup later removes
        // an unrelated local. Let values can still depend on the hidden
        // continuation. The recursive marker is never captured and remains
        // subject to the ordinary escape check.
        let captures: Vec<_> = locals
            .into_iter()
            .filter(|local| !markers.contains(&local.id))
            .map(|mut local| {
                if enclosing_lets.contains(&local.id) {
                    local.value = None;
                }
                local
            })
            .collect();
        let closed_type = self.close_decreasing_capture(goal.target.clone(), &captures, false)?;
        let reads = self.elimination_reads(&closed_type)?;
        if markers.iter().any(|marker| reads.contains(marker)) {
            return Err(error(RecursionError::PartialApplication));
        }
        let transport_name = self.fresh_name()?;
        let transport = MVarId(transport_name.clone());
        self.txn.mvars.declare(
            transport.clone(),
            transport_name,
            closed_type,
            LocalContext::new(),
            MetavarKind::SyntheticOpaque,
            0,
            None,
        );
        let mut transported = Expr::mvar(transport.clone());
        for local in &captures {
            self.tick()?;
            if local.value.is_none() {
                transported = Expr::app(transported, Expr::fvar(local.id.clone()));
            }
        }
        let mut result = Expr::app(Expr::app(Expr::fvar(continuation.id), next), transported);
        let call_arguments = arguments[..arity].to_vec();
        for argument in arguments.into_iter().skip(arity) {
            self.tick()?;
            result = Expr::app(result, argument);
        }
        let scope = self
            .txn
            .lctx
            .decls()
            .last()
            .ok_or_else(|| failure(SourceInferenceError::Scope))?
            .id
            .clone();
        let active = self
            .well_founded
            .as_mut()
            .expect("active well-founded call");
        active.proof_hidden.extend(hidden);
        active.goals.push(Obligation {
            goal,
            raw_target,
            transport,
            captures,
            arguments: call_arguments,
            mutual_callee,
        });
        let branch_scope = active.branch_scopes.last().cloned();
        active.calls.insert(
            call,
            CachedCall {
                scope,
                branch_scope,
                value: result.clone(),
            },
        );
        Ok(result)
    }
}
