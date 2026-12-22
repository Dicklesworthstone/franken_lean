//! Writer for the Lean 4 NDJSON export format, version 3.1.0.
//!
//! This is the pinned `leanexport` program (`src/LeanExport/Basic.lean`) for a
//! table of declarations. Each requested declaration is written after
//! everything it depends on, so an independent checker such as `nanoda` can
//! read the result alone. For the same table and the same requested names,
//! every line after the first is byte for byte what the pinned program prints.
//! The first line names the producer, so it names `fln`. `mdata` is always
//! stripped, as the pin does without `--export-mdata`.
//!
//! The pin recurses once per term and per dependency. This writer keeps its own
//! stacks, so deep input spends budget instead of the thread's stack.

use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

use fln_core::expr::{BinderInfo, Expr, ExprNode, Literal, NatLit};
use fln_core::level::{Level, LevelView};
use fln_core::name::{LeafView, Name};
use fln_env::constants::{
    ConstantInfo, DefinitionSafety, InductiveVal, QuotKind, RecursorVal, ReducibilityHints,
};

/// The format version.
pub const LEAN4EXPORT_FORMAT_VERSION: &str = "3.1.0";

/// Limits for one export. Reaching one is an incomplete answer, never a
/// truncated file.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExportBudget {
    /// Term nodes and dependencies visited.
    pub max_steps: u64,
    pub max_output_bytes: usize,
}

impl Default for ExportBudget {
    fn default() -> Self {
        Self {
            max_steps: 4_000_000_000,
            max_output_bytes: 2 * 1024 * 1024 * 1024,
        }
    }
}

/// The pin's `--export-unsafe` and `--ignore-missing`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ExportOptions {
    pub unsafe_declarations: bool,
    pub ignore_missing: bool,
}

/// What one completed export wrote.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ExportStats {
    /// Declarations in the file, counting each constructor and recursor.
    pub declarations: usize,
    pub names: usize,
    pub levels: usize,
    pub exprs: usize,
    pub output_bytes: usize,
}

/// Why an export stopped. No text is returned in that case.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExportError {
    BudgetExhausted {
        resource: &'static str,
        limit: u64,
    },
    /// A requested declaration, or one it depends on, is not in the table.
    MissingDeclaration(Name),
    /// A free variable or metavariable: the declaration is not closed.
    OpenTerm(&'static str),
    /// A numeric name component above `u64::MAX`, whose value is not stored.
    OversizedNameNumber,
    /// Declarations that disagree about their kind, such as a constructor list
    /// naming a definition.
    Inconsistent(Name),
}

impl std::fmt::Display for ExportError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::BudgetExhausted { resource, limit } => {
                write!(f, "the export needs more than {limit} {resource}")
            }
            Self::MissingDeclaration(name) => write!(
                f,
                "declaration `{}` is needed but is not in the loaded modules",
                name.to_display_string()
            ),
            Self::OpenTerm(kind) => write!(f, "a declaration contains a {kind}"),
            Self::OversizedNameNumber => {
                f.write_str("a name has a numeric component above 2^64 - 1")
            }
            Self::Inconsistent(name) => write!(
                f,
                "`{}` is not the kind of declaration its block says it is",
                name.to_display_string()
            ),
        }
    }
}

impl std::error::Error for ExportError {}

/// The pin's `Name.isInternal`: some string component starts with `_`. An
/// export of whole modules leaves these out unless something depends on them.
pub fn is_internal(name: &Name) -> bool {
    let mut at = Some(name);
    while let Some(name) = at {
        if matches!(name.leaf_view(), LeafView::Str(text) if text.starts_with('_')) {
            return true;
        }
        at = name.parent_ref();
    }
    false
}

/// The Lean version and commit named in the file's first line.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LeanIdentity<'a> {
    pub version: &'a str,
    pub githash: &'a str,
}

/// Write `requested`, in order, each after everything it depends on.
pub fn export_lean4export<'a>(
    table: &'a HashMap<Name, ConstantInfo>,
    requested: impl IntoIterator<Item = &'a Name>,
    lean: LeanIdentity<'_>,
    options: ExportOptions,
    budget: ExportBudget,
) -> Result<(String, ExportStats), ExportError> {
    let mut recursors: HashMap<&Name, Vec<&RecursorVal>> = HashMap::new();
    for info in table.values() {
        if let ConstantInfo::Rec(value) = info {
            for inductive in &value.all {
                recursors.entry(inductive).or_default().push(value);
            }
        }
    }
    for block in recursors.values_mut() {
        // The pin keeps these in a `NameSet`.
        block.sort_by(|a, b| a.base.name.quick_cmp(&b.base.name));
    }
    let mut writer = Writer {
        table,
        recursors,
        options,
        budget,
        steps: 0,
        out: String::new(),
        names: HashMap::from([(Name::anonymous(), 0)]),
        levels: HashMap::from([(Level::zero(), 0)]),
        shapes: HashMap::new(),
        printed: Vec::new(),
        exprs: 0,
        visited: HashSet::new(),
        declarations: 0,
    };
    writer.metadata(lean);
    for name in requested {
        writer.constant(name)?;
    }
    let stats = ExportStats {
        declarations: writer.declarations,
        names: writer.names.len() - 1,
        levels: writer.levels.len() - 1,
        exprs: writer.exprs,
        output_bytes: writer.out.len(),
    };
    Ok((writer.out, stats))
}

/// A term with its subterms replaced by their numbers. Two terms get the same
/// number exactly when the pin's table treats them as equal: binder names,
/// binder kinds, `mdata` and the `have` flag do not count.
#[derive(PartialEq, Eq, Hash)]
enum Shape<'a> {
    BVar(u32),
    Sort(&'a Level),
    Const(&'a Name, &'a [Level]),
    App(u32, u32),
    Lam(u32, u32),
    ForallE(u32, u32),
    LetE(u32, u32, u32),
    Lit(&'a Literal),
    Proj(&'a Name, u64, u32),
}

const NOT_PRINTED: u32 = u32::MAX;

enum Task<'a> {
    /// Write this declaration unless it is already written.
    Visit(&'a Name),
    /// Its dependencies are done: write the declaration itself.
    Write(&'a ConstantInfo),
    /// Members of a block count as written before their dependencies are.
    Mark(&'a Name),
    WriteInductive(Block<'a>),
    WriteQuotients,
}

struct Block<'a> {
    types: Vec<&'a InductiveVal>,
    recursors: Vec<&'a RecursorVal>,
}

struct Writer<'a> {
    table: &'a HashMap<Name, ConstantInfo>,
    recursors: HashMap<&'a Name, Vec<&'a RecursorVal>>,
    options: ExportOptions,
    budget: ExportBudget,
    steps: u64,
    out: String,
    names: HashMap<Name, u32>,
    levels: HashMap<Level, u32>,
    shapes: HashMap<Shape<'a>, u32>,
    /// The number each shape has in the file, or [`NOT_PRINTED`].
    printed: Vec<u32>,
    exprs: usize,
    visited: HashSet<&'a Name>,
    declarations: usize,
}

/// Follow `mdata` wrappers to the term they annotate.
fn bare(mut expr: &Expr) -> &Expr {
    while let ExprNode::MData { expr: inner, .. } = expr.node() {
        expr = inner;
    }
    expr
}

impl<'a> Writer<'a> {
    fn step(&mut self) -> Result<(), ExportError> {
        self.steps += 1;
        if self.steps > self.budget.max_steps {
            return Err(ExportError::BudgetExhausted {
                resource: "steps",
                limit: self.budget.max_steps,
            });
        }
        Ok(())
    }

    fn end_line(&mut self) -> Result<(), ExportError> {
        self.out.push('\n');
        if self.out.len() > self.budget.max_output_bytes {
            return Err(ExportError::BudgetExhausted {
                resource: "output bytes",
                limit: self.budget.max_output_bytes as u64,
            });
        }
        Ok(())
    }

    fn metadata(&mut self, lean: LeanIdentity<'_>) {
        let version = LEAN4EXPORT_FORMAT_VERSION;
        let _ = write!(
            self.out,
            "{{\"meta\":{{\"exporter\":{{\"name\":\"fln\",\"version\":\"{}\"}},\
             \"format\":{{\"version\":\"{version}\"}},\"lean\":{{\"githash\":",
            env!("CARGO_PKG_VERSION")
        );
        json_string(&mut self.out, lean.githash);
        self.out.push_str(",\"version\":");
        json_string(&mut self.out, lean.version);
        self.out.push_str("}}}\n");
    }

    fn name(&mut self, name: &Name) -> Result<u32, ExportError> {
        let mut missing = Vec::new();
        let mut at = name;
        while !self.names.contains_key(at) {
            missing.push(at);
            at = at.parent_ref().expect("the anonymous name is numbered");
        }
        let mut index = self.names[at];
        for name in missing.into_iter().rev() {
            if name.component_overflowed() {
                return Err(ExportError::OversizedNameNumber);
            }
            let prefix = index;
            index = self.names.len() as u32;
            match name.leaf_view() {
                LeafView::Str(text) => {
                    let _ = write!(
                        self.out,
                        "{{\"in\":{index},\"str\":{{\"pre\":{prefix},\"str\":"
                    );
                    json_string(&mut self.out, text);
                    self.out.push_str("}}");
                }
                LeafView::Num(number) => {
                    let _ = write!(
                        self.out,
                        "{{\"in\":{index},\"num\":{{\"i\":{number},\"pre\":{prefix}}}}}"
                    );
                }
                LeafView::Anonymous => unreachable!("the anonymous name is numbered"),
            }
            self.end_line()?;
            self.names.insert(name.clone(), index);
        }
        Ok(index)
    }

    fn level(&mut self, level: &Level) -> Result<u32, ExportError> {
        let mut stack = vec![(level, false)];
        while let Some((level, ready)) = stack.pop() {
            if self.levels.contains_key(level) {
                continue;
            }
            self.step()?;
            if !ready {
                stack.push((level, true));
                match level.view() {
                    LevelView::Succ(inner) => stack.push((inner, false)),
                    LevelView::Max(a, b) | LevelView::IMax(a, b) => {
                        stack.push((b, false));
                        stack.push((a, false));
                    }
                    LevelView::Param(name) => {
                        self.name(name)?;
                    }
                    LevelView::Zero => {}
                    LevelView::MVar(_) => {
                        return Err(ExportError::OpenTerm("universe metavariable"));
                    }
                }
                continue;
            }
            let index = self.levels.len() as u32;
            let _ = write!(self.out, "{{\"il\":{index},");
            let _ = match level.view() {
                LevelView::Succ(inner) => write!(self.out, "\"succ\":{}", self.levels[inner]),
                LevelView::Max(a, b) => {
                    write!(self.out, "\"max\":[{},{}]", self.levels[a], self.levels[b])
                }
                LevelView::IMax(a, b) => {
                    write!(self.out, "\"imax\":[{},{}]", self.levels[a], self.levels[b])
                }
                LevelView::Param(name) => write!(self.out, "\"param\":{}", self.names[name]),
                LevelView::Zero | LevelView::MVar(_) => unreachable!("handled on the way down"),
            };
            self.out.push('}');
            self.end_line()?;
            self.levels.insert(level.clone(), index);
        }
        Ok(self.levels[level])
    }

    /// Number every subterm of `root`. Nothing is written yet, because the pin
    /// writes a binder's name before its type and body, and only for a term it
    /// has not written before.
    fn number(&mut self, root: &'a Expr) -> Result<HashMap<usize, u32>, ExportError> {
        let mut numbers = HashMap::new();
        let mut stack = vec![(root, false)];
        while let Some((expr, ready)) = stack.pop() {
            let key = expr.allocation_identity();
            if numbers.contains_key(&key) {
                continue;
            }
            self.step()?;
            let of = |child: &Expr| numbers[&bare(child).allocation_identity()];
            let shape = match expr.node() {
                ExprNode::FVar { .. } => return Err(ExportError::OpenTerm("free variable")),
                ExprNode::MVar { .. } => return Err(ExportError::OpenTerm("metavariable")),
                ExprNode::MData { .. } => unreachable!("mdata is skipped before pushing"),
                ExprNode::BVar { idx } => Shape::BVar(*idx),
                ExprNode::Sort { level } => Shape::Sort(level),
                ExprNode::Const { name, levels } => Shape::Const(name, levels),
                ExprNode::Lit { literal } => Shape::Lit(literal),
                node if !ready => {
                    stack.push((expr, true));
                    for child in children(node).into_iter().rev().flatten() {
                        stack.push((bare(child), false));
                    }
                    continue;
                }
                ExprNode::App { f, a } => Shape::App(of(f), of(a)),
                ExprNode::Lam {
                    binder_type, body, ..
                } => Shape::Lam(of(binder_type), of(body)),
                ExprNode::ForallE {
                    binder_type, body, ..
                } => Shape::ForallE(of(binder_type), of(body)),
                ExprNode::LetE {
                    type_, value, body, ..
                } => Shape::LetE(of(type_), of(value), of(body)),
                ExprNode::Proj {
                    struct_name,
                    idx,
                    expr,
                } => Shape::Proj(struct_name, *idx, of(expr)),
            };
            let next = self.printed.len() as u32;
            let number = *self.shapes.entry(shape).or_insert(next);
            if number == next {
                self.printed.push(NOT_PRINTED);
            }
            numbers.insert(key, number);
        }
        Ok(numbers)
    }

    fn expr(&mut self, root: &'a Expr) -> Result<u32, ExportError> {
        let root = bare(root);
        let numbers = self.number(root)?;
        let shape = |expr: &Expr| numbers[&bare(expr).allocation_identity()] as usize;
        let mut stack = vec![(root, false)];
        while let Some((expr, ready)) = stack.pop() {
            if self.printed[shape(expr)] != NOT_PRINTED {
                continue;
            }
            let node = expr.node();
            if !ready {
                match node {
                    ExprNode::Sort { level } => {
                        self.level(level)?;
                    }
                    ExprNode::Const { name, levels } => {
                        self.name(name)?;
                        for level in levels {
                            self.level(level)?;
                        }
                    }
                    // A checker needs these declarations to give a literal a
                    // type, even when no term mentions them.
                    ExprNode::Lit { literal } => {
                        let needed: &[&[&str]] = match literal {
                            Literal::Nat(_) => &[&["Nat"]],
                            Literal::Str(_) => &[&["Char", "ofNat"], &["String", "ofList"]],
                        };
                        for parts in needed {
                            let name = Name::from_components(parts.iter().copied());
                            if let Some((name, _)) = self.table.get_key_value(&name) {
                                self.constant(name)?;
                            }
                        }
                    }
                    ExprNode::Lam { binder_name, .. } | ExprNode::ForallE { binder_name, .. } => {
                        self.name(binder_name)?;
                    }
                    ExprNode::LetE { decl_name, .. } => {
                        self.name(decl_name)?;
                    }
                    ExprNode::Proj { struct_name, .. } => {
                        self.name(struct_name)?;
                    }
                    _ => {}
                }
                stack.push((expr, true));
                for child in children(node).into_iter().rev().flatten() {
                    stack.push((bare(child), false));
                }
                continue;
            }
            let index = self.exprs as u32;
            let of = |expr: &Expr| self.printed[shape(expr)];
            let out = &mut self.out;
            let _ = match node {
                ExprNode::BVar { idx } => write!(out, "{{\"bvar\":{idx},\"ie\":{index}}}"),
                ExprNode::Sort { level } => {
                    write!(out, "{{\"ie\":{index},\"sort\":{}}}", self.levels[level])
                }
                ExprNode::Const { name, levels } => {
                    let _ = write!(out, "{{\"const\":{{\"name\":{},\"us\":", self.names[name]);
                    json_numbers(out, levels.iter().map(|level| self.levels[level]));
                    write!(out, "}},\"ie\":{index}}}")
                }
                ExprNode::App { f, a } => write!(
                    out,
                    "{{\"app\":{{\"arg\":{},\"fn\":{}}},\"ie\":{index}}}",
                    of(a),
                    of(f)
                ),
                ExprNode::Lam {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } => write!(
                    out,
                    "{{\"ie\":{index},\"lam\":{{\"binderInfo\":\"{}\",\"body\":{},\"name\":{},\"type\":{}}}}}",
                    binder_kind(*binder_info),
                    of(body),
                    self.names[binder_name],
                    of(binder_type)
                ),
                ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } => write!(
                    out,
                    "{{\"forallE\":{{\"binderInfo\":\"{}\",\"body\":{},\"name\":{},\"type\":{}}},\"ie\":{index}}}",
                    binder_kind(*binder_info),
                    of(body),
                    self.names[binder_name],
                    of(binder_type)
                ),
                // The pin writes every `have` as a `let`, because checkers
                // treat the two as the same term.
                ExprNode::LetE {
                    decl_name,
                    type_,
                    value,
                    body,
                    ..
                } => write!(
                    out,
                    "{{\"ie\":{index},\"letE\":{{\"body\":{},\"name\":{},\"nondep\":false,\"type\":{},\"value\":{}}}}}",
                    of(body),
                    self.names[decl_name],
                    of(type_),
                    of(value)
                ),
                ExprNode::Lit {
                    literal: Literal::Nat(value),
                } => write!(out, "{{\"ie\":{index},\"natVal\":\"{}\"}}", decimal(value)),
                ExprNode::Lit {
                    literal: Literal::Str(text),
                } => {
                    let _ = write!(out, "{{\"ie\":{index},\"strVal\":");
                    json_string(out, text);
                    write!(out, "}}")
                }
                ExprNode::Proj {
                    struct_name,
                    idx,
                    expr,
                } => write!(
                    out,
                    "{{\"ie\":{index},\"proj\":{{\"idx\":{idx},\"struct\":{},\"typeName\":{}}}}}",
                    of(expr),
                    self.names[struct_name]
                ),
                ExprNode::FVar { .. } | ExprNode::MVar { .. } | ExprNode::MData { .. } => {
                    unreachable!("refused or skipped while numbering")
                }
            };
            self.end_line()?;
            self.printed[shape(expr)] = index;
            self.exprs += 1;
        }
        Ok(self.printed[shape(root)])
    }

    /// The pin's `getUsedConstants`: each constant once, in first-use order.
    fn dependencies(
        &mut self,
        root: &'a Expr,
        tasks: &mut Vec<Task<'a>>,
    ) -> Result<(), ExportError> {
        let mut seen_terms = HashSet::new();
        let mut seen_names = HashSet::new();
        let mut stack = vec![bare(root)];
        while let Some(expr) = stack.pop() {
            if !seen_terms.insert(expr.allocation_identity()) {
                continue;
            }
            self.step()?;
            if let ExprNode::Const { name, .. }
            | ExprNode::Proj {
                struct_name: name, ..
            } = expr.node()
                && seen_names.insert(name)
            {
                tasks.push(Task::Visit(name));
            }
            for child in children(expr.node()).into_iter().rev().flatten() {
                stack.push(bare(child));
            }
        }
        Ok(())
    }

    /// Write `name` after everything it needs. This calls itself only through
    /// a literal, for the few declarations literals need.
    fn constant(&mut self, name: &'a Name) -> Result<(), ExportError> {
        let mut stack = vec![Task::Visit(name)];
        while let Some(task) = stack.pop() {
            match task {
                Task::Visit(name) => {
                    self.step()?;
                    let mut tasks = Vec::new();
                    self.plan(name, &mut tasks)?;
                    stack.extend(tasks.into_iter().rev());
                }
                Task::Mark(name) => {
                    self.visited.insert(name);
                }
                Task::Write(info) => self.write(info)?,
                Task::WriteInductive(block) => self.write_inductive(&block)?,
                Task::WriteQuotients => self.write_quotients()?,
            }
        }
        Ok(())
    }

    fn plan(&mut self, name: &'a Name, tasks: &mut Vec<Task<'a>>) -> Result<(), ExportError> {
        let Some(info) = self.table.get(name) else {
            if self.options.ignore_missing {
                return Ok(());
            }
            return Err(ExportError::MissingDeclaration(name.clone()));
        };
        if (is_unsafe(info) && !self.options.unsafe_declarations) || !self.visited.insert(name) {
            return Ok(());
        }
        match info {
            ConstantInfo::Axiom(value) => {
                self.dependencies(&value.base.type_, tasks)?;
                tasks.push(Task::Write(info));
            }
            ConstantInfo::Defn(value) => {
                self.dependencies(&value.base.type_, tasks)?;
                self.dependencies(&value.value, tasks)?;
                tasks.push(Task::Write(info));
            }
            ConstantInfo::Thm(value) => {
                self.dependencies(&value.base.type_, tasks)?;
                self.dependencies(&value.value, tasks)?;
                tasks.push(Task::Write(info));
            }
            ConstantInfo::Opaque(value) => {
                self.dependencies(&value.base.type_, tasks)?;
                self.dependencies(&value.value, tasks)?;
                tasks.push(Task::Write(info));
            }
            ConstantInfo::Quot(_) => {
                let eq = Name::from_components(["Eq"]);
                match self.table.get_key_value(&eq) {
                    Some((eq, _)) => tasks.push(Task::Visit(eq)),
                    None if self.options.ignore_missing => {}
                    None => return Err(ExportError::MissingDeclaration(eq)),
                }
                tasks.push(Task::WriteQuotients);
            }
            ConstantInfo::Ctor(value) => tasks.push(Task::Visit(&value.induct)),
            ConstantInfo::Rec(value) => tasks.extend(value.all.iter().map(Task::Visit)),
            ConstantInfo::Induct(value) => self.plan_inductive(value, tasks)?,
        }
        Ok(())
    }

    /// Types, then constructors, then recursors: each group's dependencies come
    /// before the one line that holds the whole block.
    fn plan_inductive(
        &mut self,
        first: &'a InductiveVal,
        tasks: &mut Vec<Task<'a>>,
    ) -> Result<(), ExportError> {
        let mut types = Vec::new();
        for name in &first.all {
            match self.table.get(name) {
                Some(ConstantInfo::Induct(value)) => types.push(value),
                Some(_) => return Err(ExportError::Inconsistent(name.clone())),
                None => return Err(ExportError::MissingDeclaration(name.clone())),
            }
        }
        let recursors = self
            .recursors
            .get(&first.base.name)
            .cloned()
            .unwrap_or_default();
        for value in &types {
            tasks.push(Task::Mark(&value.base.name));
            self.dependencies(&value.base.type_, tasks)?;
        }
        for name in types.iter().flat_map(|value| &value.ctors) {
            let base = &self.constructor(name)?.base;
            tasks.push(Task::Mark(&base.name));
            self.dependencies(&base.type_, tasks)?;
        }
        for value in &recursors {
            tasks.push(Task::Mark(&value.base.name));
            self.dependencies(&value.base.type_, tasks)?;
        }
        for rule in recursors.iter().flat_map(|value| &value.rules) {
            self.dependencies(&rule.rhs, tasks)?;
        }
        tasks.push(Task::WriteInductive(Block { types, recursors }));
        Ok(())
    }

    fn constructor(
        &self,
        name: &Name,
    ) -> Result<&'a fln_env::constants::ConstructorVal, ExportError> {
        match self.table.get(name) {
            Some(ConstantInfo::Ctor(value)) => Ok(value),
            Some(_) => Err(ExportError::Inconsistent(name.clone())),
            None => Err(ExportError::MissingDeclaration(name.clone())),
        }
    }

    fn name_list(&mut self, names: &[Name]) -> Result<Vec<u32>, ExportError> {
        names.iter().map(|name| self.name(name)).collect()
    }

    fn level_params(&mut self, names: &[Name]) -> Result<Vec<u32>, ExportError> {
        let indices = self.name_list(names)?;
        for name in names {
            self.level(&Level::param(name.clone()))?;
        }
        Ok(indices)
    }

    /// Name, universe parameters and type, which every declaration starts with.
    fn header(
        &mut self,
        base: &'a fln_env::constants::ConstantVal,
    ) -> Result<(u32, Vec<u32>, u32), ExportError> {
        let name = self.name(&base.name)?;
        let params = self.level_params(&base.level_params)?;
        Ok((name, params, self.expr(&base.type_)?))
    }

    fn write(&mut self, info: &'a ConstantInfo) -> Result<(), ExportError> {
        let (name, params, type_) = self.header(info.constant_val())?;
        let mut line = String::new();
        match info {
            ConstantInfo::Axiom(value) => {
                let _ = write!(line, "{{\"axiom\":{{\"isUnsafe\":{}", value.is_unsafe);
                close_header(&mut line, &params, name);
                let _ = write!(line, ",\"type\":{type_}}}}}");
            }
            ConstantInfo::Defn(value) => {
                let body = self.expr(&value.value)?;
                let all = self.name_list(&value.all)?;
                line.push_str("{\"def\":{\"all\":");
                json_numbers(&mut line, all);
                line.push_str(",\"hints\":");
                let _ = match value.hints {
                    ReducibilityHints::Opaque => write!(line, "\"opaque\""),
                    ReducibilityHints::Abbrev => write!(line, "\"abbrev\""),
                    ReducibilityHints::Regular(height) => {
                        write!(line, "{{\"regular\":{height}}}")
                    }
                };
                close_header(&mut line, &params, name);
                let safety = match value.safety {
                    DefinitionSafety::Safe => "safe",
                    DefinitionSafety::Unsafe => "unsafe",
                    DefinitionSafety::Partial => "partial",
                };
                let _ = write!(
                    line,
                    ",\"safety\":\"{safety}\",\"type\":{type_},\"value\":{body}}}}}"
                );
            }
            ConstantInfo::Thm(value) => {
                let body = self.expr(&value.value)?;
                let all = self.name_list(&value.all)?;
                line.push_str("{\"thm\":{\"all\":");
                json_numbers(&mut line, all);
                close_header(&mut line, &params, name);
                let _ = write!(line, ",\"type\":{type_},\"value\":{body}}}}}");
            }
            ConstantInfo::Opaque(value) => {
                let body = self.expr(&value.value)?;
                let all = self.name_list(&value.all)?;
                line.push_str("{\"opaque\":{\"all\":");
                json_numbers(&mut line, all);
                let _ = write!(line, ",\"isUnsafe\":{}", value.is_unsafe);
                close_header(&mut line, &params, name);
                let _ = write!(line, ",\"type\":{type_},\"value\":{body}}}}}");
            }
            ConstantInfo::Quot(_)
            | ConstantInfo::Induct(_)
            | ConstantInfo::Ctor(_)
            | ConstantInfo::Rec(_) => unreachable!("written with their whole block"),
        }
        self.out.push_str(&line);
        self.declarations += 1;
        self.end_line()
    }

    /// The whole quotient package, in the order a checker can accept.
    fn write_quotients(&mut self) -> Result<(), ExportError> {
        for parts in [
            &["Quot"][..],
            &["Quot", "mk"],
            &["Quot", "lift"],
            &["Quot", "ind"],
        ] {
            let name = Name::from_components(parts.iter().copied());
            let (key, value) = match self.table.get_key_value(&name) {
                Some((key, ConstantInfo::Quot(value))) => (key, value),
                Some(_) => return Err(ExportError::Inconsistent(name)),
                None if self.options.ignore_missing => return Ok(()),
                None => return Err(ExportError::MissingDeclaration(name)),
            };
            self.visited.insert(key);
            let (name, params, type_) = self.header(&value.base)?;
            let kind = match value.kind {
                QuotKind::Type => "type",
                QuotKind::Ctor => "ctor",
                QuotKind::Lift => "lift",
                QuotKind::Ind => "ind",
            };
            let _ = write!(self.out, "{{\"quot\":{{\"kind\":\"{kind}\"");
            close_header(&mut self.out, &params, name);
            let _ = write!(self.out, ",\"type\":{type_}}}}}");
            self.declarations += 1;
            self.end_line()?;
        }
        Ok(())
    }

    fn write_inductive(&mut self, block: &Block<'a>) -> Result<(), ExportError> {
        let mut types = Vec::new();
        for value in &block.types {
            let (name, params, type_) = self.header(&value.base)?;
            let all = self.name_list(&value.all)?;
            let ctors = self.name_list(&value.ctors)?;
            let mut line = String::from("{\"all\":");
            json_numbers(&mut line, all);
            line.push_str(",\"ctors\":");
            json_numbers(&mut line, ctors);
            let _ = write!(
                line,
                ",\"isRec\":{},\"isReflexive\":{},\"isUnsafe\":{}",
                value.is_rec, value.is_reflexive, value.is_unsafe
            );
            close_header(&mut line, &params, name);
            let _ = write!(
                line,
                ",\"numIndices\":{},\"numNested\":{},\"numParams\":{},\"type\":{type_}}}",
                value.num_indices, value.num_nested, value.num_params
            );
            types.push(line);
        }
        let mut ctors = Vec::new();
        for name in block.types.iter().flat_map(|value| &value.ctors) {
            let value = self.constructor(name)?;
            let (name, params, type_) = self.header(&value.base)?;
            let induct = self.name(&value.induct)?;
            let mut line = format!(
                "{{\"cidx\":{},\"induct\":{induct},\"isUnsafe\":{}",
                value.cidx, value.is_unsafe
            );
            close_header(&mut line, &params, name);
            let _ = write!(
                line,
                ",\"numFields\":{},\"numParams\":{},\"type\":{type_}}}",
                value.num_fields, value.num_params
            );
            ctors.push(line);
        }
        let mut recursors = Vec::new();
        for &value in &block.recursors {
            let (name, params, type_) = self.header(&value.base)?;
            let all = self.name_list(&value.all)?;
            let mut rules = Vec::new();
            for rule in &value.rules {
                let ctor = self.name(&rule.ctor)?;
                let rhs = self.expr(&rule.rhs)?;
                rules.push(format!(
                    "{{\"ctor\":{ctor},\"nfields\":{},\"rhs\":{rhs}}}",
                    rule.nfields
                ));
            }
            let mut line = String::from("{\"all\":");
            json_numbers(&mut line, all);
            let _ = write!(line, ",\"isUnsafe\":{},\"k\":{}", value.is_unsafe, value.k);
            close_header(&mut line, &params, name);
            let _ = write!(
                line,
                ",\"numIndices\":{},\"numMinors\":{},\"numMotives\":{},\"numParams\":{},\"rules\":[{}],\"type\":{type_}}}",
                value.num_indices,
                value.num_minors,
                value.num_motives,
                value.num_params,
                rules.join(",")
            );
            recursors.push(line);
        }
        let _ = write!(
            self.out,
            "{{\"inductive\":{{\"ctors\":[{}],\"recs\":[{}],\"types\":[{}]}}}}",
            ctors.join(","),
            recursors.join(","),
            types.join(",")
        );
        self.declarations += types.len() + ctors.len() + recursors.len();
        self.end_line()
    }
}

/// The direct subterms, in the order the pin visits them.
fn children(node: &ExprNode) -> [Option<&Expr>; 3] {
    match node {
        ExprNode::App { f, a } => [Some(f), Some(a), None],
        ExprNode::Lam {
            binder_type, body, ..
        }
        | ExprNode::ForallE {
            binder_type, body, ..
        } => [Some(binder_type), Some(body), None],
        ExprNode::LetE {
            type_, value, body, ..
        } => [Some(type_), Some(value), Some(body)],
        ExprNode::Proj { expr, .. } | ExprNode::MData { expr, .. } => [Some(expr), None, None],
        ExprNode::BVar { .. }
        | ExprNode::FVar { .. }
        | ExprNode::MVar { .. }
        | ExprNode::Sort { .. }
        | ExprNode::Const { .. }
        | ExprNode::Lit { .. } => [None, None, None],
    }
}

fn is_unsafe(info: &ConstantInfo) -> bool {
    match info {
        ConstantInfo::Axiom(value) => value.is_unsafe,
        ConstantInfo::Defn(value) => value.safety == DefinitionSafety::Unsafe,
        ConstantInfo::Opaque(value) => value.is_unsafe,
        ConstantInfo::Induct(value) => value.is_unsafe,
        ConstantInfo::Ctor(value) => value.is_unsafe,
        ConstantInfo::Rec(value) => value.is_unsafe,
        ConstantInfo::Thm(_) | ConstantInfo::Quot(_) => false,
    }
}

fn binder_kind(info: BinderInfo) -> &'static str {
    match info {
        BinderInfo::Default => "default",
        BinderInfo::Implicit => "implicit",
        BinderInfo::StrictImplicit => "strictImplicit",
        BinderInfo::InstImplicit => "instImplicit",
    }
}

fn close_header(line: &mut String, params: &[u32], name: u32) {
    line.push_str(",\"levelParams\":");
    json_numbers(line, params.iter().copied());
    let _ = write!(line, ",\"name\":{name}");
}

fn json_numbers(out: &mut String, numbers: impl IntoIterator<Item = u32>) {
    out.push('[');
    for (at, number) in numbers.into_iter().enumerate() {
        if at != 0 {
            out.push(',');
        }
        let _ = write!(out, "{number}");
    }
    out.push(']');
}

/// `Lean.Json.renderString`: only quotes, backslashes and control characters
/// are escaped.
fn json_string(out: &mut String, text: &str) {
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            c if u32::from(c) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", u32::from(c));
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

/// Decimal digits, by repeated division by 10^19.
fn decimal(value: &NatLit) -> String {
    const CHUNK: u128 = 10_000_000_000_000_000_000;
    let mut limbs = value.limbs_le().to_vec();
    let mut chunks = Vec::new();
    while limbs.iter().any(|&limb| limb != 0) {
        let mut remainder = 0u128;
        for limb in limbs.iter_mut().rev() {
            let value = (remainder << 64) | u128::from(*limb);
            *limb = (value / CHUNK) as u64;
            remainder = value % CHUNK;
        }
        chunks.push(remainder);
    }
    let Some(first) = chunks.pop() else {
        return "0".to_owned();
    };
    let mut text = first.to_string();
    for chunk in chunks.into_iter().rev() {
        let _ = write!(text, "{chunk:019}");
    }
    text
}
