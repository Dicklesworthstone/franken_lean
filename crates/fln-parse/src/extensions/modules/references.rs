//! Preserve the logical identities of parser-data aliases while keeping the
//! native parser's runtime descriptions fully expanded.

use super::*;

const MAX_DESCRIPTION_BYTES: usize = 4 * 1024 * 1024;

struct Budget {
    nodes: usize,
    bytes: usize,
}

impl Budget {
    fn new() -> Self {
        Self {
            nodes: MAX_TEMPLATE_NODES,
            bytes: MAX_DESCRIPTION_BYTES,
        }
    }

    fn work(&mut self) -> Result<(), &'static str> {
        self.nodes = self
            .nodes
            .checked_sub(1)
            .ok_or("native parser description work past the budget")?;
        Ok(())
    }

    fn text(&mut self, text: &str) -> Result<(), &'static str> {
        self.bytes = self
            .bytes
            .checked_sub(text.len())
            .ok_or("native parser description bytes past the budget")?;
        Ok(())
    }

    fn name(&mut self, name: &Name) -> Result<(), &'static str> {
        let mut cursor = name.clone();
        for _ in 0..=MAX_DESCR_DEPTH {
            self.work()?;
            match cursor.leaf_view() {
                LeafView::Anonymous => return Ok(()),
                LeafView::Str(text) => self.text(text)?,
                LeafView::Num(_) => {}
            }
            cursor = cursor.parent();
        }
        Err("native parser description name depth past the budget")
    }

    fn declaration(&mut self, declaration: &SyntaxDecl) -> Result<(), &'static str> {
        self.name(&declaration.module)?;
        self.name(&declaration.decl)?;
        if let Some(category) = &declaration.category {
            self.name(category)?;
        }
        if let Some(scope) = &declaration.scope {
            self.name(scope)?;
        }
        Ok(())
    }

    fn node(&mut self, description: &Descr, depth: usize) -> Result<(), &'static str> {
        if depth > MAX_DESCR_DEPTH {
            return Err("native parser description depth past the budget");
        }
        self.work()?;
        match description {
            Descr::Const(name)
            | Descr::Unary(name, _)
            | Descr::Binary(name, _, _)
            | Descr::Node { kind: name, .. }
            | Descr::TrailingNode { kind: name, .. }
            | Descr::Cat(name, _)
            | Descr::Parser(name) => self.name(name)?,
            Descr::Symbol(text) | Descr::NonReservedSymbol(text, _) => self.text(text)?,
            Descr::NodeWithAntiquot(label, kind, _) => {
                self.text(label)?;
                self.name(kind)?;
            }
            Descr::SepBy { separator, .. } => self.text(separator)?,
            Descr::UnicodeSymbol(symbol, ascii, _) => {
                self.text(symbol)?;
                self.text(ascii)?;
            }
        }
        Ok(())
    }

    /// Bound both sides before derived equality visits their complete trees.
    fn tree(&mut self, root: &Descr, depth: usize) -> Result<(), &'static str> {
        let mut pending = vec![(root, depth)];
        while let Some((description, depth)) = pending.pop() {
            self.node(description, depth)?;
            match description {
                Descr::Unary(_, body)
                | Descr::Node { body, .. }
                | Descr::TrailingNode { body, .. }
                | Descr::NodeWithAntiquot(_, _, body) => pending.push((body, depth + 1)),
                Descr::Binary(_, left, right) => {
                    pending.push((right, depth + 1));
                    pending.push((left, depth + 1));
                }
                Descr::SepBy { item, parser, .. } => {
                    pending.push((parser, depth + 1));
                    pending.push((item, depth + 1));
                }
                _ => {}
            }
        }
        Ok(())
    }
}

#[derive(Clone, Copy)]
enum Mode {
    Preserve,
    Expand,
}

struct References<'a, 'b> {
    existing: &'a BTreeMap<Name, Descr>,
    earlier: &'a BTreeMap<Name, Arc<SyntaxDecl>>,
    active: BTreeSet<Name>,
    mode: Mode,
    budget: &'b mut Budget,
}

impl<'a> References<'a, '_> {
    fn lookup(&self, name: &Name) -> Option<&'a Descr> {
        self.earlier
            .get(name)
            .map(|declaration| &declaration.descr)
            .or_else(|| self.existing.get(name))
    }

    fn rewrite(&mut self, description: &Descr, depth: usize) -> Result<Descr, &'static str> {
        self.budget.node(description, depth)?;
        match (self.mode, description) {
            // The root defines this parser. Only nested exact registered
            // abbreviation values came from processNullaryOrCat's alias lookup.
            (Mode::Preserve, Descr::NodeWithAntiquot(_, kind, _)) if depth != 0 => {
                if let Some(expected) = self.lookup(kind) {
                    self.budget.tree(description, depth)?;
                    self.budget.tree(expected, depth)?;
                    if description != expected {
                        return Err(
                            "a native parser alias differs from its registered description",
                        );
                    }
                    return Ok(Descr::Parser(kind.clone()));
                }
                // In particular, orelse's literal alternatives also create
                // nodeWithAntiquot values; their kinds are not parser aliases.
            }
            (_, Descr::Parser(name)) => {
                let expected = self
                    .lookup(name)
                    .ok_or("a native parser reference has no earlier syntax abbreviation")?;
                if matches!(self.mode, Mode::Preserve) {
                    return Ok(Descr::Parser(name.clone()));
                }
                if !self.active.insert(name.clone()) {
                    return Err("cyclic native parser abbreviation references");
                }
                let expanded = self.rewrite(expected, depth + 1);
                self.active.remove(name);
                return expanded;
            }
            _ => {}
        }
        let mut child = |description: &Descr| self.rewrite(description, depth + 1).map(Box::new);
        Ok(match description {
            Descr::Const(name) => Descr::Const(name.clone()),
            Descr::Unary(name, body) => Descr::Unary(name.clone(), child(body)?),
            Descr::Binary(name, left, right) => {
                Descr::Binary(name.clone(), child(left)?, child(right)?)
            }
            Descr::Node { kind, prec, body } => Descr::Node {
                kind: kind.clone(),
                prec: *prec,
                body: child(body)?,
            },
            Descr::TrailingNode {
                kind,
                prec,
                lhs_prec,
                body,
            } => Descr::TrailingNode {
                kind: kind.clone(),
                prec: *prec,
                lhs_prec: *lhs_prec,
                body: child(body)?,
            },
            Descr::Symbol(text) => Descr::Symbol(text.clone()),
            Descr::NonReservedSymbol(text, reserved) => {
                Descr::NonReservedSymbol(text.clone(), *reserved)
            }
            Descr::Cat(name, prec) => Descr::Cat(name.clone(), *prec),
            Descr::Parser(_) => unreachable!("parser references were resolved above"),
            Descr::NodeWithAntiquot(label, kind, body) => {
                Descr::NodeWithAntiquot(label.clone(), kind.clone(), child(body)?)
            }
            Descr::SepBy {
                item,
                separator,
                parser,
                trailing,
                at_least_one,
            } => Descr::SepBy {
                item: child(item)?,
                separator: separator.clone(),
                parser: child(parser)?,
                trailing: *trailing,
                at_least_one: *at_least_one,
            },
            Descr::UnicodeSymbol(symbol, ascii, preserve) => {
                Descr::UnicodeSymbol(symbol.clone(), ascii.clone(), *preserve)
            }
        })
    }
}

fn with_description(declaration: &SyntaxDecl, descr: Descr) -> SyntaxDecl {
    SyntaxDecl {
        module: declaration.module.clone(),
        decl: declaration.decl.clone(),
        category: declaration.category.clone(),
        leading: declaration.leading,
        priority: declaration.priority,
        scope: declaration.scope.clone(),
        descr,
    }
}

impl FileGrammar {
    /// Recover the constant references retained by the pin's
    /// `processNullaryOrCat`, without changing the expanded runtime grammar.
    /// A nested alias is recognized only by equality with its registered value;
    /// an arbitrary matching node kind does not grant parser identity.
    pub fn preserve_parser_references(
        &self,
        declaration: &SyntaxDecl,
    ) -> Result<SyntaxDecl, &'static str> {
        let mut budget = Budget::new();
        budget.declaration(declaration)?;
        let earlier = BTreeMap::new();
        let descr = References {
            existing: &self.abbreviations,
            earlier: &earlier,
            active: BTreeSet::new(),
            mode: Mode::Preserve,
            budget: &mut budget,
        }
        .rewrite(&declaration.descr, 0)?;
        Ok(with_description(declaration, descr))
    }

    pub(super) fn expand_native_declarations(
        &self,
        module: &NativeSyntaxModule,
    ) -> Result<Vec<Arc<SyntaxDecl>>, &'static str> {
        let mut budget = Budget::new();
        let mut earlier = BTreeMap::new();
        let mut declarations = Vec::new();
        for declaration in &module.declarations {
            budget.declaration(declaration)?;
            let descr = References {
                existing: &self.abbreviations,
                earlier: &earlier,
                active: BTreeSet::new(),
                mode: Mode::Expand,
                budget: &mut budget,
            }
            .rewrite(&declaration.descr, 0)?;
            if declaration.category.is_none()
                && !matches!(&descr, Descr::NodeWithAntiquot(_, kind, _) if kind == &declaration.decl)
            {
                return Err("an imported syntax abbreviation has no matching root node");
            }
            let expanded = Arc::new(with_description(declaration, descr));
            if declaration.category.is_none() {
                earlier.insert(declaration.decl.clone(), Arc::clone(&expanded));
            }
            declarations.push(expanded);
        }
        Ok(declarations)
    }
}

#[cfg(test)]
mod tests;
