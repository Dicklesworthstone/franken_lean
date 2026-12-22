//! Named patterns bind their whole receiver without changing the decision.
//!
//! The pin's `Term.namedPattern` and `CollectPatternVars.collect` in
//! Lean/Elab/PatternVar.lean retain an atomic alias as well as the payload.
//! The payload still supplies constructor/literal decisions and every original
//! row still needs a typing witness. For `x@h:p`, retain the equality name,
//! alias and original pattern for the branch that introduces the proof.
use super::*;

type NamedPattern<'a> = (Name, Option<Name>, &'a Syntax);

pub(in crate::source) fn parts(
    syntax: &Syntax,
) -> Result<Option<NamedPattern<'_>>, NatDefinitionElabError> {
    if syntax.kind() != Some(&parser_kind(&["Term", "namedPattern"])) {
        return Ok(None);
    }
    let args = expect_node(
        syntax,
        &parser_kind(&["Term", "namedPattern"]),
        4,
        "named pattern",
    )?;
    let name = matching::pattern_name(&args[0])?.ok_or_else(invalid)?;
    expect_atom(&args[1], "@", "named pattern separator")?;
    let eq_name = match expect_null_args(&args[2], "named pattern equality assumption")? {
        [] => None,
        [ident, colon] => {
            expect_atom(colon, ":", "named pattern equality colon")?;
            Some(matching::pattern_name(ident)?.ok_or_else(invalid)?)
        }
        _ => return Err(invalid()),
    };
    Ok(Some((name, eq_name, &args[3])))
}

pub(in crate::source) fn typed_pattern_parts(
    syntax: &Syntax,
) -> Result<Option<(&Syntax, Option<&Syntax>)>, NatDefinitionElabError> {
    if syntax.kind() != Some(&parser_kind(&["Term", "typeAscription"])) {
        return Ok(None);
    }
    let args = expect_node(
        syntax,
        &parser_kind(&["Term", "typeAscription"]),
        5,
        "typed pattern",
    )?;
    expect_atom(&args[2], ":", "typed pattern colon")?;
    let type_ = match expect_null_args(&args[3], "typed pattern annotation")? {
        [annotation] => Some(annotation),
        [] => None,
        _ => return Err(invalid()),
    };
    Ok(Some((&args[1], type_)))
}

fn syntax_mentions_any_binding(
    syntax: &Syntax,
    bindings: &[(Name, Name)],
    tick: &mut impl FnMut() -> Result<(), NatDefinitionElabError>,
) -> Result<bool, NatDefinitionElabError> {
    if bindings.is_empty() {
        return Ok(false);
    }
    let mut pending = vec![syntax];
    while let Some(node) = pending.pop() {
        tick()?;
        match node {
            Syntax::Ident { val, .. } => {
                if bindings.iter().any(|(name, _)| name == val) {
                    return Ok(true);
                }
            }
            Syntax::Node { args, .. } => pending.extend(args),
            Syntax::Atom { .. } | Syntax::Missing => {}
        }
    }
    Ok(false)
}

impl Context {
    /// Peel only the current column, including nested aliases and type
    /// ascriptions. Record the original private receiver identity before
    /// constructor specialization or literal splitting. Generated branch
    /// bindings then use matrixAlias's checked local-let path, and ascribed
    /// types are verified via matrixTypeCheck (plus a pre-split matrixTypeHint
    /// when the column is still an unsolved metavariable).
    pub(super) fn bind_named_matrix_column<'a>(
        &mut self,
        matrix: &mut Matrix<'a>,
        subject: &Name,
        arena: &[Pattern<'a>],
    ) -> Result<Option<&'a Syntax>, NatDefinitionElabError> {
        let mut type_hint = None;
        for row in &mut matrix.rows {
            self.tick()?;
            let column = row.patterns.first_mut().ok_or_else(invalid)?;
            loop {
                match &arena[*column] {
                    Pattern::Named {
                        name,
                        eq_name,
                        pattern,
                        pattern_syntax,
                    } => {
                        self.tick()?;
                        row.bindings.push((name.clone(), subject.clone()));
                        row.named_pattern_columns.insert(subject.clone());
                        if let Some(eq_name) = eq_name {
                            self.matrix_equality_columns.insert(subject.clone());
                            row.named_equalities.push((
                                eq_name.clone(),
                                name.clone(),
                                *pattern_syntax,
                            ));
                        }
                        *column = *pattern;
                    }
                    Pattern::Typed { type_, pattern } => {
                        self.tick()?;
                        if type_hint.is_none()
                            && !syntax_mentions_any_binding(type_, &row.bindings, &mut || {
                                self.tick()
                            })?
                        {
                            type_hint = Some(*type_);
                        }
                        row.type_checks.push((subject.clone(), *type_));
                        *column = *pattern;
                    }
                    _ => break,
                }
            }
        }
        Ok(type_hint)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn context() -> Context {
        Context::new(&Environment::new(), Budget::for_stack_bytes(128 * 1024))
    }
    fn named(name: Syntax, assumption: Syntax, pattern: Syntax) -> Syntax {
        Syntax::node(
            parser_kind(&["Term", "namedPattern"]),
            vec![name, atom("@"), assumption, pattern],
        )
    }

    #[test]
    fn alias_and_optional_equality_require_complete_atomic_binders() {
        let x = identifier(Name::from_components(["x"]));
        let good = named(x.clone(), null(vec![]), wildcard());
        assert!(parts(&good).unwrap().is_some());
        assert!(parts(&wildcard()).unwrap().is_none());
        let with_eq = named(
            x.clone(),
            null(vec![identifier(Name::from_components(["h"])), atom(":")]),
            wildcard(),
        );
        assert!(matches!(
            parts(&with_eq).unwrap(),
            Some((ref alias, Some(ref eq), _))
                if *alias == Name::from_components(["x"]) && *eq == Name::from_components(["h"])
        ));
        for bad in [
            named(wildcard(), null(vec![]), wildcard()),
            named(
                identifier(Name::from_components(["N", "x"])),
                null(vec![]),
                wildcard(),
            ),
            named(
                x.clone(),
                null(vec![identifier(Name::from_components(["h"]))]),
                wildcard(),
            ),
            named(x.clone(), null(vec![wildcard(), atom(":")]), wildcard()),
            Syntax::node(
                parser_kind(&["Term", "namedPattern"]),
                vec![x.clone(), atom("?"), null(vec![]), wildcard()],
            ),
            Syntax::node(
                parser_kind(&["Term", "namedPattern"]),
                vec![x, atom("@"), wildcard()],
            ),
        ] {
            assert!(parts(&bad).is_err());
        }
    }

    #[test]
    fn nested_aliases_are_heap_planned_and_refer_to_one_private_receiver() {
        std::thread::Builder::new()
            .stack_size(128 * 1024)
            .spawn(|| {
                let mut syntax = wildcard();
                for n in 0..2048 {
                    syntax = named(
                        identifier(Name::from_components([format!("alias{n}").as_str()])),
                        if n == 2047 {
                            null(vec![identifier(Name::from_components(["h"])), atom(":")])
                        } else {
                            null(vec![])
                        },
                        syntax,
                    );
                }
                let mut context = context();
                let mut arena = vec![Pattern::Bind(None)];
                let root = context.matrix_pattern(&syntax, &mut arena).unwrap();
                assert_eq!(arena.len(), 2050);
                let body = wildcard();
                let subject = context.matrix_name().unwrap();
                let mut matrix = Matrix {
                    recursive_root: false,
                    subjects: vec![],
                    rows: vec![Row {
                        patterns: vec![root],
                        bindings: vec![],
                        type_checks: vec![],
                        named_pattern_columns: HashSet::new(),
                        named_equalities: Vec::new(),
                        matched: Vec::new(),
                        body: &body,
                        witness: Name::anonymous(),
                    }],
                };
                context
                    .bind_named_matrix_column(&mut matrix, &subject, &arena)
                    .unwrap();
                assert!(matches!(
                    arena[matrix.rows[0].patterns[0]],
                    Pattern::Bind(None)
                ));
                let aliases = &matrix.rows[0].bindings;
                assert_eq!(aliases.len(), 2048);
                let [(proof, alias, payload)] = matrix.rows[0].named_equalities.as_slice() else {
                    panic!("one annotated alias must contribute exactly one equality");
                };
                assert_eq!(*proof, Name::from_components(["h"]));
                assert_eq!(*alias, aliases[0].0);
                let rhs = context.named_equality_rhs_syntax(payload).unwrap();
                assert!(matches!(&rhs, Syntax::Ident { val, .. } if *val == aliases[1].0));
                for (n, (name, receiver)) in aliases.iter().enumerate() {
                    assert_eq!(
                        *name,
                        Name::from_components([format!("alias{}", 2047 - n).as_str()])
                    );
                    assert_eq!(*receiver, subject);
                }
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn alias_decoding_and_column_peeling_remain_metered() {
        let mut syntax = wildcard();
        for n in 0..64 {
            syntax = named(
                identifier(Name::from_components([format!("a{n}").as_str()])),
                null(vec![]),
                syntax,
            );
        }
        let mut stopped = context();
        stopped.txn.budget.max_heartbeats = 8;
        assert!(matches!(
            stopped.matrix_pattern(&syntax, &mut vec![]),
            Err(NatDefinitionElabError::Inference(
                SourceInferenceError::ResourceLimit
            ))
        ));
        let mut complete = context();
        let mut arena = Vec::new();
        let root = complete.matrix_pattern(&syntax, &mut arena).unwrap();
        let body = wildcard();
        let mut matrix = Matrix {
            recursive_root: false,
            subjects: vec![],
            rows: vec![Row {
                patterns: vec![root],
                bindings: vec![],
                type_checks: vec![],
                named_pattern_columns: HashSet::new(),
                named_equalities: Vec::new(),
                matched: Vec::new(),
                body: &body,
                witness: Name::anonymous(),
            }],
        };
        let mut stopped = context();
        stopped.txn.budget.max_heartbeats = 8;
        assert!(matches!(
            stopped.bind_named_matrix_column(&mut matrix, &Name::anonymous(), &arena),
            Err(NatDefinitionElabError::Inference(
                SourceInferenceError::ResourceLimit
            ))
        ));
        assert_eq!(stopped.txn.env, complete.txn.env);
        assert_eq!(stopped.txn.lctx, complete.txn.lctx);
        assert_eq!(stopped.txn.mvars, complete.txn.mvars);
    }
}
