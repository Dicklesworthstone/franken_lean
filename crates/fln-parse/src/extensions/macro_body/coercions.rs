//! Record the scalar conversions erased by the existing template compiler.
//!
//! This uses the same lexical aliases, capture kinds and resolved MacroM
//! builtins as normalization. In particular `$n:ident` is already a declaration
//! name wrapper, whereas an implicit declaration-name `$n` selects a coercion.

use super::*;

pub(in crate::extensions) fn macro_command_requirements(
    file: Option<&FileGrammar>,
    command: &Syntax,
    builtin: &dyn Fn(&Name) -> Option<MacroBuiltin>,
) -> Result<(ScalarMacroCoercions, Vec<MacroRuleRegistration>), &'static str> {
    let mut compiler = Compiler::new(file, builtin);
    let direct = notation_application_head(command).is_some();
    if direct || kind_is(command, &["Lean", "Parser", "Command", "notation"]) {
        // elabNotation always generates a term quotation. Only the direct
        // head form here also generates an app_unexpander with a typed
        // identifier passed to withRef (Notation.lean, mkUnexpander).
        let term = Name::from_components(["term"]);
        compiler.kind_literals.insert(term.clone());
        compiler.raw_results.insert(term);
        if direct {
            compiler
                .raw_results
                .insert(Name::from_components(["ident"]));
        }
        return Ok((requirements(compiler), Vec::new()));
    }
    if kind_is(command, &["Lean", "Parser", "Command", "macro_rules"]) {
        let Some([_, _, _, _, _, alternatives]) = node_args(command) else {
            return Err("a macro_rules command's shape");
        };
        let alternatives = node_args(alternatives)
            .and_then(<[Syntax]>::first)
            .and_then(null_args)
            .ok_or("macro_rules alternatives")?;
        let mut positions = BTreeMap::new();
        let mut registrations: Vec<MacroRuleRegistration> = Vec::new();
        let mut conversions = BTreeSet::new();
        let mut raw_results = BTreeSet::new();
        let mut raw_input = false;
        for alternative in alternatives {
            let Some([_, patterns, _, rhs]) = node_args(alternative) else {
                return Err("a macro_rules alternative");
            };
            let pattern = null_args(patterns)
                .and_then(|groups| match groups {
                    [group] => null_args(group),
                    _ => None,
                })
                .and_then(|patterns| match patterns {
                    [pattern] => Some(pattern),
                    _ => None,
                })
                .and_then(quotation_contents)
                .map(|(_, pattern)| pattern)
                .ok_or("a scalar macro_rules quotation pattern")?;
            let Syntax::Node {
                kind,
                args: children,
                ..
            } = pattern
            else {
                return Err("a scalar macro_rules node pattern");
            };
            let variables = quotation::variables(children)?;
            compiler.bound.clear();
            for (path, variable) in variables {
                let family = capture_kinds::pattern_kind(children, &path, &mut compiler.visited)?;
                compiler.capture(&variable, family, pattern_category(children, &path))?;
            }
            compiler.finish(rhs, None)?;
            let index = *positions.entry(kind).or_insert_with(|| {
                registrations.push(MacroRuleRegistration {
                    key: kind.clone(),
                    clauses: 0,
                    uses_scalar_coercions: false,
                    uses_raw_coercions: false,
                });
                registrations.len() - 1
            });
            let registration = &mut registrations[index];
            registration.clauses += 1;
            registration.uses_scalar_coercions |= !compiler.coercions.is_empty();
            registration.uses_raw_coercions |=
                compiler.raw_input || !compiler.raw_results.is_empty();
            raw_input |= std::mem::take(&mut compiler.raw_input);
            conversions.append(&mut compiler.coercions);
            raw_results.append(&mut compiler.raw_results);
        }
        compiler.coercions = conversions;
        compiler.raw_results = raw_results;
        compiler.raw_input = raw_input;
        return Ok((requirements(compiler), registrations));
    }
    if !kind_is(command, &["Lean", "Parser", "Command", "macro"]) {
        return Ok((requirements(compiler), Vec::new()));
    }
    let Some([_, _, _, _, _, _, _, arguments, tail]) = node_args(command) else {
        return Err("a macro command's shape");
    };
    for argument in null_args(arguments).ok_or("macro arguments")? {
        let Some([binder, item]) = node_args(argument) else {
            return Err("a macro argument");
        };
        let Some([variable, _]) = null_args(binder) else {
            continue;
        };
        let variable = macro_variable(&ident_name(variable).ok_or("a macro variable")?);
        let item = macro_item(stx_item(item)?, true);
        let family = capture_kinds::item_kind(&item, &mut compiler.visited, 0)?;
        compiler.capture(&variable, family, item_category(file, &item))?;
    }
    let Some([_, category, _, rhs]) = node_args(tail) else {
        return Err("a macro's tail");
    };
    let category = ident_name(category).ok_or("a macro category")?;
    // elabMacro wraps every direct RHS in Functor.map (@TSyntax.raw `cat).
    compiler.kind_literals.insert(category.clone());
    let rhs = node_args(rhs)
        .and_then(|rhs| rhs.first())
        .ok_or("a macro's right-hand side")?;
    compiler.finish_direct(rhs, &category)?;
    Ok((requirements(compiler), Vec::new()))
}

fn requirements(compiler: Compiler<'_>) -> ScalarMacroCoercions {
    ScalarMacroCoercions {
        conversions: compiler.coercions.into_iter().collect(),
        kind_literals: compiler.kind_literals.into_iter().collect(),
        raw_results: compiler.raw_results.into_iter().collect(),
        raw_input: compiler.raw_input,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn requirements(sources: &[&str]) -> ScalarMacroCoercions {
        let mut grammar = FileGrammar::new(false, &[], Some(Name::from_components(["Coercions"])))
            .unwrap()
            .own_syntax_only();
        for source in &sources[..sources.len() - 1] {
            let parsed = with_grammar(&grammar.grammar(), || {
                crate::parse_source_command(source.as_bytes())
            })
            .unwrap();
            grammar.declare(parsed.syntax()).unwrap();
        }
        let parsed = with_grammar(&grammar.grammar(), || {
            crate::parse_source_command(sources.last().unwrap().as_bytes())
        })
        .unwrap();
        scalar_macro_coercion_requirements(parsed.syntax(), &|name| {
            if *name == Name::from_components(["pure"]) {
                Some(MacroBuiltin::Pure)
            } else if *name == Name::from_components(["Lean", "Macro", "throwUnsupported"]) {
                Some(MacroBuiltin::ThrowUnsupported)
            } else {
                None
            }
        })
        .unwrap()
    }

    #[test]
    fn macro_kind_coercions_follow_generated_quotation_sites() {
        for source in [
            "macro \"value!\" : term => `(7)",
            "macro \"value!\" : term => Lean.Macro.throwUnsupported",
            "macro \"value! \" x:term : term => pure x",
        ] {
            assert_eq!(
                requirements(&[source]).kind_literals,
                vec![Name::from_components(["term"])],
                "{source}",
            );
        }
        let syntax = "syntax (name := make) \"make! \" ident \" := \" term : command";
        let result = requirements(&[
            syntax,
            "macro_rules | `(command| make! $n := $x) => `(abbrev $n:ident : Nat := $x)",
        ]);
        assert_eq!(
            result.kind_literals,
            vec![Name::from_components(["command"])]
        );
        assert!(result.conversions.is_empty());
        assert_eq!(result.raw_results, vec![Name::from_components(["command"])]);
        let result = requirements(&[
            syntax,
            "macro_rules | `(command| make! $n := $x) => Lean.Macro.throwUnsupported",
        ]);
        assert!(result.kind_literals.is_empty());
        assert!(result.conversions.is_empty());
        assert!(result.raw_results.is_empty());
    }

    #[test]
    fn macro_rule_coercions_retain_rhs_alias_types_and_quote_categories() {
        let result = requirements(&[
            "syntax (name := capture) \"capture! \" ident : term",
            "macro_rules | `(capture! $x) => do let y := x; `(Nat.succ $y)",
        ]);
        assert_eq!(
            result.conversions,
            vec![(
                Name::from_components(["ident"]),
                Name::from_components(["term"]),
            )],
        );
        assert_eq!(result.kind_literals, vec![Name::from_components(["term"])]);
        assert_eq!(result.raw_results, vec![Name::from_components(["term"])]);
        let result = requirements(&[
            "syntax (name := capture) \"capture! \" ident : term",
            "macro_rules | `(capture! $x) => pure x",
        ]);
        assert!(result.kind_literals.is_empty());
        assert!(result.conversions.is_empty());
        assert_eq!(result.raw_results, vec![Name::from_components(["ident"])]);
    }
}
