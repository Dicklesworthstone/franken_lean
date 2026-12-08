//! Record the scalar conversions erased by the existing template compiler.
//!
//! This uses the same lexical aliases, capture kinds and resolved MacroM
//! builtins as normalization. In particular `$n:ident` is already a declaration
//! name wrapper, whereas an implicit declaration-name `$n` selects a coercion.

use super::*;

pub(in crate::extensions) fn scalar_macro_coercions(
    command: &Syntax,
    builtin: &dyn Fn(&Name) -> Option<MacroBuiltin>,
) -> Result<Vec<(Name, Name)>, &'static str> {
    if !kind_is(command, &["Lean", "Parser", "Command", "macro"]) {
        return Ok(Vec::new());
    }
    let Some([_, _, _, _, _, _, _, arguments, tail]) = node_args(command) else {
        return Err("a macro command's shape");
    };
    let mut compiler = Compiler::new(builtin);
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
        compiler.capture(&variable, family, item_category(&item))?;
    }
    let Some([_, category, _, rhs]) = node_args(tail) else {
        return Err("a macro's tail");
    };
    let category = ident_name(category).ok_or("a macro category")?;
    let rhs = node_args(rhs)
        .and_then(|rhs| rhs.first())
        .ok_or("a macro's right-hand side")?;
    compiler.finish(rhs, Some(&category))?;
    Ok(compiler.coercions.into_iter().collect())
}
