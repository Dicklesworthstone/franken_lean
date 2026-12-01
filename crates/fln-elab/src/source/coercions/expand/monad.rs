//! Head beta after expanding a tagged helper, including Init/Coe's monadic
//! bridges. A general WHNF would also unfold untagged user conversion heads.
use super::*;

impl Context {
    pub(super) fn coercion_head_beta(
        &mut self,
        mut value: Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        let mut arguments = Vec::new();
        loop {
            self.tick()?;
            match value.node() {
                ExprNode::App { f, a } => {
                    arguments.push(a.clone());
                    value = f.clone();
                }
                ExprNode::Lam { body, .. } if !arguments.is_empty() => {
                    let argument = arguments.pop().expect("guarded helper head beta");
                    value = self.substitute(body, &argument)?;
                }
                _ => break,
            }
        }
        for argument in arguments.into_iter().rev() {
            self.tick()?;
            value = Expr::app(value, argument);
        }
        Ok(value)
    }
}
