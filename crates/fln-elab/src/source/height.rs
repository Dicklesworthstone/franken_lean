//! Reducibility heights for source definitions (Lean.Environment.getMaxHeight).
//! A definition refers directly to constants in its closed value, including
//! binder domains. The declaration's result type is not another root.

use super::*;
use fln_env::constants::ConstantInfo;
use std::collections::HashSet;

impl Context {
    pub(super) fn regular_hints(
        &mut self,
        value: &Expr,
    ) -> Result<ReducibilityHints, NatDefinitionElabError> {
        let env = self.txn.env.clone();
        regular(&env, value, |_| None, || self.tick())
    }
}

/// An unfolding companion can refer to a target still awaiting admission.
/// Traversal must finish before we publish a height, even for a shared DAG.
pub(super) fn regular<E>(
    env: &Environment,
    value: &Expr,
    override_height: impl Fn(&Name) -> Option<u32>,
    mut tick: impl FnMut() -> Result<(), E>,
) -> Result<ReducibilityHints, E> {
    let mut maximum = 0u32;
    let mut seen = HashSet::new();
    let mut stack = vec![value];
    while let Some(expr) = stack.pop() {
        if !seen.insert(expr.allocation_identity()) {
            continue;
        }
        tick()?;
        if let ExprNode::Const { name, .. } = expr.node() {
            let height = override_height(name).or_else(|| match env.find(name) {
                Some(ConstantInfo::Defn(d)) => match d.hints {
                    ReducibilityHints::Regular(h) => Some(h),
                    ReducibilityHints::Abbrev | ReducibilityHints::Opaque => None,
                },
                _ => None,
            });
            if let Some(h) = height {
                maximum = maximum.max(h);
            }
        } else {
            stack.extend(recursion::children(expr).into_iter().rev().flatten());
        }
    }
    // The pin adds one in UInt32.
    Ok(ReducibilityHints::Regular(maximum.wrapping_add(1)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn source_heights_follow_values_and_preserve_abbreviations() {
        use ReducibilityHints::{Abbrev, Regular};
        let mut env = Environment::new();
        for (source, expected) in [
            ("def A := Prop", Regular(1)),
            ("def B := A", Regular(2)),
            ("def C (x : B) := x", Regular(3)),
            ("abbrev D := C", Abbrev),
            ("def E := D", Regular(1)),
            ("unsafe def F := B", Regular(3)),
            ("def G : B := ∀ (p : Prop), p → p", Regular(1)),
        ] {
            let parsed = fln_parse::parse_source_command(source.as_bytes()).unwrap();
            let Declaration::Defn(d) = definition(parsed.syntax(), &env, Budget::DEFAULT).unwrap()
            else {
                panic!("expected a definition for {source}");
            };
            assert_eq!(d.hints, expected, "{source}");
            env = env.add_decl(ConstantInfo::Defn(d)).unwrap();
        }
    }

    #[test]
    fn shared_nodes_are_charged_once_and_a_partial_maximum_never_escapes() {
        let name = Name::from_components(["target"]);
        let target = Expr::const_(name.clone(), vec![]);
        let shared = Expr::app(target.clone(), target);
        let value = Expr::let_e(
            Name::anonymous(),
            shared.clone(),
            shared,
            Expr::bvar(0).unwrap(),
            false,
        );
        let run = |mut remaining: u32, height| {
            regular(
                &Environment::new(),
                &value,
                |n| (n == &name).then_some(height),
                || {
                    remaining = remaining.checked_sub(1).ok_or("exhausted")?;
                    Ok(())
                },
            )
        };
        assert_eq!(run(3, 42), Err("exhausted"));
        assert_eq!(run(4, 42), Ok(ReducibilityHints::Regular(43)));
        assert_eq!(run(4, u32::MAX), Ok(ReducibilityHints::Regular(0)));
    }
}
