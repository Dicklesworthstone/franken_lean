//! Shared capture-preserving universe substitution. Replacements are simultaneous:
//! parameters appearing inside replacement levels are never substituted again.
//! The caller supplies its work counter and typed malformed-input error.
use fln_core::expr::{Expr, ExprNode};
use fln_core::fast_map::FastMap;
use fln_core::level::{Level, LevelView};
use fln_core::name::Name;

/// Simultaneously substitute universe parameters on a metered, heap-walked DAG.
/// Replacements are not recursively substituted; malformed parameter maps fail
/// through the caller's typed error. This operation confers no admission authority.
pub fn instantiate<E>(
    mut tick: impl FnMut() -> Result<(), E>,
    scope: impl Fn() -> E,
    expr: &Expr,
    params: &[Name],
    levels: &[Level],
) -> Result<Expr, E> {
    if params.len() != levels.len() {
        return Err(scope());
    }
    if params.is_empty() {
        return Ok(expr.clone());
    }
    let mut substitutions = FastMap::default();
    let mut is_identity = true;
    for (param, level) in params.iter().zip(levels) {
        tick()?;
        if substitutions.insert(param, level).is_some() {
            return Err(scope());
        }
        is_identity &= matches!(level.view(), LevelView::Param(found) if found == param);
    }
    if is_identity || !expr.has_level_param() {
        return Ok(expr.clone());
    }
    // Keyed by the term and not by its address: the work that is counted must not depend on
    // how much of the term happens to be shared in memory.
    let mut done = FastMap::<&Expr, Expr>::default();
    let mut level_done = FastMap::<&Level, Level>::default();
    let mut pending = vec![(expr, false)];
    while let Some((current, exit)) = pending.pop() {
        tick()?;
        if done.contains_key(&current) {
            continue;
        }
        if !current.has_level_param() {
            done.insert(current, current.clone());
            continue;
        }
        if !exit
            && !matches!(
                current.node(),
                ExprNode::Sort { .. } | ExprNode::Const { .. }
            )
        {
            pending.push((current, true));
            match current.node() {
                ExprNode::App { f, a } => {
                    pending.push((a, false));
                    pending.push((f, false));
                }
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => {
                    pending.push((body, false));
                    pending.push((binder_type, false));
                }
                ExprNode::LetE {
                    type_, value, body, ..
                } => {
                    pending.push((body, false));
                    pending.push((value, false));
                    pending.push((type_, false));
                }
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                    pending.push((expr, false))
                }
                _ => {}
            }
            continue;
        }
        let child = |expr: &Expr| done[&expr].clone();
        let value = match current.node() {
            ExprNode::Sort { level } => Expr::sort(instantiate_param_level(
                &mut tick,
                &scope,
                level,
                &substitutions,
                &mut level_done,
            )?),
            ExprNode::Const { name, levels } => {
                let mut result = Vec::new();
                for level in levels {
                    result.push(instantiate_param_level(
                        &mut tick,
                        &scope,
                        level,
                        &substitutions,
                        &mut level_done,
                    )?);
                }
                Expr::const_(name.clone(), result)
            }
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
            _ => current.clone(),
        };
        done.insert(current, value);
    }
    Ok(done[&expr].clone())
}

fn instantiate_param_level<'a, E>(
    tick: &mut impl FnMut() -> Result<(), E>,
    scope: &impl Fn() -> E,
    level: &'a Level,
    substitutions: &FastMap<&Name, &Level>,
    done: &mut FastMap<&'a Level, Level>,
) -> Result<Level, E> {
    let mut pending = vec![(level, false)];
    while let Some((current, exit)) = pending.pop() {
        tick()?;
        if done.contains_key(&current) {
            continue;
        }
        if !current.has_param() {
            done.insert(current, current.clone());
            continue;
        }
        if !exit && !matches!(current.view(), LevelView::Param(_)) {
            pending.push((current, true));
            match current.view() {
                LevelView::Succ(inner) => pending.push((inner, false)),
                LevelView::Max(left, right) | LevelView::IMax(left, right) => {
                    pending.push((right, false));
                    pending.push((left, false));
                }
                _ => {}
            }
            continue;
        }
        let child = |level: &Level| done[&level].clone();
        let result = match current.view() {
            LevelView::Param(name) => substitutions
                .get(name)
                .map_or_else(|| current.clone(), |level| (*level).clone()),
            LevelView::Succ(inner) => child(inner).succ().map_err(|_| scope())?,
            LevelView::Max(left, right) => {
                // `Level.substParams` rebuilds with `mkLevelMax'` and `mkLevelIMax'`
                // (vendored `Lean/Level.lean:601-611`).
                Level::try_smart_max(child(left), child(right)).map_err(|_| scope())?
            }
            LevelView::IMax(left, right) => {
                Level::try_smart_imax(child(left), child(right)).map_err(|_| scope())?
            }
            _ => current.clone(),
        };
        done.insert(current, result);
    }
    Ok(done[&level].clone())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// An image of a library shares more of a term than the file it was made from does.
    #[test]
    fn the_work_does_not_depend_on_what_is_shared_in_memory() {
        let u = Name::from_components(["u"]);
        let leaf = || {
            let level = Level::param(u.clone()).succ().unwrap().succ().unwrap();
            let sort = Expr::sort(level.clone());
            Expr::app(
                Expr::const_(Name::from_components(["C"]), vec![level]),
                sort,
            )
        };
        let one = leaf();
        let shared = Expr::app(Expr::app(one.clone(), one.clone()), one);
        let apart = Expr::app(Expr::app(leaf(), leaf()), leaf());
        let run = |expr: &Expr| {
            let mut work = 0;
            let tick = || {
                work += 1;
                Ok::<(), ()>(())
            };
            let value = instantiate(
                tick,
                || (),
                expr,
                std::slice::from_ref(&u),
                &[Level::zero()],
            );
            (value.unwrap(), work)
        };
        assert_eq!(run(&shared), run(&apart));
    }

    #[test]
    fn shared_level_substitution_is_simultaneous() -> Result<(), &'static str> {
        let u = Name::from_components(["u"]);
        let v = Name::from_components(["v"]);
        let shared = Level::param(u.clone()).succ().unwrap();
        let expr = Expr::app(
            Expr::sort(shared.clone()),
            Expr::const_(
                Name::from_components(["C"]),
                vec![shared, Level::param(v.clone())],
            ),
        );
        let params = [u, v.clone()];
        let levels = [Level::param(v.clone()), Level::zero()];
        let run = |left: &mut usize| {
            instantiate(
                || {
                    *left = left.checked_sub(1).ok_or("limit")?;
                    Ok(())
                },
                || "scope",
                &expr,
                &params,
                &levels,
            )
        };
        let mut remaining = 100;
        let result = run(&mut remaining)?;
        let mut cost = 100 - remaining;
        let ExprNode::App { f, a } = result.node() else {
            return Err("expected application");
        };
        let ExprNode::Sort { level } = f.node() else {
            return Err("expected sort");
        };
        let ExprNode::Const { levels, .. } = a.node() else {
            return Err("expected constant");
        };
        assert_eq!(level, &Level::param(v).succ().unwrap());
        assert_eq!(levels[0].allocation_identity(), level.allocation_identity());
        assert_eq!(levels[1], Level::zero());
        assert_eq!(run(&mut (cost - 1)), Err("limit"));
        assert_eq!(run(&mut cost), Ok(result));
        Ok(())
    }

    #[test]
    fn duplicate_parameters_fail_even_on_a_closed_body() {
        let u = Name::from_components(["u"]);
        assert_eq!(
            instantiate(
                || Ok(()),
                || "scope",
                &Expr::sort(Level::zero()),
                &[u.clone(), u],
                &[Level::zero(), Level::one()],
            ),
            Err("scope")
        );
    }
}
