//! Closed equations the kernel has already accepted for the current declaration.
//!
//! Elaborating one term compares its type with the expected one several times: as a hint before
//! its arguments, when they are complete, for a possible coercion, and once more when the
//! coercion's trial is adopted. While nothing is left to assign, each of these is the same closed
//! equation, and the kernel would answer it afresh every time.
//!
//! An answer is given again only in the very environment snapshot it was found in, under the same
//! kernel bounds and unfolding, for the steps it took. The kernel's work is a function of exactly
//! these, so neither a result nor its cost tells whether it was found or remembered. Refusals are
//! not kept: they carry the kernel's description of the two sides.
//!
//! Nothing here reaches the declaration's admission, which checks the whole term again.

use fln_core::expr::Expr;
use fln_env::environment::Environment;
use fln_kernel::verdict::Budget;
use std::cell::RefCell;
use std::collections::HashMap;

/// A declaration with more equations than this starts over.
const MAX_KEPT: usize = 256;

/// One equation, closed over the locals it mentions, and the policy it is decided under.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) struct Equation {
    pub(super) left: Expr,
    pub(super) right: Expr,
    pub(super) unfold_all: bool,
    pub(super) allow_unsafe: bool,
}

struct Settled {
    environment: Environment,
    kernel: Budget,
    steps: HashMap<Equation, u64>,
}

thread_local! {
    static SETTLED: RefCell<Option<Settled>> = const { RefCell::new(None) };
    #[cfg(test)]
    pub(super) static REMEMBERED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The steps the kernel took to accept `equation` in `environment`, unless `bounds` allows fewer.
/// `kernel` are the bounds before the declaration's remaining heartbeats narrow them.
pub(super) fn steps(
    environment: &Environment,
    kernel: Budget,
    bounds: Budget,
    equation: &Equation,
) -> Option<u64> {
    SETTLED.with_borrow(|settled| {
        let settled = settled.as_ref()?;
        if settled.kernel != kernel || !settled.environment.has_same_snapshot(environment) {
            return None;
        }
        let steps = *settled.steps.get(equation)?;
        if steps > bounds.steps {
            return None;
        }
        #[cfg(test)]
        REMEMBERED.set(REMEMBERED.get() + 1);
        Some(steps)
    })
}

pub(super) fn keep(environment: &Environment, kernel: Budget, equation: Equation, steps: u64) {
    SETTLED.with_borrow_mut(|settled| {
        let current = settled.take().filter(|settled| {
            settled.kernel == kernel
                && settled.steps.len() < MAX_KEPT
                && settled.environment.has_same_snapshot(environment)
        });
        let mut current = current.unwrap_or_else(|| Settled {
            environment: environment.clone(),
            kernel,
            steps: HashMap::new(),
        });
        current.steps.insert(equation, steps);
        *settled = Some(current);
    });
}

#[cfg(test)]
mod tests {
    use super::super::*;
    use super::REMEMBERED;
    use fln_core::level::Level;
    use fln_env::constants::{AxiomVal, ConstantVal};

    fn name(text: &str) -> Name {
        Name::from_components([text])
    }

    fn context(environment: &Environment) -> Context {
        let mut context = Context::new(environment, Budget::DEFAULT);
        for local in ["m", "n"] {
            context.txn.lctx.add_param(
                FVarId(name(local)),
                name(local),
                nat_const(),
                BinderInfo::Default,
            );
        }
        context
    }

    fn local(text: &str) -> Expr {
        Expr::fvar(FVarId(name(text)))
    }

    /// `(fun x : Nat => x) argument`
    fn itself(argument: Expr) -> Expr {
        let body = Expr::bvar(0).unwrap();
        let identity = Expr::lam(name("x"), nat_const(), body, BinderInfo::Default);
        Expr::app(identity, argument)
    }

    /// `(fun x : Type => x) argument`
    fn itself_of_types(argument: Expr) -> Expr {
        let (types, body) = (Expr::sort(Level::one()), Expr::bvar(0).unwrap());
        let identity = Expr::lam(name("x"), types, body, BinderInfo::Default);
        Expr::app(identity, argument)
    }

    /// What asking for `left = right` answers and is charged, and whether it was remembered.
    fn ask(
        context: &mut Context,
        left: Expr,
        right: Expr,
        unfold_all: bool,
    ) -> (String, u64, bool) {
        let before = context.txn.budget.heartbeats_consumed;
        let remembered = REMEMBERED.get();
        let answer = match context.kernel_conversion(left, right, unfold_all) {
            Ok(Conversion::Equal) => "equal".to_owned(),
            Ok(Conversion::Refuted(verdict)) => format!("{verdict:?}"),
            Ok(Conversion::Deferred) => "deferred".to_owned(),
            Err(error) => format!("{error:?}"),
        };
        (
            answer,
            context.txn.budget.heartbeats_consumed - before,
            REMEMBERED.get() > remembered,
        )
    }

    #[test]
    fn an_equation_is_remembered_for_the_price_of_deciding_it() {
        let environment = crate::seed::bootstrap_nat_environment(Budget::DEFAULT).unwrap();
        let mut context = context(&environment);
        let (answer, price, remembered) = ask(&mut context, itself(local("n")), local("n"), false);
        assert_eq!((answer.as_str(), remembered), ("equal", false));
        assert!(price > 1);
        let again = ask(&mut context, itself(local("n")), local("n"), false);
        assert_eq!(again, ("equal".to_owned(), price, true));
        // A failed attempt takes the context back, not the answer.
        let again = ask(&mut context.clone(), itself(local("n")), local("n"), false);
        assert_eq!(again, ("equal".to_owned(), price, true));

        // Other terms, the converse and another policy are other questions.
        for (left, right, unfold_all) in [
            (itself(itself(local("n"))), local("n"), false),
            (local("n"), itself(local("n")), false),
            (itself(local("n")), local("n"), true),
        ] {
            let (answer, _, remembered) = ask(&mut context, left, right, unfold_all);
            assert_eq!((answer.as_str(), remembered), ("equal", false));
        }

        // A refusal is worked out every time.
        let refused = ask(&mut context, itself(local("m")), local("n"), false);
        assert!(refused.0.contains("NotDefEq") && !refused.2, "{refused:?}");
        assert_eq!(
            ask(&mut context, itself(local("m")), local("n"), false),
            refused
        );
    }

    #[test]
    fn a_term_of_the_expected_type_is_taken_as_it_is() {
        let environment = crate::seed::bootstrap_nat_environment(Budget::DEFAULT).unwrap();
        let price = |context: &mut Context, type_: Expr| {
            let term = Typed {
                value: local("n"),
                type_,
            };
            let before = context.txn.budget.heartbeats_consumed;
            let known = context.txn.mvars.assignments().clone();
            let coerced = context.coerce_expected(term.clone(), &nat_const()).unwrap();
            assert_eq!((&coerced.value, &coerced.type_), (&term.value, &term.type_));
            assert_eq!(context.txn.mvars.assignments(), &known);
            assert!(context.equations.is_empty());
            context.txn.budget.heartbeats_consumed - before
        };
        let shortest = price(&mut context(&environment), nat_const());

        // Another spelling, a tactic's transparency and a waiting goal are looked into.
        let mut spelled = context(&environment);
        let looked_into = price(&mut spelled, itself_of_types(nat_const()));
        assert!(looked_into > shortest, "{looked_into} {shortest}");
        let mut lowered = context(&environment);
        lowered.tactic_transparency = Some(UnificationTransparency::Instances);
        assert!(price(&mut lowered, nat_const()) > shortest);
        let mut waiting = context(&environment);
        let hole = waiting.hole(nat_const()).unwrap();
        let ExprNode::MVar { id } = hole.node() else {
            panic!("a hole");
        };
        waiting.instance_goals.push(id.clone());
        assert!(waiting.has_waiting_instances(0, false));
        assert!(!waiting.has_waiting_instances(1, true));
        assert!(price(&mut waiting, nat_const()) > shortest);
    }

    #[test]
    fn a_tactic_does_not_ask_again_whether_its_term_fits() {
        let environment = crate::seed::bootstrap_nat_environment(Budget::DEFAULT).unwrap();
        let written = itself_of_types(nat_const());
        // The comparison that ends `exact`, and whether an earlier answer was given again.
        let fits = |context: &mut Context, goal: &Expr| {
            let remembered = REMEMBERED.get();
            let known = context.txn.mvars.assignments().clone();
            let answer = context.ensure_tactic_term_type(&written, goal);
            assert_eq!(context.txn.mvars.assignments(), &known);
            (answer.is_ok(), REMEMBERED.get() > remembered)
        };
        // Elaborating the term asks whether it needs a coercion.
        let mut elaborated = context(&environment);
        assert!(elaborated.coercion_eq(&written, &nat_const()).unwrap());
        assert_eq!(fits(&mut elaborated, &nat_const()), (true, true));
        // Alike types need no answer. Unlike ones are refused, with or without an earlier answer.
        assert_eq!(fits(&mut elaborated, &written), (true, false));
        let types = Expr::sort(Level::one());
        assert_eq!(fits(&mut elaborated, &types), (false, false));
        assert_eq!(fits(&mut elaborated, &types), (false, false));
        // A tactic's transparency is another question.
        elaborated.tactic_transparency = Some(UnificationTransparency::Instances);
        assert!(!fits(&mut elaborated, &nat_const()).1);
    }

    #[test]
    fn an_answer_does_not_outlive_its_environment_or_its_heartbeats() {
        let environment = crate::seed::bootstrap_nat_environment(Budget::DEFAULT).unwrap();
        let later = environment
            .add_decl(ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: name("later"),
                    level_params: Vec::new(),
                    type_: Expr::sort(Level::zero()),
                },
                is_unsafe: false,
            }))
            .unwrap();
        let question = || (itself(local("n")), local("n"));
        let asked = |context: &mut Context| ask(context, question().0, question().1, false);

        let mut first = context(&environment);
        let (_, price, _) = asked(&mut first);
        assert!(asked(&mut first).2);
        assert!(!asked(&mut context(&later)).2);
        assert!(!asked(&mut context(&environment)).2, "one snapshot is kept");
        assert!(!asked(&mut context(&environment.observed().0)).2);

        // With fewer heartbeats left than it took, the answer is the kernel's own.
        for left_over in 1..=price {
            let limited = |known: bool| {
                let mut asker = context(&environment);
                asked(&mut context(&later));
                if known {
                    asked(&mut asker);
                }
                let budget = &mut asker.txn.budget;
                budget.max_heartbeats = budget.heartbeats_consumed + left_over;
                let (answer, price, _) = asked(&mut asker);
                (answer, price)
            };
            let (known, new) = (limited(true), limited(false));
            assert_eq!(known.1, new.1, "{left_over} of {price}");
            assert_eq!(
                known.0 == "equal",
                new.0 == "equal",
                "{left_over} of {price}"
            );
        }
    }
}
