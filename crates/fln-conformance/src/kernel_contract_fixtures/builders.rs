//! Sound, pin-faithful Lean v4.36.0 declaration builders shared by all 88
//! `KERNEL_CONTRACT.md` executable rule fixtures (beads
//! `fln-rc1218-bridge-program-gtxv.39` and `.40`).
//!
//! Every prelude inductive (`Eq`, `Bool`, `Nat`, `List`, `String`, `Pair`,
//! `TypePair`, `MyUnit`, `MyAnd`, `ExistsData`, `PSigma`, `MyList`, `MyTree`)
//! carries exact recursor types and iota right-hand sides so that K1,
//! `fln-checker`, `fln check-olean`, and pinned Reference `leanchecker` all
//! accept every prelude module cleanly before judging the subject rule.

#![forbid(unsafe_code)]

use fln_core::expr::{BinderInfo, Expr};
use fln_core::level::Level;
use fln_core::name::Name;
use fln_env::constants::{
    AxiomVal, ConstantInfo, ConstantVal, ConstructorVal, DefinitionSafety, DefinitionVal,
    InductiveVal, OpaqueVal, QuotKind, QuotVal, RecursorRule, RecursorVal, ReducibilityHints,
    TheoremVal,
};
use fln_kernel::InductiveBlock;

pub fn n(s: &str) -> Name {
    Name::str(Name::anonymous(), s)
}

pub fn nn(a: &str, b: &str) -> Name {
    Name::str(Name::str(Name::anonymous(), a), b)
}

pub fn bv(i: u32) -> Expr {
    Expr::bvar(i).expect("bvar packs")
}

pub fn prop() -> Expr {
    Expr::sort(Level::zero())
}

pub fn sort1() -> Expr {
    Expr::sort(Level::one())
}

pub fn sort2() -> Expr {
    Expr::sort(Level::succ(Level::one()).expect("Sort 2"))
}

pub fn cst(name: &str) -> Expr {
    Expr::const_(n(name), vec![])
}

pub fn cst2(a: &str, b: &str) -> Expr {
    Expr::const_(nn(a, b), vec![])
}

pub fn app(f: Expr, a: Expr) -> Expr {
    Expr::app(f, a)
}

pub fn app2(f: Expr, a: Expr, b: Expr) -> Expr {
    app(app(f, a), b)
}

pub fn app3(f: Expr, a: Expr, b: Expr, c: Expr) -> Expr {
    app(app2(f, a, b), c)
}

pub fn app4(f: Expr, a: Expr, b: Expr, c: Expr, d: Expr) -> Expr {
    app(app3(f, a, b, c), d)
}

pub fn app5(f: Expr, a: Expr, b: Expr, c: Expr, d: Expr, e: Expr) -> Expr {
    app(app4(f, a, b, c, d), e)
}

pub fn app6(f: Expr, a: Expr, b: Expr, c: Expr, d: Expr, e: Expr, g: Expr) -> Expr {
    app(app5(f, a, b, c, d, e), g)
}

pub fn pi(name: &str, info: BinderInfo, ty: Expr, body: Expr) -> Expr {
    Expr::forall_e(n(name), ty, body, info)
}

pub fn arrow(dom: Expr, cod: Expr) -> Expr {
    Expr::forall_e(n("_"), dom, cod, BinderInfo::Default)
}

pub fn lam(name: &str, info: BinderInfo, ty: Expr, body: Expr) -> Expr {
    Expr::lam(n(name), ty, body, info)
}

pub fn cval(name: Name, level_params: Vec<Name>, type_: Expr) -> ConstantVal {
    ConstantVal {
        name,
        level_params,
        type_,
    }
}

pub fn ax_info(name: Name, level_params: Vec<Name>, type_: Expr) -> ConstantInfo {
    ConstantInfo::Axiom(AxiomVal {
        base: cval(name, level_params, type_),
        is_unsafe: false,
    })
}

pub fn unsafe_ax_info(name: Name, level_params: Vec<Name>, type_: Expr) -> ConstantInfo {
    ConstantInfo::Axiom(AxiomVal {
        base: cval(name, level_params, type_),
        is_unsafe: true,
    })
}

pub fn def_val(
    name: Name,
    level_params: Vec<Name>,
    type_: Expr,
    value: Expr,
    height: u32,
    safety: DefinitionSafety,
) -> DefinitionVal {
    DefinitionVal {
        base: cval(name.clone(), level_params, type_),
        value,
        hints: ReducibilityHints::Regular(height),
        safety,
        all: vec![name],
    }
}

pub fn thm_val(name: Name, level_params: Vec<Name>, type_: Expr, value: Expr) -> TheoremVal {
    TheoremVal {
        base: cval(name.clone(), level_params, type_),
        value,
        all: vec![name],
    }
}

pub fn opaque_val(
    name: Name,
    level_params: Vec<Name>,
    type_: Expr,
    value: Expr,
    is_unsafe: bool,
) -> OpaqueVal {
    OpaqueVal {
        base: cval(name.clone(), level_params, type_),
        value,
        is_unsafe,
        all: vec![name],
    }
}

pub fn block_to_infos(block: &InductiveBlock) -> Vec<ConstantInfo> {
    let mut out = Vec::with_capacity(block.types.len() + block.ctors.len() + block.recursors.len());
    for t in &block.types {
        out.push(ConstantInfo::Induct(t.clone()));
    }
    for c in &block.ctors {
        out.push(ConstantInfo::Ctor(c.clone()));
    }
    for r in &block.recursors {
        out.push(ConstantInfo::Rec(r.clone()));
    }
    out
}

/// Exact 2-constructor non-Prop enumeration inductive (`name : Type | c0 | c1`) with recursor.
pub fn two_ctor_enum_block(name: &str, c0: &str, c1: &str) -> InductiveBlock {
    let u_name = n("u");
    let u = Level::param(u_name.clone());
    let ty_c = cst(name);
    let c0_name = nn(name, c0);
    let c1_name = nn(name, c1);
    let ind = InductiveVal {
        base: cval(n(name), vec![], sort1()),
        num_params: 0,
        num_indices: 0,
        all: vec![n(name)],
        ctors: vec![c0_name.clone(), c1_name.clone()],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    };
    let ctor0 = ConstructorVal {
        base: cval(c0_name.clone(), vec![], ty_c.clone()),
        induct: n(name),
        cidx: 0,
        num_params: 0,
        num_fields: 0,
        is_unsafe: false,
    };
    let ctor1 = ConstructorVal {
        base: cval(c1_name.clone(), vec![], ty_c.clone()),
        induct: n(name),
        cidx: 1,
        num_params: 0,
        num_fields: 0,
        is_unsafe: false,
    };
    let motive_ty = pi("t", BinderInfo::Default, ty_c.clone(), Expr::sort(u));
    let m0_ty = app(bv(0), Expr::const_(c0_name.clone(), vec![]));
    let m1_ty = app(bv(1), Expr::const_(c1_name.clone(), vec![]));
    let rec_ty = pi(
        "motive",
        BinderInfo::Implicit,
        motive_ty.clone(),
        pi(
            c0,
            BinderInfo::Default,
            m0_ty.clone(),
            pi(
                c1,
                BinderInfo::Default,
                m1_ty.clone(),
                pi("t", BinderInfo::Default, ty_c, app(bv(3), bv(0))),
            ),
        ),
    );
    let rhs0 = lam(
        "motive",
        BinderInfo::Default,
        motive_ty.clone(),
        lam(
            c0,
            BinderInfo::Default,
            m0_ty.clone(),
            lam(c1, BinderInfo::Default, m1_ty.clone(), bv(1)),
        ),
    );
    let rhs1 = lam(
        "motive",
        BinderInfo::Default,
        motive_ty,
        lam(
            c0,
            BinderInfo::Default,
            m0_ty,
            lam(c1, BinderInfo::Default, m1_ty, bv(0)),
        ),
    );
    let rec = RecursorVal {
        base: cval(nn(name, "rec"), vec![u_name], rec_ty),
        all: vec![n(name)],
        num_params: 0,
        num_indices: 0,
        num_motives: 1,
        num_minors: 2,
        rules: vec![
            RecursorRule {
                ctor: c0_name,
                nfields: 0,
                rhs: rhs0,
            },
            RecursorRule {
                ctor: c1_name,
                nfields: 0,
                rhs: rhs1,
            },
        ],
        k: false,
        is_unsafe: false,
    };
    InductiveBlock {
        types: vec![ind],
        ctors: vec![ctor0, ctor1],
        recursors: vec![rec],
    }
}

/// Core scaffolding types and values (`A`, `B` as distinct 2-ctor inductives so
/// K1, `fln-checker`, and Reference `leanchecker` all decisively reject type
/// and value mismatches without deferral, plus `a`, `a2`, `b`, `b2`, `f`, `g`,
/// `Poly`, `P`, `Q`, `p1`, `p2`, `q1`, `Fam`, `R`).
pub fn base_axioms() -> Vec<ConstantInfo> {
    let u = n("u");
    let u_lvl = Level::param(u.clone());
    let u_plus_1 = Level::succ(u_lvl.clone()).expect("u+1");
    let mut out = Vec::new();
    out.extend(block_to_infos(&two_ctor_enum_block("A", "a", "a2")));
    out.extend(block_to_infos(&two_ctor_enum_block("B", "b", "b2")));
    out.push(ConstantInfo::Defn(def_val(
        n("a"),
        vec![],
        cst("A"),
        cst2("A", "a"),
        1,
        DefinitionSafety::Safe,
    )));
    out.push(ConstantInfo::Defn(def_val(
        n("a2"),
        vec![],
        cst("A"),
        cst2("A", "a2"),
        1,
        DefinitionSafety::Safe,
    )));
    out.push(ConstantInfo::Defn(def_val(
        n("b"),
        vec![],
        cst("B"),
        cst2("B", "b"),
        1,
        DefinitionSafety::Safe,
    )));
    out.push(ConstantInfo::Defn(def_val(
        n("b2"),
        vec![],
        cst("B"),
        cst2("B", "b2"),
        1,
        DefinitionSafety::Safe,
    )));
    // f : A → B := fun x => A.rec.{1} (fun _ => B) B.b B.b2 x
    out.push(ConstantInfo::Defn(def_val(
        n("f"),
        vec![],
        arrow(cst("A"), cst("B")),
        lam(
            "x",
            BinderInfo::Default,
            cst("A"),
            app4(
                Expr::const_(nn("A", "rec"), vec![Level::one()]),
                lam("_", BinderInfo::Default, cst("A"), cst("B")),
                cst2("B", "b"),
                cst2("B", "b2"),
                bv(0),
            ),
        ),
        1,
        DefinitionSafety::Safe,
    )));
    // g : A → B := fun _ => B.b2
    out.push(ConstantInfo::Defn(def_val(
        n("g"),
        vec![],
        arrow(cst("A"), cst("B")),
        lam("_", BinderInfo::Default, cst("A"), cst2("B", "b2")),
        1,
        DefinitionSafety::Safe,
    )));
    out.push(ax_info(n("Poly"), vec![u], Expr::sort(u_plus_1)));
    out.push(ax_info(n("P"), vec![], prop()));
    out.push(ax_info(n("Q"), vec![], prop()));
    out.push(ax_info(n("p1"), vec![], cst("P")));
    out.push(ax_info(n("p2"), vec![], cst("P")));
    out.push(ax_info(n("q1"), vec![], cst("Q")));
    // Fam : A → Type := fun x => A.rec.{2} (fun _ => Type) A B x
    out.push(ConstantInfo::Defn(def_val(
        n("Fam"),
        vec![],
        arrow(cst("A"), sort1()),
        lam(
            "x",
            BinderInfo::Default,
            cst("A"),
            app4(
                Expr::const_(nn("A", "rec"), vec![Level::succ(Level::one()).expect("2")]),
                lam("_", BinderInfo::Default, cst("A"), sort1()),
                cst("A"),
                cst("B"),
                bv(0),
            ),
        ),
        1,
        DefinitionSafety::Safe,
    )));
    out.push(ax_info(
        n("R"),
        vec![],
        arrow(cst("A"), arrow(cst("A"), prop())),
    ));
    out
}

/// Exact `Eq.{u} : ∀ {α : Sort u} (a : α), α → Prop` with `Eq.refl` and K-recursor `Eq.rec.{u_1, u}`.
pub fn eq_block() -> InductiveBlock {
    let u_name = n("u");
    let u1_name = n("u_1");
    let u = Level::param(u_name.clone());
    let u1 = Level::param(u1_name.clone());
    let eq_c = |lvl: Level| Expr::const_(n("Eq"), vec![lvl]);

    // Eq.{u} : ∀ {α : Sort u} (a : α) (x : α), Prop
    let eq_ty = pi(
        "α",
        BinderInfo::Implicit,
        Expr::sort(u.clone()),
        pi(
            "a",
            BinderInfo::Default,
            bv(0),
            pi("x", BinderInfo::Default, bv(1), prop()),
        ),
    );
    let ind = InductiveVal {
        base: cval(n("Eq"), vec![u_name.clone()], eq_ty),
        num_params: 2,
        num_indices: 1,
        all: vec![n("Eq")],
        ctors: vec![nn("Eq", "refl")],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    };
    // Eq.refl.{u} : ∀ {α : Sort u} (a : α), Eq.{u} α a a
    let refl_ty = pi(
        "α",
        BinderInfo::Implicit,
        Expr::sort(u.clone()),
        pi(
            "a",
            BinderInfo::Default,
            bv(0),
            app3(eq_c(u.clone()), bv(1), bv(0), bv(0)),
        ),
    );
    let refl = ConstructorVal {
        base: cval(nn("Eq", "refl"), vec![u_name.clone()], refl_ty),
        induct: n("Eq"),
        cidx: 0,
        num_params: 2,
        num_fields: 0,
        is_unsafe: false,
    };

    // Eq.rec.{u_1, u} :
    //   ∀ {α : Sort u} {a : α} {motive : (x : α) → Eq α a x → Sort u_1},
    //     motive a (Eq.refl α a) → ∀ {x : α} (t : Eq α a x), motive x t
    // Context in motive: α = #1, a = #0
    let motive_ty = pi(
        "x",
        BinderInfo::Default,
        bv(1),
        pi(
            "t",
            BinderInfo::Default,
            app3(eq_c(u.clone()), bv(2), bv(1), bv(0)),
            Expr::sort(u1),
        ),
    );
    // Context at minor: α = #2, a = #1, motive = #0
    let minor_ty = app2(
        bv(0),
        bv(1),
        app2(
            Expr::const_(nn("Eq", "refl"), vec![u.clone()]),
            bv(2),
            bv(1),
        ),
    );
    // Context at x: α = #3, a = #2, motive = #1, minor = #0
    // Context at t: α = #4, a = #3, motive = #2, minor = #1, x = #0
    // Context at result: α = #5, a = #4, motive = #3, minor = #2, x = #1, t = #0
    let rec_ty = pi(
        "α",
        BinderInfo::Implicit,
        Expr::sort(u.clone()),
        pi(
            "a",
            BinderInfo::Implicit,
            bv(0),
            pi(
                "motive",
                BinderInfo::Implicit,
                motive_ty.clone(),
                pi(
                    "refl",
                    BinderInfo::Default,
                    minor_ty.clone(),
                    pi(
                        "x",
                        BinderInfo::Implicit,
                        bv(3),
                        pi(
                            "t",
                            BinderInfo::Default,
                            app3(eq_c(u.clone()), bv(4), bv(3), bv(0)),
                            app2(bv(3), bv(1), bv(0)),
                        ),
                    ),
                ),
            ),
        ),
    );
    // refl rule rhs: fun {α} a motive refl => refl
    let refl_rhs = lam(
        "α",
        BinderInfo::Implicit,
        Expr::sort(u),
        lam(
            "a",
            BinderInfo::Default,
            bv(0),
            lam(
                "motive",
                BinderInfo::Default,
                motive_ty,
                lam("refl", BinderInfo::Default, minor_ty, bv(0)),
            ),
        ),
    );
    let rec = RecursorVal {
        base: cval(nn("Eq", "rec"), vec![u1_name, u_name], rec_ty),
        all: vec![n("Eq")],
        num_params: 2,
        num_indices: 1,
        num_motives: 1,
        num_minors: 1,
        rules: vec![RecursorRule {
            ctor: nn("Eq", "refl"),
            nfields: 0,
            rhs: refl_rhs,
        }],
        k: true,
        is_unsafe: false,
    };
    InductiveBlock {
        types: vec![ind],
        ctors: vec![refl],
        recursors: vec![rec],
    }
}

pub fn eq_app(u: Level, ty: Expr, lhs: Expr, rhs: Expr) -> Expr {
    app3(Expr::const_(n("Eq"), vec![u]), ty, lhs, rhs)
}

pub fn eq_refl_app(u: Level, ty: Expr, val: Expr) -> Expr {
    app2(Expr::const_(nn("Eq", "refl"), vec![u]), ty, val)
}

/// Exact `Bool : Type | Bool.false | Bool.true` + `Bool.rec.{u}`.
pub fn bool_block() -> InductiveBlock {
    two_ctor_enum_block("Bool", "false", "true")
}

/// Exact `Nat : Type | Nat.zero | Nat.succ` + `Nat.rec.{u}`.
pub fn nat_block() -> InductiveBlock {
    let u_name = n("u");
    let u = Level::param(u_name.clone());
    let nat_c = cst("Nat");
    let ind = InductiveVal {
        base: cval(n("Nat"), vec![], sort1()),
        num_params: 0,
        num_indices: 0,
        all: vec![n("Nat")],
        ctors: vec![nn("Nat", "zero"), nn("Nat", "succ")],
        num_nested: 0,
        is_rec: true,
        is_unsafe: false,
        is_reflexive: false,
    };
    let c_zero = ConstructorVal {
        base: cval(nn("Nat", "zero"), vec![], nat_c.clone()),
        induct: n("Nat"),
        cidx: 0,
        num_params: 0,
        num_fields: 0,
        is_unsafe: false,
    };
    let c_succ = ConstructorVal {
        base: cval(
            nn("Nat", "succ"),
            vec![],
            pi("n", BinderInfo::Default, nat_c.clone(), nat_c.clone()),
        ),
        induct: n("Nat"),
        cidx: 1,
        num_params: 0,
        num_fields: 1,
        is_unsafe: false,
    };
    let motive_ty = pi(
        "t",
        BinderInfo::Default,
        nat_c.clone(),
        Expr::sort(u.clone()),
    );
    // At mz: motive=#0. At ms: motive=#1, mz=#0.
    // Inside ms: n=#0, mz=#1, motive=#2; inside ih: ih=#0, n=#1, mz=#2, motive=#3.
    let mz_ty = app(bv(0), cst2("Nat", "zero"));
    let ms_ty = pi(
        "n",
        BinderInfo::Default,
        nat_c.clone(),
        pi(
            "n_ih",
            BinderInfo::Default,
            app(bv(2), bv(0)),
            app(bv(3), app(cst2("Nat", "succ"), bv(1))),
        ),
    );
    let rec_ty = pi(
        "motive",
        BinderInfo::Implicit,
        motive_ty.clone(),
        pi(
            "zero",
            BinderInfo::Default,
            mz_ty.clone(),
            pi(
                "succ",
                BinderInfo::Default,
                ms_ty.clone(),
                pi("t", BinderInfo::Default, nat_c.clone(), app(bv(3), bv(0))),
            ),
        ),
    );
    let zero_rhs = lam(
        "motive",
        BinderInfo::Default,
        motive_ty.clone(),
        lam(
            "zero",
            BinderInfo::Default,
            mz_ty.clone(),
            lam("succ", BinderInfo::Default, ms_ty.clone(), bv(1)),
        ),
    );
    let rec_call = app4(
        Expr::const_(nn("Nat", "rec"), vec![u]),
        bv(3),
        bv(2),
        bv(1),
        bv(0),
    );
    let succ_rhs = lam(
        "motive",
        BinderInfo::Default,
        motive_ty,
        lam(
            "zero",
            BinderInfo::Default,
            mz_ty,
            lam(
                "succ",
                BinderInfo::Default,
                ms_ty,
                lam(
                    "n",
                    BinderInfo::Default,
                    nat_c,
                    app2(bv(1), bv(0), rec_call),
                ),
            ),
        ),
    );
    let rec = RecursorVal {
        base: cval(nn("Nat", "rec"), vec![u_name], rec_ty),
        all: vec![n("Nat")],
        num_params: 0,
        num_indices: 0,
        num_motives: 1,
        num_minors: 2,
        rules: vec![
            RecursorRule {
                ctor: nn("Nat", "zero"),
                nfields: 0,
                rhs: zero_rhs,
            },
            RecursorRule {
                ctor: nn("Nat", "succ"),
                nfields: 1,
                rhs: succ_rhs,
            },
        ],
        k: false,
        is_unsafe: false,
    };
    InductiveBlock {
        types: vec![ind],
        ctors: vec![c_zero, c_succ],
        recursors: vec![rec],
    }
}

/// Exact `Nat` arithmetic/comparison ops used by KR-304 / KR-313 (all standard
/// kernel-accelerated names plus non-accelerated `Nat.blt`).
pub fn nat_ops_axioms() -> Vec<ConstantInfo> {
    let nat = cst("Nat");
    let bool_c = cst("Bool");
    let bin_nat = arrow(nat.clone(), arrow(nat.clone(), nat.clone()));
    let bin_bool = arrow(nat.clone(), arrow(nat, bool_c));
    vec![
        ax_info(nn("Nat", "add"), vec![], bin_nat.clone()),
        ax_info(nn("Nat", "sub"), vec![], bin_nat.clone()),
        ax_info(nn("Nat", "mul"), vec![], bin_nat.clone()),
        ax_info(nn("Nat", "div"), vec![], bin_nat.clone()),
        ax_info(nn("Nat", "mod"), vec![], bin_nat.clone()),
        ax_info(nn("Nat", "pow"), vec![], bin_nat),
        ax_info(nn("Nat", "beq"), vec![], bin_bool.clone()),
        ax_info(nn("Nat", "ble"), vec![], bin_bool.clone()),
        ax_info(nn("Nat", "blt"), vec![], bin_bool),
    ]
}

/// Exact `List.{u}`, `Char`, `Char.ofNat`, `String`, `String.mk`, `String.rec`, `String.ofList`.
pub fn string_prelude() -> Vec<ConstantInfo> {
    let u_name = n("u");
    let u = Level::param(u_name.clone());
    let u_succ = Level::succ(u.clone()).expect("u+1");
    let list_u = |a: Expr| app(Expr::const_(n("List"), vec![u.clone()]), a);
    let list0_char = app(Expr::const_(n("List"), vec![Level::zero()]), cst("Char"));
    let str_c = cst("String");

    let mut out = vec![
        ax_info(n("Char"), vec![], sort1()),
        ax_info(nn("Char", "ofNat"), vec![], arrow(cst("Nat"), cst("Char"))),
        ax_info(
            n("List"),
            vec![u_name.clone()],
            arrow(Expr::sort(u_succ.clone()), Expr::sort(u_succ.clone())),
        ),
        ax_info(
            nn("List", "nil"),
            vec![u_name.clone()],
            pi(
                "α",
                BinderInfo::Implicit,
                Expr::sort(u_succ.clone()),
                list_u(bv(0)),
            ),
        ),
        ax_info(
            nn("List", "cons"),
            vec![u_name.clone()],
            pi(
                "α",
                BinderInfo::Implicit,
                Expr::sort(u_succ),
                pi(
                    "head",
                    BinderInfo::Default,
                    bv(0),
                    pi("tail", BinderInfo::Default, list_u(bv(1)), list_u(bv(2))),
                ),
            ),
        ),
    ];

    let str_ind = InductiveVal {
        base: cval(n("String"), vec![], sort1()),
        num_params: 0,
        num_indices: 0,
        all: vec![n("String")],
        ctors: vec![nn("String", "mk")],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    };
    let str_ctor = ConstructorVal {
        base: cval(
            nn("String", "mk"),
            vec![],
            pi(
                "data",
                BinderInfo::Default,
                list0_char.clone(),
                str_c.clone(),
            ),
        ),
        induct: n("String"),
        cidx: 0,
        num_params: 0,
        num_fields: 1,
        is_unsafe: false,
    };
    let motive_ty = pi("t", BinderInfo::Default, str_c.clone(), Expr::sort(u));
    let mk_minor_ty = pi(
        "data",
        BinderInfo::Default,
        list0_char.clone(),
        app(bv(1), app(cst2("String", "mk"), bv(0))),
    );
    let rec_ty = pi(
        "motive",
        BinderInfo::Implicit,
        motive_ty.clone(),
        pi(
            "mk",
            BinderInfo::Default,
            mk_minor_ty.clone(),
            pi("t", BinderInfo::Default, str_c.clone(), app(bv(2), bv(0))),
        ),
    );
    let mk_rhs = lam(
        "motive",
        BinderInfo::Default,
        motive_ty,
        lam(
            "mk",
            BinderInfo::Default,
            mk_minor_ty,
            lam(
                "data",
                BinderInfo::Default,
                list0_char.clone(),
                app(bv(1), bv(0)),
            ),
        ),
    );
    let str_rec = RecursorVal {
        base: cval(nn("String", "rec"), vec![u_name], rec_ty),
        all: vec![n("String")],
        num_params: 0,
        num_indices: 0,
        num_motives: 1,
        num_minors: 1,
        rules: vec![RecursorRule {
            ctor: nn("String", "mk"),
            nfields: 1,
            rhs: mk_rhs,
        }],
        k: false,
        is_unsafe: false,
    };
    out.push(ConstantInfo::Induct(str_ind));
    out.push(ConstantInfo::Ctor(str_ctor));
    out.push(ConstantInfo::Rec(str_rec));
    out.push(ConstantInfo::Defn(def_val(
        nn("String", "ofList"),
        vec![],
        arrow(list0_char.clone(), str_c),
        lam(
            "data",
            BinderInfo::Default,
            list0_char,
            app(cst2("String", "mk"), bv(0)),
        ),
        1,
        DefinitionSafety::Safe,
    )));
    out
}

/// Exact 1-constructor non-recursive structure with 0 params and 0 indices.
pub fn simple_struct_block(
    name: &str,
    ctor: &str,
    sort_ty: Expr,
    fields: &[(&str, Expr)],
    elim_prop_only: bool,
) -> InductiveBlock {
    let ind_c = cst(name);
    let ctor_name = nn(name, ctor);
    let mut ctor_ty = ind_c.clone();
    for (fname, fty) in fields.iter().rev() {
        ctor_ty = pi(fname, BinderInfo::Default, fty.clone(), ctor_ty);
    }
    let ind = InductiveVal {
        base: cval(n(name), vec![], sort_ty),
        num_params: 0,
        num_indices: 0,
        all: vec![n(name)],
        ctors: vec![ctor_name.clone()],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    };
    let ctor_val = ConstructorVal {
        base: cval(ctor_name.clone(), vec![], ctor_ty),
        induct: n(name),
        cidx: 0,
        num_params: 0,
        num_fields: fields.len() as u32,
        is_unsafe: false,
    };
    let (rec_lparams, elim_lvl) = if elim_prop_only {
        (vec![], Level::zero())
    } else {
        let u = n("u");
        (vec![u.clone()], Level::param(u))
    };
    let motive_ty = pi(
        "t",
        BinderInfo::Default,
        ind_c.clone(),
        Expr::sort(elim_lvl),
    );
    let nfields = fields.len() as u32;
    let mut ctor_app = Expr::const_(ctor_name.clone(), vec![]);
    for i in 0..nfields {
        ctor_app = app(ctor_app, bv(nfields - 1 - i));
    }
    let mut minor_body = app(bv(nfields), ctor_app);
    for (fname, fty) in fields.iter().rev() {
        minor_body = pi(fname, BinderInfo::Default, fty.clone(), minor_body);
    }
    let rec_ty = pi(
        "motive",
        BinderInfo::Implicit,
        motive_ty.clone(),
        pi(
            ctor,
            BinderInfo::Default,
            minor_body.clone(),
            pi("t", BinderInfo::Default, ind_c, app(bv(2), bv(0))),
        ),
    );
    let mut rhs_body = bv(nfields);
    for i in 0..nfields {
        rhs_body = app(rhs_body, bv(nfields - 1 - i));
    }
    for (fname, fty) in fields.iter().rev() {
        rhs_body = lam(fname, BinderInfo::Default, fty.clone(), rhs_body);
    }
    let rhs = lam(
        "motive",
        BinderInfo::Default,
        motive_ty,
        lam(ctor, BinderInfo::Default, minor_body, rhs_body),
    );
    let k_flag = fields.is_empty() && !elim_prop_only && ind.base.type_ == prop();
    let rec = RecursorVal {
        base: cval(nn(name, "rec"), rec_lparams, rec_ty),
        all: vec![n(name)],
        num_params: 0,
        num_indices: 0,
        num_motives: 1,
        num_minors: 1,
        rules: vec![RecursorRule {
            ctor: ctor_name,
            nfields,
            rhs,
        }],
        k: k_flag,
        is_unsafe: false,
    };
    InductiveBlock {
        types: vec![ind],
        ctors: vec![ctor_val],
        recursors: vec![rec],
    }
}

/// Dependent 2-field structure `PSigma : Type | PSigma.mk (fst : A) (snd : Fam fst) : PSigma`.
pub fn psigma_block() -> InductiveBlock {
    let u_name = n("u");
    let u = Level::param(u_name.clone());
    let ps = cst("PSigma");
    let ind = InductiveVal {
        base: cval(n("PSigma"), vec![], sort1()),
        num_params: 0,
        num_indices: 0,
        all: vec![n("PSigma")],
        ctors: vec![nn("PSigma", "mk")],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    };
    let ctor_ty = pi(
        "fst",
        BinderInfo::Default,
        cst("A"),
        pi(
            "snd",
            BinderInfo::Default,
            app(cst("Fam"), bv(0)),
            ps.clone(),
        ),
    );
    let ctor = ConstructorVal {
        base: cval(nn("PSigma", "mk"), vec![], ctor_ty),
        induct: n("PSigma"),
        cidx: 0,
        num_params: 0,
        num_fields: 2,
        is_unsafe: false,
    };
    let motive_ty = pi("t", BinderInfo::Default, ps.clone(), Expr::sort(u));
    let minor_ty = pi(
        "fst",
        BinderInfo::Default,
        cst("A"),
        pi(
            "snd",
            BinderInfo::Default,
            app(cst("Fam"), bv(0)),
            app(bv(2), app2(cst2("PSigma", "mk"), bv(1), bv(0))),
        ),
    );
    let rec_ty = pi(
        "motive",
        BinderInfo::Implicit,
        motive_ty.clone(),
        pi(
            "mk",
            BinderInfo::Default,
            minor_ty.clone(),
            pi("t", BinderInfo::Default, ps, app(bv(2), bv(0))),
        ),
    );
    let rhs = lam(
        "motive",
        BinderInfo::Default,
        motive_ty,
        lam(
            "mk",
            BinderInfo::Default,
            minor_ty,
            lam(
                "fst",
                BinderInfo::Default,
                cst("A"),
                lam(
                    "snd",
                    BinderInfo::Default,
                    app(cst("Fam"), bv(0)),
                    app2(bv(2), bv(1), bv(0)),
                ),
            ),
        ),
    );
    let rec = RecursorVal {
        base: cval(nn("PSigma", "rec"), vec![u_name], rec_ty),
        all: vec![n("PSigma")],
        num_params: 0,
        num_indices: 0,
        num_motives: 1,
        num_minors: 1,
        rules: vec![RecursorRule {
            ctor: nn("PSigma", "mk"),
            nfields: 2,
            rhs,
        }],
        k: false,
        is_unsafe: false,
    };
    InductiveBlock {
        types: vec![ind],
        ctors: vec![ctor],
        recursors: vec![rec],
    }
}

/// Exact 4-row quotient initialization (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`).
pub fn exact_quotient_rows() -> Vec<QuotVal> {
    let quot = n("Quot");
    let quot_mk = nn("Quot", "mk");
    let u_name = n("u");
    let v_name = n("v");
    let u = Level::param(u_name.clone());
    let v = Level::param(v_name.clone());

    let quot_type = pi(
        "α",
        BinderInfo::Implicit,
        Expr::sort(u.clone()),
        arrow(arrow(bv(0), arrow(bv(1), prop())), Expr::sort(u.clone())),
    );
    let quot_app = |alpha: Expr, relation: Expr| {
        app2(Expr::const_(quot.clone(), vec![u.clone()]), alpha, relation)
    };
    let quot_mk_type = pi(
        "α",
        BinderInfo::Implicit,
        Expr::sort(u.clone()),
        pi(
            "r",
            BinderInfo::Default,
            arrow(bv(0), arrow(bv(1), prop())),
            pi("a", BinderInfo::Default, bv(1), quot_app(bv(2), bv(1))),
        ),
    );

    let eq_name = n("Eq");
    let soundness = pi(
        "a",
        BinderInfo::Default,
        bv(3),
        pi(
            "b",
            BinderInfo::Default,
            bv(4),
            arrow(
                app2(bv(4), bv(1), bv(0)),
                app3(
                    Expr::const_(eq_name, vec![v.clone()]),
                    bv(4),
                    app(bv(3), bv(2)),
                    app(bv(3), bv(1)),
                ),
            ),
        ),
    );
    let quot_lift_type = pi(
        "α",
        BinderInfo::Implicit,
        Expr::sort(u.clone()),
        pi(
            "r",
            BinderInfo::Implicit,
            arrow(bv(0), arrow(bv(1), prop())),
            pi(
                "β",
                BinderInfo::Implicit,
                Expr::sort(v.clone()),
                pi(
                    "f",
                    BinderInfo::Default,
                    arrow(bv(2), bv(1)),
                    arrow(
                        soundness,
                        arrow(
                            app2(Expr::const_(quot.clone(), vec![u.clone()]), bv(4), bv(3)),
                            bv(3),
                        ),
                    ),
                ),
            ),
        ),
    );

    let quot_ind_type = pi(
        "α",
        BinderInfo::Implicit,
        Expr::sort(u.clone()),
        pi(
            "r",
            BinderInfo::Implicit,
            arrow(bv(0), arrow(bv(1), prop())),
            pi(
                "β",
                BinderInfo::Implicit,
                arrow(
                    app2(Expr::const_(quot.clone(), vec![u.clone()]), bv(1), bv(0)),
                    prop(),
                ),
                pi(
                    "mk",
                    BinderInfo::Default,
                    pi(
                        "a",
                        BinderInfo::Default,
                        bv(2),
                        app(
                            bv(1),
                            app3(
                                Expr::const_(quot_mk.clone(), vec![u.clone()]),
                                bv(3),
                                bv(2),
                                bv(0),
                            ),
                        ),
                    ),
                    pi(
                        "q",
                        BinderInfo::Default,
                        app2(Expr::const_(quot.clone(), vec![u.clone()]), bv(3), bv(2)),
                        app(bv(2), bv(0)),
                    ),
                ),
            ),
        ),
    );

    vec![
        QuotVal {
            base: cval(quot, vec![u_name.clone()], quot_type),
            kind: QuotKind::Type,
        },
        QuotVal {
            base: cval(quot_mk, vec![u_name.clone()], quot_mk_type),
            kind: QuotKind::Ctor,
        },
        QuotVal {
            base: cval(
                nn("Quot", "lift"),
                vec![u_name.clone(), v_name],
                quot_lift_type,
            ),
            kind: QuotKind::Lift,
        },
        QuotVal {
            base: cval(nn("Quot", "ind"), vec![u_name], quot_ind_type),
            kind: QuotKind::Ind,
        },
    ]
}

/// Exact `MyList : Type → Type` inductive block (for KR-608 nested inductive).
pub fn mylist_block() -> InductiveBlock {
    let u_name = n("u");
    let u = Level::param(u_name.clone());
    let ml = |alpha: Expr| app(cst("MyList"), alpha);
    let ind = InductiveVal {
        base: cval(
            n("MyList"),
            vec![],
            pi("α", BinderInfo::Default, sort1(), sort1()),
        ),
        num_params: 1,
        num_indices: 0,
        all: vec![n("MyList")],
        ctors: vec![nn("MyList", "nil"), nn("MyList", "cons")],
        num_nested: 0,
        is_rec: true,
        is_unsafe: false,
        is_reflexive: false,
    };
    let nil = ConstructorVal {
        base: cval(
            nn("MyList", "nil"),
            vec![],
            pi("α", BinderInfo::Default, sort1(), ml(bv(0))),
        ),
        induct: n("MyList"),
        cidx: 0,
        num_params: 1,
        num_fields: 0,
        is_unsafe: false,
    };
    let cons = ConstructorVal {
        base: cval(
            nn("MyList", "cons"),
            vec![],
            pi(
                "α",
                BinderInfo::Default,
                sort1(),
                pi(
                    "head",
                    BinderInfo::Default,
                    bv(0),
                    pi("tail", BinderInfo::Default, ml(bv(1)), ml(bv(2))),
                ),
            ),
        ),
        induct: n("MyList"),
        cidx: 1,
        num_params: 1,
        num_fields: 2,
        is_unsafe: false,
    };
    // MyList.rec.{u} : ∀ {α : Type} {motive : MyList α → Sort u},
    //   motive (MyList.nil α) →
    //   ((head : α) → (tail : MyList α) → motive tail → motive (MyList.cons α head tail)) →
    //   (t : MyList α) → motive t
    let motive_ty = pi("t", BinderInfo::Default, ml(bv(0)), Expr::sort(u.clone()));
    let nil_m_ty = app(bv(0), app(cst2("MyList", "nil"), bv(1)));
    let cons_m_ty = pi(
        "head",
        BinderInfo::Default,
        bv(2),
        pi(
            "tail",
            BinderInfo::Default,
            ml(bv(3)),
            pi(
                "tail_ih",
                BinderInfo::Default,
                app(bv(3), bv(0)),
                app(bv(4), app3(cst2("MyList", "cons"), bv(5), bv(2), bv(1))),
            ),
        ),
    );
    let rec_ty = pi(
        "α",
        BinderInfo::Implicit,
        sort1(),
        pi(
            "motive",
            BinderInfo::Implicit,
            motive_ty.clone(),
            pi(
                "nil",
                BinderInfo::Default,
                nil_m_ty.clone(),
                pi(
                    "cons",
                    BinderInfo::Default,
                    cons_m_ty.clone(),
                    pi("t", BinderInfo::Default, ml(bv(3)), app(bv(3), bv(0))),
                ),
            ),
        ),
    );
    let nil_rhs = lam(
        "α",
        BinderInfo::Default,
        sort1(),
        lam(
            "motive",
            BinderInfo::Default,
            motive_ty.clone(),
            lam(
                "nil",
                BinderInfo::Default,
                nil_m_ty.clone(),
                lam("cons", BinderInfo::Default, cons_m_ty.clone(), bv(1)),
            ),
        ),
    );
    // In cons_rhs: α=#5, motive=#4, nil=#3, cons=#2, head=#1, tail=#0
    let rec_call = app5(
        Expr::const_(nn("MyList", "rec"), vec![u]),
        bv(5),
        bv(4),
        bv(3),
        bv(2),
        bv(0),
    );
    let cons_rhs = lam(
        "α",
        BinderInfo::Default,
        sort1(),
        lam(
            "motive",
            BinderInfo::Default,
            motive_ty,
            lam(
                "nil",
                BinderInfo::Default,
                nil_m_ty,
                lam(
                    "cons",
                    BinderInfo::Default,
                    cons_m_ty,
                    lam(
                        "head",
                        BinderInfo::Default,
                        bv(3),
                        lam(
                            "tail",
                            BinderInfo::Default,
                            ml(bv(4)),
                            app3(bv(2), bv(1), bv(0), rec_call),
                        ),
                    ),
                ),
            ),
        ),
    );
    let rec = RecursorVal {
        base: cval(nn("MyList", "rec"), vec![u_name], rec_ty),
        all: vec![n("MyList")],
        num_params: 1,
        num_indices: 0,
        num_motives: 1,
        num_minors: 2,
        rules: vec![
            RecursorRule {
                ctor: nn("MyList", "nil"),
                nfields: 0,
                rhs: nil_rhs,
            },
            RecursorRule {
                ctor: nn("MyList", "cons"),
                nfields: 2,
                rhs: cons_rhs,
            },
        ],
        k: false,
        is_unsafe: false,
    };
    InductiveBlock {
        types: vec![ind],
        ctors: vec![nil, cons],
        recursors: vec![rec],
    }
}

/// Exact nested inductive `MyTree | node : MyList MyTree → MyTree` with restored recursors `rec` + `rec_1`.
pub fn mytree_nested_block() -> InductiveBlock {
    let tree = cst("MyTree");
    let mlt = app(cst("MyList"), tree.clone());
    let u_name = n("u");
    let u = Level::param(u_name.clone());
    let ind = InductiveVal {
        base: cval(n("MyTree"), vec![], sort1()),
        num_params: 0,
        num_indices: 0,
        all: vec![n("MyTree")],
        ctors: vec![nn("MyTree", "node")],
        num_nested: 1,
        is_rec: true,
        is_unsafe: false,
        is_reflexive: false,
    };
    let node = ConstructorVal {
        base: cval(
            nn("MyTree", "node"),
            vec![],
            pi("l", BinderInfo::Default, mlt.clone(), tree.clone()),
        ),
        induct: n("MyTree"),
        cidx: 0,
        num_params: 0,
        num_fields: 1,
        is_unsafe: false,
    };
    let motive_1_ty = pi(
        "t",
        BinderInfo::Default,
        tree.clone(),
        Expr::sort(u.clone()),
    );
    let motive_2_ty = pi("t", BinderInfo::Default, mlt.clone(), Expr::sort(u.clone()));
    let node_minor_ty = pi(
        "l",
        BinderInfo::Default,
        mlt.clone(),
        pi(
            "l_ih",
            BinderInfo::Default,
            app(bv(1), bv(0)),
            app(bv(3), app(cst2("MyTree", "node"), bv(1))),
        ),
    );
    let nil_minor_ty = app(bv(1), app(cst2("MyList", "nil"), tree.clone()));
    let cons_minor_ty = pi(
        "head",
        BinderInfo::Default,
        tree.clone(),
        pi(
            "tail",
            BinderInfo::Default,
            mlt.clone(),
            pi(
                "head_ih",
                BinderInfo::Default,
                app(bv(5), bv(1)),
                pi(
                    "tail_ih",
                    BinderInfo::Default,
                    app(bv(5), bv(1)),
                    app(
                        bv(6),
                        app3(cst2("MyList", "cons"), tree.clone(), bv(3), bv(2)),
                    ),
                ),
            ),
        ),
    );
    let telescope = |major_ty: Expr, result_motive_at: u32| {
        pi(
            "motive_1",
            BinderInfo::Implicit,
            motive_1_ty.clone(),
            pi(
                "motive_2",
                BinderInfo::Implicit,
                motive_2_ty.clone(),
                pi(
                    "node",
                    BinderInfo::Default,
                    node_minor_ty.clone(),
                    pi(
                        "nil",
                        BinderInfo::Default,
                        nil_minor_ty.clone(),
                        pi(
                            "cons",
                            BinderInfo::Default,
                            cons_minor_ty.clone(),
                            pi(
                                "t",
                                BinderInfo::Default,
                                major_ty,
                                app(bv(result_motive_at), bv(0)),
                            ),
                        ),
                    ),
                ),
            ),
        )
    };
    let rec_ty = telescope(tree.clone(), 5);
    let rec_1_ty = telescope(mlt.clone(), 4);
    let lam5 = |body: Expr, field_lams: &[(&str, Expr)]| {
        let mut inner = body;
        for (fname, ty) in field_lams.iter().rev() {
            inner = lam(fname, BinderInfo::Default, ty.clone(), inner);
        }
        lam(
            "motive_1",
            BinderInfo::Default,
            motive_1_ty.clone(),
            lam(
                "motive_2",
                BinderInfo::Default,
                motive_2_ty.clone(),
                lam(
                    "node",
                    BinderInfo::Default,
                    node_minor_ty.clone(),
                    lam(
                        "nil",
                        BinderInfo::Default,
                        nil_minor_ty.clone(),
                        lam("cons", BinderInfo::Default, cons_minor_ty.clone(), inner),
                    ),
                ),
            ),
        )
    };
    let rec_call = |rec_name: &str, args: &[u32]| {
        let mut out = Expr::const_(nn("MyTree", rec_name), vec![u.clone()]);
        for a in args {
            out = app(out, bv(*a));
        }
        out
    };
    let node_rhs = lam5(
        app2(bv(3), bv(0), rec_call("rec_1", &[5, 4, 3, 2, 1, 0])),
        &[("l", mlt.clone())],
    );
    let nil_rhs = lam5(bv(1), &[]);
    let cons_rhs = lam5(
        app4(
            bv(2),
            bv(1),
            bv(0),
            rec_call("rec", &[6, 5, 4, 3, 2, 1]),
            rec_call("rec_1", &[6, 5, 4, 3, 2, 0]),
        ),
        &[("head", tree), ("tail", mlt)],
    );
    let mk_rec = |rname: Name, ty: Expr, rules: Vec<RecursorRule>| RecursorVal {
        base: cval(rname, vec![u_name.clone()], ty),
        all: vec![n("MyTree")],
        num_params: 0,
        num_indices: 0,
        num_motives: 2,
        num_minors: 3,
        rules,
        k: false,
        is_unsafe: false,
    };
    let rec = mk_rec(
        nn("MyTree", "rec"),
        rec_ty,
        vec![RecursorRule {
            ctor: nn("MyTree", "node"),
            nfields: 1,
            rhs: node_rhs,
        }],
    );
    let rec_1 = mk_rec(
        nn("MyTree", "rec_1"),
        rec_1_ty,
        vec![
            RecursorRule {
                ctor: nn("MyList", "nil"),
                nfields: 0,
                rhs: nil_rhs,
            },
            RecursorRule {
                ctor: nn("MyList", "cons"),
                nfields: 2,
                rhs: cons_rhs,
            },
        ],
    );
    InductiveBlock {
        types: vec![ind],
        ctors: vec![node],
        recursors: vec![rec, rec_1],
    }
}

/// 2-type mutual block `M1 (α : Type) : Type`, `M2 (α : Type) : Type` sharing parameter `(α : Type)`.
pub fn mutual_inductive_block(m2_param_ty: Expr, m2_result_sort: Expr) -> InductiveBlock {
    let m1 = |a: Expr| app(cst("M1"), a);
    let m2 = |a: Expr| app(cst("M2"), a);
    let u_name = n("u");
    let u = Level::param(u_name.clone());

    let ind1 = InductiveVal {
        base: cval(
            n("M1"),
            vec![],
            pi("α", BinderInfo::Default, sort1(), sort1()),
        ),
        num_params: 1,
        num_indices: 0,
        all: vec![n("M1"), n("M2")],
        ctors: vec![nn("M1", "mk")],
        num_nested: 0,
        is_rec: true,
        is_unsafe: false,
        is_reflexive: false,
    };
    let ind2 = InductiveVal {
        base: cval(
            n("M2"),
            vec![],
            pi(
                "α",
                BinderInfo::Default,
                m2_param_ty.clone(),
                m2_result_sort,
            ),
        ),
        num_params: 1,
        num_indices: 0,
        all: vec![n("M1"), n("M2")],
        ctors: vec![nn("M2", "base"), nn("M2", "step")],
        num_nested: 0,
        is_rec: true,
        is_unsafe: false,
        is_reflexive: false,
    };
    let c1 = ConstructorVal {
        base: cval(
            nn("M1", "mk"),
            vec![],
            pi(
                "α",
                BinderInfo::Default,
                sort1(),
                pi("y", BinderInfo::Default, m2(bv(0)), m1(bv(1))),
            ),
        ),
        induct: n("M1"),
        cidx: 0,
        num_params: 1,
        num_fields: 1,
        is_unsafe: false,
    };
    let c2_base = ConstructorVal {
        base: cval(
            nn("M2", "base"),
            vec![],
            pi("α", BinderInfo::Default, m2_param_ty.clone(), m2(bv(0))),
        ),
        induct: n("M2"),
        cidx: 0,
        num_params: 1,
        num_fields: 0,
        is_unsafe: false,
    };
    let c2_step = ConstructorVal {
        base: cval(
            nn("M2", "step"),
            vec![],
            pi(
                "α",
                BinderInfo::Default,
                m2_param_ty,
                pi("x", BinderInfo::Default, m1(bv(0)), m2(bv(1))),
            ),
        ),
        induct: n("M2"),
        cidx: 1,
        num_params: 1,
        num_fields: 1,
        is_unsafe: false,
    };
    // Shared telescope: {α : Type} {motive_1 : M1 α → Sort u} {motive_2 : M2 α → Sort u}
    //   (mk : (y : M2 α) → motive_2 y → motive_1 (M1.mk α y))
    //   (base : motive_2 (M2.base α))
    //   (step : (x : M1 α) → motive_1 x → motive_2 (M2.step α x))
    let m1_ty = pi("t", BinderInfo::Default, m1(bv(0)), Expr::sort(u.clone()));
    let m2_ty = pi("t", BinderInfo::Default, m2(bv(1)), Expr::sort(u.clone()));
    // At mk: α=#2, m1=#1, m2=#0
    let mk_ty = pi(
        "y",
        BinderInfo::Default,
        m2(bv(2)),
        pi(
            "y_ih",
            BinderInfo::Default,
            app(bv(1), bv(0)),
            app(bv(3), app2(cst2("M1", "mk"), bv(4), bv(1))),
        ),
    );
    // At base: α=#3, m1=#2, m2=#1, mk=#0
    let base_ty = app(bv(1), app(cst2("M2", "base"), bv(3)));
    // At step: α=#4, m1=#3, m2=#2, mk=#1, base=#0
    let step_ty = pi(
        "x",
        BinderInfo::Default,
        m1(bv(4)),
        pi(
            "x_ih",
            BinderInfo::Default,
            app(bv(4), bv(0)),
            app(bv(4), app2(cst2("M2", "step"), bv(6), bv(1))),
        ),
    );
    let rec_type = |major: Expr, motive_idx: u32| {
        pi(
            "α",
            BinderInfo::Implicit,
            sort1(),
            pi(
                "motive_1",
                BinderInfo::Implicit,
                m1_ty.clone(),
                pi(
                    "motive_2",
                    BinderInfo::Implicit,
                    m2_ty.clone(),
                    pi(
                        "mk",
                        BinderInfo::Default,
                        mk_ty.clone(),
                        pi(
                            "base",
                            BinderInfo::Default,
                            base_ty.clone(),
                            pi(
                                "step",
                                BinderInfo::Default,
                                step_ty.clone(),
                                pi("t", BinderInfo::Default, major, app(bv(motive_idx), bv(0))),
                            ),
                        ),
                    ),
                ),
            ),
        )
    };
    let wrap6 = |inner: Expr| {
        lam(
            "α",
            BinderInfo::Default,
            sort1(),
            lam(
                "motive_1",
                BinderInfo::Default,
                m1_ty.clone(),
                lam(
                    "motive_2",
                    BinderInfo::Default,
                    m2_ty.clone(),
                    lam(
                        "mk",
                        BinderInfo::Default,
                        mk_ty.clone(),
                        lam(
                            "base",
                            BinderInfo::Default,
                            base_ty.clone(),
                            lam("step", BinderInfo::Default, step_ty.clone(), inner),
                        ),
                    ),
                ),
            ),
        )
    };
    let call_rec = |rname: Name, args: &[u32]| {
        let mut out = Expr::const_(rname, vec![u.clone()]);
        for a in args {
            out = app(out, bv(*a));
        }
        out
    };
    // In mk_rhs: α=#6, m1=#5, m2=#4, mk=#3, base=#2, step=#1, y=#0
    let mk_rhs = wrap6(lam(
        "y",
        BinderInfo::Default,
        m2(bv(5)),
        app2(
            bv(3),
            bv(0),
            call_rec(nn("M2", "rec"), &[6, 5, 4, 3, 2, 1, 0]),
        ),
    ));
    let base_rhs = wrap6(bv(1));
    // In step_rhs: α=#6, m1=#5, m2=#4, mk=#3, base=#2, step=#1, x=#0
    let step_rhs = wrap6(lam(
        "x",
        BinderInfo::Default,
        m1(bv(5)),
        app2(
            bv(1),
            bv(0),
            call_rec(nn("M1", "rec"), &[6, 5, 4, 3, 2, 1, 0]),
        ),
    ));
    let rec1 = RecursorVal {
        base: cval(
            nn("M1", "rec"),
            vec![u_name.clone()],
            rec_type(m1(bv(5)), 5),
        ),
        all: vec![n("M1"), n("M2")],
        num_params: 1,
        num_indices: 0,
        num_motives: 2,
        num_minors: 3,
        rules: vec![RecursorRule {
            ctor: nn("M1", "mk"),
            nfields: 1,
            rhs: mk_rhs,
        }],
        k: false,
        is_unsafe: false,
    };
    let rec2 = RecursorVal {
        base: cval(nn("M2", "rec"), vec![u_name], rec_type(m2(bv(5)), 4)),
        all: vec![n("M1"), n("M2")],
        num_params: 1,
        num_indices: 0,
        num_motives: 2,
        num_minors: 3,
        rules: vec![
            RecursorRule {
                ctor: nn("M2", "base"),
                nfields: 0,
                rhs: base_rhs,
            },
            RecursorRule {
                ctor: nn("M2", "step"),
                nfields: 1,
                rhs: step_rhs,
            },
        ],
        k: false,
        is_unsafe: false,
    };
    InductiveBlock {
        types: vec![ind1, ind2],
        ctors: vec![c1, c2_base, c2_step],
        recursors: vec![rec1, rec2],
    }
}

/// Reflexive inductive `RTree : Type | leaf : RTree | node : (Nat → RTree) → RTree`.
pub fn rtree_block() -> InductiveBlock {
    let rt = cst("RTree");
    let nat_to_rt = pi("x", BinderInfo::Default, cst("Nat"), rt.clone());
    let u_name = n("u");
    let u = Level::param(u_name.clone());
    let ind = InductiveVal {
        base: cval(n("RTree"), vec![], sort1()),
        num_params: 0,
        num_indices: 0,
        all: vec![n("RTree")],
        ctors: vec![nn("RTree", "leaf"), nn("RTree", "node")],
        num_nested: 0,
        is_rec: true,
        is_unsafe: false,
        is_reflexive: true,
    };
    let leaf = ConstructorVal {
        base: cval(nn("RTree", "leaf"), vec![], rt.clone()),
        induct: n("RTree"),
        cidx: 0,
        num_params: 0,
        num_fields: 0,
        is_unsafe: false,
    };
    let node = ConstructorVal {
        base: cval(
            nn("RTree", "node"),
            vec![],
            pi("a", BinderInfo::Default, nat_to_rt.clone(), rt.clone()),
        ),
        induct: n("RTree"),
        cidx: 1,
        num_params: 0,
        num_fields: 1,
        is_unsafe: false,
    };
    let motive_ty = pi("t", BinderInfo::Default, rt.clone(), Expr::sort(u.clone()));
    let leaf_ty = app(bv(0), cst2("RTree", "leaf"));
    let node_ty = pi(
        "a",
        BinderInfo::Default,
        nat_to_rt.clone(),
        pi(
            "a_ih",
            BinderInfo::Default,
            pi(
                "x",
                BinderInfo::Default,
                cst("Nat"),
                app(bv(3), app(bv(1), bv(0))),
            ),
            app(bv(3), app(cst2("RTree", "node"), bv(1))),
        ),
    );
    let rec_ty = pi(
        "motive",
        BinderInfo::Implicit,
        motive_ty.clone(),
        pi(
            "leaf",
            BinderInfo::Default,
            leaf_ty.clone(),
            pi(
                "node",
                BinderInfo::Default,
                node_ty.clone(),
                pi("t", BinderInfo::Default, rt, app(bv(3), bv(0))),
            ),
        ),
    );
    let leaf_rhs = lam(
        "motive",
        BinderInfo::Default,
        motive_ty.clone(),
        lam(
            "leaf",
            BinderInfo::Default,
            leaf_ty.clone(),
            lam("node", BinderInfo::Default, node_ty.clone(), bv(1)),
        ),
    );
    let ih = lam(
        "x",
        BinderInfo::Default,
        cst("Nat"),
        app4(
            Expr::const_(nn("RTree", "rec"), vec![u]),
            bv(4),
            bv(3),
            bv(2),
            app(bv(1), bv(0)),
        ),
    );
    let node_rhs = lam(
        "motive",
        BinderInfo::Default,
        motive_ty,
        lam(
            "leaf",
            BinderInfo::Default,
            leaf_ty,
            lam(
                "node",
                BinderInfo::Default,
                node_ty,
                lam("a", BinderInfo::Default, nat_to_rt, app2(bv(1), bv(0), ih)),
            ),
        ),
    );
    let rec = RecursorVal {
        base: cval(nn("RTree", "rec"), vec![u_name], rec_ty),
        all: vec![n("RTree")],
        num_params: 0,
        num_indices: 0,
        num_motives: 1,
        num_minors: 2,
        rules: vec![
            RecursorRule {
                ctor: nn("RTree", "leaf"),
                nfields: 0,
                rhs: leaf_rhs,
            },
            RecursorRule {
                ctor: nn("RTree", "node"),
                nfields: 1,
                rhs: node_rhs,
            },
        ],
        k: false,
        is_unsafe: false,
    };
    InductiveBlock {
        types: vec![ind],
        ctors: vec![leaf, node],
        recursors: vec![rec],
    }
}

/// 2-constructor Prop inductive `MyOr (P Q : Prop) : Prop | inl : P → MyOr P Q | inr : Q → MyOr P Q`.
/// Elimination is strictly restricted to Prop (`level_params = []`, `elim = 0`).
pub fn myor_block(illegal_large_elim: bool) -> InductiveBlock {
    let myor = app2(cst("MyOr"), bv(1), bv(0));
    let ind = InductiveVal {
        base: cval(
            n("MyOr"),
            vec![],
            pi(
                "a",
                BinderInfo::Default,
                prop(),
                pi("b", BinderInfo::Default, prop(), prop()),
            ),
        ),
        num_params: 2,
        num_indices: 0,
        all: vec![n("MyOr")],
        ctors: vec![nn("MyOr", "inl"), nn("MyOr", "inr")],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    };
    let inl = ConstructorVal {
        base: cval(
            nn("MyOr", "inl"),
            vec![],
            pi(
                "a",
                BinderInfo::Default,
                prop(),
                pi(
                    "b",
                    BinderInfo::Default,
                    prop(),
                    pi(
                        "h",
                        BinderInfo::Default,
                        bv(1),
                        app2(cst("MyOr"), bv(2), bv(1)),
                    ),
                ),
            ),
        ),
        induct: n("MyOr"),
        cidx: 0,
        num_params: 2,
        num_fields: 1,
        is_unsafe: false,
    };
    let inr = ConstructorVal {
        base: cval(
            nn("MyOr", "inr"),
            vec![],
            pi(
                "a",
                BinderInfo::Default,
                prop(),
                pi(
                    "b",
                    BinderInfo::Default,
                    prop(),
                    pi(
                        "h",
                        BinderInfo::Default,
                        bv(0),
                        app2(cst("MyOr"), bv(2), bv(1)),
                    ),
                ),
            ),
        ),
        induct: n("MyOr"),
        cidx: 1,
        num_params: 2,
        num_fields: 1,
        is_unsafe: false,
    };
    let (rec_lparams, elim_lvl) = if illegal_large_elim {
        let u = n("u");
        (vec![u.clone()], Level::param(u))
    } else {
        (vec![], Level::zero())
    };
    // Context: a=#1, b=#0
    let motive_ty = pi("t", BinderInfo::Default, myor, Expr::sort(elim_lvl));
    // Context at inl_m: a=#2, b=#1, motive=#0
    let inl_ty = pi(
        "h",
        BinderInfo::Default,
        bv(2),
        app(bv(1), app3(cst2("MyOr", "inl"), bv(3), bv(2), bv(0))),
    );
    // Context at inr_m: a=#3, b=#2, motive=#1, inl=#0
    let inr_ty = pi(
        "h",
        BinderInfo::Default,
        bv(2),
        app(bv(2), app3(cst2("MyOr", "inr"), bv(4), bv(3), bv(0))),
    );
    let rec_ty = pi(
        "a",
        BinderInfo::Implicit,
        prop(),
        pi(
            "b",
            BinderInfo::Implicit,
            prop(),
            pi(
                "motive",
                BinderInfo::Implicit,
                motive_ty.clone(),
                pi(
                    "inl",
                    BinderInfo::Default,
                    inl_ty.clone(),
                    pi(
                        "inr",
                        BinderInfo::Default,
                        inr_ty.clone(),
                        pi(
                            "t",
                            BinderInfo::Default,
                            app2(cst("MyOr"), bv(4), bv(3)),
                            app(bv(3), bv(0)),
                        ),
                    ),
                ),
            ),
        ),
    );
    let wrap5 = |inner: Expr| {
        lam(
            "a",
            BinderInfo::Default,
            prop(),
            lam(
                "b",
                BinderInfo::Default,
                prop(),
                lam(
                    "motive",
                    BinderInfo::Default,
                    motive_ty.clone(),
                    lam(
                        "inl",
                        BinderInfo::Default,
                        inl_ty.clone(),
                        lam("inr", BinderInfo::Default, inr_ty.clone(), inner),
                    ),
                ),
            ),
        )
    };
    let inl_rhs = wrap5(lam("h", BinderInfo::Default, bv(4), app(bv(2), bv(0))));
    let inr_rhs = wrap5(lam("h", BinderInfo::Default, bv(3), app(bv(1), bv(0))));
    let rec = RecursorVal {
        base: cval(nn("MyOr", "rec"), rec_lparams, rec_ty),
        all: vec![n("MyOr")],
        num_params: 2,
        num_indices: 0,
        num_motives: 1,
        num_minors: 2,
        rules: vec![
            RecursorRule {
                ctor: nn("MyOr", "inl"),
                nfields: 1,
                rhs: inl_rhs,
            },
            RecursorRule {
                ctor: nn("MyOr", "inr"),
                nfields: 1,
                rhs: inr_rhs,
            },
        ],
        k: false,
        is_unsafe: false,
    };
    InductiveBlock {
        types: vec![ind],
        ctors: vec![inl, inr],
        recursors: vec![rec],
    }
}

/// Universe-polymorphic `PolyBox.{u} (α : Type u) : Type u | mk : α → PolyBox.{u} α`
/// whose recursor receives collision-avoided fresh elimination level `u_1` (KR-702).
pub fn polybox_block() -> InductiveBlock {
    let u_name = n("u");
    let u1_name = n("u_1");
    let u = Level::param(u_name.clone());
    let u_succ = Level::succ(u.clone()).expect("u+1");
    let u1 = Level::param(u1_name.clone());
    let pb = |a: Expr| app(Expr::const_(n("PolyBox"), vec![u.clone()]), a);
    let ind = InductiveVal {
        base: cval(
            n("PolyBox"),
            vec![u_name.clone()],
            pi(
                "α",
                BinderInfo::Default,
                Expr::sort(u_succ.clone()),
                Expr::sort(u_succ.clone()),
            ),
        ),
        num_params: 1,
        num_indices: 0,
        all: vec![n("PolyBox")],
        ctors: vec![nn("PolyBox", "mk")],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    };
    let mk = ConstructorVal {
        base: cval(
            nn("PolyBox", "mk"),
            vec![u_name.clone()],
            pi(
                "α",
                BinderInfo::Default,
                Expr::sort(u_succ.clone()),
                pi("val", BinderInfo::Default, bv(0), pb(bv(1))),
            ),
        ),
        induct: n("PolyBox"),
        cidx: 0,
        num_params: 1,
        num_fields: 1,
        is_unsafe: false,
    };
    let motive_ty = pi("t", BinderInfo::Default, pb(bv(0)), Expr::sort(u1));
    let mk_minor_ty = pi(
        "val",
        BinderInfo::Default,
        bv(1),
        app(
            bv(1),
            app2(
                Expr::const_(nn("PolyBox", "mk"), vec![u.clone()]),
                bv(2),
                bv(0),
            ),
        ),
    );
    let rec_ty = pi(
        "α",
        BinderInfo::Implicit,
        Expr::sort(u_succ.clone()),
        pi(
            "motive",
            BinderInfo::Implicit,
            motive_ty.clone(),
            pi(
                "mk",
                BinderInfo::Default,
                mk_minor_ty.clone(),
                pi("t", BinderInfo::Default, pb(bv(2)), app(bv(2), bv(0))),
            ),
        ),
    );
    let rhs = lam(
        "α",
        BinderInfo::Default,
        Expr::sort(u_succ),
        lam(
            "motive",
            BinderInfo::Default,
            motive_ty,
            lam(
                "mk",
                BinderInfo::Default,
                mk_minor_ty,
                lam("val", BinderInfo::Default, bv(2), app(bv(1), bv(0))),
            ),
        ),
    );
    let rec = RecursorVal {
        base: cval(nn("PolyBox", "rec"), vec![u1_name, u_name], rec_ty),
        all: vec![n("PolyBox")],
        num_params: 1,
        num_indices: 0,
        num_motives: 1,
        num_minors: 1,
        rules: vec![RecursorRule {
            ctor: nn("PolyBox", "mk"),
            nfields: 1,
            rhs,
        }],
        k: false,
        is_unsafe: false,
    };
    InductiveBlock {
        types: vec![ind],
        ctors: vec![mk],
        recursors: vec![rec],
    }
}

/// Indexed inductive `IdxBox : Nat → Type | mk (n : Nat) : IdxBox n` (KR-605).
/// When `bad_index_mentions_self` is true, `IdxBox.mk` puts `IdxBox` inside an index
/// argument (`IdxOf (IdxBox 0)`), violating KR-605 `is_valid_ind_app`.
pub fn idxbox_block(bad_index_mentions_self: bool) -> InductiveBlock {
    let ind_ty = pi("n", BinderInfo::Default, cst("Nat"), sort1());
    let ind = InductiveVal {
        base: cval(n("IdxBox"), vec![], ind_ty),
        num_params: 0,
        num_indices: 1,
        all: vec![n("IdxBox")],
        ctors: vec![nn("IdxBox", "mk")],
        num_nested: 0,
        is_rec: bad_index_mentions_self,
        is_unsafe: false,
        is_reflexive: false,
    };
    let ctor_ty = if bad_index_mentions_self {
        // mk (x : IdxBox Nat.zero) : IdxBox (IdxOf Type (IdxBox Nat.zero))
        pi(
            "x",
            BinderInfo::Default,
            app(cst("IdxBox"), cst2("Nat", "zero")),
            app(
                cst("IdxBox"),
                app(cst("IdxOf"), app(cst("IdxBox"), cst2("Nat", "zero"))),
            ),
        )
    } else {
        pi(
            "n",
            BinderInfo::Default,
            cst("Nat"),
            app(cst("IdxBox"), bv(0)),
        )
    };
    let mk = ConstructorVal {
        base: cval(nn("IdxBox", "mk"), vec![], ctor_ty),
        induct: n("IdxBox"),
        cidx: 0,
        num_params: 0,
        num_fields: 1,
        is_unsafe: false,
    };
    let u_name = n("u");
    let u = Level::param(u_name.clone());
    let motive_ty = pi(
        "n",
        BinderInfo::Default,
        cst("Nat"),
        pi(
            "t",
            BinderInfo::Default,
            app(cst("IdxBox"), bv(0)),
            Expr::sort(u),
        ),
    );
    let minor_ty = pi(
        "n",
        BinderInfo::Default,
        cst("Nat"),
        app2(bv(1), bv(0), app(cst2("IdxBox", "mk"), bv(0))),
    );
    let rec_ty = pi(
        "motive",
        BinderInfo::Implicit,
        motive_ty.clone(),
        pi(
            "mk",
            BinderInfo::Default,
            minor_ty.clone(),
            pi(
                "n",
                BinderInfo::Implicit,
                cst("Nat"),
                pi(
                    "t",
                    BinderInfo::Default,
                    app(cst("IdxBox"), bv(0)),
                    app2(bv(3), bv(1), bv(0)),
                ),
            ),
        ),
    );
    let rhs = lam(
        "motive",
        BinderInfo::Default,
        motive_ty,
        lam(
            "mk",
            BinderInfo::Default,
            minor_ty,
            lam("n", BinderInfo::Default, cst("Nat"), app(bv(1), bv(0))),
        ),
    );
    let rec = RecursorVal {
        base: cval(nn("IdxBox", "rec"), vec![u_name], rec_ty),
        all: vec![n("IdxBox")],
        num_params: 0,
        num_indices: 1,
        num_motives: 1,
        num_minors: 1,
        rules: vec![RecursorRule {
            ctor: nn("IdxBox", "mk"),
            nfields: 1,
            rhs,
        }],
        k: false,
        is_unsafe: false,
    };
    InductiveBlock {
        types: vec![ind],
        ctors: vec![mk],
        recursors: vec![rec],
    }
}
