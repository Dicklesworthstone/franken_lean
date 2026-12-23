//! Auto-bound implicits in source declaration headers (`withAutoBoundImplicit`,
//! `addAutoBoundImplicits`, Lean/Elab/Term/TermElabM.lean:1932-2058).
//! Earlier cases record their own pinned v4.32.0 observations below. Additional carrier
//! cases exercise the vendored header rules through native admission; their separate
//! Reference comparison runs only when the pinned binary is available.
#![forbid(unsafe_code)]
use fln::{Budget, Engine, EngineAdmissionLimits, KVMap, Name, SourceCheckLimits};
use fln_core::expr::{BinderInfo, Expr, ExprNode};

fn limits() -> EngineAdmissionLimits {
    EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024))
}
fn engine() -> Engine {
    Engine::with_source_seed(limits())
        .unwrap()
        .into_complete()
        .unwrap()
}
fn checked(source: &str) -> Engine {
    engine()
        .check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        )
        .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
        .into_complete()
        .unwrap()
        .engine
}
fn refused(source: &str) -> String {
    let base = engine();
    let root = base.logical_root(&KVMap::new());
    let Err(error) = base.check_source_files(
        &[source.as_bytes()],
        &KVMap::new(),
        SourceCheckLimits::new(limits()),
    ) else {
        panic!("accepted: {source}");
    };
    assert_eq!(base.logical_root(&KVMap::new()), root);
    format!("{error:?} {error}")
}
/// The leading binders of a declaration's type: name, style and domain.
fn binders(engine: &Engine, name: &str, count: usize) -> Vec<(String, BinderInfo, Expr)> {
    let info = engine
        .environment()
        .find(&Name::from_components(name.split('.')))
        .unwrap_or_else(|| panic!("{name} not declared"));
    let mut type_ = &info.constant_val().type_;
    let mut found = Vec::new();
    for _ in 0..count {
        let ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = type_.node()
        else {
            panic!("{name}: fewer than {count} binders");
        };
        found.push((
            binder_name.to_display_string(),
            *binder_info,
            binder_type.clone(),
        ));
        type_ = body;
    }
    found
}
fn constant(name: &str) -> Expr {
    Expr::const_(Name::from_components([name]), vec![])
}

/// `@idα : {α : Sort u_1} → α → α`, `@vlen : {α : Type} → {n : Nat} → Vec α n → Nat`: each
/// unknown header name becomes a leading implicit binder, in order of appearance, typed by its use.
#[test]
fn unknown_header_names_become_leading_implicit_binders() {
    let engine = checked(
        "inductive Vec (A : Type) : Nat → Type where\n  | nil : Vec A 0\n  | cons (n : Nat) (x : A) (xs : Vec A n) : Vec A (n + 1)\n\
         def idα (x : α) : α := x\n\
         theorem idα_ok : idα (3 : Nat) = 3 := rfl\n\
         def vlen (v : Vec α n) : Nat := n\n\
         theorem vlen_ok : vlen (Vec.cons 0 true Vec.nil) = 1 := rfl\n",
    );
    let id = binders(&engine, "idα", 2);
    assert_eq!(id[0].0, "α");
    assert_eq!(id[0].1, BinderInfo::Implicit);
    assert!(
        matches!(id[0].2.node(), ExprNode::Sort { .. }),
        "{:?}",
        id[0].2
    );
    assert_eq!(id[1].1, BinderInfo::Default);
    let vlen = binders(&engine, "vlen", 3);
    assert_eq!(
        vlen.iter()
            .map(|(name, style, _)| (name.as_str(), *style))
            .collect::<Vec<_>>(),
        [
            ("α", BinderInfo::Implicit),
            ("n", BinderInfo::Implicit),
            ("v", BinderInfo::Default)
        ]
    );
    assert_eq!(vlen[1].2, constant("Nat"));
}

/// A hole the header leaves in auto-bound implicits' type becomes one more implicit binder, just
/// before the first of them, named after the parameter it fills (`addAutoBoundImplicits` with
/// `mkForallFVars'`, bead fln-auto-bound-type-metavariable-w1il). The pin's `#check` (2026-10-29):
/// `@heqTrue : ∀ {α : Sort u_1} {a : α} {β : Sort u_1} {b : β}, a ≍ b → True`,
/// `@eqSymm : ∀ {α : Sort u_1} {a b : α}, a = b → b = a` and
/// `@EQ.trans : {α : Type} → {a b c : α} → EQ a b → EQ b c → EQ a c` (upstream
/// `tests/elab/calcInType.lean`). The pin stores those names with macro scopes, and so does this
/// engine.
#[test]
fn a_type_hole_of_auto_bound_implicits_becomes_a_binder_before_them() {
    let engine = checked(
        "theorem heqTrue (_h : HEq a b) : True := True.intro\n\
         theorem eqSymm (h : a = b) : b = a := h ▸ rfl\n\
         inductive EQ {α : Type} (a : α) : α → Type where\n  | refl : EQ a a\n\
         def EQ.trans (h₁ : EQ a b) (h₂ : EQ b c) : EQ a c := by\n  cases h₁; cases h₂; constructor\n",
    );
    // A macro-scoped `α._@.…` as its stem and a mark; any other name as it is.
    let shape = |name: &str, count: usize| {
        binders(&engine, name, count)
            .into_iter()
            .map(|(name, style, type_)| {
                let name = match name.split_once("._@.") {
                    Some((stem, _)) => format!("{stem}✝"),
                    None => name,
                };
                (name, style, type_)
            })
            .collect::<Vec<_>>()
    };
    let names = |found: &[(String, BinderInfo, Expr)]| {
        found
            .iter()
            .map(|(name, style, _)| (name.clone(), *style))
            .collect::<Vec<_>>()
    };
    let implicit = |name: &str| (name.to_owned(), BinderInfo::Implicit);
    let bound = Expr::bvar(0).unwrap();
    let heq = shape("heqTrue", 5);
    assert_eq!(
        names(&heq),
        [
            implicit("α✝"),
            implicit("a"),
            implicit("β✝"),
            implicit("b"),
            ("_h".to_owned(), BinderInfo::Default)
        ]
    );
    assert!(
        matches!(heq[0].2.node(), ExprNode::Sort { .. }),
        "{:?}",
        heq[0].2
    );
    assert_eq!(
        heq[2].2, heq[0].2,
        "both in the one universe `HEq` gives them"
    );
    assert_eq!((&heq[1].2, &heq[3].2), (&bound, &bound));
    let symm = shape("eqSymm", 4);
    assert_eq!(
        names(&symm),
        [
            implicit("α✝"),
            implicit("a"),
            implicit("b"),
            ("h".to_owned(), BinderInfo::Default)
        ]
    );
    assert_eq!((&symm[1].2, &symm[2].2), (&bound, &Expr::bvar(1).unwrap()));
    let trans = shape("EQ.trans", 6);
    assert_eq!(
        names(&trans)[..4],
        [implicit("α✝"), implicit("a"), implicit("b"), implicit("c")]
    );
    assert_eq!(trans[0].2, Expr::sort(fln_core::level::Level::one()));
}

/// Strict names with a suffix of digits, subscripts, `_` or `'`, and a theorem's header.
#[test]
fn strict_names_with_suffixes_and_theorem_headers_are_bound() {
    checked("def k (x : α₁) (y : β') : α₁ := x\ntheorem refl_any (x : α) : x = x := rfl\n");
}

/// `set_option autoImplicit false` restores the unknown identifier (the pin: "Unknown identifier
/// `β`", 2:11), the definition's own name is never bound (1:11), and an auto whose type would be
/// a later binder is refused (the pin: "Type mismatch", 1:36).
#[test]
fn the_option_the_own_name_and_later_binders_refuse_as_at_the_pin() {
    let off = refused("set_option autoImplicit false in\ndef g (x : β) : β := x\n");
    assert!(off.contains("Unknown identifier `β`"), "{off}");
    let own = refused("def α (x : α) : Nat := 0\n");
    assert!(own.contains("Unknown identifier `α`"), "{own}");
    refused("def bad (A : Type) (x : A) (h : x = y) : Nat := 0\n");
}

/// A structure field's own signature binds as a header does, inside that field:
/// `@Foo.l : ∀ {foo : Prop → Prop} [self : Foo foo] {x : Prop}, x → foo x` (the pin's `#check`,
/// 2026-10-21). One whose universe only the field would fix is refused, as at the pin
/// ("contains universe level metavariables").
#[test]
fn a_fields_unknown_names_bind_inside_that_field() {
    let engine = checked("class Foo (foo : Prop → Prop) where\n  l : x → foo x\n");
    assert_eq!(
        binders(&engine, "Foo.l", 4)
            .iter()
            .map(|(name, style, _)| (name.as_str(), *style))
            .take(3)
            .collect::<Vec<_>>(),
        [
            ("foo", BinderInfo::Implicit),
            ("self", BinderInfo::InstImplicit),
            ("x", BinderInfo::Implicit)
        ]
    );
    assert_eq!(binders(&engine, "Foo.l", 4)[3].1, BinderInfo::Default);
    refused("structure S where\n  l : x → x\n");
}

/// Inductive, constructor and structure/class headers bind as the pin's `#check` shows:
/// `@G : {n : Nat} → F n → Type`, `@V.cons : {α : Type} → {n : Nat} → α → V α n → V α (n + 1)`,
/// `@Box : {α : Sort u_1} → α → Type`, `@OpAssoc : {α : Sort u_1} → (α → α → α) → Prop`.
#[test]
fn inductive_constructor_and_structure_headers_bind_leading_implicits() {
    let engine = checked(
        "inductive F : Nat → Type where\n  | mk (n : Nat) : F n\n\
         inductive G : F n → Type where\n  | mk : G (F.mk n)\n\
         inductive V (α : Type) : Nat → Type where\n  | nil : V α 0\n  | cons (x : α) (xs : V α n) : V α (n + 1)\n\
         structure Box (x : α) where\n  val : Nat\n\
         class OpAssoc (op : α → α → α) : Prop where\n  assoc : ∀ a b c, op (op a b) c = op a (op b c)\n",
    );
    let styles = |name: &str, count: usize| {
        binders(&engine, name, count)
            .into_iter()
            .map(|(name, style, _)| (name, style))
            .collect::<Vec<_>>()
    };
    let implicit = |name: &str| (name.to_owned(), BinderInfo::Implicit);
    assert_eq!(styles("G", 1), [implicit("n")]);
    assert_eq!(binders(&engine, "G", 1)[0].2, constant("Nat"));
    assert_eq!(styles("V.cons", 2), [implicit("α"), implicit("n")]);
    assert_eq!(binders(&engine, "V.cons", 2)[1].2, constant("Nat"));
    assert_eq!(styles("Box", 1), [implicit("α")]);
    assert_eq!(styles("OpAssoc", 1), [implicit("α")]);
}

/// A universe hole in an inductive family's telescope, from `Type _`, `Sort _` or an auto-bound
/// implicit, becomes a level parameter once the constructors are elaborated, as the pin's
/// `levelMVarToParamAtInductives` makes it. Each expectation is the pinned v4.32.0's
/// `#check @c` under `pp.universes`.
#[test]
fn inductive_universe_holes_become_level_parameters() {
    let engine = checked(
        "inductive T (α : Type _) where\n  | mk : α → T α\n\
         inductive Mem (a : α) : α → Prop where\n  | refl : Mem a a\n\
         inductive Opt (α : Sort _) where\n  | none\n  | some (x : α)\n\
         inductive Two (α : Type _) (β : Sort _) where\n  | mk (x : α) (y : β)\n\
         inductive L (α : Type u) where\n  | nil\n  | cons (a : α) (t : L α)\n\
         inductive V (α : Sort _) where\n  | mk (xs : L α) : V α\n\
         mutual\ninductive Ev (α : Type _) where\n  | nil : Ev α\n  | cons : α → Od α → Ev α\n\
         inductive Od (α : Type _) where\n  | cons : α → Ev α → Od α\nend\n",
    );
    let environment = engine.environment();
    let mut printer = fln::pretty::Printer::new(environment);
    for (name, levels, type_) in [
        ("T", "u_1", "Type u_1 → Type u_1"),
        ("T.mk", "u_1", "{α : Type u_1} → α → T α"),
        ("Mem", "u_1", "{α : Sort u_1} → α → α → Prop"),
        ("Mem.refl", "u_1", "∀ {α : Sort u_1} {a : α}, Mem a a"),
        ("Opt", "u_1", "Sort u_1 → Sort (max 1 u_1)"),
        ("Opt.some", "u_1", "{α : Sort u_1} → α → Opt α"),
        (
            "Two",
            "u_1 u_2",
            "Type u_1 → Sort u_2 → Sort (max (u_1 + 1) u_2)",
        ),
        (
            "Two.mk",
            "u_1 u_2",
            "{α : Type u_1} → {β : Sort u_2} → α → β → Two α β",
        ),
        // A constructor may constrain the hole first: `L α` makes `α : Sort ?u` a `Type`.
        ("V", "u_1", "Type u_1 → Type u_1"),
        ("V.mk", "u_1", "{α : Type u_1} → L α → V α"),
        // Members of a mutual block generalize their equal headers to the same parameter.
        ("Ev", "u_1", "Type u_1 → Type u_1"),
        ("Ev.cons", "u_1", "{α : Type u_1} → α → Od α → Ev α"),
        ("Od.cons", "u_1", "{α : Type u_1} → α → Ev α → Od α"),
    ] {
        let info = environment
            .find(&Name::from_components(name.split('.')))
            .unwrap_or_else(|| panic!("{name} not declared"));
        let declared: Vec<_> = info
            .constant_val()
            .level_params
            .iter()
            .map(Name::to_display_string)
            .collect();
        assert_eq!(declared.join(" "), levels, "{name}");
        assert_eq!(
            printer.expr(&info.constant_val().type_, 0).unwrap(),
            type_,
            "{name}"
        );
    }
}

/// A universe hole only a constructor or a field mentions is not a parameter: it is fitted to the
/// family's universe or defaulted. Expectations are the pinned v4.36.0's `#check @c` under
/// `pp.universes`; generalizing would accept the last program, which the pin refuses.
#[test]
fn a_universe_hole_no_header_mentions_is_not_generalized() {
    let engine = checked(
        "inductive T where\n  | mk (β : Type _) : T\n\
         inductive U (α : Type _) where\n  | mk (β : Sort _) (x : α) : U α\n\
         mutual\ninductive A where\n  | mk (β : Type _) : A\n\
         inductive B where\n  | mk : A → B\nend\n\
         structure S where\n  β : Type _\n",
    );
    let environment = engine.environment();
    let mut printer = fln::pretty::Printer::new(environment);
    for (name, levels, type_) in [
        ("T", "", "Type 1"),
        ("T.mk", "", "Type → T"),
        ("U", "u_1", "Type u_1 → Type u_1"),
        ("U.mk", "u_1", "{α : Type u_1} → Sort u_1 → α → U α"),
        ("A", "", "Type 1"),
        ("B", "", "Type 1"),
        ("A.mk", "", "Type → A"),
        ("B.mk", "", "A → B"),
        ("S", "", "Type 1"),
        ("S.mk", "", "Type → S"),
        ("S.β", "", "S → Type"),
    ] {
        let info = environment
            .find(&Name::from_components(name.split('.')))
            .unwrap_or_else(|| panic!("{name} not declared"))
            .constant_val();
        let declared: Vec<_> = info
            .level_params
            .iter()
            .map(Name::to_display_string)
            .collect();
        assert_eq!(declared.join(" "), levels, "{name}");
        assert_eq!(printer.expr(&info.type_, 0).unwrap(), type_, "{name}");
    }
    let error = refused("structure S where\n  β : Type _\nexample : S := ⟨Type⟩\n");
    assert!(error.contains("not_def_eq"), "{error}");
}

/// A structure or class parent keeps its parameters' universe holes until the record
/// generalizes its whole telescope, as for its own fields. Expectations are the pinned
/// v4.32.0's `#check @c` under `pp.universes`.
#[test]
fn structure_parents_keep_universe_holes_for_the_record_to_generalize() {
    let engine = checked(
        "class Pointed (α : Sort u) where\n  point : α\n\
         class Foo (α : Type _) extends Pointed α\n\
         structure S (α : Type _) extends Pointed α where\n  y : α\n\
         class F (α : Sort _) extends Pointed α\n",
    );
    let environment = engine.environment();
    let mut printer = fln::pretty::Printer::new(environment);
    for (name, levels, type_) in [
        ("Foo", "u_1", "Type u_1 → Type u_1"),
        (
            "Foo.toPointed",
            "u_1",
            "{α : Type u_1} → [self : Foo α] → Pointed α",
        ),
        ("S", "u_1", "Type u_1 → Type u_1"),
        ("S.mk", "u_1", "{α : Type u_1} → Pointed α → α → S α"),
        ("F", "u_1", "Sort u_1 → Sort (max 1 u_1)"),
        (
            "F.toPointed",
            "u_1",
            "{α : Sort u_1} → [self : F α] → Pointed α",
        ),
    ] {
        let info = environment
            .find(&Name::from_components(name.split('.')))
            .unwrap_or_else(|| panic!("{name} not declared"));
        let declared: Vec<_> = info
            .constant_val()
            .level_params
            .iter()
            .map(Name::to_display_string)
            .collect();
        assert_eq!(declared.join(" "), levels, "{name}");
        assert_eq!(
            printer.expr(&info.constant_val().type_, 0).unwrap(),
            type_,
            "{name}"
        );
    }
}

/// A header's binder group gives each name its own copy of the type, as the pin's `toBinderViews`
/// does: two universe holes for `(A B : Type _)`, two type holes for `{α β}`. One shared hole
/// refused `pair Nat (Type)`, which the pinned v4.32.0 accepts. Each expectation is its `#check @c`
/// under `pp.universes`.
#[test]
fn a_header_binder_group_elaborates_its_type_for_each_name() {
    let engine = checked(
        "def pair (A B : Type _) (a : A) (b : B) : A := a\n\
         example : Nat := pair Nat (Type) 1 Nat\n\
         class Funny (F : Type _) (A B : outParam (Type _)) where\n  toFun : F → A → B\n\
         def keep {α β} (a : α) (b : β) : α := a\n",
    );
    let environment = engine.environment();
    let mut printer = fln::pretty::Printer::new(environment);
    for (name, levels, type_) in [
        (
            "pair",
            "u_1 u_2",
            "(A : Type u_1) → (B : Type u_2) → A → B → A",
        ),
        (
            "Funny.toFun",
            "u_1 u_2 u_3",
            "{F : Type u_1} → {A : outParam (Type u_2)} → {B : outParam (Type u_3)} → [self : Funny F A B] → F → A → B",
        ),
        (
            "keep",
            "u_1 u_2",
            "{α : Sort u_1} → {β : Sort u_2} → α → β → α",
        ),
    ] {
        let info = environment
            .find(&Name::from_components(name.split('.')))
            .unwrap_or_else(|| panic!("{name} not declared"));
        let declared: Vec<_> = info
            .constant_val()
            .level_params
            .iter()
            .map(Name::to_display_string)
            .collect();
        assert_eq!(declared.join(" "), levels, "{name}");
        assert_eq!(
            printer.expr(&info.constant_val().type_, 0).unwrap(),
            type_,
            "{name}"
        );
    }
}

/// `Type` takes a level only at leading precedence, as the pin's `checkPrec leadPrec` in
/// `Lean.Parser.Term.type`: `pair Nat Type 1 Nat` passes `Type` and `1` as two arguments, while
/// `Type 1` heading a term, after `:=`, before `→` or in parentheses takes it. The pinned v4.32.0
/// accepts all of this program.
#[test]
fn a_sort_takes_its_level_only_in_leading_position() {
    checked(
        "def pair (A B : Type _) (a : A) (b : B) : A := a\n\
         example : Nat := pair Nat Type 1 Nat\n\
         example : Type 2 := Type 1\n\
         example : Type 1 → Type 1 := fun x => x\n\
         def wrap (A : Type 2) := A\n\
         example : Type 2 := wrap (Type 1)\n",
    );
}

/// `variable (R : α → α → Prop)` makes `α` an implicit variable, included where `R` is:
/// `@r : ∀ {α : Sort u_1} (R : α → α → Prop) (x : α), R x x → R x x`; an unused section leaves
/// `s : Nat → Nat` alone. A field's auto-bound `α : Sort ?u` leaves a universe only that field
/// would fix: the pin refuses `structure P where x : α` ("contains universe level metavariables").
#[test]
fn variables_bind_and_a_field_cannot_fix_its_own_universe() {
    let engine = checked(
        "section\nvariable (R : α → α → Prop)\ndef r (x : α) (h : R x x) : R x x := h\ndef s (n : Nat) : Nat := n\nend\n",
    );
    let r = binders(&engine, "r", 3);
    assert_eq!(
        r.iter()
            .map(|(name, style, _)| (name.as_str(), *style))
            .collect::<Vec<_>>(),
        [
            ("α", BinderInfo::Implicit),
            ("R", BinderInfo::Default),
            ("x", BinderInfo::Default)
        ]
    );
    assert_eq!(binders(&engine, "s", 1)[0].2, constant("Nat"));
    refused("structure P where\n  x : α\n");
}

// Derived from MutualInductive.elabHeadersAux, Inductive.elabCtors, and
// Structure.elabFieldType at the vendored pin. Native admission runs these
// unconditionally; the final test compares the same inputs with a live pin.
const DATATYPE_CARRIERS: &str = r#"
inductive AutoInd (h : a = b) : Prop where
  | mk
structure AutoStruct (h : a = b) : Type where
  val : Nat
class AutoClass (h : a = b) : Prop where
  proof : a = a
structure CarrierNames (α : Nat) (h : a = b) where
  val : Nat
example : AutoInd (a := (3 : Nat)) (b := 3) rfl := AutoInd.mk
def autoStruct : AutoStruct (a := true) (b := true) rfl := { val := 9 }
example : autoStruct.val = 9 := rfl
"#;

const CONSTRUCTOR_CARRIERS: &str = r#"
inductive Packed (α : Type) (x : α) : Type 1 where
  | mk (h : HEq a x) : Packed α x
  | later (h : HEq a x) : (b : α) → Packed α x
example : Packed Nat 7 := Packed.mk (a := 7) (by rfl)
example : Packed Bool true := Packed.later (a := true) (by rfl) false
"#;

// The auto-bound carrier initially has an expression-hole type. Checking the
// written field assigns that hole to `Sort ?u`; implicit result arguments must
// still expose and constrain ?u to the universe shared by the family indices.
const HETEROGENEOUS_CONSTRUCTOR_CARRIERS: &[&str] = &[
    "prelude\nuniverse u\n\
     inductive Hetero : {A : Sort u} → A → {B : Sort u} → B → Prop where\n\
       | refl (a : A) : Hetero a a\n",
    "prelude\nuniverse u\n\
     inductive Hetero : {A : Sort u} → A → {B : Sort u} → B → Prop where\n\
       | refl {A : Sort u} (a : A) : Hetero a a\n",
    "prelude\nuniverse u\n\
     inductive Hetero : {A : Sort u} → A → {B : Sort u} → B → Prop where\n\
       | refl (a : A) : @Hetero A a A a\n",
    "prelude\nuniverse u\n\
     inductive Hetero : {A : Sort u} → A → {B : Sort u} → B → Prop where\n\
       | refl {A : Sort u} (a : A) : @Hetero A a A a\n",
    "prelude\nuniverse u v\n\
     inductive Hetero : {A : Sort (max u v)} → A → {B : Sort (max u v)} → B → Prop where\n\
       | refl (a : A) : Hetero a a\n\
     theorem Hetero.shared {A : Sort (max u v)} (a : A) : @Hetero.{u, v} A a A a := @Hetero.refl.{u, v} A a\n",
    "prelude\n\
     inductive Hetero : {A : Prop} → A → {B : Prop} → B → Prop where\n\
       | refl (a : A) : Hetero a a\n\
     theorem Hetero.shared {A : Prop} (a : A) : Hetero a a := Hetero.refl a\n",
];

const INVALID_HETEROGENEOUS_CONSTRUCTOR_CARRIERS: &[&str] = &[
    "prelude\nuniverse u v\n\
     inductive Hetero : {A : Sort u} → A → {B : Sort v} → B → Prop where\n\
       | refl (a : A) : Hetero a a\n",
    "prelude\nuniverse u\n\
     inductive Hetero : {A : Sort u} → A → {B : Sort u} → B → Prop where\n\
       | refl {A : Sort (u + 1)} (a : A) : Hetero a a\n",
];

const FIELD_CARRIERS: &str = r#"
structure FieldCarrier (α : Type) (x : α) : Type where
  compare (h : HEq a x) : HEq a x := h
def fieldCarrier : FieldCarrier Nat 7 := {}
example : HEq (7 : Nat) 7 := fieldCarrier.compare (a := 7) (by rfl)
"#;

// `MutualDef.elabHeaders` generalizes auto carriers when a definition's result
// type is written (including solving written binder holes referenced in that
// result type); when the result type is omitted, auto-bound implicits whose
// carrier holes were resolved in the header or are sort-only (`α : Sort ?u`)
// elaborate cleanly, while unassigned expression carrier holes fail against the
// omitted result hole created before `addAutoBoundImplicits`.
const INFERRED_RESULT_CARRIERS: &str = r#"
def writtenEq (h : a = b) : a = b := h
abbrev abbreviatedEq (h : a = b) : a = b := h
def writtenHEq (h : HEq a b) : HEq a b := h
def writtenBinderEq (h : a = a) (x) : a = x → a = x := fun hx => hx
def inferAutoType (x : α) := 0
def inferResolvedCarrier (h : (a : Nat) = b) := h
def inferResolvedHEq (h : HEq (a : Nat) (b : Nat)) := h
def inferWrittenCarrier (A : Type) (x) := (x : A)
def inferWritten (n) := Nat.succ n
example : (3 : Nat) = 3 := writtenEq (a := (3 : Nat)) (b := 3) rfl
example : True.intro = True.intro := abbreviatedEq (a := True.intro) (b := True.intro) rfl
example : HEq (3 : Nat) (3 : Nat) := writtenHEq (a := (3 : Nat)) (b := (3 : Nat)) (by rfl)
example : writtenBinderEq (a := (3 : Nat)) rfl 3 rfl = rfl := rfl
example : inferAutoType true = 0 := rfl
example : (3 : Nat) = 3 := inferResolvedCarrier rfl
example : HEq (3 : Nat) (3 : Nat) := inferResolvedHEq (a := 3) (b := 3) (by rfl)
example : inferWritten 3 = 4 := rfl
example : inferWrittenCarrier Nat 5 = 5 := rfl
"#;

const INVALID_INFERRED_RESULT_CARRIERS: &[&str] = &[
    "def inferredEq (h : a = b) := h\n",
    "abbrev abbreviatedOmittedEq (h : a = b) := h\n",
    "def inferredHEq (h : HEq a b) := h\n",
    "def mixedCarrier (h : a = a) (n) := Nat.succ n\n",
    "def inferCarrier (h : a = a) (x) := (a = x)\n",
    "def inferTwo (h : HEq a b) (x) (y) := ((a = x) = (b = y))\n",
    "def holeResult (h : a = b) : _ := h\n",
    "def bodySpecializes (h : a = a) := Nat.succ a\n",
    "def unresolvedWritten (x) := x\n",
    "def unresolvedMixed (h : a = a) (x) := h\n",
    "def laterWrittenType (h : a = a) (x) (A : Type) := (x : A)\n",
    "def laterBodyType (h : a = a) (x) := fun (A : Type) => (x : A)\n",
    "def laterDependency (A : Type) (x : A) (h : x = y) := h\n",
    "set_option autoImplicit false in\ndef disabled (h : a = a) := h\n",
];

const INVALID_CARRIERS: &[&str] = &[
    "inductive Bad (A : Type) (x : A) (h : x = y) : Prop where\n  | mk\n",
    "structure Bad (A : Type) (x : A) (h : x = y) where\n  val : Nat\n",
    "inductive Bad : Type 1 where\n  | mk (A : Type) (x : A) (h : x = y) : Bad\n",
    "structure Bad where\n  field (A : Type) (x : A) : x = y\n",
    "set_option autoImplicit false\ninductive Bad (h : a = b) : Prop where\n  | mk\n",
    "inductive Bad where\n  | mk (x)\n",
    "structure Bad where\n  field (x) : Nat\n",
    "structure Bad (h : a = b) : (let ignored : Nat := true; Type) where\n  val : Nat\n",
];

fn declaration_binder_count(engine: &Engine, name: &str) -> usize {
    let info = engine
        .environment()
        .find(&Name::from_components(name.split('.')))
        .unwrap();
    let mut type_ = &info.constant_val().type_;
    let mut count = 0;
    while let ExprNode::ForallE { body, .. } = type_.node() {
        count += 1;
        type_ = body;
    }
    count
}

#[test]
fn datatype_headers_generalize_auto_bound_carriers_before_their_values() {
    let engine = checked(DATATYPE_CARRIERS);
    for name in ["AutoInd", "AutoStruct", "AutoClass"] {
        let found = binders(&engine, name, 4);
        assert!(found[0].0.contains("._@."), "{name}: {found:?}");
        assert!(matches!(found[0].2.node(), ExprNode::Sort { .. }));
        assert_eq!((found[1].0.as_str(), found[2].0.as_str()), ("a", "b"));
        assert_eq!(found[1].2, Expr::bvar(0).unwrap());
        assert_eq!(found[2].2, Expr::bvar(1).unwrap());
        assert_eq!(
            found.iter().map(|(_, style, _)| *style).collect::<Vec<_>>(),
            [
                BinderInfo::Implicit,
                BinderInfo::Implicit,
                BinderInfo::Implicit,
                BinderInfo::Default
            ]
        );
        let info = engine
            .environment()
            .find(&Name::from_components([name]))
            .unwrap();
        assert_eq!(info.constant_val().level_params.len(), 1, "{name}");
        assert_eq!(
            found[0].2,
            Expr::sort(fln_core::level::Level::param(
                info.constant_val().level_params[0].clone()
            ))
        );
        assert!(!info.constant_val().type_.has_expr_mvar());
        assert!(!info.constant_val().type_.has_level_mvar());
    }
    // The fresh carrier is hygienic even when its preferred stem is already a
    // written binder's name. It cannot resolve to the unrelated natural number.
    let names = binders(&engine, "CarrierNames", 5);
    assert!(names[0].0.contains("._@."));
    assert_eq!(names[3].0, "α");
    assert_eq!(names[3].2, constant("Nat"));
}

#[test]
fn constructor_carriers_remain_inside_each_constructor_telescope() {
    let engine = checked(CONSTRUCTOR_CARRIERS);
    assert_eq!(declaration_binder_count(&engine, "Packed"), 2);
    for name in ["Packed.mk", "Packed.later"] {
        let found = binders(&engine, name, 5);
        assert!(found[2].0.contains("._@."), "{name}: {found:?}");
        assert_eq!(found[2].1, BinderInfo::Implicit);
        assert_eq!(found[2].2, Expr::sort(fln_core::level::Level::one()));
        assert_eq!(found[3].0, "a");
        assert_eq!(found[3].1, BinderInfo::Implicit);
        assert_eq!(found[3].2, Expr::bvar(0).unwrap());
        assert_eq!(found[4].0, "h");
        assert_eq!(found[4].1, BinderInfo::Default);
    }
}

#[test]
fn constructor_auto_carriers_share_the_resolved_family_universe() {
    for (index, source) in HETEROGENEOUS_CONSTRUCTOR_CARRIERS.iter().enumerate() {
        let base = Engine::builder().build_empty();
        assert!(base.environment().is_empty());
        // This API checks commands in the explicit empty environment; the
        // `prelude` module header remains in the separate reference fixture.
        let commands = source.strip_prefix("prelude\n").unwrap();
        let engine = base
            .check_source_files(
                &[commands.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(limits()),
            )
            .unwrap_or_else(|error| panic!("case {index}: {source}\n{error:?}"))
            .into_complete()
            .unwrap()
            .engine;
        let family = engine
            .environment()
            .find(&Name::from_components(["Hetero"]))
            .unwrap();
        let constructor = engine
            .environment()
            .find(&Name::from_components(["Hetero", "refl"]))
            .unwrap();
        let family = family.constant_val();
        let constructor = constructor.constant_val();
        assert_eq!(
            family.level_params, constructor.level_params,
            "case {index}"
        );
        let family_binders = binders(&engine, "Hetero", 4);
        let constructor_binders = binders(&engine, "Hetero.refl", 2);
        assert_eq!(constructor_binders[0].1, BinderInfo::Implicit);
        let (
            ExprNode::Sort {
                level: constructor_universe,
            },
            ExprNode::Sort {
                level: family_universe,
            },
        ) = (constructor_binders[0].2.node(), family_binders[0].2.node())
        else {
            panic!("case {index}: both carrier domains must be sorts");
        };
        assert_eq!(
            constructor_universe.normalize(),
            family_universe.normalize(),
            "case {index}"
        );
        assert_eq!(constructor_binders[1].1, BinderInfo::Default);
        assert_eq!(constructor_binders[1].2, Expr::bvar(0).unwrap());
        assert_eq!(declaration_binder_count(&engine, "Hetero.refl"), 2);
        for type_ in [&family.type_, &constructor.type_] {
            assert!(!type_.has_expr_mvar(), "case {index}");
            assert!(!type_.has_level_mvar(), "case {index}");
        }
        assert!(base.environment().is_empty());
    }
}

#[test]
fn carrier_inference_does_not_equate_incompatible_universes() {
    for source in INVALID_HETEROGENEOUS_CONSTRUCTOR_CARRIERS {
        let base = Engine::builder().build_empty();
        let options = KVMap::new();
        let root = base.logical_root(&options);
        let commands = source.strip_prefix("prelude\n").unwrap();
        let error = base
            .check_source_files(
                &[commands.as_bytes()],
                &options,
                SourceCheckLimits::new(limits()),
            )
            .unwrap_err();
        assert_eq!(
            error.disposition(),
            ("elaboration", false, 1),
            "{source}\n{error:?}"
        );
        assert_eq!(base.logical_root(&options), root);
        assert!(base.environment().is_empty());
    }
}

#[test]
fn auto_carrier_inference_checks_the_unmodified_prelude_through_heq_from_empty() {
    use fln::source_check::modules::execution::SourceProgramLimits;
    use fln::source_check::modules::imported::SourceOleanImport;
    use fln::{EngineExecutionLimits, EvaluationPresentation, SourceModuleInput};

    let prelude = include_str!("../../../vendor/lean4-src/src/Init/Prelude.lean");
    let (prefix, _) = prelude
        .split_once("/--\nThe Boolean values, `true` and `false`.")
        .expect("the pinned prefix ends after HEq and before Bool");
    assert!(prefix.contains("inductive HEq : {α : Sort u}"));
    assert!(prefix.contains("| refl (a : α) : HEq a a"));
    let options = KVMap::new();
    let module = Name::from_components(["Init", "Prelude"]);
    let imported = SourceOleanImport::empty(&options);
    assert!(imported.engine.environment().is_empty());
    let checked = imported
        .execute_lean_source_modules_with_presentation(
            &[SourceModuleInput {
                name: &module,
                source: prefix.as_bytes(),
            }],
            &module,
            &options,
            SourceProgramLimits::new(EngineExecutionLimits::new(limits().kernel)),
            None,
            EvaluationPresentation::Lean,
        )
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(checked.modules.len(), 1);
    let environment = checked.modules[0].commands.batch.engine.environment();
    for name in ["Eq.ndrec", "HEq", "HEq.refl", "HEq.rec"] {
        assert!(
            environment.contains(&Name::from_components(name.split('.'))),
            "{name}"
        );
    }
    assert!(imported.engine.environment().is_empty());
}

#[test]
fn field_carriers_close_before_defaults_and_do_not_escape_the_record() {
    let engine = checked(FIELD_CARRIERS);
    assert_eq!(declaration_binder_count(&engine, "FieldCarrier"), 2);
    let found = binders(&engine, "FieldCarrier.compare", 6);
    assert!(found[3].0.contains("._@."), "{found:?}");
    assert_eq!(found[3].1, BinderInfo::Implicit);
    assert_eq!(found[3].2, Expr::sort(fln_core::level::Level::one()));
    assert_eq!(found[4].0, "a");
    assert_eq!(found[4].1, BinderInfo::Implicit);
    assert_eq!(found[4].2, Expr::bvar(0).unwrap());
    assert_eq!(found[5].0, "h");
}

#[test]
fn inferred_result_headers_generalize_carriers_before_body_inference() {
    let engine = checked(INFERRED_RESULT_CARRIERS);
    for name in ["writtenEq", "abbreviatedEq"] {
        let found = binders(&engine, name, 4);
        assert_eq!(declaration_binder_count(&engine, name), 4);
        assert!(found[0].0.contains("._@."), "{name}: {found:?}");
        assert!(matches!(found[0].2.node(), ExprNode::Sort { .. }));
        assert_eq!((found[1].0.as_str(), found[2].0.as_str()), ("a", "b"));
        assert_eq!(found[1].2, Expr::bvar(0).unwrap());
        assert_eq!(found[2].2, Expr::bvar(1).unwrap());
        assert_eq!(found[3].0, "h");
        assert_eq!(
            found.iter().map(|(_, style, _)| *style).collect::<Vec<_>>(),
            [
                BinderInfo::Implicit,
                BinderInfo::Implicit,
                BinderInfo::Implicit,
                BinderInfo::Default
            ]
        );
        let info = engine
            .environment()
            .find(&Name::from_components([name]))
            .unwrap();
        assert_eq!(info.constant_val().level_params.len(), 1, "{name}");
        assert!(!info.constant_val().type_.has_expr_mvar());
        assert!(!info.constant_val().type_.has_level_mvar());
    }
    let heq = binders(&engine, "writtenHEq", 5);
    assert_eq!(declaration_binder_count(&engine, "writtenHEq"), 5);
    assert!(heq[0].0.contains("._@."));
    assert!(heq[2].0.contains("._@."));
    assert_ne!(heq[0].0, heq[2].0);
    assert!(matches!(heq[0].2.node(), ExprNode::Sort { .. }));
    assert_eq!(heq[0].2, heq[2].2);
    assert_eq!((heq[1].0.as_str(), heq[3].0.as_str()), ("a", "b"));
    assert_eq!(heq[1].2, Expr::bvar(0).unwrap());
    assert_eq!(heq[3].2, Expr::bvar(0).unwrap());
    assert!(
        heq[..4]
            .iter()
            .all(|(_, style, _)| *style == BinderInfo::Implicit)
    );
    assert_eq!(heq[4].1, BinderInfo::Default);

    let same = binders(&engine, "writtenBinderEq", 4);
    assert_eq!(declaration_binder_count(&engine, "writtenBinderEq"), 5);
    assert_eq!(same[3].0, "x");
    assert_eq!(same[3].1, BinderInfo::Default);
    assert_eq!(same[3].2, Expr::bvar(2).unwrap());

    let auto_type = binders(&engine, "inferAutoType", 2);
    assert_eq!(declaration_binder_count(&engine, "inferAutoType"), 2);
    assert_eq!(auto_type[0].0, "α");
    assert_eq!(auto_type[0].1, BinderInfo::Implicit);
    assert_eq!(auto_type[1].0, "x");
    assert_eq!(auto_type[1].1, BinderInfo::Default);

    let resolved = binders(&engine, "inferResolvedCarrier", 3);
    assert_eq!(declaration_binder_count(&engine, "inferResolvedCarrier"), 3);
    assert_eq!((resolved[0].0.as_str(), resolved[1].0.as_str()), ("a", "b"));
    assert_eq!(resolved[0].2, constant("Nat"));
    assert_eq!(resolved[1].2, constant("Nat"));

    let written_carrier = binders(&engine, "inferWrittenCarrier", 2);
    assert_eq!(declaration_binder_count(&engine, "inferWrittenCarrier"), 2);
    assert_eq!(written_carrier[0].0, "A");
    assert_eq!(written_carrier[0].1, BinderInfo::Default);
    assert_eq!(written_carrier[1].0, "x");
    assert_eq!(written_carrier[1].1, BinderInfo::Default);
    assert_eq!(written_carrier[1].2, Expr::bvar(0).unwrap());
    let written = binders(&engine, "inferWritten", 1);
    assert_eq!(declaration_binder_count(&engine, "inferWritten"), 1);
    assert_eq!(written[0].0, "n");
    assert_eq!(written[0].1, BinderInfo::Default);
    assert_eq!(written[0].2, constant("Nat"));
}

#[test]
fn inferred_result_bodies_cannot_specialize_generalized_carriers() {
    for source in INVALID_INFERRED_RESULT_CARRIERS {
        refused(source);
    }
}

#[test]
fn auto_bound_carrier_generalization_does_not_rescue_invalid_headers() {
    for source in INVALID_CARRIERS {
        refused(source);
    }
}

#[test]
fn auto_bound_carrier_programs_match_the_installed_reference() {
    use std::path::PathBuf;
    use std::process::Command;

    let library = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .or_else(|| {
            std::env::var_os("HOME").map(|home| {
                PathBuf::from(home)
                    .join(".elan/toolchains")
                    .join(format!("leanprover--lean4---{}", fln::OLEAN_PIN_TAG))
                    .join("lib/lean")
            })
        });
    let reference = library
        .and_then(|lib| {
            let root = lib.parent()?.parent()?;
            Some(
                root.join("bin")
                    .join(if cfg!(windows) { "lean.exe" } else { "lean" }),
            )
        })
        .filter(|binary| binary.is_file());
    let Some(reference) = reference else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "the pinned Reference binary is required"
        );
        eprintln!("SKIP: auto-bound carrier differential requires the pinned Reference binary");
        return;
    };
    let identity = Command::new(&reference).arg("--githash").output().unwrap();
    assert!(identity.status.success(), "{identity:?}");
    assert_eq!(
        String::from_utf8_lossy(&identity.stdout).trim(),
        fln::OLEAN_PIN_COMMIT,
        "unexpected Reference identity"
    );
    let root = std::env::temp_dir().join(format!(
        "fln-auto-bound-carriers-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir(&root).unwrap();
    let accepted_sources = [
        DATATYPE_CARRIERS,
        CONSTRUCTOR_CARRIERS,
        FIELD_CARRIERS,
        INFERRED_RESULT_CARRIERS,
    ];
    let rejected_sources = INVALID_CARRIERS
        .iter()
        .chain(INVALID_INFERRED_RESULT_CARRIERS)
        .chain(INVALID_HETEROGENEOUS_CONSTRUCTOR_CARRIERS)
        .copied()
        .map(|source| (source, false));
    for (index, (source, accepted)) in accepted_sources
        .into_iter()
        .map(|source| (source, true))
        .chain(
            HETEROGENEOUS_CONSTRUCTOR_CARRIERS
                .iter()
                .copied()
                .map(|source| (source, true)),
        )
        .chain(rejected_sources)
        .enumerate()
    {
        let path = root.join(format!("case-{index}.lean"));
        std::fs::write(&path, source).unwrap();
        let result = Command::new(&reference)
            .arg("-j1")
            .arg(&path)
            .env_remove("LEAN_PATH")
            .env_remove("LEAN_SYSROOT")
            .output()
            .unwrap();
        assert_eq!(
            result.status.success(),
            accepted,
            "case {index}: {source}\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&result.stdout),
            String::from_utf8_lossy(&result.stderr)
        );
    }
}
