//! Terms, printing and scripts; no solver needed.
use pudding_smt::*;

fn b(name: &str) -> Term {
    Term::bool_const(name)
}
fn job() -> Sort {
    Sort::uninterpreted("Job")
}
fn live() -> FuncDecl {
    FuncDecl::predicate("live", [job()])
}

#[test]
fn junctions_simplify() {
    let (p, q, r) = (b("p"), b("q"), b("r"));
    assert!(Term::and([]).is_true());
    assert!(Term::or([]).is_false());
    assert_eq!(Term::and([p.clone()]), p);
    assert_eq!(Term::and([p.clone(), Term::tru(), p.clone()]), p);
    assert!(Term::and([p.clone(), Term::fals()]).is_false());
    assert!(Term::or([p.clone(), Term::tru()]).is_true());
    assert!(Term::and([p.clone(), q.clone(), Term::not(p.clone())]).is_false());
    assert!(Term::or([Term::not(p.clone()), p.clone()]).is_true());
    let nested = Term::and([Term::and([p.clone(), q.clone()]), r.clone(), q.clone()]);
    assert_eq!(nested.to_string(), "(and p q r)");
    assert_eq!(Term::or([Term::and([p.clone(), q.clone()]), r]).to_string(), "(or (and p q) r)");
}

#[test]
fn connectives_simplify() {
    let (p, q, t, f) = (b("p"), b("q"), Term::tru(), Term::fals());
    let not = |x: &Term| Term::not(x.clone());
    assert_eq!(not(&not(&p)), p);
    assert_eq!(not(&t), f);
    assert_eq!(Term::implies(t.clone(), p.clone()), p);
    assert_eq!(Term::implies(p.clone(), f.clone()), not(&p));
    assert!(Term::implies(f.clone(), p.clone()).is_true());
    assert!(Term::implies(p.clone(), p.clone()).is_true());
    assert_eq!(Term::iff(p.clone(), f.clone()), not(&p));
    assert_eq!(Term::iff(t.clone(), p.clone()), p);
    assert_eq!(Term::xor(p.clone(), t.clone()), not(&p));
    assert!(Term::xor(p.clone(), p.clone()).is_false());
    assert_eq!(Term::ite(p.clone(), t.clone(), f.clone()), p);
    assert_eq!(Term::ite(p.clone(), f.clone(), t.clone()), not(&p));
    assert_eq!(Term::ite(t, p.clone(), q.clone()), p);
    assert_eq!(Term::ite(p.clone(), q.clone(), q.clone()), q);
    assert_eq!(Term::ite(f, p, q.clone()), q);
}

#[test]
fn equality_and_distinct() {
    let color = EnumSort::new("Color", ["red", "green", "blue"]);
    let c = |n: &str| Term::enum_value(&color, n);
    let x = Term::constant("x", color.sort());
    assert!(Term::eq(c("red"), c("green")).is_false());
    assert!(Term::eq(x.clone(), x.clone()).is_true());
    assert!(Term::distinct([]).is_true());
    assert!(Term::distinct([x.clone()]).is_true());
    assert!(Term::distinct([x.clone(), c("red"), x.clone()]).is_false());
    assert!(Term::distinct([c("red"), c("green"), c("blue")]).is_true());
    assert_eq!(Term::distinct([x.clone(), c("red")]).to_string(), "(not (= x red))");
    let y = Term::constant("y", color.sort());
    assert_eq!(Term::distinct([x, y, c("red")]).to_string(), "(distinct x y red)");
}

#[test]
#[should_panic(expected = "live takes (Job), applied to (Bool)")]
fn application_checks_sorts() {
    live().apply([b("p")]);
}

#[test]
#[should_panic(expected = "compared with")]
fn equality_checks_sorts() {
    Term::eq(b("p"), Term::constant("j", job()));
}

#[test]
fn quantifiers_print_with_patterns() {
    let x = Var::new("x", job());
    let fact = live().apply([x.term()]);
    let body = Term::implies(fact.clone(), b("p"));
    assert_eq!(Term::forall([x.clone()], body.clone()).to_string(), "(forall ((x Job)) (=> (live x) p))");
    assert_eq!(
        Term::quantified(Quantifier::Forall, [x.clone()], body, vec![vec![fact.clone()], vec![fact]]).to_string(),
        "(forall ((x Job)) (! (=> (live x) p) :pattern ((live x)) :pattern ((live x))))"
    );
    assert_eq!(Term::exists([x.clone()], b("p")), b("p"));
    assert!(Term::forall([x], Term::tru()).is_true());
}

#[test]
fn free_variables_and_size() {
    let (x, y) = (Var::new("x", job()), Var::new("y", job()));
    let eq = Term::eq(x.term(), y.term());
    assert_eq!(eq.free_vars(), [x.clone(), y.clone()]);
    let t = Term::and([live().apply([y.term()]), Term::exists([y.clone()], eq.clone())]);
    assert_eq!(t.free_vars(), [y.clone(), x.clone()]);
    assert!(Term::forall([x, y], t).free_vars().is_empty());
    assert_eq!(eq.size(), 3);
    assert_eq!(Term::and([eq.clone(), Term::or([eq, b("p")])]).size(), 9);
}

#[test]
fn size_saturates_on_shared_terms() {
    let mut t = b("p");
    for i in 0..200 {
        t = Term::xor(t.clone(), Term::iff(t, b(&format!("q{i}"))));
    }
    assert_eq!(t.size(), u64::MAX);
}

#[test]
fn substitution_avoids_capture() {
    let (x, y) = (Var::new("x", job()), Var::new("y", job()));
    let t = Term::exists([y.clone()], Term::neq(x.term(), y.term()));
    let map = Substitution::from([(x.clone(), y.term())]);
    let out = t.substitute(&map);
    assert_eq!(out.to_string(), "(exists ((y!1 Job)) (not (= y y!1)))");
    assert_eq!(out.free_vars(), std::slice::from_ref(&y));
    // Bound occurrences are untouched, and substitution is simultaneous.
    assert_eq!(t.substitute(&Substitution::from([(y.clone(), x.term())])), t);
    let swap = Substitution::from([(x.clone(), y.term()), (y.clone(), x.term())]);
    assert_eq!(Term::eq(x.term(), y.term()).substitute(&swap), Term::eq(y.term(), x.term()));
}

#[test]
fn bound_names_do_not_capture_constants() {
    let x = Var::new("x", job());
    let constant = Term::constant("x", job());
    let t = Term::exists([x.clone()], Term::neq(x.term(), constant));
    assert_eq!(t.to_string(), "(exists ((x!1 Job)) (not (= x!1 x)))");
    // Same name at another sort.
    let flag = Var::new("x", Sort::Bool);
    let inner = Term::exists([x.clone()], Term::and([flag.term(), live().apply([x.term()])]));
    assert_eq!(inner.to_string(), "(exists ((x!1 Job)) (and x (live x!1)))");
}

#[test]
fn only_clashing_names_change() {
    let (x, y) = (Var::new("x", job()), Var::new("y", job()));
    let t = Term::forall([x.clone(), y.clone()], Term::distinct([x.term(), y.term(), Term::constant("x", job())]));
    assert_eq!(t.to_string(), "(forall ((x!1 Job) (y Job)) (distinct x!1 y x))");
}

#[test]
fn fresh_names_are_distinct() {
    let mut names = FreshNames::new();
    let (a, b) = (names.var("x", job()), names.var("x", job()));
    assert_ne!(a, b);
}

#[test]
fn large_and_deep_terms() {
    let t = Term::and((0..100_000).map(|i| b(&format!("p{i}"))));
    assert_eq!(t.size(), 100_001);
    let mut deep = b("p");
    for i in 0..2_000 {
        deep = Term::implies(b(&format!("q{i}")), deep);
    }
    assert_eq!(deep.size(), 4_001);
    assert_eq!(deep.to_string().matches("=>").count(), 2_000);
}

#[test]
fn terms_cross_threads() {
    fn check<T: Send + Sync>() {}
    check::<Term>();
    check::<Script>();
}

#[test]
fn script_text() {
    let mut s = Script::new();
    s.comment("two\nlines").declare_sort("Job").declare_enum(&EnumSort::new("Color", ["red", "sea green"]));
    s.declare_fun(&live()).declare_const("j", job());
    s.assert_named("live j", live().apply([Term::constant("j", job())])).push().check_sat().pop(1);
    assert_eq!(
        s.to_smtlib(),
        "(set-option :produce-models true)\n(set-option :produce-unsat-cores true)\n; two\n; lines\n\
         (declare-sort Job 0)\n(declare-datatypes ((Color 0)) (((red) (|sea green|))))\n\
         (declare-fun live (Job) Bool)\n(declare-fun j () Job)\n(assert (! (live j) :named |live j|))\n\
         (push 1)\n(check-sat)\n(pop 1)\n"
    );
}

#[test]
fn last_query_keeps_only_what_is_in_scope() {
    let mut s = Script::new();
    s.declare_const("p", Sort::Bool).declare_const("q", Sort::Bool);
    s.push().assert(b("p")).check_sat().pop(1);
    s.push().assert(b("q")).push().check_sat_assuming(&[b("p")]).pop(2).assert(Term::fals());
    let q = s.last_query().unwrap().to_smtlib();
    assert!(q.ends_with("(declare-fun q () Bool)\n(assert q)\n(check-sat-assuming (p))\n"), "{q}");
    assert!(!q.contains("(assert p)") && !q.contains("push"));
    assert!(Script::new().last_query().is_none());
}
