//! Tests against a real `z3` on PATH. They fail, not skip, when it is missing.
use std::path::PathBuf;
use std::process::Command as Process;
use std::time::{Duration, Instant};

use pudding_smt::*;

fn z3() -> Z3Solver {
    Z3Solver::with_timeout(Duration::from_secs(30)).expect("these tests need z3 on PATH")
}
fn fake(mode: &str, timeout_ms: u64) -> Z3Solver {
    fake_with(mode, timeout_ms, false)
}

fn fake_batch() -> Z3Solver {
    fake_with("cancel", 5_000, true)
}

fn fake_with(mode: &str, timeout_ms: u64, batch: bool) -> Z3Solver {
    Z3Solver::new(Z3Config {
        // Through bash, so that the script needs no execute permission.
        program: "bash".into(),
        args: vec![concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/fake-z3.sh").to_string(), mode.to_string()],
        timeout: Some(Duration::from_millis(timeout_ms)),
        grace: Duration::from_millis(100),
        batch,
        ..Z3Config::default()
    })
    .unwrap()
}
fn b(name: &str) -> Term {
    Term::bool_const(name)
}
fn bools(s: &mut dyn Solver, names: &[&str]) -> Vec<Term> {
    names.iter().map(|n| s.declare_const(n, Sort::Bool).unwrap()).collect()
}
fn scratch(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("{name}-{}.smt2", std::process::id()))
}
/// Run plain `z3 file.smt2`.
fn replay(name: &str, text: &str) -> String {
    let path = scratch(name);
    std::fs::write(&path, text).unwrap();
    let out = Process::new("z3").arg(&path).output().unwrap();
    std::fs::remove_file(&path).unwrap();
    String::from_utf8(out.stdout).unwrap()
}
/// n+1 pigeons in n holes: hard for resolution, so it reliably exceeds a short limit.
fn pigeonhole(s: &mut dyn Solver, n: usize) {
    let mut at = Vec::new();
    for p in 0..=n {
        let names: Vec<String> = (0..n).map(|h| format!("p{p}h{h}")).collect();
        at.push(bools(s, &names.iter().map(String::as_str).collect::<Vec<_>>()));
        s.assert(&Term::or(at[p].iter().cloned())).unwrap();
    }
    for h in 0..n {
        for p in 0..=n {
            for q in 0..p {
                s.assert(&Term::or([Term::not(at[p][h].clone()), Term::not(at[q][h].clone())])).unwrap();
            }
        }
    }
}

struct Jobs {
    job: Sort,
    principal: Sort,
    live_job: FuncDecl,
    live_principal: FuncDecl,
    owned_by: FuncDecl,
}

/// Jobs, principals and "every live job has exactly one live owner".
fn jobs(s: &mut dyn Solver) -> Jobs {
    let job = s.declare_sort("Job").unwrap();
    let principal = s.declare_sort("Principal").unwrap();
    let j = Jobs {
        live_job: FuncDecl::predicate("liveJob", [job.clone()]),
        live_principal: FuncDecl::predicate("livePrincipal", [principal.clone()]),
        owned_by: FuncDecl::predicate("ownedBy", [job.clone(), principal.clone()]),
        job,
        principal,
    };
    for f in [&j.live_job, &j.live_principal, &j.owned_by] {
        s.declare_fun(f).unwrap();
    }
    j
}
impl Jobs {
    fn some_owner(&self) -> Term {
        let (x, p) = (Var::new("x", self.job.clone()), Var::new("p", self.principal.clone()));
        let owner = Term::and([self.live_principal.apply([p.term()]), self.owned_by.apply([x.term(), p.term()])]);
        Term::forall([x.clone()], Term::implies(self.live_job.apply([x.term()]), Term::exists([p], owner)))
    }
    fn one_owner(&self) -> Term {
        let x = Var::new("x", self.job.clone());
        let (p, q) = (Var::new("p", self.principal.clone()), Var::new("q", self.principal.clone()));
        let owned = |v: &Var| self.owned_by.apply([x.term(), v.term()]);
        let both = Term::and([self.live_job.apply([x.term()]), owned(&p), owned(&q)]);
        Term::quantified(
            Quantifier::Forall,
            [x.clone(), p.clone(), q.clone()],
            Term::implies(both, Term::eq(p.term(), q.term())),
            vec![vec![owned(&p), owned(&q)]],
        )
    }
}

#[test]
fn version_is_reported() {
    assert!(z3().version().starts_with("Z3 version "));
}

#[test]
fn missing_solver_is_an_environment_error() {
    let e = Z3Solver::new(Z3Config { program: "no-such-z3".into(), ..Z3Config::default() }).err().unwrap();
    assert!(matches!(&e, SmtError::Unavailable { program, .. } if program == "no-such-z3"));
    assert!(e.to_string().contains("not found"), "{e}");
    let e = Z3Solver::new(Z3Config { program: "false".into(), ..Z3Config::default() }).err().unwrap();
    assert!(matches!(e, SmtError::Unavailable { .. }));
}

#[test]
fn exactly_one_owner_end_to_end() {
    let mut s = z3();
    let j = jobs(&mut s);
    s.assert_named("some-owner", &j.some_owner()).unwrap();
    s.assert_named("one-owner", &j.one_owner()).unwrap();
    let a = s.declare_const("a", j.job.clone()).unwrap();
    s.assert_named("a-live", &j.live_job.apply([a.clone()])).unwrap();
    let p = s.declare_const("p", j.principal.clone()).unwrap();
    let q = s.declare_const("q", j.principal.clone()).unwrap();
    s.assert_named("p-owns", &j.owned_by.apply([a.clone(), p.clone()])).unwrap();
    assert_eq!(s.check_sat().unwrap(), SatResult::Sat);
    assert!(s.eval_bool(&j.owned_by.apply([a.clone(), p.clone()])).unwrap());

    s.push().unwrap();
    s.assert_named("q-differs", &Term::neq(p.clone(), q.clone())).unwrap();
    assert_eq!(s.check_sat().unwrap(), SatResult::Sat);
    assert!(!s.eval_bool(&j.owned_by.apply([a.clone(), q.clone()])).unwrap());
    let classes = s.classes_by_value(&[p.clone(), q.clone(), p.clone()]).unwrap();
    let members: Vec<_> = classes.iter().map(|c| c.members.clone()).collect();
    assert_eq!(members, [vec![p.clone(), p.clone()], vec![q.clone()]]);
    assert!(matches!(&classes[0].value, Value::Element(n) if n.starts_with("Principal!val!")));
    assert!(s.get_model().unwrap().contains("ownedBy"));

    s.assert_named("q-owns", &j.owned_by.apply([a.clone(), q.clone()])).unwrap();
    assert_eq!(s.check_sat().unwrap(), SatResult::Unsat);
    let core = s.get_unsat_core().unwrap();
    for name in ["one-owner", "p-owns", "q-owns", "q-differs", "a-live"] {
        assert!(core.iter().any(|c| c == name), "{name} missing from {core:?}");
    }
    assert!(!core.iter().any(|c| c == "some-owner"), "{core:?}");

    s.pop(1).unwrap();
    assert_eq!(s.check_sat().unwrap(), SatResult::Sat);
}

#[test]
fn values_of_every_sort() {
    let mut s = z3();
    let color = EnumSort::new("Color", ["red", "sea green", "and"]);
    s.declare_enum(&color).unwrap();
    let odd = s.declare_sort("My Job").unwrap();
    let c = s.declare_const("c", color.sort()).unwrap();
    let d = s.declare_const("d", color.sort()).unwrap();
    let j = s.declare_const("j", odd).unwrap();
    s.assert(&Term::neq(c.clone(), Term::enum_value(&color, "red"))).unwrap();
    s.assert(&Term::neq(c.clone(), Term::enum_value(&color, "and"))).unwrap();
    s.assert(&Term::eq(d.clone(), Term::enum_value(&color, "and"))).unwrap();
    assert_eq!(s.check_sat().unwrap(), SatResult::Sat);
    let values = s.get_value(&[c.clone(), d, j, Term::eq(c.clone(), c), Term::tru()]).unwrap();
    assert_eq!(values[..2], [Value::Enum("sea green".into()), Value::Enum("and".into())]);
    assert!(matches!(&values[2], Value::Element(n) if n.starts_with("My Job!val!")), "{values:?}");
    assert_eq!(values[3..], [Value::Bool(true), Value::Bool(true)]);
    assert_eq!(s.get_value(&[]).unwrap(), []);
}

#[test]
fn enumerations_are_finite() {
    let mut s = z3();
    let color = EnumSort::new("Color", ["red", "green"]);
    s.declare_enum(&color).unwrap();
    let vs: Vec<Term> = ["x", "y", "z"].iter().map(|n| s.declare_const(n, color.sort()).unwrap()).collect();
    s.assert(&Term::distinct(vs)).unwrap();
    assert_eq!(s.check_sat().unwrap(), SatResult::Unsat);
}

#[test]
fn arbitrary_names_survive() {
    let names = [
        "",
        "and",
        "true",
        "Int",
        "let",
        "!",
        "_",
        "a|b",
        "back\\slash",
        "new\nline",
        "sp ace",
        "\"q\"",
        ";c",
        "(",
        "é漢",
        "esc%and",
        "%",
        "0",
        "Job.owner#ensures[1]",
        "min",
        "select",
        "assert",
        "a",
        "A",
        "=>",
        "not",
    ];
    let mut s = z3();
    let sort = s.declare_sort("Set").unwrap();
    for (i, n) in names.iter().enumerate() {
        let c = s.declare_const(n, Sort::Bool).unwrap_or_else(|e| panic!("{n:?}: {e}"));
        s.assert(&Term::iff(c, Term::bool(i % 2 == 0))).unwrap();
        let f = FuncDecl::predicate(format!("f {n}"), [sort.clone()]);
        s.declare_fun(&f).unwrap();
        let x = Var::new(n, sort.clone());
        s.assert(&Term::forall([x.clone()], f.apply([x.term()]))).unwrap();
    }
    assert_eq!(s.check_sat().unwrap(), SatResult::Sat);
    let terms: Vec<Term> = names.iter().map(|n| b(n)).collect();
    let want: Vec<Value> = (0..names.len()).map(|i| Value::Bool(i % 2 == 0)).collect();
    assert_eq!(s.get_value(&terms).unwrap(), want);
    // The same names as assumptions, positive and negative, and as assertion names.
    let wrong: Vec<Term> =
        terms.iter().enumerate().map(|(i, t)| if i % 2 == 0 { Term::not(t.clone()) } else { t.clone() }).collect();
    for l in &wrong {
        assert_eq!(s.check_sat_assuming(std::slice::from_ref(l)).unwrap(), SatResult::Unsat);
        assert_eq!(s.get_unsat_literals(&wrong).unwrap(), [l.clone()]);
    }
    let mut s = z3();
    for n in names {
        s.push().unwrap();
        s.assert_named(n, &Term::fals()).unwrap();
        assert_eq!(s.check_sat().unwrap(), SatResult::Unsat);
        assert_eq!(s.get_unsat_core().unwrap(), [n]);
        s.pop(1).unwrap();
    }
}

#[test]
fn renaming_preserves_meaning() {
    // "something differs from the constant x" is satisfiable; captured, it would not be.
    let mut s = z3();
    let job = s.declare_sort("Job").unwrap();
    let c = s.declare_const("x", job.clone()).unwrap();
    let x = Var::new("x", job);
    s.assert(&Term::exists([x.clone()], Term::neq(x.term(), c))).unwrap();
    assert_eq!(s.check_sat().unwrap(), SatResult::Sat);
}

#[test]
fn quantified_boolean_formulas() {
    let (x, y, z) = (Var::new("x", Sort::Bool), Var::new("y", Sort::Bool), Var::new("z", Sort::Bool));
    let (tx, ty, tz) = (x.term(), y.term(), z.term());
    let ea = |body: Term| Term::exists([x.clone()], Term::forall([y.clone()], body));
    let ae = |body: Term| Term::forall([x.clone()], Term::exists([y.clone()], body));
    let xor = Term::xor(tx.clone(), ty.clone());
    let cases = [
        (ea(xor.clone()), false),
        (ae(xor.clone()), true),
        (ea(Term::or([tx.clone(), ty.clone()])), true),
        (ea(Term::and([tx.clone(), ty.clone()])), false),
        (ae(Term::and([tx.clone(), ty.clone()])), false),
        // One z must answer both values of y.
        (
            Term::exists(
                [x.clone(), z.clone()],
                Term::forall([y.clone()], Term::iff(tz.clone(), Term::and([tx.clone(), ty.clone()]))),
            ),
            true,
        ),
        (Term::exists([z.clone()], Term::forall([x.clone(), y.clone()], Term::iff(tz.clone(), xor.clone()))), false),
        (Term::forall([x.clone(), y.clone()], Term::exists([z.clone()], Term::iff(tz, xor))), true),
    ];
    for (t, want) in cases {
        for (t, want) in [(t.clone(), want), (Term::not(t), !want)] {
            let mut s = z3();
            s.assert(&t).unwrap();
            assert_eq!(s.check_sat().unwrap().is_sat(), want, "{t}");
        }
    }
}

#[test]
fn feasibility_shape_with_model_of_the_outer_choice() {
    // Choose e1..e8 so that for all u1..u8 the parity-free condition holds: e_i or u_i.
    let mut s = z3();
    let e: Vec<Term> = (0..8).map(|i| s.declare_const(&format!("e{i}"), Sort::Bool).unwrap()).collect();
    let u: Vec<Var> = (0..8).map(|i| Var::new(&format!("u{i}"), Sort::Bool)).collect();
    let body = Term::and(e.iter().zip(&u).map(|(e, u)| Term::or([e.clone(), u.term()])));
    s.assert(&Term::forall(u, body)).unwrap();
    assert_eq!(s.check_sat().unwrap(), SatResult::Sat);
    assert_eq!(s.get_value(&e).unwrap(), vec![Value::Bool(true); 8]);
    s.assert(&Term::not(e[3].clone())).unwrap();
    assert_eq!(s.check_sat().unwrap(), SatResult::Unsat);
}

#[test]
fn errors_surface_with_their_command() {
    let mut s = z3();
    let e = s.assert(&b("undeclared")).unwrap_err();
    assert!(
        matches!(&e, SmtError::Solver { command, message }
            if command == "(assert undeclared)" && message.contains("unknown constant undeclared")),
        "{e:?}"
    );
    // The session is still usable and the rejected command left no trace.
    let p = s.declare_const("p", Sort::Bool).unwrap();
    assert!(matches!(s.declare_const("p", Sort::Bool), Err(SmtError::Solver { .. })));
    assert!(matches!(s.assert_named("p", &p), Err(SmtError::Solver { .. })));
    assert!(matches!(s.get_model(), Err(SmtError::Solver { .. })));
    assert_eq!(s.check_sat().unwrap(), SatResult::Sat);
    assert!(matches!(s.get_unsat_core(), Err(SmtError::Solver { .. })));
    assert!(matches!(s.pop(1), Err(SmtError::Usage(_))));
    assert!(matches!(s.check_sat_assuming(&[Term::and([p.clone(), b("q")])]), Err(SmtError::Usage(_))));
    assert!(matches!(s.set_option(":no-such-option", "1"), Err(SmtError::Solver { .. })));
    assert_eq!(s.check_sat_assuming(&[p]).unwrap(), SatResult::Sat);
    assert!(!s.transcript().to_smtlib().contains("undeclared"));
}

#[test]
fn a_batch_fails_with_the_next_question_and_names_its_command() {
    let mut s = Z3Solver::new(Z3Config { batch: true, ..Z3Config::default() }).unwrap();
    let p = s.declare_const("p", Sort::Bool).unwrap();
    s.assert(&p).unwrap();
    s.push().unwrap();
    s.assert(&b("undeclared")).unwrap();
    for _ in 0..2 {
        let e = s.check_sat().unwrap_err();
        assert!(matches!(&e, SmtError::Solver { command, .. } if command == "(assert undeclared)"), "{e:?}");
    }
    s.pop(1).unwrap();
    s.push().unwrap();
    s.assert(&Term::not(p.clone())).unwrap();
    assert_eq!(s.check_sat().unwrap(), SatResult::Unsat);
    s.pop(1).unwrap();
    assert_eq!(s.check_sat().unwrap(), SatResult::Sat);
    assert_eq!(s.get_value(&[p]).unwrap(), [Value::Bool(true)]);
}

#[test]
fn dumped_scripts_replay() {
    let log = scratch("log");
    let _ = std::fs::remove_file(&log);
    let mut s = Z3Solver::new(Z3Config { log_file: Some(log.clone()), seed: Some(3), ..Z3Config::default() }).unwrap();
    let j = jobs(&mut s);
    s.assert_named("one owner", &j.one_owner()).unwrap();
    let a = s.declare_const("a", j.job.clone()).unwrap();
    let ps: Vec<Term> = ["p", "q"].iter().map(|n| s.declare_const(n, j.principal.clone()).unwrap()).collect();
    s.assert(&j.live_job.apply([a.clone()])).unwrap();
    for p in &ps {
        s.assert(&j.owned_by.apply([a.clone(), p.clone()])).unwrap();
    }
    assert_eq!(s.check_sat().unwrap(), SatResult::Sat);
    assert_eq!(replay("sat", &s.last_query().unwrap().to_smtlib()), "sat\n");
    s.push().unwrap();
    s.assert(&Term::distinct(ps)).unwrap();
    assert_eq!(s.check_sat().unwrap(), SatResult::Unsat);
    assert_eq!(s.get_unsat_core().unwrap(), ["one owner"]);
    assert_eq!(replay("unsat", &s.last_query().unwrap().to_smtlib()), "unsat\n");
    s.pop(1).unwrap();
    // An option changed late must not spoil the replay.
    s.set_option(":smt.core.minimize", "true").unwrap();
    s.set_seed(9).unwrap();
    assert_eq!(s.check_sat().unwrap(), SatResult::Sat);
    let all = "sat\nunsat\n(|one owner|)\nsat\n";
    assert_eq!(replay("transcript", &s.transcript().to_smtlib()), all);
    assert_eq!(replay("logged", &std::fs::read_to_string(&log).unwrap()), all);
    std::fs::remove_file(&log).unwrap();
}

#[test]
fn a_hand_built_script_runs_and_replays() {
    let mut script = Script::new();
    script.declare_const("p", Sort::Bool).assert_named("np", Term::not(b("p")));
    script.check_sat().check_sat_assuming(&[b("p")]).push_command(Command::GetUnsatCore);
    let answers = z3().run_script(&script).unwrap();
    assert_eq!(answers[..2], [Response::Check(SatResult::Sat), Response::Check(SatResult::Unsat)]);
    assert!(matches!(&answers[2], Response::UnsatCore(c) if c.len() == 2));
    assert!(replay("hand", &script.to_smtlib()).starts_with("sat\nunsat\n("));
}

#[test]
fn timeout_is_reported_and_the_session_continues() {
    // A long grace period, so that only Z3's own limit can end the check in time.
    let mut s = Z3Solver::new(Z3Config { grace: Duration::from_secs(300), ..Z3Config::default() }).unwrap();
    let p = s.declare_const("p", Sort::Bool).unwrap();
    s.push().unwrap();
    pigeonhole(&mut s, 12);
    s.set_timeout(Some(Duration::from_millis(200))).unwrap();
    let start = Instant::now();
    assert_eq!(s.check_sat().unwrap(), SatResult::Unknown(UnknownReason::Timeout));
    assert!(start.elapsed() < Duration::from_secs(60));
    s.pop(1).unwrap();
    s.set_timeout(None).unwrap();
    assert_eq!(s.check_sat_assuming(&[p]).unwrap(), SatResult::Sat);
}

#[test]
fn a_killed_process_is_restored() {
    // No grace at all: the backstop fires together with Z3's own limit.
    let mut s = Z3Solver::new(Z3Config { grace: Duration::ZERO, ..Z3Config::default() }).unwrap();
    let ps = bools(&mut s, &["p", "q"]);
    s.assert_named("only-q", &Term::and([Term::not(ps[0].clone()), ps[1].clone()])).unwrap();
    s.push().unwrap();
    pigeonhole(&mut s, 12);
    s.set_timeout(Some(Duration::from_millis(1))).unwrap();
    assert_eq!(s.check_sat().unwrap(), SatResult::Unknown(UnknownReason::Timeout));
    s.set_timeout(None).unwrap();
    s.pop(1).unwrap();
    assert_eq!(s.check_sat().unwrap(), SatResult::Sat);
    assert_eq!(s.get_value(&ps).unwrap(), [Value::Bool(false), Value::Bool(true)]);
    assert_eq!(s.check_sat_assuming(&ps[..1]).unwrap(), SatResult::Unsat);
    assert!(s.get_unsat_core().unwrap().contains(&"only-q".to_string()));
}

#[test]
fn backstop_kills_a_hung_solver() {
    let mut s = fake("hang", 100);
    for _ in 0..2 {
        let start = Instant::now();
        assert_eq!(s.check_sat().unwrap(), SatResult::Unknown(UnknownReason::Timeout));
        assert!(start.elapsed() < Duration::from_secs(10));
    }
}

#[test]
fn crashes_are_not_answers() {
    let mut s = fake("crash", 5_000);
    for _ in 0..2 {
        let SatResult::Unknown(UnknownReason::ProcessFailure(m)) = s.check_sat().unwrap() else { panic!() };
        assert!(m.contains("exit status: 7") && m.contains("about to fail"), "{m}");
    }
    assert!(matches!(s.get_model(), Err(SmtError::Process { .. })));
    assert!(matches!(fake("garbage", 5_000).check_sat(), Err(SmtError::Protocol { .. })));
    assert!(matches!(fake("silent", 5_000).check_sat(), Err(SmtError::Protocol { .. })));
    let r = fake("oom", 5_000).check_sat().unwrap();
    assert!(matches!(r, SatResult::Unknown(UnknownReason::ProcessFailure(_))), "{r}");
}

#[test]
fn a_cancelled_command_is_repeated() {
    cancelled(fake("cancel", 5_000));
    cancelled(fake_batch());
}

fn cancelled(mut s: Z3Solver) {
    for _ in 0..3 {
        assert_eq!(s.check_sat().unwrap(), SatResult::Sat);
        s.push().unwrap();
    }
    assert_eq!(s.check_sat().unwrap(), SatResult::Sat);
    s.pop(3).unwrap();
    assert_eq!(s.check_sat().unwrap(), SatResult::Sat);
}

#[test]
fn a_command_that_always_fails_costs_only_its_scope() {
    failing(fake("cancel", 5_000));
    failing(fake_batch());
}

fn failing(mut s: Z3Solver) {
    let ps = bools(&mut s, &["p", "poison"]);
    s.push().unwrap();
    s.push().unwrap();
    s.assert(&ps[1]).unwrap();
    // What comes later in the scope is left out of the solver, so nothing may be concluded.
    s.push().unwrap();
    s.assert(&ps[0]).unwrap();
    for left in [2, 1] {
        assert!(
            matches!(s.check_sat().unwrap(), SatResult::Unknown(UnknownReason::ProcessFailure(_))),
            "{left} scopes above"
        );
        s.pop(1).unwrap();
    }
    assert_eq!(s.check_sat().unwrap(), SatResult::Sat);
    // A model that is gone cannot be asked for again, and the caller is told.
    let e = s.get_value(&ps[..1]).unwrap_err();
    assert!(e.is_lost(), "{e}");
    assert_eq!(s.check_sat().unwrap(), SatResult::Sat);
    s.pop(1).unwrap();
}

#[test]
fn incomplete_is_told_apart_from_timeout() {
    // Without model-based instantiation Z3 cannot confirm a quantified model.
    let options = [":auto_config", ":smt.mbqi"].map(|k| (k.to_string(), "false".to_string())).to_vec();
    let mut s = Z3Solver::new(Z3Config { options, ..Z3Config::default() }).unwrap();
    let j = jobs(&mut s);
    s.assert(&j.one_owner()).unwrap();
    s.assert(&j.some_owner()).unwrap();
    let r = s.check_sat().unwrap();
    assert!(matches!(r, SatResult::Unknown(UnknownReason::Incomplete(_))), "{r}");
}

#[test]
fn large_traffic_does_not_deadlock() {
    let mut s = z3();
    let names: Vec<String> = (0..20_000).map(|i| format!("a_rather_long_constant_name_{i}")).collect();
    let f = FuncDecl::predicate("f", [Sort::Bool]);
    s.declare_fun(&f).unwrap();
    for n in &names {
        s.declare_const(n, Sort::Bool).unwrap();
    }
    let all: Vec<Term> = names.iter().map(|n| b(n)).collect();
    s.assert(&Term::and(all.iter().cloned())).unwrap();
    assert_eq!(s.check_sat().unwrap(), SatResult::Sat);
    assert_eq!(s.get_value(&all).unwrap(), vec![Value::Bool(true); all.len()]);
    assert!(s.get_model().unwrap().len() > 500_000);
}

#[test]
fn verdicts_do_not_depend_on_the_seed() {
    let mut s = z3();
    let j = jobs(&mut s);
    s.assert(&j.one_owner()).unwrap();
    s.assert(&j.some_owner()).unwrap();
    let a = s.declare_const("a", j.job.clone()).unwrap();
    s.assert(&j.live_job.apply([a.clone()])).unwrap();
    let p = Var::new("p", j.principal.clone());
    let unowned = Term::forall([p.clone()], Term::not(j.owned_by.apply([a, p.term()])));
    for seed in 0..5 {
        s.set_seed(seed).unwrap();
        assert_eq!(s.check_sat().unwrap(), SatResult::Sat);
        s.push().unwrap();
        s.assert(&unowned).unwrap();
        assert_eq!(s.check_sat().unwrap(), SatResult::Unsat);
        s.pop(1).unwrap();
    }
    let text = s.transcript().to_smtlib();
    assert!(text.contains("(set-option :smt.random_seed 4)") && text.contains("(set-option :sat.random_seed 4)"));
}

/// `sel => constraint` for each name; returns the selectors.
fn select(s: &mut dyn Solver, constraints: &[(&str, Term)]) -> Vec<Term> {
    constraints
        .iter()
        .map(|(n, c)| {
            let sel = s.declare_const(&format!("sel {n}"), Sort::Bool).unwrap();
            s.assert(&Term::implies(sel.clone(), c.clone())).unwrap();
            sel
        })
        .collect()
}
fn names(cores: &[Core]) -> Vec<Vec<String>> {
    let name = |t: &Term| t.to_string().trim_matches('|').trim_start_matches("sel ").to_string();
    cores.iter().map(|c| c.selectors.iter().map(name).collect()).collect()
}

/// safety = C and D and (R or F).
fn safety(s: &mut dyn Solver) -> Vec<Term> {
    let v = bools(s, &["c", "d", "r", "f"]);
    let safe = Term::and([v[0].clone(), v[1].clone(), Term::or([v[2].clone(), v[3].clone()])]);
    s.assert(&Term::not(safe)).unwrap();
    let parts: Vec<(&str, Term)> = ["C", "D", "R", "F"].into_iter().zip(v).collect();
    select(s, &parts)
}

#[test]
fn minimal_supports_of_safety() {
    let mut s = z3();
    let sels = safety(&mut s);
    let got = minimal_cores(&mut s, &sels, &CoreLimits::default()).unwrap();
    assert_eq!(got.incomplete, None);
    assert_eq!(names(&got.cores), [["C", "D", "R"], ["C", "D", "F"]]);
    assert!(got.cores.iter().all(|c| c.minimal));

    let one = minimize_core(&mut s, &sels, None).unwrap().unwrap();
    assert!(one.minimal);
    assert!(names(&got.cores).contains(&names(&[one])[0]));
    assert_eq!(minimize_core(&mut s, &sels[1..], None).unwrap(), None);
}

#[test]
fn core_limits_are_reported() {
    let mut s = z3();
    let sels = safety(&mut s);
    let one = minimal_cores(&mut s, &sels, &CoreLimits { max_cores: 1, max_time: None }).unwrap();
    assert_eq!((one.cores.len(), one.incomplete), (1, Some(Stop::MaxCores)));
    let none = minimal_cores(&mut s, &sels, &CoreLimits { max_cores: 9, max_time: Some(Duration::ZERO) }).unwrap();
    assert_eq!((none.cores.len(), none.incomplete), (0, Some(Stop::MaxTime)));
}

#[test]
fn undecided_checks_make_the_enumeration_incomplete() {
    let mut s = fake("hang", 10);
    let sels = bools(&mut s, &["a", "b"]);
    let got = minimal_cores(&mut s, &sels, &CoreLimits::default()).unwrap();
    assert_eq!(got.cores, []);
    assert_eq!(got.incomplete, Some(Stop::Unknown(UnknownReason::Timeout)));
}

#[test]
fn degenerate_core_queries() {
    let mut s = z3();
    let ps = bools(&mut s, &["p", "q"]);
    let limits = CoreLimits::default();
    assert_eq!(minimal_cores(&mut s, &ps, &limits).unwrap().cores, []);
    assert_eq!(minimal_cores(&mut s, &[], &limits).unwrap().cores, []);
    // Repeated and negated selectors.
    let lits = [ps[0].clone(), Term::not(ps[0].clone()), ps[1].clone(), ps[0].clone()];
    let got = minimal_cores(&mut s, &lits, &limits).unwrap();
    assert_eq!(got.cores, [Core { selectors: lits[..2].to_vec(), minimal: true }]);
    s.assert(&Term::fals()).unwrap();
    let got = minimal_cores(&mut s, &ps, &limits).unwrap();
    assert_eq!(got, CoreEnumeration { cores: vec![Core { selectors: vec![], minimal: true }], incomplete: None });
}

/// Compare with brute force over all subsets, on pseudo-random clause sets.
#[test]
fn enumeration_matches_brute_force() {
    let mut state = 12345u32;
    let mut random = |n: u32| {
        state = state.wrapping_mul(1_103_515_245).wrapping_add(12_345);
        (state >> 16) % n
    };
    let mut total = 0;
    for _ in 0..12 {
        const N: usize = 8;
        // Clauses over three variables: (variable, sign) pairs.
        let clauses: Vec<Vec<(u32, bool)>> =
            (0..N).map(|_| (0..1 + random(2)).map(|_| (random(3), random(2) == 0)).collect()).collect();
        let sat = |set: usize| {
            (0..8u32).any(|a| {
                let holds = |c: &Vec<(u32, bool)>| c.iter().any(|(v, pos)| ((a >> v) & 1 == 1) == *pos);
                (0..N).filter(|i| set >> i & 1 == 1).all(|i| holds(&clauses[i]))
            })
        };
        let mut want: Vec<Vec<String>> = (0..1usize << N)
            .filter(|s| !sat(*s) && (0..N).all(|i| s >> i & 1 == 0 || sat(s & !(1 << i))))
            .map(|s| (0..N).filter(|i| s >> i & 1 == 1).map(|i| i.to_string()).collect())
            .collect();
        want.sort_by(|a, b| (a.len(), a).cmp(&(b.len(), b)));

        let mut s = z3();
        let v = bools(&mut s, &["x", "y", "z"]);
        let lit =
            |(i, pos): &(u32, bool)| if *pos { v[*i as usize].clone() } else { Term::not(v[*i as usize].clone()) };
        let labels: Vec<String> = (0..N).map(|i| i.to_string()).collect();
        let parts: Vec<(&str, Term)> =
            labels.iter().map(String::as_str).zip(clauses.iter().map(|c| Term::or(c.iter().map(lit)))).collect();
        let sels = select(&mut s, &parts);
        let got = minimal_cores(&mut s, &sels, &CoreLimits { max_cores: 1000, max_time: None }).unwrap();
        assert_eq!(got.incomplete, None);
        assert_eq!(names(&got.cores), want);
        total += want.len();
    }
    assert!(total > 20, "too few cores ({total}) to mean anything");
}

#[test]
fn a_transcript_is_kept_only_on_request() {
    for keep in [true, false] {
        let mut s = Z3Solver::new(Z3Config { keep, ..Z3Config::default() }).unwrap();
        let before = s.transcript().commands().len();
        s.push().unwrap();
        s.check_sat().unwrap();
        s.pop(1).unwrap();
        assert_eq!(s.transcript().commands().len() > before, keep);
        assert_eq!(s.last_query().is_some(), keep);
    }
}

#[test]
fn a_logic_is_kept_and_a_term_outside_it_is_an_error() {
    let mut s = Z3Solver::new(Z3Config { logic: Some("QF_FD"), ..Z3Config::default() }).unwrap();
    let v = bools(&mut s, &["p", "q"]);
    s.assert(&Term::or(v.clone())).unwrap();
    assert_eq!(s.check_sat_assuming(&[Term::not(v[0].clone())]).unwrap(), SatResult::Sat);
    assert_eq!(s.get_value(&v).unwrap(), [Value::Bool(false), Value::Bool(true)]);
    assert_eq!(s.check_sat_assuming(&v.iter().cloned().map(Term::not).collect::<Vec<_>>()).unwrap(), SatResult::Unsat);
    assert!(s.transcript().to_smtlib().contains("(set-logic QF_FD)"));
    let quantified = |s: &mut Z3Solver| {
        let t = Sort::uninterpreted("T");
        s.declare_sort("T")?;
        let f = FuncDecl::predicate("f", [t.clone()]);
        s.declare_fun(&f)?;
        let x = Var::new("x", t);
        s.assert(&Term::forall([x.clone()], f.apply([x.term()])))?;
        s.check_sat()
    };
    // Never a wrong answer: an error, no answer, or the right one.
    assert!(!matches!(quantified(&mut s), Ok(SatResult::Unsat)));
}

#[test]
fn a_check_that_needs_more_memory_has_no_answer() {
    let config = Z3Config { memory: Some(24), timeout: Some(Duration::from_secs(60)), ..Z3Config::default() };
    let mut s = Z3Solver::new(config).unwrap();
    // Reached while the formula is read, or during the check.
    let answer = (|| {
        let v: Vec<Term> =
            (0..20_000).map(|i| s.declare_const(&format!("v{i}"), Sort::Bool)).collect::<Result<_, _>>()?;
        for i in 0..v.len() {
            let pick = |k: usize| v[(i * k + 7) % v.len()].clone();
            s.assert(&Term::xor(Term::xor(pick(3), pick(11)), Term::xor(pick(101), pick(977))))?;
        }
        s.check_sat()
    })();
    assert!(!matches!(answer, Ok(SatResult::Sat | SatResult::Unsat)), "{answer:?}");
}

/// Z3 finds no difference between a term with and without names for shared subterms.
#[test]
fn shared_subterms_are_written_once_and_mean_the_same() {
    let mut s = z3();
    let j = jobs(&mut s);
    let v = bools(&mut s, &["p", "q", "esc%%0", "%0"]);
    let a = s.declare_const("a", j.job.clone()).unwrap();
    let (x, p) = (Var::new("x", j.job.clone()), Var::new("p", j.principal.clone()));
    // Shared, and closed only outside of the quantifier over x.
    let open =
        Term::exists([p.clone()], Term::and([j.owned_by.apply([x.term(), p.term()]), j.live_job.apply([x.term()])]));
    let mut t =
        Term::forall([x.clone()], Term::or([Term::xor(open.clone(), v[0].clone()), Term::and([open, v[1].clone()])]));
    for i in 0..12 {
        let other = Term::and([v[i % 4].clone(), j.live_job.apply([a.clone()])]);
        t = Term::xor(Term::ite(v[(i + 1) % 4].clone(), t.clone(), other), t);
    }
    let (plain, shared) = (t.to_string(), t.to_shared_text());
    assert!(shared.len() * 50 < plain.len() && shared.contains("(let (("), "{shared}");
    s.assert(&t).unwrap();
    let mut text = s.transcript().to_smtlib();
    assert!(text.contains(&shared));
    text.push_str(&format!("\n(assert (not (= {plain} {shared})))\n(check-sat)\n"));
    // Both read as the same term, so the solver has nothing to do.
    assert_eq!(replay("shared", &text).trim(), "unsat");
}

/// Not one wait for each command.
#[test]
fn a_solver_that_never_answers_is_unavailable() {
    let begin = Instant::now();
    let script = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/fake-z3.sh").to_string();
    let config = Z3Config {
        program: "bash".into(),
        args: vec![script, "mute".into()],
        command_timeout: Duration::from_millis(300),
        ..Z3Config::default()
    };
    let answer = Z3Solver::new(config).and_then(|mut s| s.check_sat());
    assert!(matches!(answer, Err(SmtError::Unavailable { .. })), "{answer:?}");
    assert!(begin.elapsed() < Duration::from_secs(5));
}
