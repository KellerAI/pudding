# pudding-smt

A typed term IR, an SMT-LIB 2 printer and a driver for a `z3 -in` subprocess. It knows
nothing about Pudding. Standard library only. It runs `z3` from `PATH`, `$PUDDING_Z3` or `configure(..)`, and is
tested with 4.13.3 (`TESTED`).

```rust
use pudding_smt::*;
use std::time::Duration;

fn main() -> Result<(), SmtError> {
    let mut s = Z3Solver::with_timeout(Duration::from_secs(10))?;

    // Declarations. `declare_sort` and `declare_const` return what they declare.
    let job = s.declare_sort("Job")?;
    let principal = s.declare_sort("Principal")?;
    let owned_by = FuncDecl::predicate("ownedBy", [job.clone(), principal.clone()]);
    s.declare_fun(&owned_by)?;
    let a = s.declare_const("a", job.clone())?;
    let p = s.declare_const("p", principal.clone())?;
    let q = s.declare_const("q", principal.clone())?;

    // forall x u v. ownedBy(x,u) and ownedBy(x,v) => u = v
    let (x, u, v) = (Var::new("x", job), Var::new("u", principal.clone()), Var::new("v", principal));
    let both = Term::and([owned_by.apply([x.term(), u.term()]), owned_by.apply([x.term(), v.term()])]);
    let unique = Term::forall([x, u.clone(), v.clone()], Term::implies(both, Term::eq(u.term(), v.term())));
    s.assert_named("one-owner", &unique)?;
    s.assert(&owned_by.apply([a.clone(), p.clone()]))?;
    s.assert(&owned_by.apply([a, q.clone()]))?;

    assert_eq!(s.check_sat()?, SatResult::Sat);
    assert_eq!(s.classes_by_value(&[p.clone(), q.clone()])?.len(), 1);

    s.push()?;
    s.assert(&Term::neq(p, q))?;
    assert_eq!(s.check_sat()?, SatResult::Unsat);
    assert_eq!(s.get_unsat_core()?, ["one-owner"]);
    println!("{}", s.last_query().unwrap().to_smtlib()); // replay with `z3 file.smt2`
    s.pop(1)
}
```

## Terms

- `Term` is an immutable tree with shared nodes: cheap to clone, `Send + Sync`, compared
  structurally. Constructors check sorts and **panic** on a mismatch, which is a caller bug.
- `Term::and` and `Term::or` take any iterator, flatten, drop repeats and detect
  complementary conjuncts. The other constructors simplify only trivial cases.
- A `Var` is for quantifiers to bind. A declared constant is `Term::constant` (or
  `FuncDecl::constant(..).apply([])`) and is not a free variable.
- Quantifiers and `substitute` rename bound variables when a name would be captured, also
  by a declared constant. `FreshNames` supplies distinct names deterministically.
- `Term::quantified` accepts patterns. Variables that occur nowhere are dropped.
- `size()` counts the printed tree. `Display` does not share subterms; assertions are sent
  with `to_shared_text()`, which binds large closed ones by `let`.
- Any string can be a name. Names Z3 would misread are escaped as `|esc%...|` in the text
  and restored in models and cores. Constants, functions, enumeration constructors and
  assertion names share one namespace.

## Sessions

- `check_sat` returns `Sat`, `Unsat` or `Unknown(reason)`; the reason is `Timeout`,
  `Incomplete`, `Other` or `ProcessFailure`. An `(error ...)` from Z3 is always `Err`, with
  the command that caused it. `SmtError::Unavailable` means Z3 is missing or broken.
- The timeout is given to Z3. If a check overruns it by `Z3Config::grace`, the process is
  killed and the result is `Unknown(Timeout)`. Without a timeout there is no backstop.
- After a kill or crash, the next command starts a new process and restores everything in
  scope. The model or core of the lost process is gone.
- Changing an option other than the timeout, the seed included, also restarts the process.
- `Z3Config::logic` fixes the logic, and with it the solver inside Z3. `Z3Config::memory`
  limits the process; a check that needs more is `Unknown`.
- With `Z3Config::batch`, commands without an answer are sent along with the next question.
  An error still names its own command.
- `configure(Setup { dump, .. })` writes each session to a file, with every answer and its
  time as a comment.
- `get_value` needs concrete values and fails for a quantified term Z3 does not evaluate.
- `transcript()` is the whole session, `last_query()` only the last check with what was in
  scope. Both are `Script`s; `to_smtlib()` is a complete input file. `Z3Config::log_file`
  receives each command before it is sent, so it also shows one that hangs.

## Minimal cores

Assert each constraint as `selector => constraint`, then call
`minimal_cores(&mut solver, &selectors, &CoreLimits::default())` for all minimal
contradictory subsets or `minimize_core` for one. `incomplete: None` means the list is
exact; otherwise it names the limit or undecided check that may have hidden cores.

## Another backend

Implement `version`, `run`, `transcript` and `set_timeout` of the `Solver` trait. The
remaining actions are wrappers around `run`.
