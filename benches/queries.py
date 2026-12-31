#!/usr/bin/env python3
"""What kind of formula a dumped query is, and how else it could be put to Z3.

    queries.py classify FILE.smt2...     shape and fragment, one line of JSON each
    queries.py try FILE.smt2...          time, answer, and whether it settles the query, of each formulation

A set of formulas is in the decidable fragment that is meant here (stratified, many-sorted EPR) if no
sort can reach itself by edges from the sort of a universal variable to that of an existential one in
its scope, by polarity, and from argument to result sorts of functions. Sorts with finitely many
values do not count.
"""

import argparse
import itertools
import json
import math
import re
import resource
import subprocess
import sys
import time

sys.setrecursionlimit(100000)
TOKEN = re.compile(r'\s+|;[^\n]*|(\|[^|]*\||"(?:[^"]|"")*"|[()]|[^\s()|;"]+)')


def parse(text):
    stack = [[]]
    for m in TOKEN.finditer(text):
        t = m.group(1)
        if t is None:
            continue
        if t == "(":
            stack.append([])
        elif t == ")":
            done = tuple(stack.pop())
            stack[-1].append(done)
        else:
            stack[-1].append(t)
    return stack[0]


def show(x):
    return x if isinstance(x, str) else "(" + " ".join(map(show, x)) + ")"


def inline_lets(x, env):
    if isinstance(x, str):
        return env.get(x, x)
    if x and x[0] == "let":
        new = dict(env)
        new.update({v: inline_lets(t, env) for v, t in x[1]})
        return inline_lets(x[2], new)
    return tuple(inline_lets(y, env) for y in x)


class Query:
    def __init__(self, text):
        self.commands = [c for c in parse(text) if c[0] not in ("set-option", "set-info")]
        self.logic = next((c[1] for c in self.commands if c[0] == "set-logic"), None)
        self.finite = {"Bool"}
        self.functions = {}
        self.declarations, self.assertions, self.check = [], [], None
        for c in self.commands:
            if c[0] == "assert":
                self.assertions.append(inline_lets(c[1], {}))
            elif c[0].startswith("check-sat"):
                self.check = c
            elif c[0].startswith("declare"):
                self.declarations.append(c)
                if c[0] == "declare-datatypes":
                    self.finite.update(name for name, _ in c[1])
                if c[0] == "declare-fun":
                    self.functions[c[1]] = (c[2], c[3])
        self.assumed = set(self.check[1]) if self.check and len(self.check) > 1 else set()

    # ---- Fragment ----

    def edges(self, formulas):
        """Edges between infinite sorts, with whether they come from a quantifier or a function."""
        out = set()

        def go(x, positive, universal):
            """`positive` is None where both polarities count."""
            if isinstance(x, str):
                return
            op = x[0]
            if op in ("forall", "exists"):
                sorts = {s for _, s in x[1]} - self.finite
                for p in [True, False] if positive is None else [positive]:
                    if (op == "forall") == p:
                        go(x[2], p, universal | sorts)
                    else:
                        # Only variables that occur below matter for the Skolem function.
                        out.update((u, s, "quantifier") for u in universal for s in sorts)
                        go(x[2], p, universal)
                return
            if op == "!":
                return go(x[1], positive, universal)
            if op == "not":
                return go(x[1], None if positive is None else not positive, universal)
            if op == "=>":
                for y in x[1:-1]:
                    go(y, None if positive is None else not positive, universal)
                return go(x[-1], positive, universal)
            if op in ("and", "or"):
                for y in x[1:]:
                    go(y, positive, universal)
                return
            if op == "ite":
                go(x[1], None, universal)
                go(x[2], positive, universal)
                return go(x[3], positive, universal)
            for y in x[1:]:
                go(y, None, universal)

        for f in formulas:
            go(f, True, frozenset())
        for params, result in self.functions.values():
            if result not in self.finite:
                out.update((p, result, "function") for p in params if p not in self.finite)
        return out

    def cyclic(self, formulas):
        edges = {(a, b) for a, b, _ in self.edges(formulas)}
        reach = set(edges)
        while True:
            more = {(a, d) for a, b in reach for c, d in edges if b == c} - reach
            if not more:
                return sorted({a for a, b in reach if a == b})
            reach |= more

    # ---- Formulations ----

    def named(self):
        """Every closed quantified subformula gets a name, so that it stands under no quantifier."""
        names, defs = {}, []

        def free(x, bound):
            if isinstance(x, str):
                return {x} & bound
            if x[0] in ("forall", "exists"):
                return free(x[2], bound - {v for v, _ in x[1]})
            return set().union(*(free(y, bound) for y in x)) if x else set()

        def go(x, bound):
            if isinstance(x, str) or not x:
                return x
            if x[0] in ("forall", "exists"):
                inner = (x[0], x[1], go(x[2], bound | {v for v, _ in x[1]}))
                if bound and not free(x, bound):
                    key = canonical(inner)
                    if key not in names:
                        names[key] = f"closed!{len(names)}"
                        defs.append((names[key], inner))
                    return names[key]
                return inner
            return tuple(go(y, bound) for y in x)

        out = [go(a, frozenset()) for a in self.assertions]
        return defs, out

    def reached(self):
        """The same with quantifiers pushed inwards past what does not mention their variables."""

        def free(x):
            if isinstance(x, str):
                return {x}
            if x and x[0] in ("forall", "exists"):
                return free(x[2]) - {v for v, _ in x[1]}
            return set().union(*map(free, x)) if x else set()

        def neg(x):
            return x[1] if not isinstance(x, str) and x[0] == "not" else ("not", x)

        def nnf(x, positive):
            if isinstance(x, str):
                return x if positive else ("not", x)
            op = x[0]
            if op == "not":
                return nnf(x[1], not positive)
            if op == "=>":
                parts = [nnf(y, not positive) for y in x[1:-1]] + [nnf(x[-1], positive)]
                return ("or" if positive else "and", *parts)
            if op in ("and", "or"):
                return (op if positive else {"and": "or", "or": "and"}[op], *(nnf(y, positive) for y in x[1:]))
            if op in ("forall", "exists"):
                q = op if positive else {"forall": "exists", "exists": "forall"}[op]
                return push(q, x[1], nnf(x[2], positive))
            if op == "=" and quantified(x) or op == "ite" and quantified(x):
                if op == "=":
                    a, b = x[1], x[2]
                    return nnf(("and", ("=>", a, b), ("=>", b, a)), positive)
                return nnf(("and", ("=>", x[1], x[2]), ("or", x[1], x[3])), positive)
            return x if positive else ("not", x)

        def quantified(x):
            return not isinstance(x, str) and bool(x) and (x[0] in ("forall", "exists") or any(map(quantified, x)))

        def flat(op, x):
            if not isinstance(x, str) and x[0] == op:
                return [z for y in x[1:] for z in flat(op, y)]
            return [x]

        def join(op, xs):
            return xs[0] if len(xs) == 1 else (op, *xs)

        def push(q, vars_, body):
            vars_ = tuple(v for v in vars_ if v[0] in free(body))
            if not vars_:
                return body
            same, other = ("and", "or") if q == "forall" else ("or", "and")
            parts = flat(same, body)
            if len(parts) > 1:
                return join(same, [push(q, vars_, p) for p in parts])
            parts, names = flat(other, body), {v for v, _ in vars_}
            out = [p for p in parts if not free(p) & names]
            inside = [p for p in parts if free(p) & names]
            if out:
                return join(other, [*out, push(q, vars_, join(other, inside))])
            return (q, vars_, body)

        return [nnf(a, True) for a in self.assertions]

    def in_universe(self, size):
        """Every infinite sort has at most `size` elements: a model found is one of the original."""
        sorts = [c[1] for c in self.declarations if c[0] == "declare-sort"]
        elements = {s: [f"|u!{s.strip('|')}!{i}|" for i in range(size)] for s in sorts}
        extra = [(e, s) for s, es in elements.items() for e in es]

        def expand(x):
            if isinstance(x, str) or not x:
                return x
            if x[0] in ("forall", "exists"):
                inside = tuple(v for v in x[1] if v[1] not in elements)
                outside = [v for v in x[1] if v[1] in elements]
                body = expand(x[2])
                body = (x[0], inside, body) if inside else body
                rows = itertools.product(*(elements[s] for _, s in outside))
                each = [subst(body, {v: e for (v, _), e in zip(outside, row)}) for row in rows]
                return ("and" if x[0] == "forall" else "or", *each)
            return tuple(expand(y) for y in x)

        out = [expand(a) for a in self.assertions]
        for name, (params, result) in self.functions.items():
            if result in elements:
                assert not params, "only constants of infinite sorts are expected"
                out.append(("or", *(("=", name, e) for e in elements[result])))
        return extra, out

    def instances(self, depth, most=100000):
        """Existential variables become Skolem functions, universal ones their instances for terms with
        up to `depth` such functions on each other. Unsatisfiable only if the original is."""
        functions, terms = [], {}
        for name, (params, result) in self.functions.items():
            if not params and result not in self.finite:
                terms.setdefault(result, []).append(name)

        def skolem(x, outer, env):
            if isinstance(x, str):
                return env.get(x, x)
            if x and x[0] == "forall":
                names = tuple((f"|{v.strip('|')}!{len(functions)}!{len(outer)}|", s) for v, s in x[1])
                inner = {**env, **{v: n for (v, _), (n, _) in zip(x[1], names)}}
                return ("forall", names, skolem(x[2], outer + list(names), inner))
            if x and x[0] == "exists":
                inner = dict(env)
                for v, s in x[1]:
                    name = f"sk!{len(functions)}"
                    functions.append((name, tuple(t for _, t in outer), s))
                    inner[v] = (name, *(n for n, _ in outer)) if outer else name
                return skolem(x[2], outer, inner)
            return tuple(skolem(y, outer, env) for y in x)

        formulas = [skolem(a, [], {}) for a in self.reached()]
        for name, params, result in functions:
            if not params and result not in self.finite:
                terms.setdefault(result, []).append(name)
        for _ in range(depth):
            more = {}
            for name, params, result in functions:
                if params and result not in self.finite and all(p in terms for p in params):
                    if math.prod(len(terms[p]) for p in params) > most // 20:
                        raise OverflowError
                    for row in itertools.product(*(terms[p] for p in params)):
                        more.setdefault(result, []).append((name, *row))
            for sort, ts in more.items():
                terms[sort] = list(dict.fromkeys(terms.get(sort, []) + ts))
        count = 0

        def expand(x):
            nonlocal count
            if isinstance(x, str) or not x:
                return x
            if x[0] == "forall":
                inside = tuple(v for v in x[1] if v[1] in self.finite)
                outside = [v for v in x[1] if v[1] not in self.finite]
                out = []
                for row in itertools.product(*(terms.get(s, []) for _, s in outside)):
                    count += 1
                    if count > most:
                        raise OverflowError
                    y = expand(subst(x[2], {v: t for (v, _), t in zip(outside, row)}))
                    out.append(("forall", inside, y) if inside else y)
                return ("and", *out) if out else "true"
            return tuple(expand(y) for y in x)

        return functions, [expand(f) for f in formulas]


def subst(x, env):
    if isinstance(x, str):
        return env.get(x, x)
    if x and x[0] in ("forall", "exists"):
        env = {k: v for k, v in env.items() if k not in {n for n, _ in x[1]}}
        return (x[0], x[1], subst(x[2], env))
    return tuple(subst(y, env) for y in x)


def canonical(x):
    names = {}

    def go(x):
        if isinstance(x, str):
            return names.get(x, x)
        if x and x[0] in ("forall", "exists"):
            for v, _ in x[1]:
                names[v] = f"%{len(names)}"
            return (x[0], tuple((names[v], s) for v, s in x[1]), go(x[2]))
        return tuple(go(y) for y in x)

    return show(go(x))


def script(q, assertions, extra=(), options=(), check=None):
    out = [f"(set-option {o})" for o in options]
    out += [f"(set-logic {q.logic})"] if q.logic else []
    out += [show(d) for d in q.declarations]
    out += [f"(declare-fun {e[0]} ({' '.join(e[1]) if len(e) == 3 else ''}) {e[-1]})" for e in extra]
    out += [f"(assert {show(a)})" for a in assertions]
    # What is assumed is asserted: only the answer matters here, not a core.
    out += [f"(assert {show(a)})" for a in sorted(map(show, q.assumed))]
    return "\n".join([*out, check or "(check-sat)", ""])


NO_MATCH = [":smt.ematching false"]


def variants(q):
    """Name, script, and the answers that hold for the original query too."""
    both = ("sat", "unsat")
    defs, named = q.named()
    names = [(n, "Bool") for n, _ in defs]
    named = [("=", n, d) for n, d in defs] + named
    yield "as sent, new process", script(q, q.assertions, options=NO_MATCH), both
    yield "as sent, seed 7", script(q, q.assertions, options=[*NO_MATCH, ":smt.random_seed 7"]), both
    yield "e-matching on", script(q, q.assertions), both
    yield "closed parts named", script(q, named, names, NO_MATCH), both
    yield "quantifiers inwards", script(q, q.reached(), options=NO_MATCH), both
    for size in (2, 3, 4):
        extra, out = q.in_universe(size)
        yield f"universe of {size}", script(q, out, extra), ("sat",)
    for depth in (0, 1, 2):
        try:
            extra, out = q.instances(depth)
        except (OverflowError, MemoryError):
            continue
        yield f"Skolem functions, instances of depth {depth}", script(q, out, extra), ("unsat",)


def unlimited():
    """The limit of this program is not one for the solver, which has its own."""
    resource.setrlimit(resource.RLIMIT_AS, (resource.RLIM_INFINITY, resource.RLIM_INFINITY))


def ask(text, limit, z3="z3"):
    begin = time.monotonic()
    try:
        p = subprocess.run([z3, "-in", f"-T:{limit}", "-memory:2048"], input=text, capture_output=True, text=True, timeout=limit + 5, preexec_fn=unlimited)
        answer = next((l for l in p.stdout.split("\n") if l), f"no answer, exit {p.returncode}")[:60]
    except subprocess.TimeoutExpired:
        answer = "timeout"
    return answer, round((time.monotonic() - begin) * 1000)


def shape(q, path):
    def quantifiers(x):
        if isinstance(x, str) or not x:
            return 0
        return (x[0] in ("forall", "exists")) + sum(map(quantifiers, x[2:] if x[0] in ("forall", "exists") else x))

    defs, named = q.named()
    edges = q.edges(q.assertions)
    return {
        "file": path,
        "assertions": len(q.assertions),
        "quantifiers": sum(map(quantifiers, q.assertions)),
        "infinite_sorts": sum(c[0] == "declare-sort" for c in q.declarations),
        "functions_into_infinite_sorts": sum(1 for p, r in q.functions.values() if p and r not in q.finite),
        "arithmetic": any(s in q.finite - {"Bool"} and s in ("Int", "Real") for s in q.finite),
        "cycles_as_sent": q.cyclic(q.assertions),
        "cycles_closed_parts_named": q.cyclic([d for _, d in defs] + [("not", d) for _, d in defs] + named),
        "cycles_quantifiers_inwards": q.cyclic(q.reached()),
        "quantifier_edges": len({e for e in edges if e[2] == "quantifier"}),
    }


def main():
    # Expansions can explode. Better this program ends than another one.
    resource.setrlimit(resource.RLIMIT_AS, (900 << 20, resource.RLIM_INFINITY))
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("mode", choices=["classify", "try"])
    a.add_argument("files", nargs="+")
    a.add_argument("--limit", type=int, default=20)
    o = a.parse_args()
    for path in o.files:
        text = open(path).read()
        q, head = Query(text), text.split("\n")[:2]
        row = {**shape(q, path), "phase": head[0][2:], "in_the_run": head[1][2:]}
        if o.mode == "try":
            row["variants"] = {}
            for name, s, conclusive in variants(q):
                answer, ms = ask(s, o.limit)
                row["variants"][name] = [answer, ms, answer in conclusive]
        print(json.dumps(row), flush=True)


if __name__ == "__main__":
    main()
