#!/usr/bin/env python3
"""An independent reading of the rules for who may invoke and create what.

    python3 tools/admission_check.py --pd target/release/pudding FILE_OR_DIR ...
    python3 tools/admission_check.py --pd target/release/pudding --generate 400 --seed 1

It is written from the decisions (D41, D43, D46, D50, D76, D79, D80, D95, D97, D98) and not from the
implementation, and shares nothing with it. It reads a small part of the language: models, entities with
parents, actions, entity-wide and file-wide `permits` and `blocks` for `invokes` and `creates`, and
`uses X as Y` at file level. A file with anything else that bears on admission is skipped, and counted.

For each listed or unlisted actor and each target it computes `always`, `never` or `depends`, the last when
the receiver of an unlisted action decides, and compares this with `pudding scope --json`. A source that a
rule makes invalid has to be refused with the code of that rule. Undeclared heirs (`<heir of X>`) are not
compared: they are a device of the implementation.
"""

import argparse
import collections
import json
import pathlib
import random
import re
import subprocess
import sys
import tempfile


class Skip(Exception):
    pass


class Invalid(Exception):
    def __init__(self, code, why):
        super().__init__(f"{code}: {why}")
        self.code = code


class Decl:
    def __init__(self, kind, name, up, access="open", **more):
        self.kind, self.name, self.up, self.access = kind, name, up, access
        self.base = more.get("base")
        self.abstract, self.static = more.get("abstract", False), more.get("static", False)
        self.override, self.closed = more.get("override", False), False
        self.final = more.get("final", False)
        self.kids = []
        if up:
            up.kids.append(self)

    @property
    def path(self):
        parts, at = [], self
        while at and at.kind != "file":
            parts.append(at.name)
            at = at.up
        return ".".join(reversed(parts))

    def around(self):
        """Itself and what encloses it, without the file."""
        out, at = [], self
        while at and at.kind != "file":
            out.append(at)
            at = at.up
        return out

    def ancestors(self):
        """Itself and what it extends."""
        out, at = [], self
        while at:
            out.append(at)
            at = at.base
        return out


Rule = collections.namedtuple("Rule", "issuer kind subject subject_not verb target target_not at text")
# One direct act has a definite actor and a definite target. `body` is the listed action or None for an
# unlisted one, `scope` is what declares it, `on` is the type of the receiver or None.
Act = collections.namedtuple("Act", "body scope on")
OUTSIDE = Act(None, None, None)
New = collections.namedtuple("New", "type")


# ---- Reading a source ----

HEAD = re.compile(
    r"(?P<access>private |guarded )?(?P<mod>(?:final |abstract |finite |override |static )*)"
    r"(?P<kind>model|entity|action) (?P<name>\w+)(?:\((?P<args>.*)\))?(?: returns .*)?:$"
)
RULE = re.compile(r"(permits|blocks) (.+?) (invokes|creates) (.+?)(?: at (\S+))?$")
IRRELEVANT = re.compile(
    r"(pass|attribute|abstract attribute|private attribute|closed|changes|ensures|requires|invokes|never|rejects|accepts|"
    r"abstract action|generates|creates|\w[\w.]* (changes|invokes|creates) )"
)


def names(text):
    """`X`, or `(X except Y, Z)`."""
    text = text.strip()
    if text.startswith("(") and text.endswith(")"):
        first, _, rest = text[1:-1].partition(" except ")
        return first.strip(), [x.strip() for x in rest.split(",") if x.strip()]
    first, _, rest = text.partition(" except ")
    return first.strip(), [x.strip() for x in rest.split(",") if x.strip()]


class Design:
    def __init__(self, text):
        self.file = Decl("file", "", None)
        self.rules, self.binding, self.sealed = [], {}, []
        bases, stack = [], [(-1, self.file)]
        for raw in text.splitlines():
            line = raw.split("#")[0].rstrip() if '"' not in raw else raw.rstrip()
            if not line.strip():
                continue
            depth, line = len(line) - len(line.lstrip()), line.strip()
            while stack[-1][0] >= depth:
                stack.pop()
            up = stack[-1][1]
            m = HEAD.match(line)
            if m and m["kind"]:
                mod = m["mod"].split()
                if "finite" in mod or "final" in mod and (m["kind"] != "entity" or "abstract" in mod):
                    raise Skip("finite, or final where it is no word")
                d = Decl(m["kind"], m["name"], up, (m["access"] or "open").strip(),
                         final="final" in mod, abstract="abstract" in mod, static="static" in mod, override="override" in mod)
                if d.kind == "entity" and m["args"]:
                    bases.append((d, m["args"].strip()))
                if d.kind == "model" and d.abstract:
                    raise Skip("abstract model")
                stack.append((depth, d))
                continue
            m = RULE.match(line)
            if m:
                if up.kind == "action" or " if " in line or " tree " in line or "(" in re.sub(r"\([^()]* except [^()]*\)", "", line):
                    raise Skip("a rule with a condition or of an action")
                (s, sx), (t, tx) = names(m[2]), names(m[4])
                self.rules.append(Rule(up, m[1], s, sx, m[3], t, tx, m[5], line))
                continue
            m = re.match(r"closes entity \*(?:\((\S+)\))?$", line)
            if m:
                self.sealed.append((up, m[1]))
                continue
            if line == "closes action *":
                up.closed = True
                continue
            m = re.match(r"uses (\S+) as (\S+)$", line)
            if m and up is self.file:
                self.binding[m[2]] = m[1]
                continue
            if up.kind == "action" and not re.match(r"(permits|blocks)", line) or IRRELEVANT.match(line):
                stack.append((depth, up))
                continue
            raise Skip(line.split()[0])
        self.all = []

        def walk(d):
            for k in d.kids:
                self.all.append(k)
                walk(k)

        walk(self.file)
        for d, base in bases:
            d.base = self.find(base, d.up)
            if d.base.final:
                raise Skip("a child of a final entity")
        self.entities = [d for d in self.all if d.kind == "entity"]
        self.binding = {self.find(r, self.file): self.find(i, self.file) for r, i in self.binding.items()}
        self.settle()
        self.imagine()

    def find(self, name, frm):
        """Ordinary lookup, inside out. An entity also has the actions that it inherits."""
        first, *rest = name.split(".")
        at = frm
        while at:
            hit = next((k for k in at.kids if k.name == first), None)
            if hit:
                break
            at = at.up
        else:
            raise Skip(f"unknown name {name}")
        for part in rest:
            owners = hit.ancestors() if hit.kind == "entity" else [hit]
            found = next((k for o in owners for k in o.kids if k.name == part), None)
            if found is None:
                raise Skip(f"unknown name {name}")
            hit = found
        return hit

    # ---- Who and what there is ----

    def family(self, e):
        return [x for x in self.entities if e in x.ancestors()]

    def settle(self):
        """A sole implementation is inferred, with the effect of an explicit binding (D79)."""
        for e in self.entities:
            implementations = [k for k in self.entities if not k.abstract and k.base is e]
            if e.abstract and e not in self.binding and len(implementations) == 1:
                self.binding[e] = implementations[0]

    def imagine(self):
        """Descendants that nobody declared, at each place that a declared one could have (D94)."""
        self.heirs = []
        sealed = [self.find(name, up) if name else up for up, name in self.sealed]
        for e in self.entities:
            if any(x.kind != "entity" for x in sealed):
                raise Skip("a model that closes its entities")
            if any(x in sealed for x in e.ancestors()):
                continue
            if not e.final and e not in self.binding and not any(b in e.ancestors() for b in self.binding):
                for place in [self.file] + [d for d in self.all if d.kind != "action"]:
                    h = Decl("entity", "?", None, base=e)
                    h.up = place
                    self.heirs.append(h)

    def listed(self, e):
        """The body that runs for each action name on a receiver of exactly this type."""
        out = {}
        for o in reversed(e.ancestors()):
            for k in o.kids:
                if k.kind == "action":
                    out[k.name] = k
        return out

    def actors(self):
        """Path to the direct acts it may stand for."""
        out = {"external actors": [OUTSIDE]}
        for e in self.entities:
            if not e.abstract:
                for name, body in self.listed(e).items():
                    if not body.abstract:
                        out[f"{e.path}.{name}"] = [Act(body, body.up, None if body.static else e)]
        for d in self.all:
            if d.kind == "model":
                for k in d.kids:
                    if k.kind == "action":
                        out[k.path] = [Act(k, d, None)]
            if d.kind in ("model", "entity") and not d.closed:
                on = [Act(None, d, k) for k in self.family(d) if not k.abstract] if d.kind == "entity" else []
                on += [Act(None, d, h) for h in self.heirs if d in h.ancestors()]
                out[f"unknown actions of {d.path}"] = on + [Act(None, d, None)]
        return out

    def targets(self):
        out = {("invokes", p): a for p, a in self.actors().items() if a != [OUTSIDE]}
        out.update({("creates", e.path): [New(e)] for e in self.entities if not e.abstract})
        return out

    # ---- Selection (D50, D76, D95, D98) ----

    def selects(self, name, rule, act):
        if name == "*":
            return True
        if name == "environment":
            return act is OUTSIDE
        if act is OUTSIDE:
            return False
        bare = name[:-2] if name.endswith(".*") else name
        if bare == "self":
            d = rule.issuer
            if d.kind == "file":
                raise Skip("self of a file")
        elif bare.startswith("self."):
            d = self.member(rule.issuer, bare[5:])
        else:
            d = self.find(bare, rule.issuer)
        written_self = bare == "self" or bare.startswith("self.")
        return self.covers(d, self.group(bare, rule), act, (lambda e: e) if written_self else self.role_in(rule.issuer))

    def member(self, owner, name):
        owners = owner.ancestors() if owner.kind == "entity" else [owner]
        for o in owners:
            for k in o.kids:
                if k.name == name:
                    return k
        raise Skip(f"unknown member {name}")

    def group(self, bare, rule):
        """The entity or model that qualifies an action name, for `Safe.open` with `open` of Box."""
        if "." not in bare:
            return None
        head = bare.rsplit(".", 1)[0]
        return rule.issuer if head == "self" else self.find(head, rule.issuer)

    def covers(self, d, group, act, role):
        """`role` resolves a named role for the selection (D98). `self` is no role: what an entity says about
        itself is about its whole family."""
        if isinstance(act, New):
            if d.kind == "entity":
                return role(d) in act.type.ancestors()
            return d.kind == "model" and d in act.type.around()
        if d.kind == "action":
            if act.body is None:
                return False
            if d.static or act.body.static:
                return d is act.body
            if act.on is None:
                return d is act.body
            of = role(group) if group and group.kind == "entity" else d.up
            return of in act.on.ancestors() and act.body.name == d.name and d.up in act.on.ancestors()
        if d.kind == "entity":
            # What its objects can do, and the statics that it has, inherited ones too.
            d = role(d)
            if act.on is not None:
                return d in act.on.ancestors()
            if act.scope.kind != "entity":
                return False
            return d in act.scope.ancestors() or act.scope in d.ancestors()
        return d in act.scope.around() or (act.on is not None and d in act.on.around())

    def role_in(self, scope):
        """Within an implementation that was not chosen, the role that it realizes means itself. The decisions
        leave this open for policies, and the checker follows the choice that `pudding` makes."""
        def role(d):
            by = self.binding.get(d, d)
            own = scope.kind == "entity" and d in scope.ancestors()
            return scope if own and by not in scope.ancestors() and scope not in by.ancestors() else by
        return role

    def matches(self, rule, actor, target):
        return (
            self.selects(rule.subject, rule, actor)
            and not any(self.selects(x, rule, actor) for x in rule.subject_not)
            and self.selects(rule.target, rule, target)
            and not any(self.selects(x, rule, target) for x in rule.target_not)
        )

    # ---- Gates (D43, D50, D80) ----

    def way(self, target):
        """Every declaration on the way to the target: around its declaration, and around the receiver."""
        if isinstance(target, New):
            return target.type.around()
        out = (target.body or target.scope).around()
        return out + [d for d in (target.on.around() if target.on else []) if d not in out]

    def local(self, actor, gate, target):
        if actor is OUTSIDE:
            return False
        home = actor.scope.around()
        trusted = [gate] if gate.kind != "action" else []
        if gate.up.kind != "file":
            trusted.append(gate.up)
        if any(t in home for t in trusted):
            return True
        # A descendant is an extension of what it inherits from (D80). To create is to use no member of it.
        if isinstance(target, New):
            return False
        kin = [a for h in home if h.kind == "entity" for a in h.ancestors()]
        return any(t in kin for t in trusted if t.kind == "entity")

    def speaks_for(self, issuer, gate):
        """A container controls its own gate, and an entity or model those of the actions it declares."""
        return issuer is gate or (gate.kind == "action" and gate.up is issuer)

    def named(self, rule):
        """The declaration that the target is written with, for its own gate."""
        bare = rule.target[:-2] if rule.target.endswith(".*") else rule.target
        if bare in ("*", "environment"):
            return []
        if bare == "self":
            return [rule.issuer]
        if bare.startswith("self."):
            return [self.member(rule.issuer, bare[5:]), rule.issuer]
        return [self.find(bare, rule.issuer)]

    def opens(self, rule, gate, target):
        if rule.at is not None:
            at = rule.issuer if rule.at == "self" else self.find(rule.at, rule.issuer)
            if gate is not at:
                return False
        if self.speaks_for(rule.issuer, gate):
            return True
        if gate.access == "private":
            return False
        if rule.at is not None:
            return True
        destination = target.type if isinstance(target, New) else target.body
        return gate is destination or gate in self.named(rule)

    # ---- Validity (D41, D46, D97) ----

    def controls(self, issuer, act):
        if act is OUTSIDE:
            return False
        if isinstance(act, New):
            return issuer in act.type.around() or issuer in act.type.ancestors()
        return (
            issuer in act.scope.around()
            or (act.on is not None and (issuer in act.on.around() or issuer in act.on.ancestors()))
            or (issuer.kind == "entity" and issuer in act.scope.ancestors())
        )

    def validate(self):
        """Judged on what is declared, and on unlisted actions of declared types. An unlisted static action
        and an undeclared descendant are possible only: no source is invalid because of one."""
        def real(x):
            return isinstance(x, New) or x is OUTSIDE or x.body is not None or (
                x.on not in self.heirs and not (x.on is None and x.scope.kind == "entity"))

        targets = [(verb, t) for (verb, _), ts in self.targets().items() for t in ts if real(t)]
        acts = [(a, t) for ax in self.actors().values() for a in ax if real(a) for _, t in targets]
        for r in self.rules:
            reached = [t for verb, t in targets if verb == r.verb
                       if self.selects(r.target, r, t) and not any(self.selects(x, r, t) for x in r.target_not)]
            if r.at is not None:
                # A gate is what a grant opens (D50). A block has none to name.
                if r.kind == "blocks":
                    raise Invalid("E3006", r.text)
                gate = r.issuer if r.at == "self" else self.find(r.at, r.issuer)
                if any(gate not in self.way(t) for t in reached):
                    raise Invalid("E3006", r.text)
                if not reached and not any(gate in d.around() for d in self.named(r)):
                    raise Invalid("E3006", r.text)
                if r.kind == "permits" and gate.access == "private" and not self.speaks_for(r.issuer, gate):
                    raise Invalid("E3001", r.text)
            elif r.kind == "permits":
                for g in self.named(r)[:1]:
                    if g.access == "private" and not self.speaks_for(r.issuer, g):
                        raise Invalid("E3001", r.text)
            if r.issuer.kind == "file":
                continue
            for a, t in acts:
                if (r.verb == "creates") == isinstance(t, New) and self.matches(r, a, t):
                    if not self.controls(r.issuer, a) and not self.controls(r.issuer, t):
                        raise Invalid("E3001" if r.kind == "permits" else "E3002", r.text)

    # ---- The answer ----

    def admitted(self, verb, actor, target):
        rules = [r for r in self.rules if r.verb == verb and self.matches(r, actor, target)]
        if any(r.kind == "blocks" for r in rules):
            return False
        gates = [g for g in self.way(target) if g.access != "open"]
        return all(self.local(actor, g, target) or any(self.opens(r, g, target) for r in rules) for g in gates)

    def table(self, everywhere):
        """With `everywhere`, an undeclared descendant may also lie behind a gate that has nothing to do with
        its parent, where fewer can reach it. Without, it lies beside its parent or further out."""
        self.imagine()
        if not everywhere:
            self.heirs = [h for h in self.heirs if h.up.kind == "file" or h.up in h.base.up.around()]
        out = {}
        for (verb, path), ts in self.targets().items():
            for who, ax in self.actors().items():
                found = {self.admitted(verb, a, t) for a in ax for t in ts}
                out[verb, path, who] = {(True,): "always", (False,): "never"}.get(tuple(found), "depends")
        return out


# ---- Comparison ----


def ask(pd, path):
    run = subprocess.run([pd, "scope", str(path), "--json"], capture_output=True, text=True)
    text = run.stdout + run.stderr
    if run.returncode != 0:
        return None, sorted(set(re.findall(r"\bE\d{4}\b", text))), text
    result = json.loads(run.stdout)["result"]
    table = {}
    for t in result["authority"]:
        for d in t["direct_actors"]:
            a = d["actor"]
            who = "external actors" if a == "external" else a.get("action") or f"unknown actions of {a['unknown_actions_of']}"
            said = d["authority"] if isinstance(d["authority"], str) else "depends"
            table[t["verb"], t["target"], who] = said
    return table, [], text


def compare(pd, path, text):
    """(kind, details)"""
    try:
        design = Design(text)
        try:
            design.validate()
            want, near, code = design.table(True), design.table(False), None
        except Invalid as e:
            want, near, code = None, None, e
    except Skip as e:
        return "skipped", str(e), 0, 0
    got, codes, shown = ask(pd, path)
    if got is None:
        if code and code.code in codes:
            return "refused alike", code.code, 0, 0
        if not {"E3001", "E3002", "E3006"} & set(codes):
            return "skipped", "refused for another reason", 0, 0
        return "differs", f"refused with {codes}, expected {code or 'a valid source'}", 0, 0
    if code:
        return "differs", f"accepted, expected {code}", 0, 0
    known = {(v, t) for v, t, _ in got}
    off, n, elsewhere = [], 0, 0
    for (verb, target, who), said in sorted(want.items()):
        # A target nobody reaches is listed without actors. One that is not listed at all is not compared.
        if (verb, target) not in known and said != "never":
            off.append(f"{verb} {target} by {who}: absent, expected {said}")
            continue
        n += 1
        have = got.get((verb, target, who), "never")
        if have == near[verb, target, who]:
            elsewhere += have != said
        elif have != said:
            off.append(f"{verb} {target} by {who}: {have}, expected {said}")
    return ("differs", "\n      ".join(off), n, elsewhere) if off else ("agrees", "", n, elsewhere)


# ---- Small designs ----


def generate(rng):
    """A design, valid by this reading in most cases. Random rules mostly break the test for issuers."""
    text = propose(rng)
    for _ in range(0 if rng.random() < 0.2 else 40):
        try:
            Design(text).validate()
            break
        except Invalid:
            text = propose(rng)
    return text


def propose(rng):
    out, types, acts = [], [], []
    access = lambda: rng.choice(["", "", "private ", "guarded "])
    role = rng.random() < 0.25
    spots = [("", "")]
    if rng.random() < 0.7:
        spots.append(("V", access()))
    if len(spots) > 1 and rng.random() < 0.3:
        spots.append(("W", access()))
    blocks = {name: [] for name, _ in spots}
    info = {}
    for i in range(rng.randint(2, 4)):
        spot = rng.choice(spots)[0]
        name = f"E{i}"
        path = f"{spot}.{name}" if spot else name
        base = rng.choice(types) if types and rng.random() < 0.6 else None
        if role and i == 0:
            spot, path, base = "", name, None
        if role and i == 1:
            base = "E0"
        kind = "abstract " if role and i == 0 else "final " if rng.random() < 0.15 else ""
        if base and info[base]["final"]:
            base = None
        body, inherited = [], dict(info[base]["acts"]) if base else {}
        own = {}
        for j in range(rng.randint(1, 2)):
            a, static = f"a{i}{j}", rng.random() < 0.2
            how = access()
            body.append(f"{how}{'static ' if static else ''}action {a}():\n    pass")
            own[a] = (how, static)
        for a, (how, static) in inherited.items():
            if not static and rng.random() < 0.3:
                body.append(f"{how}override action {a}():\n    pass")
        inherited.update(own)
        info[path] = {"final": kind == "final ", "acts": inherited, "body": body, "spot": spot,
                      "head": f"{'' if kind == 'abstract ' else access()}{kind}entity {name}{f'({base})' if base else ''}:"}
        types.append(path)
        acts += [f"{path}.{a}" for a in inherited]
    for t in types:
        if not any(f"({t})" in x["head"] for x in info.values()) and rng.random() < 0.25:
            info[t]["body"].append("closes action *")
    models = [m for m, _ in spots if m]

    def rule(issuer):
        verb = rng.choice(["invokes"] * 4 + ["creates"])
        kind = rng.choice(["permits", "permits", "blocks"])
        who = rng.choice(types + acts + models + ["*", "environment"] + [f"{t}.*" for t in types + models])
        if issuer and rng.random() < 0.2:
            who = rng.choice(["self", "self.*"])
        own = ["self", "self.*"] if issuer and not who.startswith("self") else []
        if verb == "creates":
            what = rng.choice(types)
        else:
            what = rng.choice(own * 4 + types + acts + models + [f"{t}.*" for t in types + models])
        if who == "*" and rng.random() < 0.5:
            who = f"(* except {rng.choice(types + acts)})"
        if verb == "invokes" and rng.random() < 0.12:
            what += f" at {issuer or rng.choice(types + models)}"
        return f"{kind} {who} {verb} {what}"

    for t in types:
        for _ in range(rng.choice([0, 1, 1])):
            info[t]["body"].insert(0, rule(t))
    top = [rule("") for _ in range(rng.choice([0, 0, 1]))]
    if role:
        top.append(f"uses {types[1]} as E0")
    put = lambda lines, n: "\n".join("    " * n + x for line in lines for x in line.split("\n"))
    for spot, how in spots:
        n = 1 if spot else 0
        inner = [put([info[t]["head"]], n) + "\n" + put(info[t]["body"], n + 1) for t in types if info[t]["spot"] == spot]
        if spot:
            head = [f"    {rule(spot)}"] if rng.random() < 0.5 else []
            out.append(f"{how}model {spot}:\n" + "\n".join((head + inner) or ["    pass"]))
        else:
            out += inner
    return "\n\n".join(out + top) + "\n"


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--pd", required=True)
    ap.add_argument("--generate", type=int, default=0)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--show", type=int, default=10, help="how many differences to print")
    ap.add_argument("paths", nargs="*")
    args = ap.parse_args()
    seen, pairs, far, shown, why = collections.Counter(), 0, 0, 0, collections.Counter()
    work = []
    for p in map(pathlib.Path, args.paths):
        work += [(f, f.read_text()) for f in (sorted(p.rglob("*.pudding")) if p.is_dir() else [p])]
    with tempfile.TemporaryDirectory() as tmp:
        for i in range(args.generate):
            f = pathlib.Path(tmp) / f"g{args.seed + i}.pudding"
            f.write_text(generate(random.Random(args.seed + i)))
            work.append((f, f.read_text()))
        for f, text in work:
            kind, details, n, elsewhere = compare(args.pd, f, text)
            seen[kind] += 1
            pairs += n
            far += elsewhere
            if kind in ("skipped", "refused alike"):
                why[f"{kind}: {details}"] += 1
            if kind == "differs" and shown < args.show:
                shown += 1
                print(f"{f}\n      {details}")
    print(dict(seen), f"{pairs} pairs compared")
    print(f"  {far} pairs agree only if no undeclared descendant lies behind an unrelated gate")
    for k, n in why.most_common(12):
        print(f"  {n} {k}")
    sys.exit(1 if seen["differs"] else 0)


if __name__ == "__main__":
    main()
