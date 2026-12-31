#!/usr/bin/env python3
"""Models of a chosen size for benchmarks: gen.py FAMILY SIZE [> model.pudding].

Everything is a function of the family and the size; nothing is random.
`gen.py --list` lists the families. run.py runs them.
"""

import sys

FAMILIES = {}


def family(name):
    def add(f):
        FAMILIES[name] = f
        return f

    return add


# ---- Independent entities ----


def entity(i, seals=True, frames=True, name="", extra=""):
    e = f"E{name}{i}"
    out = f"entity {e}:\n    attribute ~p(self) := opaque \"P\"\n"
    out += f"    ensures ~s := !self.~p() if (first or new(self))\n    requires ~g := !self.~p()\n"
    if seals:
        out += "    closes action *\n"
    out += "    action m():\n"
    if frames:
        out += "        changes only self.~p()\n"
    return out + f"        ensures !self.~p()\n{extra}"


@family("independent")
def independent(n):
    """Sealed inventories and frames: the generator of pudding-stress."""
    return "".join(entity(i) for i in range(n))


@family("independent-unsealed")
def unsealed(n):
    return "".join(entity(i, seals=False) for i in range(n))


@family("independent-unframed")
def unframed(n):
    return "".join(entity(i, frames=False) for i in range(n))


@family("independent-open")
def opened(n):
    """Neither, so the only proof would need what is not there: every goal fails."""
    return "".join(entity(i, seals=False, frames=False) for i in range(n))


@family("independent-inventory")
def inventory(n):
    """Closed by an inventory of changes in place of a seal on the methods."""
    out = ""
    for i in range(n):
        inv = f"    closed * changes E{i}.~p():\n        E{i}.m changes E{i}.~p()\n    action m():\n"
        out += entity(i, seals=False).replace("    action m():\n", inv)
    return out


def halves(n, call):
    """Two groups of entities; in each, everyone calls the first. One call may join them."""
    out = ""
    for side in "AB":
        for i in range(n // 2):
            out += entity(i, name=side)
            if i:
                out += f"    action use(x: E{side}0):\n        changes nothing\n        invokes x.look()\n"
            else:
                out += "    action look():\n        changes nothing\n"
    if call:
        out += "    action over(x: EA0):\n        changes nothing\n        invokes x.look()\n"
    return out


@family("halves-apart")
def apart(n):
    return halves(n, False)


@family("halves-joined")
def joined(n):
    return halves(n, True)


@family("hub")
def hub(n):
    """Every entity calls one that all share, whose state its own goal reads."""
    out = (
        "entity Hub:\n    attribute ~down(self) := opaque \"Down\"\n    closes action *\n"
        "    action stop():\n        changes only self.~down()\n        ensures self.~down()\n"
        "    action ping():\n        rejects if self.~down()\n        changes nothing\n"
    )
    for i in range(n):
        out += entity(i, extra=f"    action go(h: Hub):\n        rejects if h.~down()\n        changes nothing\n        invokes h.ping()\n")
    return out


@family("fixed-plus-unrelated")
def unrelated(n):
    """The owner's question: a model of 12 declarations with n unrelated entities beside it."""
    return orders(1) + "".join(entity(i, name="X") for i in range(n))


@family("goals")
def goals(n):
    """n goals about n attributes of one entity, each kept by a method of its own."""
    out = "entity E:\n    closes action *\n"
    for i in range(n):
        out += (
            f"    attribute ~p{i}(self) := opaque \"P\"\n    ensures ~s{i} := !self.~p{i}() if (first or new(self))\n"
            f"    requires ~g{i} := !self.~p{i}()\n"
            f"    action m{i}():\n        changes only self.~p{i}()\n        ensures !self.~p{i}()\n"
        )
    return out


# ---- Required calls ----


def calls(n, below, contracts):
    """Methods of one entity; `below(i)` are the methods that m{i} has to invoke."""
    out = "entity A:\n    closes action *\n"
    if contracts:
        out += "    attribute ~bad(self) := opaque \"Bad\"\n"
        out += "    ensures ~start := !self.~bad() if (first or new(self))\n    requires ~good := !self.~bad()\n"
    for i in range(n):
        out += f"    action m{i}():\n"
        lines = [f"invokes self.m{j}()" for j in below(i)]
        if contracts:
            lines = ["changes only self.~bad()"] + lines + ["ensures !self.~bad()"]
        elif not lines:
            lines = ["changes nothing"]
        out += "".join(f"        {line}\n" for line in lines)
    return out


@family("chain")
def chain(n):
    return calls(n, lambda i: [i - 1] if i else [], False)


@family("chain-contracts")
def chain_contracts(n):
    return calls(n, lambda i: [i - 1] if i else [], True)


@family("tree")
def tree(n):
    """A binary heap: m0 is the root."""
    return calls(n, lambda i: [j for j in (2 * i + 1, 2 * i + 2) if j < n], False)


@family("diamonds")
def diamonds(n):
    """Every third method calls two that both call the next: 2^(n/3) paths."""

    def below(i):
        if i == 0:
            return []
        return [i - 1, i - 2] if i % 3 == 0 else [i - i % 3]

    return calls(n, below, False)


# ---- Relations, policies, types, states ----


@family("relations")
def relations(n):
    """n binary relations over two types, and a goal about pairs for each."""
    out = "entity B:\n    pass\nentity A:\n    closes action *\n"
    for i in range(n):
        out += (
            f"    attribute ~r{i}(self, b: B) := opaque \"R\"\n    attribute ~q{i}(self, b: B) := opaque \"Q\"\n"
            f"    ensures ~s{i} := (for all B(b): !self.~r{i}(b)) if (first or new(self))\n"
            f"    ensures ~n{i} := for all B(b): !self.~r{i}(b) if new(b)\n"
            f"    requires ~g{i} := for all B(b): self.~q{i}(b) if self.~r{i}(b)\n"
            f"    action link{i}(b: B):\n        changes only self.~r{i}(b), self.~q{i}(b)\n"
            f"        ensures self.~r{i}(b) and self.~q{i}(b)\n"
        )
    return out


@family("permissions")
def permissions(n):
    """n private actions, each open to one role, a blocked role, and a guarded model around them."""
    out = "".join(f"entity Role{i}:\n    closes action *\n    action act(v: Vault.Store):\n        changes only v.~open{i}()\n        invokes v.touch{i}()\n" for i in range(n))
    out += "guarded model Vault:\n"
    out += "".join(f"    permits Role{i} invokes self\n" for i in range(n))
    out += "    entity Store:\n        closes action *\n"
    for i in range(n):
        out += (
            f"        attribute ~open{i}(self) := opaque \"Open\"\n"
            f"        ensures ~shut{i} := !self.~open{i}() if (first or new(self))\n"
            f"        requires ~safe{i} := !self.~open{i}()\n"
            f"        blocks Role{(i + 1) % n if n > 1 else 1} invokes self.touch{i}\n" * (n > 1)
            + f"        permits Role{i} invokes self.touch{i}\n        private action touch{i}():\n"
            f"            changes only self.~open{i}()\n            ensures !self.~open{i}()\n"
        )
    return out


@family("inheritance")
def inheritance(n):
    """One abstract entity with a goal, and n implementations."""
    out = (
        "abstract entity Base:\n    abstract attribute ~bad(self)\n    requires ~good := !self.~bad()\n"
        "    abstract action run():\n        requires !self.~bad()\ncloses entity *(Base)\n"
    )
    for i in range(n):
        out += (
            f"entity D{i}(Base):\n    attribute ~bad(self) := opaque \"Bad\"\n"
            f"    ensures ~s := !self.~bad() if (first or new(self))\n    closes action *\n"
            f"    override action run():\n        changes only self.~bad()\n        ensures !self.~bad()\n"
        )
    return out


@family("machine")
def machine(n):
    """One entity that passes through n states in order; each implies the ones before."""
    out = "entity M:\n    closes action *\n"
    out += "".join(f"    attribute ~q{i}(self) := opaque \"Q\"\n" for i in range(n))
    everything = " and ".join(f"!self.~q{i}()" for i in range(n))
    out += f"    ensures ~start := ({everything}) if (first or new(self))\n"
    for i in range(n):
        if i:
            out += f"    requires ~after{i} := self.~q{i - 1}() if self.~q{i}()\n"
        guard = f"        rejects if !self.~q{i - 1}()\n" if i else ""
        out += f"    action to{i}():\n{guard}        changes only self.~q{i}()\n        ensures self.~q{i}()\n"
    return out


# ---- Architectures ----


def offers(kind, rows):
    """Private actions of `kind`, one for each change that somebody else may ask for, who may ask, and the
    inventories of these changes. A row is (action, parameter, place, value, caller)."""
    out = ""
    for name, _, _, _, caller in rows:
        out += f"    permits {caller} invokes self.{name}\n"
    places = {}
    for name, param, place, _, _ in rows:
        places.setdefault(place.replace(f"({param.split(':')[0]})", "(*)") if param else place, []).append(name)
    for place, names in places.items():
        out += f"    closed * changes {kind}.{place}:\n"
        out += "".join(f"        {kind}.{x} changes {kind}.{place}\n" for x in names)
    for name, param, place, value, _ in rows:
        out += f"    private action {name}({param}):\n        changes only self.{place}\n"
        out += f"        ensures {'' if value else '!'}self.{place}\n"
    return out


@family("documents")
def documents(n):
    """A document service for many tenants: n kinds of documents with a desk for each, reviewers,
    and an audit log. A document may be based on one of the kind before."""
    out = """entity Tenant:
    attribute ~suspended(self) := opaque "Suspended by billing"
    ensures ~active := !self.~suspended() if (first or new(self))
    closes action *
    action suspend():
        changes only self.~suspended()
        ensures self.~suspended()
    action resume():
        changes only self.~suspended()
        ensures !self.~suspended()

entity User:
    attribute memberOf(self, t: Tenant) := opaque "Membership"
    attribute ~reviewer(self, t: Tenant) := opaque "Reviewer role"
    ensures ~noRole := (for all Tenant(t): !self.~reviewer(t)) if (first or new(self))
    ensures ~noRoleYet := for all Tenant(t): !self.~reviewer(t) if new(t)
    requires ~rolesInside := for all Tenant(t): self.memberOf(t) if self.~reviewer(t)
    closes action *
"""
    out += offers("User", [
        ("addRole", "t: Tenant", "~reviewer(t)", True, "Directory.grant"),
        ("dropRole", "t: Tenant", "~reviewer(t)", False, "Directory.revoke"),
    ])
    out += """
entity Directory:
    closes action *
    action grant(u: User, t: Tenant):
        rejects if !u.memberOf(t) or t.~suspended()
        changes only u.~reviewer(t)
        ensures u.~reviewer(t)
        invokes u.addRole(t)
    action revoke(u: User, t: Tenant):
        changes only u.~reviewer(t)
        ensures !u.~reviewer(t)
        invokes u.dropRole(t)

entity Audit:
    attribute ~logged(self, u: User) := opaque "Entry"
    closes action *
    action note(u: User):
        changes only self.~logged(u)
        ensures self.~logged(u)
"""
    for i in range(n):
        base = f"    attribute basedOn(self, d: Doc{i - 1}) := opaque \"Template\"\n" if i else ""
        base += f"    ensures ~older := for all Doc{i - 1}(d): !self.basedOn(d) if (new(d) and !new(self))\n" if i else ""
        base += f"    requires ~sound := for all Doc{i - 1}(d): d.~Approved() if (self.basedOn(d) and self.~published())\n" if i else ""
        guard = f"        rejects if for some Doc{i - 1}(x): d.basedOn(x) and !x.~Approved()\n" if i else ""
        # A tenant that arrives late may count as the home of an old document. One kind in four
        # overlooks that.
        home = "" if i % 4 == 3 else "    ensures ~settled := for all Tenant(t): !self.home(t) if (new(t) and !new(self))\n"
        out += f"""
entity Doc{i}:
    attribute home(self, t: Tenant) := opaque "Tenant of the document"
    attribute ~submitted(self) := opaque "Submitted for review"
    attribute ~approvedBy(self, u: User) := opaque "Approval"
    attribute ~published(self) := opaque "Visible to readers"
    state ~Approved(self) where for some User(u): self.~approvedBy(u):
        pass
    ensures ~blank := (!self.~submitted() and !self.~published()) if (first or new(self))
    ensures ~unread := (for all User(u): !self.~approvedBy(u)) if (first or new(self))
    ensures ~noVotes := for all User(u): !self.~approvedBy(u) if new(u)
{home}{base}    requires ~reviewed := self.~Approved() if self.~published()
    requires ~inOrder := self.~submitted() if self.~Approved()
    requires ~insiders := for all User(u): for all Tenant(t): u.memberOf(t) if (self.~approvedBy(u) and self.home(t))
    closes action *
"""
        out += offers(f"Doc{i}", [
            ("setSubmitted", "", "~submitted()", True, f"Desk{i}.submit"),
            ("approve", "u: User", "~approvedBy(u)", True, f"Desk{i}.approve"),
            ("show", "", "~published()", True, f"Desk{i}.publish"),
            ("hide", "", "~published()", False, f"Desk{i}.withdraw"),
        ])
        out += f"""
entity Desk{i}:
    closes action *
    action submit(d: Doc{i}):
        changes only d.~submitted()
        invokes d.setSubmitted()
        ensures d.~submitted()
    action approve(d: Doc{i}, u: User, log: Audit):
        rejects if !d.~submitted()
        rejects if for some Tenant(t): d.home(t) and !u.~reviewer(t)
        changes only d.~approvedBy(u), log.~logged(u)
        invokes d.approve(u)
        ensures d.~approvedBy(u)
        invokes log.note(u)
    action publish(d: Doc{i}):
        rejects if !d.~Approved()
{guard}        changes only d.~published()
        invokes d.show()
        ensures d.~published()
    action withdraw(d: Doc{i}):
        changes only d.~published()
        ensures !d.~published()
        invokes d.hide()
"""
    return out


@family("orders")
def orders(n):
    """Orders, payment and stock, for n lines of business, with effects. An order may replace one of
    the line before."""
    out = """entity Customer:
    attribute ~blocked(self) := opaque "Fraud hold"
    closes action *
    action hold():
        changes only self.~blocked()
        ensures self.~blocked()
    action clear():
        changes only self.~blocked()
        ensures !self.~blocked()

entity Payments:
    closes action *
"""
    for i in range(n):
        out += f"""    action charge{i}(o: Order{i}):
        changes nothing
        generates only Charged{i}(o)
        generates Charged{i}(o)
"""
    for i in range(n):
        old = f"    attribute replaces(self, o: Order{i - 1}) := opaque \"Exchange\"\n" if i else ""
        old += f"    ensures ~older := for all Order{i - 1}(o): !self.replaces(o) if (new(o) and !new(self))\n" if i else ""
        old += f"    requires ~exchange := for all Order{i - 1}(o): o.~cancelled() if (self.replaces(o) and self.~sent())\n" if i else ""
        guard = f"        rejects if for some Order{i - 1}(x): o.replaces(x) and !x.~cancelled()\n" if i else ""
        # One line in four forgets to look before it cancels.
        late = "" if i % 4 == 3 else "        rejects if o.~sent()\n"
        out += f"""
private effect Charged{i}(o: Order{i}):
    permits Payments.charge{i} generates self
private effect Shipped{i}(o: Order{i}):
    permits Checkout{i}.ship generates self

entity Item{i}:
    attribute ~inStock(self) := opaque "At least one unit"
    closes action *
    action take():
        rejects if !self.~inStock()
        changes only self.~inStock()
    action restock():
        changes only self.~inStock()
        ensures self.~inStock()

entity Order{i}:
    attribute buyer(self, c: Customer) := opaque "Placed by"
    attribute lists(self, i: Item{i}) := opaque "Order line"
    attribute ~reserved(self) := opaque "Goods set aside"
    attribute ~paid(self) := opaque "Payment settled"
    attribute ~sent(self) := opaque "Handed to the carrier"
    attribute ~cancelled(self) := opaque "Cancelled"
    ensures ~blank := (!self.~reserved() and !self.~paid() and !self.~sent() and !self.~cancelled()) if (first or new(self))
{old}    requires ~paidFirst := self.~paid() if self.~sent()
    requires ~reservedFirst := self.~reserved() if self.~paid()
    requires ~noLateCancel := !(self.~sent() and self.~cancelled())
    closes action *
"""
        c = f"Checkout{i}"
        out += offers(f"Order{i}", [
            (name, "", f"~{fact}()", True, f"{c}.{by}")
            for name, fact, by in [("setReserved", "reserved", "reserve"), ("setPaid", "paid", "pay"),
                                   ("setSent", "sent", "ship"), ("setCancelled", "cancelled", "cancel")]
        ])
        out += f"""
entity Checkout{i}:
    closes action *
    action reserve(o: Order{i}, i: Item{i}):
        rejects if !o.lists(i) or o.~cancelled() or !i.~inStock()
        changes only o.~reserved(), i.~inStock()
        invokes o.setReserved()
        invokes i.take()
        ensures o.~reserved()
    action pay(o: Order{i}, p: Payments):
        rejects if !o.~reserved() or o.~paid() or o.~cancelled()
        changes only o.~paid()
        invokes o.setPaid()
        generates only Charged{i}(o)
        invokes p.charge{i}(o)
        ensures o.~paid()
    action ship(o: Order{i}):
        rejects if !o.~paid() or o.~cancelled()
        rejects if for some Customer(c): o.buyer(c) and c.~blocked()
{guard}        changes only o.~sent()
        invokes o.setSent()
        generates only Shipped{i}(o)
        generates Shipped{i}(o)
        ensures o.~sent()
    action cancel(o: Order{i}):
{late}        changes only o.~cancelled()
        invokes o.setCancelled()
        ensures o.~cancelled()

requires shipsPaid{i} := for all event e of Shipped{i}(o): (o.~paid() before e)
"""
    return out


@family("rollout")
def rollout(n):
    """A deployment pipeline of n stages. A build reaches a stage only from the one before, a stage
    under quarantine takes nothing and may not call out."""
    out = """model Network:
    action send():
        changes nothing

entity Build:
    attribute ~signed(self) := opaque "Signature present"
    ensures ~unsigned := !self.~signed() if (first or new(self))
    closes action *
    action sign():
        changes only self.~signed()
        ensures self.~signed()
"""
    for i in range(n):
        before = f"b.~signed()" if i == 0 else f"(for some Stage{i - 1}(s): s.~runs(b))"
        # One stage in four can be emptied, which takes away what the next one rests on.
        empty = f"""    action drain(b: Build):
        changes only self.~runs(b)
        ensures !self.~runs(b)
""" if i % 4 == 3 else ""
        out += f"""
entity Stage{i}:
    attribute ~runs(self, b: Build) := opaque "Build installed"
    attribute ~failing(self) := opaque "Alarm"
    attribute ~frozen(self) := opaque "Change freeze"
    state ~Quarantined(self):
        blocks self invokes Network.*
    ensures ~blank := (!self.~failing() and !self.~frozen() and !self.~Quarantined()) if (first or new(self))
    ensures ~empty := (for all Build(b): !self.~runs(b)) if (first or new(self))
    ensures ~notYet := for all Build(b): !self.~runs(b) if new(b)
    requires ~comesFrom := for all Build(b): {before} if self.~runs(b)
    requires ~contained := self.~Quarantined() if self.~failing()
    requires ~stopped := self.~frozen() if self.~Quarantined()
    closes action *
    action install(b: Build):
        rejects if self.~Quarantined() or self.~frozen()
        rejects if !{before}
        changes only self.~runs(b)
        ensures self.~runs(b)
    action alarm():
        changes only self.~failing(), self.~frozen(), self.~Quarantined()
        ensures self.~failing() and self.~frozen() and self.~Quarantined()
    action repair():
        changes only self.~failing()
        ensures !self.~failing()
    action release():
        rejects if self.~failing() or !self.~Quarantined()
        changes only self.~Quarantined()
        ensures leaves(self.~Quarantined())
    action thaw():
        rejects if self.~Quarantined()
        changes only self.~frozen()
        ensures !self.~frozen()
    action report():
        rejects if self.~Quarantined()
        changes nothing
        invokes Network.send()
{empty}"""
    return out


LAYERS = 4


@family("mesh")
def mesh(n, sealed=True):
    """n services in columns of four layers, where nobody may enter the first. A service takes requests
    only from the layer above, checks the caller's grant and calls the layer below. As nobody outside
    is let in, no history has any request: what is proved of `served` is never put to use."""
    out = """entity Caller:
    attribute ~trusted(self) := opaque "Certificate is valid"
    ensures ~unknown := !self.~trusted() if (first or new(self))
    closes action *
    action enroll():
        changes only self.~trusted()
        ensures self.~trusted()
"""
    for i in range(n):
        layer = i % LAYERS
        if sealed:
            gate = f"    permits Zone{i - 1} invokes self\n" if layer else ""
        else:
            gate = f"    permits Zone{i - 1} invokes self.Service.handle\n" if layer else ""
        # The services that serve this one, the nearest first.
        rest = [j for j in range(i + 1, min(n, i + LAYERS - layer))]
        below = "".join(f"            rejects if !s{j}.~granted(c)\n" for j in rest)
        if rest:
            below += f"            invokes s{rest[0]}.handle({', '.join(['c'] + [f's{j}' for j in rest[1:]])})\n"
        param = "".join(f", s{j}: Zone{j}.Service" for j in rest)
        # The second layer answers whoever asks.
        check = "            rejects if !self.~granted(c)\n" if layer != 1 else ""
        out += f"""
{"guarded " if sealed else ""}model Zone{i}:
{gate}    entity Service:
        attribute ~granted(self, c: Caller) := opaque "Access policy"
        attribute ~served(self, c: Caller) := opaque "A request went through"
        ensures ~shut := (for all Caller(c): !self.~granted(c) and !self.~served(c)) if (first or new(self))
        ensures ~stranger := for all Caller(c): (!self.~granted(c) and !self.~served(c)) if new(c)
        requires ~onlyTrusted := for all Caller(c): c.~trusted() if self.~granted(c)
        requires ~onlyGranted := for all Caller(c): self.~granted(c) if self.~served(c)
        closes action *
        {"guarded " if layer and not sealed else ""}action handle(c: Caller{param}):
{check}{below}            changes only {", ".join(f"{who}.~served(c)" for who in ["self"] + [f"s{j}" for j in rest])}
            ensures self.~served(c)
        action grant(c: Caller):
            rejects if !c.~trusted()
            changes only self.~granted(c)
            ensures self.~granted(c)
"""
    return out


@family("mesh-open")
def mesh_open(n):
    """The same with a first layer that anyone may enter, and grants that anyone may ask for."""
    return mesh(n, sealed=False)


def main():
    if sys.argv[1:] == ["--list"]:
        for name, f in FAMILIES.items():
            print(f"{name:24} {(f.__doc__ or '').split(chr(10))[0]}")
        return
    sys.stdout.write(FAMILIES[sys.argv[1]](int(sys.argv[2])))


if __name__ == "__main__":
    main()
