# One-clause mutations of the examples

Written by `pudding-stress mutate` with `pd` and `pudding-ref` of commit `9e9f68a`, on 2026-12-29. Each row changes one clause of one file. "Nothing changed" is not a defect by itself: many clauses do not bear on a goal of their example. The last column of the example tables compares `pd` on the mutant with the interpreter.

| Mutation | Mutants | Rejected as invalid | Some verdict changed | Nothing changed | Critical or high disagreement |
| --- | ---: | ---: | ---: | ---: | ---: |
| drop block | 3 | 0 | 2 | 1 | 0 |
| drop bound | 6 | 1 | 0 | 5 | 0 |
| drop call | 6 | 3 | 1 | 2 | 0 |
| drop delivery | 2 | 0 | 0 | 2 | 0 |
| drop fallible | 1 | 0 | 1 | 0 | 0 |
| drop frame | 30 | 0 | 8 | 22 | 0 |
| drop frame entry | 20 | 0 | 17 | 3 | 0 |
| drop goal | 25 | 1 | 24 | 0 | 0 |
| drop grant | 18 | 0 | 5 | 13 | 0 |
| drop guarantee | 36 | 1 | 17 | 18 | 0 |
| drop guard | 10 | 0 | 4 | 6 | 0 |
| drop inventory | 9 | 0 | 7 | 2 | 0 |
| drop inventory row | 15 | 0 | 9 | 6 | 0 |
| drop result clause | 3 | 0 | 3 | 0 | 0 |
| drop seal | 3 | 0 | 0 | 3 | 0 |
| drop unique | 5 | 1 | 0 | 4 | 0 |
| flip guard | 10 | 0 | 6 | 4 | 0 |
| flip polarity | 49 | 0 | 32 | 17 | 0 |
| open gate | 12 | 0 | 0 | 12 | 0 |
| swap arguments | 4 | 4 | 0 | 0 | 0 |
| swap connective | 20 | 0 | 11 | 9 | 0 |
| widen frame | 12 | 0 | 8 | 4 | 0 |

## examples/expect/audit

| Mutation | Clause | Effect on verdicts | Oracle |
| --- | --- | --- | --- |
| drop goal | `requires ~covered := for all OldUse(x):` | Audit.covered: Violated → absent | no disagreement (incomplete) |
| swap arguments | `for some unique NewUse(y): matches(x, y) => for some unique NewUse(y): matches(y, x)` | invalid source |  |
| drop unique | `for some unique NewUse(y): matches(x, y) => for some NewUse(y): matches(x, y)` | none | no disagreement (incomplete) |
| drop goal | `requires ~accounted := for all NewUse(y):` | Audit.accounted: Violated → absent | no disagreement (incomplete) |
| swap arguments | `for some unique OldUse(x): matches(x, y) => for some unique OldUse(x): matches(y, x)` | invalid source |  |
| drop unique | `for some unique OldUse(x): matches(x, y) => for some OldUse(x): matches(x, y)` | none | no disagreement (incomplete) |
| drop goal | `requires ~preserved := for all OldUse(x):` | Audit.preserved: Violated → absent | no disagreement (incomplete) |
| swap arguments | `(y.approved() and (for all Purpose(p): x.usedFor(p) = y.usedFor(p))) if matches(x, y) => (y.approved() and (for all Purpose(p): x.usedFor(p) = y.usedFor(p))) if matches(y, x)` | invalid source |  |
| swap connective | `(y.approved() and (for all Purpose(p): x.usedFor(p) = y.usedFor(p))) if matches(x, y) => (y.approved() or (for all Purpose(p): x.usedFor(p) = y.usedFor(p))) if matches(x, y)` | none | no disagreement (incomplete) |

## examples/expect/batch

| Mutation | Clause | Effect on verdicts | Oracle |
| --- | --- | --- | --- |
| drop seal | `closed method *:` | none | agrees |
| drop frame | `changes nothing` | none | agrees |
| drop result clause | `returns all Ticket(t) where batch contains t and t.~paid()` | BoxOffice.admit#requires[1]: Satisfied → Violated | agrees |
| swap connective | `returns all Ticket(t) where batch contains t and t.~paid() => returns all Ticket(t) where batch contains t or t.~paid()` | BoxOffice.admit#requires[1]: Satisfied → Violated | agrees |
| drop goal | `requires for all Ticket(t): (result contains t) = ((batch contains t) and t.~paid())` | BoxOffice.admit#requires[1]: Satisfied → absent | agrees |
| swap connective | `(result contains t) = ((batch contains t) and t.~paid()) => (result contains t) = ((batch contains t) or t.~paid())` | BoxOffice.admit#requires[1]: Satisfied → Violated | agrees |

## examples/expect/deployment

| Mutation | Clause | Effect on verdicts | Oracle |
| --- | --- | --- | --- |
| drop seal | `closes entity *(Server)` | none | agrees |
| drop goal | `requires exposed := for some Server(s): s.publicFacing()` | exposed: Satisfied → absent | agrees |
| flip polarity | `requires exposed := for some Server(s): s.publicFacing() => requires exposed := !(for some Server(s): s.publicFacing())` | exposed: Satisfied → Violated | agrees |

## examples/expect/display

| Mutation | Clause | Effect on verdicts | Oracle |
| --- | --- | --- | --- |
| open gate | `guarded entity Authorizer: => entity Authorizer:` | none | agrees |
| drop frame | `changes nothing` | none | agrees |
| drop result clause | `returns some d: Decision where d = Decision.Allow if job.~visible()` | (feasibility): passed → failed; Authorizer.check: absent → Conflicted; Viewer.display: absent → Conflicted; Viewer.display#requires[1]: Satisfied → Unsupported | agrees |
| drop result clause | `returns some d: Decision where d = Decision.Deny if !job.~visible()` | (feasibility): passed → failed; Authorizer.check: absent → Conflicted; Viewer.display: absent → Conflicted | agrees |
| drop grant | `permits self invokes Authorizer` | (feasibility): passed → failed; Viewer.display: absent → Conflicted; Viewer.display#requires[1]: Satisfied → Unsupported | agrees |
| drop frame | `changes nothing` | none | agrees |
| drop bound | `invokes only auth.check(job)` | none | agrees |
| drop call | `binds decision: invokes auth.check(job) while job.~visible() = old(job.~visible())` | invalid source |  |
| drop guard | `rejects if decision = Decision.Deny` | Viewer.display#requires[1]: Satisfied → Violated | agrees |
| flip guard | `rejects if decision = Decision.Deny => rejects if !(decision = Decision.Deny)` | Viewer.display#requires[1]: Satisfied → Violated | agrees |
| drop guarantee | `ensures result = job` | Viewer.display#requires[1]: Satisfied → Violated | agrees |
| flip polarity | `ensures result = job => ensures !(result = job)` | (feasibility): passed → failed; Viewer.display: absent → Conflicted; Viewer.display#requires[1]: Satisfied → Violated | agrees |
| drop goal | `requires result.~visible()` | Viewer.display#requires[1]: Satisfied → absent | agrees |
| flip polarity | `requires result.~visible() => requires !(result.~visible())` | Viewer.display#requires[1]: Satisfied → Violated | agrees |

## examples/expect/evidence

| Mutation | Clause | Effect on verdicts | Oracle |
| --- | --- | --- | --- |
| open gate | `private entity Catalog(Directory): => entity Catalog(Directory):` | none | agrees |
| open gate | `guarded method lookup(j: Job) returns Job: => method lookup(j: Job) returns Job:` | none | agrees |
| drop frame | `changes nothing` | none | agrees |
| drop guarantee | `ensures result = j :: evidence shell("check-result", "Catalog.lookup")` | none | agrees |
| flip polarity | `ensures result = j => ensures !(result = j)` | (feasibility): passed → failed; Catalog.lookup: absent → Conflicted | agrees |
| drop seal | `closes method * :: evidence exhaustive shell("list-api", "Catalog")` | none | agrees |

## examples/expect/heartbeat

| Mutation | Clause | Effect on verdicts | Oracle |
| --- | --- | --- | --- |
| drop frame | `changes nothing` | none | agrees |
| drop goal | `requires ~protocol := for all Peer(b): self.sendsHeartbeat(b)` | Service.protocol: Satisfied → absent | agrees |
| flip polarity | `requires ~protocol := for all Peer(b): self.sendsHeartbeat(b) => requires ~protocol := !(for all Peer(b): self.sendsHeartbeat(b))` | Service.protocol: Satisfied → Unsupported | agrees |
| drop call | `invokes b.receive(self)` | Service.protocol: Satisfied → Violated | agrees |

## examples/expect/intent

| Mutation | Clause | Effect on verdicts | Oracle |
| --- | --- | --- | --- |
| drop goal | `requires ~oneOwner := for some unique Principal(p): self.~ownedBy(p)` | Job.oneOwner: Violated → absent | agrees |
| drop unique | `for some unique Principal(p): self.~ownedBy(p) => for some Principal(p): self.~ownedBy(p)` | none | agrees |

## examples/expect/inventory

| Mutation | Clause | Effect on verdicts | Oracle |
| --- | --- | --- | --- |
| swap connective | `attribute ~ready(self) := self.sealed() and self.~stocked() => attribute ~ready(self) := self.sealed() or self.~stocked()` | none | agrees |
| drop goal | `requires static ~coverage := (for some Warehouse(w): w.~ready()) if !Warehouse.~paused()` | Warehouse.coverage: Violated → absent | agrees |

## examples/expect/latch

| Mutation | Clause | Effect on verdicts | Oracle |
| --- | --- | --- | --- |
| drop goal | `requires self.~closedNow()` | Door.close#requires[1]: Satisfied → absent | agrees |
| flip polarity | `requires self.~closedNow() => requires !(self.~closedNow())` | Door.close#requires[1]: Satisfied → Violated | agrees |
| drop frame | `changes only self.~closedNow()` | none | agrees |
| drop frame entry | `changes only self.~closedNow() => changes nothing` | (feasibility): passed → failed; Latch.close: absent → Conflicted | agrees |
| widen frame | `changes only self.~closedNow() => changes only Latch.~closedNow()` | none | agrees |
| drop guarantee | `ensures self.~closedNow()` | Door.close#requires[1]: Satisfied → Violated | agrees |
| flip polarity | `ensures self.~closedNow() => ensures !(self.~closedNow())` | Door.close#requires[1]: Satisfied → Violated | agrees |
| swap connective | `(!self.~closedNow() before e) and (self.~closedNow() after e) => (!self.~closedNow() before e) or (self.~closedNow() after e)` | none | agrees |

## examples/expect/lookup

| Mutation | Clause | Effect on verdicts | Oracle |
| --- | --- | --- | --- |
| drop frame | `changes nothing` | none | no disagreement (incomplete) |
| drop guard | `rejects if p.~archived()` | none | no disagreement (incomplete) |
| flip guard | `rejects if p.~archived() => rejects if !(p.~archived())` | (feasibility): passed → failed; Kiosk.lookup: absent → Conflicted | no disagreement (incomplete) |
| drop guarantee | `ensures result = p` | Kiosk.lookup#requires[1]: Satisfied → Violated; Kiosk.quick#requires[1]: Satisfied → Violated | no disagreement (incomplete) |
| flip polarity | `ensures result = p => ensures !(result = p)` | (feasibility): passed → failed; Depot.inspect: absent → Conflicted; Kiosk.lookup: absent → Conflicted; Kiosk.lookup#requires[1]: Satisfied → Violated; Kiosk.quick: absent → Conflicted; Kiosk.quick#requires[1]: Satisfied → Violated | no disagreement (incomplete) |
| drop frame | `changes nothing` | none | no disagreement (incomplete) |
| drop guard | `rejects if !p.~archived()` | none | no disagreement (incomplete) |
| flip guard | `rejects if !p.~archived() => rejects if !(!p.~archived())` | (feasibility): passed → failed; Kiosk.lookup: absent → Conflicted | no disagreement (incomplete) |
| drop guarantee | `ensures result = p` | Kiosk.lookup#requires[1]: Satisfied → Violated | no disagreement (incomplete) |
| flip polarity | `ensures result = p => ensures !(result = p)` | (feasibility): passed → failed; Archive.read: absent → Conflicted; Kiosk.lookup: absent → Conflicted; Kiosk.lookup#requires[1]: Satisfied → Violated | no disagreement (incomplete) |
| drop frame | `changes nothing` | none | no disagreement (incomplete) |
| drop call | `binds item: invokes fallible d.inspect(p)` | invalid source |  |
| drop fallible | `binds item: invokes fallible d.inspect(p) => binds item: invokes d.inspect(p)` | (feasibility): passed → failed; Kiosk.quick: absent → Conflicted | no disagreement (incomplete) |
| drop guarantee | `ensures result = item` | Kiosk.quick#requires[1]: Satisfied → Violated | no disagreement (incomplete) |
| flip polarity | `ensures result = item => ensures !(result = item)` | (feasibility): passed → failed; Kiosk.quick: absent → Conflicted; Kiosk.quick#requires[1]: Satisfied → Violated | no disagreement (incomplete) |
| drop goal | `requires result = p` | Kiosk.quick#requires[1]: Satisfied → absent | no disagreement (incomplete) |
| flip polarity | `requires result = p => requires !(result = p)` | Kiosk.quick#requires[1]: Satisfied → Violated | no disagreement (incomplete) |
| drop frame | `changes nothing` | none | no disagreement (incomplete) |
| drop call | `binds item: invokes d.inspect(p) otherwise a.read(p)` | invalid source |  |
| drop guarantee | `ensures result = item` | Kiosk.lookup#requires[1]: Satisfied → Violated | no disagreement (incomplete) |
| flip polarity | `ensures result = item => ensures !(result = item)` | (feasibility): passed → failed; Kiosk.lookup: absent → Conflicted; Kiosk.lookup#requires[1]: Satisfied → Violated | no disagreement (incomplete) |
| drop goal | `requires result = p` | Kiosk.lookup#requires[1]: Satisfied → absent | no disagreement (incomplete) |
| flip polarity | `requires result = p => requires !(result = p)` | Kiosk.lookup#requires[1]: Satisfied → Violated | no disagreement (incomplete) |

## examples/expect/opening

| Mutation | Clause | Effect on verdicts | Oracle |
| --- | --- | --- | --- |
| drop frame | `changes only self.~ready()` | none | agrees |
| drop frame entry | `changes only self.~ready() => changes nothing` | (feasibility): passed → failed; Server.start: absent → Conflicted | agrees |
| widen frame | `changes only self.~ready() => changes only Server.~ready()` | none | agrees |
| drop delivery | `generates Listen(self) while self.~ready()` | none | agrees |
| drop guarantee | `ensures self.~ready()` | none | agrees |
| flip polarity | `ensures self.~ready() => ensures !(self.~ready())` | none | agrees |
| drop goal | `requires safeOpening := for all event e of Listen(s): (s.~ready() before e)` | safeOpening: Violated → absent | agrees |

## examples/expect/permissions

| Mutation | Clause | Effect on verdicts | Oracle |
| --- | --- | --- | --- |
| open gate | `private entity Key: => entity Key:` | none | no disagreement (incomplete) |
| drop grant | `permits: Vault creates self Worker invokes self.use at self` | none | agrees |
| drop grant | `Vault creates self` | none | agrees |
| drop grant | `Worker invokes self.use at self` | none | agrees |
| open gate | `private attribute holds(self, s: Secret) := opaque "Held by key" => attribute holds(self, s: Secret) := opaque "Held by key"` | none | agrees |
| drop grant | `permits Key.use reads self.holds(*)` | none | agrees |
| drop frame | `changes nothing` | none | no disagreement (incomplete) |

## examples/expect/production

| Mutation | Clause | Effect on verdicts | Oracle |
| --- | --- | --- | --- |

## examples/expect/quarantine

| Mutation | Clause | Effect on verdicts | Oracle |
| --- | --- | --- | --- |
| drop block | `blocks self invokes Network.*` | none | agrees |
| swap connective | `state ~AwaitingRelease(self) where self.~Quarantined() and !self.~flagged(): => state ~AwaitingRelease(self) where self.~Quarantined() or !self.~flagged():` | (feasibility): passed → failed; Agent.containment: Satisfied → Violated; Agent.release: absent → Conflicted | agrees |
| drop guarantee | `ensures ~cleanStart := (!self.~flagged() and !self.~Quarantined()) if (first or new(self))` | Agent.containment: Satisfied → Violated | agrees |
| swap connective | `(!self.~flagged() and !self.~Quarantined()) if (first or new(self)) => (!self.~flagged() or !self.~Quarantined()) if (first or new(self))` | Agent.containment: Satisfied → Violated | agrees |
| swap connective | `(!self.~flagged() and !self.~Quarantined()) if (first or new(self)) => (!self.~flagged() and !self.~Quarantined()) if (first and new(self))` | Agent.containment: Satisfied → Violated | agrees |
| drop goal | `requires ~containment := self.~Quarantined() if self.~flagged()` | Agent.containment: Satisfied → absent | agrees |
| flip polarity | `requires ~containment := self.~Quarantined() if self.~flagged() => requires ~containment := !(self.~Quarantined()) if self.~flagged()` | Agent.containment: Satisfied → Violated | agrees |
| drop inventory | `closed * writes Agent.~Quarantined(): Agent.flag writes Agent.~Quarantined() Agent.release writes Agent.~Quarantined()` | Agent.containment: Satisfied → Violated | agrees |
| drop inventory row | `Agent.flag writes Agent.~Quarantined()` | (feasibility): passed → failed; Agent.containment: Satisfied → Unsupported; Agent.flag: absent → Conflicted | agrees |
| drop inventory row | `Agent.release writes Agent.~Quarantined()` | (feasibility): passed → failed; Agent.release: absent → Conflicted | agrees |
| drop inventory | `closed * writes Agent.~flagged(): Agent.flag writes Agent.~flagged() Agent.clearFlag writes Agent.~flagged()` | Agent.containment: Satisfied → Violated | agrees |
| drop inventory row | `Agent.flag writes Agent.~flagged()` | (feasibility): passed → failed; Agent.containment: Satisfied → Unsupported; Agent.flag: absent → Conflicted | agrees |
| drop inventory row | `Agent.clearFlag writes Agent.~flagged()` | (feasibility): passed → failed; Agent.clearFlag: absent → Conflicted | agrees |
| drop frame | `changes only self.~flagged(), self.~Quarantined()` | Agent.containment: Satisfied → Violated | agrees |
| drop frame entry | `changes only self.~flagged(), self.~Quarantined() => changes only self.~Quarantined()` | (feasibility): passed → failed; Agent.containment: Satisfied → Unsupported; Agent.flag: absent → Conflicted | agrees |
| drop frame entry | `changes only self.~flagged(), self.~Quarantined() => changes only self.~flagged()` | (feasibility): passed → failed; Agent.containment: Satisfied → Unsupported; Agent.flag: absent → Conflicted | agrees |
| widen frame | `changes only self.~flagged(), self.~Quarantined() => changes only Agent.~flagged(), Agent.~Quarantined()` | Agent.containment: Satisfied → Violated | agrees |
| drop guarantee | `ensures self.~flagged()` | none | agrees |
| flip polarity | `ensures self.~flagged() => ensures !(self.~flagged())` | none | agrees |
| drop guarantee | `ensures self.~Quarantined()` | Agent.containment: Satisfied → Violated | agrees |
| flip polarity | `ensures self.~Quarantined() => ensures !(self.~Quarantined())` | Agent.containment: Satisfied → Violated | agrees |
| drop frame | `changes only self.~flagged()` | Agent.containment: Satisfied → Violated | agrees |
| drop frame entry | `changes only self.~flagged() => changes nothing` | (feasibility): passed → failed; Agent.clearFlag: absent → Conflicted | agrees |
| widen frame | `changes only self.~flagged() => changes only Agent.~flagged()` | Agent.containment: Satisfied → Violated | agrees |
| drop guarantee | `ensures !self.~flagged()` | Agent.containment: Satisfied → Violated | agrees |
| flip polarity | `ensures !self.~flagged() => ensures !(!self.~flagged())` | Agent.containment: Satisfied → Violated | agrees |
| drop guard | `rejects if !self.~AwaitingRelease()` | (feasibility): passed → failed; Agent.containment: Satisfied → Violated; Agent.release: absent → Conflicted | agrees |
| flip guard | `rejects if !self.~AwaitingRelease() => rejects if !(!self.~AwaitingRelease())` | (feasibility): passed → failed; Agent.containment: Satisfied → Violated; Agent.release: absent → Conflicted | agrees |
| drop frame | `changes only self.~Quarantined()` | Agent.containment: Satisfied → Violated | agrees |
| drop frame entry | `changes only self.~Quarantined() => changes nothing` | (feasibility): passed → failed; Agent.release: absent → Conflicted | agrees |
| widen frame | `changes only self.~Quarantined() => changes only Agent.~Quarantined()` | Agent.containment: Satisfied → Violated | agrees |
| drop guarantee | `ensures leaves(self.~Quarantined())` | none | agrees |
| flip polarity | `ensures leaves(self.~Quarantined()) => ensures !(leaves(self.~Quarantined()))` | none | agrees |

## examples/expect/queue-both

| Mutation | Clause | Effect on verdicts | Oracle |
| --- | --- | --- | --- |
| open gate | `private attribute ~empty(self) := opaque "No elements" => attribute ~empty(self) := opaque "No elements"` | none | agrees |
| drop grant | `permits: Queue.push writes self.~empty() Queue.pop writes self.~empty() Queue.reset writes self.~empty()` | none | agrees |
| drop grant | `Queue.push writes self.~empty()` | none | agrees |
| drop grant | `Queue.pop writes self.~empty()` | none | agrees |
| drop grant | `Queue.reset writes self.~empty()` | none | agrees |
| drop inventory | `closed * writes Queue.~empty(): Queue.push writes Queue.~empty() Queue.pop writes Queue.~empty()` | none | agrees |
| drop inventory row | `Queue.push writes Queue.~empty()` | none | agrees |
| drop inventory row | `Queue.pop writes Queue.~empty()` | none | agrees |

## examples/expect/queue-inventory

| Mutation | Clause | Effect on verdicts | Oracle |
| --- | --- | --- | --- |
| drop inventory | `closed * writes Queue.~empty(): Queue.push writes Queue.~empty() Queue.pop writes Queue.~empty() :: evidence exhaustive shell("verify-writers", "Queue", "empty")` | none | agrees |
| drop inventory row | `Queue.push writes Queue.~empty()` | none | agrees |
| drop inventory row | `Queue.pop writes Queue.~empty()` | none | agrees |

## examples/expect/queue-policy

| Mutation | Clause | Effect on verdicts | Oracle |
| --- | --- | --- | --- |
| open gate | `private attribute ~empty(self) := opaque "No elements" => attribute ~empty(self) := opaque "No elements"` | none | agrees |
| drop grant | `permits Queue.push writes self.~empty()` | none | agrees |
| drop grant | `permits Queue.pop writes self.~empty()` | none | agrees |

## examples/expect/queue

| Mutation | Clause | Effect on verdicts | Oracle |
| --- | --- | --- | --- |
| drop guarantee | `ensures ~start := (self.~empty() and !self.~full()) if first :: assumption "Every queue in the existing fleet starts empty and has positive capacity."` | Queue.consistent: Satisfied → Violated | agrees |
| flip polarity | `ensures ~start := (self.~empty() and !self.~full()) if first => ensures ~start := !((self.~empty() and !self.~full())) if first` | Queue.consistent: Satisfied → Violated | agrees |
| swap connective | `ensures ~start := (self.~empty() and !self.~full()) if first => ensures ~start := (self.~empty() or !self.~full()) if first` | Queue.consistent: Satisfied → Violated | agrees |
| swap connective | `:: assumption "Every queue in the existing fleet starts empty and has positive capacity." => :: assumption "Every queue in the existing fleet starts empty or has positive capacity."` | none | agrees |
| drop goal | `requires ~consistent := !(self.~empty() and self.~full())` | Queue.consistent: Satisfied → absent | agrees |
| flip polarity | `requires ~consistent := !(self.~empty() and self.~full()) => requires ~consistent := !(!(self.~empty() and self.~full()))` | Queue.consistent: Satisfied → Violated | agrees |
| swap connective | `requires ~consistent := !(self.~empty() and self.~full()) => requires ~consistent := !(self.~empty() or self.~full())` | Queue.consistent: Satisfied → Violated | agrees |
| drop inventory | `closed * writes Queue.~empty(): Queue.push writes Queue.~empty() Queue.pop writes Queue.~empty()` | Queue.consistent: Satisfied → Violated | agrees |
| drop inventory row | `Queue.push writes Queue.~empty()` | (feasibility): passed → failed; Queue.consistent: Satisfied → Unsupported; Queue.push: absent → Conflicted | agrees |
| drop inventory row | `Queue.pop writes Queue.~empty()` | none | agrees |
| drop inventory | `closed * writes Queue.~full(): Queue.push writes Queue.~full() Queue.pop writes Queue.~full()` | Queue.consistent: Satisfied → Violated | agrees |
| drop inventory row | `Queue.push writes Queue.~full()` | none | agrees |
| drop inventory row | `Queue.pop writes Queue.~full()` | (feasibility): passed → failed; Queue.consistent: Satisfied → Unsupported; Queue.pop: absent → Conflicted | agrees |
| drop guard | `rejects if self.~full()` | none | agrees |
| flip guard | `rejects if self.~full() => rejects if !(self.~full())` | none | agrees |
| drop frame | `changes only self.~empty(), self.~full()` | Queue.consistent: Satisfied → Violated | agrees |
| drop frame entry | `changes only self.~empty(), self.~full() => changes only self.~full()` | (feasibility): passed → failed; Queue.consistent: Satisfied → Unsupported; Queue.push: absent → Conflicted | agrees |
| drop frame entry | `changes only self.~empty(), self.~full() => changes only self.~empty()` | none | agrees |
| widen frame | `changes only self.~empty(), self.~full() => changes only Queue.~empty(), Queue.~full()` | Queue.consistent: Satisfied → Violated | agrees |
| drop guarantee | `ensures !self.~empty()` | Queue.consistent: Satisfied → Violated | agrees |
| flip polarity | `ensures !self.~empty() => ensures !(!self.~empty())` | Queue.consistent: Satisfied → Violated | agrees |
| drop guard | `rejects if self.~empty()` | none | agrees |
| flip guard | `rejects if self.~empty() => rejects if !(self.~empty())` | none | agrees |
| drop frame | `changes only self.~empty(), self.~full()` | Queue.consistent: Satisfied → Violated | agrees |
| drop frame entry | `changes only self.~empty(), self.~full() => changes only self.~full()` | none | agrees |
| drop frame entry | `changes only self.~empty(), self.~full() => changes only self.~empty()` | (feasibility): passed → failed; Queue.consistent: Satisfied → Unsupported; Queue.pop: absent → Conflicted | agrees |
| widen frame | `changes only self.~empty(), self.~full() => changes only Queue.~empty(), Queue.~full()` | Queue.consistent: Satisfied → Violated | agrees |
| drop guarantee | `ensures !self.~full()` | Queue.consistent: Satisfied → Violated | agrees |
| flip polarity | `ensures !self.~full() => ensures !(!self.~full())` | Queue.consistent: Satisfied → Violated | agrees |
| drop guarantee | `ensures ~seed := some Queue if first :: assumption "A fleet of queues already exists when observation starts."` | none | agrees |
| flip polarity | `ensures ~seed := some Queue if first => ensures ~seed := !(some Queue) if first` | none | agrees |
| drop block | `blocks * creates Queue` | Queue.consistent: Satisfied → Violated | agrees |

## examples/expect/registration

| Mutation | Clause | Effect on verdicts | Oracle |
| --- | --- | --- | --- |
| drop frame | `changes only new(result)` | none | agrees |
| drop frame entry | `changes only new(result) => changes nothing` | (feasibility): passed → failed; Registry.register: absent → Conflicted | agrees |
| drop guarantee | `ensures new(result)` | none | agrees |
| flip polarity | `ensures new(result) => ensures !(new(result))` | (feasibility): passed → failed; Registry.register: absent → Conflicted | agrees |
| drop guarantee | `ensures for all Name(m): result.named(m) = (m = n)` | none | agrees |
| flip polarity | `ensures for all Name(m): result.named(m) = (m = n) => ensures !(for all Name(m): result.named(m) = (m = n))` | none | agrees |

## examples/expect/retry

| Mutation | Clause | Effect on verdicts | Oracle |
| --- | --- | --- | --- |
| drop goal | `requires ~atMostOne := for all Job(a):` | Dispatch.submit: absent → Conflicted; Request.atMostOne: Violated → absent | agrees |
| swap connective | `a = b if (a.forRequest(self) and b.forRequest(self)) => a = b if (a.forRequest(self) or b.forRequest(self))` | none | agrees |
| drop frame | `changes only new(result)` | none | agrees |
| drop frame entry | `changes only new(result) => changes nothing` | Dispatch.submit: absent → Conflicted | agrees |
| drop guarantee | `ensures for all Job(j): j.forRequest(r) = (j = result)` | (feasibility): failed → passed | agrees |
| flip polarity | `ensures for all Job(j): j.forRequest(r) = (j = result) => ensures !(for all Job(j): j.forRequest(r) = (j = result))` | Dispatch.submit: absent → Conflicted | agrees |
| drop guarantee | `ensures (for all Request(s): result.forRequest(s) = (s = r)) if new(result)` | none | agrees |
| flip polarity | `ensures (for all Request(s): result.forRequest(s) = (s = r)) if new(result) => ensures !((for all Request(s): result.forRequest(s) = (s = r))) if new(result)` | Dispatch.submit: absent → Conflicted | agrees |

## examples/expect/roles

| Mutation | Clause | Effect on verdicts | Oracle |
| --- | --- | --- | --- |
| drop goal | `requires ~owned := for some unique Principal(p): self.~ownerIs(p)` | Job.owned: Violated → absent | no disagreement (incomplete) |
| flip polarity | `requires ~owned := for some unique Principal(p): self.~ownerIs(p) => requires ~owned := !(for some unique Principal(p): self.~ownerIs(p))` | none | no disagreement (incomplete) |
| drop unique | `requires ~owned := for some unique Principal(p): self.~ownerIs(p) => requires ~owned := for some Principal(p): self.~ownerIs(p)` | none | no disagreement (incomplete) |
| drop unique | `given ~owner: some unique Principal(p) where self.~ownerIs(p) => given ~owner: some Principal(p) where self.~ownerIs(p)` | invalid source |  |
| drop frame | `changes only self.~ownerIs(*)` | none | no disagreement (incomplete) |
| drop frame entry | `changes only self.~ownerIs(*) => changes nothing` | (feasibility): passed → failed; StoredJob.transfer: absent → Conflicted | no disagreement (incomplete) |
| widen frame | `changes only self.~ownerIs(*) => changes only StoredJob.~ownerIs(*)` | none | no disagreement (incomplete) |
| drop guarantee | `ensures for all Principal(p): self.~ownerIs(p) = (p = target)` | StoredJob.transfer#requires[1]: Satisfied → Violated | no disagreement (incomplete) |
| flip polarity | `ensures for all Principal(p): self.~ownerIs(p) = (p = target) => ensures !(for all Principal(p): self.~ownerIs(p) = (p = target))` | StoredJob.transfer#requires[1]: Satisfied → Violated | no disagreement (incomplete) |
| drop goal | `requires target.~owns(self)` | StoredJob.transfer#requires[1]: Satisfied → absent | no disagreement (incomplete) |
| flip polarity | `requires target.~owns(self) => requires !(target.~owns(self))` | StoredJob.transfer#requires[1]: Satisfied → Violated | no disagreement (incomplete) |

## examples/expect/rollout

| Mutation | Clause | Effect on verdicts | Oracle |
| --- | --- | --- | --- |
| swap connective | `attribute ~servingNew(self) := self.~routedNew() and self.~newReady() => attribute ~servingNew(self) := self.~routedNew() or self.~newReady()` | none | agrees |
| swap connective | `attribute ~servingOld(self) := !self.~routedNew() and self.~oldReady() => attribute ~servingOld(self) := !self.~routedNew() or self.~oldReady()` | Route.continuity: Satisfied → Unsupported | agrees |
| swap connective | `state ~Available(self) where self.~servingNew() or self.~servingOld(): => state ~Available(self) where self.~servingNew() and self.~servingOld():` | Route.continuity: Satisfied → Violated | agrees |
| drop guarantee | `ensures ~legacy := (!self.~newReady() and !self.~routedNew() and self.~oldReady()) if first :: assumption "Every route starts on the legacy endpoint."` | Route.continuity: Satisfied → Violated | agrees |
| swap connective | `(!self.~newReady() and !self.~routedNew() and self.~oldReady()) if first => (!self.~newReady() or !self.~routedNew() and self.~oldReady()) if first` | Route.continuity: Satisfied → Violated | agrees |
| drop goal | `requires ~continuity := self.~Available()` | Route.continuity: Satisfied → absent | agrees |
| flip polarity | `requires ~continuity := self.~Available() => requires ~continuity := !(self.~Available())` | Route.continuity: Satisfied → Violated | agrees |
| drop inventory | `closed * writes Route.~newReady(): Route.prepare writes Route.~newReady()` | Route.continuity: Satisfied → Violated | agrees |
| drop inventory row | `Route.prepare writes Route.~newReady()` | (feasibility): passed → failed; Route.prepare: absent → Conflicted | agrees |
| drop inventory | `closed * writes Route.~routedNew(): Route.switch writes Route.~routedNew()` | Route.continuity: Satisfied → Violated | agrees |
| drop inventory row | `Route.switch writes Route.~routedNew()` | (feasibility): passed → failed; Route.switch: absent → Conflicted | agrees |
| drop inventory | `closed * writes Route.~oldReady(): Route.retire writes Route.~oldReady()` | Route.continuity: Satisfied → Violated | agrees |
| drop inventory row | `Route.retire writes Route.~oldReady()` | (feasibility): passed → failed; Route.retire: absent → Conflicted | agrees |
| drop frame | `changes only self.~newReady()` | Route.continuity: Satisfied → Violated | agrees |
| drop frame entry | `changes only self.~newReady() => changes nothing` | (feasibility): passed → failed; Route.prepare: absent → Conflicted | agrees |
| widen frame | `changes only self.~newReady() => changes only Route.~newReady()` | Route.continuity: Satisfied → Violated | agrees |
| drop guarantee | `ensures self.~newReady()` | Route.continuity: Satisfied → Violated | agrees |
| flip polarity | `ensures self.~newReady() => ensures !(self.~newReady())` | Route.continuity: Satisfied → Unsupported | agrees |
| drop guard | `rejects if !self.~newReady()` | Route.continuity: Satisfied → Violated | agrees |
| flip guard | `rejects if !self.~newReady() => rejects if !(!self.~newReady())` | Route.continuity: Satisfied → Violated | agrees |
| drop frame | `changes only self.~routedNew()` | Route.continuity: Satisfied → Violated | agrees |
| drop frame entry | `changes only self.~routedNew() => changes nothing` | (feasibility): passed → failed; Route.switch: absent → Conflicted | agrees |
| widen frame | `changes only self.~routedNew() => changes only Route.~routedNew()` | Route.continuity: Satisfied → Violated | agrees |
| drop guarantee | `ensures self.~routedNew()` | Route.continuity: Satisfied → Violated | agrees |
| flip polarity | `ensures self.~routedNew() => ensures !(self.~routedNew())` | Route.continuity: Satisfied → Unsupported | agrees |
| drop guard | `rejects if !self.~routedNew()` | Route.continuity: Satisfied → Violated | agrees |
| flip guard | `rejects if !self.~routedNew() => rejects if !(!self.~routedNew())` | Route.continuity: Satisfied → Violated | agrees |
| drop frame | `changes only self.~oldReady()` | Route.continuity: Satisfied → Violated | agrees |
| drop frame entry | `changes only self.~oldReady() => changes nothing` | (feasibility): passed → failed; Route.retire: absent → Conflicted | agrees |
| widen frame | `changes only self.~oldReady() => changes only Route.~oldReady()` | Route.continuity: Satisfied → Violated | agrees |
| drop guarantee | `ensures !self.~oldReady()` | none | agrees |
| flip polarity | `ensures !self.~oldReady() => ensures !(!self.~oldReady())` | none | agrees |
| drop guarantee | `ensures ~present := some Route if first :: assumption "At least one route exists when the rollout starts."` | none | agrees |
| flip polarity | `ensures ~present := some Route if first => ensures ~present := !(some Route) if first` | none | agrees |
| drop block | `blocks * creates Route` | Route.continuity: Satisfied → Violated | agrees |

## examples/expect/scoped

| Mutation | Clause | Effect on verdicts | Oracle |
| --- | --- | --- | --- |
| drop frame | `changes nothing` | none | agrees |
| drop call | `invokes auth.check(job)` | none | agrees |
| drop bound | `invokes only auth.check(job) among auth.*` | none | agrees |
| drop bound | `never invokes Auth.reset` | none | agrees |

## examples/expect/services

| Mutation | Clause | Effect on verdicts | Oracle |
| --- | --- | --- | --- |
| open gate | `private model Operations: => model Operations:` | none | agrees |
| drop grant | `permits Reports invokes self` | none | agrees |
| open gate | `guarded model Billing: => model Billing:` | none | agrees |
| drop frame | `changes nothing` | none | agrees |
| open gate | `private method erase(): => method erase():` | none | agrees |
| drop grant | `permits self invokes Operations.Billing` | none | agrees |
| drop grant | `permits self invokes Operations.Billing` | none | agrees |

## examples/expect/startup

| Mutation | Clause | Effect on verdicts | Oracle |
| --- | --- | --- | --- |
| drop guarantee | `ensures ~seed := some Server if first :: assumption "A running fleet already exists when observation starts."` | none | agrees |
| flip polarity | `ensures ~seed := some Server if first => ensures ~seed := !(some Server) if first` | none | agrees |
| drop goal | `requires ~available := (for some Server(s): s.~online()) if first` | Fleet.available: Violated → absent | agrees |
| flip polarity | `requires ~available := (for some Server(s): s.~online()) if first => requires ~available := !((for some Server(s): s.~online())) if first` | none | agrees |
| drop goal | `requires ~coldArrival := !self.~online() if new(self)` | Fleet.Server.coldArrival: Violated → absent | agrees |
| flip polarity | `requires ~coldArrival := !self.~online() if new(self) => requires ~coldArrival := !(!self.~online()) if new(self)` | none | agrees |
| drop frame | `changes only new(result)` | none | agrees |
| drop frame entry | `changes only new(result) => changes nothing` | (feasibility): passed → failed; Fleet.Server.initialize: absent → Conflicted | agrees |
| drop guarantee | `ensures new(result)` | none | agrees |
| flip polarity | `ensures new(result) => ensures !(new(result))` | (feasibility): passed → failed; Fleet.Server.initialize: absent → Conflicted | agrees |
| drop guarantee | `ensures result.~ready() and !result.~online()` | none | agrees |
| flip polarity | `ensures result.~ready() and !result.~online() => ensures !(result.~ready() and !result.~online())` | none | agrees |
| swap connective | `ensures result.~ready() and !result.~online() => ensures result.~ready() or !result.~online()` | none | agrees |
| drop frame | `changes only new(result)` | none | agrees |
| drop frame entry | `changes only new(result) => changes nothing` | none | agrees |
| drop guarantee | `ensures result = s or new(result)` | none | agrees |
| flip polarity | `ensures result = s or new(result) => ensures !(result = s or new(result))` | (feasibility): passed → failed; Fleet.Server.restore: absent → Conflicted | agrees |
| swap connective | `ensures result = s or new(result) => ensures result = s and new(result)` | (feasibility): passed → failed; Fleet.Server.restore: absent → Conflicted | agrees |
| drop guarantee | `ensures !result.~online() if new(result)` | none | agrees |
| flip polarity | `ensures !result.~online() if new(result) => ensures !(!result.~online()) if new(result)` | none | agrees |
| drop guard | `rejects if !self.~ready()` | none | agrees |
| flip guard | `rejects if !self.~ready() => rejects if !(!self.~ready())` | none | agrees |
| drop frame | `changes only self.~online()` | none | agrees |
| drop frame entry | `changes only self.~online() => changes nothing` | (feasibility): passed → failed; Fleet.Server.start: absent → Conflicted | agrees |
| widen frame | `changes only self.~online() => changes only Server.~online()` | none | agrees |
| drop guarantee | `ensures self.~online()` | none | agrees |
| flip polarity | `ensures self.~online() => ensures !(self.~online())` | none | agrees |

## examples/expect/storage

| Mutation | Clause | Effect on verdicts | Oracle |
| --- | --- | --- | --- |
| open gate | `private effect DatabaseStorage(b: Blob): => effect DatabaseStorage(b: Blob):` | none | no disagreement (incomplete) |
| drop grant | `permits Sink.persist generates self` | (feasibility): passed → failed; Assistant.noPII: Violated → Satisfied; Assistant.reply: absent → Conflicted; Sink.persist: absent → Conflicted | agrees |
| drop bound | `generates only DatabaseStorage(b)` | none | no disagreement (incomplete) |
| drop delivery | `generates DatabaseStorage(b)` | none | no disagreement (incomplete) |
| drop bound | `generates only DatabaseStorage(b)` | none | no disagreement (incomplete) |
| drop call | `invokes sink.persist(b)` | none | agrees |
| drop goal | `requires noPII := never (for some Blob(b): b.personal() and generated DatabaseStorage(b))` | Assistant.noPII: Violated → absent | agrees |
| drop bound | `never (for some Blob(b): b.personal() and generated DatabaseStorage(b))` | invalid source |  |
| swap connective | `never (for some Blob(b): b.personal() and generated DatabaseStorage(b)) => never (for some Blob(b): b.personal() or generated DatabaseStorage(b))` | none | no disagreement (incomplete) |

## examples/expect/support

| Mutation | Clause | Effect on verdicts | Oracle |
| --- | --- | --- | --- |
| drop guarantee | `ensures inspected := self.sealed() :: assumption "All packages pass intake inspection"` | invalid source |  |
| flip polarity | `ensures inspected := self.sealed() => ensures inspected := !(self.sealed())` | Package.compliant: Satisfied → Violated | agrees |
| drop goal | `requires compliant := self.sealed()` | invalid source |  |
| flip polarity | `requires compliant := self.sealed() => requires compliant := !(self.sealed())` | Package.compliant: Satisfied → Violated | agrees |

## examples/expect/switches

| Mutation | Clause | Effect on verdicts | Oracle |
| --- | --- | --- | --- |
| open gate | `private attribute ~paused() := opaque "Fleet pause" => attribute ~paused() := opaque "Fleet pause"` | none | agrees |
| drop grant | `permits: self.maintenance writes self.~paused() self.schedule reads self.~paused()` | (feasibility): passed → failed; Operations.maintenance: absent → Conflicted; Operations.schedule: absent → Conflicted | agrees |
| drop grant | `self.maintenance writes self.~paused()` | (feasibility): passed → failed; Operations.maintenance: absent → Conflicted | agrees |
| drop grant | `self.schedule reads self.~paused()` | (feasibility): passed → failed; Operations.schedule: absent → Conflicted | agrees |
| drop frame | `changes only self.~paused()` | none | agrees |
| drop frame entry | `changes only self.~paused() => changes nothing` | (feasibility): passed → failed; Operations.maintenance: absent → Conflicted | agrees |
| drop guarantee | `ensures ~paused()` | none | agrees |
| flip polarity | `ensures ~paused() => ensures !(~paused())` | none | agrees |
| drop guard | `rejects if ~paused()` | none | agrees |
| flip guard | `rejects if ~paused() => rejects if !(~paused())` | none | agrees |
| drop frame | `changes nothing` | none | agrees |

## examples/expect/writing

| Mutation | Clause | Effect on verdicts | Oracle |
| --- | --- | --- | --- |
| drop goal | `requires self.~approved(f)` | Agent.Writing#requires[1]: Violated → absent | no disagreement (incomplete) |
| flip polarity | `requires self.~approved(f) => requires !(self.~approved(f))` | none | no disagreement (incomplete) |
| drop guarantee | `ensures f.~streamOpen()` | none | no disagreement (incomplete) |
| flip polarity | `ensures f.~streamOpen() => ensures !(f.~streamOpen())` | none | no disagreement (incomplete) |
| drop goal | `requires authorizedWrites := for all event e of WriteAttempt(a, f):` | authorizedWrites: Violated → absent | no disagreement (incomplete) |
| swap arguments | `for all event e of WriteAttempt(a, f): => for all event e of WriteAttempt(f, a):` | invalid source |  |
| swap connective | `(a.~Writing(f) and a.~approved(f)) before e => (a.~Writing(f) or a.~approved(f)) before e` | none | no disagreement (incomplete) |
