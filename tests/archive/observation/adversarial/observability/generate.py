"""The cases of this directory in which a method picks one of k answers.

The expected answer does not come from `pd`. It is computed here from the meaning, by enumeration:
for every view there has to be one answer that is legal in all hidden worlds with that view.

    python3 generate.py          write the sources and expectations
    python3 generate.py --check  compare without writing
"""
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).parent


def excluded(world, k):
    """World number i excludes answer i, and the last answer if there are more worlds."""
    return min(sum(bit << n for n, bit in enumerate(world)), k - 1)


def feasible(k, bits, free, sees):
    """`free`: an answer that is always legal. `sees`: what the method sees of a world."""
    views = {}
    for world in product([0, 1], repeat=bits):
        answers = set(range(k)) - {excluded(world, k)} | ({k} if free else set())
        views.setdefault(sees(world), []).append(answers)
    return all(set.intersection(*sets) for sets in views.values())


def source(k, bits, free, reads, view):
    names = [f"A{i}" for i in range(k)] + (["Free"] if free else [])
    out = [f"closed enum Answer: {', '.join(names)}", "", "entity Map:"]
    out += [f'    private attribute ~h{b}(self) := opaque "Hidden condition {b}"' for b in range(bits)]
    if view:
        out.append(f"    attribute ~view(self) := {view}")
    out += [f"    permits Dispatcher.choose reads self.~h{b}()" for b in reads]
    out += ["    closes action *", "", "entity Dispatcher:", "    closes action *", ""]
    out += ["    action choose(m: Map) returns Answer:", "        changes nothing", "        never invokes *"]
    for i in range(k):
        when = [w for w in product([0, 1], repeat=bits) if excluded(w, k) == i]
        if not when:
            continue
        one = lambda w: "(" + " and ".join(("" if bit else "!") + f"m.~h{b}()" for b, bit in enumerate(w)) + ")"
        body = one(when[0]) if len(when) == 1 else "(" + " or ".join(map(one, when)) + ")"
        out.append(f"        ensures result != Answer.A{i} if {body}")
    out += ["", "closes entity *(Map)", "closes entity *(Dispatcher)"]
    out += ["ensures ~seed := (some Map and some Dispatcher) if first", ""]
    return "\n".join(out)


# name: (answers that can be excluded, hidden conditions, a free answer, conditions it may read,
#        a public definition, what that shows, note)
CASES = {
    "two-way": (2, 1, False, [], None, None, "Two hidden worlds, each with one legal answer."),
    "three-way": (3, 2, False, [], None, None, "Every pair of hidden worlds shares an answer, all three share none."),
    "three-way-free": (3, 2, True, [], None, None, "Control: one answer is legal in every hidden world."),
    "four-way": (4, 2, False, [], None, None, "Every three hidden worlds share an answer, all four share none."),
    "four-way-free": (4, 2, True, [], None, None, "Control for four-way."),
    "five-way": (5, 3, False, [], None, None, "Five hidden worlds are needed."),
    "eight-way": (8, 3, False, [], None, None, "Eight hidden worlds are needed."),
    "eight-way-free": (8, 3, True, [], None, None, "Control for eight-way."),
    "more-answers-than-worlds": (3, 1, False, [], None, None, "Two worlds cannot exclude three answers."),
    "three-way-reads-one": (3, 2, False, [0], None, None, "What it may read leaves two worlds at a time, which share an answer."),
    "three-way-reads-both": (3, 2, False, [0, 1], None, None, "Nothing is hidden."),
    "four-way-view": (4, 2, False, [], "self.~h0() or self.~h1()", lambda w: w[0] | w[1],
                      "A public definition leaves at most three worlds, which share an answer."),
    "three-way-view-too-little": (3, 2, False, [], "self.~h0() and self.~h1()", lambda w: w[0] & w[1],
                                  "The definition sets only the fourth world apart; the other three share no answer."),
}


def files():
    for name, (k, bits, free, reads, view, shows, note) in CASES.items():
        sees = lambda w: (tuple(w[b] for b in reads), shows(w) if shows else None)
        ok = feasible(k, bits, free, sees)
        yield f"{name}.pudding", source(k, bits, free, reads, view)
        expect = f'exit = {0 if ok else 1}\nnote = "Generated. {note}"\n'
        if not ok:
            expect += '\n[[claim]]\nid = "Dispatcher.choose"\nverdict = "Conflicted"\n'
        yield f"{name}.toml", expect


if __name__ == "__main__":
    wrong = []
    for name, text in files():
        path = HERE / name
        if "--check" in sys.argv:
            if not path.exists() or path.read_text() != text:
                wrong.append(name)
        else:
            path.write_text(text)
    sys.exit(f"differ: {', '.join(wrong)}" if wrong else 0)
