//! What a session has told its solver, for profiles (see [`pudding_util::profile`]). It exists only
//! while a profile is recorded.

use crate::script::Command;
use crate::term::{Term, TermKind};
use pudding_util::profile::{self, Query};
use std::collections::hash_map::DefaultHasher;
use std::collections::{HashMap, HashSet};
use std::hash::{Hash, Hasher};
use std::time::Duration;

#[derive(Default)]
struct Scope {
    text: String,
    declarations: u64,
    assertions: u64,
    quantifiers: u64,
    nesting: u64,
}

pub(crate) struct Watch {
    session: u64,
    head: String,
    logic: Option<&'static str>,
    scopes: Vec<Scope>,
    /// Hashes of what is in scope, until that changes.
    known: Option<[u64; 3]>,
    pub sent: u64,
    pub load: Duration,
    pub solve: Duration,
}

/// Texts longer than this are compared only as they are.
const LONG: usize = 400_000;

impl Watch {
    pub fn new(head: String, logic: Option<&'static str>) -> Watch {
        profile::add("solver sessions", 1);
        let zero = Duration::ZERO;
        let scopes = vec![Scope::default()];
        Watch { session: profile::session(), head, logic, scopes, known: None, sent: 0, load: zero, solve: zero }
    }

    /// Something that changes the scope.
    pub fn tell(&mut self, c: &Command) {
        self.known = None;
        let kind = match c {
            Command::Push => return self.scopes.push(Scope::default()),
            Command::Pop(n) => return self.scopes.truncate(self.scopes.len().saturating_sub(*n).max(1)),
            Command::Assert(_) => "assertions sent",
            Command::DeclareSort(_) | Command::DeclareEnum(_) | Command::DeclareFun(_) => "declarations sent",
            _ => return,
        };
        let text = c.to_string();
        profile::made(kind, &text, text.len());
        if text.len() < LONG {
            let same = canonical(&text, true, &mut HashMap::new());
            let kind =
                if kind.starts_with('a') { "assertions up to fresh names" } else { "declarations up to fresh names" };
            profile::made(kind, same, text.len());
        }
        let s = self.scopes.last_mut().expect("the outermost scope");
        if let Command::Assert(t) = c {
            s.assertions += 1;
            if self.logic.is_none() {
                let (count, depth) = quantifiers(t);
                s.quantifiers += count;
                s.nesting = s.nesting.max(depth);
            }
        } else {
            s.declarations += 1;
        }
        s.text.push_str(&text);
        s.text.push('\n');
    }

    pub fn checked(&mut self, c: &Command, result: &str) {
        let length: usize = self.scopes.iter().map(|s| s.text.len()).sum();
        let known = *self.known.get_or_insert_with(|| {
            let all: String = self.scopes.iter().map(|s| s.text.as_str()).collect();
            let exact = hash(&all);
            if length > LONG {
                return [exact; 3];
            }
            [exact, hash(canonical(&all, true, &mut HashMap::new())), hash(canonical(&all, false, &mut HashMap::new()))]
        });
        let asked = c.to_string();
        let with = |h: u64| hash((h, &asked));
        // Which literals are assumed is part of the shape only by number.
        let assumptions = if let Command::CheckSatAssuming(l) = c { l.len() as u64 } else { 0 };
        let sum = |of: fn(&Scope) -> u64| self.scopes.iter().map(of).sum();
        let q = Query {
            session: self.session,
            logic: self.logic.unwrap_or("ALL").into(),
            declarations: sum(|s| s.declarations),
            assertions: sum(|s| s.assertions),
            quantifiers: sum(|s| s.quantifiers),
            nesting: self.scopes.iter().map(|s| s.nesting).max().unwrap_or(0),
            assumptions,
            sent: std::mem::take(&mut self.sent),
            scope: length as u64,
            load: std::mem::take(&mut self.load),
            solve: std::mem::take(&mut self.solve),
            result: result.into(),
            exact: with(known[0]),
            renamed: with(known[1]),
            shape: hash((known[2], assumptions)),
        };
        profile::query(q, || {
            let all: String = self.scopes.iter().map(|s| s.text.as_str()).collect();
            format!("{}{all}{asked}\n", self.head)
        });
    }
}

fn hash(x: impl Hash) -> u64 {
    let mut h = DefaultHasher::new();
    x.hash(&mut h);
    h.finish()
}

/// The text with names replaced by numbers in the order in which they appear: the names that are made
/// fresh by a number at their end, or else all.
fn canonical(text: &str, fresh: bool, names: &mut HashMap<String, usize>) -> String {
    const WORDS: [&str; 26] = [
        "assert",
        "forall",
        "exists",
        "and",
        "or",
        "not",
        "=>",
        "=",
        "ite",
        "let",
        "true",
        "false",
        "distinct",
        "xor",
        "declare-fun",
        "declare-sort",
        "declare-datatypes",
        "Bool",
        "0",
        "1",
        "check-sat",
        "check-sat-assuming",
        "push",
        "pop",
        "_",
        "!",
    ];
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(c) = rest.chars().next() {
        if c.is_whitespace() || c == '(' || c == ')' {
            out.push(c);
            rest = &rest[c.len_utf8()..];
            continue;
        }
        let end = if c == '|' {
            rest[1..].find('|').map_or(rest.len(), |i| i + 2)
        } else {
            rest.find(|c: char| c.is_whitespace() || c == '(' || c == ')').unwrap_or(rest.len())
        };
        let (word, left) = rest.split_at(end);
        rest = left;
        let bare = word.trim_matches('|');
        let numbered = || {
            bare.ends_with(|c: char| c.is_ascii_digit())
                && (bare.contains('@')
                    || ["x!", "const:", "present:", "accepts:", "set:"].iter().any(|p| bare.starts_with(p)))
        };
        if WORDS.contains(&bare) || fresh && !numbered() {
            out.push_str(word);
        } else {
            let stem = if fresh { bare.trim_end_matches(|c: char| c.is_ascii_digit()) } else { "" };
            let n = names.len();
            let n = *names.entry(bare.to_string()).or_insert(n);
            out.push_str(stem);
            out.push('%');
            out.push_str(&n.to_string());
        }
    }
    out
}

/// How many quantified subterms there are, and how deep they are nested.
fn quantifiers(t: &Term) -> (u64, u64) {
    fn depth(t: &Term, known: &mut HashMap<Term, u64>, seen: &mut HashSet<Term>) -> u64 {
        if let Some(d) = known.get(t) {
            return *d;
        }
        let own = u64::from(matches!(t.kind(), TermKind::Quant { .. }));
        if own == 1 {
            seen.insert(t.clone());
        }
        let below = t.kind().children().into_iter().map(|c| depth(c, known, seen)).max().unwrap_or(0);
        known.insert(t.clone(), own + below);
        own + below
    }
    let mut seen = HashSet::new();
    let d = depth(t, &mut HashMap::new(), &mut seen);
    (seen.len() as u64, d)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fresh_names_do_not_matter() {
        let of = |t: &str, fresh| canonical(t, fresh, &mut HashMap::new());
        let (a, b) = ("(assert (E1.p@entry5 |const:self6|))", "(assert (E1.p@entry15 |const:self16|))");
        assert_eq!(of(a, true), of(b, true));
        assert_ne!(of(a, true), of(&b.replace("E1", "E2"), true));
        assert_eq!(of(a, false), of(&b.replace("E1", "E2"), false));
        assert_ne!(of("(p@a1 p@a1)", true), of("(p@a1 p@a2)", true));
    }
}
