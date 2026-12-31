//! Random small models.
//!
//! The generator follows the grammar but keeps track of types, markers and authority, so that most
//! models are valid. Each model switches a random subset of the features on ("swarm testing") and
//! gives every changing attribute a preferred value. Guarantees, contracts and goals mostly agree
//! with it, which makes both provable and refutable goals common.

use crate::rng::Rng;
use crate::tree::{print, Node};

/// Index of an entity, or of the enum.
type Ty = usize;

struct Entity {
    name: String,
    parent: Option<Ty>,
    is_abstract: bool,
    is_enum: bool,
    is_final: bool,
    sealed: bool,
}

#[derive(Clone)]
struct Fact {
    name: String,
    /// `None` for static and model members, which are read through `prefix`.
    receiver: Option<Ty>,
    prefix: String,
    /// The declaring entity, or `None` for the model.
    owner: Option<Ty>,
    params: Vec<Ty>,
    changing: bool,
    stored: bool,
    /// Preferred value.
    sign: bool,
}

#[derive(Clone)]
struct Method {
    name: String,
    owner: Ty,
    params: Vec<(String, Ty)>,
    returns: Option<Ty>,
    set: bool,
    is_static: bool,
    is_abstract: bool,
    refuses: bool,
    /// `private` or `guarded`, with a blank after it.
    gate: &'static str,
}

struct Effect {
    name: String,
    param: Ty,
}

#[derive(Clone, Default)]
struct Scope {
    /// Expressions with their type.
    vars: Vec<(String, Ty)>,
    /// `old` is available.
    pair: bool,
    /// Facts below this index only.
    facts: usize,
    /// Facts of one world: no population quantifiers.
    flat: bool,
    /// Stable reads only.
    stable: bool,
}

pub struct Gen {
    r: Rng,
    on: Vec<&'static str>,
    entities: Vec<Entity>,
    facts: Vec<Fact>,
    methods: Vec<Method>,
    effects: Vec<Effect>,
    counter: usize,
    /// Few members and short formulas, so that enumeration ends quickly.
    small: bool,
    /// Calls are the point of this model.
    calling: bool,
}

/// Feature and the percentage of models that have it.
const FEATURES: &[(&str, usize)] = &[
    ("two", 65),
    ("three", 12),
    ("parent", 35),
    ("abstract", 45),
    ("enum", 10),
    ("wide", 45),
    ("gates", 25),
    ("derived", 40),
    ("state", 40),
    ("free-state", 45),
    ("given", 15),
    ("static", 15),
    ("model", 15),
    ("effects", 35),
    ("calls", 45),
    ("results", 45),
    ("births", 40),
    ("refusals", 55),
    ("bounds", 30),
    ("policies", 35),
    ("inventories", 55),
    ("seals", 60),
    ("no-births", 40),
    ("behavior", 35),
    ("first", 70),
    ("arrival", 40),
    ("steps", 25),
    ("assumption", 20),
    ("override", 40),
    ("action-goals", 45),
    ("file-claims", 40),
    ("groups", 15),
    // T0 lies in a model, mostly behind a gate, and its heirs do not (D94).
    ("inside", 25),
    ("final", 30),
    // T1 calls gated actions of T0 and changes its facts (D80).
    ("inherited", 60),
];

/// The same for features that came later. They are drawn apart, so that a seed without any of them still gives
/// the model that it always gave.
const LATER: &[(&str, usize)] = &[
    // `V pattern only while P`.
    ("only-while", 30),
    // `generated` in what an action requires and ensures.
    ("deliveries", 30),
    // Goals that one action after another in a single external step can break.
    ("operations", 25),
    // `accepts if`: what an action owes a success to (D82).
    ("acceptance", 65),
];

pub fn is_feature(name: &str) -> bool {
    FEATURES.iter().chain(LATER).any(|f| f.0 == name)
}

/// The model for a seed. The same seed and focus always give the same text. Features in `focus`
/// are always on.
pub fn model(seed: u64, focus: &[String]) -> String {
    let mut r = Rng::new(seed);
    let small = r.chance(70);
    let on = FEATURES
        .iter()
        .filter(|(n, p)| {
            r.chance(if small { p * 2 / 3 } else { *p }) && !(small && *n == "three") || focus.iter().any(|f| f == n)
        })
        .map(|(n, _)| *n)
        .collect::<Vec<_>>();
    let mut later = Rng::new(seed ^ 0x5eed_1a7e);
    let on = on
        .into_iter()
        .chain(LATER.iter().filter(|(n, p)| later.chance(*p) || focus.iter().any(|f| f == n)).map(|f| f.0))
        .collect();
    let mut g = Gen {
        r,
        on,
        entities: vec![],
        facts: vec![],
        methods: vec![],
        effects: vec![],
        counter: 0,
        small,
        calling: focus.iter().any(|f| f == "calls"),
    };
    print(&g.file())
}

fn negate(s: String) -> String {
    format!("!{s}")
}

impl Gen {
    fn on(&self, f: &str) -> bool {
        self.on.contains(&f)
    }
    fn when(&mut self, f: &str, percent: usize) -> bool {
        self.on(f) && self.r.chance(percent)
    }
    fn fresh(&mut self, kind: &str) -> String {
        self.counter += 1;
        format!("{kind}{}", self.counter)
    }
    fn is_a(&self, t: Ty, of: Ty) -> bool {
        t == of || self.entities[t].parent == Some(of)
    }
    fn ordinary(&self) -> Vec<Ty> {
        (0..self.entities.len()).filter(|t| !self.entities[*t].is_enum).collect()
    }
    fn some_entity(&mut self) -> Ty {
        let all = self.ordinary();
        *self.r.pick(&all)
    }

    fn members(&mut self) -> usize {
        1 + usize::from(self.r.chance(if self.small { 25 } else { 50 }))
    }

    // ---- Signatures ----

    fn declare(&mut self) {
        let n = if self.on("three") {
            3
        } else if self.on("two") || self.on("parent") {
            2
        } else {
            1
        };
        for i in 0..n {
            let parent = (i == 1 && self.on("parent")).then_some(0);
            let is_abstract = i == 0 && self.on("parent") && self.on("abstract");
            let sealed = self.when("seals", 75);
            let name = if i == 0 && self.on("inside") { "V.T0".into() } else { format!("T{i}") };
            let is_final = !(i == 0 && self.on("parent")) && self.when("final", 60);
            self.entities.push(Entity { name, parent, is_abstract, is_enum: false, is_final, sealed });
        }
        if self.on("enum") {
            self.entities.push(Entity {
                name: "K".into(),
                parent: None,
                is_abstract: false,
                is_enum: true,
                is_final: false,
                sealed: true,
            });
        }
        for t in self.ordinary() {
            for _ in 0..self.members() {
                let mut params = vec![];
                while params.len() < 2 && self.when("wide", if params.is_empty() { 45 } else { 12 }) {
                    params.push(self.r.below(self.entities.len()));
                }
                let is_static = params.is_empty() && self.when("static", 40);
                let changing = self.r.chance(70);
                let fact = Fact {
                    name: self.fresh("p"),
                    receiver: (!is_static).then_some(t),
                    prefix: if is_static { self.entities[t].name.clone() } else { String::new() },
                    owner: Some(t),
                    params,
                    changing,
                    stored: true,
                    sign: self.r.chance(50),
                };
                self.facts.push(fact);
            }
        }
        if self.on("model") {
            let fact = Fact {
                name: "g0".into(),
                receiver: None,
                prefix: "M0".into(),
                owner: None,
                params: vec![],
                changing: true,
                stored: true,
                sign: self.r.chance(50),
            };
            self.facts.push(fact);
        }
        if self.on("effects") {
            for i in 0..1 + self.r.below(2) {
                let param = self.some_entity();
                self.effects.push(Effect { name: format!("F{i}"), param });
            }
        }
        // A sealed parent leaves no room for further methods below it.
        let barren = self.on("parent") && self.entities[0].sealed && self.r.chance(50);
        if self.on("parent") && !barren {
            self.entities[0].sealed = false;
        }
        for t in self.ordinary() {
            if t == 1 && barren {
                continue;
            }
            for _ in 0..self.members().max(if self.calling { 2 } else { 1 }) {
                let mut params = vec![];
                while params.len() < 2 && self.r.chance(if params.is_empty() { 50 } else { 20 }) {
                    let ty = self.r.below(self.entities.len());
                    params.push((self.fresh("a"), ty));
                }
                let returns = if self.when("results", 60) { Some(self.r.below(self.entities.len())) } else { None };
                let set = returns.is_some_and(|t| !self.entities[t].is_enum) && self.r.chance(15);
                // Nobody realizes or replaces a gated action here, so that every model is valid.
                let heirless = !(t == 0 && self.on("parent")) || self.on("inherited");
                let gate = match heirless && self.when("gates", 50) {
                    true => *self.r.pick(&["private ", "private ", "guarded "]),
                    false => "",
                };
                let method = Method {
                    name: self.fresh("m"),
                    owner: t,
                    params,
                    returns,
                    set,
                    is_static: self.r.chance(12),
                    is_abstract: self.entities[t].is_abstract && gate.is_empty() && self.r.chance(25),
                    refuses: self.when("refusals", 55),
                    gate,
                };
                self.methods.push(method);
            }
        }
    }

    // ---- Formulas ----

    /// An argument of the type, if there is any.
    fn value(&mut self, s: &Scope, ty: Ty) -> Option<String> {
        let mut fit: Vec<String> = s.vars.iter().filter(|v| self.is_a(v.1, ty)).map(|v| v.0.clone()).collect();
        if self.entities[ty].is_enum {
            fit.extend(["K.A".to_string(), "K.B".to_string()]);
        }
        (!fit.is_empty()).then(|| self.r.pick(&fit).clone())
    }

    fn read(&mut self, s: &Scope, f: &Fact) -> Option<String> {
        let receiver = match f.receiver {
            Some(t) => self.value(s, t)?,
            None => f.prefix.clone(),
        };
        let args = f.params.iter().map(|p| self.value(s, *p)).collect::<Option<Vec<_>>>()?;
        Some(format!("{receiver}.{}{}({})", if f.changing { "~" } else { "" }, f.name, args.join(", ")))
    }

    fn readable(&self, s: &Scope, f: &Fact) -> bool {
        !(s.stable && f.changing)
    }

    /// A read with its preferred value (mostly), and whether it changes.
    fn literal(&mut self, s: &Scope) -> Option<(String, bool)> {
        let mut order: Vec<usize> = (0..s.facts.min(self.facts.len())).collect();
        self.r.shuffle(&mut order);
        for i in order {
            let f = self.facts[i].clone();
            if !self.readable(s, &f) || (!f.changing && self.r.chance(35)) {
                continue;
            }
            if let Some(read) = self.read(s, &f) {
                let sign = f.sign == self.r.chance(80);
                return Some((if sign { read } else { negate(read) }, f.changing));
            }
        }
        None
    }

    /// A formula with its state dependence. Everything composite is in parentheses.
    fn formula(&mut self, s: &Scope, depth: usize) -> (String, bool) {
        let choice = if depth == 0 { 0 } else { self.r.below(100) };
        let fallback = |g: &mut Gen| match g.r.below(3) {
            0 => ("true".to_string(), false),
            _ => g.equality(s).unwrap_or(("true".into(), false)),
        };
        match choice {
            0..=39 => self.literal(s).unwrap_or_else(|| fallback(self)),
            40..=62 => {
                let (a, x) = self.formula(s, depth - 1);
                let (b, y) = self.formula(s, depth - 1);
                let op = *self.r.pick(&["and", "or", "if", "=", "!="]);
                (format!("({a} {op} {b})"), x || y)
            }
            63..=69 => {
                let (a, x) = self.formula(s, depth - 1);
                (negate(format!("({a})")), x)
            }
            70..=76 if s.pair => match self.formula(&Scope { pair: false, ..s.clone() }, depth - 1) {
                (a, true) => (format!("old({a})"), true),
                other => other,
            },
            77..=81 => self.equality(s).unwrap_or_else(|| fallback(self)),
            _ if s.flat => self.literal(s).unwrap_or_else(|| fallback(self)),
            _ => {
                let ty = self.r.below(self.entities.len());
                let x = self.fresh("x");
                let mut inner = s.clone();
                // Mostly speak about the new variable.
                inner.vars.push((x.clone(), ty));
                inner.vars.push((x.clone(), ty));
                let (body, changes) = self.formula(&inner, depth - 1);
                let q = *self.r.pick(&["all", "all", "some", "some", "some unique"]);
                let binder = &self.entities[ty];
                (format!("(for {q} {}({x}): {body})", binder.name), changes || !binder.is_enum)
            }
        }
    }

    fn equality(&mut self, s: &Scope) -> Option<(String, bool)> {
        if s.vars.is_empty() {
            return None;
        }
        let (a, t) = self.r.pick(&s.vars).clone();
        let b = self.value(s, t)?;
        Some((format!("({a} {} {b})", self.r.pick(&["=", "!="])), false))
    }

    fn scope(&self, vars: &[(&str, Ty)]) -> Scope {
        Scope { vars: vars.iter().map(|(n, t)| (n.to_string(), *t)).collect(), facts: usize::MAX, ..Scope::default() }
    }

    fn bare(text: String) -> String {
        // One pair of parentheses around everything is noise.
        let mut depth = 0;
        let closes = text.char_indices().find(|(_, c)| {
            depth += match c {
                '(' => 1,
                ')' => -1,
                _ => 0,
            };
            depth == 0
        });
        match closes {
            Some((i, ')')) if i + 1 == text.len() && text.starts_with('(') => text[1..i].to_string(),
            _ => text,
        }
    }

    // ---- Claims ----

    fn claim(&mut self, word: &str, is_static: bool, text: String, changes: bool) -> Node {
        let name = self.fresh("c");
        let line = format!(
            "{word} {}{}{name} := {text}",
            if is_static { "static " } else { "" },
            if changes { "~" } else { "" }
        );
        let notes = if word == "ensures" && self.when("assumption", 60) {
            vec![Node::leaf(":: assumption \"Stated by the generator.\"")]
        } else {
            vec![]
        };
        Node::new(line, notes)
    }

    fn claims(&mut self, t: Option<Ty>) -> Vec<Node> {
        let mut out = vec![];
        let s = match t {
            Some(t) => self.scope(&[("self", t)]),
            None => self.scope(&[]),
        };
        let own: Vec<Fact> =
            self.facts.iter().filter(|f| t.is_some() && f.owner == t && f.stored && f.changing).cloned().collect();
        for f in own {
            let mut inner = s.clone();
            let mut wrap = (String::new(), String::new());
            for p in &f.params {
                let x = self.fresh("x");
                inner.vars.retain(|v| v.1 != *p || v.0 == "self");
                wrap.0 += &format!("(for all {}({x}): ", self.entities[*p].name);
                wrap.1.push(')');
                inner.vars.insert(0, (x, *p));
            }
            let Some(read) = self.read(&inner, &f) else { continue };
            let read = format!("{}{}{}", wrap.0, if f.sign { read } else { negate(read) }, wrap.1);
            if self.when("first", 70) {
                let guard =
                    if self.when("arrival", 60) && f.receiver.is_some() { "(first or new(self))" } else { "first" };
                out.push(self.claim("ensures", false, format!("{read} if {guard}"), true));
            }
            if self.when("arrival", 25) && f.receiver.is_some() {
                let word = if self.r.chance(50) { "requires" } else { "ensures" };
                out.push(self.claim(word, false, format!("{read} if new(self)"), true));
            }
            if self.r.chance(40) {
                let text = match self.r.below(3) {
                    0 => read,
                    _ => {
                        let (other, _) = self.formula(&s, 1);
                        format!("({read} or {other})")
                    }
                };
                out.push(self.claim("requires", false, Self::bare(text), true));
            }
        }
        if self.r.chance(if t.is_some() { 30 } else { 60 }) {
            let (f, changes) = self.formula(&s, 2);
            let word = if self.r.chance(80) { "requires" } else { "ensures" };
            out.push(self.claim(word, false, Self::bare(f), changes));
        }
        if self.when("steps", 60) {
            let (a, x) = self.formula(&s, 1);
            let (b, y) = self.formula(&Scope { pair: true, ..s.clone() }, 1);
            if x {
                let cross = *self.r.pick(&["enters", "leaves"]);
                out.push(self.claim("requires", false, format!("{b} if {cross}({})", Self::bare(a)), true));
            } else if y {
                out.push(self.claim("requires", false, Self::bare(b), true));
            }
        }
        if t.is_some() && self.when("operations", 70) {
            if let (Some((a, true)), Some((b, true))) = (self.literal(&s), self.literal(&s)) {
                let text = format!("!({a} and {b}) if old(!({a}) and !({b}))");
                out.push(self.claim("requires", false, text, true));
            }
        }
        if t.is_some() && self.when("static", 40) {
            let (f, changes) = self.formula(&self.scope(&[]), 2);
            out.push(self.claim("requires", true, Self::bare(f), changes));
        }
        if t.is_none() {
            let all = self.ordinary();
            let e = self.entities[*self.r.pick(&all)].name.clone();
            if self.when("first", 35) {
                let text = if self.r.chance(85) { format!("some {e} if first") } else { "empty if first".into() };
                out.push(self.claim("ensures", false, text, true));
            }
        }
        out
    }

    fn behavior(&mut self, t: Option<Ty>) -> Vec<Node> {
        let mut out = vec![];
        let (vars, prefix, suffix, changes) = match t {
            Some(t) => (vec![("self".to_string(), t)], String::new(), "", false),
            None => {
                let t = self.some_entity();
                let x = self.fresh("x");
                (
                    vec![(x.clone(), t)],
                    format!("for {} {}({x}): (", self.r.pick(&["all", "all", "some"]), self.entities[t].name),
                    ")",
                    true,
                )
            }
        };
        let s = Scope { vars, facts: usize::MAX, ..Scope::default() };
        if self.r.chance(60) {
            let (f, _) = self.formula(&s, 1);
            let word = *self.r.pick(&["reachable", "reachable", "never", "always"]);
            let not = if self.r.chance(10) { "!" } else { "" };
            let text = if not.is_empty() { format!("{word} {f}") } else { format!("!({word} {f})") };
            out.push(self.claim("requires", false, format!("{prefix}{text}{suffix}"), changes));
        }
        if t.is_none() && !self.effects.is_empty() && self.r.chance(70) {
            let i = self.r.below(self.effects.len());
            let (name, param) = (self.effects[i].name.clone(), self.effects[i].param);
            let x = self.fresh("x");
            let s = self.scope(&[(&x, param)]);
            if self.r.chance(60) {
                let (f, changing) = self.formula(&s, 1);
                let when = *self.r.pick(&["before", "before", "after"]);
                let body = if changing { format!("({f} {when} e)") } else { f };
                let q = *self.r.pick(&["all", "all", "all", "some"]);
                out.push(self.claim("requires", false, format!("for {q} event e of {name}({x}): {body}"), false));
            } else {
                let (f, _) = self.formula(&s, 1);
                let ty = self.entities[param].name.clone();
                out.push(self.claim(
                    "requires",
                    false,
                    format!("never (for some {ty}({x}): ({f} and generated {name}({x})))"),
                    false,
                ));
            }
        }
        if let Some(t) = t {
            let own: Vec<Method> = self.methods.iter().filter(|m| m.owner == t && !m.is_static).cloned().collect();
            if !own.is_empty() && self.r.chance(60) {
                let m = self.r.pick(&own).clone();
                let (f, changing) = self.formula(&s, 1);
                let when = *self.r.pick(&["after", "after", "before"]);
                let body = if changing { format!("({f} {when} e)") } else { f };
                let q = *self.r.pick(&["all", "all", "some"]);
                out.push(self.claim("requires", false, format!("for {q} step e of self.{}: {body}", m.name), false));
            }
            if own.len() > 1 && self.on("calls") && self.r.chance(50) {
                let (a, b) = (self.r.pick(&own).name.clone(), self.r.pick(&own).name.clone());
                let text = format!("self.{a} invokes self.{b}");
                let text = if self.r.chance(25) { format!("!({text})") } else { text };
                out.push(self.claim("requires", false, text, false));
            }
        }
        out
    }

    // ---- Methods ----

    /// Writable by methods of the entity.
    fn writable(&self, t: Ty) -> Vec<usize> {
        let mine = |f: &Fact| f.stored && f.changing && (f.owner == Some(t));
        (0..self.facts.len()).filter(|i| mine(&self.facts[*i])).collect()
    }

    fn call(&mut self, index: usize, s: &Scope, want: Option<Ty>) -> Option<(String, Method)> {
        // Only earlier methods, so that required calls never form a cycle.
        let fit: Vec<Method> =
            self.methods[..index].iter().filter(|m| want.is_none() || m.returns == want && !m.set).cloned().collect();
        if fit.is_empty() {
            return None;
        }
        let m = self.r.pick(&fit).clone();
        let receiver = if m.is_static { self.entities[m.owner].name.clone() } else { self.value(s, m.owner)? };
        let args = m.params.iter().map(|p| self.value(s, p.1)).collect::<Option<Vec<_>>>()?;
        Some((format!("{receiver}.{}({})", m.name, args.join(", ")), m))
    }

    fn header(&self, m: &Method, word: &str) -> String {
        let params: Vec<String> = m.params.iter().map(|(n, t)| format!("{n}: {}", self.entities[*t].name)).collect();
        let returns = m.returns.map_or(String::new(), |t| {
            let n = &self.entities[t].name;
            if m.set {
                format!(" returns Set[{n}]")
            } else {
                format!(" returns {n}")
            }
        });
        format!(
            "{word}{}{}action {}({}){returns}",
            m.gate,
            if m.is_static { "static " } else { "" },
            m.name,
            params.join(", ")
        )
    }

    fn method(&mut self, index: usize, t: Ty, word: &str) -> Node {
        let m = self.methods[index].clone();
        let mut s = Scope { vars: m.params.clone(), facts: usize::MAX, ..Scope::default() };
        if !m.is_static {
            s.vars.insert(0, ("self".into(), t));
        }
        let mut out: Vec<Node> = vec![];
        let mut add = |line: String| out.push(Node::leaf(line));
        let guards = s.clone();
        let mut refused = None;
        if m.refuses {
            let (f, _) = self.formula(&guards, 1);
            let f = Self::bare(f);
            add(format!("rejects if {f}"));
            refused = Some(f);
        }
        // Mostly every input that it need not refuse, so that others can count on it.
        if self.on("acceptance") && self.r.chance(70) {
            match (refused, self.r.below(100)) {
                (Some(f), 0..=64) => add(format!("accepts if !({f})")),
                (None, 0..=64) => add("accepts if true".into()),
                _ => {
                    let (f, _) = self.formula(&guards, 1);
                    add(format!("accepts if {}", Self::bare(f)));
                }
            }
        }

        let mut writable: Vec<usize> = self.writable(t).into_iter().filter(|_| self.r.chance(70)).collect();
        if let Some(p) = self.entities[t].parent.filter(|_| self.when("inherited", 60)) {
            let facts = self.writable(p);
            writable.extend(facts.into_iter().filter(|i| self.facts[*i].receiver.is_some()));
        }
        let mut writes: Vec<String> = vec![];
        let mut promises: Vec<String> = vec![];
        for i in writable {
            let f = self.facts[i].clone();
            let Some(read) = self.read(&s, &f) else { continue };
            let wild = !f.params.is_empty() && self.r.chance(50);
            let location = if wild {
                format!("{}({})", read.split('(').next().expect("a read"), vec!["*"; f.params.len()].join(", "))
            } else {
                read.clone()
            };
            writes.push(location);
            if self.r.chance(65) {
                let sign = f.sign == self.r.chance(80);
                promises.push(if sign { read } else { negate(read) });
            }
        }

        let mut births = false;
        let mut result_fixed = false;
        if let Some(ty) = m.returns {
            let name = self.entities[ty].name.clone();
            if m.set {
                let x = self.fresh("x");
                let mut inner = s.clone();
                inner.vars = vec![(x.clone(), ty), (x.clone(), ty)];
                let (f, _) = self.formula(&inner, 1);
                add(format!("returns all {name}({x}) where {f}"));
            } else {
                let can_create = !self.entities[ty].is_enum && !self.entities[ty].is_abstract && self.on("births");
                let old_value = self.value(&s, ty);
                if can_create && self.r.chance(55) {
                    births = true;
                    match &old_value {
                        Some(v) if self.r.chance(35) => promises.push(format!("({v} = result or new(result))")),
                        _ => promises.push("new(result)".into()),
                    }
                    let fresh = Scope { vars: vec![("result".into(), ty)], facts: usize::MAX, ..Scope::default() };
                    if let Some((l, _)) = self.literal(&fresh) {
                        promises.push(format!("{l} if new(result)"));
                    }
                    result_fixed = true;
                } else if let Some(v) = old_value {
                    let x = self.fresh("x");
                    match self.r.below(3) {
                        0 => promises.push(format!("result = {v}")),
                        1 => add(format!("returns some {x}: {name} where {x} = {v}")),
                        _ => {
                            let (f, _) = self.formula(&guards, 1);
                            let y = self.fresh("x");
                            add(format!("returns some {x}: {name} where {x} = {v} if {f}"));
                            add(format!("returns some {y}: {name} if !({f})"));
                        }
                    }
                    result_fixed = true;
                }
            }
        }

        let (often, binding) = if self.calling { (90, 60) } else { (60, 35) };
        if self.on("calls") && index > 0 && self.r.chance(often) {
            let bind = self.r.chance(binding);
            if let Some((call, callee)) = self.call(index, &s, None) {
                let mut line = String::new();
                let bound = callee.returns.filter(|_| bind && !callee.set);
                let mut name = None;
                if bound.is_some() {
                    let b = self.fresh("b");
                    line += &format!("binds {b}: ");
                    name = Some(b);
                }
                line += "invokes ";
                if (callee.refuses && self.r.chance(60)) || self.r.chance(5) {
                    line += "fallible ";
                }
                line += &call;
                if self.r.chance(15) {
                    let (f, changes) = self.formula(&guards, 1);
                    line += &if changes { format!(" while {f} = old({f})") } else { format!(" while {f}") };
                }
                if callee.refuses && self.r.chance(35) || self.r.chance(5) {
                    if let Some((backup, _)) = self.call(index, &s, callee.returns) {
                        line += &format!(" otherwise {backup}");
                    }
                }
                add(line);
                if let (Some(b), Some(ty)) = (name, bound) {
                    if m.returns == Some(ty) && !result_fixed && !m.set && self.r.chance(70) {
                        promises.push(format!("result = {b}"));
                    } else if m.refuses && self.r.chance(50) {
                        let v = self.value(&s, ty).unwrap_or(b.clone());
                        let word = if self.on("acceptance") && self.r.chance(35) { "accepts" } else { "rejects" };
                        add(format!("{word} if {b} {} {v}", self.r.pick(&["=", "!="])));
                    }
                }
            }
        }

        for i in 0..self.effects.len() {
            let (name, param) = (self.effects[i].name.clone(), self.effects[i].param);
            if self.r.chance(35) {
                if let Some(v) = self.value(&s, param) {
                    let mut line = format!("generates {name}({v})");
                    if self.r.chance(35) {
                        if let Some((l, _)) = self.literal(&guards) {
                            line += &format!(" while {l}");
                        }
                    }
                    add(line);
                    if self.r.chance(30) {
                        add(format!("generates only {name}({v})"));
                    }
                }
            } else if self.when("bounds", 30) {
                add(format!("never generates {name}"));
            }
        }

        match self.r.below(100) {
            0..=71 => {
                let mut list = writes;
                if births {
                    list.push("new(result)".into());
                } else if self.when("births", 20) {
                    let ty = self.some_entity();
                    if !self.entities[ty].is_abstract {
                        list.push(format!("new {}", self.entities[ty].name));
                    }
                }
                self.r.shuffle(&mut list);
                add(if list.is_empty() {
                    "changes nothing".into()
                } else {
                    format!("changes only {}", list.join(", "))
                });
            }
            72..=77 => add("changes nothing".into()),
            _ => {}
        }

        let mut after = s.clone();
        after.pair = true;
        if let Some(ty) = m.returns.filter(|_| !m.set) {
            after.vars.push(("result".into(), ty));
        }
        for p in promises {
            add(format!("ensures {}", Self::bare(p)));
        }
        if self.when("deliveries", 60) && !self.effects.is_empty() {
            let i = self.r.below(self.effects.len());
            let (name, param) = (self.effects[i].name.clone(), self.effects[i].param);
            if let Some(v) = self.value(&s, param) {
                let word = if self.r.chance(75) { "requires" } else { "ensures" };
                let not = if self.r.chance(35) { "!" } else { "" };
                let case = match self.literal(&after) {
                    Some((l, _)) if self.r.chance(30) => format!(" if {l}"),
                    _ => String::new(),
                };
                add(format!("{word} {not}generated {name}({v}){case}"));
            }
        }
        if self.when("only-while", 60) {
            let calls = self.effects.is_empty() || self.r.chance(50);
            let pattern = if self.r.chance(35) {
                "*".to_string()
            } else if calls {
                let other = self.methods[self.r.below(self.methods.len())].clone();
                format!("{}.{}", self.entities[other.owner].name, other.name)
            } else {
                let i = self.r.below(self.effects.len());
                let (name, param) = (self.effects[i].name.clone(), self.effects[i].param);
                let on = self.value(&s, param).filter(|_| self.r.chance(50)).unwrap_or("*".into());
                format!("{name}({on})")
            };
            let pair = Scope { pair: self.r.chance(40), ..s.clone() };
            let (f, _) = self.formula(&pair, 1);
            let verb = if calls { "invokes" } else { "generates" };
            add(format!("{verb} {pattern} only while {}", Self::bare(f)));
        }
        if self.r.chance(10) {
            let (f, _) = self.formula(&after, 1);
            add(format!("ensures {}", Self::bare(f)));
        }
        if self.when("action-goals", 60) {
            let depth = 1 + self.r.below(2);
            let (f, _) = self.formula(&after, depth);
            add(format!("requires {}", Self::bare(f)));
        }
        if self.on("bounds") {
            let other = self.methods[self.r.below(self.methods.len())].clone();
            let owner = self.entities[other.owner].name.clone();
            match self.r.below(6) {
                0 => add(format!("never invokes {owner}.{}", other.name)),
                1 => add(format!("invokes only {owner}.{}", other.name)),
                2 => add(format!("invokes only {owner}.{} among {owner}.*", other.name)),
                3 => add(format!("blocks tree invokes {owner}.*")),
                4 => add(format!("blocks tree creates {owner}")),
                _ => {}
            }
        }
        if out.is_empty() {
            out.push(Node::leaf("pass"));
        }
        self.r.shuffle(&mut out);
        Node::new(format!("{}:", self.header(&m, word)), out)
    }

    // ---- Declarations ----

    fn signature(&self, f: &Fact) -> String {
        let mut params: Vec<String> = if f.receiver.is_some() { vec!["self".into()] } else { vec![] };
        params.extend(f.params.iter().enumerate().map(|(i, t)| format!("y{i}: {}", self.entities[*t].name)));
        format!("{}{}({})", if f.changing { "~" } else { "" }, f.name, params.join(", "))
    }

    fn derived(&mut self, t: Ty) -> Vec<Node> {
        let mut out = vec![];
        if self.when("derived", 60) {
            let f = self.definition(t);
            let (body, changing) = self.body(&f);
            let f = Fact { changing, ..f };
            out.push(Node::leaf(format!("attribute {} := {body}", self.signature(&f))));
            self.facts.push(f);
        }
        if self.when("state", 60) {
            let free = self.on("free-state") && self.r.chance(60);
            let mut f = self.definition(t);
            f.name = f.name.replace('p', "S");
            let mut head = String::new();
            if free {
                f.changing = self.r.chance(80);
                f.stored = true;
            } else {
                let (body, changing) = self.body(&f);
                f.changing = changing;
                head = format!(" where {body}");
            }
            let mut inner = self.scope(&[("self", t)]);
            inner.vars.extend(f.params.iter().enumerate().map(|(i, p)| (format!("y{i}"), *p)));
            let mut body = vec![];
            for word in ["requires", "ensures"] {
                if self.r.chance(35) {
                    let (g, _) = self.formula(&inner, 1);
                    body.push(Node::leaf(format!("{word} {}", Self::bare(g))));
                }
            }
            if self.when("policies", 50) {
                let of = self.some_entity();
                let of = self.entities[of].name.clone();
                body.push(Node::leaf(match self.r.below(3) {
                    0 => format!("blocks self creates {of}"),
                    1 => format!("blocks self invokes {of}.*"),
                    _ => "blocks * invokes self.*".to_string(),
                }));
            }
            if body.is_empty() {
                body.push(Node::leaf("pass"));
            }
            out.push(Node::new(format!("state {}{head}:", self.signature(&f)), body));
            self.facts.push(f);
        }
        out
    }

    fn definition(&mut self, t: Ty) -> Fact {
        let params = if self.when("wide", 25) { vec![self.r.below(self.entities.len())] } else { vec![] };
        Fact {
            name: self.fresh("p"),
            receiver: Some(t),
            prefix: String::new(),
            owner: Some(t),
            params,
            changing: false,
            stored: false,
            sign: self.r.chance(50),
        }
    }

    fn body(&mut self, f: &Fact) -> (String, bool) {
        let mut s = self.scope(&[("self", f.receiver.expect("an instance member"))]);
        s.vars.extend(f.params.iter().enumerate().map(|(i, p)| (format!("y{i}"), *p)));
        let (text, changes) = self.formula(&s, 2);
        (Self::bare(text), changes)
    }

    fn entity(&mut self, t: Ty) -> Node {
        let mut out = vec![];
        let name = self.entities[t].name.clone();
        let stored: Vec<usize> =
            (0..self.facts.len()).filter(|i| self.facts[*i].owner == Some(t) && self.facts[*i].stored).collect();
        for i in stored {
            let f = self.facts[i].clone();
            let kind = if f.receiver.is_none() { "static " } else { "" };
            out.push(Node::leaf(format!("{kind}attribute {} := opaque \"Observed\"", self.signature(&f))));
        }
        let gated: Vec<Method> = self.methods.iter().filter(|m| m.owner == t && !m.gate.is_empty()).cloned().collect();
        for m in gated {
            let on = if m.is_static { &name } else { "self" };
            if self.r.chance(60) {
                out.push(Node::leaf(format!("permits environment invokes {on}.{}", m.name)));
            }
            if self.r.chance(40) {
                let who = self.some_entity();
                out.push(Node::leaf(format!("permits {}.* invokes {on}.{}", self.entities[who].name, m.name)));
            }
        }
        out.extend(self.derived(t));
        if self.when("given", 60) {
            let wide = self
                .facts
                .iter()
                .find(|f| {
                    f.receiver == Some(t) && f.params.len() == 1 && f.stored && !self.entities[f.params[0]].is_enum
                })
                .cloned();
            if let Some(f) = wide {
                let (x, g) = (self.fresh("x"), self.fresh("w"));
                let ty = &self.entities[f.params[0]].name;
                let tilde = if f.changing { "~" } else { "" };
                let which = if self.r.chance(60) { "some unique" } else { "all" };
                out.push(Node::leaf(format!("given ~{g}: {which} {ty}({x}) where self.{tilde}{}({x})", f.name)));
                if self.r.chance(60) {
                    let line = if which == "all" {
                        format!("for all {ty}({x}): self.~{g} contains {x} = self.{tilde}{}({x})", f.name)
                    } else {
                        format!("self.{tilde}{}(self.~{g})", f.name)
                    };
                    out.push(self.claim("requires", false, line, true));
                }
            }
        }
        out.extend(self.claims(Some(t)));
        if self.when("behavior", 60) {
            out.extend(self.behavior(Some(t)));
        }

        // Inventories of changes, mostly listing exactly the methods of the entity.
        let writable = self.writable(t);
        let own: Vec<String> = self.methods.iter().filter(|m| m.owner == t).map(|m| m.name.clone()).collect();
        for i in writable {
            if self.when("inventories", 60) {
                let f = &self.facts[i];
                let target = format!("{name}.~{}({})", f.name, vec!["*"; f.params.len()].join(", "));
                let listed: Vec<Node> = own
                    .iter()
                    .filter(|_| self.r.chance(80))
                    .map(|m| Node::leaf(format!("{name}.{m} changes {target}")))
                    .collect();
                let rows = if listed.is_empty() { vec![Node::leaf("pass")] } else { listed };
                out.push(Node::new(format!("closed * changes {target}:"), rows));
            }
        }
        if self.when("policies", 30) {
            let of = self.some_entity();
            let of = self.entities[of].name.clone();
            out.push(Node::leaf(format!(
                "blocks self {}",
                self.r.pick(&[format!("creates {of}"), format!("invokes {of}.*")])
            )));
        }

        let mut methods = vec![];
        for i in 0..self.methods.len() {
            let m = self.methods[i].clone();
            if m.owner == t {
                if m.is_abstract && !m.is_static {
                    let mut node = self.method(i, t, "abstract ");
                    // Leave most of the contract to the realization.
                    node.children.truncate(1);
                    methods.push(node);
                } else {
                    self.methods[i].is_abstract = false;
                    methods.push(self.method(i, t, ""));
                }
            } else if self.entities[t].parent == Some(m.owner)
                && !m.is_static
                && m.gate.is_empty()
                && (m.is_abstract || self.when("override", 40))
            {
                methods.push(self.method(i, t, "override "));
            }
        }
        if self.entities[t].sealed {
            if self.when("groups", 60) && !methods.is_empty() {
                out.push(Node::new("closed action *:", methods));
            } else {
                out.extend(methods);
                out.push(Node::leaf("closes action *"));
            }
        } else {
            out.extend(methods);
        }
        let e = &self.entities[t];
        let parent = e.parent.map_or(String::new(), |p| format!("({})", self.entities[p].name));
        let word = match (e.is_abstract, e.is_final) {
            (true, _) => "abstract ",
            (_, true) => "final ",
            _ => "",
        };
        let short = name.strip_prefix("V.").unwrap_or(&name);
        Node::new(format!("{word}entity {short}{parent}:"), out)
    }

    fn file(&mut self) -> Vec<Node> {
        self.declare();
        let mut out = vec![];
        if self.on("enum") {
            out.push(Node::leaf("closed enum K: A, B"));
        }
        for e in &self.effects {
            let head = format!("effect {}(v: {})", e.name, self.entities[e.param].name);
            out.push(Node::leaf(head));
        }
        if self.on("effects") && self.r.chance(30) {
            let s = self.scope(&[("v", self.effects[0].param)]);
            let (f, _) = self.formula(&Scope { stable: true, flat: true, ..s }, 1);
            let line = out.last().expect("an effect was declared").line.clone();
            if self.effects.len() == 1 {
                *out.last_mut().expect("as above") =
                    Node::new(format!("{line}:"), vec![Node::leaf(format!("requires {}", Self::bare(f)))]);
            }
        }
        if self.on("model") {
            let sign = if self.facts.iter().any(|f| f.owner.is_none() && f.sign) { "" } else { "!" };
            let mut body = vec![Node::leaf("attribute ~g0() := opaque \"Observed\"")];
            body.push(Node::new(
                "action n0():",
                vec![Node::leaf("changes only self.~g0()"), Node::leaf(format!("ensures {sign}self.~g0()"))],
            ));
            if self.r.chance(60) {
                body.push(Node::leaf(format!("ensures ~n1 := {sign}self.~g0() if first")));
            }
            body.push(Node::leaf(format!("requires ~n2 := {sign}self.~g0()")));
            if self.r.chance(60) {
                body.push(Node::new("closed * changes self.~g0():", vec![Node::leaf("self.n0 changes self.~g0()")]));
            }
            out.push(Node::new("model M0:", body));
        }
        for t in self.ordinary() {
            let e = self.entity(t);
            if !self.entities[t].name.starts_with("V.") {
                out.push(e);
                continue;
            }
            let gate = *self.r.pick(&["", "guarded ", "private "]);
            let mut body = vec![e];
            if self.r.chance(60) {
                body.insert(0, Node::leaf("permits environment invokes self"));
            }
            let all = self.entities.len() - usize::from(self.on("enum"));
            if all > 1 && self.r.chance(50) {
                body.insert(0, Node::leaf("permits T1 invokes self"));
            }
            out.push(Node::new(format!("{gate}model V:"), body));
        }
        if self.on("file-claims") {
            out.extend(self.claims(None));
        }
        if self.on("behavior") {
            out.extend(self.behavior(None));
        }
        for t in self.ordinary() {
            let name = self.entities[t].name.clone();
            if self.when("no-births", 65) && !self.entities[t].is_abstract {
                out.push(match self.r.below(5) {
                    0 => Node::new(format!("closed * creates {name}:"), vec![Node::leaf("pass")]),
                    _ => Node::leaf(format!("blocks * creates {name}")),
                });
            }
            let own: Vec<String> = self.methods.iter().filter(|m| m.owner == t).map(|m| m.name.clone()).collect();
            if self.when("policies", 45) && !own.is_empty() {
                let (who, what) = (self.r.pick(&own).clone(), self.r.pick(&own).clone());
                out.push(Node::leaf(match self.r.below(5) {
                    0 => format!("blocks environment invokes {name}.{what}"),
                    1 | 2 => format!("blocks (* except environment) invokes {name}.{what}"),
                    3 => format!("blocks (* except environment, {name}.{who}) invokes {name}.{what}"),
                    _ => format!("blocks (* except {name}.{who}) invokes {name}.{what}"),
                }));
            }
        }
        if self.on("parent") && self.on("seals") {
            out.push(Node::leaf(format!("closes entity *({})", self.entities[0].name)));
        }
        if self.on("effects") && self.when("inventories", 40) {
            let e = self.effects[0].name.clone();
            let m = self.r.pick(&self.methods).clone();
            let row = format!("{}.{} generates {e}(*)", self.entities[m.owner].name, m.name);
            out.push(Node::new(format!("closed * generates {e}(*):"), vec![Node::leaf(row)]));
        }
        out
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn deterministic() {
        for seed in 0..50 {
            assert_eq!(super::model(seed, &[]), super::model(seed, &[]));
        }
        assert_ne!(super::model(1, &[]), super::model(2, &[]));
        assert_ne!(super::model(1, &[]), super::model(1, &["calls".into(), "effects".into()]));
    }

    #[test]
    fn acceptance_is_written() {
        let all: String = (0..100).map(|seed| super::model(seed, &["acceptance".into()])).collect();
        for text in ["accepts if true", "accepts if !("] {
            assert!(all.contains(text), "{text}");
        }
    }

    /// A model that does not parse is dropped from a campaign without a finding, so a generator that
    /// writes an old spelling would only make the campaign smaller.
    #[test]
    fn every_model_parses() {
        let focused = super::FEATURES.iter().chain(super::LATER).map(|f| vec![f.0.to_string()]);
        for focus in std::iter::once(vec![]).chain(focused) {
            for seed in 0..100 {
                let source = super::model(seed, &focus);
                let found = pudding_syntax::parse(&source, pudding_util::FileId(0)).diagnostics;
                assert!(found.is_empty(), "seed {seed}, {focus:?}: {found:?}\n{source}");
            }
        }
    }
}
