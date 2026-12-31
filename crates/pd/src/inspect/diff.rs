//! `pudding scope --diff`: two resolved designs compared, both as the JSON of `pudding scope`.
//!
//! File names are not compared, so a rename of a file or of an import alias changes nothing.
//! Clauses without a name are matched by owner, kind and text, since their numbers move when
//! another clause is inserted (Q11).
//!
//! Which requirements a change affects is a matter of reach: the names that the requirement and
//! the change have in common, directly or through constraints and methods. It is meant to miss
//! nothing, not to be exact, and it is no verdict.

use crate::render::Page;
use pudding_util::Json;
use std::collections::{BTreeMap, BTreeSet};

type Names = BTreeSet<String>;

struct Section {
    title: &'static str,
    key: &'static str,
    added: Vec<Item>,
    removed: Vec<Item>,
    changed: Vec<Change>,
}

struct Item {
    kind: &'static str,
    id: String,
    json: Json,
}

struct Change {
    kind: &'static str,
    id: String,
    /// Members that differ, before and after.
    members: Vec<(String, Json, Json)>,
    before: Json,
    after: Json,
}

/// One saved or current design with stable names for its clauses.
struct Side {
    doc: Json,
    names: BTreeMap<String, String>,
}

pub(super) fn compare(path: &str, baseline: &Json, now: &Json) -> Result<(String, Json), String> {
    let saved = baseline.get("result").unwrap_or(baseline);
    if saved.get("model").and_then(Json::as_object).is_none()
        || saved.get("authority").and_then(Json::as_array).is_none()
    {
        return Err("not a result of `pudding scope --json`".into());
    }
    let (old, new) = (Side::new(saved), Side::new(now));
    let sections = [
        section("declarations", "declarations", &old, &new, &Side::declarations),
        section("permissions", "permissions", &old, &new, &Side::policies),
        section("selections", "selections", &old, &new, &Side::selections),
        section("inventories and seals", "inventories", &old, &new, &Side::closures),
    ];
    let effective = effective(&old, &new);
    let report = baseline.get("check").map(|c| supports(c, &old)).transpose()?;
    let affected = affected(&old, &new, &sections, &effective, report.as_ref());
    let meaning = meanings(&old, &new);
    let same = meaning.is_empty()
        && effective.is_empty()
        && sections.iter().all(Section::is_empty)
        && old.doc.get("root") == new.doc.get("root");

    let mut p = Page(String::new());
    let root =
        |s: &Side| s.doc.get("root").and_then(Json::as_str).filter(|r| !r.is_empty()).unwrap_or("the file").to_string();
    p.line(0, format!("{} compared with {path}", root(&new)));
    if root(&old) != root(&new) {
        p.line(2, format!("the baseline has another root: {}", root(&old)));
    }
    if same {
        p.line(0, "no differences");
    }
    sections.iter().filter(|s| !s.is_empty()).for_each(|s| s.text(&mut p));
    if !meaning.is_empty() {
        p.heading("WHAT GRANTS OPEN");
        p.line(2, "Whether or not a block or another grant hides the effect.");
        if !new.records_meanings() || !old.records_meanings() {
            p.line(2, "One side does not record it. Its table of direct acts was used, which leaves out grants that no actor needs.");
        }
        for m in &meaning {
            p.line(2, &m.id);
            p.list(4, "+ now opens", &m.opens.0);
            p.list(4, "- no longer opens", &m.opens.1);
            p.list(4, "+ now covers", &m.covers.0);
            p.list(4, "- no longer covers", &m.covers.1);
        }
    }
    if !effective.is_empty() {
        p.heading("EFFECT ON DIRECT ACTIONS");
        for e in &effective {
            p.line(2, format!("{} {}", e.verb, e.target));
            p.list(4, "+ now admitted", &e.gained);
            p.list(4, "- no longer admitted", &e.lost);
            p.list(4, "~ under other conditions", &e.changed);
        }
    }
    if !same {
        p.heading("REQUIREMENTS THAT MAY BE AFFECTED");
        let how = match report {
            Some(_) => "By proof support in the saved report, and by syntactic reach.",
            None => "By syntactic reach only: the baseline has no proof data.",
        };
        p.line(2, format!("{how} Nothing was proved again; run `pudding check`."));
        if affected.is_empty() {
            p.line(2, "none");
        }
        for a in &affected {
            p.line(2, format!("{}: {}", a.id, a.basis.join(", ")));
            p.list(6, "through", &a.through);
        }
    }

    let mut json = Json::obj([
        ("baseline", path.into()),
        ("root", root(&new).into()),
        ("baseline_root", root(&old).into()),
        ("identical", same.into()),
    ]);
    for s in &sections {
        let mut value = s.json();
        if s.key == "permissions" {
            value.set("effective", Json::Array(effective.iter().map(Effective::json).collect()));
            if !meaning.is_empty() {
                value.set("contributions", Json::Array(meaning.iter().map(Meaning::json).collect()));
            }
        }
        json.set(s.key, value);
    }
    json.set("proof_data", report.is_some());
    let one = |a: &Affected| {
        Json::obj([
            ("id", a.id.as_str().into()),
            ("basis", Json::arr(a.basis.iter().copied())),
            ("through", super::strings(&a.through)),
        ])
    };
    json.set("affected", Json::Array(affected.iter().map(one).collect()));
    Ok((p.0, json))
}

// ---- Two sides ----

fn text<'j>(j: &'j Json, key: &str) -> &'j str {
    j.get(key).and_then(Json::as_str).unwrap_or_default()
}

fn items<'j>(j: &'j Json, key: &str) -> &'j [Json] {
    j.get(key).and_then(Json::as_array).unwrap_or_default()
}

/// The same value without these members, at the top.
fn except(j: &Json, keys: &[&str]) -> Json {
    match j.as_object() {
        Some(all) => Json::obj(all.iter().filter(|(k, _)| !keys.contains(&k.as_str())).cloned()),
        None => j.clone(),
    }
}

/// Replace every string by its name in `names`, if it has one.
fn renamed(j: &Json, names: &BTreeMap<String, String>) -> Json {
    match j {
        Json::Str(s) => names.get(s).unwrap_or(s).as_str().into(),
        Json::Array(all) => Json::Array(all.iter().map(|x| renamed(x, names)).collect()),
        Json::Object(all) => Json::obj(all.iter().map(|(k, v)| (k.clone(), renamed(v, names)))),
        other => other.clone(),
    }
}

/// `Owner.member#kind[n]` by `Owner.member#kind: text`.
fn number_free(j: &Json, names: &mut BTreeMap<String, String>, seen: &mut BTreeMap<String, usize>) {
    if let (Some(id), Some(body)) = (j.get("id").and_then(Json::as_str), j.get("text").and_then(Json::as_str)) {
        if let (Some((stem, _)), false) = (id.split_once('['), names.contains_key(id)) {
            let name = format!("{stem}: {body}");
            let n = seen.entry(name.clone()).or_default();
            *n += 1;
            names.insert(id.into(), if *n == 1 { name } else { format!("{name} ({n})") });
        }
    }
    match j {
        Json::Array(all) => all.iter().for_each(|x| number_free(x, names, seen)),
        Json::Object(all) => all.iter().for_each(|(_, x)| number_free(x, names, seen)),
        _ => {}
    }
}

impl Side {
    fn new(doc: &Json) -> Side {
        let mut names = BTreeMap::new();
        number_free(doc, &mut names, &mut BTreeMap::new());
        Side { doc: renamed(doc, &names), names }
    }

    fn table(&self, key: &str) -> &[Json] {
        self.doc.get("model").map(|m| items(m, key)).unwrap_or_default()
    }

    fn declarations(&self) -> Vec<Item> {
        let mut out = vec![];
        for (kind, table, id) in [
            ("scope", "owners", "path"),
            ("type", "types", "path"),
            ("relation", "relations", "path"),
            ("given", "givens", "path"),
            ("effect", "effects", "path"),
            ("claim", "claims", "id"),
        ] {
            out.extend(self.table(table).iter().filter(|j| text(j, "kind") != "file").map(|j| Item {
                kind,
                id: text(j, id).into(),
                json: except(j, &["file"]),
            }));
        }
        for j in self.table("actions") {
            // Policies are listed with the permissions, and the contract of a parent with the parent.
            let mut json = except(j, &["parent_contract"]);
            if let Some(c) = j.get("contract") {
                json.set("contract", except(c, &["policies"]));
            }
            out.push(Item { kind: "action", id: text(j, "path").into(), json });
        }
        let pair = |j: &Json| format!("{} without {}", text(j, "claim"), text(j, "without"));
        out.extend(self.table("checks").iter().map(|j| Item { kind: "check", id: pair(j), json: j.clone() }));
        for j in self.table("annotations") {
            let what = j.get("kind").map(Json::to_compact).unwrap_or_default();
            out.push(Item {
                kind: "annotation",
                id: format!("{} :: {what}", text(j, "target")),
                json: except(j, &["file"]),
            });
        }
        out
    }

    fn policies(&self) -> Vec<Item> {
        let own = self.table("policies").iter();
        let inner = self.table("actions").iter().filter_map(|m| m.get("contract")).flat_map(|c| items(c, "policies"));
        let mut out: Vec<Item> = vec![];
        for j in own.chain(inner) {
            let id = text(j, "id");
            if !out.iter().any(|i| i.id == id) {
                out.push(Item {
                    kind: if text(j, "kind") == "permits" { "grant" } else { "block" },
                    id: id.into(),
                    json: j.clone(),
                });
            }
        }
        out
    }

    fn selections(&self) -> Vec<Item> {
        let name = |j: &Json| match text(j, "scope") {
            "" => text(j, "role").to_string(),
            scope => format!("{} in {scope}", text(j, "role")),
        };
        self.table("roles").iter().map(|j| Item { kind: "role", id: name(j), json: j.clone() }).collect()
    }

    fn closures(&self) -> Vec<Item> {
        let all = [("inventory", "inventories"), ("seal", "seals")];
        all.into_iter()
            .flat_map(|(kind, table)| {
                self.table(table).iter().map(move |j| Item { kind, id: text(j, "id").into(), json: j.clone() })
            })
            .collect()
    }
}

// ---- Differences ----

fn section(title: &'static str, key: &'static str, old: &Side, new: &Side, of: &dyn Fn(&Side) -> Vec<Item>) -> Section {
    let (before, after) = (of(old), of(new));
    let find = |all: &[Item], i: &Item| all.iter().position(|j| j.kind == i.kind && j.id == i.id);
    let mut out = Section { title, key, added: vec![], removed: vec![], changed: vec![] };
    for i in &before {
        let Some(at) = find(&after, i) else { continue };
        let j = &after[at];
        if i.json == j.json {
            continue;
        }
        let keys = |j: &Json| j.as_object().unwrap_or_default().iter().map(|(k, _)| k.clone()).collect::<Vec<_>>();
        let mut all = keys(&i.json);
        all.extend(keys(&j.json).into_iter().filter(|k| i.json.get(k).is_none()));
        let get = |j: &Json, k: &str| j.get(k).cloned().unwrap_or(Json::Null);
        let members = all
            .into_iter()
            .map(|k| (k.clone(), get(&i.json, &k), get(&j.json, &k)))
            .filter(|(_, a, b)| a != b)
            .collect();
        out.changed.push(Change {
            kind: i.kind,
            id: i.id.clone(),
            members,
            before: i.json.clone(),
            after: j.json.clone(),
        });
    }
    let gone: Vec<bool> = before.iter().map(|i| find(&after, i).is_none()).collect();
    let fresh: Vec<bool> = after.iter().map(|i| find(&before, i).is_none()).collect();
    out.removed = before.into_iter().zip(gone).filter(|(_, g)| *g).map(|(i, _)| i).collect();
    out.added = after.into_iter().zip(fresh).filter(|(_, f)| *f).map(|(i, _)| i).collect();
    out
}

/// A value short enough for one line.
fn brief(j: &Json) -> Option<String> {
    match j {
        Json::Object(_) | Json::Array(_) => None,
        Json::Str(s) => Some(s.clone()),
        other => Some(other.to_compact()),
    }
}

impl Section {
    fn is_empty(&self) -> bool {
        self.added.is_empty() && self.removed.is_empty() && self.changed.is_empty()
    }

    fn text(&self, p: &mut Page) {
        p.heading(&self.title.to_uppercase());
        let shown = |i: &Item| {
            let body = text(&i.json, "text");
            let more = if body.is_empty() || i.id.contains(body) { String::new() } else { format!(": {body}") };
            format!("{} {}{more}", i.kind, i.id)
        };
        self.added.iter().for_each(|i| p.line(2, format!("+ {}", shown(i))));
        self.removed.iter().for_each(|i| p.line(2, format!("- {}", shown(i))));
        for c in &self.changed {
            p.line(2, format!("~ {} {}", c.kind, c.id));
            for (k, a, b) in &c.members {
                match (brief(a), brief(b)) {
                    (Some(a), Some(b)) => p.line(6, format!("{k}: {a} -> {b}")),
                    _ => p.line(6, format!("{k} differs")),
                }
            }
        }
    }

    fn json(&self) -> Json {
        let item = |i: &Item| {
            Json::obj([("kind", i.kind.into()), ("id", i.id.as_str().into()), ("declaration", i.json.clone())])
        };
        let change = |c: &Change| {
            let members = c.members.iter().map(|(k, a, b)| {
                Json::obj([("member", k.as_str().into()), ("before", a.clone()), ("after", b.clone())])
            });
            Json::obj([
                ("kind", c.kind.into()),
                ("id", c.id.as_str().into()),
                ("members", Json::Array(members.collect())),
            ])
        };
        Json::obj([
            ("added", Json::Array(self.added.iter().map(item).collect())),
            ("removed", Json::Array(self.removed.iter().map(item).collect())),
            ("changed", Json::Array(self.changed.iter().map(change).collect())),
        ])
    }

    /// Every changed declaration, in each version there is.
    fn touched(&self) -> impl Iterator<Item = (&str, &str, &Json)> {
        let whole = self.added.iter().chain(&self.removed).map(|i| (i.kind, i.id.as_str(), &i.json));
        whole.chain(
            self.changed.iter().flat_map(|c| [(c.kind, c.id.as_str(), &c.before), (c.kind, c.id.as_str(), &c.after)]),
        )
    }
}

/// What a grant contributes to in one design and not in the other: gained, lost.
struct Meaning {
    id: String,
    text: String,
    opens: (Vec<String>, Vec<String>),
    /// Destinations. Only for designs that both record them.
    covers: (Vec<String>, Vec<String>),
}

impl Meaning {
    fn json(&self) -> Json {
        let both = |x: &(Vec<String>, Vec<String>)| {
            Json::obj([("gained", super::strings(&x.0)), ("lost", super::strings(&x.1))])
        };
        let mut out = Json::obj([
            ("id", self.id.as_str().into()),
            ("text", self.text.as_str().into()),
            ("opens", both(&self.opens)),
        ]);
        if !self.covers.0.is_empty() || !self.covers.1.is_empty() {
            out.set("covers", both(&self.covers));
        }
        out
    }
}

impl Side {
    /// Designs say for each grant what it contributes to, unless they were saved before the access migration.
    fn records_meanings(&self) -> bool {
        self.policies().iter().filter(|i| i.kind == "grant").all(|i| i.json.get("opens").is_some())
    }

    /// Gates that a grant opens.
    fn opens(&self, grant: &Item) -> Names {
        if grant.json.get("opens").is_some() {
            return items(&grant.json, "opens").iter().filter_map(|x| x.as_str().map(String::from)).collect();
        }
        let lists = |j: &Json| items(j, "grants").iter().any(|x| x.as_str() == Some(&grant.id));
        let gates = items(&self.doc, "authority").iter().flat_map(|t| items(t, "gates"));
        gates.filter(|g| lists(g)).map(|g| text(g, "gate").to_string()).collect()
    }
}

/// Grants that both designs have, where they mean something else. A design without goals is no exception.
fn meanings(old: &Side, new: &Side) -> Vec<Meaning> {
    if !old.records_meanings() && !new.records_meanings() {
        return vec![];
    }
    let before = old.policies();
    let mut out = vec![];
    for i in new.policies().iter().filter(|i| i.kind == "grant") {
        let Some(was) = before.iter().find(|j| j.kind == i.kind && j.id == i.id) else { continue };
        let (then, now) = (old.opens(was), new.opens(i));
        let change = |a: &Names, b: &Names| -> (Vec<String>, Vec<String>) {
            (b.difference(a).cloned().collect(), a.difference(b).cloned().collect())
        };
        let recorded = i.json.get("covers").is_some() && was.json.get("covers").is_some();
        let both = |key: &str| {
            let names = |j: &Json| items(j, key).iter().filter_map(|x| x.as_str().map(String::from)).collect::<Names>();
            if recorded {
                change(&names(&was.json), &names(&i.json))
            } else {
                Default::default()
            }
        };
        let covers = both("covers");
        if then != now || !covers.0.is_empty() || !covers.1.is_empty() {
            out.push(Meaning {
                id: i.id.clone(),
                text: text(&i.json, "text").into(),
                opens: change(&then, &now),
                covers,
            });
        }
    }
    out
}

/// Changed answers for a verb and target that both designs have.
struct Effective {
    verb: String,
    target: String,
    gained: Vec<String>,
    lost: Vec<String>,
    changed: Vec<String>,
}

impl Effective {
    fn json(&self) -> Json {
        let list = |l: &[String]| super::strings(l);
        Json::obj([
            ("verb", self.verb.as_str().into()),
            ("target", self.target.as_str().into()),
            ("gained", list(&self.gained)),
            ("lost", list(&self.lost)),
            ("changed", list(&self.changed)),
        ])
    }
}

fn actor(j: &Json) -> String {
    match j {
        Json::Str(_) => "external actors".into(),
        _ if j.get("action").is_some() => text(j, "action").into(),
        _ => format!("unknown actions of {}", text(j, "unknown_actions_of")),
    }
}

fn effective(old: &Side, new: &Side) -> Vec<Effective> {
    let table = |s: &Side| -> BTreeMap<(String, String), BTreeMap<String, Json>> {
        let actors = |t: &Json| {
            items(t, "direct_actors")
                .iter()
                .map(|a| (a.get("actor").map(actor).unwrap_or_default(), except(a, &["actor"])))
                .collect()
        };
        items(&s.doc, "authority")
            .iter()
            .map(|t| ((text(t, "verb").into(), text(t, "target").into()), actors(t)))
            .collect()
    };
    let (before, after) = (table(old), table(new));
    let everyone =
        |t: &BTreeMap<_, BTreeMap<String, Json>>| t.values().flat_map(|a| a.keys().cloned()).collect::<Names>();
    let (then, today) = (everyone(&before), everyone(&after));
    let mut out = vec![];
    for ((verb, target), now) in &after {
        let Some(was) = before.get(&(verb.clone(), target.clone())) else { continue };
        // That a new actor may do what anyone may do is no news.
        let open = [was, now].iter().all(|t| t.contains_key("external actors"));
        let only = |a: &BTreeMap<String, Json>, b: &BTreeMap<String, Json>, known: &Names| {
            a.keys().filter(|k| !b.contains_key(*k) && (known.contains(*k) || !open)).cloned().collect::<Vec<_>>()
        };
        let changed = now
            .iter()
            .filter(|(k, v)| was.get(*k).is_some_and(|w| w != *v))
            .map(|(k, _)| k.clone())
            .collect::<Vec<_>>();
        let e = Effective {
            verb: verb.clone(),
            target: target.clone(),
            gained: only(now, was, &then),
            lost: only(was, now, &today),
            changed,
        };
        if !(e.gained.is_empty() && e.lost.is_empty() && e.changed.is_empty()) {
            out.push(e);
        }
    }
    out
}

// ---- Affected requirements ----

struct Affected {
    id: String,
    basis: Vec<&'static str>,
    through: Vec<String>,
}

/// Supports by claim, from a saved `pudding check --json`.
fn supports(check: &Json, old: &Side) -> Result<BTreeMap<String, Names>, String> {
    let claims =
        check.get("claims").and_then(Json::as_array).ok_or("its `check` is not a report of `pudding check --json`")?;
    let stable = |s: &str| old.names.get(s).cloned().unwrap_or_else(|| s.to_string());
    let used = |c: &Json| items(c, "supports").iter().filter_map(Json::as_str).map(stable).collect();
    Ok(claims.iter().map(|c| (stable(text(c, "id")), used(c))).collect())
}

/// Declarations by name, on either side.
struct Known {
    names: Names,
    types: Names,
}

/// Members that say where something is declared rather than what it is about.
const PLACES: &[&str] =
    &["owner", "scope", "issuer", "author", "parent", "declared_by", "lineage", "text", "id", "declaration", "slot"];

impl Known {
    fn new(sides: [&Side; 2]) -> Known {
        let paths = |tables: &[&str]| -> Names {
            sides
                .iter()
                .flat_map(|s| tables.iter().flat_map(|t| s.table(t)))
                .map(|j| text(j, "path").to_string())
                .collect()
        };
        Known { names: paths(&["relations", "givens", "effects", "actions", "slots"]), types: paths(&["types"]) }
    }

    /// Names that a value mentions. A type counts where its population matters, as `type T`.
    fn mentions(&self, j: &Json, out: &mut Names) {
        match j {
            Json::Str(s) if self.names.contains(s) => drop(out.insert(s.clone())),
            Json::Array(all) => all.iter().for_each(|x| self.mentions(x, out)),
            Json::Object(all) => {
                for (k, v) in all.iter().filter(|(k, _)| !PLACES.contains(&k.as_str())) {
                    let population = matches!(k.as_str(), "type" | "types" | "new" | "descendants_of" | "concrete");
                    let named = std::iter::once(v).chain(v.as_array().unwrap_or_default()).filter_map(Json::as_str);
                    if population {
                        out.extend(named.filter(|s| self.types.contains(*s)).map(|s| format!("type {s}")));
                    }
                    self.mentions(v, out);
                }
            }
            _ => {}
        }
    }

    /// What a changed declaration has a bearing on.
    fn of_change(&self, kind: &str, id: &str, j: &Json, sides: [&Side; 2]) -> Names {
        let mut out = Names::new();
        self.mentions(j, &mut out);
        if self.names.contains(id) {
            out.insert(id.into());
        }
        // Whoever joins or leaves a scope can act on what belongs to it.
        let scope = match kind {
            "scope" | "type" => Some(id),
            "seal" => j.get("kind").and_then(|k| k.get("actions_of")).and_then(Json::as_str),
            _ => None,
        };
        if let Some(scope) = scope {
            for s in sides {
                let own = s.table("relations").iter().chain(s.table("effects")).filter(|r| text(r, "owner") == scope);
                out.extend(own.map(|r| text(r, "path").to_string()));
            }
            if self.types.contains(scope) {
                out.insert(format!("type {scope}"));
            }
        }
        out
    }
}

fn affected(
    old: &Side,
    new: &Side,
    sections: &[Section],
    effective: &[Effective],
    report: Option<&BTreeMap<String, Names>>,
) -> Vec<Affected> {
    let sides = [old, new];
    let known = Known::new(sides);
    let (mut changed, mut ids) = (Names::new(), Names::new());
    for (kind, id, j) in sections.iter().flat_map(Section::touched) {
        ids.insert(id.into());
        changed.extend(known.of_change(kind, id, j, sides));
    }
    changed.extend(effective.iter().map(|e| {
        if e.verb == "creates" {
            format!("type {}", e.target)
        } else {
            e.target.clone()
        }
    }));
    // A changed clause of a method counts by its own id too.
    let clauses = |s: &Side| -> Names { s.names.values().cloned().collect() };
    let (was, is) = (clauses(old), clauses(new));
    ids.extend(was.symmetric_difference(&is).cloned());

    // Definitions, followed for the formula itself.
    let mut defined: BTreeMap<String, Names> = BTreeMap::new();
    for j in sides.iter().flat_map(|s| s.table("relations").iter().chain(s.table("givens"))) {
        known.mentions(j, defined.entry(text(j, "path").into()).or_default());
    }
    // What ties locations together: constraints, and methods with all they may write.
    let mut ties: Vec<Names> = vec![];
    for s in sides {
        for c in s.table("claims").iter().filter(|c| text(c, "kind") == "ensures") {
            let mut names = Names::new();
            known.mentions(c, &mut names);
            ties.push(names);
        }
        for m in s.table("actions") {
            let path = text(m, "path");
            let mut names = Names::from([path.to_string()]);
            m.get("contract").into_iter().for_each(|c| known.mentions(c, &mut names));
            let writes = items(&s.doc, "authority").iter().filter(|t| text(t, "verb") == "changes");
            let own = writes.filter(|t| {
                items(t, "direct_actors").iter().any(|a| {
                    a.get("actor").is_some_and(|a| text(a, "action") == path) && text(a, "inventory") != "never"
                })
            });
            names.extend(own.map(|t| text(t, "target").to_string()));
            ties.push(names);
        }
    }

    let claims = new.table("claims").iter().filter(|c| text(c, "kind") == "requires").map(|c| (text(c, "id"), c, None));
    let of = |m: &'_ Json| m.get("contract").map(|c| items(c, "requires").to_vec()).unwrap_or_default();
    let clauses: Vec<(Json, &str)> =
        new.table("actions").iter().flat_map(|m| of(m).into_iter().map(move |c| (c, text(m, "path")))).collect();
    let clauses = clauses.iter().map(|(c, method)| (text(c, "id"), c, Some(*method)));
    let mut out: Vec<Affected> = vec![];
    for (id, goal, method) in claims.chain(clauses) {
        if out.iter().any(|a| a.id == id) {
            continue;
        }
        let mut names = Names::new();
        known.mentions(goal, &mut names);
        names.extend(method.map(String::from));
        loop {
            let more: Names = names
                .iter()
                .filter_map(|n| defined.get(n))
                .flatten()
                .filter(|n| !names.contains(*n))
                .cloned()
                .collect();
            if more.is_empty() {
                break;
            }
            names.extend(more);
        }
        let mut a = Affected { id: id.into(), basis: vec![], through: vec![] };
        if ids.contains(id) {
            a.basis.push("changed itself");
        }
        let used: Vec<String> =
            report.and_then(|r| r.get(id)).into_iter().flatten().filter(|s| ids.contains(*s)).cloned().collect();
        if !used.is_empty() {
            a.basis.push("its proof used a changed declaration");
            a.through.extend(used);
        }
        let direct: Vec<String> = names.intersection(&changed).cloned().collect();
        if !direct.is_empty() {
            a.basis.push("its formula reaches a changed item");
            a.through.extend(direct);
        } else {
            loop {
                let before = names.len();
                ties.iter()
                    .filter(|t| !t.is_disjoint(&names))
                    .cloned()
                    .collect::<Vec<_>>()
                    .into_iter()
                    .for_each(|t| names.extend(t));
                if names.len() == before {
                    break;
                }
            }
            let far: Vec<String> = names.intersection(&changed).cloned().collect();
            if !far.is_empty() {
                a.basis.push("constraints or actions connect it to a changed item");
                a.through.extend(far);
            }
        }
        if !a.basis.is_empty() {
            out.push(a);
        }
    }
    out
}
