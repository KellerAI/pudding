//! What the two encodings have in common.
//!
//! An [`Encoding`] turns questions about worlds into terms: is this identity live, does this tuple
//! hold, does something hold for every live object. [`crate::unbounded::Unbounded`] answers with
//! uninterpreted sorts and guarded quantifiers, [`crate::bounded::Bounded`] with one Boolean per
//! identity slot and tuple. The [translator](crate::translate) only talks to this trait. An
//! encoding builds terms and never touches a solver; a [`Session`](crate::session::Session)
//! declares whatever symbols the asserted terms use.

use crate::layout::{Class, Layout};
use pudding_sema::core::*;
use pudding_smt::{Quantifier as Q, Term, Var};
use pudding_util::Span;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

/// One copy of the mutable part of the state. Any number can coexist; stable relations are shared.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct World(pub u32);

/// One identity of a finite domain, or an enum value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Elem {
    /// A finite participant has index 0.
    Object(Class, u32),
    Variant(TypeId, usize),
}

/// Since when an object is known to be live, so that repeated guards can be left out.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Live {
    Always,
    /// In this world and all later ones.
    From(World),
    Unknown,
}

#[derive(Clone, Debug)]
pub(crate) enum Rep {
    /// U: a term, meaningful when `defined` holds.
    Term { term: Term, defined: Term },
    /// B: the element whose condition holds; at most one does. None means undefined.
    Choice(Vec<(Term, Elem)>),
}

/// An object, participant or enum value. Everything read from an undefined one is false.
#[derive(Clone, Debug)]
pub struct Obj {
    pub(crate) rep: Rep,
    pub(crate) live: Live,
}

/// A set of objects, participants or enum values.
#[derive(Clone, Debug)]
pub enum Set {
    /// U: membership as a formula over one variable.
    Lambda(Var, Term),
    /// B
    Table(Vec<(Elem, Term)>),
}

/// What a quantifier ranges over.
#[derive(Clone, Debug)]
pub enum Domain {
    Type(Ty),
    /// Part of the family of a type.
    Classes(TypeId, Vec<Class>),
}

/// A closed background fact, with the premise it depends on, if any.
#[derive(Clone, Debug)]
pub struct Axiom {
    pub selector: Option<String>,
    pub term: Term,
}

/// Why a formula has no translation here.
#[derive(Clone, Debug, PartialEq)]
pub enum Blocked {
    /// The construct needs steps, occurrences or histories, which the environment does not supply.
    Construct { word: &'static str, span: Span },
    /// It reads the binding of a singular `given` that has not been established.
    Given(GivenId),
    /// Evaluation only: it depends on a singular `given` where there is not exactly one match.
    NoMatch(GivenId),
    /// Evaluation only: it depends on a fact that never changes and whose value is left open.
    Open(RelId),
    /// Evaluation only: it depends on whether a finite family has undeclared participants.
    Others(TypeId),
    /// Written out, it is too large. In a bounded search, the number of objects per type.
    Large(Option<u32>),
    /// A defect in the verifier: the formula or its environment is not what was expected.
    Internal(String),
}

impl Blocked {
    /// The formula has no value here, as opposed to one that cannot be computed. A formula around it
    /// can have a value all the same, if that would be the same for either value.
    pub fn is_undefined(&self) -> bool {
        matches!(self, Blocked::NoMatch(_) | Blocked::Open(_) | Blocked::Others(_))
    }
}

pub type Res<T> = Result<T, Blocked>;
/// Rows of one relation in one world.
const MOST_ROWS: u64 = 50_000;

/// Tables with columns of these sizes have to be possible.
pub(crate) fn check_rows(sizes: impl IntoIterator<Item = usize>) {
    let rows = sizes.into_iter().fold(1u64, |n, size| n.saturating_mul(size as u64));
    if rows > MOST_ROWS {
        crate::shield::too_large(&format!("one relation has {rows} rows, and at most {MOST_ROWS} are possible"));
    }
}

/// Every row with one element of each column.
pub(crate) fn rows(columns: &[Vec<Elem>]) -> Vec<Vec<Elem>> {
    check_rows(columns.iter().map(Vec::len));
    let mut rows: Vec<Vec<Elem>> = vec![vec![]];
    for column in columns {
        rows = rows.iter().flat_map(|row| column.iter().map(|x| [row.clone(), vec![*x]].concat())).collect();
    }
    rows
}

/// The body of a quantifier, set or choice, called with elements of the domain.
pub type Body<'b> = &'b mut dyn FnMut(Obj) -> Res<Term>;

pub trait Encoding {
    fn layout(&self) -> Layout<'_>;
    fn worlds(&self) -> &Worlds;

    /// Facts that hold independently of any world.
    fn background(&self) -> Vec<Axiom>;
    /// Facts about one world copy: its population extends that of the prior world, seals hold.
    /// Assert them for every copy in use.
    fn world_axioms(&self, w: World) -> Vec<Axiom>;

    /// `for all` or `exists` over what is live in `w`.
    fn each(&self, q: Q, domain: &Domain, w: World, body: Body) -> Res<Term>;
    /// Exactly one.
    fn unique(&self, domain: &Domain, w: World, body: Body) -> Res<Term>;
    /// The one element that satisfies `body`. `name` identifies the selection (with `at`, its
    /// argument) so that repeated uses agree. U returns an unconstrained function symbol: assert
    /// that it is a match, or leave it arbitrary. B returns the actual match, undefined unless
    /// there is exactly one.
    fn choose(&self, name: &str, at: Option<&Obj>, domain: &Domain, w: World, body: Body) -> Res<Obj>;
    fn collect(&self, domain: &Domain, w: World, body: Body) -> Res<Set>;

    fn live(&self, w: World, x: &Obj) -> Term;
    fn in_classes(&self, x: &Obj, classes: &[Class]) -> Term;
    fn same(&self, a: &Obj, b: &Obj) -> Term;
    fn member(&self, set: &Set, x: &Obj) -> Term;
    fn same_set(&self, a: &Set, b: &Set) -> Term;
    /// The stored value of a relation, whatever its definition says. No liveness check.
    fn tuple(&self, r: RelId, w: World, args: &[Obj]) -> Term;

    /// A fixed element: a participant, an enum value, or a named ordinary object. Assert
    /// [`Encoding::identify`] for named objects.
    fn element(&self, e: Elem) -> Obj;
    /// These elements are distinct and of the class they say.
    fn identify(&self, elems: &[Elem]) -> Vec<Term>;
    /// An arbitrary element of a type, live in `w`, with the constraint that says so.
    fn constant(&self, name: &str, ty: &Ty, w: World) -> (Obj, Term);
    /// An arbitrary set of things live in `w`, with its constraint.
    fn set_constant(&self, name: &str, elem: &Ty, w: World) -> (Set, Term);

    fn world(&self, name: &str, prior: Option<World>) -> World {
        self.worlds().add(name, prior, None)
    }
    /// A world that agrees with `prior` except where `change` says otherwise.
    fn changed(&self, name: &str, prior: World, change: Change) -> World {
        self.worlds().add(name, Some(prior), Some(change))
    }
    /// An undefined object: everything read from it is false.
    fn nothing(&self, ty: &Ty) -> Obj;
}

/// `r` has the same value in `a` and in the later world `b` on every tuple live in `a`, except
/// where `except` holds.
pub fn unchanged(enc: &dyn Encoding, r: RelId, a: World, b: World, except: &dyn Fn(&[Obj]) -> Term) -> Res<Term> {
    each_tuple(enc, r, a, &mut |args| {
        let same = Term::iff(enc.tuple(r, a, args), enc.tuple(r, b, args));
        Ok(Term::or([except(args), same]))
    })
}

/// `body` holds for every tuple of live arguments of a relation.
pub fn each_tuple(enc: &dyn Encoding, r: RelId, w: World, body: &mut dyn FnMut(&[Obj]) -> Res<Term>) -> Res<Term> {
    fn go(
        enc: &dyn Encoding,
        tys: &[Ty],
        w: World,
        args: &mut Vec<Obj>,
        body: &mut dyn FnMut(&[Obj]) -> Res<Term>,
    ) -> Res<Term> {
        let Some((ty, rest)) = tys.split_first() else { return body(args) };
        enc.each(Q::Forall, &Domain::Type(ty.clone()), w, &mut |x| {
            args.push(x);
            let t = go(enc, rest, w, args, body);
            args.pop();
            t
        })
    }
    go(enc, &enc.layout().m.relation(r).params, w, &mut vec![], body)
}

/// Who may be live in a changed world besides those who were.
#[derive(Clone, Debug)]
pub enum Born {
    Nobody,
    /// Exactly this object. Assert that it was not live and what it is. U only.
    One(Obj),
    /// Any number, each of a listed class and, where one is given, that object. B ignores the list
    /// and leaves the restriction to the caller.
    Some(Vec<(Class, Option<Obj>)>),
}

/// Tuples that may have any value: those that agree with one of the rows. `None` fits all.
pub type Rows = Vec<Vec<Option<Obj>>>;

/// What may be different in a world, compared with the one before. Everything else is the same by
/// definition, without axioms.
///
/// On tuples that mention a newcomer U follows the rule for initial rows: a newcomer's own rows
/// are free, a mutable row of an older receiver is false unless it is listed. In B every value of
/// a listed relation is free, and restrictions are up to the caller. A stable relation is shared
/// by all worlds unless B lists it.
#[derive(Clone, Debug)]
pub struct Change {
    pub born: Born,
    pub rows: BTreeMap<RelId, Rows>,
    /// State that the model does not mention may be different, too. An undeclared descendant can
    /// realize an abstract relation by a definition over such state, or over anything else that
    /// changes, so U leaves these tuples open. See [`Layout::is_left_open`]. In B such a descendant
    /// stores its relation, which is one of the things that it may do.
    pub unseen: bool,
}

#[derive(Debug)]
struct Entry {
    name: String,
    prior: Option<World>,
    change: Option<Rc<Change>>,
}

/// The world copies of an encoding.
#[derive(Default)]
pub struct Worlds(RefCell<Vec<Entry>>);

impl Worlds {
    pub fn add(&self, name: &str, prior: Option<World>, change: Option<Change>) -> World {
        let mut all = self.0.borrow_mut();
        assert!(all.iter().all(|e| e.name != name), "two worlds named {name}");
        all.push(Entry { name: name.into(), prior, change: change.map(Rc::new) });
        World(all.len() as u32 - 1)
    }
    pub fn count(&self) -> usize {
        self.0.borrow().len()
    }
    pub fn prior(&self, w: World) -> Option<World> {
        self.0.borrow()[w.0 as usize].prior
    }
    /// For a world given by its difference: the world before it and the difference.
    pub(crate) fn change(&self, w: World) -> Option<(World, Rc<Change>)> {
        let all = self.0.borrow();
        let e = &all[w.0 as usize];
        Some((e.prior?, e.change.clone()?))
    }
    /// The world whose symbols say who is live in `w`, when nobody was born in between.
    pub(crate) fn population(&self, mut w: World) -> World {
        while let Some((prior, c)) = self.change(w) {
            if !matches!(c.born, Born::Nobody) {
                break;
            }
            w = prior;
        }
        w
    }
    /// The name of a symbol in one world.
    pub fn at(&self, symbol: &str, w: World) -> String {
        format!("{symbol}@{}", self.0.borrow()[w.0 as usize].name)
    }
    /// `a` is `b` or comes before it.
    pub fn precedes(&self, a: World, b: World) -> bool {
        let mut at = Some(b);
        while let Some(w) = at {
            if w == a {
                return true;
            }
            at = self.prior(w);
        }
        false
    }
    pub(crate) fn known_live(&self, live: Live, w: World) -> bool {
        match live {
            Live::Always => true,
            Live::From(since) => self.precedes(since, w),
            Live::Unknown => false,
        }
    }
}
