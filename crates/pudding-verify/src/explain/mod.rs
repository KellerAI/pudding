//! Questions about results: what a proof can do without, which declarations bear on a failure and
//! whether a history takes a certain route.
//!
//! Everything here asks [`verify`](crate::verify) or the history search again. No verdict is made
//! in this module.
//!
//! | Module | Contents |
//! | --- | --- |
//! | [`elements`] | What can be withdrawn, with kinds and positions |
//! | [`supports`] | Minimal supports of a claim |
//! | [`touch`] | Locations that a declaration speaks about |
//! | [`focus`] | Actors and locations in a counterexample |
//! | [`perform`] | Histories that take a given route |

pub mod elements;
pub mod focus;
pub mod perform;
pub mod supports;
pub mod touch;

pub use elements::{element_id, elements, explicit, Element, Sort};
pub use focus::{focus, mentioned, Focus};
pub use perform::{ability, Ability, Performed, Performer};
pub use supports::{proves, supports, Limits, Prober, Proves, Support, Supports};
pub use touch::Touch;
