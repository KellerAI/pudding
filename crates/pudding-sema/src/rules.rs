//! Which rules a model is read under.

/// What the rules of this version mean, for whatever is to hold under the same meaning only. Every receipt
/// is bound to it. Two builds can read one source differently, so the revision is named. To be raised with
/// every change to what is admitted, what can change, or how it is evaluated.
pub const SEMANTICS: &str = "semantics 2026-12-31.4";
