//! Patterns of `:: requires evidence`, and annotation text.

use pudding_sema::core::EvidenceCheck;
use pudding_syntax::ast::{CheckKind, ValueKind};
use pudding_util::Json;

/// Whether supplied evidence has the form a requirement asks for. Positions match exactly: `*`
/// takes one argument, a final `...` any number, none included. A match says nothing about the
/// quality or the result of the check.
pub fn matches(pattern: &EvidenceCheck, supplied: &EvidenceCheck) -> bool {
    if pattern.kind != supplied.kind {
        return false;
    }
    let (fixed, open) = match pattern.args.split_last() {
        Some((ValueKind::Rest, fixed)) => (fixed, true),
        _ => (pattern.args.as_slice(), false),
    };
    let enough = if open { supplied.args.len() >= fixed.len() } else { supplied.args.len() == fixed.len() };
    enough
        && fixed.iter().zip(&supplied.args).all(|(p, s)| match p {
            ValueKind::Any => true,
            // Only valid last; anywhere else it matches nothing.
            ValueKind::Rest => false,
            p => p == s,
        })
}

/// Canonical source text of a check, as `pudding fmt` prints it.
pub fn check_text(c: &EvidenceCheck) -> String {
    let value = |v: &ValueKind| match v {
        ValueKind::String(s) => Json::from(s.as_str()).to_compact(),
        ValueKind::Number(n) => n.to_string(),
        ValueKind::Any => "*".into(),
        ValueKind::Rest => "...".into(),
    };
    let args: Vec<String> = c.args.iter().map(value).collect();
    format!("{}({})", kind_name(c.kind), args.join(", "))
}

pub fn kind_name(kind: CheckKind) -> &'static str {
    match kind {
        CheckKind::Shell => "shell",
        CheckKind::Citation => "citation",
    }
}

pub fn evidence_text(exhaustive: bool, c: &EvidenceCheck) -> String {
    format!(":: evidence {}{}", if exhaustive { "exhaustive " } else { "" }, check_text(c))
}

pub fn requirement_text(any_of: &[EvidenceCheck]) -> String {
    any_of.iter().map(check_text).collect::<Vec<_>>().join(" or ")
}

/// Arguments as strings. The kind of the check tells a line number from text.
pub fn argument_strings(c: &EvidenceCheck) -> Vec<String> {
    let value = |v: &ValueKind| match v {
        ValueKind::String(s) => s.clone(),
        ValueKind::Number(n) => n.to_string(),
        ValueKind::Any => "*".into(),
        ValueKind::Rest => "...".into(),
    };
    c.args.iter().map(value).collect()
}
