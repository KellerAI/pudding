//! SMT-LIB symbol spelling: an injective map from arbitrary names to symbols Z3 accepts.

/// Names Z3 treats as syntax or built-in operators even when quoted, so a user symbol
/// spelled this way would be rejected or, worse, silently mean the built-in.
const RESERVED: &[&str] = &[
    // syntax
    "!",
    "_",
    "as",
    "exists",
    "forall",
    "lambda",
    "let",
    "match",
    "par",
    "root-obj",
    // core theory and Z3's aliases for it
    "=",
    "=>",
    "and",
    "distinct",
    "false",
    "if",
    "iff",
    "implies",
    "is",
    "ite",
    "not",
    "or",
    "true",
    "xor",
    // built-in sorts
    "Array",
    "BitVec",
    "Bool",
    "Float128",
    "Float16",
    "Float32",
    "Float64",
    "FloatingPoint",
    "Int",
    "List",
    "Proof",
    "Real",
    "RegEx",
    "RegLan",
    "RoundingMode",
    "Seq",
    "Set",
    "String",
    "StringSequence",
    "Unicode",
    "bv",
];

/// Marks an escaped name. Names that already start with it are escaped too, which keeps
/// the map injective.
const ESCAPE: &str = "esc%";

/// The SMT-LIB spelling of `name`: bare when possible, `|quoted|` when needed, and
/// percent-escaped when quoting cannot express it.
pub fn encode(name: &str) -> String {
    let unquotable = |c: char| matches!(c, '|' | '\\') || c.is_control();
    if name.is_empty() || RESERVED.contains(&name) || name.starts_with(ESCAPE) || name.contains(unquotable) {
        let mut out = format!("|{ESCAPE}");
        for c in name.chars() {
            if c == '%' || unquotable(c) {
                out.push_str(&format!("%{:x};", c as u32));
            } else {
                out.push(c);
            }
        }
        out.push('|');
        out
    } else if is_simple(name) {
        name.to_string()
    } else {
        format!("|{name}|")
    }
}

/// Inverse of [`encode`], given a symbol with any `|` quotes already removed.
pub fn decode(symbol: &str) -> String {
    let Some(mut rest) = symbol.strip_prefix(ESCAPE) else { return symbol.to_string() };
    let mut out = String::new();
    while let Some(i) = rest.find('%') {
        let code = rest[i + 1..].split_once(';').and_then(|(hex, tail)| {
            let c = u32::from_str_radix(hex, 16).ok().and_then(char::from_u32)?;
            Some((c, tail))
        });
        // Not something `encode` produced: leave it as it is.
        let Some((c, tail)) = code else { return symbol.to_string() };
        out.push_str(&rest[..i]);
        out.push(c);
        rest = tail;
    }
    out + rest
}

fn is_simple(name: &str) -> bool {
    !name.starts_with(|c: char| c.is_ascii_digit())
        && name.chars().all(|c| c.is_ascii_alphanumeric() || "~!@$%^&*_-+=<>.?/".contains(c))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn spelling() {
        for (name, want) in [
            ("ownedBy", "ownedBy"),
            ("Job!val!0", "Job!val!0"),
            ("Job.owner#ensures[1]", "|Job.owner#ensures[1]|"),
            ("a b", "|a b|"),
            ("1x", "|1x|"),
            ("é", "|é|"),
            ("", "|esc%|"),
            ("and", "|esc%and|"),
            ("a|b\\%", "|esc%a%7c;b%5c;%25;|"),
            ("esc%and", "|esc%esc%25;and|"),
        ] {
            assert_eq!(encode(name), want);
            assert_eq!(decode(want.trim_matches('|')), name);
        }
    }
}
