//! S-expression reader for solver output.

use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SExpr {
    /// A symbol, numeral or keyword, with `|` quotes removed.
    Atom(String),
    /// A string literal, with `""` unescaped.
    Str(String),
    List(Vec<SExpr>),
}

impl SExpr {
    /// Read every expression in `src`. `;` comments are skipped.
    pub fn parse_all(src: &str) -> Result<Vec<SExpr>, String> {
        // An explicit stack: solver output may nest deeply.
        let mut stack: Vec<Vec<SExpr>> = vec![Vec::new()];
        let mut rest = src;
        while let Some(c) = rest.chars().next() {
            let mut used = c.len_utf8();
            let mut push = |e| stack.last_mut().expect("the outermost level is never popped").push(e);
            match c {
                c if c.is_whitespace() => {}
                ';' => used = rest.find('\n').unwrap_or(rest.len()),
                '(' => stack.push(Vec::new()),
                ')' => {
                    let done = stack.pop().unwrap_or_default();
                    let Some(outer) = stack.last_mut() else { return Err("unbalanced `)`".to_string()) };
                    outer.push(SExpr::List(done));
                }
                '|' => {
                    let end = rest[1..].find('|').ok_or("unterminated quoted symbol")?;
                    push(SExpr::Atom(rest[1..=end].to_string()));
                    used = end + 2;
                }
                '"' => {
                    let mut text = String::new();
                    loop {
                        let end = rest[used..].find('"').ok_or("unterminated string")?;
                        text.push_str(&rest[used..used + end]);
                        used += end + 1;
                        if !rest[used..].starts_with('"') {
                            break;
                        }
                        text.push('"');
                        used += 1;
                    }
                    push(SExpr::Str(text));
                }
                _ => {
                    used = rest.find(|c: char| c.is_whitespace() || "();\"|".contains(c)).unwrap_or(rest.len());
                    push(SExpr::Atom(rest[..used].to_string()));
                }
            }
            rest = &rest[used..];
        }
        if stack.len() > 1 {
            return Err("unbalanced `(`".to_string());
        }
        Ok(stack.pop().unwrap_or_default())
    }

    pub fn as_atom(&self) -> Option<&str> {
        match self {
            SExpr::Atom(a) => Some(a),
            _ => None,
        }
    }

    pub fn as_list(&self) -> Option<&[SExpr]> {
        match self {
            SExpr::List(l) => Some(l),
            _ => None,
        }
    }

    /// The message when this is `(error "message")`.
    pub fn as_error(&self) -> Option<&str> {
        match self.as_list()? {
            [SExpr::Atom(head), SExpr::Str(message)] if head == "error" => Some(message),
            _ => None,
        }
    }
}

/// For messages; symbols are printed without their quotes.
impl fmt::Display for SExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SExpr::Atom(a) => f.write_str(a),
            SExpr::Str(s) => write!(f, "\"{}\"", s.replace('"', "\"\"")),
            SExpr::List(items) => {
                f.write_str("(")?;
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        f.write_str(" ")?;
                    }
                    item.fmt(f)?;
                }
                f.write_str(")")
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_solver_output() {
        let got = SExpr::parse_all("sat ; note )\n((a |x (y|)\n (|| \"q\"\"z\"))(error \"line 1\n\")").unwrap();
        assert_eq!(got.len(), 3);
        assert_eq!(got[0].as_atom(), Some("sat"));
        assert_eq!(got[1].to_string(), "((a x (y) ( \"q\"\"z\"))");
        assert_eq!(got[1].as_list().unwrap()[0].as_list().unwrap()[1].as_atom(), Some("x (y"));
        assert_eq!(got[2].as_error(), Some("line 1\n"));
        assert_eq!(SExpr::parse_all(" \n").unwrap(), vec![]);
        assert_eq!(SExpr::parse_all("a|b|c").unwrap().len(), 3);
    }

    #[test]
    fn rejects_malformed() {
        for s in ["(", ")", "(a))", "\"x", "|x", "\"x\"\""] {
            assert!(SExpr::parse_all(s).is_err(), "{s}");
        }
    }

    #[test]
    fn deep_nesting_does_not_overflow_the_reader() {
        let n = 5_000;
        assert_eq!(SExpr::parse_all(&("(".repeat(n) + &")".repeat(n))).unwrap().len(), 1);
    }
}
