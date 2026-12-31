//! TOML files, such as test expectations, read into [`Json`] by the `toml` crate.
//!
//! JSON has no dates and no infinite numbers, so both are errors. Members of a table are sorted
//! by key; arrays keep their order.

use crate::json::{Json, JsonError};
use toml::de::{DeTable, DeValue};
use toml::Spanned;

/// Parse `src` into a `Json::Object`.
pub fn parse(src: &str) -> Result<Json, JsonError> {
    let root = DeTable::parse(src).map_err(|e| JsonError::at(src, e.span().map_or(0, |s| s.start), e.message()))?;
    table(src, root.get_ref())
}

fn table(src: &str, members: &DeTable) -> Result<Json, JsonError> {
    let member =
        |(k, v): (&Spanned<_>, &Spanned<_>)| Ok((String::from(AsRef::<str>::as_ref(k.get_ref())), value(src, v)?));
    members.iter().map(member).collect::<Result<_, _>>().map(Json::Object)
}

fn value(src: &str, v: &Spanned<DeValue>) -> Result<Json, JsonError> {
    let unsupported = |what: &str| JsonError::at(src, v.span().start, format!("{what} is not supported"));
    match v.get_ref() {
        DeValue::String(s) => Ok(Json::from(&**s)),
        DeValue::Boolean(b) => Ok(Json::Bool(*b)),
        DeValue::Integer(i) => i64::from_str_radix(i.as_str(), i.radix())
            .map(Json::Int)
            .map_err(|_| unsupported("an integer beyond 64 bits")),
        DeValue::Float(f) => match f.as_str().parse::<f64>() {
            Ok(n) if n.is_finite() => Ok(Json::Number(n)),
            _ => Err(unsupported("a number that is not finite")),
        },
        DeValue::Datetime(_) => Err(unsupported("a date or time")),
        DeValue::Array(items) => items.iter().map(|v| value(src, v)).collect::<Result<_, _>>().map(Json::Array),
        DeValue::Table(t) => table(src, t),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ok(s: &str) -> String {
        parse(s).unwrap_or_else(|e| panic!("{s:?}: {e}")).to_compact()
    }
    fn err(s: &str) -> JsonError {
        match parse(s) {
            Ok(v) => panic!("{s:?} parsed as {v}"),
            Err(e) => e,
        }
    }

    #[test]
    fn expectation_file() {
        let src = r##"
# expectations
file = "examples/a.pud"   # trailing
exit = 1
strict = true
tags = ["x", "y#z"]

[limits]
scope = -3
"odd key" = false

[[goal]]
id = "Job.owner#ensures[1]"
codes = [
  "E0001", # first
  "E0002",
]
[[goal]]
id = "b\t\u00e9"
codes = []
"##;
        assert_eq!(
            ok(src),
            concat!(
                r#"{"exit":1,"file":"examples/a.pud","#,
                r#""goal":[{"codes":["E0001","E0002"],"id":"Job.owner#ensures[1]"},{"codes":[],"id":"b\té"}],"#,
                r#""limits":{"odd key":false,"scope":-3},"strict":true,"tags":["x","y#z"]}"#
            )
        );
    }

    #[test]
    fn numbers() {
        assert_eq!(ok("a = +7\nb = 0\nc = 0x1f\nd = 1_000\ne = -1.5"), r#"{"a":7,"b":0,"c":31,"d":1000,"e":-1.5}"#);
        assert_eq!(ok("a = -9223372036854775808"), r#"{"a":-9223372036854775808}"#);
    }

    #[test]
    fn values_without_a_json_form() {
        for (s, want) in [
            ("a = 2020-01-01", "a date or time"),
            ("a = inf", "not finite"),
            ("a = nan", "not finite"),
            ("a = 99999999999999999999", "64 bits"),
        ] {
            let e = err(&format!("x = 1\n{s}"));
            assert!(e.message.contains(want), "{s:?}: {e}");
            assert_eq!((e.line, e.column), (2, 5), "{s:?}");
        }
    }

    /// Malformed text and repeated names are errors of the crate, with a position.
    #[test]
    fn positions() {
        let e = err("x = 1\n  y = ?\n");
        assert_eq!((e.line, e.column), (2, 7));
        assert_eq!(err("a = 1\na = 2").line, 2);
        assert_eq!(err("[a]\n[a]").line, 2);
    }
}
