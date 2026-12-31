//! JSON values, a strict RFC 8259 parser, and compact and pretty writers.
//! `tests/json_oracle.rs` compares it with `serde_json`.
//!
//! Integers that fit `i64` are kept exactly as [`Json::Int`]; every other number is a
//! [`Json::Number`]. Objects keep insertion order. The parser rejects duplicate keys.

use std::fmt;

/// Deepest nesting of arrays and objects the parser accepts.
pub const MAX_DEPTH: usize = 256;

#[derive(Clone, Debug, PartialEq)]
pub enum Json {
    Null,
    Bool(bool),
    /// A number written without fraction or exponent that fits `i64`.
    Int(i64),
    /// Any other number. Always finite when it comes from the parser.
    Number(f64),
    Str(String),
    Array(Vec<Json>),
    Object(Vec<(String, Json)>),
}

/// A parse error. `line` and `column` are one-based; `column` counts bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JsonError {
    pub offset: usize,
    pub line: usize,
    pub column: usize,
    pub message: String,
}

impl JsonError {
    pub(crate) fn at(src: &str, offset: usize, message: impl Into<String>) -> JsonError {
        let before = &src.as_bytes()[..offset.min(src.len())];
        let line = before.iter().filter(|b| **b == b'\n').count() + 1;
        let start = before.iter().rposition(|b| *b == b'\n').map_or(0, |i| i + 1);
        JsonError { offset, line, column: before.len() - start + 1, message: message.into() }
    }
}

impl fmt::Display for JsonError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}: {}", self.line, self.column, self.message)
    }
}

impl std::error::Error for JsonError {}

impl Json {
    /// Parse one JSON document; anything but whitespace after it is an error.
    pub fn parse(src: &str) -> Result<Json, JsonError> {
        let mut p = Parser { src, bytes: src.as_bytes(), pos: 0 };
        p.skip_ws();
        let v = p.value(0)?;
        p.skip_ws();
        if p.pos < p.bytes.len() {
            return Err(p.err("unexpected text after the JSON value"));
        }
        Ok(v)
    }

    /// Build an object: `Json::obj([("a", 1.into()), ("b", "x".into())])`.
    pub fn obj<K: Into<String>>(items: impl IntoIterator<Item = (K, Json)>) -> Json {
        Json::Object(items.into_iter().map(|(k, v)| (k.into(), v)).collect())
    }

    /// Build an array from anything convertible to `Json`.
    pub fn arr<T: Into<Json>>(items: impl IntoIterator<Item = T>) -> Json {
        Json::Array(items.into_iter().map(Into::into).collect())
    }

    /// Set `key` in an object, replacing an existing value in place.
    ///
    /// # Panics
    /// If `self` is not an object.
    pub fn set(&mut self, key: impl Into<String>, value: impl Into<Json>) {
        let Json::Object(items) = self else { panic!("Json::set on a {}", self.type_name()) };
        let (key, value) = (key.into(), value.into());
        match items.iter_mut().find(|(k, _)| *k == key) {
            Some(slot) => slot.1 = value,
            None => items.push((key, value)),
        }
    }

    /// Member of an object; `None` for a missing key or a non-object.
    pub fn get(&self, key: &str) -> Option<&Json> {
        self.as_object()?.iter().find(|(k, _)| k == key).map(|(_, v)| v)
    }

    /// Element of an array; `None` when out of range or not an array.
    pub fn at(&self, index: usize) -> Option<&Json> {
        self.as_array()?.get(index)
    }

    pub fn is_null(&self) -> bool {
        matches!(self, Json::Null)
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Json::Bool(b) => Some(*b),
            _ => None,
        }
    }

    /// Exact integers only; `1.0` is not an integer here.
    pub fn as_i64(&self) -> Option<i64> {
        match self {
            Json::Int(i) => Some(*i),
            _ => None,
        }
    }

    /// Any number, rounding large integers.
    pub fn as_f64(&self) -> Option<f64> {
        match self {
            Json::Int(i) => Some(*i as f64),
            Json::Number(n) => Some(*n),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Json::Str(s) => Some(s),
            _ => None,
        }
    }

    pub fn as_array(&self) -> Option<&[Json]> {
        match self {
            Json::Array(a) => Some(a),
            _ => None,
        }
    }

    pub fn as_object(&self) -> Option<&[(String, Json)]> {
        match self {
            Json::Object(o) => Some(o),
            _ => None,
        }
    }

    /// `"null"`, `"boolean"`, `"number"`, `"string"`, `"array"` or `"object"`, for messages.
    pub fn type_name(&self) -> &'static str {
        match self {
            Json::Null => "null",
            Json::Bool(_) => "boolean",
            Json::Int(_) | Json::Number(_) => "number",
            Json::Str(_) => "string",
            Json::Array(_) => "array",
            Json::Object(_) => "object",
        }
    }

    /// No insignificant whitespace.
    pub fn to_compact(&self) -> String {
        let mut out = String::new();
        self.write(&mut out, None);
        out
    }

    /// Two-space indentation, `\n` line ends, no trailing newline.
    pub fn to_pretty(&self) -> String {
        let mut out = String::new();
        self.write(&mut out, Some(0));
        out
    }

    fn write(&self, out: &mut String, indent: Option<usize>) {
        match self {
            Json::Null => out.push_str("null"),
            Json::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            Json::Int(i) => out.push_str(&i.to_string()),
            // `{:?}` is the shortest text that reads back equal and always marks a float.
            Json::Number(n) if n.is_finite() => out.push_str(&format!("{n:?}")),
            // JSON has no spelling for these.
            Json::Number(_) => out.push_str("null"),
            Json::Str(s) => write_string(out, s),
            Json::Array(items) => write_seq(out, indent, '[', ']', items, |out, v, i| v.write(out, i)),
            Json::Object(items) => write_seq(out, indent, '{', '}', items, |out, (k, v), i| {
                write_string(out, k);
                out.push_str(if i.is_some() { ": " } else { ":" });
                v.write(out, i);
            }),
        }
    }
}

fn write_seq<T>(
    out: &mut String,
    indent: Option<usize>,
    open: char,
    close: char,
    items: &[T],
    mut each: impl FnMut(&mut String, &T, Option<usize>),
) {
    out.push(open);
    let inner = indent.map(|n| n + 1);
    for (n, item) in items.iter().enumerate() {
        if n > 0 {
            out.push(',');
        }
        newline(out, inner);
        each(out, item, inner);
    }
    if !items.is_empty() {
        newline(out, indent);
    }
    out.push(close);
}

fn newline(out: &mut String, indent: Option<usize>) {
    if let Some(n) = indent {
        out.push('\n');
        out.extend(std::iter::repeat_n("  ", n));
    }
}

fn write_string(out: &mut String, s: &str) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
}

/// Compact form.
impl fmt::Display for Json {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_compact())
    }
}

impl From<bool> for Json {
    fn from(v: bool) -> Json {
        Json::Bool(v)
    }
}
impl From<i64> for Json {
    fn from(v: i64) -> Json {
        Json::Int(v)
    }
}
impl From<i32> for Json {
    fn from(v: i32) -> Json {
        Json::Int(v.into())
    }
}
impl From<u32> for Json {
    fn from(v: u32) -> Json {
        Json::Int(v.into())
    }
}
/// Exact up to `i64::MAX`, rounded to a float beyond it.
impl From<usize> for Json {
    fn from(v: usize) -> Json {
        i64::try_from(v).map_or(Json::Number(v as f64), Json::Int)
    }
}
impl From<f64> for Json {
    fn from(v: f64) -> Json {
        Json::Number(v)
    }
}
impl From<&str> for Json {
    fn from(v: &str) -> Json {
        Json::Str(v.to_string())
    }
}
impl From<String> for Json {
    fn from(v: String) -> Json {
        Json::Str(v)
    }
}
impl<T: Into<Json>> From<Vec<T>> for Json {
    fn from(v: Vec<T>) -> Json {
        Json::arr(v)
    }
}
/// `None` becomes `null`.
impl<T: Into<Json>> From<Option<T>> for Json {
    fn from(v: Option<T>) -> Json {
        v.map_or(Json::Null, Into::into)
    }
}

struct Parser<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
}

impl Parser<'_> {
    fn err(&self, message: impl Into<String>) -> JsonError {
        self.err_at(self.pos, message)
    }

    fn err_at(&self, offset: usize, message: impl Into<String>) -> JsonError {
        JsonError::at(self.src, offset, message)
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn skip_ws(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\n' | b'\r')) {
            self.pos += 1;
        }
    }

    /// Describe what is at the cursor, for "expected X, found Y".
    fn found(&self) -> String {
        match self.src.get(self.pos..).and_then(|s| s.chars().next()) {
            Some(c) => format!("{c:?}"),
            None => "end of input".to_string(),
        }
    }

    fn value(&mut self, depth: usize) -> Result<Json, JsonError> {
        match self.peek() {
            Some(b'n') => self.word("null", Json::Null),
            Some(b't') => self.word("true", Json::Bool(true)),
            Some(b'f') => self.word("false", Json::Bool(false)),
            Some(b'"') => Ok(Json::Str(self.string()?)),
            Some(b'-' | b'0'..=b'9') => self.number(),
            Some(b'[' | b'{') if depth >= MAX_DEPTH => Err(self.err(format!("nesting deeper than {MAX_DEPTH} levels"))),
            Some(b'[') => self.array(depth + 1),
            Some(b'{') => self.object(depth + 1),
            _ => Err(self.err(format!("expected a JSON value, found {}", self.found()))),
        }
    }

    fn word(&mut self, word: &str, value: Json) -> Result<Json, JsonError> {
        if self.bytes[self.pos..].starts_with(word.as_bytes()) {
            self.pos += word.len();
            Ok(value)
        } else {
            Err(self.err(format!("expected `{word}`")))
        }
    }

    fn array(&mut self, depth: usize) -> Result<Json, JsonError> {
        self.pos += 1;
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(Json::Array(items));
        }
        loop {
            self.skip_ws();
            items.push(self.value(depth)?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(Json::Array(items));
                }
                _ => return Err(self.err(format!("expected `,` or `]`, found {}", self.found()))),
            }
        }
    }

    fn object(&mut self, depth: usize) -> Result<Json, JsonError> {
        self.pos += 1;
        let mut items: Vec<(String, Json)> = Vec::new();
        let mut seen = std::collections::HashSet::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(Json::Object(items));
        }
        loop {
            self.skip_ws();
            let key_pos = self.pos;
            if self.peek() != Some(b'"') {
                return Err(self.err(format!("expected a string key, found {}", self.found())));
            }
            let key = self.string()?;
            if !seen.insert(key.clone()) {
                return Err(self.err_at(key_pos, format!("duplicate key {key:?}")));
            }
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(self.err(format!("expected `:`, found {}", self.found())));
            }
            self.pos += 1;
            self.skip_ws();
            items.push((key, self.value(depth)?));
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(Json::Object(items));
                }
                _ => return Err(self.err(format!("expected `,` or `}}`, found {}", self.found()))),
            }
        }
    }

    fn digits(&mut self) -> Result<(), JsonError> {
        if !matches!(self.peek(), Some(b'0'..=b'9')) {
            return Err(self.err(format!("expected a digit, found {}", self.found())));
        }
        while matches!(self.peek(), Some(b'0'..=b'9')) {
            self.pos += 1;
        }
        Ok(())
    }

    fn number(&mut self) -> Result<Json, JsonError> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        if self.peek() == Some(b'0') {
            self.pos += 1;
            if matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(self.err("a number cannot have a leading zero"));
            }
        } else {
            self.digits()?;
        }
        let mut integral = true;
        if self.peek() == Some(b'.') {
            integral = false;
            self.pos += 1;
            self.digits()?;
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            integral = false;
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            self.digits()?;
        }
        let text = &self.src[start..self.pos];
        // `-0` stays a float so its sign survives.
        if integral && text != "-0" {
            if let Ok(i) = text.parse::<i64>() {
                return Ok(Json::Int(i));
            }
        }
        match text.parse::<f64>() {
            Ok(n) if n.is_finite() => Ok(Json::Number(n)),
            _ => Err(self.err_at(start, "number out of range")),
        }
    }

    fn string(&mut self) -> Result<String, JsonError> {
        let open = self.pos;
        self.pos += 1;
        let mut out = String::new();
        loop {
            let run = self.pos;
            while !matches!(self.peek(), None | Some(b'"' | b'\\' | 0..=0x1f)) {
                self.pos += 1;
            }
            // Runs end only at ASCII bytes, so both ends are character boundaries.
            out.push_str(&self.src[run..self.pos]);
            match self.peek() {
                None => return Err(self.err_at(open, "unterminated string")),
                Some(b'"') => {
                    self.pos += 1;
                    return Ok(out);
                }
                Some(b'\\') => out.push(self.escape()?),
                Some(_) => return Err(self.err("control character in a string must be escaped")),
            }
        }
    }

    fn escape(&mut self) -> Result<char, JsonError> {
        let start = self.pos;
        self.pos += 1;
        let c = match self.peek() {
            Some(b'"') => '"',
            Some(b'\\') => '\\',
            Some(b'/') => '/',
            Some(b'b') => '\u{8}',
            Some(b'f') => '\u{c}',
            Some(b'n') => '\n',
            Some(b'r') => '\r',
            Some(b't') => '\t',
            Some(b'u') => {
                self.pos += 1;
                let hi = self.hex4()?;
                let code = match hi {
                    0xd800..=0xdbff => {
                        if !self.bytes[self.pos..].starts_with(b"\\u") {
                            return Err(self.err_at(start, "unpaired surrogate escape"));
                        }
                        self.pos += 2;
                        let lo = self.hex4()?;
                        if !(0xdc00..=0xdfff).contains(&lo) {
                            return Err(self.err_at(start, "unpaired surrogate escape"));
                        }
                        0x10000 + ((hi - 0xd800) << 10) + (lo - 0xdc00)
                    }
                    _ => hi,
                };
                return char::from_u32(code).ok_or_else(|| self.err_at(start, "unpaired surrogate escape"));
            }
            _ => return Err(self.err_at(start, "invalid escape in a string")),
        };
        self.pos += 1;
        Ok(c)
    }

    fn hex4(&mut self) -> Result<u32, JsonError> {
        let mut v = 0;
        for _ in 0..4 {
            let digit = self.peek().and_then(|b| (b as char).to_digit(16));
            let Some(d) = digit else {
                return Err(self.err("expected four hexadecimal digits after `\\u`"));
            };
            v = v * 16 + d;
            self.pos += 1;
        }
        Ok(v)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ok(s: &str) -> Json {
        Json::parse(s).unwrap_or_else(|e| panic!("{s:?}: {e}"))
    }
    fn err(s: &str) -> JsonError {
        match Json::parse(s) {
            Ok(v) => panic!("{s:?} parsed as {v}"),
            Err(e) => e,
        }
    }

    #[test]
    fn scalars() {
        assert_eq!(ok(" null "), Json::Null);
        assert_eq!(ok("true"), Json::Bool(true));
        assert_eq!(ok("false"), Json::Bool(false));
        assert_eq!(ok("\"a\""), Json::from("a"));
        assert_eq!(ok("0"), Json::Int(0));
        assert_eq!(ok("-12"), Json::Int(-12));
        assert_eq!(ok("1.5e2"), Json::Number(150.0));
    }

    #[test]
    fn integers_are_lossless() {
        for s in ["9223372036854775807", "-9223372036854775808", "9007199254740993"] {
            assert_eq!(ok(s).to_compact(), s);
        }
        assert_eq!(ok("9223372036854775808"), Json::Number(9223372036854775808.0));
        assert_eq!(ok("1.0").as_i64(), None);
        assert_eq!(ok("1.0").to_compact(), "1.0");
        assert!(matches!(ok("-0"), Json::Number(n) if n == 0.0 && n.is_sign_negative()));
    }

    #[test]
    fn floats_round_trip() {
        for n in [0.1, 1e300, 1e-300, -2.5, f64::MIN_POSITIVE, f64::MAX] {
            assert_eq!(ok(&Json::Number(n).to_compact()), Json::Number(n));
        }
        assert_eq!(Json::Number(f64::NAN).to_compact(), "null");
    }

    #[test]
    fn escapes() {
        assert_eq!(ok(r#""\"\\\/\b\f\n\r\t\u0041""#), Json::from("\"\\/\u{8}\u{c}\n\r\tA"));
        let all: String = (0u32..0x80).filter_map(char::from_u32).chain("é漢😀\u{2028}".chars()).collect();
        let v = Json::from(all.as_str());
        assert_eq!(ok(&v.to_compact()), v);
        assert_eq!(Json::from("\u{1}\n").to_compact(), r#""\u0001\n""#);
    }

    #[test]
    fn surrogates() {
        assert_eq!(ok(r#""\uD83D\uDE00""#), Json::from("😀"));
        assert_eq!(ok(r#""\ud7ff\ue000""#), Json::from("\u{d7ff}\u{e000}"));
        for s in [r#""\uD83D""#, r#""\uDE00""#, r#""\uD83Dx""#, r#""\uD83D\u0041""#, r#""\uD83D\n""#] {
            assert_eq!(err(s).message, "unpaired surrogate escape", "{s}");
        }
    }

    #[test]
    fn containers_keep_order() {
        let v = ok(r#"{"z":1,"a":[true,null,{}],"m":{"k":[]}}"#);
        assert_eq!(v.to_compact(), r#"{"z":1,"a":[true,null,{}],"m":{"k":[]}}"#);
        assert_eq!(v.get("a").and_then(|a| a.at(0)).and_then(Json::as_bool), Some(true));
        assert_eq!(v.get("z").and_then(Json::as_i64), Some(1));
        assert!(v.get("q").is_none() && v.at(0).is_none());
    }

    #[test]
    fn pretty_is_stable() {
        let v =
            Json::obj([("a", Json::arr([1, 2])), ("b", Json::obj([("c", "x".into())])), ("e", Json::Array(vec![]))]);
        let text = "{\n  \"a\": [\n    1,\n    2\n  ],\n  \"b\": {\n    \"c\": \"x\"\n  },\n  \"e\": []\n}";
        assert_eq!(v.to_pretty(), text);
        assert_eq!(ok(text), v);
    }

    #[test]
    fn builders() {
        let mut v = Json::obj([("a", Json::from(1))]);
        v.set("b", vec!["x", "y"]);
        v.set("a", None::<i64>);
        assert_eq!(v.to_compact(), r#"{"a":null,"b":["x","y"]}"#);
    }

    #[test]
    fn nesting_limit() {
        let nest = |n: usize| "[".repeat(n) + &"]".repeat(n);
        ok(&nest(MAX_DEPTH));
        assert!(err(&nest(MAX_DEPTH + 1)).message.contains("nesting"));
        assert!(err(&"[".repeat(1_000_000)).message.contains("nesting"));
        assert!(err(&"{\"a\":".repeat(1_000_000)).message.contains("nesting"));
    }

    #[test]
    fn malformed() {
        for s in [
            "",
            " ",
            "nul",
            "nulll",
            "True",
            "[1,]",
            "[1 2]",
            "[",
            "]",
            "[,1]",
            "{",
            "{\"a\"}",
            "{\"a\":}",
            "{\"a\":1,}",
            "{a:1}",
            "{'a':1}",
            "{\"a\" 1}",
            "01",
            "-",
            "+1",
            ".5",
            "1.",
            "1e",
            "1e+",
            "-01",
            "0x10",
            "1e999",
            "NaN",
            "Infinity",
            "\"",
            "\"\\\"",
            "\"\\x\"",
            "\"\\u12\"",
            "\"\\u12g4\"",
            "\"\\u+123\"",
            "\"a\nb\"",
            "\"\t\"",
            "1 2",
            "// c\n1",
            "[1]]",
            "\u{feff}1",
            "\u{a0}1",
        ] {
            err(s);
        }
    }

    #[test]
    fn duplicate_keys_rejected() {
        let e = err("{\"a\":1,\n \"a\":2}");
        assert_eq!((e.line, e.column), (2, 2));
        assert!(e.message.contains("duplicate key"));
    }

    #[test]
    fn error_positions() {
        let e = err("{\n  \"a\": [1, x]\n}");
        assert_eq!((e.offset, e.line, e.column), (13, 2, 12));
        assert_eq!(e.to_string(), "2:12: expected a JSON value, found 'x'");
        assert_eq!(err("[1").message, "expected `,` or `]`, found end of input");
        assert_eq!(err("  \"abc").offset, 2);
    }
}
