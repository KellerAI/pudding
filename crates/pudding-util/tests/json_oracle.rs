//! `pudding_util::Json` against `serde_json` on random input: both accept the same documents and
//! read the same values, apart from the differences named in `intended`.

use pudding_util::Json;
use serde_json::Value;

/// xorshift64; the sequence is the same in every run.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() >> 20) as usize % n
    }
    fn pick(&mut self, from: &[&'static str]) -> &'static str {
        from[self.below(from.len())]
    }
}

const PUNCTUATION: &[&str] =
    &["{", "}", "[", "]", ",", ":", " ", "\n", "\r", "\t", "\u{a0}", "\u{feff}", "\"", "\\", "/", "-"];
const SCALARS: &[&str] = &[
    "null",
    "true",
    "false",
    "0",
    "-0",
    "01",
    "1.",
    ".5",
    "1.0",
    "1e5",
    "-1.5E-3",
    "1e999",
    "-1e-400",
    "0.1",
    "9223372036854775807",
    "9223372036854775808",
    "-9223372036854775808",
    "-9223372036854775809",
    "18446744073709551616",
    "123456789012345678901234567890",
    "2.2250738585072011e-308",
    r#""a""#,
    r#""\u00e9""#,
    r#""\ud83d\ude00""#,
    r#""\ud800""#,
    r#""\udc00x""#,
    r#""\ud800\u0041""#,
    r#""\/\b\f""#,
    r#""\u12""#,
    r#""\x""#,
    "\"\t\"",
    "\"\n\"",
    "\"\u{7f}\"",
    "\"é😀\u{2028}\"",
];

fn tokens(r: &mut Rng) -> String {
    (0..=r.below(8)).map(|_| if r.below(2) == 0 { r.pick(PUNCTUATION) } else { r.pick(SCALARS) }).collect()
}

fn document(r: &mut Rng, depth: usize) -> String {
    let kind = if depth > 4 { 0 } else { r.below(4) };
    let n = r.below(4);
    match kind {
        0 | 1 => r.pick(SCALARS).into(),
        2 => format!("[{}]", (0..n).map(|_| document(r, depth + 1)).collect::<Vec<_>>().join(",")),
        _ => {
            let member = |i| {
                let key = if r.below(12) == 0 { 0 } else { i };
                format!("\"k{key}\" : {}", document(r, depth + 1))
            };
            format!("{{{}}}", (0..n).map(member).collect::<Vec<_>>().join(", "))
        }
    }
}

fn number(r: &mut Rng) -> String {
    let any = f64::from_bits(r.next());
    match r.below(3) {
        0 if any.is_finite() => format!("{any:e}"),
        1 if any.is_finite() => format!("{any:?}"),
        _ => format!("{}", (r.next() as i64 % 1_000_000) as f64 / 10f64.powi(r.below(12) as i32)),
    }
}

fn same(a: &Json, b: &Value) -> bool {
    match (a, b) {
        (Json::Null, Value::Null) => true,
        (Json::Bool(x), Value::Bool(y)) => x == y,
        (Json::Int(x), Value::Number(y)) => y.as_i64() == Some(*x),
        (Json::Number(x), Value::Number(y)) => !y.is_i64() && y.as_f64().map(f64::to_bits) == Some(x.to_bits()),
        (Json::Str(x), Value::String(y)) => x == y,
        (Json::Array(x), Value::Array(y)) => x.len() == y.len() && x.iter().zip(y).all(|(a, b)| same(a, b)),
        (Json::Object(x), Value::Object(y)) => {
            x.len() == y.len() && x.iter().zip(y).all(|((k, a), (l, b))| k == l && same(a, b))
        }
        _ => false,
    }
}

/// `serde_json` keeps the last of several equal keys, where `Json` reports an error.
fn intended(message: &str) -> bool {
    message.starts_with("duplicate key")
}

#[test]
fn agrees_with_serde_json() {
    let mut r = Rng(0x1234_5678_9abc_def1);
    let mut accepted = 0;
    for i in 0..150_000 {
        let text = match i % 3 {
            0 => tokens(&mut r),
            1 => document(&mut r, 0),
            _ => number(&mut r),
        };
        match (Json::parse(&text), serde_json::from_str::<Value>(&text)) {
            (Err(_), Err(_)) => {}
            (Err(e), Ok(_)) if intended(&e.message) => {}
            (Ok(a), Ok(b)) => {
                assert!(same(&a, &b), "{text:?} read as {a}, not {b}");
                // Spelling may differ, for example of `1e50`, but not the value.
                for written in [a.to_compact(), a.to_pretty()] {
                    let back: Value = serde_json::from_str(&written).unwrap_or_else(|e| panic!("{written:?}: {e}"));
                    assert!(same(&a, &back), "{text:?} written as {written:?}");
                }
                accepted += 1;
            }
            (a, b) => panic!("{text:?}: {a:?}, but serde_json says {b:?}"),
        }
    }
    assert!(accepted > 50_000, "only {accepted} documents compared");
}
