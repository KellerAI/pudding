//! Deterministic mutation fuzzing: no panic, no hang, spans inside the file, stable printing.
mod common;
use common::*;
use pudding_syntax::{lex, parse, Tok};
use pudding_util::FileId;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n.max(1) as u64) as usize
    }
}

fn check(src: &str) -> bool {
    let result = parse(src, FileId(7));
    assert_eq!(result.ast.is_none(), result.diagnostics.iter().any(|d| d.is_error()));
    for d in &result.diagnostics {
        for span in std::iter::once(d.span).chain(d.related.iter().map(|r| r.0)) {
            assert_eq!(span.file, FileId(7));
            // `get` also requires both ends to be character boundaries.
            assert!(src.get(span.start as usize..span.end as usize).is_some(), "{d:?}\n{src}");
        }
    }
    if let Some(ast) = &result.ast {
        round_trip(src, ast);
    }
    result.ast.is_some()
}

#[test]
fn token_mutations() {
    let sources: Vec<String> = published().into_iter().chain(migrated()).map(|s| s.1).collect();
    // Token texts per source, with their positions; layout tokens are covered by whitespace edits.
    let tokens: Vec<Vec<(usize, usize)>> = sources
        .iter()
        .map(|s| {
            let lexed = lex(s, FileId(0));
            lexed
                .tokens
                .iter()
                .filter(|t| !t.kind.is_layout())
                .map(|t| (t.span.start as usize, t.span.end as usize))
                .collect()
        })
        .collect();
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let mut accepted = 0;
    for _ in 0..6000 {
        let i = rng.below(sources.len());
        let (src, toks) = (&sources[i], &tokens[i]);
        // Apply edits from the back, so that earlier positions stay valid.
        let mut at: Vec<usize> = (0..1 + rng.below(3)).map(|_| rng.below(toks.len())).collect();
        at.sort_unstable();
        at.dedup();
        let mut text = src.clone();
        for t in at.into_iter().rev() {
            let (start, end) = toks[t];
            let j = rng.below(sources.len());
            let (a, b) = tokens[j][rng.below(tokens[j].len())];
            let donor = &sources[j][a..b];
            match rng.below(6) {
                0 => text.replace_range(start..end, ""),
                1 => text.replace_range(start..end, donor),
                2 => text.insert_str(start, &format!("{donor} ")),
                3 => text.insert_str(start, &format!("\n{}", " ".repeat(rng.below(17)))),
                4 => text.insert_str(end, " # note\n"),
                _ => {
                    let copy = text[start..end].to_string();
                    text.insert_str(end, &format!(" {copy}"));
                }
            }
        }
        accepted += check(&text) as usize;
    }
    assert!(accepted > 100, "mutations should sometimes stay valid, got {accepted}");
}

#[test]
fn byte_mutations() {
    let sources: Vec<String> = migrated().into_iter().map(|s| s.1).collect();
    let mut rng = Rng(0x0dd_ba11);
    for _ in 0..6000 {
        let mut bytes = sources[rng.below(sources.len())].clone().into_bytes();
        for _ in 0..1 + rng.below(4) {
            let at = rng.below(bytes.len());
            match rng.below(6) {
                0 => {
                    bytes.remove(at);
                }
                1 => bytes[at] = rng.next() as u8,
                2 => bytes.insert(at, b" \n\t\r\"\\#():.~*!="[rng.below(15)]),
                3 => bytes.truncate(at + 1),
                4 => {
                    let end = (at + rng.below(40)).min(bytes.len());
                    bytes.drain(at..end);
                }
                _ => {
                    let end = (at + rng.below(40)).min(bytes.len());
                    let copy = bytes[at..end].to_vec();
                    let to = rng.below(bytes.len());
                    bytes.splice(to..to, copy);
                }
            }
            if bytes.is_empty() {
                break;
            }
        }
        check(&String::from_utf8_lossy(&bytes));
    }
}

/// Sentences of random tokens reach recovery paths that edited examples rarely do.
#[test]
fn token_soup() {
    let mut words: Vec<String> = pudding_syntax::Kw::ALL.iter().map(|k| k.as_str().to_string()).collect();
    words.extend(
        [
            ".", ":", ",", "(", ")", "[", "]", "~", "!", "*", "=", "::", ":=", "!=", "...", "x", "T", "empty",
            "assumes", "\"s\"", "7",
        ]
        .map(String::from),
    );
    let mut rng = Rng(42);
    for _ in 0..6000 {
        let mut text = String::new();
        for _ in 0..rng.below(60) {
            text.push_str(&words[rng.below(words.len())]);
            text.push_str(&match rng.below(5) {
                0 => format!("\n{}", " ".repeat(4 * rng.below(4))),
                _ => " ".into(),
            });
        }
        check(&text);
    }
    assert!(matches!(lex("", FileId(0)).tokens[0].kind, Tok::Eof));
}
