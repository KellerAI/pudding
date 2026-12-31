//! No source may make the analysis panic or run away, however wrong it is.

use pudding_sema::analyze_sources;
use std::path::{Path, PathBuf};

fn sources(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<_> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            sources(&path, out);
        } else if path.extension().is_some_and(|e| e == "pudding") {
            out.push(path);
        }
    }
}

/// Words, runs of spaces, line ends and single symbols.
fn tokens(text: &str) -> Vec<String> {
    let mut out: Vec<String> = vec![];
    let class = |c: char| match c {
        c if c.is_alphanumeric() || c == '_' => 0,
        ' ' => 1,
        _ => 2,
    };
    for c in text.chars() {
        match out.last_mut() {
            Some(last) if class(c) < 2 && class(last.chars().next().unwrap()) == class(c) => last.push(c),
            _ => out.push(c.to_string()),
        }
    }
    out
}

struct Random(u64);
impl Random {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n as u64) as usize
    }
}

#[test]
fn damaged_sources_are_rejected_calmly() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut paths = vec![];
    sources(&root.join("examples"), &mut paths);
    sources(&root.join("tests"), &mut paths);
    let rounds = std::env::var("PUDDING_FUZZ").ok().and_then(|n| n.parse().ok()).unwrap_or(20);
    let mut random = Random(0x9e37_79b9_7f4a_7c15);
    let (mut parsed, mut accepted) = (0, 0);
    for path in paths {
        let text = std::fs::read_to_string(&path).unwrap();
        let tokens = tokens(&text);
        let words: Vec<&String> = tokens.iter().filter(|t| !t.trim().is_empty()).collect();
        if words.is_empty() {
            continue;
        }
        for _ in 0..rounds {
            let mut damaged: Vec<String> = tokens.clone();
            for _ in 0..1 + random.below(3) {
                let at = random.below(damaged.len());
                let word = words[random.below(words.len())].clone();
                match random.below(4) {
                    0 => drop(damaged.remove(at)),
                    1 => damaged.insert(at, word),
                    // Mostly replace a word by a word, which often still parses.
                    _ if !damaged[at].trim().is_empty() => damaged[at] = word,
                    _ => {}
                }
                if damaged.is_empty() {
                    damaged.push(String::new());
                }
            }
            let source: String = damaged.concat();
            let outcome = std::panic::catch_unwind(|| {
                let a = analyze_sources(&[("/m/main.pudding", &source)], "/m/main.pudding", None);
                if let Some(m) = &a.model {
                    m.to_json();
                    m.scope_text();
                }
                assert_eq!(a.model.is_none(), a.has_errors());
                let past_parser = a.errors().any(|d| !d.code.starts_with("E0"));
                (past_parser, a.model.is_some())
            });
            match outcome {
                Ok((past_parser, ok)) => {
                    parsed += usize::from(past_parser);
                    accepted += usize::from(ok);
                }
                Err(_) => panic!("panic on damaged {}:\n{source}", path.display()),
            }
        }
    }
    // The damage must reach the static semantics, or this test shows nothing.
    assert!(parsed > 100 && accepted > 100, "{parsed} rejected after parsing, {accepted} accepted");
}
