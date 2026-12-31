//! A source as a tree of indented lines, and a small lexer. The tool deliberately does not use the
//! parser under test for its transformations.

#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Node {
    pub line: String,
    pub children: Vec<Node>,
}

impl Node {
    pub fn new(line: impl Into<String>, children: Vec<Node>) -> Node {
        Node { line: line.into(), children }
    }
    pub fn leaf(line: impl Into<String>) -> Node {
        Node::new(line, vec![])
    }

    /// The members of the node are declarations, clauses or rows, so that their order is free.
    pub fn is_body(&self) -> bool {
        let words: Vec<String> = tokens(&self.line).into_iter().filter(|t| t.word).map(|t| t.text).collect();
        let head = words
            .iter()
            .map(String::as_str)
            .find(|w| !matches!(*w, "private" | "guarded" | "abstract" | "override" | "static" | "finite"));
        self.line.ends_with(':')
            && !self.line.ends_with(":=")
            && matches!(
                head,
                Some("entity" | "model" | "action" | "state" | "effect" | "closed" | "permits" | "blocks")
            )
    }
}

/// Lines with their nesting. Comments and blank lines are dropped and bracketed continuations
/// joined.
pub fn parse(src: &str) -> Vec<Node> {
    let mut lines: Vec<(usize, String)> = vec![];
    let mut open = 0i32;
    for raw in src.trim_start_matches('\u{feff}').lines() {
        let toks = tokens(raw);
        let code_end = toks.last().map_or(0, |t| t.end);
        let code = &raw[..code_end];
        if code.trim().is_empty() {
            continue;
        }
        if open > 0 {
            let last = &mut lines.last_mut().expect("a bracket was opened").1;
            last.push(' ');
            last.push_str(code.trim());
        } else {
            let indent =
                code.bytes().take_while(|b| *b == b' ' || *b == b'\t').map(|b| if b == b'\t' { 4 } else { 1 }).sum();
            lines.push((indent, code.trim().to_string()));
        }
        for t in &toks {
            open += match t.text.as_str() {
                "(" | "[" => 1,
                ")" | "]" => -1,
                _ => 0,
            };
        }
        open = open.max(0);
    }
    let mut at = 0;
    nest(&lines, &mut at, 0)
}

fn nest(lines: &[(usize, String)], at: &mut usize, min: usize) -> Vec<Node> {
    let mut out: Vec<Node> = vec![];
    while let Some((indent, line)) = lines.get(*at) {
        if *indent < min {
            break;
        }
        *at += 1;
        let deeper = lines.get(*at).is_some_and(|(i, _)| i > indent);
        let children = if deeper { nest(lines, at, indent + 1) } else { vec![] };
        out.push(Node::new(line.clone(), children));
    }
    out
}

pub fn print(nodes: &[Node]) -> String {
    fn go(nodes: &[Node], depth: usize, out: &mut String) {
        for n in nodes {
            out.push_str(&"    ".repeat(depth));
            out.push_str(&n.line);
            out.push('\n');
            go(&n.children, depth + 1, out);
        }
    }
    let mut out = String::new();
    go(nodes, 0, &mut out);
    out
}

/// Visit all nodes, parents first.
pub fn walk<'a>(nodes: &'a [Node], f: &mut impl FnMut(&'a Node, &[usize]), path: &mut Vec<usize>) {
    for (i, n) in nodes.iter().enumerate() {
        path.push(i);
        f(n, path);
        walk(&n.children, f, path);
        path.pop();
    }
}

pub fn paths(nodes: &[Node]) -> Vec<Vec<usize>> {
    let mut out = vec![];
    walk(nodes, &mut |_, p| out.push(p.to_vec()), &mut vec![]);
    out
}

/// The list that holds the node at `path`, and its index there.
pub fn siblings<'a>(nodes: &'a mut Vec<Node>, path: &[usize]) -> (&'a mut Vec<Node>, usize) {
    let (last, inner) = path.split_last().expect("a node has a path");
    let list = inner.iter().fold(nodes, |l, i| &mut l[*i].children);
    (list, *last)
}

pub fn get<'a>(nodes: &'a [Node], path: &[usize]) -> &'a Node {
    let (last, inner) = path.split_last().expect("a node has a path");
    &inner.iter().fold(nodes, |l, i| &l[*i].children)[*last]
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Token {
    pub text: String,
    pub start: usize,
    pub end: usize,
    /// A name or keyword.
    pub word: bool,
}

/// The tokens of one line, without its comment. Unknown characters are tokens of their own.
pub fn tokens(line: &str) -> Vec<Token> {
    let b = line.as_bytes();
    let mut out = vec![];
    let mut i = 0;
    let name = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
    while i < b.len() {
        let start = i;
        let mut word = false;
        match b[i] {
            b'#' => break,
            b' ' | b'\t' | b'\r' => {
                i += 1;
                continue;
            }
            b'"' => {
                i += 1;
                while i < b.len() && b[i] != b'"' {
                    i += if b[i] == b'\\' { 2 } else { 1 };
                }
                i = (i + 1).min(b.len());
                while !line.is_char_boundary(i) {
                    i += 1;
                }
            }
            c if c.is_ascii_alphabetic() || c == b'_' => {
                word = true;
                while i < b.len() && name(b[i]) {
                    i += 1;
                }
            }
            _ if [":=", "::", "!=", "..."].iter().any(|s| line[i..].starts_with(s)) => {
                i += if line[i..].starts_with("...") { 3 } else { 2 };
            }
            _ => i += line[i..].chars().next().map_or(1, char::len_utf8),
        }
        out.push(Token { text: line[start..i].to_string(), start, end: i, word });
    }
    out
}

/// The line with its names replaced.
pub fn rename(line: &str, to: &mut impl FnMut(&str) -> Option<String>) -> String {
    let mut out = String::new();
    let mut at = 0;
    for t in tokens(line).into_iter().filter(|t| t.word) {
        if let Some(new) = to(&t.text) {
            out.push_str(&line[at..t.start]);
            out.push_str(&new);
            at = t.end;
        }
    }
    out + &line[at..]
}

pub const KEYWORDS: &[&str] = &[
    "Bool",
    "Set",
    "abstract",
    "accepts",
    "action",
    "after",
    "all",
    "always",
    "among",
    "and",
    "as",
    "assumes",
    "assumption",
    "at",
    "attribute",
    "before",
    "binds",
    "blocks",
    "changes",
    "checks",
    "citation",
    "closed",
    "closes",
    "contains",
    "creates",
    "effect",
    "empty",
    "ensures",
    "enters",
    "entity",
    "enum",
    "environment",
    "event",
    "evidence",
    "except",
    "exhaustive",
    "fallible",
    "false",
    "finite",
    "first",
    "for",
    "generated",
    "generates",
    "given",
    "guarded",
    "if",
    "implementation",
    "imports",
    "in",
    "includes",
    "invokes",
    "leaves",
    "model",
    "never",
    "new",
    "nothing",
    "of",
    "old",
    "only",
    "opaque",
    "or",
    "otherwise",
    "override",
    "pass",
    "permits",
    "private",
    "reachable",
    "rejects",
    "requires",
    "result",
    "returns",
    "self",
    "shell",
    "some",
    "state",
    "static",
    "step",
    "tree",
    "true",
    "unique",
    "uses",
    "where",
    "while",
    "without",
];

#[cfg(test)]
mod tests {
    use super::*;

    const SOURCE: &str = "entity A:  # note\n    attribute ~p(self) := opaque \"a # \\\" b\"\n\n    requires ~c := (\n      self.~p()\n    ) if first\n        :: assumption \"x\"\nblocks * creates A\n";

    #[test]
    fn round_trip() {
        let t = parse(SOURCE);
        assert_eq!(t.len(), 2);
        assert_eq!(t[0].children[1].line, "requires ~c := ( self.~p() ) if first");
        assert_eq!(t[0].children[1].children.len(), 1);
        assert!(t[0].is_body() && !t[0].children[1].is_body());
        assert_eq!(parse(&print(&t)), t);
    }

    #[test]
    fn renames_names_only() {
        let mut to = |n: &str| (n == "p").then(|| "q".to_string());
        assert_eq!(rename("attribute ~p(self) := opaque \"p\" # p", &mut to), "attribute ~q(self) := opaque \"p\" # p");
    }
}
