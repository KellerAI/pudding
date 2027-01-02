//! Color for people at a terminal. It is added to finished text and only ever inserts escape
//! sequences, so the text without color is what every other part of the program produced. Rules go by
//! the shape of a line; one that no rule knows stays plain.

use crate::render::{PREVIEW_BANNER, STALE};
use std::io::IsTerminal;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Choice {
    Auto,
    Always,
    Never,
}

pub const CHOICES: &[(&str, Choice)] = &[("auto", Choice::Auto), ("always", Choice::Always), ("never", Choice::Never)];

/// Whether each stream gets color.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Streams {
    pub out: bool,
    pub err: bool,
}

/// What surrounds the program. The default is a plain pipe.
#[derive(Clone, Copy, Debug, Default)]
pub struct Surroundings {
    /// Streams that are terminals.
    pub terminals: Streams,
    /// `NO_COLOR` is set and not empty (<https://no-color.org>), or `TERM` is `dumb`.
    pub plain: bool,
    /// From `PUDDING_COLOR`. Anything but the three choices counts as absent.
    pub preferred: Option<Choice>,
}

impl Surroundings {
    pub fn detect() -> Surroundings {
        let var = |name| std::env::var_os(name).unwrap_or_default();
        let preferred = var("PUDDING_COLOR");
        Surroundings {
            terminals: Streams { out: std::io::stdout().is_terminal(), err: std::io::stderr().is_terminal() },
            plain: !var("NO_COLOR").is_empty() || var("TERM") == "dumb",
            preferred: CHOICES.iter().find(|(name, _)| preferred == *name).map(|(_, c)| *c),
        }
    }

    /// `--color` decides. Without it `NO_COLOR` and a dumb terminal do, and then `PUDDING_COLOR`.
    pub fn streams(&self, flag: Option<Choice>) -> Streams {
        let choice = match (flag, self.plain) {
            (Some(Choice::Always), _) => Choice::Always,
            (_, true) => Choice::Never,
            (flag, false) => flag.or(self.preferred).unwrap_or(Choice::Auto),
        };
        match choice {
            Choice::Always => Streams { out: true, err: true },
            Choice::Never => Streams::default(),
            Choice::Auto => self.terminals,
        }
    }
}

const BOLD: &str = "1";
const DIM: &str = "2";
const RED: &str = "31";
const GREEN: &str = "32";
const YELLOW: &str = "33";
const CYAN: &str = "36";
const STRONG_RED: &str = "1;31";
const STRONG_GREEN: &str = "1;32";
const STRONG_YELLOW: &str = "1;33";

fn style(code: &str, text: &str) -> String {
    if text.is_empty() {
        String::new()
    } else {
        format!("\x1b[{code}m{text}\x1b[0m")
    }
}

/// The color of a word that says how something came out.
fn outcome(word: &str) -> Option<&'static str> {
    Some(match word {
        "Satisfied" => STRONG_GREEN,
        "Violated" | "Conflicted" => STRONG_RED,
        "Unsupported" => STRONG_YELLOW,
        "passed" | "matched" | "covered" | "survived" => GREEN,
        "failed" | "depended" => RED,
        "inconclusive" | "not run" | "not applicable" | "blocked" | "stale" | "unavailable" | "skipped-offline"
        | "missing" | "undecided" | "not proved" => YELLOW,
        "no evidence" => DIM,
        _ => return None,
    })
}

/// Color the result of a command.
pub fn result(text: &str) -> String {
    // The remarks on usability are a heading and the lines below it.
    let mut remarks = false;
    each_line(text, |line| {
        remarks = !line.is_empty() && (remarks || line.starts_with("  Usability (remarks"));
        if remarks {
            style(DIM, line)
        } else {
            result_line(line)
        }
    })
}

/// Color diagnostics as they go to standard error.
pub fn diagnostics(text: &str) -> String {
    each_line(text, |line| {
        let body = line.trim_start();
        if let Some(painted) = labeled(line) {
            painted
        } else if !body.is_empty() && body.bytes().all(|b| b == b'^') {
            line.replacen(body, &style(STRONG_RED, body), 1)
        } else if let Some(help) = line.strip_prefix("    help: ") {
            format!("    {}{help}", style(CYAN, "help: "))
        } else {
            line.to_string()
        }
    })
}

fn each_line(text: &str, mut paint: impl FnMut(&str) -> String) -> String {
    text.split_inclusive('\n')
        .map(|line| match line.strip_suffix('\n') {
            Some(line) => paint(line) + "\n",
            None => paint(line),
        })
        .collect()
}

/// `path:1:2: error[E0001]: message`
fn labeled(line: &str) -> Option<String> {
    for (label, code) in [(": error[", STRONG_RED), (": warning[", STRONG_YELLOW), (": note[", CYAN)] {
        let Some(start) = line.find(label).map(|i| i + 2) else { continue };
        let Some(end) = line[start..].find("]: ").map(|i| start + i + 1) else { continue };
        // The label follows a position, so a message that contains such text is no label.
        if line[..start - 2].ends_with(|c: char| c.is_ascii_digit()) {
            return Some(format!("{}{}{}", &line[..start], style(code, &line[start..end]), &line[end..]));
        }
    }
    None
}

fn result_line(line: &str) -> String {
    let body = line.trim_start_matches(' ');
    let indent = line.len() - body.len();
    let pad = &line[..indent];
    if indent == 0 {
        for (word, code) in [
            ("ACCEPTED", STRONG_GREEN),
            ("NOT ACCEPTED", STRONG_RED),
            ("EVIDENCE PASSED", STRONG_GREEN),
            ("EVIDENCE NOT PASSED", STRONG_RED),
            (PREVIEW_BANNER, STRONG_YELLOW),
            (STALE, STRONG_YELLOW),
        ] {
            match body.strip_prefix(word) {
                Some(rest) if rest.is_empty() || rest.starts_with(": ") => return style(code, word) + rest,
                _ => {}
            }
        }
        if is_heading(body) {
            return style(BOLD, body);
        }
    }
    if let Some(painted) = labeled(line) {
        return painted;
    }
    let (body, position) = split_position(body);
    format!("{pad}{}{}", content(indent, body), style(DIM, position))
}

/// `WHY IT HOLDS`, `CHANGES TRIED (…)`, or a part of `pudding scope` such as `owners:`.
fn is_heading(body: &str) -> bool {
    let title = body.split(" (").next().unwrap_or("");
    let capitals = title.len() > 3 && title.bytes().all(|b| b.is_ascii_uppercase() || b == b' ' || b == b',');
    capitals || body.ends_with(':')
}

/// Split off a final `  (file:1:2)`.
fn split_position(body: &str) -> (&str, &str) {
    if let Some(start) = body.rfind("  (") {
        let inner = body[start + 3..].strip_suffix(')');
        let mut parts = inner.unwrap_or("").rsplitn(3, ':');
        let mut number = || parts.next().is_some_and(|p| !p.is_empty() && p.bytes().all(|b| b.is_ascii_digit()));
        if number() && number() {
            return body.split_at(start);
        }
    }
    (body, "")
}

fn content(indent: usize, body: &str) -> String {
    // A column of outcomes: `Satisfied    ID …`, `blocked          ID`.
    if let Some((word, rest)) = body.split_once("  ") {
        if let (2, Some(code)) = (indent, outcome(word)) {
            let gap = rest.len() - rest.trim_start().len();
            let (space, rest) = rest.split_at(gap);
            let rest = if code == DIM { style(DIM, rest) } else { claim(rest) };
            return format!("{}  {space}{rest}", style(code, word));
        }
        // A column of names: `link         passed`.
        let status = rest.trim_start();
        if indent == 2 && matches!(word, "link" | "consistency" | "feasibility" | "dependencies") {
            return body[..body.len() - status.len()].to_string() + &leading_outcome(status);
        }
    }
    for (label, code) in
        [("limitation L-", YELLOW), ("counterexample", RED), ("can get stuck", RED), ("bounded", YELLOW)]
    {
        if body.starts_with(label) {
            let end = body.find(':').unwrap_or(label.len());
            return style(code, &body[..end]) + &body[end..];
        }
    }
    // `ID [goal]: Violated` above an answer, `base: passed: …` below a claim.
    if let Some((name, rest)) = body.split_once(": ") {
        if (indent == 0) == rest.starts_with(|c: char| c.is_ascii_uppercase()) {
            return format!("{}: {}", claim(name), leading_outcome(rest));
        }
    }
    claim(body)
}

/// Color the outcome that `text` consists of or begins with, as in `failed: why`.
fn leading_outcome(text: &str) -> String {
    let word = text.split(": ").next().unwrap_or("");
    match outcome(word) {
        Some(code) => style(code, word) + &text[word.len()..],
        None => text.to_string(),
    }
}

/// Make the ID in `ID [kind] …` stand out.
fn claim(text: &str) -> String {
    match text.split_once(" [") {
        Some((id, rest)) if !id.contains(' ') && rest.contains(']') => format!("{} [{rest}", style(BOLD, id)),
        _ => text.to_string(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn who_decides() {
        let terminal = Surroundings { terminals: Streams { out: true, err: false }, ..Surroundings::default() };
        let (both, none) = (Streams { out: true, err: true }, Streams::default());
        assert_eq!(terminal.streams(None), terminal.terminals);
        assert_eq!(terminal.streams(Some(Choice::Never)), none);
        assert_eq!(Surroundings::default().streams(None), none);
        assert_eq!(Surroundings::default().streams(Some(Choice::Always)), both);

        let always = Surroundings { preferred: Some(Choice::Always), ..Surroundings::default() };
        assert_eq!(always.streams(None), both);
        assert_eq!(always.streams(Some(Choice::Auto)), none);
        assert_eq!(always.streams(Some(Choice::Never)), none);

        // NO_COLOR and TERM=dumb win over everything but an explicit flag.
        let plain = Surroundings { plain: true, preferred: Some(Choice::Always), ..terminal };
        assert_eq!(plain.streams(None), none);
        assert_eq!(plain.streams(Some(Choice::Auto)), none);
        assert_eq!(plain.streams(Some(Choice::Always)), both);
    }

    #[test]
    fn lines() {
        let cases = [
            ("ACCEPTED", "<1;32>ACCEPTED<0>"),
            ("NOT ACCEPTED: A.b alone", "<1;31>NOT ACCEPTED<0>: A.b alone"),
            ("EVIDENCE PASSED", "<1;32>EVIDENCE PASSED<0>"),
            ("EVIDENCE NOT PASSED: A.b alone", "<1;31>EVIDENCE NOT PASSED<0>: A.b alone"),
            ("STALE: not a result", "<1;33>STALE<0>: not a result"),
            ("FORMAL RESULT", "<1>FORMAL RESULT<0>"),
            ("owners:", "<1>owners:<0>"),
            (
                "  Violated     A.b [goal]  (x y.pudding:1:2)",
                "  <1;31>Violated<0>     <1>A.b<0> [goal]<2>  (x y.pudding:1:2)<0>",
            ),
            ("  link         passed", "  link         <32>passed<0>"),
            ("  feasibility  failed: no", "  feasibility  <31>failed<0>: no"),
            ("      steps: inconclusive: why", "      steps: <33>inconclusive<0>: why"),
            ("A.b [goal]: Satisfied  (a:1:2)", "<1>A.b<0> [goal]: <1;32>Satisfied<0><2>  (a:1:2)<0>"),
            ("  a.pudding:1:2: warning[W3001]: text", "  a.pudding:1:2: <1;33>warning[W3001]<0>: text"),
            ("  no evidence      A.b: none", "  <2>no evidence<0>      <2>A.b: none<0>"),
            ("      requires !(self.~empty() and self.~full())", "      requires !(self.~empty() and self.~full())"),
        ];
        for (plain, painted) in cases {
            assert_eq!(result(plain).replace("\x1b[", "<").replace('m', ">"), painted.replace('m', ">"));
        }
    }

    #[test]
    fn diagnostic_lines() {
        let text =
            "a.pudding:1:10: error[E1005]: no `: error[x]: `\n    entity A(B):\n             ^\n    help: declare it\n";
        assert_eq!(
            diagnostics(text),
            "a.pudding:1:10: \x1b[1;31merror[E1005]\x1b[0m: no `: error[x]: `\n    entity A(B):\n             \
             \x1b[1;31m^\x1b[0m\n    \x1b[36mhelp: \x1b[0mdeclare it\n"
        );
    }
}
