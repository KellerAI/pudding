//! Static semantics of Pudding: from source files to a resolved, checked [`core::Model`].
//!
//! [`analyze`] loads an entry with its imports, resolves names, activation, roles and inheritance,
//! checks types, placement, time and issuers, and elaborates everything into Core. Whether an
//! action is admitted is decided by [`authority`], from the policies in Core.

pub mod authority;
mod clauses;
pub mod codes;
pub mod core;
mod depend;
mod design;
mod elab;
mod formula;
mod json;
mod loader;
pub mod rules;
mod scope;
mod symbols;
mod text;
mod undeclared;

pub use loader::{MemoryFs, RealFs, Source, SourceFs, EXTENSION};
pub use rules::SEMANTICS;

use pudding_util::{Diagnostic, FileId, Span};
use std::collections::HashSet;
use std::path::Path;

/// The result of the static analysis.
#[derive(Debug)]
pub struct Analysis {
    /// Present exactly when there are no errors.
    pub model: Option<core::Model>,
    /// Errors and warnings, by file and position.
    pub diagnostics: Vec<Diagnostic>,
    /// Loaded files, by [`FileId`]. The entry comes first.
    pub sources: Vec<Source>,
}

impl Analysis {
    pub fn has_errors(&self) -> bool {
        self.diagnostics.iter().any(Diagnostic::is_error)
    }

    pub fn errors(&self) -> impl Iterator<Item = &Diagnostic> {
        self.diagnostics.iter().filter(|d| d.is_error())
    }

    /// The entry could not be read, so nothing is known about the source.
    pub fn is_unreadable(&self) -> bool {
        self.diagnostics.iter().any(|d| d.code == codes::ENTRY_UNREADABLE)
    }
}

/// Analyze a file, or a directory with a `main.pudding`. `root` selects a model of the entry;
/// without it the whole file is the root.
pub fn analyze(entry: impl AsRef<Path>, root: Option<&str>) -> Analysis {
    analyze_in(&RealFs, entry.as_ref(), root)
}

/// [`analyze`] on sources held in memory, as `(path, text)` pairs.
pub fn analyze_sources(files: &[(&str, &str)], entry: &str, root: Option<&str>) -> Analysis {
    analyze_in(&MemoryFs::new(files.iter().map(|(p, t)| (*p, *t))), Path::new(entry), root)
}

/// [`analyze`] on any file system.
pub fn analyze_in(fs: &dyn SourceFs, entry: &Path, root: Option<&str>) -> Analysis {
    let mut loaded = loader::load(fs, entry);
    let mut diagnostics = std::mem::take(&mut loaded.diagnostics);
    let mut model = None;
    // With a missing file or a syntax error, later messages would mislead.
    if !diagnostics.iter().any(Diagnostic::is_error) {
        model = resolve(&loaded, root, &mut diagnostics);
    }
    tidy(&mut diagnostics);
    if diagnostics.iter().any(Diagnostic::is_error) {
        model = None;
    }
    Analysis { model, diagnostics, sources: loaded.sources }
}

fn resolve(loaded: &loader::Loaded, root: Option<&str>, diagnostics: &mut Vec<Diagnostic>) -> Option<core::Model> {
    let failed = |d: &[Diagnostic]| d.iter().any(Diagnostic::is_error);
    let symbols = symbols::Symbols::collect(loaded, diagnostics);
    let entry = symbols.files.first().copied().flatten()?;
    let root = match design::find_root(&symbols, entry, root) {
        Ok(root) => root,
        Err(d) => {
            diagnostics.push(d);
            return None;
        }
    };
    let design = design::Design::build(&symbols, root, diagnostics);
    if failed(diagnostics) {
        return None;
    }
    let files = || loaded.sources.iter().map(|s| s.name.clone()).collect();
    let mut model = elab::elaborate(&design, files(), diagnostics);
    if failed(diagnostics) {
        return None;
    }
    depend::check(&mut model, diagnostics);
    if failed(diagnostics) {
        return None;
    }
    let mut heirs = undeclared::heirs(&design, &model);
    // The same design with the entities that could be there as well. Everything that is said about the
    // source was said above. Where a declared heir would be an error there is none to come either.
    let extended = |heirs: &[&undeclared::Heir], lenient: bool| {
        let mut quiet = vec![];
        let mut symbols = symbols::Symbols::collect(loaded, &mut quiet);
        quiet.clear();
        heirs.iter().for_each(|h| symbols.add_undeclared(h.owner, h.parent, h.overrides, &h.decl));
        let design = design::Design::build(&symbols, root, &mut quiet);
        if failed(&quiet) {
            return None;
        }
        let mut model = elab::elaborate(&design, files(), &mut quiet);
        depend::check(&mut model, &mut quiet);
        let about_pairs = |d: &Diagnostic| {
            [codes::INVALID_ISSUER, codes::THIRD_PARTY_BLOCK, codes::GATE_NOT_ON_PATH].contains(&d.code)
        };
        quiet.retain(|d| !lenient || !about_pairs(d));
        (!failed(&quiet)).then_some(model)
    };
    if heirs.is_empty() {
        return Some(model);
    }
    if let Some(all) = extended(&heirs.iter().collect::<Vec<_>>(), false) {
        return Some(all);
    }
    heirs.retain(|h| extended(&[h], false).is_some());
    // Each of these can be there. Some rule may be invalid all the same as soon as two of them are, one as the
    // actor and one as the target. A design has one or the other then, and the model says which.
    let mut apart = vec![];
    for (i, a) in heirs.iter().enumerate() {
        for b in &heirs[..i] {
            if extended(&[a, b], false).is_none() {
                apart.push([a, b].map(|h| h.path(&design)));
            }
        }
    }
    let mut all = extended(&heirs.iter().collect::<Vec<_>>(), true).expect("only pairs of heirs can be in the way");
    let id = |path: &String| all.types.iter().find(|t| t.path == *path).expect("an heir is a type").id;
    all.apart = apart.iter().map(|[a, b]| (id(a), id(b))).collect();
    Some(all)
}

/// Sort by position and drop repetitions: text read for several heirs is checked for each.
fn tidy(diagnostics: &mut Vec<Diagnostic>) {
    let key = |s: Span| (s.file, s.start, s.end);
    let mut seen: HashSet<(&'static str, (FileId, u32, u32), String)> = HashSet::new();
    diagnostics.retain(|d| seen.insert((d.code, key(d.span), d.message.clone())));
    diagnostics.sort_by_key(|d| key(d.span));
}
